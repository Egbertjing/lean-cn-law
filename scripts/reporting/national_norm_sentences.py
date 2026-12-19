#!/usr/bin/env python3
"""列出全国库中已有 Norm 的款里，没有任何引文触及的分句和列举项，供逐句复核。

用法：python scripts/reporting/national_norm_sentences.py --mirror /path/to/china-law > sentences.json
镜像须检出固定提交。程序只读本地文件和本地 Git 对象，不调用模型，不需要 Lean，不改生成物。

national_norm_gaps.py 查整款没有 Norm 的位置，本工具查款内。整款没有 Norm 的只计数，不重复列出。
款文按句号、分号和列举项切分，去空白后与同款各条 Norm 的 quote 比对。只要有一个字落在引文里，
该句就不列出，因此部分引用造成的遗漏不在清单内。

每条记录的字段：
- kind：item 是列举项，sentence 是其他分句。
- shares_old_key：与同款某条引文前 40 字相同，另给出该条 Norm 的 type。#951 之前的去重键由法、条、款、
  type 和引文前 40 字组成，所以这类句子可能是当时误删的。没有旧抽取记录，不能据此断定原因。
- missing_numbers：句中的数量没有出现在同款任何 Norm 的字段里。中文与阿拉伯数字按数值和单位比较。
- restated：句子的相邻二字组多数出现在同款 Norm 的字段里，且数量齐全，可能已改写收录。

清单是复核线索。列举项可以由概括性条件承载，未引用也不等于规则有错，更不说明法律本身有缺陷。
输入版本、计数或格式不一致时返回 1，不输出部分清单。
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from china_law_mirror import PINNED_COMMIT
from compile_national_norms import format_norm_expr
from law_departments import DEPT_MAP
from legal_numeric_parse import CN_N, parse_cn_number
from national_norm_extract import art_key, norm_ws
from norm_batch import KINDS
import national_norm_review as review

ROOT = review.ROOT
OLD_KEY = 40  # quote prefix in the deduplication key before #951
RESTATED = 0.6
FIELDS = ("who", "what", "cond", "exc", "when", "amt", "scope", "refs", "quote")
ITEM = re.compile(
    r"def i_\d+ : Item := ⟨⟨(CnLawNational\.S\.\w+\.S\d+)\.s_(\d+(?:_\d+)?), "
    r'"([1-9][0-9]*)", some (0|[1-9][0-9]*)⟩, \[(.*)\], true⟩'
)
KIND = re.compile(r"⟨\.(\w+), ")
UNITS = {"天": "日", "月": "个月", "周岁": "岁", "名": "人"}
# The shared parser also accepts decimal amounts followed by a multiplier.
AMOUNT = rf"(?:\d+\.\d+(?:万亿|[十百千万亿])|{CN_N})"
NUMBER = re.compile(
    rf"百分之(?P<pct>{CN_N})|(?P<arabic>\d+(?:\.\d+)?)[%％]|(?P<den>{CN_N})分之(?P<num>{CN_N})"
    rf"|(?P<ordinal>第)?(?P<n>{AMOUNT})(?P<unit>个工作日|工作日|个月|月|周岁|岁|小时|日|天|年|元|倍|人|名)"
)


def numbers(text: str) -> set[tuple]:
    """Quantities as (value, unit). Ordinals such as 第三人 are not quantities."""
    found = set()
    for m in NUMBER.finditer(text):
        if m["ordinal"]:
            # Consume the whole ordinal, including every digit in e.g. 第十五日.
            continue
        if m["den"]:
            denominator = m["den"]
            if denominator in ("千", "万"):
                denominator = "一" + denominator
            den, num = parse_cn_number(denominator), parse_cn_number(m["num"])
            value, unit = (num / den if den and num is not None else None), ""
        elif m["n"]:
            unit = m["unit"].removeprefix("个") if "工作日" in m["unit"] else m["unit"]
            value, unit = parse_cn_number(m["n"]), UNITS.get(unit, unit)
        else:
            value, unit = parse_cn_number(m["pct"] or m["arabic"]), ""
            value = None if value is None else value / 100
        # Keep unreadable numerals as text so they are compared rather than dropped.
        found.add((m[0] if value is None else str(value), unit))
    return found


def parse_rules(raw: str) -> list[dict]:
    """Read the generator's tuple syntax and require an exact round trip."""
    decoder, rules, pos = json.JSONDecoder(), [], 0
    while pos < len(raw):
        kind = KIND.match(raw, pos)
        if not kind or kind[1] not in KINDS:
            raise ValueError("expected a generated Norm")
        pos, rule = kind.end(), {"kind": kind[1]}
        for field in FIELDS:
            rule[field], pos = decoder.raw_decode(raw, pos)
            pos += 1 if field == "quote" else 2
        rules.append(rule)
        pos += 2
    if not rules or ", ".join(map(format_norm_expr, rules)) != raw:
        raise ValueError("generated Norm does not round-trip")
    return rules


def read_rules(root: Path, modules: dict[str, str]) -> dict[tuple, list[dict]]:
    """Map (law_id, article key, paragraph) to its compiled rules."""
    found = {}
    for path in sorted((root / "CnLawNational/N").rglob("*.lean")):
        for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            if not line.startswith("def i_"):
                continue
            where = f"{path.relative_to(root).as_posix()}:{number}"
            match = ITEM.fullmatch(line)
            if not match or match[1] not in modules:
                raise ValueError(f"{where}: unsupported item")
            key = modules[match[1]], match[2], int(match[3])
            # load_law requires sequential, one-based paragraph numbers.
            if int(match[4]) != key[2] - 1:
                raise ValueError(f"{where}: inconsistent paragraph index for {key}")
            if key in found:
                raise ValueError(f"{where}: duplicate position {key}")
            try:
                found[key] = parse_rules(match[5])
            except ValueError as error:
                raise ValueError(f"{where}: {error}") from error
    return found


def segments(paragraph) -> list[tuple[str, str]]:
    """Sentences and items, whitespace removed, in source order."""
    rows = []
    for kind, block in [("sentence", paragraph.text), *(("item", i) for i in paragraph.items)]:
        # A closing quotation mark or bracket belongs to the sentence before it.
        parts = re.findall(r"[^。；]+(?:[。；]+[”’」』）]*)?|[。；]+", norm_ws(block))
        rows.extend((kind, part) for part in parts)
    return rows


def quoted_spans(text: str, rules: list[dict]) -> list[bool]:
    """Mark every occurrence: a repeated sentence cannot be told apart by its quote."""
    marks = [False] * len(text)
    for rule in rules:
        quote = norm_ws(rule["quote"])
        start = text.find(quote) if quote else -1
        if start < 0:
            raise ValueError("quote is not in its paragraph")
        while start >= 0:
            marks[start:start + len(quote)] = [True] * len(quote)
            start = text.find(quote, start + 1)
    return marks


def field_text(rules: list[dict]) -> str:
    """Every field, separated so that no quantity or bigram spans two fields."""
    values = []
    for rule in rules:
        for field in FIELDS:
            value = rule[field]
            values.extend(value if isinstance(value, list) else [value])
    return "\n".join(map(norm_ws, values))


def inspect(paragraph, rules: list[dict]) -> list[dict]:
    """Segments of one paragraph that no quote touches."""
    rows = segments(paragraph)
    marks = quoted_spans("".join(text for _, text in rows), rules)
    fields = field_text(rules)
    known = numbers(fields)
    found, start = [], 0
    for kind, text in rows:
        touched, start = any(marks[start:start + len(text)]), start + len(text)
        if touched or not re.search(r"\w", text):
            continue
        missing = sorted(numbers(text) - known)
        pairs = {text[i:i + 2] for i in range(len(text) - 1) if re.fullmatch(r"\w\w", text[i:i + 2])}
        share = sum(pair in fields for pair in pairs) / len(pairs) if pairs else 0
        same = sorted({r["kind"] for r in rules
                       if len(text) >= OLD_KEY and norm_ws(r["quote"])[:OLD_KEY] == text[:OLD_KEY]})
        found.append({"kind": kind, "text": text, "shares_old_key": same,
                      "missing_numbers": [f"{value}{unit}" for value, unit in missing],
                      "restated": not missing and share >= RESTATED})
    return found


def check_totals(totals: dict, **expected: int) -> None:
    for field, count in expected.items():
        if review.number(totals[field], field) != count:
            raise ValueError(f"{field}: expected {count}, got {totals[field]}")


def checked_sources(index: dict, coverage: dict, catalog: dict) -> tuple[list[dict], dict]:
    """Reject ambiguous joins before constructing lookup tables or counting records."""
    if not index["pinned_mirror_commit"] == coverage["pinned_mirror_commit"] == catalog["commit"] == PINNED_COMMIT:
        raise ValueError("index, coverage, catalog and tool use different mirror versions")
    if review.iso_date(index["as_of_date"], "index.as_of_date") != coverage["as_of_date"]:
        raise ValueError("index and coverage as_of_date differ")
    laws = index["statutes"]
    for field in ("law_id", "module", "mirror_path"):
        if len({review.string(law[field], field) for law in laws}) != len(laws):
            raise ValueError(f"duplicate statute {field}")
    # Match build_national_skeleton.render_statute_modules even if two unique IDs were swapped.
    for law in laws:
        department, code = DEPT_MAP[law["department"]]
        serial = review.number(law["serial"], "serial", 1)
        if (law["law_id"] != f"cn_{code}_{serial:03d}"
                or law["module"] != f"CnLawNational.S.{department}.S{serial:03d}"):
            raise ValueError(f"inconsistent statute identity: {law['law_id']}")
    sources = {review.relative_path(row["path"], "catalog.path"): row for row in catalog["instruments"]}
    if len(sources) != len(catalog["instruments"]):
        raise ValueError("duplicate mirror catalog path")
    check_totals(index["totals"], live_statutes=len(laws),
                 articles_and_bodies=sum(review.number(s["article_count"], "article_count", 1) for s in laws),
                 paragraphs=sum(review.number(s["paragraph_count"], "paragraph_count") for s in laws))
    check_totals(coverage["totals"], statutes_total=len(laws))
    return laws, sources


def audit(root: Path, mirror: Path) -> dict:
    index = review.read_json(root / "reports/national_300_skeleton_index.json")
    coverage = review.read_json(root / "reports/national_300_norm_coverage.json")
    catalog = review.read_json(root / "corpus/catalog/mirror_8cfb75c.json")
    laws, sources = checked_sources(index, coverage, catalog)
    rules = read_rules(root, {law["module"]: law["law_id"] for law in laws})
    check_totals(coverage["totals"], paragraphs_covered=len(rules), norms_compiled=sum(map(len, rules.values())),
                 articles_covered=len({key[:2] for key in rules}), statutes_with_norms=len({key[0] for key in rules}))
    if Counter(r["kind"] for group in rules.values() for r in group) != coverage["by_kind"]:
        raise ValueError("compiled Norm kinds differ from coverage report")
    review.check_checkout(mirror, PINNED_COMMIT, [law["mirror_path"] for law in laws])
    totals, records = Counter(paragraphs=0, segments=0, paragraphs_without_norm=0), []
    used = set()
    nonempty_articles = nonempty_paragraphs = 0
    for law in laws:
        for article in review.load_law(mirror, law, sources).values():
            nonempty = sum(bool(p.text.strip()) for p in article.paragraphs)
            nonempty_articles += int(nonempty > 0)
            nonempty_paragraphs += nonempty
            for paragraph in article.paragraphs:
                key = law["law_id"], art_key(article.article_no), paragraph.para_no
                if key not in rules:
                    totals["paragraphs_without_norm"] += 1
                    continue
                used.add(key)
                totals["paragraphs"] += 1
                totals["segments"] += len(segments(paragraph))
                try:
                    found = inspect(paragraph, rules[key])
                except ValueError as error:
                    raise ValueError(f"{key}: {error}") from error
                records.extend({"law_id": key[0], "title_zh": law["title_zh"], "article": key[1],
                                "paragraph": key[2], "source": article.source_file,
                                "line": paragraph.line_no, **row} for row in found)
    check_totals(coverage["totals"], articles_non_empty=nonempty_articles, paragraphs_non_empty=nonempty_paragraphs)
    if used != rules.keys():
        raise ValueError(f"norms without a source paragraph: {sorted(rules.keys() - used)[:5]}")
    by_kind = defaultdict(Counter)
    for row in records:
        by_kind[row["kind"]].update(
            unquoted=1, shares_old_key=bool(row["shares_old_key"]),
            missing_numbers=bool(row["missing_numbers"]), restated=row["restated"])
    return {"pinned_mirror_commit": PINNED_COMMIT, "as_of_date": index["as_of_date"],
            "totals": {**totals, **{kind: dict(count) for kind, count in sorted(by_kind.items())}},
            "records": records}


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--mirror", type=Path, required=True, help="固定提交的 lexifina/china-law 检出目录")
    args = parser.parse_args(argv)
    try:
        result = audit(ROOT, args.mirror.resolve())
    except (OSError, KeyError, TypeError, ValueError) as error:
        print(f"national_norm_sentences: {error}", file=sys.stderr)
        return 1
    sys.stdout.buffer.write((json.dumps(result, ensure_ascii=False, indent=2) + "\n").encode("utf-8"))
    return 0


if __name__ == "__main__":
    sys.exit(main())
