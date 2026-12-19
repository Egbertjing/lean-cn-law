#!/usr/bin/env python3
"""逐字核对 Semantics 与 NormVerify 源码中的全国性法律引文（只读，不进入必需 CI）。

对每处 `.registered "cn_…"` 或 `.inEdition ⟨"cn_…", …⟩` 法源定位，检查：
条号与款号存在于 `CnLawNational/S` 骨架；项号写作 `款.项`；引文逐字出现在固定镜像的
所引条、款、项；同一法律是否使用了多个版别键（可能是真实的不同版本，须人工判断）。

镜像只是核对基准，不高于官方文本。与镜像不同但已按官方来源核实的引文登记在
`OFFICIAL_VARIANTS`。只做静态文本匹配，经变量或家族构造的法源不在范围内。

用法：python3 scripts/verification/audit_source_quotes.py --mirror <lexifina/china-law 检出目录>
复验时同时记录本仓提交与镜像提交（基准 8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f）。
逐条输出待核问题并退出 1；无可比的静态引文不构成核验通过。
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path
import re
import sys
import unicodedata

ROOT = Path(__file__).resolve().parents[2]

sys.path.insert(0, str(ROOT / "scripts"))
from parsers import ITEM_RE, SUBITEM_RE, parse_cn_numeral
from semantic_mutation_check import mask_lean_source

# 只接受该版整款与镜像之间已核实的单处替换，见 docs/mapping/constitutional/treaty-procedure.md。
OFFICIAL_VARIANTS = {
    ("cn_02_020", "1990-12-28", "8", "2"): ("交存该核准书", "交存核准书"),
}

SECTION = re.compile(
    r'^def s_\S+ : Sec := ⟨"[^"]+#art([^"]+)", "([^"]+)", .+?, \.\w+, \[(.*?)\], \[.*?\], "([^"]*)"', re.M)
ARTICLE = (r'(?:\(?\s*(?:ArticleId)?\.ordinary\s+(\d+)\s*\)?|⟨\s*(\d+)\s*,\s*(\d+)\s*⟩'
           r'|\(?\s*(?:ArticleId)?\.inserted\s+(\d+)\s+(\d+)\s*\)?|(\d+))')
CITATIONS = (
    re.compile(r'\.registered\s+"(cn_[^"]+)"\s*,\s*"([^"]+)"\s*,\s*' + ARTICLE + r'\s*,\s*"([^"]*)"\s*⟩'),
    re.compile(r'\.inEdition\s+⟨\s*"(cn_[^"]+)"\s*,\s*"([^"]+)"\s*⟩\s*' + ARTICLE + r'\s*"([^"]*)"'),
)
QUOTATION = re.compile(r'\s*,?\s*(?:quotation\s*:=\s*)?"((?:[^"\\]|\\.)*)"', re.S)
CONCAT = re.compile(r"\s*\+\+")
PATH = re.compile(r"([1-9][0-9]*)(?:\.([1-9][0-9]*))?")


@dataclass(frozen=True)
class Citation:
    line: int
    law: str
    edition: str
    article: str
    paragraph: str
    quotation: str | None


def normalize(text: str) -> str:
    """忽略空白、引号及全半角差异，其余文字与标点逐字比较。"""
    return re.sub(r"[\s\"'“”‘’]", "", unicodedata.normalize("NFKC", text))


def citations(source: str) -> list[Citation]:
    found = []
    active = mask_lean_source(source)
    for pattern in CITATIONS:
        for match in pattern.finditer(source):
            if active[match.start()] != ".":
                continue
            law, edition, ordinary, pair, pair_suffix, inserted, suffix, plain, paragraph = match.groups()
            article = ordinary or pair or inserted or plain
            if (pair_suffix or suffix or "0") != "0":
                article += "_" + (pair_suffix or suffix)
            quoted = QUOTATION.match(source, match.end())
            # 拼接表达式的首段不能单独证明整个引文相符。
            if quoted and CONCAT.match(active, quoted.end()):
                quoted = None
            quotation = re.sub(r"\\\n\s*", "", quoted[1]).replace(r"\n", "\n") if quoted else None
            found.append(Citation(source.count("\n", 0, match.start()) + 1,
                                  law, edition, article, paragraph, quotation))
    return sorted(found, key=lambda c: c.line)


def paragraphs(markdown: str) -> list[list[str]]:
    """按款分组：每组首行是款文，其后各行是该款所列的项。"""
    groups: list[list[str]] = []
    for line in markdown.splitlines():
        line = re.sub(r"^\s*[-*>]*\s*", "", line)
        if not line or line.startswith("#"):
            continue
        if ITEM_RE.match(line) and groups:
            groups[-1].append(line)
        elif SUBITEM_RE.match(line) and groups:
            groups[-1][-1] += line
        else:
            groups.append([line])
    return groups


def check(citation: Citation, known: list[str], groups: list[list[str]] | None) -> tuple[str, str]:
    """返回 (状态, 说明)。known 是骨架登记的款号，groups 是镜像正文。"""
    whole_article = citation.paragraph == "0"
    path = None if whole_article else PATH.fullmatch(citation.paragraph)
    if not whole_article and not path:
        return "path-format", f"款项路径 {citation.paragraph!r} 应写作“款”或“款.项”"
    if path and path[1] not in known:
        return "missing-paragraph", f"骨架所列款号为 {known}"
    if citation.quotation is None:
        return "not-compared", "定位之后没有可直接读取的引文"
    if not groups:
        return "missing-source", "镜像中没有该条正文"
    parts = [normalize(p) for p in re.split(r"…+|\.{3,}", citation.quotation) if normalize(p)]
    if not parts:
        return "not-compared", "省略后没有可核对的文字"

    def matches(text: str) -> bool:
        # 省略号可以跳过文字，但不能倒序或复用同一段原文。
        start = 0
        for part in parts:
            pos = text.find(part, start)
            if pos < 0:
                return False
            start = pos + len(part)
        return True

    article_text = normalize("".join(line for group in groups for line in group))
    if path:
        if len(groups) != len(known) or known.count(path[1]) != 1:
            return "ambiguous-position", "镜像与骨架款号不能一一对应"
        group = groups[known.index(path[1])]
        if path[2]:
            items = [line for line in group[1:] if (m := ITEM_RE.match(line))
                     and str(parse_cn_numeral(m[1] or m[2])) == path[2]]
            if len(items) != 1:
                return "missing-item", f"未找到唯一的第{path[2]}项"
            # 后面的项与导语之间隔着其他项，只允许通过显式省略号跨越。
            gap = "" if group[1] == items[0] else "\0"
            scope = normalize(group[0]) + gap + normalize(items[0])
            if matches(normalize(group[0])) and not matches(normalize(items[0])):
                return "wrong-position", citation.quotation
        else:
            scope = normalize("".join(group))
        variant = OFFICIAL_VARIANTS.get((citation.law, citation.edition, citation.article, citation.paragraph))
        if variant:
            official, mirror = variant
            quote = normalize(citation.quotation)
            if quote.count(official) == 1 and quote.replace(official, mirror) == scope:
                return "official-variant", ""
        if not matches(scope):
            return ("wrong-position" if matches(article_text) else "quote-mismatch"), citation.quotation
    elif not matches(article_text):
        return "quote-mismatch", citation.quotation
    return "ok", ""


def skeleton(root: Path) -> dict[tuple[str, str], tuple[list[str], str]]:
    sections = {}
    for file in sorted((root / "CnLawNational/S").rglob("*.lean")):
        for article, law, paths, source in SECTION.findall(file.read_text(encoding="utf-8")):
            sections[law, article] = re.findall(r'\("([^"]+)",', paths), source
    return sections


def audit(root: Path, mirror: Path) -> tuple[Counter, list[str], dict[str, Counter]]:
    sections = skeleton(root)
    laws = {law for law, _ in sections}
    counts: Counter = Counter()
    problems: list[str] = []
    editions: dict[str, Counter] = defaultdict(Counter)
    for top in ("CnLaw", "CnLawNormVerify"):
        for file in sorted((root / top).rglob("*.lean")):
            for c in citations(file.read_text(encoding="utf-8")):
                editions[c.law][c.edition] += 1
                where = f"{file.relative_to(root)}:{c.line} {c.law} 第{c.article}条 {c.paragraph}"
                if c.law not in laws:
                    counts["not-compared"] += 1
                    continue
                if (c.law, c.article) not in sections:
                    counts["missing-article"] += 1
                    problems.append(f"[missing-article] {where}")
                    continue
                known, source = sections[c.law, c.article]
                text = mirror / source
                groups = paragraphs(text.read_text(encoding="utf-8")) if text.is_file() else None
                status, detail = check(c, known, groups)
                if status == "missing-source":
                    detail += f"（{source}）"
                counts[status] += 1
                if status not in ("ok", "not-compared", "official-variant"):
                    problems.append(f"[{status}] {where}：{detail}")
    return counts, problems, editions


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--mirror", type=Path, required=True, help="固定提交的 lexifina/china-law 检出目录")
    args = parser.parse_args(argv)
    if not (args.mirror / "法律").is_dir():
        parser.error(f"{args.mirror} 下没有“法律”目录")
    counts, problems, editions = audit(ROOT, args.mirror)
    if not counts or not (counts["ok"] or counts["official-variant"] or problems):
        parser.error("没有可核对的法源，请检查骨架及镜像目录")
    print(f"共 {sum(counts.values())} 处：" + "，".join(f"{k} {v}" for k, v in counts.most_common()))
    for law, keys in sorted(editions.items()):
        if len(keys) > 1:
            print(f"[edition-keys] {law} 使用多个版别键，请核对是否为不同版本：{dict(keys)}")
    print("\n".join(problems))
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
