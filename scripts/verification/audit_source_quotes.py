#!/usr/bin/env python3
"""逐字核对 Semantics 与 NormVerify 源码中的全国性法律引文（只读，不进入必需 CI）。

对每处 `.registered "cn_…"` 或 `.inEdition ⟨"cn_…", …⟩` 法源定位，检查：
条号与款号存在于 `CnLawNational/S` 骨架；项号写作 `款.项`；引文逐字出现在固定镜像的
所引条、款、项；同一法律是否使用了多个版别键（可能是真实的不同版本，须人工判断）。

镜像只是核对基准，不高于官方文本。与镜像不同但已按官方来源核实的引文登记在
`OFFICIAL_VARIANTS`。只做静态文本匹配，经变量或家族构造的法源不在范围内。

用法：python3 scripts/verification/audit_source_quotes.py --mirror <lexifina/china-law 检出目录>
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

# (law, article, paragraph): 采用与镜像不同文字的官方来源
OFFICIAL_VARIANTS = {
    ("cn_02_020", "8", "2"): "外交部文本作“交存该核准书”，见 docs/mapping/constitutional/treaty-procedure.md",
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
PATH = re.compile(r"(\d+)(?:\.(\d+))?")
ITEM = re.compile(r"[（(][一二三四五六七八九十百]+[）)]")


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
    for pattern in CITATIONS:
        for match in pattern.finditer(source):
            law, edition, ordinary, pair, pair_suffix, inserted, suffix, plain, paragraph = match.groups()
            article = ordinary or pair or inserted or plain
            if (pair_suffix or suffix or "0") != "0":
                article += "_" + (pair_suffix or suffix)
            quoted = QUOTATION.match(source, match.end())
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
        if ITEM.match(line) and groups:
            groups[-1].append(line)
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
    if groups is None:
        return "not-compared", "镜像中没有该条正文"
    parts = [normalize(p) for p in re.split(r"…+|\.{3,}", citation.quotation) if normalize(p)]
    if not all(p in normalize("".join(sum(groups, []))) for p in parts):
        return "quote-mismatch", citation.quotation
    if path and len(groups) == len(known):
        group = groups[int(path[1]) - 1]
        if path[2] and int(path[2]) >= len(group):
            return "missing-item", f"该款共 {len(group) - 1} 项"
        # 引用项时允许连同该款导语一并引用
        scope = group[0] + group[int(path[2])] if path[2] else "".join(group)
        if not all(p in normalize(scope) for p in parts):
            return "wrong-position", citation.quotation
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
                if status == "quote-mismatch" and (c.law, c.article, c.paragraph) in OFFICIAL_VARIANTS:
                    status = "official-variant"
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
    print(f"共 {sum(counts.values())} 处：" + "，".join(f"{k} {v}" for k, v in counts.most_common()))
    for law, keys in sorted(editions.items()):
        if len(keys) > 1:
            print(f"[edition-keys] {law} 使用多个版别键，请核对是否为不同版本：{dict(keys)}")
    print("\n".join(problems))
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
