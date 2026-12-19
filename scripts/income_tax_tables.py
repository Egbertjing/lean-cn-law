"""Verbatim tax-rate tables in corpus vs. Lean constants (issue #27 item 1).

The two statutory rate tables appended to the *Individual Income Tax Law* were
published as images on the official portal, and the plain-text mirror carried
only their titles and notes.  This module reads the restored table bodies and
checks them at two distinct levels, which must not be conflated:

* Table I (综合所得) is cross-checked against the constants used by
  ``CnLaw.Semantics.IncomeTax.comprehensiveTaxQuickFen``.  Boundaries and rates
  are derived independently from the corpus and the Lean source, so either side
  may fail closed on drift.  This includes the open-ended top bracket: its
  lower bound must equal the preceding bracket's upper bound, so editing
  "超过960000元" to "超过950000元" is rejected.
* For Table II (经营所得), this module checks the schedule structure, bracket
  continuity and increasing rates without comparing them to Lean constants.

The statutory tables contain only three columns (级数 / 全年应纳税所得额 /
税率).  Quick-deduction numbers are enforcement rules, not part of the statute,
and are therefore out of scope for this verbatim-corpus check.
"""
from __future__ import annotations

import pathlib
import re

from tax_schedules import SCHEDULE_TITLES, schedule_brackets

FEN_PER_YUAN = 100

# x ≤ <boundary> then (x * <rate>) / 100 - <quick deduction>
_BRACKET_RE = re.compile(
    r"x\s*≤\s*(\d[\d_]*)\s*then\s*\(x\s*\*\s*(\d+)\)\s*/\s*100\s*-\s*\d[\d_]*"
)
# first bracket has no quick deduction: (x * <rate>) / 100
_FIRST_RE = re.compile(r"if\s*x\s*≤\s*(\d[\d_]*)\s*then\s*\(x\s*\*\s*(\d+)\)\s*/\s*100\b")
# last bracket is open-ended: else (x * <rate>) / 100 - <quick deduction>
_LAST_RE = re.compile(r"else\s*\(x\s*\*\s*(\d+)\)\s*/\s*100\s*-\s*\d[\d_]*")


def parse_corpus_tables(root: pathlib.Path) -> dict[str, list[tuple[int, int]]]:
    """Return (boundary in yuan, rate in percent) for both statutory tables."""
    raw = (root / "corpus" / "income_tax_law.md").read_text(encoding="utf-8")
    out: dict[str, list[tuple[int, int]]] = {}
    for kind, title, count in zip(("comprehensive", "business"), SCHEDULE_TITLES, (7, 5)):
        try:
            brackets = schedule_brackets(raw, title, count)
        except (IndexError, ValueError) as exc:
            raise ValueError(f"{kind}税率表级距不连续或表格格式错误: {exc}") from exc
        rows: list[tuple[int, int]] = []
        for upper, rate in brackets:
            # The open-ended final row repeats the preceding upper bound.
            rows.append((upper if upper is not None else rows[-1][0], rate))
        out[kind] = rows
    return out


def parse_lean_comprehensive(root: pathlib.Path) -> tuple[list[int], list[int]]:
    """Return ``(inner_boundaries_fen, rates)`` from ``comprehensiveTaxQuickFen``."""
    src = (root / "CnLaw" / "Semantics" / "Economic" / "Taxation" / "IncomeTax.lean").read_text(encoding="utf-8")
    start = src.index("def comprehensiveTaxQuickFen")
    end = src.index("def comprehensiveTaxBracketSumFen")
    block = src[start:end]

    first = _FIRST_RE.search(block)
    if first is None:
        raise ValueError("未能解析 comprehensiveTaxQuickFen 第一档")
    boundaries = [int(first.group(1).replace("_", ""))]
    rates = [int(first.group(2))]
    for boundary, rate in _BRACKET_RE.findall(block):
        boundaries.append(int(boundary.replace("_", "")))
        rates.append(int(rate))
    last = _LAST_RE.search(block)
    if last is None:
        raise ValueError("未能解析 comprehensiveTaxQuickFen 最高档")
    rates.append(int(last.group(1)))
    return boundaries, rates


def verify_income_tax_tables(root: pathlib.Path) -> int:
    """Check both corpus tables; return the total number of rows checked.

    Table I is cross-checked against Lean constants.  Table II is checked only
    for structure, bracket continuity and monotonicity in this check.
    """
    tables = parse_corpus_tables(root)
    comp = tables["comprehensive"]
    biz = tables["business"]
    if len(comp) != 7 or len(biz) != 5:
        raise ValueError(
            f"税率表级数应为 7 / 5（综合所得 / 经营所得），实际为 {len(comp)} / {len(biz)}"
        )
    for name, rows in (("综合所得", comp), ("经营所得", biz)):
        # Last bracket is open-ended and repeats the previous boundary in its label.
        bounds = [b for b, _ in rows[:-1]]
        rates = [r for _, r in rows]
        if any(a >= b for a, b in zip(bounds, bounds[1:])):
            raise ValueError(f"{name}税率表级距未严格递增: {bounds}")
        if any(a >= b for a, b in zip(rates, rates[1:])):
            raise ValueError(f"{name}税率表税率未严格递增: {rates}")

    lean_bounds, lean_rates = parse_lean_comprehensive(root)
    corpus_bounds = [amount * FEN_PER_YUAN for amount, _ in comp[:-1]]
    corpus_rates = [rate for _, rate in comp]
    if corpus_bounds != lean_bounds:
        raise ValueError(
            "个税法税率表一（综合所得）级距与 Lean 常量不一致: "
            f"语料(转分)={corpus_bounds}, Lean={lean_bounds}"
        )
    if corpus_rates != lean_rates:
        raise ValueError(
            "个税法税率表一（综合所得）税率与 Lean 常量不一致: "
            f"语料={corpus_rates}, Lean={lean_rates}"
        )
    print(
        f"Verified income-tax rate tables: 综合所得 {len(comp)} brackets "
        "cross-checked against Lean constants (boundaries & rates); "
        f"经营所得 {len(biz)} brackets checked for structure, continuity and "
        f"monotonicity only ({len(comp) + len(biz)} rows total)."
    )
    return len(comp) + len(biz)
