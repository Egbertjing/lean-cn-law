#!/usr/bin/env python3
"""Unit tests for the verbatim individual-income-tax rate tables (issue #27)."""

from __future__ import annotations

import shutil
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import income_tax_tables as tables  # noqa: E402


class IncomeTaxTableTests(unittest.TestCase):
    def _sandbox(self) -> Path:
        tmp = Path(tempfile.mkdtemp())
        for relative in ("corpus/income_tax_law.md", "CnLaw/Semantics/Economic/Taxation/IncomeTax.lean"):
            (tmp / relative).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / relative, tmp / relative)
        return tmp

    def test_corpus_tables_match_lean(self) -> None:
        self.assertEqual(tables.verify_income_tax_tables(ROOT), 12)

    def test_official_bracket_values(self) -> None:
        parsed = tables.parse_corpus_tables(ROOT)
        self.assertEqual(
            parsed["comprehensive"],
            [(36000, 3), (144000, 10), (300000, 20), (420000, 25),
             (660000, 30), (960000, 35), (960000, 45)],
        )
        self.assertEqual(
            parsed["business"],
            [(30000, 5), (90000, 10), (300000, 20), (500000, 30), (500000, 35)],
        )

    def test_invalid_bracket_shapes_and_numbering_are_rejected(self) -> None:
        """Reject malformed rows before projecting them to boundary/rate pairs."""
        source = (ROOT / "corpus" / "income_tax_law.md").read_text(encoding="utf-8")
        changes = (
            ("不超过36000元的", "超过36000元的"),
            ("不超过30000元的", "超过30000元的"),
            ("不超过36000元的", "超过1元至36000元的部分"),
            ("超过30000元至90000元的部分", "超过30000元的部分"),
            ("超过960000元的部分", "超过960000元的部分（最高按1000000元计）"),
            ("个人所得税税率表二（经营所得适用）", "个人所得税税率表一（经营所得适用）"),
            ("| 2 | 超过36000元至144000元的部分 | 10 |", "| 1 | 超过36000元至144000元的部分 | 10 |"),
        )
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            path = root / "corpus" / "income_tax_law.md"
            path.parent.mkdir()
            for original, replacement in changes:
                with self.subTest(replacement=replacement):
                    self.assertEqual(source.count(original), 1)
                    path.write_text(source.replace(original, replacement, 1), encoding="utf-8")
                    with self.assertRaises(ValueError):
                        tables.parse_corpus_tables(root)

    def test_drift_in_lean_rate_is_detected(self) -> None:
        tmp = self._sandbox()
        try:
            p = tmp / "CnLaw" / "Semantics" / "Economic" / "Taxation" / "IncomeTax.lean"
            src = p.read_text(encoding="utf-8")
            p.write_text(
                src.replace("x ≤ 3_600_000 then (x * 3)", "x ≤ 3_600_000 then (x * 4)", 1),
                encoding="utf-8",
            )
            with self.assertRaises(ValueError):
                tables.verify_income_tax_tables(tmp)
        finally:
            shutil.rmtree(tmp)

    def test_drift_in_corpus_boundary_is_detected(self) -> None:
        tmp = self._sandbox()
        try:
            p = tmp / "corpus" / "income_tax_law.md"
            src = p.read_text(encoding="utf-8")
            p.write_text(src.replace("不超过36000元的", "不超过35000元的", 1), encoding="utf-8")
            with self.assertRaises(ValueError):
                tables.verify_income_tax_tables(tmp)
        finally:
            shutil.rmtree(tmp)

    def test_missing_table_body_is_detected(self) -> None:
        tmp = self._sandbox()
        try:
            p = tmp / "corpus" / "income_tax_law.md"
            src = p.read_text(encoding="utf-8")
            p.write_text(src.replace("| 1 | 不超过30000元的 | 5 |\n", "", 1), encoding="utf-8")
            with self.assertRaises(ValueError):
                tables.verify_income_tax_tables(tmp)
        finally:
            shutil.rmtree(tmp)

    def test_open_ended_top_bracket_drift_is_detected(self) -> None:
        """Review on #209: editing 超过960000元 to 超过950000元 must fail closed."""
        tmp = self._sandbox()
        try:
            p = tmp / "corpus" / "income_tax_law.md"
            src = p.read_text(encoding="utf-8")
            p.write_text(
                src.replace("超过960000元的部分", "超过950000元的部分", 1), encoding="utf-8"
            )
            with self.assertRaises(ValueError) as ctx:
                tables.verify_income_tax_tables(tmp)
            self.assertIn("级距不连续", str(ctx.exception))
        finally:
            shutil.rmtree(tmp)

    def test_gap_between_middle_brackets_is_detected(self) -> None:
        tmp = self._sandbox()
        try:
            p = tmp / "corpus" / "income_tax_law.md"
            src = p.read_text(encoding="utf-8")
            p.write_text(
                src.replace("超过144000元至300000元的部分", "超过140000元至300000元的部分", 1),
                encoding="utf-8",
            )
            with self.assertRaises(ValueError) as ctx:
                tables.verify_income_tax_tables(tmp)
            self.assertIn("级距不连续", str(ctx.exception))
        finally:
            shutil.rmtree(tmp)

    def test_rate_monotonicity_is_detected(self) -> None:
        """Keep corpus and Lean in agreement but break rate monotonicity."""
        tmp = self._sandbox()
        try:
            p = tmp / "corpus" / "income_tax_law.md"
            src = p.read_text(encoding="utf-8")
            p.write_text(
                src.replace("| 2 | 超过36000元至144000元的部分 | 10 |",
                            "| 2 | 超过36000元至144000元的部分 | 3 |", 1),
                encoding="utf-8",
            )
            lean = tmp / "CnLaw" / "Semantics" / "Economic" / "Taxation" / "IncomeTax.lean"
            lsrc = lean.read_text(encoding="utf-8")
            lean.write_text(
                lsrc.replace("x ≤ 14_400_000 then (x * 10)",
                             "x ≤ 14_400_000 then (x * 3)", 1),
                encoding="utf-8",
            )
            with self.assertRaises(ValueError) as ctx:
                tables.verify_income_tax_tables(tmp)
            self.assertIn("税率未严格递增", str(ctx.exception))
        finally:
            shutil.rmtree(tmp)

    def test_business_table_boundary_drift_is_detected(self) -> None:
        """Check Table II's bracket chain independently of the Lean model."""
        tmp = self._sandbox()
        try:
            p = tmp / "corpus" / "income_tax_law.md"
            src = p.read_text(encoding="utf-8")
            p.write_text(
                src.replace("超过500000元的部分", "超过400000元的部分", 1), encoding="utf-8"
            )
            with self.assertRaises(ValueError) as ctx:
                tables.verify_income_tax_tables(tmp)
            self.assertIn("business税率表级距不连续", str(ctx.exception))
        finally:
            shutil.rmtree(tmp)

    def test_business_rate_monotonicity_is_detected(self) -> None:
        """This gate checks rate monotonicity for Table II."""
        tmp = self._sandbox()
        try:
            p = tmp / "corpus" / "income_tax_law.md"
            src = p.read_text(encoding="utf-8")
            p.write_text(src.replace("| 2 | 超过30000元至90000元的部分 | 10 |",
                                     "| 2 | 超过30000元至90000元的部分 | 5 |", 1),
                         encoding="utf-8")
            with self.assertRaises(ValueError) as ctx:
                tables.verify_income_tax_tables(tmp)
            self.assertIn("经营所得税率表税率未严格递增", str(ctx.exception))
        finally:
            shutil.rmtree(tmp)


if __name__ == "__main__":
    unittest.main()
