"""scripts/verification/audit_source_quotes.py 的离线回归，不需要镜像。"""
from contextlib import redirect_stdout
import io
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verification import audit_source_quotes as audit
from verification.audit_source_quotes import Citation, check, citations, paragraphs

TEXT = """# 第八条

有下列情形之一的，责令改正：
（一）未备案的；
（二）未公告的。

前款规定的期限为“三十日”。
"""


def cite(paragraph, quotation):
    return Citation(1, "cn_00_001", "2020-01-01", "8", paragraph, quotation)


class AuditSourceQuotesTest(unittest.TestCase):
    def status(self, paragraph, quotation, known=("1", "2")):
        return check(cite(paragraph, quotation), list(known), paragraphs(TEXT))[0]

    def test_reads_every_citation_form(self):
        source = '''
  provision := ⟨.registered "cn_00_001", "2020-01-01", 8, "1"⟩
  quotation := "甲\\
    乙"
  ⟨⟨.registered "cn_00_001", "2020-01-01", ⟨8, 0⟩, "2"⟩, "丙"⟩
  ⟨.registered "cn_00_001", "2020-01-01", (.inserted 17 1), "1"⟩, "丁"
  .inEdition ⟨"cn_00_001", "2020-01-01"⟩ 9 "1" "戊"
  foo ⟨.registered "cn_00_001", "2020-01-01", .ordinary 10, "1"⟩ bar
'''
        self.assertEqual([(c.article, c.paragraph, c.quotation) for c in citations(source)],
                         [("8", "1", "甲乙"), ("8", "2", "丙"), ("17_1", "1", "丁"),
                          ("9", "1", "戊"), ("10", "1", None)])

    def test_accepts_exact_position(self):
        self.assertEqual(self.status("1", "有下列情形之一的，责令改正：（一）未备案的；"), "ok")
        self.assertEqual(self.status("1.2", "（二）未公告的。"), "ok")
        self.assertEqual(self.status("1.2", "有下列情形之一的……（二）未公告的。"), "ok")
        self.assertEqual(self.status("2", '前款规定的期限为"三十日"。'), "ok")
        self.assertEqual(self.status("0", "前款规定的期限"), "ok")

    def test_comments_and_string_literals_cannot_add_citations(self):
        ref = '⟨.registered "cn_00_001", "2020-01-01", 8, "1"⟩, "甲--乙"'
        text = f'-- {ref}\n/- /- 内层 -/ {ref} -/\nr#"{ref}"#\n{ref}'
        self.assertEqual(citations(text), [Citation(4, "cn_00_001", "2020-01-01", "8", "1", "甲--乙")])

    def test_concatenation_is_not_verified_from_its_first_literal(self):
        ref = '⟨.registered "cn_00_001", "2020-01-01", 8, "1"⟩, "未备案"'
        for tail in (' ++ "完全错误"', ' /- 接下文 -/\n ++ other'):
            self.assertIsNone(citations(ref + tail)[0].quotation)

    def test_paragraph_mismatch_and_item_numbering_are_not_positional_proof(self):
        self.assertEqual(self.status("1.3", "三十日", known=("1",)), "ambiguous-position")
        for path in ("0.1", "1.0", "1.01"):
            self.assertEqual(self.status(path, "未备案"), "path-format")
        group = paragraphs("导语：\n（一）甲；\n（三）乙。\n1.丙。")
        self.assertEqual(check(cite("1.2", "乙"), ["1"], group)[0], "missing-item")
        self.assertEqual(check(cite("1.3", "乙。1.丙"), ["1"], group)[0], "ok")
        self.assertEqual(check(cite("1.3", "导语"), ["1"], group)[0], "wrong-position")

    def test_later_item_requires_an_explicit_omission_after_the_lead_in(self):
        lead = "有下列情形之一的，责令改正："
        item = "（二）未公告的。"
        self.assertEqual(self.status("1.2", lead + item), "quote-mismatch")
        self.assertEqual(self.status("1.2", lead + "……" + item), "ok")
        self.assertEqual(self.status("1.1", lead + "（一）未备案的；"), "ok")

    def test_omissions_must_leave_ordered_distinct_text(self):
        for quote in ("", "……", "...", "  …  "):
            self.assertEqual(self.status("1", quote), "not-compared")
        for quote in ("未公告……未备案", "未备案……未备案"):
            self.assertEqual(self.status("1", quote), "quote-mismatch")
        self.assertEqual(self.status("1", "未备案……未公告"), "ok")

    def test_official_variant_is_limited_to_one_known_change_and_edition(self):
        source = "向保存国交存核准书的手续。"
        groups = [["前款"], [source]]
        def status(edition, quote):
            c = Citation(1, "cn_02_020", edition, "8", "2", quote)
            return check(c, ["1", "2"], groups)[0]
        official = source.replace("交存核准书", "交存该核准书")
        self.assertEqual(status("1990-12-28", official), "official-variant")
        self.assertEqual(status("1990-12-28", official + "多字"), "quote-mismatch")
        self.assertEqual(status("1990-12-28", "其他文字"), "quote-mismatch")
        self.assertEqual(status("2025-01-01", official), "quote-mismatch")

    def test_continuation_before_printed_items_does_not_renumber_them(self):
        ports = "出境入境的机场、港口、火车站和其他边境口岸"
        groups = paragraphs(f"导语：\n（一）甲；\n（二）乙，\n乙的续行；\n（三）丙；\n（四）{ports}。")
        self.assertEqual(len(groups), 2)
        self.assertEqual(check(cite("2.2", ports), ["1", "2"], groups)[0], "missing-item")
        self.assertEqual(check(cite("2.4", ports), ["1", "2"], groups)[0], "ok")
        duplicate = paragraphs("导语：\n（一）甲；\n（一）乙。")
        self.assertEqual(check(cite("1.1", "甲"), ["1"], duplicate)[0], "missing-item")

    def test_cli_distinguishes_unverified_positions_variants_and_missing_pages(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            for directory in ("CnLawNational/S", "CnLaw", "法律"):
                (root / directory).mkdir(parents=True)
            (root / "CnLawNational/S/demo.lean").write_text(
                'def s_8 : Sec := ⟨"cn_02_020#art8", "cn_02_020", 8, .inForce, '
                '[("1", .inForce), ("2", .inForce)], [], "法律/第008条.md", 1, 0, []⟩',
                encoding="utf-8")
            page = root / "法律/第008条.md"

            def run(path, quote, code, status):
                (root / "CnLaw/demo.lean").write_text(
                    f'⟨.registered "cn_02_020", "1990-12-28", 8, "{path}"⟩, "{quote}"',
                    encoding="utf-8")
                output = io.StringIO()
                with patch.object(audit, "ROOT", root), redirect_stdout(output):
                    self.assertEqual(audit.main(["--mirror", temp]), code)
                self.assertIn(f"{status} 1", output.getvalue())

            page.write_text(TEXT, encoding="utf-8")
            run("1.2", "（二）未公告的。", 0, "ok")
            page.write_text(TEXT + "\n补行", encoding="utf-8")
            run("1.2", "（一）未备案的；", 1, "ambiguous-position")
            run("1.99", "未备案", 1, "ambiguous-position")
            page.write_text("前款\n向保存国交存核准书的手续。", encoding="utf-8")
            run("2", "向保存国交存该核准书的手续。", 0, "official-variant")
            run("2", "向保存国交存该核准书的手续！", 1, "quote-mismatch")
            run("2", "完全错误", 1, "quote-mismatch")
            page.write_text("", encoding="utf-8")
            run("2", "交存核准书", 1, "missing-source")
            page.unlink()
            run("2", "交存核准书", 1, "missing-source")

    def test_single_character_difference_is_reported(self):
        self.assertEqual(self.status("2", "前款规定期限为“三十日”。"), "quote-mismatch")

    def test_wrong_paragraph_or_item_is_reported(self):
        self.assertEqual(self.status("2", "（一）未备案的；"), "wrong-position")
        self.assertEqual(self.status("1.1", "（二）未公告的。"), "wrong-position")
        self.assertEqual(self.status("1.3", "（二）未公告的。"), "missing-item")
        self.assertEqual(self.status("3", "前款规定的期限"), "missing-paragraph")

    def test_path_format(self):
        for path in ("1-1", "1（三）", "1-2", "第一款"):
            self.assertEqual(self.status(path, "未备案"), "path-format")

    def test_missing_evidence_is_not_a_pass(self):
        self.assertEqual(check(cite("1", None), ["1"], paragraphs(TEXT))[0], "not-compared")
        self.assertEqual(check(cite("1", "任意"), ["1"], None)[0], "missing-source")


if __name__ == "__main__":
    unittest.main()
