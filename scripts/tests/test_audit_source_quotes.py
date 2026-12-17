"""scripts/verification/audit_source_quotes.py 的离线回归，不需要镜像。"""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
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
        self.assertEqual(check(cite("1", "任意"), ["1"], None)[0], "not-compared")


if __name__ == "__main__":
    unittest.main()
