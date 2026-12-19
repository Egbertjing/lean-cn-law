"""款内漏句检查的离线测试。条文取自固定镜像，规则按全国库现存记录缩写。

可选的真实镜像验收：
NORM_REVIEW_MIRROR=/path/china-law python -m unittest scripts.tests.test_national_norm_sentences
"""

from contextlib import redirect_stderr, redirect_stdout
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compile_national_norms import format_norm_expr
from parsers import Paragraph
from reporting import national_norm_sentences as tool

TAX = "纳税人排放应税大气污染物或者水污染物的浓度值低于国家和地方规定的污染物排放标准"
TAX_75 = TAX + "百分之三十的，减按百分之七十五征收环境保护税。"
TAX_50 = TAX + "百分之五十的，减按百分之五十征收环境保护税。"


def rule(quote, kind="duty", **fields):
    blank = dict(who="甲", what="", cond=[], exc=[], when="", amt="", scope="", refs=[])
    return {"kind": kind, **blank, **fields, "quote": quote}


class InspectTests(unittest.TestCase):
    def test_environmental_tax_article_13(self):
        paragraph = Paragraph(1, TAX_75 + TAX_50)
        first = rule(TAX_75, "exemption", what="减按百分之七十五征收环境保护税", amt="减按75%征收")
        [row] = tool.inspect(paragraph, [first])
        self.assertEqual(row, {"kind": "sentence", "text": TAX_50, "shares_old_key": ["exemption"],
                               "missing_numbers": ["1/2"], "restated": False})
        self.assertEqual(tool.inspect(paragraph, [first, rule(TAX_50, "exemption")]), [])

    def test_old_key_needs_forty_equal_characters(self):
        for size, expected in ((39, []), (40, ["duty"])):
            with self.subTest(size=size):
                head = "".join(chr(0x4E00 + i) for i in range(size))
                [row] = tool.inspect(Paragraph(1, f"{head}甲。{head}乙。"), [rule(f"{head}甲。")])
                self.assertEqual(row["shares_old_key"], expected)

    def test_different_sentence_is_not_attributed_to_the_old_key(self):
        kept = "管理人决定继续履行合同的，对方当事人应当履行；"
        lost = "管理人自破产申请受理之日起二个月内未通知对方当事人，或者自收到对方当事人催告之日起三十日内未答复的，视为解除合同。"
        [row] = tool.inspect(Paragraph(1, lost + kept), [rule(kept)])
        self.assertEqual((row["text"], row["shares_old_key"], row["missing_numbers"]), (lost, [], ["2个月", "30日"]))

    def test_item_behind_a_generic_condition(self):
        lead = "有下列情形之一，调解无效的，应当准予离婚："
        paragraph = Paragraph(3, lead, ["（四）因感情不和分居满二年；"])
        [row] = tool.inspect(paragraph, [rule(lead, cond=["有列举情形之一"])])
        self.assertEqual((row["kind"], row["missing_numbers"], row["restated"]), ("item", ["2年"], False))

    def test_item_restated_with_arabic_numerals(self):
        lead = "有下列情形之一的，用人单位应当按照下列标准支付工资报酬："
        item = "（一）安排劳动者延长工作时间的，支付不低于工资的百分之一百五十的工资报酬；"
        fields = dict(what="支付工资报酬", cond=["安排劳动者延长工作时间"])
        [good] = tool.inspect(Paragraph(1, lead, [item]), [rule(lead, amt="支付不低于工资的150%", **fields)])
        self.assertEqual((good["missing_numbers"], good["restated"]), ([], True))
        [wrong] = tool.inspect(Paragraph(1, lead, [item]), [rule(lead, amt="支付不低于工资的15%", **fields)])
        self.assertEqual((wrong["missing_numbers"], wrong["restated"]), (["3/2"], False))

    def test_partly_quoted_sentence_is_not_listed(self):
        self.assertEqual(tool.inspect(Paragraph(1, "甲应当在三日内通知乙，并公告。"), [rule("甲应当在三日内")]), [])

    def test_repeated_sentence_is_covered_at_every_position(self):
        self.assertEqual(tool.inspect(Paragraph(1, "甲应当通知乙。丙可以异议。甲应当通知乙。"),
                                      [rule("甲应当通知乙。"), rule("丙可以异议")]), [])

    def test_quote_may_span_sentences_and_ignore_whitespace(self):
        paragraph = Paragraph(1, "甲应当通知乙：", ["（一）三日内；", "（二）书面。"])
        self.assertEqual(tool.inspect(paragraph, [rule("甲应当通知乙：\n（一） 三日内；（二）书面。")]), [])

    def test_foreign_quote_is_rejected(self):
        for quote in ("丙应当通知乙", " "):
            with self.subTest(quote=quote), self.assertRaisesRegex(ValueError, "quote is not"):
                tool.inspect(Paragraph(1, "甲应当通知乙。"), [rule(quote)])


class NumberTests(unittest.TestCase):
    def test_equal_quantities(self):
        for left, right in (("百分之一百五十", "150%"), ("二十日", "20天"), ("三个月", "3个月"), ("两年", "2年"),
                            ("1.5万元", "15000元"), ("千分之五", "0.5%"), ("万分之五", "0.05%"),
                            ("五万元", "50000元"), ("五个工作日", "5工作日"), ("三分之二", "3分之2"), ("十名", "10人")):
            with self.subTest(left=left):
                self.assertEqual(tool.numbers(left), tool.numbers(right))
                self.assertEqual(len(tool.numbers(left)), 1)

    def test_distinct_quantities(self):
        for left, right in (("五日", "五个工作日"), ("三个月", "三年"), ("一倍", "一年")):
            with self.subTest(left=left):
                self.assertNotEqual(tool.numbers(left), tool.numbers(right))

    def test_ordinal_is_not_a_quantity(self):
        self.assertEqual(tool.numbers("善意第三人"), set())
        self.assertEqual(tool.numbers("第十五日"), set())

    def test_fields_do_not_join_into_a_quantity(self):
        self.assertEqual(tool.numbers(tool.field_text([rule("甲", what="三", when="年")])), set())


class ReadTests(unittest.TestCase):
    MODULES = {"CnLawNational.S.Demo.S001": "demo"}

    def read(self, *lines):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder, "CnLawNational/N/Demo/S001.lean")
            path.parent.mkdir(parents=True)
            path.write_text("\n".join(lines), encoding="utf-8")
            return tool.read_rules(Path(folder), self.MODULES)

    @staticmethod
    def line(body, section="13_1"):
        return f'def i_0 : Item := ⟨⟨CnLawNational.S.Demo.S001.s_{section}, "2", some 1⟩, [{body}], true⟩'

    def test_delimiters_inside_strings(self):
        rules = [rule("甲⟩, ⟨.duty, \"乙\"", cond=["a, b", "c⟩"]), rule("丙", "power")]
        found = self.read("-- header", self.line(", ".join(map(format_norm_expr, rules))))
        self.assertEqual(found, {("demo", "13_1", 2): rules})

    def test_bad_input(self):
        good = format_norm_expr(rule("甲"))
        cases = {
            "unsupported item": [self.line(good).replace("S001.s_", "S002.s_")],
            "duplicate position": [self.line(good)] * 2,
            "round-trip": [self.line(good.replace('", "', '"; "', 1))],
            "expected a generated Norm": [self.line(good + ", 1")],
        }
        for message, lines in cases.items():
            with self.subTest(message=message), self.assertRaisesRegex(ValueError, message):
                self.read(*lines)

    def test_rejects_wrong_paragraph_index_and_unknown_kind(self):
        line = self.line(format_norm_expr(rule("甲")))
        for bad in (line.replace("some 1", "some 0"), line.replace(".duty", ".bogus"),
                    line.replace('"2"', '"02"'), line.replace('"2"', '"２"')):
            with self.subTest(line=bad), self.assertRaises(ValueError):
                self.read(bad)

    def test_checked_sources_rejects_duplicate_identities_and_inconsistent_reports(self):
        index = json.loads((tool.ROOT / "reports/national_300_skeleton_index.json").read_bytes())
        coverage = json.loads((tool.ROOT / "reports/national_300_norm_coverage.json").read_bytes())
        catalog = json.loads((tool.ROOT / "corpus/catalog/mirror_8cfb75c.json").read_bytes())
        laws, sources = tool.checked_sources(index, coverage, catalog)
        self.assertEqual(laws, index["statutes"])
        self.assertEqual(sources, {row["path"]: row for row in catalog["instruments"]})

        first, second = index["statutes"][:2]
        first_id, second_id = first["law_id"], second["law_id"]
        with patch.dict(first, law_id=second_id), patch.dict(second, law_id=first_id), \
                self.assertRaises(ValueError):
            tool.checked_sources(index, coverage, catalog)
        totals = index["totals"]
        cases = [
            (second, field, first[field]) for field in ("law_id", "module", "mirror_path")
        ] + [
            (catalog["instruments"][1], "path", catalog["instruments"][0]["path"]),
            (coverage, "as_of_date", "2000-01-01"),
            (totals, "live_statutes", totals["live_statutes"] + 1),
            (totals, "paragraphs", totals["paragraphs"] + 1),
        ]
        for row, field, value in cases:
            with self.subTest(field=field), patch.dict(row, {field: value}), self.assertRaises(ValueError):
                tool.checked_sources(index, coverage, catalog)


class CommandTests(unittest.TestCase):
    def run_tool(self, mirror):
        raw, err = io.BytesIO(), io.StringIO()
        out = io.TextIOWrapper(raw, encoding="utf-8")
        with redirect_stdout(out), redirect_stderr(err):
            code = tool.main(["--mirror", str(mirror)])
        out.flush()
        return code, raw.getvalue(), err.getvalue()

    def test_missing_mirror_prints_no_partial_report(self):
        with tempfile.TemporaryDirectory() as folder:
            code, out, err = self.run_tool(folder)
        self.assertEqual((code, out), (1, b""))
        self.assertIn("mirror_unavailable", err)

    @unittest.skipUnless(os.environ.get("NORM_REVIEW_MIRROR"), "requires the pinned mirror")
    def test_pinned_mirror(self):
        code, out, err = self.run_tool(os.environ["NORM_REVIEW_MIRROR"])
        self.assertEqual((code, err), (0, ""))
        report = json.loads(out)
        totals = report["totals"]
        for kind in ("item", "sentence"):
            rows = [r for r in report["records"] if r["kind"] == kind]
            self.assertEqual(totals[kind]["unquoted"], len(rows))
            self.assertEqual(totals[kind]["missing_numbers"], sum(bool(r["missing_numbers"]) for r in rows))
        self.assertGreater(totals["segments"], totals["paragraphs"])


if __name__ == "__main__":
    unittest.main()
