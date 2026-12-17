"""Hand-checkable, offline tests for the exact Norm evaluator."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

from norm_gold_eval import CorpusIndex, evaluate


def lines(rows):
    return [json.dumps(row, ensure_ascii=False) for row in rows]


class NormGoldEvalTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.index = CorpusIndex()
        # Independent test annotations, not labels inferred from pilot predictions.
        # 劳动合同法（2012 年修正）第五十条第一款，2013-07-01 起施行。
        law = "labor_contract_law"
        source = dict(corpus=law, sha256=cls.index.meta[law]["sha256"], article=50, path=[1])
        quote = cls.index.parsed[law][50].paragraphs[0].text
        common = dict(schema="cnlaw.norm.v1", as_of="2025-09-01", source=source, refs=[],
                      kind="duty", who="用人单位", quote=quote)
        gold = dict(common, model="hand-labelled-test", prompt="test-guideline-1")
        cls.certificate = dict(gold, what="出具解除或者终止劳动合同的证明", when="解除或者终止劳动合同时")
        cls.transfer = dict(gold, what="为劳动者办理档案和社会保险关系转移手续", when="十五日内")
        prediction = dict(common, model="test-system", prompt="test-prompt")
        cls.a = dict(prediction, what="出具解除或者终止劳动合同的证明", when="解除或者终止劳动合同时")
        cls.b = dict(prediction, what="为劳动者办理档案和社会保险关系转移手续", when="十五日内")

    def score(self, gold, predictions):
        return evaluate(lines(gold), lines(predictions), self.index)

    def counts(self, report, tp, fp, fn):
        self.assertEqual((report["tp"], report["fp"], report["fn"]), (tp, fp, fn))
        self.assertEqual(report["precision"]["denominator"], tp + fp)
        self.assertEqual(report["recall"]["denominator"], tp + fn)

    def test_same_quote_two_duties_and_reversed_inputs(self):
        for gold in ([self.certificate, self.transfer], [self.transfer, self.certificate]):
            for predictions in ([self.a, self.b], [self.b, self.a]):
                with self.subTest(gold=gold[0]["what"], prediction=predictions[0]["what"]):
                    report = self.score(gold, predictions)
                    self.counts(report, 2, 0, 0)
                    self.assertEqual(len(report["positions"]), 1)
                    matches = report["positions"][0]["matches"]
                    self.assertEqual({m["gold_line"] for m in matches}, {1, 2})
                    self.assertEqual({m["prediction_line"] for m in matches}, {1, 2})
                    for m in matches:
                        self.assertEqual(gold[m["gold_line"] - 1]["what"],
                                         predictions[m["prediction_line"] - 1]["what"])

    def test_one_hit_two_extras_one_miss_and_physical_lines(self):
        # A, B versus A, A, B without its time limit. No partial credit for B.
        gold = lines([self.certificate, self.transfer])
        wrong = dict(self.b, when="")
        dup = dict(self.a, model="second-run", cond=[], amt="", source=dict(self.a["source"], suffix=0))
        for predictions in ([self.a, dup, wrong], [wrong, dup, self.a]):
            report = evaluate(["\n", *gold], ["", *lines(predictions)], self.index)
            self.counts(report, 1, 2, 1)
            self.assertEqual(report["precision"], dict(numerator=1, denominator=3, value="1/3"))
            self.assertEqual(report["recall"], dict(numerator=1, denominator=2, value="1/2"))
            pos = report["positions"][0]
            first, repeated, mismatch = (2, 3, 4) if predictions[0] == self.a else (3, 4, 2)
            self.assertEqual(pos["matches"], [dict(gold_line=2, prediction_line=first)])
            self.assertCountEqual(pos["false_positives"], [
                dict(prediction_line=repeated, first_line=first, reason="duplicate_prediction"),
                dict(prediction_line=mismatch, reason="field_mismatch", compare_gold_line=3, fields=["when"]),
            ])
            self.assertEqual(pos["false_negatives"], [
                dict(gold_line=3, reason="field_mismatch", compare_prediction_line=mismatch, fields=["when"])
            ])

    def test_duplicate_cannot_cover_a_different_duty(self):
        result = self.score([self.certificate, self.transfer], [self.a, self.a])
        self.counts(result, 1, 1, 1)
        pos = result["positions"][0]
        self.assertEqual(pos["false_negatives"], [dict(gold_line=2, reason="no_remaining_prediction")])
        self.assertEqual(pos["false_positives"][0]["reason"], "duplicate_prediction")
        self.counts(self.score([self.certificate], [self.b, self.b]), 0, 2, 1)
        self.counts(self.score([self.certificate], [self.b, self.a]), 1, 1, 0)

    def test_all_rule_fields_are_significant(self):
        for field, value in dict(kind="permission", who="劳动者", what=self.a["what"] + " ",
                                 quote=self.a["quote"][:-1], when="", amt="x", scope="x",
                                 cond=["x"], exc=["x"], external_facts=["x"], refs=[self.a["source"]]).items():
            with self.subTest(field=field):
                report = self.score([self.certificate], [dict(self.a, **{field: value})])
                self.counts(report, 0, 1, 1)
                self.assertEqual(report["positions"][0]["false_positives"][0]["fields"], [field])

    def test_lists_and_full_reference_positions(self):
        item = dict(self.a["source"], article=14, path=[2, 3])
        gold = dict(self.certificate, cond=["a", "b"], refs=[item])
        p = dict(self.a, cond=["a", "b"], refs=[dict(item, suffix=0)])
        self.counts(self.score([gold], [p]), 1, 0, 0)
        for change in (dict(cond=["b", "a"]), dict(cond=["a", "b", "b"]),
                       dict(refs=[dict(item, path=[2, 1])])):
            self.counts(self.score([gold], [dict(p, **change)]), 0, 1, 1)

    def test_valid_but_different_dates_versions_and_paths_never_match(self):
        old = "labor_contract_law_2007"
        old_source = dict(self.a["source"], corpus=old, sha256=self.index.meta[old]["sha256"])
        for prediction in (dict(self.a, as_of="2013-06-30", source=old_source),
                           dict(self.a, as_of="2025-09-02"),
                           dict(self.a, source=dict(self.a["source"], path=[]))):
            report = self.score([self.certificate], [prediction])
            self.counts(report, 0, 1, 1)
            self.assertEqual(len(report["positions"]), 2)
            self.assertEqual({row["reason"] for pos in report["positions"]
                              for row in pos["false_positives"] + pos["false_negatives"]},
                             {"no_gold_at_position", "no_prediction_at_position"})

    def test_paragraph_and_item_are_distinct_with_the_same_verbatim_quote(self):
        fixture = ROOT / "scripts/tests/fixtures/norm_candidates.jsonl"
        gold = json.loads(fixture.read_bytes().splitlines()[1])
        self.assertEqual(gold["source"]["path"], [2, 3])
        prediction = dict(gold, model="test-system", source=dict(gold["source"], path=[2]))
        report = self.score([gold], [prediction])
        self.counts(report, 0, 1, 1)
        self.assertEqual([p["source"]["path"] for p in report["positions"]], [[2], [2, 3]])

    def test_empty_inputs_and_zero_denominators(self):
        for gold, predictions in (([], []), ([self.certificate], []), ([], [self.a])):
            result = self.score(gold, predictions)
            self.counts(result, 0, len(predictions), len(gold))
            self.assertEqual(result["precision"]["value"], "0" if predictions else None)
            self.assertEqual(result["recall"]["value"], "0" if gold else None)

    def test_no_scores_for_invalid_rows_on_either_side(self):
        source = self.a["source"]
        for change, code in [
            (dict(source=dict(source, sha256="0" * 64)), "wrong_snapshot"),
            (dict(source=dict(source, corpus="unknown")), "unknown_corpus"),
            (dict(source=dict(source, article=999)), "missing_path"),
            (dict(source=dict(source, suffix=1)), "missing_path"),
            (dict(source=dict(source, path=[1, 1])), "missing_path"),
            (dict(source=dict(source, path=[True])), "invalid_integer"),
            (dict(as_of="2013-06-30"), "not_yet_effective"),
            (dict(as_of="2025-02-29"), "invalid_date"),
            (dict(quote="x"), "quote_mismatch"),
            (dict(refs=[dict(source, path=[4])]), "missing_path"),
            (dict(kind="invalid"), "unknown_kind"),
            (dict(cond="x"), "expected_list"),
        ]:
            with self.subTest(change=change):
                report = self.score([self.transfer, dict(self.certificate, **change)],
                                    [dict(self.a, **change), self.b])
                self.assertEqual(set(report), {"errors"})
                self.assertEqual([(e["side"], e["line"], e["code"]) for e in report["errors"]],
                                 [("gold", 2, code), ("prediction", 1, code)])

    def test_bad_json_missing_fields_and_duplicate_gold(self):
        incomplete = dict(self.a)
        del incomplete["what"]
        gold = lines([self.certificate, dict(self.certificate, scope="", prompt="other")])
        bad = [b"\xff", b"{", b'{"who":"x","who":"y"}', b"[]", *lines([incomplete]),
               lines([self.a])[0].encode("utf-16")]
        errors = evaluate(gold, bad, self.index)["errors"]
        self.assertEqual(errors[0], dict(side="gold", line=2, field="rule", code="duplicate_gold", first_line=1))
        self.assertEqual([e["code"] for e in errors[1:]], ["invalid_utf8", "invalid_json", "duplicate_key",
                                                          "expected_object", "missing_field", "invalid_utf8"])
        self.assertEqual(errors[-2]["field"], "rule.what")

    def test_pilot_is_accepted_only_as_predictions(self):
        pilot = (ROOT / "results/norm_pilot/gemini_flash_pilot.jsonl").read_bytes().splitlines()
        # Compatibility only. No human benchmark or accuracy claim for these rows.
        self.counts(evaluate([], pilot, self.index), 0, 39, 0)
        errors = evaluate(pilot[:1], [], self.index)["errors"]
        self.assertEqual(errors, [dict(side="gold", line=1, field="model", code="expected_hand_label")])

    def test_by_kind_misclassification_and_duplicate(self):
        gold = [self.certificate, self.transfer]
        predictions = [self.a, self.a, dict(self.b, kind="permission")]
        normal = self.score(gold, predictions)
        self.assertNotIn("by_kind", normal)
        report = evaluate(lines(gold), lines(predictions), self.index, by_kind=True)
        self.assertEqual(report["scope"], "all_input_rows_by_kind")
        reordered = evaluate(lines(gold[::-1]), lines(predictions[::-1]), self.index, by_kind=True)
        self.assertEqual(report, reordered)
        duty, permission = (report["by_kind"][k] for k in ("duty", "permission"))
        self.counts(duty, 1, 1, 1)
        self.counts(permission, 0, 1, 0)
        self.assertEqual(duty["f1"]["value"], "1/2")
        self.assertIsNone(permission["recall"]["value"])
        self.assertEqual(report["micro"]["f1"]["value"], "2/5")
        self.assertEqual(report["macro_f1"], "1/4")
        for name in ("tp", "fp", "fn"):
            self.assertEqual(report["micro"][name], normal[name])
            self.assertEqual(sum(v[name] for v in report["by_kind"].values()), normal[name])

    def test_by_kind_scope_and_empty_inputs(self):
        wrong_date = dict(self.a, as_of="2025-09-02")
        for gold, predictions, counts in (([self.certificate], [wrong_date], (0, 1, 1)),
                                          ([self.certificate], [], (0, 0, 1)),
                                          ([], [self.a, self.a], (0, 2, 0))):
            with self.subTest(counts=counts):
                result = evaluate(lines(gold), lines(predictions), self.index, by_kind=True)
                self.counts(result["by_kind"]["duty"], *counts)
                self.assertEqual(result["macro_f1"], "0")
        empty = evaluate([], [], self.index, by_kind=True)
        self.assertEqual(empty["by_kind"], {})
        self.assertIsNone(empty["micro"]["f1"]["value"])
        self.assertIsNone(empty["macro_f1"])

    def test_by_kind_cli_and_invalid_inputs(self):
        with tempfile.TemporaryDirectory() as tmp:
            gold = Path(tmp) / "gold.jsonl"
            predictions = Path(tmp) / "predictions.jsonl"
            gold.write_text(lines([self.certificate])[0], encoding="utf-8")
            cmd = [sys.executable, str(ROOT / "scripts/norm_gold_eval.py"), "--by-kind",
                   "--gold", str(gold), "--predictions", str(predictions)]
            for data, status in ((lines([self.a])[0], 0), ("{", 1)):
                predictions.write_text(data, encoding="utf-8")
                proc = subprocess.run(cmd, capture_output=True)
                self.assertEqual(proc.returncode, status, proc.stderr)
                result = json.loads(proc.stdout)
                if status:
                    self.assertEqual(set(result), {"errors"})
                else:
                    self.assertEqual(result["by_kind"]["duty"]["f1"]["value"], "1")

    def test_cli_writes_only_stdout_and_fails_closed(self):
        with tempfile.TemporaryDirectory() as tmp:
            gold = Path(tmp) / "gold.jsonl"
            predictions = Path(tmp) / "predictions.jsonl"
            gold.write_text("\n".join(lines([self.certificate, self.transfer])), encoding="utf-8")
            cmd = [sys.executable, "-B", str(ROOT / "scripts/norm_gold_eval.py"),
                   "--gold", str(gold), "--predictions", str(predictions)]
            # A duplicate key must survive both JSON decoding and a legacy console encoding.
            duplicate = '{"中文😀":0,"中文😀":1}'
            for data, status in ((lines([self.b])[0], 0), (duplicate, 1)):
                predictions.write_text(data, encoding="utf-8")
                before = {p: p.read_bytes() for p in Path(tmp).iterdir()}
                proc = subprocess.run(cmd, cwd=tmp, capture_output=True,
                                      env={**os.environ, "PYTHONIOENCODING": "gbk"})
                self.assertEqual(proc.returncode, status, proc.stderr)
                result = json.loads(proc.stdout)
                if status:
                    self.assertEqual(result, {"errors": [
                        dict(side="prediction", line=1, field="中文😀", code="duplicate_key")
                    ]})
                else:
                    self.counts(result, 1, 0, 1)
                self.assertEqual({p: p.read_bytes() for p in Path(tmp).iterdir()}, before)


if __name__ == "__main__":
    unittest.main()
