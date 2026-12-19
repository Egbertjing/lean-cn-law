"""Offline checks on the frozen reference, without any prediction inputs."""
from __future__ import annotations

import json
from pathlib import Path
import re
import sys
import unittest
from collections import Counter
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import element_reference as ref  # noqa: E402


class ElementReferenceTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = [json.loads(s) for s in ref.SOURCE.read_text(encoding="utf8").splitlines()]
        cls.bare = [{k: v for k, v in r.items() if k not in ("kind_origin", "fields")}
                    for r in cls.rows]
        cls.core = [r for r in cls.rows if r["split"] == "core"]
        cls.extra = [r for r in cls.rows if r["split"] == "supplement"]
        cls.index = json.loads(ref.INDEX.read_text(encoding="utf8"))["statutes"]
        cls.by_article = {(r["law_id"], r["article"]): r for r in cls.rows}

    def test_sampling_frame(self):
        self.assertEqual(len(self.by_article), len(self.rows))
        self.assertEqual(len(self.core), 1800)
        self.assertEqual(len({r["law_id"] for r in self.core}), 15)
        self.assertEqual(len(self.extra), 130)
        self.assertEqual(len(self.rows), len(self.core) + len(self.extra))
        self.assertEqual({r["law_id"][:5] for r in self.extra}, {s["law_id"][:5] for s in self.index})
        self.assertIn(("cn_08_001", "17-1"), self.by_article)
        self.assertEqual(Counter(r["kind_origin"] for r in self.core),
                         {"ai_source_reading": 482, "rule": 1318})
        self.assertEqual(ref.sample(self.bare[::-1]), self.bare)

    def test_regeneration_rejects_a_changed_sample_before_labeling(self):
        reduced = self.bare.copy()
        reduced.remove(next(r for r in reduced if r["split"] == "supplement"))
        with (
            patch.object(sys, "argv", ["element_reference.py", "--mirror", ".", "--check"]),
            patch.object(ref, "candidates", return_value=reduced),
            patch.object(ref, "label") as label,
        ):
            with self.assertRaisesRegex(ValueError, "sample_drift supplement"):
                ref.main()
            label.assert_not_called()

    def test_every_core_text_matches_local_corpus_and_generated_paragraph(self):
        local = ref.deep_paragraphs(self.index)
        source = {}
        for (law, article, para), (p, corpus_id, file) in local.items():
            source[law, str(article).replace("_", "-"), para] = (p, corpus_id, file)
        # Structural Sec anchors only. No normative extraction code or files.
        declarations = {}
        sec = re.compile(r'id := "(\w+)#art([\d_]+)"[^}]*?subs := \[(.*?)\]', re.S)
        departments = {s["department_en"] for s in self.index}
        for department in departments:
            for path in (ref.ROOT / "CnLaw/Generated" / department).rglob("*.lean"):
                for m in sec.finditer(path.read_text(encoding="utf8")):
                    declarations[m[1], m[2]] = m[3]
        for r in self.core:
            key = (r["law_id"], r["article"], r["para"])
            p, corpus_id, file = source[key]
            self.assertFalse(p.items, key)
            self.assertEqual((r["text"], r["corpus_id"], r["corpus_path"], r["corpus_line"]),
                             (p.text, corpus_id, file, p.line_no), key)
            self.assertIn(f'("{p.para_no}", Status.inForce)',
                          declarations[corpus_id, r["article"].replace("-", "_")], key)

    def test_labels_are_unique_grounded_spans_or_kernel_modalities(self):
        kernel = (ref.ROOT / "CnLaw/Kernel/Norm.lean").read_text(encoding="utf8")
        kinds = set(re.findall(r"^  \| (\w+)\s+--", kernel.split("deriving", 1)[0], re.M))
        for r in self.rows:
            self.assertGreater(r["para"], 0)
            self.assertGreater(r["line"], 0)
            self.assertRegex(r["article"], r"^[1-9]\d*(?:-[1-9]\d*)?$")
            self.assertTrue(r["fields"]["kind"])
            self.assertLessEqual(set(r["fields"]), set(ref.FIELDS))
            for field, labels in r["fields"].items():
                self.assertIsInstance(labels, list)
                self.assertEqual(len(labels), len(set(labels)))
                for label in labels:
                    self.assertTrue(label.strip())
                    self.assertIn(label, kinds if field == "kind" else r["text"])

    def test_relabel_without_mirror_and_reject_stale_reading(self):
        samples = [dict(r) for r in self.bare]
        self.assertEqual(ref.label([dict(r) for r in self.bare]), self.rows)
        row = next(r for r in samples if (r["law_id"], r["article"]) == ("cn_03_001", "318"))
        row["text"] = row["text"].rstrip("。")
        with self.assertRaisesRegex(ValueError, "fresh source reading"):
            ref.label(samples)

    def test_refusal_to_bear_liability_is_not_an_exemption(self):
        refusal = self.by_article["cn_03_001", "1000"]["text"]
        exemption = "因正当防卫造成损害的，不承担民事责任。"
        self.assertNotIn("exemption", ref.annotate(refusal)["kind"])
        self.assertIn("exemption", ref.annotate(exemption)["kind"])
        self.assertIn("exemption", ref.annotate(refusal + exemption)["kind"])

    def test_multivalue_fields_boundaries_and_abstention(self):
        fields = self.by_article["cn_03_007", "250"]["fields"]
        self.assertEqual(fields["amt"], ["百分之五以上百分之十五以下", "五万元以上二百万元以下",
                                         "三万元以上三十万元以下"])
        self.assertEqual(self.by_article["cn_03_001", "240"]["fields"]["kind"], ["right"])
        self.assertEqual(self.by_article["cn_03_001", "318"]["fields"]["when"],
                         ["自发布招领公告之日起一年内"])
        self.assertEqual(self.by_article["cn_05_002", "12"]["fields"]["when"],
                         ["月度或者季度终了后十五日内", "次年三月三十一日前"])
        self.assertNotIn("when", self.by_article["cn_03_001", "201"]["fields"])
        self.assertEqual(self.by_article["cn_03_001", "201"]["fields"]["amt"], [])
        self.assertNotIn("exc", self.by_article["cn_03_001", "49"]["fields"])
        self.assertEqual(self.by_article["cn_04_026", "23"]["fields"]["exc"],
                         ["法律、行政法规另有规定的，从其规定"])


if __name__ == "__main__":
    unittest.main()
