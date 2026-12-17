"""No external Git refs or imported opinions required."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import incremental_review as ir


def preview(*ids):
    rows = []
    for qid in ids:
        question = dict(id=qid, key="v1", edition="same", dep="demo", title=qid, quote="甲乙")
        point = dict(id="scope", prompt="范围", anchors=[dict(field="quote", start=1, quote="乙")])
        manifest = dict(id=qid, key="v1", edition="same", demo=True,
                        schema=ir.t01.POINTS_SCHEMA, points=[point])
        rows.append(dict(question=question, manifest=manifest, pointKeys={"scope": ir.t01.point_key(point)}))
    return dict(schema="formalization-preview/1", sourceRef="same", groups=[dict(reviewQuestions=rows)])


class ReplayTests(unittest.TestCase):
    def setUp(self):
        self.db = ir.cache(":memory:")
        self.addCleanup(self.db.close)
        self.previous = {}

    def step(self, doc, checker="t01", audit=False):
        self.previous, report = ir.replay(self.db, doc, ir.digest("fixture", doc), checker,
                                          self.previous, audit=audit)
        return report

    def test_selective_execution_and_return_to_old_version(self):
        a = preview("first", "second")
        b = preview("second", "first", "third")
        changed = b["groups"][0]["reviewQuestions"][1]
        changed["question"]["key"] = changed["manifest"]["key"] = "v2"
        with patch.object(ir.t01, "validate", wraps=ir.t01.validate) as check:
            original = self.step(a)
            self.assertEqual(check.call_count, 2)
            report = self.step(b)
            self.assertEqual(check.call_count, 4)
            self.assertEqual([(t["question"], t["change"], t["action"]) for t in report["tasks"]],
                             [("first", "changed", "run"), ("second", "unchanged", "reuse"),
                              ("third", "added", "run")])
            self.assertEqual(report["tasks"][0]["pointKey"], original["tasks"][0]["pointKey"])
            back = self.step(a)
            self.assertEqual(check.call_count, 4)
            self.assertEqual(back["removed"], [("third", "scope")])
            self.assertEqual(back["summary"]["reuse"], 2)
            self.assertEqual([t["result"] for t in original["tasks"]], [t["result"] for t in back["tasks"]])
            self.assertEqual(self.step(a, audit=True)["summary"]["audited"], 2)
            self.assertEqual(check.call_count, 6)

    def test_checker_packet_edition_and_manifest_are_dependencies(self):
        doc = preview("q")
        row = doc["groups"][0]["reviewQuestions"][0]
        self.step(doc)
        row["question"]["title"] = "changed"
        self.assertEqual(self.step(doc)["summary"]["run"], 1)
        doc["sourceRef"] = row["manifest"]["edition"] = row["question"]["edition"] = "new"
        self.assertEqual(self.step(doc)["summary"]["run"], 1)
        point = dict(row["manifest"]["points"][0], id="other")
        row["manifest"]["points"].append(point)
        row["pointKeys"]["other"] = ir.t01.point_key(point)
        self.assertEqual(self.step(doc)["summary"]["run"], 2)
        self.assertEqual(self.step(doc, checker="v2")["summary"]["run"], 2)

    def test_warm_cache_cannot_skip_preflight(self):
        doc = preview("q")
        self.step(doc)
        for field in ("demo", "id", "key", "anchor", "pointKeys", "duplicate", "empty"):
            with self.subTest(field=field), self.assertRaises(ValueError):
                bad = deepcopy(doc)
                rows = bad["groups"][0]["reviewQuestions"]
                if field == "anchor":
                    rows[0]["manifest"]["points"][0]["anchors"][0]["start"] = 0
                elif field == "pointKeys":
                    rows[0][field]["scope"] = "invented"
                elif field == "duplicate":
                    rows.append(rows[0])
                elif field == "empty":
                    rows.clear()
                else:
                    rows[0]["manifest"][field] = False if field == "demo" else "other"
                self.step(bad)

    def test_reject_changed_pinned_blob(self):
        with patch.object(ir.subprocess, "check_output", return_value=b"{}"):
            with self.assertRaisesRegex(ValueError, "digest"):
                ir.read_pin("A")

    def test_failed_batch_leaves_no_partial_receipts(self):
        with patch.object(ir, "probe", side_effect=[{}, ValueError("failed")]):
            with self.assertRaisesRegex(ValueError, "failed"):
                self.step(preview("a", "b"))
        self.assertEqual(self.step(preview("a", "b"))["summary"]["run"], 2)

    def test_corrupt_receipt_fails_closed(self):
        doc = preview("q")
        self.step(doc)
        with self.db:
            self.db.execute("UPDATE replay_v1 SET result='{}'")
        with self.assertRaisesRegex(ValueError, "corrupt"):
            self.step(doc)

    def test_full_replay_detects_inconsistent_verifier(self):
        doc = preview("q")
        self.step(doc)
        with patch.object(ir, "probe", return_value={}):
            with self.assertRaisesRegex(ValueError, "mismatch"):
                self.step(doc, audit=True)


if __name__ == "__main__":
    unittest.main()
