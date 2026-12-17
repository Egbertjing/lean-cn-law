"""Regression controls for paired downstream records and isolated frozen replays."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import bench_execution_index as idx
import leanlawbench_tasks as spec


class PairTests(unittest.TestCase):
    def setUp(self):
        self.key = "semantic_mutation/example"
        self.context = dict(timeout=120, plan=dict(receipt=dict(records=[dict(task_id=self.key)])))
        local = dict(call=1, path="Root.lean", reason="passed")
        first = dict(call=2, path="First.lean", reason="downstream_proof_rejected", first_error_line=7)
        stop = dict(path="Second.lean", reason="protocol_stop")
        base = dict(checks=[local], status="baseline_passed", reason="passed", skipped=[], gaps=[])
        edit = dict(checks=[local, first], baseline="base-0", status=first["reason"],
                    reason=first["reason"], skipped=[stop], gaps=[])
        self.left = dict(run_id="left", downstream={}, counts={}, references={"example.json": "a"},
                         records={"base-0": base, "example": edit})
        self.right = deepcopy(self.left)
        self.right["run_id"] = "right"
        self.row = self.right["records"]["example"]

    def compare(self):
        return idx.compare((self.left, self.context), (self.right, self.context))

    def test_shifted_numbers_do_not_cascade(self):
        self.row["checks"][1]["call"] += 1
        self.assertEqual(self.compare()["changed"], [])
        self.row["checks"][1]["first_error_line"] += 1
        self.assertEqual(self.compare()["changed"], [self.key])

    def test_order_and_stop_reasons_are_observable(self):
        self.row["checks"].reverse()
        self.assertEqual(self.compare()["changed"], [self.key])
        self.row["checks"].reverse()
        self.row["skipped"][0]["reason"] = "timeout"
        diff = self.compare()["tasks"][0]["changes"]["mutation"]
        self.assertEqual(diff["first"]["skipped"][0]["reason"], "protocol_stop")
        self.assertEqual(diff["second"]["skipped"][0]["reason"], "timeout")

    def test_baseline_changes_and_agreeing_incomplete_runs(self):
        for report in (self.left, self.right):
            report["records"]["example"].update(status="incomplete", reason="baseline_failed", checks=[])
        self.assertEqual(self.compare()["changed"], [])
        self.assertEqual(self.compare()["incomplete"], [self.key])
        self.right["records"]["base-0"]["reason"] = "timeout"
        self.assertEqual(list(self.compare()["tasks"][0]["changes"]), ["baseline"])

    def test_reject_copied_run_and_budget_drift(self):
        with self.assertRaisesRegex(ValueError, "same run"):
            idx.compare((self.left, self.context), (self.left, self.context))
        with self.assertRaisesRegex(ValueError, "contexts"):
            idx.compare((self.left, self.context), (self.right, dict(self.context, timeout=60)))

    def test_recheck_manifest_binding(self):
        manifest = dict(context=self.context)
        run_id = spec.digest(manifest)
        with patch.object(idx.evidence, "verify_run", return_value=dict(run_id=run_id)), \
                patch.object(idx.evidence, "load", return_value=dict(manifest, run_id=run_id, extra=True)):
            with self.assertRaisesRegex(ValueError, "manifest changed"):
                idx.verified(None, None, None, Path("."))


class ReplayTests(unittest.TestCase):
    def setUp(self):
        tasks = spec.catalog("holdout")
        agent, state = next(idx.frozen.traces())
        trace = spec.digest(state)
        roots, nodes, records = {}, {}, []
        checker = spec.digest([spec.digest({}), "a" * 64])
        for event in state["events"]:
            name = "boundary/" + event["task"]
            task = tasks[name]
            target = task["target"]
            root = target["module"][:-5].replace("/", ".")
            roots[name] = root
            nodes[root] = dict(source=target["source_sha256"], digest="a" * 64)
            proposal = event["answer"]["proposal"]
            key = spec.digest([idx.REPLAY, checker, spec.digest(task), proposal])
            records.append(dict(task_id=name, task_sha256=spec.digest(task), action="run", origin=trace,
                                key=key, proposal=proposal, turn=event["turn"], verdict=event["verdict"]))
        self.report = dict(schema=idx.REPLAY, revision="b" * 40, environment={}, agent=agent,
                           trace_sha256=trace, receipt=spec.receipt("holdout", tasks),
                           graph=dict(roots=roots, nodes=nodes), records=records)

    def test_frozen_match_remains_reported(self):
        self.report["records"][0]["action"] = "reuse"
        result = idx.holdout(self.report)
        self.assertEqual(result["verification"], "reported")
        self.assertEqual(len({r["task_id"] for r in result["records"]}), 6)

    def test_reject_wrong_job_or_missing_event(self):
        for change in (dict(turn=True), dict(key="f" * 64), dict(origin="e" * 64), dict(verdict={})):
            report = deepcopy(self.report)
            report["records"][0].update(change)
            with self.assertRaises(ValueError):
                idx.holdout(report)
        self.report["records"].pop()
        with self.assertRaises(ValueError):
            idx.holdout(self.report)

    def test_disjoint_task_profiles(self):
        self.report["receipt"] = spec.receipt("mutation", spec.catalog("mutation"))
        with self.assertRaisesRegex(ValueError, "profile_drift"):
            idx.holdout(self.report)


if __name__ == "__main__":
    unittest.main()
