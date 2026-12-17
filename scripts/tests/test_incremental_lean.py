"""Fault injection and frozen trace overlap, without launching Lean or any model."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import benchmark_lean_replay as bench
import incremental_lean as lean
import replay_cache
import semantic_agent_runtime as rt


class LeanReplayTests(unittest.TestCase):
    def setUp(self):
        self.tasks = lean.spec.catalog("holdout")
        self.checkers = dict.fromkeys(self.tasks, "env")
        self.states = lean.traces()
        self.db = replay_cache.cache(":memory:")
        self.addCleanup(self.db.close)
        self.state = self.states[lean.AGENTS[0]]
        self.answers = {(e["task"], rt.encode(e["answer"]["proposal"])): e["verdict"]
                        for state in self.states.values() for e in state["events"]}

    def judge(self, target, answer):
        return self.answers[target.fn, rt.encode(answer["proposal"])]

    def test_three_producers_share_only_identical_proposals(self):
        with patch.object(rt, "verdict", side_effect=self.judge) as judge:
            for name, n, hits in zip((*lean.AGENTS, lean.AGENTS[0]), (15, 14, 15, 15), (0, 11, 7, 15)):
                rows = lean.execute(self.tasks, self.states[name], self.checkers, self.db)
                self.assertEqual(len(rows), n)
                self.assertEqual(sum(r["action"] == "reuse" for r in rows), hits)
            self.assertEqual(judge.call_count, 26)
            lean.execute(self.tasks, self.state, dict.fromkeys(self.tasks, "other"), self.db)
            self.assertEqual(judge.call_count, 41)
            lean.execute(self.tasks, self.state, self.checkers, None)
            self.assertEqual(judge.call_count, 56)

    def test_task_version_and_target_are_part_of_identity(self):
        task = next(iter(self.tasks.values()))
        proposal = dict(op="le", cut=1)
        key = lean.identity("env", task, proposal)
        for change in (dict(task_version=2), dict(target=dict(task["target"], source_sha256="changed"))):
            self.assertNotEqual(key, lean.identity("env", dict(task, **change), proposal))
            with self.assertRaisesRegex(ValueError, "drift"):
                lean.spec.validate([dict(t, **change) if t == task else t for t in self.tasks.values()],
                                   self.tasks)

    def test_lean_failure_rolls_back_completed_probe(self):
        with patch.object(rt, "verdict", side_effect=[self.state["events"][0]["verdict"],
                                                       RuntimeError("Lean failed")]):
            with self.assertRaisesRegex(RuntimeError, "Lean failed"):
                lean.execute(self.tasks, self.state, self.checkers, self.db)
        self.assertEqual(self.db.execute("SELECT count(*) FROM replay_v1").fetchone()[0], 0)

    def test_incorrect_proof_with_valid_checksum_rejected(self):
        with patch.object(rt, "verdict", side_effect=self.judge):
            row = lean.execute(self.tasks, self.state, self.checkers, self.db)[0]
        forged = rt.encode(dict(row["verdict"], proof="different proof"))
        signature = replay_cache.checksum(row["key"], row["origin"], forged)
        with self.db:
            self.db.execute("UPDATE replay_v1 SET result=?, checksum=? WHERE task=?",
                            (forged, signature, row["key"]))
        with self.assertRaisesRegex(ValueError, "frozen verdict mismatch"):
            lean.execute(self.tasks, self.state, self.checkers, self.db)

    def test_changed_frozen_input_fails_before_lean(self):
        self.state["events"][0]["answer"]["proposal"]["cut"] += 1
        with patch.object(lean.frozen, "traces", return_value=self.states.items()):
            with self.assertRaisesRegex(ValueError, "changed traces"):
                lean.traces()

    def test_oracle_counts_wrong_witness_and_rejects_misalignment(self):
        with patch.object(rt, "verdict", side_effect=self.judge):
            fresh = dict(records=lean.execute(self.tasks, self.state, self.checkers, None))
        actual = deepcopy(fresh)
        item = actual["records"][0]
        item["action"] = "reuse"
        item["verdict"]["x"] += 1
        self.assertEqual(bench.compare(fresh, actual), dict(requests=15, hits=1, wrong_hits=1))
        item["task_id"] = "wrong"
        with self.assertRaisesRegex(ValueError, "wrong job"):
            bench.compare(fresh, actual)

    def test_summary_uses_hit_denominator_and_complete_paired_trials(self):
        rows = []
        with patch.object(rt, "verdict", side_effect=self.judge):
            for i, agent in enumerate((*lean.AGENTS, lean.AGENTS[0]), 1):
                state = self.states[agent]
                full = dict(agent=agent, records=lean.execute(self.tasks, state, self.checkers, None))
                cached = dict(agent=agent, records=lean.execute(self.tasks, state, self.checkers, self.db))
                rows.append(dict(trial=1, step=i, full_ns=100, cached_ns=50, full=full, cached=cached,
                                 **bench.compare(full, cached)))
        report = bench.summarize(rows)
        self.assertIsNone(report["cold"]["wrong_hit_rate"])
        self.assertEqual(report["cross_agent"]["hit_rate"], 18 / 29)
        self.assertEqual(report["total"]["paired_median_saving"], 0.5)
        self.assertEqual(report["total"]["wrong_hit_rate"], 0)
        with self.assertRaisesRegex(ValueError, "incomplete trials"):
            bench.summarize(rows[:-1])
        rows[-1]["hits"] = 0
        with self.assertRaisesRegex(ValueError, "incorrect counts"):
            bench.summarize(rows)


if __name__ == "__main__":
    unittest.main()
