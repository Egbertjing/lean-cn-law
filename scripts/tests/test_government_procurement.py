"""Offline regressions for the procurement calculators and their published examples."""

import json
import unittest

from scripts.government_procurement import audit_replay, replay, replay_lean
from scripts.government_procurement.low_price_review import oracle


class GovernmentProcurementTests(unittest.TestCase):
    def test_scoring_fixtures_match_json_and_lean(self):
        rows = list(replay.fixtures())
        self.assertEqual(len(rows), 72)
        self.assertEqual(rows, json.loads(replay_lean.DATA.read_text(encoding="utf-8")))
        self.assertEqual(replay_lean.render(rows), replay_lean.OUTPUT.read_text(encoding="utf-8"))

    def test_low_price_scenarios(self):
        cases = json.loads(audit_replay.SOURCE.read_text(encoding="utf-8"))
        self.assertEqual(len(cases), 99)
        for case in cases:
            with self.subTest(case=case["key"]):
                self.assertEqual(oracle.evaluate(case["input"]), case["expected"])

    def test_strict_mean_threshold_blocks_ranking_until_review(self):
        # At 995 the mean is exactly 900. Raising that quote by one puts 450 below half.
        at_limit = oracle.evaluate(audit_replay.example(z=995))
        self.assertEqual(at_limit["stage"], "ranked")
        self.assertEqual(at_limit["pending"], [])

        pending = oracle.evaluate(audit_replay.example(z=996))
        self.assertEqual(pending["stage"], "review")
        self.assertEqual(pending["pending"], [1])
        self.assertEqual(pending["ranks"], [])

        rejected = oracle.evaluate(audit_replay.example(z=996, review=2))
        self.assertEqual(rejected["stage"], "ranked")
        self.assertEqual(rejected["rejected"], [1])
        self.assertNotIn(1, rejected["valid"])
