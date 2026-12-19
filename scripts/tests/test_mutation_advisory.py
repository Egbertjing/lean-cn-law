"""Offline checks for incremental mutation reports."""

from contextlib import redirect_stderr, redirect_stdout
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
import mutation_advisory as advisory  # noqa: E402
import semantic_mutation_check as engine  # noqa: E402

REL = "CnLaw/Semantics/Test.lean"
PLAN = ["CnLaw/Findings/Consumer.lean"]


def result(*records):
    return dict(module_rel=REL, baseline_ok=True, downstream_importers=PLAN,
                baseline_downstream_checked=PLAN, downstream_unchecked_sources=[],
                candidates_generated=len(records), mutants=list(records),
                summary=advisory.engine._summarize_records(records))


SURVIVED = dict(status="SURVIVED", kill_stage="none", reason_category="all_theorems_passed",
                downstream_checked=PLAN, killed_by_declarations=[])
INVALID = dict(status="INVALID", kill_stage="none", reason_category="timeout",
               downstream_checked=[], killed_by_declarations=[])
DOWNSTREAM = dict(status="KILLED", kill_stage="downstream", reason_category="downstream_proof_rejected",
                  downstream_checked=PLAN, killed_by_module=PLAN[0], killed_by_declarations=["guard"])


class AdvisoryTests(unittest.TestCase):
    def test_changed_definition_precedes_old_definitions_with_fallback(self):
        src = "".join(f"def f{i} (n : Nat) : Nat := n + 1\n" for i in range(10))
        _, candidates = engine.generate_mutants_for_source(src, REL)
        with patch.object(subprocess, "check_output", return_value=(
                b"@@ -9 +9,2 @@\n@@ -13,2 +12,0 @@\n")):
            ranges = engine.changed_ranges(ROOT, "a" * 40, REL)
        self.assertEqual(ranges, [(9, 10), (12, 12)])
        chosen = engine.select_changed_first(candidates, 6, "X", ranges)
        self.assertEqual({m.decl_name for m in chosen[:2]}, {"f8", "f9"})
        self.assertEqual([m.mutant_id for m in chosen], [f"X-{i:02d}" for i in range(1, 7)])
        for limit, lines in [(0, ranges), (6, [(30, 31)])]:
            self.assertEqual(engine.select_changed_first(candidates, limit, "M", lines),
                             engine.select_stratified_mutants(candidates, limit))

    def test_no_candidates_or_only_invalid_never_implies_pass(self):
        for data in [result(), result(INVALID, INVALID)]:
            advisory.validate(REL, data)
            self.assertIn("无有效样本", advisory.describe(data))
        self.assertIn("含超时 2", advisory.describe(data))

    def test_file_selection_uses_all_candidates_before_applying_the_cap(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(engine, "ROOT", Path(tmp)):
            path = Path(tmp) / REL
            path.parent.mkdir(parents=True)
            path.write_text("def old (n : Nat) : Nat := n + 1\n"
                            "def changed (n : Nat) : Nat := n + 1\n", encoding="utf-8")
            output = Path(tmp) / "sample.json"
            args = ["--file", REL, "--dry-run", "--max-mutants-per-module", "1",
                    "--json-out", str(output)]
            with patch.object(engine, "changed_ranges", return_value=[(2, 2)]) as ranges, \
                    redirect_stdout(io.StringIO()):
                for flags, expected in [([], "old"), (["--prefer-base", "a" * 40], "changed")]:
                    self.assertEqual(engine.main(args + flags), 0)
                    result = json.loads(output.read_text(encoding="utf-8"))
                    self.assertGreater(result["candidates_generated"], 1)
                    chosen, = result["selected_mutants"]
                    self.assertEqual(chosen["decl_name"], expected)
            ranges.assert_called_once_with(Path(tmp), "a" * 40, REL)

    def test_survivors_and_downstream_rejections_reported_separately(self):
        def run(cmd, **kwargs):
            self.assertIn("--check-downstream", cmd)
            self.assertEqual(cmd[cmd.index("--prefer-base") + 1], "a" * 40)
            self.assertNotIn("--fail-on-survived", cmd)
            self.assertTrue(kwargs["check"])
            Path(cmd[cmd.index("--json-out") + 1]).write_text(
                json.dumps(result(SURVIVED, DOWNSTREAM, INVALID)), encoding="utf-8")

        with patch.object(subprocess, "run", side_effect=run):
            report = advisory.describe(advisory.sample(REL, "a" * 40))
        self.assertIn("有效 2", report)
        self.assertIn("直接下游检出 1，存活 1，无效 1", report)

    def test_incomplete_or_contradictory_evidence(self):
        for data in (dict(result(), baseline_ok=False), dict(result(), module_rel="Other.lean"),
                     dict(result(), candidates_generated=1), dict(result(), baseline_downstream_checked=[]),
                     dict(result(SURVIVED), summary=result()["summary"]),
                     result(dict(SURVIVED, downstream_checked=[])),
                     result(dict(DOWNSTREAM, killed_by_module="Other.lean"))):
            with self.subTest(data=data), self.assertRaises(ValueError):
                advisory.validate(REL, data)

    def invoke(self, modules, outcomes):
        out, err = io.StringIO(), io.StringIO()
        with patch.object(sys, "argv", ["report", "--base", "HEAD^1"]), \
                patch.object(subprocess, "check_output", return_value="a" * 40), \
                patch.object(advisory, "changed_modules", return_value=modules), \
                patch.object(advisory, "sample", side_effect=outcomes) as sample, \
                redirect_stdout(out), redirect_stderr(err):
            rc = advisory.main()
        return rc, sample.call_count, out.getvalue(), err.getvalue()

    def test_no_change_and_bounded_partial_run(self):
        self.assertEqual(self.invoke([], []), (0, 0, "", ""))
        status, calls, text, log = self.invoke(
            ["CnLaw.Semantics.A", "CnLaw.Semantics.B", "CnLaw.Semantics.C"],
            [subprocess.CalledProcessError(1, ["lean"]), result(SURVIVED)],
        )
        self.assertEqual((status, calls), (1, 2))
        self.assertIn("未核", text)
        self.assertIn("存活 1", text)
        self.assertIn("未抽取模块 1", text)
        self.assertIn("CnLaw/Semantics/C.lean", log)

    def test_ci_is_pr_only_and_time_bounded(self):
        workflow = (ROOT / ".github/workflows/ci.yml").read_text(encoding="utf-8")
        step, = [s for s in workflow.split("      - name:") if "mutation_advisory.py" in s]
        self.assertIn("if: github.event_name == 'pull_request' && steps.changes.outputs.docs_only != 'true'", step)
        self.assertIn("continue-on-error: true", step)
        self.assertIn('timeout --kill-after=5s 90s python3 scripts/mutation_advisory.py --base HEAD^1', step)
        self.assertLess(workflow.index("Require all early checks"), workflow.index(step))
        self.assertLess(workflow.index(step), workflow.index("  verify-national:"))


if __name__ == "__main__":
    unittest.main()
