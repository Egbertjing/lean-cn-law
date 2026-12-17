"""Synthetic import graphs exercise invalidation without requiring a toolchain in unit tests."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest
from unittest.mock import Mock, patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import lean_replay_graph as graph


def entry(*imports):
    return dict(errors=[], result=dict(imports=[dict(module=m) for m in imports]))


def fixture():
    return {
        "CnLaw.Direct": ("direct", entry("CnLaw.Basic")),
        "CnLaw.Indirect": ("indirect", entry("CnLaw.Middle", "CnLaw.Other")),
        "CnLaw.Middle": ("middle", entry("CnLaw.Basic")),
        "CnLaw.Other": ("other", entry("CnLaw.Basic")),
        "CnLaw.Basic": ("basic", entry("Init")),
        "CnLaw.Separate": ("separate", entry("Std.Time")),
        "CnLaw.Unused": ("unused", entry("CnLaw.NotLoaded")),
    }


class ClosureTests(unittest.TestCase):
    roots = {"a": "CnLaw.Direct", "b": "CnLaw.Indirect", "c": "CnLaw.Separate"}

    def report(self, files=None, **edits):
        def read(path):
            return edits.get(path, path)
        return dict(graph=graph.build(self.roots, files or fixture(), read), environment={"version": 1})

    def test_shared_module_changes_direct_and_transitive_roots_once(self):
        read = Mock(side_effect=lambda path: path)
        before = self.report()
        self.assertEqual(before["graph"], graph.build(self.roots, fixture(), read))
        self.assertEqual(read.call_count, 6)
        after = self.report(basic="v2")
        diff = graph.explain(before, after)
        self.assertEqual(diff["invalidated"], ["a", "b"])
        self.assertEqual(diff["unchanged_roots"], ["c"])
        self.assertEqual(diff["impacted"]["b"]["after"]["CnLaw.Basic"],
                         ["CnLaw.Indirect", "CnLaw.Middle", "CnLaw.Basic"])
        a = graph.checkers(**before)
        b = graph.checkers(**after)
        self.assertEqual([k for k in a if a[k] != b[k]], ["a", "b"])

    def test_removed_dependency_keeps_old_path_and_new_dependency_appears(self):
        files = fixture()
        files["CnLaw.Indirect"] = ("indirect", entry("CnLaw.Replacement"))
        files["CnLaw.Replacement"] = ("new", entry("Init"))
        diff = graph.explain(self.report(), self.report(files))
        self.assertEqual(diff["invalidated"], ["b"])
        paths = diff["impacted"]["b"]
        self.assertIn("CnLaw.Middle", paths["before"])
        self.assertNotIn("CnLaw.Middle", paths["after"])
        self.assertIn("CnLaw.Replacement", paths["after"])

    def test_unrelated_source_is_excluded_but_global_drift_invalidates_every_key(self):
        before = self.report()
        after = self.report(unused="changed")
        self.assertEqual(before, after)
        self.assertEqual(graph.explain(before, after)["invalidated"], [])
        after["environment"]["version"] = 2
        self.assertEqual(graph.explain(before, after)["invalidated"], ["a", "b", "c"])
        self.assertTrue(set(graph.checkers(**before).values()).isdisjoint(graph.checkers(**after).values()))

    def test_reject_cycle_parse_error_missing_and_external_before_lookup(self):
        for record, error in [(entry("CnLaw.Indirect"), "cycle"), (entry("CnLaw.Missing"), "unresolved"),
                              (entry("ThirdParty.Lib"), "unsupported"), ({"errors": ["bad"]}, "parse failed")]:
            with self.subTest(error=error), self.assertRaisesRegex(ValueError, error):
                files = fixture()
                files["CnLaw.Basic"] = ("basic", record)
                self.report(files)

    def test_incomplete_or_ambiguous_parser_results_are_rejected(self):
        paths = ["CnLaw/K/Basic.lean"]
        self.assertIn("CnLaw.K.Basic", graph.headers(paths, {"imports": [entry("Init")]}))
        with self.assertRaisesRegex(ValueError, "incomplete"):
            graph.headers(paths, {"imports": []})
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            graph.headers(paths * 2, {"imports": [entry(), entry()]})

    def test_inconsistent_report_is_not_explained_as_a_hit(self):
        report = self.report()
        changed = deepcopy(report)
        changed["graph"]["nodes"]["CnLaw.Basic"]["source"] = "different"
        with self.assertRaisesRegex(ValueError, "inconsistent"):
            graph.explain(report, changed)

    def test_only_reachable_direct_project_imports_are_built(self):
        tasks = {"a": {"target": {"module": "CnLaw/Direct.lean"}}}
        paths = b"CnLaw/Direct.lean\0CnLaw/Basic.lean\0"
        parsed = graph.rt.encode({"imports": [entry("Init", "CnLaw.Basic"), entry("Init")]}).encode()
        with patch.object(graph.subprocess, "check_output", side_effect=[paths, parsed]), \
             patch.object(Path, "read_text", return_value="source"), \
             patch.object(graph.subprocess, "run") as build:
            graph.snapshot(tasks)
            self.assertEqual(build.call_args.args[0], ["lake", "--rehash", "build", "CnLaw.Basic"])
            self.assertTrue(build.call_args.kwargs["check"])


if __name__ == "__main__":
    unittest.main()
