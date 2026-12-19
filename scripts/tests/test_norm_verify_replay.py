"""Offline replay contract tests; no Lean invocation or production case fixture."""

from contextlib import redirect_stderr, redirect_stdout
import copy
import hashlib
import io
import json
import pathlib
import shutil
import subprocess
import sys
import tempfile
import types
import unittest
from unittest.mock import Mock, patch

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1]))
import norm_verify_replay as replay


def row(case_id):
    return dict(case_id=case_id, law="测试", edition="2021", position="19(1)",
                theorem="Fixture.example", witness="35/36", status="review")


def rehash(snapshot):
    payload = {k: v for k, v in snapshot.items() if k != "sha256"}
    data = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("ascii")
    snapshot["sha256"] = hashlib.sha256(data).hexdigest()
    return snapshot


class NormVerifyReplayTest(unittest.TestCase):
    def setUp(self):
        self.cases = types.ModuleType("norm_verify_cases")
        self.cases.list_cases = Mock(return_value=["b", "a"])
        self.cases.run_cases = Mock(side_effect=lambda ids: [row(i) for i in reversed(ids)])
        fixture = patch.dict(sys.modules, {"norm_verify_cases": self.cases})
        fixture.start()
        self.addCleanup(fixture.stop)

    def snapshot(self):
        result = replay.export_snapshot()
        self.cases.run_cases.reset_mock()
        return result

    def test_roundtrip_order_and_stability(self):
        snapshot = self.snapshot()
        self.assertEqual([r["case_id"] for r in snapshot["rows"]], ["a", "b"])
        self.assertEqual(snapshot, rehash(copy.deepcopy(snapshot)))
        self.assertEqual(replay.replay_snapshot(snapshot), [])
        self.cases.run_cases.assert_called_once_with(["a", "b"])
        self.cases.list_cases.return_value = ["a", "b"]
        self.assertEqual(replay.export_snapshot(), snapshot)
        self.assertEqual(replay.export_snapshot(["b", "a"]), snapshot)
        subset = replay.export_snapshot(["b"])
        self.assertEqual(replay.replay_snapshot(subset), [])
        self.cases.run_cases.assert_called_with(["b"])

    def test_each_field_difference_even_with_recomputed_digest(self):
        for field in replay.FIELDS[1:]:
            with self.subTest(field=field):
                snapshot = self.snapshot()
                expected = snapshot["rows"][0]
                expected[field] = "aligned" if field == "status" else "changed"
                self.assertEqual(replay.replay_snapshot(rehash(snapshot)), [
                    {"case_id": "a", "field": field, "expected": expected[field],
                     "actual": row("a")[field]}
                ])

    def test_invalid_snapshots_do_not_run(self):
        original = self.snapshot()
        edits = [
            lambda s: s.update(schema_version=True),
            lambda s: s.update(schema_version=2),
            lambda s: s.update(command="untrusted"),
            lambda s: s.update(rows=[]),
            lambda s: s["rows"].append(dict(s["rows"][0])),
            lambda s: s["rows"][0].update(case_id="unknown"),
            lambda s: s["rows"][0].update(case_id="a; echo untrusted"),
            lambda s: s["rows"][0].update(status="proved"),
            lambda s: s["rows"][0].update(witness=123),
            lambda s: s["rows"][0].update(command="untrusted"),
            lambda s: s["rows"][0].pop("edition"),
        ]
        for edit in edits:
            with self.subTest(edit=edit):
                snapshot = copy.deepcopy(original)
                edit(snapshot)
                with self.assertRaises(replay.ReplayError):
                    replay.replay_snapshot(rehash(snapshot))
        original["rows"][0]["witness"] = "tampered"
        with self.assertRaisesRegex(replay.ReplayError, "SHA-256"):
            replay.replay_snapshot(original)
        self.cases.run_cases.assert_not_called()

    def test_invalid_selection_or_registry(self):
        for ids in ([], ["a", "a"], ["unknown"], [True], [" "]):
            with self.subTest(ids=ids), self.assertRaises(replay.ReplayError):
                replay.export_snapshot(ids)
        for registered in (["a", "a"], [], [1]):
            self.cases.list_cases.return_value = registered
            with self.assertRaises(replay.ReplayError):
                replay.export_snapshot()
        self.cases.run_cases.assert_not_called()

    def test_registry_results_must_match_selection(self):
        snapshot = self.snapshot()
        self.cases.run_cases.side_effect = None
        for result in ([row("a")], [row("a"), row("a")],
                       [row("a"), row("c")], [row("a"), row("b"), row("c")],
                       [row("a"), dict(row("b"), status="proved")]):
            self.cases.run_cases.return_value = result
            with self.subTest(result=result), self.assertRaises(replay.ReplayError):
                replay.replay_snapshot(snapshot)
            with self.assertRaises(replay.ReplayError):
                replay.export_snapshot()
        self.cases.run_cases.side_effect = RuntimeError("fixture failure")
        with self.assertRaisesRegex(replay.ReplayError, "fixture failure"):
            replay.replay_snapshot(snapshot)

    def test_all_statuses_are_data_not_exit_codes(self):
        for status in sorted(replay.STATUSES):
            self.cases.run_cases.side_effect = lambda ids: [dict(row(i), status=status) for i in ids]
            self.assertEqual(replay.replay_snapshot(replay.export_snapshot()), [])

    def test_cli_and_duplicate_json_keys(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = pathlib.Path(tmp) / "snapshot.json"
            args = ["replay", str(path)]
            out, err = io.StringIO(), io.StringIO()
            with redirect_stdout(out), redirect_stderr(err):
                self.assertEqual(replay.main(["export", str(path)]), 0)
                first = path.read_bytes()
                self.assertEqual(replay.main(["export", str(path)]), 0)
                self.assertEqual(path.read_bytes(), first)
                self.assertEqual(replay.main(args), 0)
                self.assertTrue(json.loads(out.getvalue())["match"])
                out.seek(0)
                out.truncate(0)
                self.cases.run_cases.side_effect = lambda ids: [dict(row(i), status="difference") for i in ids]
                self.assertEqual(replay.main(args), 1)
                self.assertEqual(len(json.loads(out.getvalue())["differences"]), 2)
                self.cases.run_cases.reset_mock()
                for invalid in (b'{"schema_version": 0,' + first[1:],
                                first.replace(b'"case_id": "a"', b'"case_id": "a", "case_id": "a"'),
                                b'{'):
                    path.write_bytes(invalid)
                    self.assertEqual(replay.main(args), 2)
                self.cases.run_cases.assert_not_called()
                self.assertIn("duplicate JSON key", err.getvalue())

    def test_cli_rejects_json_decoder_limits_before_running_cases(self):
        nested = "[" * 20_000 + "0" + "]" * 20_000
        huge_number = "1" * 5_000
        invalid = (
            '{"schema_version":1,"rows":' + nested + ',"sha256":"invalid"}',
            '{"schema_version":' + huge_number + ',"rows":[],"sha256":"invalid"}',
        )
        with tempfile.TemporaryDirectory() as tmp:
            path = pathlib.Path(tmp) / "snapshot.json"
            for index, text in enumerate(invalid):
                with self.subTest(index=index):
                    path.write_text(text, encoding="utf-8")
                    out, err = io.StringIO(), io.StringIO()
                    with redirect_stdout(out), redirect_stderr(err):
                        self.assertEqual(replay.main(["replay", str(path)]), 2)
                    self.assertEqual(out.getvalue(), "")
                    self.assertIn("norm verify replay:", err.getvalue())
        self.cases.run_cases.assert_not_called()

    def test_replay_process_distinguishes_decoder_errors_from_differences(self):
        # PR #1797 (39d1e959), reviewed in #1854: an uncaught decoder error
        # exited with 1, the same process status as a genuine replay difference.
        digits = "1" * 5_000
        nested = "[" * 20_000 + "0" + "]" * 20_000
        actual = dict(row("a"), witness=digits)
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            # Run the script entry point with a local registry, without invoking Lean.
            script = root / "norm_verify_replay.py"
            shutil.copyfile(replay.__file__, script)
            (root / "norm_verify_cases.py").write_text(
                "def list_cases(): return ['a']\n"
                f"def run_cases(ids): return [{actual!r}]\n", encoding="utf-8")
            path = root / "snapshot.json"

            def run(source):
                path.write_text(source, encoding="utf-8")
                return subprocess.run(
                    [sys.executable, "-E", "-S", "-X", "int_max_str_digits=4300",
                     str(script), "replay", str(path)],
                    capture_output=True, text=True, timeout=10)

            for name, value, quoted_exit in (("integer", digits, 0), ("array", nested, 1)):
                expected = dict(actual, witness=value)
                source = json.dumps(rehash({"schema_version": 1, "rows": [expected]}))
                with self.subTest(value=name, quoted=True):
                    result = run(source)
                    differences = [] if quoted_exit == 0 else [
                        {"case_id": "a", "field": "witness", "expected": value, "actual": digits}
                    ]
                    self.assertEqual(result.returncode, quoted_exit, result.stderr)
                    self.assertEqual(result.stderr, "")
                    self.assertEqual(json.loads(result.stdout),
                                     {"match": quoted_exit == 0, "differences": differences})
                with self.subTest(value=name, quoted=False):
                    # Remove only the witness quotes, leaving the same characters.
                    result = run(source.replace(json.dumps(value), value, 1))
                    self.assertEqual(result.returncode, 2, result.stderr)
                    self.assertEqual(result.stdout, "")
                    self.assertTrue(result.stderr.startswith("norm verify replay: "), result.stderr)
                    self.assertNotIn("Traceback", result.stderr)

    def test_missing_dependency_fails_closed(self):
        with patch.dict(sys.modules, {"norm_verify_cases": None}), \
                redirect_stderr(io.StringIO()), tempfile.TemporaryDirectory() as tmp:
            path = pathlib.Path(tmp) / "out.json"
            self.assertEqual(replay.main(["export", str(path)]), 2)
            self.assertFalse(path.exists())


if __name__ == "__main__":
    unittest.main()
