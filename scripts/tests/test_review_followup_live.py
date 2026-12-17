"""INF-2043-LIVE-R3: real local Git/preflight, fixture worker, no Lean or network.

No fixture edition denotes a real statute. Official-worker dispatch is tested
separately with its collector boundary mocked; production Lean remains NOT RUN.
"""
from __future__ import annotations

import ast
from contextlib import redirect_stderr
from io import StringIO
from copy import deepcopy
import json
from pathlib import Path
import shutil
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_review_followup as fixtures
import review_followup as driver
import review_followup_live as live
import review_followup_worker as worker
import review_bindings as codec

HAS_BINDINGS = all((fixtures.SCRIPTS / (name + ".py")).is_file()
                   for name in ("review_bindings", "review_binding_impact", "review_binding_followup"))
if HAS_BINDINGS:
    import review_binding_followup as binding


def rows():
    common = dict(module="CnLaw.Semantics.Shared.Demo", kind="scope", registration="pending",
                  law="CONTROLLED", title="Synthetic test only", edition="CONTROLLED-v1", article=1,
                  suffix=0, paragraph="1", quotation="synthetic", reading="declared", models=[],
                  modelTypes=[], supporting=[], readingDetail=dict(methods=["literal"], conclusion="fixture",
                  scopeNote="fixture", assumptions=[], externalFacts=[], supports=[]))
    return [dict(deepcopy(common), declaration=name) for name in ("Example.helper", "Example.control")]


class PrerequisiteTests(unittest.TestCase):
    def test_shared_collector_is_pinned_only_in_the_base_preflight(self):
        self.assertTrue(set(driver.PROTOCOL_FILES).isdisjoint(live.PROTOCOL_FILES))
        self.assertIn("scripts/review_ledger.py", driver.PROTOCOL_FILES)
        self.assertIn("scripts/review_bindings.py", live.PROTOCOL_FILES)

    def test_missing_binding_queue_is_structured_without_execution(self):
        with tempfile.TemporaryDirectory() as folder, patch.object(driver, "ROOT", Path(folder)), \
                patch.object(live, "run", side_effect=AssertionError("execution before prerequisites")):
            with self.assertRaisesRegex(driver.ReplayError, "^binding_prerequisites_missing$"):
                driver.decode_public_binding_inputs([{}, {}])
            errors = StringIO()
            with redirect_stderr(errors):
                code = driver.main(["run-bindings", "--repo", folder, "--before", "a" * 40,
                                    "--after", "b" * 40, "--before-bindings", "before.json",
                                    "--after-bindings", "after.json", "--output", "unused"])
            self.assertEqual(code, 2)
            self.assertEqual(json.loads(errors.getvalue()), dict(
                status="incomplete", reason="binding_prerequisites_missing"))


class BindingFixture(fixtures.ReplayFixture):
    def setUp(self):
        self.bindings = rows()
        super().setUp()
        names = ("CnLawNormVerify/Discovery.lean", "CnLawNormVerify/ReviewReadings.lean")
        for name in names:
            shutil.copyfile(fixtures.SCRIPTS.parent / name, self.repo / name)
        self.base = self.commit(names)

    def save_fixture(self, **extra):
        super().save_fixture(bindings=self.bindings, **extra)

    def supplied(self, sha, name):
        doc = json.loads(self.git("show", sha + ":data/replay-fixture.json"))
        path = self.home / name
        path.write_text(codec.encode(fixtures.snapshot(doc["current"], sha, doc["graph"]), doc["bindings"]),
                        encoding="utf-8", newline="\n")
        return path

    def inputs(self, after):
        return (self.supplied(self.base, "before-input.json"), self.supplied(after, "after-input.json"))

    def fake_worker(self, root, sha, mode, timeout, roots=None):
        if mode != "bindings":
            result = super().fake_worker(root, sha, mode, timeout, roots)
            doc = json.loads((Path(root) / "data/replay-fixture.json").read_bytes())
            if mode == "collect" and doc.get("bad_packet"):
                result["packets"].append(doc["bad_packet"])
            if mode == "collect" and doc.get("packet_problem"):
                problem = doc["packet_problem"]
                if problem == "missing": result["packets"].pop()
                elif problem == "stale": result["packets"][-1]["key"] = "stale"
                elif problem == "state": result["packets"][-1]["claimed"] = True
            return result
        self.calls.append((Path(root), sha, mode, ()))
        doc = json.loads((Path(root) / "data/replay-fixture.json").read_bytes())
        if doc.get("binding_error"):
            raise driver.ReplayError(doc["binding_error"], log_sha256="f" * 64)
        if doc.get("dirty_collection"):
            (Path(root) / "unexpected.txt").write_text("fixture", encoding="utf-8")
        snap = fixtures.snapshot(doc["current"], sha, doc["graph"])
        return dict(binding=json.loads(codec.encode(snap, doc["bindings"])),
                    lean_version=doc.get("lean_version", "Lean (version 4.36.0, fixture)"))


@unittest.skipUnless(HAS_BINDINGS, "fixed main / #2063 binding prerequisites not installed")
class LiveTests(BindingFixture):
    def run_live(self, after, *, paths=None, name="output"):
        paths = paths or self.inputs(after)
        output = self.home / name
        with patch.object(driver, "worker", side_effect=self.fake_worker):
            report = live.run(driver, self.repo, self.base, after, paths, output, timeout=30)
        self.assertEqual(self.git("status", "--porcelain"), "")
        self.assertEqual(json.loads((output / "report.json").read_bytes()), report)
        return report, output

    def assert_recomputes(self, output, report):
        with patch.object(driver.subprocess, "Popen", side_effect=AssertionError("offline only")), \
                patch.object(driver, "execution_supported", return_value=False):
            self.assertEqual(driver.recompute(output), report["compare"])

    def test_desk_preserves_binding_only_reasons(self):
        import review_desk

        self.bindings[0]["edition"] = "CONTROLLED-v2"
        after = self.changed(graph=False, source=None)
        report, output = self.run_live(after)
        self.assertEqual(report["status"], "review_required")
        page = review_desk.from_artifact(self.current, output, self.base, after, output / "bundle")
        self.assertEqual(page["followUp"]["changes"]["main"]["bindings"],
                         report["compare"]["affected"]["main"]["bindings"])

    def test_desk_rejects_incomplete_binding_report_even_with_question(self):
        import review_desk

        self.bindings.append(dict(self.bindings[0], declaration="Example.unlinked"))
        self.graph["Example.unlinked"] = fixtures.declaration()
        self.base = self.changed(graph=False, source=None)
        for binding in self.bindings:
            binding["edition"] = "CONTROLLED-v2"
        after = self.changed(graph=False, source=None)
        report, output = self.run_live(after)
        self.assertEqual(report["status"], "incomplete")
        self.assertGreater(report["packet_count"], 0)
        with self.assertRaisesRegex(ValueError, "incomplete evidence"):
            review_desk.from_artifact(self.current, output, self.base, after, output / "bundle")

    def test_binding_only_change_survives_filter_and_recomputes(self):
        self.bindings[0]["edition"] = "CONTROLLED-v2"
        after = self.changed(graph=False, source=None)
        report, output = self.run_live(after)
        self.assertEqual(report["status"], "review_required")
        self.assertEqual(report["counts"]["affected"], 1)
        self.assertEqual(report["packet_count"], 1)
        self.assertEqual(list(report["compare"]["affected"]), ["main"])
        self.assertEqual(report["compare"]["declaration_changes"], {})
        self.assertEqual(report["compare"]["affected"]["main"]["bindings"]["after"][0]["path"],
                         ["Example.main", "Example.helper"])
        self.assertIn("binding_dependency", (output / "summary.md").read_text(encoding="utf-8"))
        attempts = [call for call in self.calls if call[2] == "bindings"]
        self.assertEqual(len(attempts), 2)
        self.assertNotEqual(attempts[0][0], attempts[1][0])
        self.assert_recomputes(output, report)

    def test_project_only_trusted_display_links_keep_primary_state_and_key(self):
        main = next(r for r in self.current["groups"][0] if r["id"] == "main")
        main["links"] = [
            dict(kind="opinion", source="pull/7", pr=7, note="PRIVATE_OPINION"),
            dict(kind="objection", source="issues/12", note="PRIVATE_OBJECTION"),
            dict(kind="work", source="pull/8", ids=["main"])]
        self.bindings[0]["edition"] = "CONTROLLED-v2"
        report, output = self.run_live(self.changed(graph=False, source=None))
        self.assertEqual(report["status"], "review_required")
        self.assertEqual(report["packet_count"], 1)
        self.assertNotIn("PRIVATE", self.public_text(output))
        packet = json.loads((output / "bundle/questions.jsonl").read_bytes())
        self.assertEqual(packet["key"], main["key"])
        self.assertEqual(packet["links"], [])
        execution = json.loads((output / driver.BINDING_EXECUTION_FILE).read_bytes())
        self.assertEqual(execution["sides"]["after"]["projected_packet_ids"], ["main"])
        self.assertEqual(execution["sides"]["before"]["projected_packet_ids"], [])
        self.assert_recomputes(output, report)

    def test_unknown_display_fields_and_kinds_cannot_be_stripped(self):
        for link in (dict(kind="other", note="PRIVATE", source="pull/8"),
                     dict(kind="opinion", note="PRIVATE", source="pull/8", extra="PRIVATE")):
            with self.assertRaisesRegex(driver.ReplayError, "^non_public_binding_input$"):
                live.project_endpoint_packets(driver, {"packets": [dict(id="main", links=[link])]})

    def test_same_commit_is_independently_collected_and_no_observed_change(self):
        report, output = self.run_live(self.base)
        self.assertEqual(report["status"], "no_observed_change")
        self.assertEqual(report["packet_count"], 0)
        self.assertEqual(report["compare"]["affected"], {})
        cost = json.loads((output / "cost.json").read_bytes())
        self.assertEqual((cost["binding_collections"], cost["declaration_reuses"]), (2, 0))
        self.assert_recomputes(output, report)

    def test_only_unmatched_binding_change_remains_incomplete(self):
        extra = dict(deepcopy(self.bindings[0]), declaration="Example.unlinked")
        self.bindings.append(extra)
        self.graph["Example.unlinked"] = fixtures.declaration()
        self.base = self.changed(graph=False, source=None)
        self.bindings[-1]["edition"] = "CONTROLLED-v2"
        after = self.changed(graph=False, source=None)
        report, output = self.run_live(after)
        self.assertEqual(report["status"], "incomplete")
        self.assertEqual(report["packet_count"], 0)
        self.assertIn("unmatched_binding_changes", report["binding_status"]["incomplete_reasons"])
        self.assertEqual(report["compare"]["binding_comparison"]["unmatched_changes"], ["Example.unlinked"])
        self.assert_recomputes(output, report)

    def test_unchanged_incomplete_coverage_is_not_complete_no_change(self):
        self.current = fixtures.data(fixtures.question(roots=()), fixtures.question("control", roots=("Example.control",)))
        self.base = self.changed(graph=False, source=None)
        report, output = self.run_live(self.base)
        self.assertEqual(report["status"], "incomplete")
        self.assertIn("binding_coverage_incomplete", report["binding_status"]["incomplete_reasons"])
        self.assertEqual(report["compare"]["affected"], {})
        self.assert_recomputes(output, report)

    def test_material_graph_and_binding_overlap_emits_one_primary(self):
        self.bindings[0]["edition"] = "CONTROLLED-v2"
        self.current["groups"][0][0]["headline"] = "changed fixture"
        self.current = fixtures.data(*self.current["groups"][0])
        after = self.changed()
        report, output = self.run_live(after)
        self.assertEqual(report["packet_count"], 1)
        self.assertEqual(report["counts"]["affected"], 1)
        self.assertTrue(report["compare"]["affected"]["main"]["material"])
        self.assertTrue(report["compare"]["affected"]["main"]["paths"])
        self.assertTrue(report["compare"]["affected"]["main"]["bindings"]["after"])
        self.assert_recomputes(output, report)

    def test_cache_identity_covers_both_inputs_executor_toolchain_and_decisions(self):
        self.bindings[0]["edition"] = "CONTROLLED-v2"
        after = self.changed(graph=False, source=None)
        report, output = self.run_live(after)
        execution = json.loads((output / driver.BINDING_EXECUTION_FILE).read_bytes())
        pair = driver.decode_public_binding_inputs(json.loads((output / driver.BINDING_EVIDENCE_FILE).read_bytes()))
        context = json.loads((output / "distribution-inputs.json").read_bytes())
        public = driver.public_analysis([p[0] for p in pair], context, {"before": {}, "after": {}}, binding_pair=pair)
        public["context"] = context
        expected = live.result_fields(driver, execution, pair, public)["artifact_key"]
        self.assertEqual(report["artifact_key"], expected)
        for index in (0, 1):
            changed, receipt = deepcopy(pair), deepcopy(execution)
            changed[index][1][0]["readingDetail"]["scopeNote"] += " control"
            receipt["sides"][("before", "after")[index]]["binding_sha256"] = driver.identity(changed[index])
            self.assertNotEqual(live.result_fields(driver, receipt, changed, public)["artifact_key"], expected)
        for field in ("runner_sha256", "python", "toolchain", "coverage", "distribution"):
            receipt, result = deepcopy(execution), deepcopy(public)
            if field == "runner_sha256": receipt[field] = "e" * 64
            elif field == "python": receipt[field]["executable_sha256"] = "e" * 64
            elif field == "toolchain":
                for side in receipt["sides"].values():
                    side.update(toolchain="leanprover/lean4:v4.36.1", lean_version="Lean (version 4.36.1)")
            elif field == "coverage": result[field]["anonymous_only"] = ["fixture"]
            else: result["context"]["states"]["before"]["main"]["claimed"] = True
            with self.subTest(field=field):
                self.assertNotEqual(live.result_fields(driver, receipt, pair, result)["artifact_key"], expected)

    def test_wrong_sha_or_reused_file_reject_before_endpoint_execution(self):
        after = self.changed(graph=False, source="-- different endpoint; unchanged evidence\n")
        paths = self.inputs(after)
        for index, wrong in enumerate(((paths[1], paths[0]), (paths[0], paths[0]))):
            with self.subTest(case=index), patch.object(driver, "prepare_endpoint") as prepare:
                report, _ = self.run_live(after, paths=wrong, name=f"reject-{index}")
                self.assertEqual(report["execution_status"], "NOT_RUN")
                self.assertIn(report["reason"], {"binding_endpoint_sha_mismatch", "independent_binding_inputs_required"})
                prepare.assert_not_called()

    def test_resealed_graph_and_binding_payload_cannot_replace_collector_output(self):
        paths = self.inputs(self.base)
        original = paths[1].read_text(encoding="utf-8")
        for index, kind in enumerate(("graph", "binding")):
            snap, records = codec.decode(original)
            if kind == "graph": snap["declarations"]["Example.helper"]["value"] = "e" * 64
            else: records[0]["edition"] = "CONTROLLED-v2"
            paths[1].write_text(codec.encode(snap, records), encoding="utf-8", newline="\n")
            report, output = self.run_live(self.base, paths=paths, name=f"mismatch-{index}")
            self.assertEqual(report["reason"], "binding_graph_mismatch" if kind == "graph" else "binding_collector_input_mismatch")
            self.assertFalse((output / "bundle").exists())
            self.assertNotIn("evidence_sha256", report)

    def test_each_extra_protocol_pin_rejects_drift_on_either_side_before_imports(self):
        paths = self.inputs(self.base)
        for path in live.PROTOCOL_FILES:
            original = (self.repo / path).read_bytes()
            (self.repo / path).write_bytes(original + b"\n")
            changed = self.commit([path])
            for before, after in ((self.base, changed), (changed, self.base)):
                with self.subTest(path=path, before=before), \
                        patch.object(driver, "prepare_endpoint") as prepare, \
                        patch.object(driver, "decode_public_binding_inputs") as decode:
                    report = live.run(driver, self.repo, before, after, paths,
                                      self.home / ("drift-" + str(len(list(self.home.glob('drift-*'))))), 30)
                    self.assertEqual(report["reason"], "incompatible_binding_protocol")
                    prepare.assert_not_called()
                    decode.assert_not_called()
            (self.repo / path).write_bytes(original)
            self.commit([path])

    def test_existing_protocol_and_toolchain_checks_still_precede_binding_imports(self):
        paths = self.inputs(self.base)
        for index, path in enumerate(("scripts/review_queue.py", "scripts/review_ledger.py", "lean-toolchain")):
            original = (self.repo / path).read_bytes()
            (self.repo / path).write_bytes(original + b"\n# drift\n")
            after = self.commit([path])
            with patch.object(driver, "prepare_endpoint") as prepare, \
                    patch.object(driver, "decode_public_binding_inputs") as decode:
                report, _ = self.run_live(after, paths=paths, name=f"base-drift-{index}")
                self.assertEqual(report["execution_status"], "NOT_RUN")
                prepare.assert_not_called()
                decode.assert_not_called()
            (self.repo / path).write_bytes(original)
            self.commit([path])

    def test_private_history_is_not_serialized_even_when_unchanged(self):
        paths = self.inputs(self.base)
        snap, records = codec.decode(paths[0].read_text(encoding="utf-8"))
        snap["questions"]["main"]["changes"] = [dict(kind="reopened", source="pull/12",
                    ids=["main"], reviewer="PRIVATE_SENTINEL", reason="PRIVATE_REASON", edition="edition")]
        paths[0].write_text(codec.encode(snap, records), encoding="utf-8", newline="\n")
        with patch.object(driver, "prepare_endpoint") as prepare:
            report, output = self.run_live(self.base, paths=paths)
            self.assertEqual(report["execution_status"], "NOT_RUN")
            prepare.assert_not_called()
        self.assertNotIn("PRIVATE", self.public_text(output))
        self.assertFalse((output / driver.BINDING_EVIDENCE_FILE).exists())

    def test_invalid_unaffected_packet_is_not_dropped_as_no_impact(self):
        after = self.changed(graph=False, source=None, bad_packet=dict(id="unaffected", evidence={}, reviewer="PRIVATE_SENTINEL"))
        with patch.object(driver, "_followup_comparison", side_effect=AssertionError("must validate first")):
            report, output = self.run_live(after)
        self.assertEqual(report["reason"], "non_public_binding_input")
        self.assertFalse(any(c[2] == "bindings" for c in self.calls))
        self.assertNotIn("PRIVATE", self.public_text(output))

    def test_missing_evidence_packet_blocks_even_when_no_change(self):
        after = self.changed(graph=False, source=None, bad_packet=dict(id="unaffected"))
        report, output = self.run_live(after)
        self.assertEqual(report["reason"], "non_public_binding_input")
        self.assertFalse((output / "comparison.json").exists())

    def test_unaffected_stale_missing_or_inconsistent_packet_blocks_before_comparison(self):
        for index, problem in enumerate(("stale", "missing", "state")):
            after = self.changed(graph=False, source=None, packet_problem=problem)
            with patch.object(driver, "_followup_comparison", side_effect=AssertionError("must validate first")):
                report, output = self.run_live(after, name=f"unaffected-{index}")
            self.assertIn(report["reason"], {"distribution_material_mismatch", "distribution_packet_coverage_mismatch",
                                             "distribution_state_mismatch"})
            self.assertFalse((output / "comparison.json").exists())

    def test_collector_failure_timeout_dirty_checkout_and_runtime_drift(self):
        cases = [("binding_error", "bindings_failed"), ("binding_error", "bindings_timeout"),
                 ("dirty_collection", True), ("lean_version", "Lean (version 4.35.0, fixture)")]
        for index, (field, value) in enumerate(cases):
            after = self.changed(graph=False, source=None, **{field: value})
            report, output = self.run_live(after, name=f"failure-{index}")
            self.assertEqual(report["status"], "incomplete")
            self.assertNotIn("compare", report)
            self.assertFalse((output / driver.BINDING_EXECUTION_FILE).exists())

    def test_registry_derivation_is_explicitly_incomplete_not_relabelled(self):
        self.write("CnLaw/Semantics/Shared/New.lean", "-- controlled new module\n")
        after = self.commit(["CnLaw/Semantics/Shared/New.lean"])
        report, _ = self.run_live(after)
        self.assertEqual(report["reason"], "binding_registry_requires_committed_endpoint")
        self.assertFalse(any(c[2] == "bindings" for c in self.calls))

    def test_confirmed_claimed_reopened_and_removed_keep_distinct_dispositions(self):
        for index, state in enumerate(("confirmed", "claimed", "reopened", "removed")):
            self.current = fixtures.data(fixtures.question(), fixtures.question("control", roots=("Example.control",)))
            if state == "removed":
                self.current = fixtures.data(self.current["groups"][0][1])
            elif state == "confirmed":
                self.current["groups"][0][0]["status"] = "confirmed"
            else:
                self.current["groups"][0][0]["claimed"] = True
                if state == "reopened":
                    self.current["groups"][0][0]["status"] = "reopened"
            self.bindings[0]["edition"] = "CONTROLLED-" + state
            after = self.changed(graph=False, source=None)
            report, output = self.run_live(after, name=f"states-{index}")
            detail = report["per_question"]["main"]
            self.assertTrue(detail["affected"])
            self.assertEqual(detail["eligibility"]["available"], state == "reopened")
            self.assertEqual(report["packet_count"], int(state == "reopened"))
            self.assertEqual(report["removed"], ["main"] if state == "removed" else [])
            self.assert_recomputes(output, report)

    def test_missing_graph_root_is_reported_incomplete_with_no_packet(self):
        del self.graph["Example.main"]
        after = self.changed(graph=False, source=None)
        report, output = self.run_live(after)
        self.assertEqual(report["status"], "incomplete")
        self.assertIn("main", report["coverage"]["unresolved"])
        self.assertEqual(report["packet_count"], 0)
        self.assert_recomputes(output, report)

    def test_duplicate_safe_packet_is_not_deduplicated_into_a_false_success(self):
        packet = next(fixtures.exchange.packets(self.current))
        after = self.changed(graph=False, source=None, bad_packet=packet)
        report, output = self.run_live(after)
        self.assertEqual(report["reason"], "invalid_distribution_packet")
        self.assertNotIn("compare", report)
        self.assertFalse((output / "bundle").exists())

    def test_unicode_jsonl_recompute_and_binding_execution_manifest_tamper(self):
        self.current["groups"][0][0]["headline"] = "控制\u2028文本"
        self.current = fixtures.data(*self.current["groups"][0])
        after = self.changed(graph=False, source=None)
        report, output = self.run_live(after)
        self.assert_recomputes(output, report)
        receipt = json.loads((output / driver.BINDING_EXECUTION_FILE).read_bytes())
        receipt["runner_sha256"] = "e" * 64
        (output / driver.BINDING_EXECUTION_FILE).write_text(driver.canonical(receipt) + "\n", encoding="utf-8")
        sums = json.loads((output / "checksums.json").read_bytes())
        sums[driver.BINDING_EXECUTION_FILE] = driver.digest((output / driver.BINDING_EXECUTION_FILE).read_bytes())
        (output / "checksums.json").write_text(driver.canonical(sums) + "\n", encoding="utf-8")
        with self.assertRaisesRegex(driver.ReplayError, "evidence_sha256_mismatch"):
            driver.recompute(output)

    def test_runtime_diagnostic_text_is_hashed_not_published(self):
        self.base = self.changed(graph=False, source=None, lean_version="Lean (version 4.36.0, PRIVATE_SENTINEL)")
        report, output = self.run_live(self.base)
        self.assertEqual(report["execution_status"], "verified")
        self.assertNotIn("PRIVATE_SENTINEL", self.public_text(output))
        self.assert_recomputes(output, report)

    def test_unsupported_platform_spawns_nothing_and_outputs_only_not_run(self):
        with patch.object(driver, "execution_supported", return_value=False), \
                patch.object(driver.subprocess, "Popen") as popen:
            output = self.home / "not-run"
            report = live.run(driver, self.repo, self.base, self.base, ("missing-a", "missing-b"), output)
            self.assertEqual(report["reason"], "unsupported_execution_platform")
            self.assertEqual(report["execution_status"], "NOT_RUN")
            popen.assert_not_called()


@unittest.skipUnless(HAS_BINDINGS, "fixed main / #2063 binding prerequisites not installed")
class WorkerTests(unittest.TestCase):
    def test_official_collector_called_once_after_runtime_check(self):
        pair, bindings, _ = __import__("test_review_binding_followup").fixture()
        codec_stub = SimpleNamespace(__file__=str(driver.ROOT / "scripts/review_bindings.py"),
                                     collect=lambda: (pair[0], bindings[0]), encode=codec.encode)
        events = []
        with patch.object(worker, "endpoint_modules"), \
                patch.object(worker.importlib, "import_module", return_value=codec_stub), \
                patch.object(worker, "runtime_version", side_effect=lambda root: events.append("runtime") or "Lean (version 4.36.0, fixture)"), \
                patch.object(codec_stub, "collect", side_effect=lambda: events.append("collect") or (pair[0], bindings[0])):
            result = worker.bindings_endpoint(driver.ROOT, pair[0]["head"])
        self.assertEqual(events, ["runtime", "collect"])
        self.assertEqual(codec.decode(driver.canonical(result["binding"])), (pair[0], bindings[0]))

    def test_wrong_module_origin_or_runtime_rejects_before_collector(self):
        for wrong_path in (True, False):
            stub = SimpleNamespace(__file__="elsewhere.py" if wrong_path else str(driver.ROOT / "scripts/review_bindings.py"), collect=lambda: None)
            with patch.object(worker, "endpoint_modules"), \
                    patch.object(worker.importlib, "import_module", return_value=stub), \
                    patch.object(worker, "runtime_version", side_effect=ValueError("fixture")), \
                    patch.object(stub, "collect") as collect:
                with self.assertRaises((RuntimeError, ValueError)):
                    worker.bindings_endpoint(driver.ROOT, "a" * 40)
                collect.assert_not_called()


@unittest.skipUnless(HAS_BINDINGS, "fixed main / #2063 binding prerequisites not installed")
class OfflineContractTests(unittest.TestCase):
    """Portable fixture-only artifacts; no Git, process group or Lean required."""

    def fixture_artifact(self, *, executed=True, mutate=None):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        root = Path(temporary.name)
        snapshots, bindings, packets = __import__("test_review_binding_followup").fixture()
        pair = tuple(zip(snapshots, bindings))
        if mutate is not None:
            mutate(pair, packets)
        receipt = dict(format=live.FORMAT, collector="review_bindings.collect",
                       protocol={p: "d" * 64 for p in (*driver.PROTOCOL_FILES, *live.PROTOCOL_FILES)},
                       runner_sha256="e" * 64,
                       python=dict(version="3.12.0", implementation="cpython", executable_sha256="d" * 64), sides={})
        inputs = []
        for name, side in zip(("before", "after"), pair):
            path = root / (name + ".json")
            path.write_text(codec.encode(*side), encoding="utf-8", newline="\n")
            inputs.append(path)
            receipt["sides"][name] = dict(sha=side[0]["head"], tree="c" * 40, projected_packet_ids=[],
                toolchain="leanprover/lean4:v4.36.0", lean_version="Lean (version 4.36.0)",
                **{k: "d" * 64 for k in live.SIDE_FIELDS if k.endswith("_sha256")})
            receipt["sides"][name]["binding_sha256"] = driver.identity(side)
        states, packet_path = root / "states.json", root / "packets.jsonl"
        driver.write_json(states, {name: {"primary": dict(status="open", claimed=False, available=True)}
                                   for name in ("before", "after")})
        packet_path.write_text("".join(driver.canonical(p) + "\n" for p in packets), encoding="utf-8", newline="\n")
        output = root / "artifact"
        report = driver.replay_public_bindings(*inputs, states, packet_path, output,
                                              execution=receipt if executed else None)
        return output, report

    def test_existing_offline_replay_also_validates_unaffected_rows_and_history_before_compare(self):
        def private_packet(pair, packets):
            packets.append(dict(id="unaffected", evidence={}, unknown="PRIVATE_SENTINEL"))

        def private_source(pair, packets):
            pair[0][0]["questions"]["primary"]["changes"] = [dict(kind="reopened", source="PRIVATE_SENTINEL")]

        for mutate in (private_packet, private_source):
            with self.subTest(case=mutate.__name__), \
                    patch.object(driver, "_followup_comparison", side_effect=AssertionError("public validation first")):
                with self.assertRaisesRegex(driver.ReplayError, "^non_public_binding_input$"):
                    self.fixture_artifact(executed=False, mutate=mutate)

    def test_live_artifact_recomputes_without_posix_or_subprocess(self):
        with patch.object(driver, "execution_supported", return_value=False), \
                patch.object(driver.subprocess, "Popen", side_effect=AssertionError("offline only")):
            output, report = self.fixture_artifact()
            self.assertEqual(driver.recompute(output), report["compare"])

    def test_binding_files_are_mandatory_for_live_mode_even_after_resealing(self):
        for name in (driver.BINDING_EXECUTION_FILE, driver.BINDING_EVIDENCE_FILE):
            with self.subTest(file=name):
                output, _ = self.fixture_artifact()
                (output / name).unlink()
                sums = json.loads((output / "checksums.json").read_bytes())
                del sums[name]
                (output / "checksums.json").write_text(driver.canonical(sums) + "\n", encoding="utf-8")
                with self.assertRaises(driver.ReplayError):
                    driver.recompute(output)

    def test_cache_decision_tampering_is_rejected_after_checksum_resealing(self):
        output, report = self.fixture_artifact()
        report["artifact_key"] = "f" * 64
        (output / "report.json").write_text(driver.canonical(report) + "\n", encoding="utf-8")
        sums = json.loads((output / "checksums.json").read_bytes())
        sums["report.json"] = driver.digest((output / "report.json").read_bytes())
        (output / "checksums.json").write_text(driver.canonical(sums) + "\n", encoding="utf-8")
        with self.assertRaisesRegex(driver.ReplayError, "recomputed_evidence_mismatch"):
            driver.recompute(output)

    def test_eager_import_closure_and_reached_lazy_imports_are_pinned_without_importing(self):
        pending = ["review_bindings", "build_review", "review_impact", "review_exchange", "review_declarations",
                   "verify", "numeric_rule_trace", "review_ledger", "build_defect_ledger", "sync_registry",
                   "semantic_coverage", "verification.check_semantics_conformance", "generation.build_norm_verify"]
        seen = set()
        while pending:
            module = pending.pop()
            path = fixtures.SCRIPTS.joinpath(*module.split(".")).with_suffix(".py")
            if not path.is_file():
                path = fixtures.SCRIPTS.joinpath(*module.split("."), "__init__.py")
            if not path.is_file() or path in seen:
                continue
            seen.add(path)
            todo = list(ast.parse(path.read_text(encoding="utf-8")).body)
            while todo:
                node = todo.pop()
                if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                    continue
                if isinstance(node, ast.Import):
                    pending.extend(a.name for a in node.names)
                elif isinstance(node, ast.ImportFrom) and node.module:
                    pending.append(node.module)
                    pending.extend(node.module + "." + a.name for a in node.names)
                else:
                    todo.extend(ast.iter_child_nodes(node))
            pending.extend(".".join(module.split(".")[:i]) for i in range(1, len(module.split("."))))
        names = {path.relative_to(fixtures.SCRIPTS.parent).as_posix() for path in seen}
        self.assertLessEqual(names, set(driver.PROTOCOL_FILES) | set(live.PROTOCOL_FILES))


if __name__ == "__main__":
    unittest.main()
