"""Offline regressions for PR #2043 preflight and public-artifact consistency."""
from __future__ import annotations

import ast
from contextlib import redirect_stderr
from copy import deepcopy
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import textwrap
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_review_followup as fixtures
import review_followup as followup


class PreflightDependencyTests(fixtures.ReplayFixture):
    COLLECTORS = ("scripts/review_ledger.py", "scripts/build_defect_ledger.py",
                  "scripts/numeric_rule_trace.py", "scripts/norm_sources.py")

    def test_synchronizer_and_collector_drift_reject_both_sides(self):
        names = ("scripts/sync_registry.py", "scripts/law_departments.py", "scripts/practice_portal.py",
                 "scripts/topic_base.py", "scripts/semantic_coverage.py", *followup.COLLECTOR_FILES)
        for index, name in enumerate(names):
            original = (self.repo / name).read_text(encoding="utf-8")
            if name == "scripts/review_ledger.py":
                # Simulate an older collector that silently drops claims.
                changed_code = original.replace("grouped[cid].append(event)",
                                                'if kind != "claim": grouped[cid].append(event)')
                self.assertNotEqual(changed_code, original)
            else:
                changed_code = original + "\n# Changed endpoint dependency\n"
            self.write(name, changed_code)
            changed = self.commit([name])
            for side, endpoints in enumerate(((self.base, changed), (changed, self.base), (changed, changed))):
                with self.subTest(path=name, side=side), patch.object(followup, "prepare_endpoint") as prepare:
                    planned = followup.plan(self.repo, *endpoints)
                    self.assertEqual((planned["status"], planned["reason"]), ("incomplete", "incompatible_protocol"))
                    report = followup.run_plan(self.repo, planned, self.home / f"dependency-{index}-{side}")
                    self.assertEqual(report["reason"], "incompatible_protocol")
                    prepare.assert_not_called()
            self.write(name, original)
            self.commit([name])

    def test_missing_dependency_rejects_before_any_endpoint_execution(self):
        names = ("scripts/topic_base.py", "scripts/practice_portal.py", *self.COLLECTORS)
        for dependency, name in enumerate(names):
            original = (self.repo / name).read_text(encoding="utf-8")
            (self.repo / name).unlink()
            changed = self.commit([name])
            for index, endpoints in enumerate(((self.base, changed), (changed, self.base))):
                with self.subTest(path=name, side=index), patch.object(followup, "prepare_endpoint") as prepare:
                    report, _ = self.replay(*endpoints, name=f"missing-dependency-{dependency}-{index}")
                    self.assertEqual((report["status"], report["reason"]), ("incomplete", "git_failed"))
                    prepare.assert_not_called()
                    self.assertFalse(self.calls)
            self.write(name, original)
            self.commit([name])

    def test_unrelated_script_does_not_invalidate_collection(self):
        name = "scripts/repo_rsi_digest.py"
        self.write(name, "# CLI-only dependency of review_ledger.main\n")
        changed = self.commit([name])
        with patch.object(followup, "git", wraps=followup.git) as git:
            sides = followup.preflight(self.repo, self.base, changed)
        self.assertEqual(git.call_count, 2)
        self.assertEqual(sides["before"], sides["after"])


class ProtocolInventoryTests(unittest.TestCase):
    def test_synchronizer_and_collector_local_imports_are_pinned(self):
        # Walk lazy imports too, excluding CLI and rendering functions not called
        # by the endpoint. No Python code from either Git endpoint is executed.
        unrelated = {"scripts/build_review.py": {"build", "render_outputs"},
                     "scripts/review_ledger.py": {"main"},
                     "scripts/build_skeleton.py": {"main"},
                     "scripts/build_national_skeleton.py": {"build_all"}}
        pending, seen = ["scripts/sync_registry.py", "scripts/build_review.py"], set()
        while pending:
            name = pending.pop()
            if name in seen:
                continue
            seen.add(name)
            source = (fixtures.SCRIPTS.parent / name).read_text(encoding="utf-8")
            tree = ast.parse(source)
            tree.body = [node for node in tree.body if not (
                isinstance(node, ast.FunctionDef) and node.name in unrelated.get(name, ()))]
            for node in ast.walk(tree):
                modules = ([node.module] if isinstance(node, ast.ImportFrom) and node.module else
                           [alias.name for alias in node.names] if isinstance(node, ast.Import) else [])
                for module in modules:
                    path = "scripts/" + module.replace(".", "/") + ".py"
                    if (fixtures.SCRIPTS.parent / path).is_file():
                        pending.append(path)
        self.assertIn("scripts/semantic_coverage.py", seen)
        self.assertIn("scripts/practice_portal.py", seen)
        self.assertLessEqual(set(PreflightDependencyTests.COLLECTORS), seen)
        self.assertLessEqual(seen, set(followup.PROTOCOL_FILES),
                             "Register new collector imports in scripts/review_followup.py::PROTOCOL_FILES")

    def test_runner_identity_includes_collector_dependencies(self):
        with patch.object(followup, "file_hashes", wraps=followup.file_hashes) as hashes:
            followup.runner_identity()
        self.assertLessEqual(set(PreflightDependencyTests.COLLECTORS), set(hashes.call_args.args[1]))

    def test_malformed_batch_cannot_pass_preflight(self):
        paths = (*followup.PROTOCOL_FILES, "lean-toolchain", "lake-manifest.json")
        valid = b"".join(f"blob 1 {path}\nx\n".encode() for path in paths)
        for invalid in (valid[:-1], valid[:-2], valid + b"x", valid.replace(b"blob", b"tree", 1),
                        valid.replace(b"blob 1", b"blob -1", 1), valid.replace(b"scripts/", b"x/", 1)):
            with patch.object(followup, "git", return_value=invalid):
                with self.assertRaisesRegex(followup.ReplayError, "git_failed"):
                    followup.preflight_blobs(Path("."), "a" * 40)


class SkipEvidenceTests(fixtures.ReplayFixture):
    def test_skip_requires_consistent_endpoint_and_compilation_evidence(self):
        self.write("README.md", "Policy only\n")
        after = self.commit(["README.md"])
        report, output = self.replay(self.base, after)
        self.assertEqual(report["status"], "skipped")
        self.assertEqual(followup.recompute(output), report["compare"])
        sums = json.loads((output / "checksums.json").read_bytes())

        for case in ("changed", "bad_digest", "missing", "no_reuse", "non_boolean",
                     "opaque", "interval", "endpoint", "missing_sides", "derived_root",
                     "missing_protocol_source", "programmable_lake", "collector", "preflight",
                     "drop_python", "extra_file", "invalid_hash", "non_string_hash",
                     "missing_pin", "floating_pin", "non_string_pin"):
            with self.subTest(case=case):
                edited = deepcopy(report)
                side = edited["sides"]["after"]
                inputs = side["inputs"]
                if case == "changed":
                    inputs["compile"]["CnLaw/Semantics/Shared/Demo.lean"] = "c" * 64
                    inputs["compile_sha256"] = followup.identity(inputs["compile"])
                elif case in {"drop_python", "extra_file", "invalid_hash", "non_string_hash",
                              "missing_pin", "floating_pin", "non_string_pin"}:
                    for name, recorded in edited["sides"].items():
                        protocol = recorded["protocol"]
                        files = protocol["files"]
                        if case == "drop_python":
                            protocol["files"] = {k: v for k, v in files.items() if k.endswith(".lean")}
                        elif case == "extra_file":
                            files["extra.py"] = "a" * 64
                        elif case in {"invalid_hash", "non_string_hash"}:
                            files["scripts/review_queue.py"] = "x" * 64 if case == "invalid_hash" else 0
                        elif case == "missing_pin":
                            del protocol["toolchain"]
                        else:
                            protocol["toolchain"] = "leanprover/lean4:stable" if case == "floating_pin" else None
                        protocol["digest"] = followup.identity(protocol["files"])
                        edited["interval"]["preflight"][name] = deepcopy(protocol)
                elif case in {"collector", "preflight"}:
                    protocol = side["protocol"]
                    protocol["files"]["scripts/review_ledger.py"] = "f" * 64
                    protocol["digest"] = followup.identity(protocol["files"])
                    if case == "preflight":
                        edited["interval"]["preflight"]["after"] = deepcopy(protocol)
                elif case == "derived_root":
                    side["derived"]["root_sha256"] = "b" * 64
                elif case in {"missing_protocol_source", "programmable_lake"}:
                    for recorded in edited["sides"].values():
                        inventory = recorded["inputs"]["compile"]
                        if case == "missing_protocol_source":
                            del inventory["CnLawNormVerify/ReviewDeclarations.lean"]
                        else:
                            inventory["lakefile.lean"] = "d" * 64
                        recorded["inputs"]["compile_sha256"] = followup.identity(inventory)
                elif case == "bad_digest":
                    inputs["compile_sha256"] = "e" * 64
                elif case == "missing":
                    del inputs["compile"]
                elif case == "no_reuse":
                    inputs["external"]["reuse_allowed"] = False
                elif case == "non_boolean":
                    inputs["external"]["reuse_allowed"] = 1
                elif case == "opaque":
                    inputs["external"]["opaque_sources"] = ["Demo.lean"]
                elif case == "interval":
                    edited["interval"]["after"] = self.base
                elif case == "endpoint":
                    side["sha"] = self.base
                else:
                    del edited["sides"]
                raw = (followup.canonical(edited) + "\n").encode()
                (output / "report.json").write_bytes(raw)
                sums["report.json"] = followup.digest(raw)
                (output / "checksums.json").write_text(followup.canonical(sums), encoding="utf-8")
                with self.assertRaisesRegex(followup.ReplayError, "invalid_skip_evidence"):
                    followup.recompute(output)


class RecomputeIntegrityTests(unittest.TestCase):
    """Produce valid public inputs; corruption tests reseal file checksums."""

    REQUIRED = {
        "before.json", "after.json", "distribution-inputs.json", "comparison.json",
        "bundle/manifest.json", "bundle/questions.jsonl", "report.json",
        "anonymous-hints.json", "summary.md", "cost.json",
    }

    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.home = Path(temporary.name)
        self.root = self.home / "public"
        self.root.mkdir()
        current = fixtures.data(fixtures.question(), fixtures.question("control", roots=("Example.control",)))
        self.all_packets = list(fixtures.exchange.packets(current))
        states = {rid: dict(status="open", claimed=False, available=True) for rid in ("main", "control")}
        graph = {"Example.main": fixtures.declaration("Example.helper"),
                 "Example.helper": fixtures.declaration(value="b"), "Example.control": fixtures.declaration()}
        before = fixtures.snapshot(current, "a" * 40, graph)
        graph["Example.helper"]["value"] = "c" * 64
        after = fixtures.snapshot(current, "b" * 40, graph)
        sides = [dict(snapshot=snap, states=deepcopy(states), packets=deepcopy(self.all_packets))
                 for snap in (before, after)]
        self.public = followup.public_result(*sides)
        for name, snap in zip(("before", "after"), self.public["pair"]):
            followup.write_json(self.root / (name + ".json"), dict(format=followup.PUBLIC_SNAPSHOT,
                purpose="comparison_only", evidence=json.loads(fixtures.impact.encode(snap)),
                withheld=self.public["projections"][name]))
        followup.review_queue.write_bundle(self.root / "bundle", self.public["manifest"], self.public["packets"])
        for name, key in (("comparison", "comparison"), ("distribution-inputs", "context"),
                          ("anonymous-hints", "anonymous_hints")):
            followup.write_json(self.root / (name + ".json"), self.public[key])
        self.report = {key: self.public[key] for key in
                       ("per_question", "coverage", "counts", "anonymous_hints", "removed")}
        self.report.update(format=followup.FORMAT, purpose="human_follow_up", status="completed", reason="compared",
                           before="a" * 40, after="b" * 40, states=deepcopy(self.public["context"]["states"]),
                           compare=self.public["comparison"], packet_count=1)
        # Independently spell the existing v2 commitment, not the new helper.
        self.report["evidence_sha256"] = self.commitment(self.public["context"])
        followup.write_json(self.root / "report.json", self.report)
        followup.write_json(self.root / "cost.json", dict(wall_seconds=1.5, lean_builds=2))
        (self.root / "summary.md").write_text(followup.summary(self.report), encoding="utf-8", newline="\n")
        followup.write_json(self.root / "checksums.json", {
            name: followup.digest((self.root / name).read_bytes()) for name in sorted(self.REQUIRED)})
        self.original = {name: (self.root / name).read_bytes() for name in self.REQUIRED | {"checksums.json"}}

    def commitment(self, context):
        return followup.identity(dict(snapshots=self.public["pair"], manifest=self.public["manifest"],
            packets=self.public["packets"], per_question=self.report["per_question"],
            projections=self.public["projections"], context=context))

    def reset_files(self):
        for name, contents in self.original.items():
            (self.root / name).write_bytes(contents)

    def replace(self, name, contents, *, rehash=True):
        value = contents if isinstance(contents, bytes) else (followup.canonical(contents) + "\n").encode("utf-8")
        (self.root / name).write_bytes(value)
        if rehash and name != "checksums.json":
            sums = json.loads((self.root / "checksums.json").read_bytes())
            sums[name] = followup.digest(value)
            self.replace("checksums.json", sums)

    def assert_rejected(self, code):
        with self.assertRaisesRegex(followup.ReplayError, code):
            followup.recompute(self.root)

    def test_valid_artifact_and_cost_appendix_do_not_require_execution(self):
        with patch.object(followup, "execution_supported", return_value=False), \
                patch.object(followup.subprocess, "Popen") as popen:
            self.assertEqual(followup.recompute(self.root), self.report["compare"])
            self.replace("toolchain-setup-cost.json", dict(elapsed_seconds=3, exit_code=0, cache_hit=True))
            self.assertEqual(followup.recompute(self.root), self.report["compare"])
            self.assertEqual(json.loads((self.root / "report.json").read_bytes())["evidence_sha256"],
                             self.report["evidence_sha256"])
            popen.assert_not_called()

    def test_workflow_reuses_only_successful_verified_bundles(self):
        workflow = (fixtures.SCRIPTS.parent / ".github/workflows/review-evidence-followup.yml").read_text(encoding="utf-8")
        step = workflow.split("      - name: Select complete or incomplete output and summarize\n", 1)[1].split("      - name:", 1)[0]
        self.assertIn("COMPARE_OUTCOME: ${{ steps.compare.outcome }}", step)
        source = textwrap.dedent(step.split("python3 - <<'PY'\n", 1)[1].split("          PY", 1)[0])
        fallback = self.home / "review-followup-fallback"
        fallback.mkdir()
        (fallback / "summary.md").write_text("incomplete", encoding="utf-8")
        self.root = self.root.rename(self.home / "review-followup-public")
        key = "1" * 32
        appendix = self.home / "review-followup-setup-cost.json"

        def select(outcome, *, requested=key):
            dest = self.home / "outputs"
            dest.write_text("", encoding="utf-8")
            with patch.dict(os.environ, RUNNER_TEMP=str(self.home), ARTIFACT_KEY=requested,
                            GITHUB_RUN_ID="42", GITHUB_RUN_ATTEMPT="2", COMPARE_OUTCOME=outcome,
                            GITHUB_STEP_SUMMARY=str(self.home / "summary"), GITHUB_OUTPUT=str(dest)), \
                    patch.object(sys, "path", sys.path.copy()):
                exec(compile(source, "workflow-publication", "exec"), {})
            return dict(line.split("=", 1) for line in dest.read_text(encoding="utf-8").splitlines())

        incomplete = dict(name="review-followup-incomplete-42-2", path=str(fallback))
        self.replace("report.json", {**self.report, "artifact_key": key})
        self.assertEqual(select("failure"), incomplete)
        self.assertFalse((self.root / "inbox.json").exists())
        self.assertEqual(select("success", requested="2" * 32), incomplete)
        for missing in ("checksums.json", "bundle/questions.jsonl"):
            with self.subTest(missing=missing):
                path = self.root / missing
                original = path.read_bytes()
                path.unlink()
                self.assertEqual(select("success"), incomplete)
                path.write_bytes(original)
        self.replace("report.json", {**self.report, "artifact_key": key, "packet_count": 0})
        self.assertEqual(select("success"), incomplete)
        self.replace("report.json", {**self.report, "artifact_key": key})
        appendix.write_text('{"elapsed_seconds":3}', encoding="utf-8")
        self.assertEqual(select("success"), dict(name="review-followup-" + key, path=str(self.root)))
        self.assertEqual(followup.recompute(self.root), self.report["compare"])
        self.assertEqual((self.root / "toolchain-setup-cost.json").read_bytes(), appendix.read_bytes())
        index = json.loads((self.root / "inbox.json").read_bytes())
        self.assertEqual(list(index["tasks"]), ["main"])
        self.assertEqual(index["source"], "bundle/questions.jsonl")

    def test_checksum_manifest_requires_every_public_file_and_digest(self):
        sums = json.loads(self.original["checksums.json"])
        for missing in sorted(self.REQUIRED):
            with self.subTest(missing=missing):
                self.replace("checksums.json", {k: v for k, v in sums.items() if k != missing})
                self.assert_rejected("invalid_checksum_manifest")
        for malformed in ({}, [], None, {**sums, "cost.json": True}, {**sums, "cost.json": "a" * 63}):
            with self.subTest(manifest_type=type(malformed).__name__):
                self.replace("checksums.json", malformed)
                self.assert_rejected("invalid_checksum_manifest")

    def test_all_required_files_are_hashed_before_use(self):
        for name in sorted(self.REQUIRED):
            with self.subTest(path=name):
                self.reset_files()
                self.replace(name, self.original[name] + b"\n", rehash=False)
                self.assert_rejected("artifact_checksum_mismatch")

    def test_present_setup_appendix_must_be_in_checksum_manifest(self):
        self.replace("toolchain-setup-cost.json", {}, rehash=False)
        self.assert_rejected("invalid_checksum_manifest")

    def test_evidence_sha256_is_required_and_recomputed_after_file_rehash(self):
        for replacement in (None, "0" * 64):
            with self.subTest(digest=replacement):
                report = deepcopy(self.report)
                if replacement is None:
                    del report["evidence_sha256"]
                else:
                    report["evidence_sha256"] = replacement
                self.replace("report.json", report)
                self.assert_rejected("evidence_sha256_mismatch")

    def test_duplicate_keys_in_every_json_and_each_packet_line_are_rejected(self):
        paths = sorted(name for name in self.REQUIRED if name.endswith((".json", ".jsonl")))
        for name in ["checksums.json", *paths, "toolchain-setup-cost.json"]:
            with self.subTest(path=name):
                self.reset_files()
                raw = self.original.get(name, b'{"elapsed_seconds":3}\n')
                # Identical duplicate values were previously invisible to equality checks.
                value = json.loads(raw)
                key = next(iter(value), "empty_fixture")
                if not value:
                    raw = b'{"empty_fixture":null}\n'
                duplicate = (json.dumps(key) + ":" + followup.canonical(value.get(key)) + ",").encode("utf-8")
                self.replace(name, b"{" + duplicate + raw[1:])
                self.assert_rejected("invalid_artifact_json")

    def test_nested_duplicate_fields_and_nonfinite_cost_are_rejected(self):
        for raw in (b'{"measurement":{"seconds":1,"seconds":1}}\n', b'{"seconds":NaN}\n'):
            self.replace("cost.json", raw)
            self.assert_rejected("invalid_artifact_json")

    def test_second_jsonl_line_also_rejects_duplicate_keys(self):
        line = self.original["bundle/questions.jsonl"]
        self.replace("bundle/questions.jsonl", line + b'{"id":"main",' + line[1:])
        self.assert_rejected("invalid_artifact_json")

    def test_symlink_parents_inside_and_outside_artifact_are_rejected(self):
        for target in (self.home / "external-bundle", self.root / "internal-bundle"):
            bundle = self.root / "bundle"
            bundle.rename(target)
            try:
                try:
                    bundle.symlink_to(target, target_is_directory=True)
                except (OSError, NotImplementedError):
                    self.skipTest("host does not permit directory symlink fixtures")
                self.assert_rejected("invalid_checksum_path")
            finally:
                if bundle.is_symlink():
                    bundle.unlink()
                target.rename(bundle)

    def test_checksum_manifest_symlink_itself_is_rejected(self):
        path = self.root / "checksums.json"
        target = self.home / "checksums.json"
        path.rename(target)
        try:
            path.symlink_to(target)
        except (OSError, NotImplementedError):
            self.skipTest("host does not permit file symlink fixtures")
        self.assert_rejected("invalid_checksum_path")

    def test_report_and_summary_must_match_recomputed_public_result(self):
        for field, value in (("before", "c" * 40), ("status", "skipped"), ("packet_count", True), ("states", {})):
            with self.subTest(field=field):
                self.reset_files()
                self.replace("report.json", {**self.report, field: value})
                self.assert_rejected("recomputed_evidence_mismatch")
        self.reset_files()
        self.replace("summary.md", b"# Different public conclusion\n")
        self.assert_rejected("recomputed_evidence_mismatch")

    def test_unaffected_extra_packet_cannot_be_silently_discarded_even_if_resealed(self):
        context = deepcopy(self.public["context"])
        context["packets"].append(next(p for p in self.all_packets if p["id"] == "control"))
        self.replace("distribution-inputs.json", context)
        self.replace("report.json", {**self.report, "evidence_sha256": self.commitment(context)})
        self.assert_rejected("invalid_distribution_packet")

    def test_packet_state_must_match_context_even_when_material_key_is_unchanged(self):
        context = deepcopy(self.public["context"])
        context["states"]["after"]["main"]["status"] = "reopened"
        # Both statuses are available and outside the evidence material key.
        self.replace("distribution-inputs.json", context)
        self.assert_rejected("distribution_state_mismatch")

    def test_malformed_missing_duplicate_private_and_stale_distribution_packets(self):
        original = self.public["context"]
        cases = []
        for packets in (None, [], [*original["packets"], *original["packets"]], [dict(id="main")]):
            cases.append({**deepcopy(original), "packets": packets})
        for field, value in (("key", "0" * 24), ("summary", "different material"),
                              ("claimed", 1), ("reviewer", "PRIVATE_SENTINEL")):
            context = deepcopy(original)
            context["packets"][0][field] = value
            cases.append(context)
        for index, context in enumerate(cases):
            with self.subTest(context=index):
                self.replace("distribution-inputs.json", context)
                with self.assertRaises(followup.ReplayError):
                    followup.recompute(self.root)
        with redirect_stderr(io.StringIO()) as errors:
            self.assertEqual(followup.main(["recompute", str(self.root)]), 2)
        self.assertNotIn("PRIVATE_SENTINEL", errors.getvalue())

    def test_state_inventory_and_available_semantics_are_checked(self):
        for mutation in ("missing", "extra", "available", "claimed", "status"):
            context = deepcopy(self.public["context"])
            states = context["states"]["before"]
            if mutation == "missing":
                del states["control"]
            elif mutation == "extra":
                states["unknown"] = deepcopy(states["main"])
            else:
                states["main"][mutation] = {"available": False, "claimed": 0, "status": ["open"]}[mutation]
            self.replace("distribution-inputs.json", context)
            with self.subTest(mutation=mutation), self.assertRaises(followup.ReplayError):
                followup.recompute(self.root)

    def test_anonymous_projection_must_describe_actual_masked_changes(self):
        doc = json.loads(self.original["after.json"])
        doc["withheld"] = {"main": dict(changes=[0], original_material_sha256="d" * 64)}
        self.replace("after.json", doc)
        self.assert_rejected("invalid_public_projection")


class WorkflowCacheTests(unittest.TestCase):
    def test_reuse_requires_main_event_and_same_repository(self):
        path = ".github/workflows/review-evidence-followup.yml"
        workflow = (fixtures.SCRIPTS.parent / path).read_text(encoding="utf-8")
        step = workflow.split("      - name: Reuse an existing complete public artifact\n", 1)[1]
        source = textwrap.dedent(step.split("python3 - <<'PY'\n", 1)[1].split("          PY", 1)[0])
        key, repo = "a" * 32, "owner/repo"
        artifact = dict(name="review-followup-" + key, expired=False, size_in_bytes=10,
                        workflow_run={"id": 42}, id=7)
        valid = dict(path=path, conclusion="success", event="push", head_branch="main",
                     head_repository={"full_name": repo})
        for change, expected in (
                ({}, "true"), (dict(event="workflow_dispatch"), "true"),
                (dict(event="pull_request"), "false"), (dict(event=None), "false"),
                (dict(head_branch="topic"), "false"), (dict(head_branch=None), "false"),
                (dict(head_repository={"full_name": "other/repo"}), "false"),
                (dict(head_repository=None), "false"), (dict(head_repository={}), "false"),
                (dict(path="other.yml"), "false"), (dict(conclusion="failure"), "false")):
            with self.subTest(change=change), tempfile.TemporaryDirectory() as temporary:
                root = Path(temporary)
                replies = [subprocess.CompletedProcess([], 0, stdout=json.dumps(value))
                           for value in ([{"artifacts": [artifact]}], {**valid, **change})]
                with patch.dict(os.environ, GITHUB_REPOSITORY=repo, GITHUB_RUN_ID="43", ARTIFACT_KEY=key,
                                GITHUB_OUTPUT=str(root / "output"), GITHUB_STEP_SUMMARY=str(root / "summary")), \
                        patch.object(subprocess, "run", side_effect=replies):
                    exec(compile(source, "workflow-reuse", "exec"), {})
                self.assertEqual((root / "output").read_text().strip(), "duplicate=" + expected)
                self.assertEqual((root / "summary").exists(), expected == "true")

    def test_restore_is_exact_read_only_and_install_remains_on_misses(self):
        workflow = (fixtures.SCRIPTS.parent / ".github/workflows/review-evidence-followup.yml").read_text(encoding="utf-8")
        step = workflow.split("      - name: Restore the compatible pinned Lean toolchain\n", 1)[1].split("      - name:", 1)[0]
        self.assertIn("uses: actions/cache/restore@v5", step)
        self.assertIn("key: elan-${{ runner.os }}-${{ hashFiles('lean-toolchain') }}", step)
        self.assertIn("path: ~/.elan", step)
        self.assertIn("toolchain_cache_compatible == 'true'", step)
        self.assertIn("needs_lean == 'true'", step)
        self.assertIn("duplicate == 'false'", step)
        self.assertNotIn("restore-keys:", workflow)
        self.assertNotIn("uses: actions/cache/save", workflow)
        self.assertNotIn("uses: actions/cache@", workflow)
        install = workflow.split("      - name: Install the matching pinned Lean toolchain\n", 1)[1].split("      - name:", 1)[0]
        self.assertNotIn("cache-hit !=", install)
        self.assertIn('toolchain install "$toolchain"', install)

    def test_cache_eligibility_uses_both_preflight_pins_and_requires_ready_plan(self):
        workflow = (fixtures.SCRIPTS.parent / ".github/workflows/review-evidence-followup.yml").read_text(encoding="utf-8")
        step = workflow.split("      - name: Preflight both endpoints", 1)[1].split("      - name:", 1)[0]
        source = textwrap.dedent(step.split("python3 - <<'PY'\n", 1)[1].split("          PY", 1)[0])
        pin = (fixtures.SCRIPTS.parent / "lean-toolchain").read_text(encoding="utf-8").strip()
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            previous = Path.cwd()
            try:
                os.chdir(root)
                (root / "lean-toolchain").write_text(pin + "\n", encoding="utf-8")
                for status, old, new, expected in (
                    ("ready", pin, pin, "true"), ("ready", "leanprover/lean4:v4.35.0", pin, "false"),
                    ("ready", pin, "leanprover/lean4:v4.35.0", "false"), ("incomplete", pin, pin, "false")):
                    plan = dict(artifact_key="a" * 32, status=status, needs_lean=True,
                                preflight={"before": {"toolchain": old}, "after": {"toolchain": new}})
                    (root / "review-followup-plan.json").write_text(json.dumps(plan), encoding="utf-8")
                    (root / "output").write_text("", encoding="utf-8")
                    with patch.dict(os.environ, RUNNER_TEMP=str(root), GITHUB_OUTPUT=str(root / "output")):
                        exec(compile(source, "workflow-plan-metadata", "exec"), {})
                    self.assertIn("toolchain_cache_compatible=" + expected + "\n", (root / "output").read_text())
            finally:
                os.chdir(previous)


if __name__ == "__main__":
    unittest.main()
