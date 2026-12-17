"""Small repeatable fixtures; run: python -m unittest discover -s scripts/tests -p test_review_queue.py -v."""
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_review_followup as fixtures
import build_review as review
import review_desk
import review_exchange as exchange
import review_impact as impact
import review_queue as queue


def question(rid, **extra):
    row = dict(id=rid, edition="edition", dep="示例", title="公开依据",
               headline="原问题", summary="原材料", aliases=[], other=[],
               theorems=["Example.main", "Example.support"],
               evidence=dict(files=["Example.lean"], sources=[["scan", rid]],
                             theorems=["Example.main", "Example.support"]))
    row.update(extra)
    return row


def data(*rows):
    result = dict(edition="edition", groups=[deepcopy(list(rows)), [], [], []])
    for row in result["groups"][0]:
        row["key"] = review.question_key(row)
    return result


def snapshot(current, head):
    return impact.decode(impact.encode(impact.snapshot(current, head)))


def unlinked(rid, **extra):
    return question(rid, theorems=[],
                    evidence=dict(files=[], sources=[["scan", rid]], theorems=[]), **extra)


class PublicationTests(fixtures.ReplayFixture):
    def test_anonymous_prior_material_cannot_be_restored_as_an_original(self):
        public = deepcopy(self.current)
        self.reopen_current()
        self.save_fixture()
        before = self.commit(["docs/review/links/reopened.jsonl", "data/replay-fixture.json"])
        self.current = public
        after = self.changed()
        _, output = self.replay(before, after)
        self.assertIn("main", json.loads((output / "before.json").read_bytes())["withheld"])
        with self.assertRaisesRegex(ValueError, "anonymous comparison"):
            review_desk.from_artifact(public, output, before, after, output / "bundle")

    def test_verified_publication_checks_the_interval_and_current_material(self):
        after = self.changed()
        _, output = self.replay(self.base, after)
        bundle = output / "bundle"
        selected = review_desk.from_artifact(self.current, output, self.base, after, bundle)
        self.assertEqual([x["id"] for x in selected["pilot"]], ["main"])
        with self.assertRaises(ValueError):
            review_desk.from_artifact(self.current, output, after, self.base, bundle)
        with self.assertRaises(ValueError):
            review_desk.from_artifact(data(question("other")), output, self.base, after, bundle)
        (output / "before.json").unlink()
        with self.assertRaises((RuntimeError, OSError)):
            review_desk.from_artifact(self.current, output, self.base, after, bundle)


class QueueTests(unittest.TestCase):
    def setUp(self):
        self.old = data(question("main"), question("control"))
        self.current = data(question("main", headline="请核对修订范围", summary="修订材料"),
                            question("control"))
        self.before = snapshot(self.old, "before")
        self.after = snapshot(self.current, "after")
        self.report = impact.compare(self.before, self.after)

    def build(self, packets=None):
        return queue.build_queue(self.before, self.after, self.report,
                                 exchange.packets(self.current) if packets is None else packets)

    def test_desk_selects_only_current_packets_and_checks_complete_bundle(self):
        manifest, packets = queue.build_bundle(self.before, self.after, None, exchange.packets(self.current))
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp) / "bundle"
            queue.write_bundle(folder, manifest, packets)

            def select():
                return review_desk.select(self.current, self.before, self.after, folder)

            selected = select()
            self.assertEqual(list(exchange.packets(selected)), packets)
            self.assertEqual([x["id"] for x in selected["pilot"]], ["main"])
            self.assertEqual(selected["followUp"]["changes"]["main"]["material"],
                             ["primary.headline", "primary.summary"])
            original = (folder / "questions.jsonl").read_text(encoding="utf-8")
            for bad in ("", original * 2, review.canonical(dict(packets[0], line=999)),
                        review.canonical(next(exchange.packets(self.old))),
                        original + review.canonical(list(exchange.packets(self.current))[1])):
                (folder / "questions.jsonl").write_text(bad, encoding="utf-8")
                with self.assertRaises(ValueError):
                    select()
            (folder / "questions.jsonl").write_text(original, encoding="utf-8")
            manifest["queue"][0]["material"] = []
            (folder / "manifest.json").write_text(review.canonical(manifest), encoding="utf-8")
            with self.assertRaises(ValueError):
                select()

    def test_one_changed_primary_has_current_material_and_public_fields(self):
        expected_key = review.digest(review.canonical(self.after["questions"]["main"]))[:24]
        self.assertEqual(self.build(), [dict(id="main", title="公开依据", headline="请核对修订范围",
                                            key=expected_key, material=["primary.headline", "primary.summary"],
                                            paths=[])])
        self.assertNotEqual(self.old["groups"][0][0]["key"], expected_key)
        self.assertEqual(json.loads(json.dumps(self.build(), ensure_ascii=False)), self.build())

    def test_identical_snapshots_and_head_only_change_do_not_queue(self):
        for after in (self.after, dict(self.after, head="another-head")):
            with self.subTest(head=after["head"]):
                result = queue.build_queue(self.after, after, impact.compare(self.after, after),
                                           exchange.packets(self.current))
                self.assertEqual(result, [])

    def test_stale_material_old_key_and_relabelled_old_packet_are_isolated(self):
        old_packet = next(exchange.packets(self.old))
        current_packet = next(exchange.packets(self.current))
        cases = [old_packet, dict(current_packet, key=old_packet["key"]),
                 dict(old_packet, key=current_packet["key"])]
        for packet, reason in zip(cases, ("stale_material", "stale_key", "stale_material")):
            with self.subTest(key=packet["key"], headline=packet["headline"]):
                manifest, questions = queue.build_bundle(self.before, self.after, self.report, [packet])
                self.assertEqual(self.build([packet]), [])
                self.assertEqual(questions, [])
                self.assertEqual(manifest["excluded"], [dict(id="main", reason=reason)])

    def test_changed_source_with_its_own_valid_key_is_not_after_material(self):
        for field in ("files", "sources", "theorems"):
            packet = next(exchange.packets(self.current))
            packet = deepcopy(packet)
            packet["evidence"][field][0] = ["another-scan", "main"] if field == "sources" else "Other"
            packet["key"] = review.question_key(packet)
            with self.subTest(field=field):
                manifest, questions = queue.build_bundle(self.before, self.after, self.report, [packet])
                self.assertEqual(questions, [])
                self.assertEqual(manifest["excluded"], [dict(id="main", reason="stale_material")])

    def test_only_primary_id_matches_even_when_alias_has_its_own_packet(self):
        for current in (self.old, self.current):
            row = current["groups"][0][0]
            row["aliases"] = ["alias"]
            row["other"] = [dict(id="alias", title="次来源")]
            row["evidence"]["sources"].append(["scan", "alias"])
            row["key"] = review.question_key(row)
        self.before = snapshot(self.old, "before")
        self.after = snapshot(self.current, "after")
        self.report = impact.compare(self.before, self.after)
        alias_packets = list(exchange.packets(data(question("alias"))))
        self.assertEqual(self.build(alias_packets), [])
        result = self.build(iter(alias_packets + list(exchange.packets(self.current))))
        self.assertEqual([entry["id"] for entry in result], ["main"])

    def test_private_note_records_do_not_supply_packets_or_leak_into_output(self):
        current = next(exchange.packets(self.current))
        private = dict(reason="PRIVATE_REASON", preparation="PRIVATE_PREPARATION",
                       choice="yes", finished=True, reviewer="PRIVATE_REVIEWER")
        for key in (self.old["groups"][0][0]["key"], current["key"]):
            with self.subTest(key=key):
                self.assertEqual(self.build([dict(id="main", key=key, **private)]), [])
        public = self.build([current])
        manifest, packets = queue.build_bundle(self.before, self.after, self.report,
                                               [dict(current, **private)])
        self.assertEqual(manifest["queue"], [])
        self.assertEqual(packets, [])
        self.assertEqual(manifest["excluded"], [dict(id="main", reason="personal_record")])
        self.assertNotIn("PRIVATE_", review.canonical(manifest))
        self.assertEqual(set(public[0]), {"id", "title", "headline", "key", "material", "paths"})

    def test_unavailable_missing_and_removed_questions_do_not_queue(self):
        current = next(exchange.packets(self.current))
        self.assertEqual(self.build([]), [])
        for extra in (dict(status="confirmed"), dict(status="independent"),
                      dict(status="adopted"), dict(status="decision"), dict(claimed=True)):
            with self.subTest(extra=extra):
                self.assertEqual(self.build([dict(current, **extra)]), [])
        reopened = dict(current, claimed=True, status="reopened")
        self.assertEqual(self.build([reopened]), self.build([current]))
        after = snapshot(data(question("control")), "after")
        result = queue.build_queue(self.before, after, impact.compare(self.before, after),
                                   exchange.packets(self.old))
        self.assertEqual(result, [])

    def test_dependency_only_change_preserves_path_and_may_keep_the_key(self):
        before = deepcopy(self.after)
        before["declarations"] = {
            "Example.main": dict(type="a" * 64, value="b" * 64, deps=["Example.helper"]),
            "Example.support": dict(type="a" * 64, value=None, deps=[]),
            "Example.helper": dict(type="a" * 64, value="c" * 64, deps=[]),
        }
        after = deepcopy(before)
        after["declarations"]["Example.helper"]["value"] = "d" * 64
        before, after = [impact.decode(impact.encode(side)) for side in (before, after)]
        report = impact.compare(before, after)
        result = queue.build_queue(before, after, report, exchange.packets(self.current))
        main = next(entry for entry in result if entry["id"] == "main")
        self.assertEqual(main["material"], [])
        self.assertEqual(main["paths"], [["Example.main", "Example.helper"]])
        self.assertEqual(main["key"], self.current["groups"][0][0]["key"])
        main["paths"][0].append("local edit")
        self.assertEqual(report["affected"]["main"]["paths"], [["Example.main", "Example.helper"]])

    def test_report_for_different_snapshots_is_rejected_even_with_same_heads(self):
        stale = impact.compare(self.before, dict(self.before, head=self.after["head"]))
        self.assertEqual(stale["after"], self.report["after"])
        with self.assertRaisesRegex(ValueError, "report"):
            queue.build_queue(self.before, self.after, stale, exchange.packets(self.current))

    def test_output_is_sorted_and_does_not_mutate_inputs(self):
        current = data(question("z", summary="new"), question("a", summary="new"))
        before = snapshot(data(question("z"), question("a")), "before")
        after = snapshot(current, "after")
        report = impact.compare(before, after)
        packets = list(exchange.packets(current))
        inputs = deepcopy((before, after, report, packets))
        result = queue.build_queue(before, after, report, iter(packets))
        self.assertEqual([entry["id"] for entry in result], ["a", "z"])
        result[0]["material"].append("local edit")
        self.assertEqual((before, after, report, packets), inputs)

    def test_duplicate_current_packet_is_isolated(self):
        packet = next(exchange.packets(self.current))
        manifest, questions = queue.build_bundle(self.before, self.after, self.report, iter([packet, packet]))
        self.assertEqual(manifest["queue"], [])
        self.assertEqual(questions, [])
        self.assertEqual(manifest["excluded"], [dict(id="main", reason="duplicate_packet")])

    def test_cli_uses_existing_snapshots_collect_and_packets(self):
        with tempfile.TemporaryDirectory() as folder:
            before, after = [Path(folder, name) for name in ("before.json", "after.json")]
            for path, value in ((before, self.before), (after, self.after)):
                path.write_text(impact.encode(value), encoding="utf-8", newline="\n")
            for old_path, expected in ((before, self.build()), (after, [])):
                with self.subTest(before=old_path.name), \
                        patch.object(sys, "argv", ["review_queue.py", str(old_path), str(after)]), \
                        patch.object(review, "collect", return_value=self.current) as collect, \
                        patch.object(exchange, "packets", wraps=exchange.packets) as packets, \
                        patch.object(impact, "decode", wraps=impact.decode) as decode, \
                        patch.object(impact, "compare", wraps=impact.compare) as compare, \
                        redirect_stdout(io.StringIO()) as output:
                    queue.main()
                    self.assertEqual(json.loads(output.getvalue()), expected)
                    collect.assert_called_once_with()
                    packets.assert_called_once_with(self.current)
                    self.assertEqual(decode.call_count, 2)
                    compare.assert_called_once()

    def test_cli_rejects_non_snapshot_before_collecting_or_printing_queue(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder, "notes.json")
            path.write_text('{"records":[]}', encoding="utf-8")
            with patch.object(sys, "argv", ["review_queue.py", str(path), str(path)]), \
                    patch.object(review, "collect") as collect, \
                    redirect_stdout(io.StringIO()) as output, redirect_stderr(io.StringIO()):
                with self.assertRaises(SystemExit) as stopped:
                    queue.main()
                self.assertEqual(stopped.exception.code, 2)
                collect.assert_not_called()
                self.assertEqual(output.getvalue(), "")


class BundleTests(unittest.TestCase):
    def setUp(self):
        self.old = data(question("real"), question("second"), question("removed"),
                        question("stale"), unlinked("unlinked"), question("confirmed"),
                        question("unchanged"))
        self.current = data(question("real", headline="changed"), question("second", headline="changed"),
                            question("added"), question("stale", headline="changed"),
                            unlinked("unlinked", headline="changed"),
                            question("confirmed", headline="changed", status="confirmed"),
                            question("unchanged"))
        self.before = snapshot(self.old, "before")
        self.after = snapshot(self.current, "after")
        self.report = impact.compare(self.before, self.after)
        old_rows = {row["id"]: row for row in self.old["groups"][0]}
        packet_rows = [old_rows[row["id"]] if row["id"] == "stale" else row
                       for row in self.current["groups"][0]]
        self.packet_data = data(*packet_rows, old_rows["removed"])
        self.packets = list(exchange.packets(self.packet_data))

    def build(self, packets=None):
        return queue.build_bundle(self.before, self.after, self.report,
                                  iter(self.packets if packets is None else packets))

    def test_batch_keeps_four_current_questions_and_explains_three_exclusions(self):
        self.assertEqual(len(self.report["affected"]), 7)
        manifest, questions = self.build()
        expected = ["added", "real", "second", "unlinked"]
        self.assertEqual([entry["id"] for entry in manifest["queue"]], expected)
        self.assertEqual([packet["id"] for packet in questions], expected)
        self.assertEqual({entry["id"]: entry["reason"] for entry in manifest["excluded"]},
                         dict(removed="removed", confirmed="missing_or_unavailable", stale="stale_material"))
        self.assertEqual(set(manifest["evidence"]), set(self.report["affected"]))
        self.assertNotIn("unchanged", manifest["evidence"])
        self.assertEqual(manifest["coverage"], {
            "compared_declarations": False, "uncompiled_sides": ["before", "after"],
            "unlinked": {"unlinked": ["before", "after"]}, "unresolved": {}})
        self.assertEqual(manifest["purpose"], "human_follow_up")
        self.assertEqual(queue.build_queue(self.before, self.after, self.report, iter(self.packets)),
                         manifest["queue"])

    def test_evidence_has_exact_old_new_material_and_reusable_keys(self):
        manifest, _ = self.build()
        for rid, evidence in manifest["evidence"].items():
            for side, source in (("before", self.before), ("after", self.after)):
                material = source["questions"].get(rid)
                with self.subTest(id=rid, side=side):
                    if material is None:
                        self.assertIsNone(evidence[side])
                    else:
                        self.assertEqual(evidence[side]["material"], material)
                        self.assertEqual(evidence[side]["key"], review.digest(review.canonical(material))[:24])
            self.assertEqual(evidence["material"], self.report["affected"][rid]["material"])
            self.assertEqual(evidence["paths"], self.report["affected"][rid]["paths"])

    def test_packets_keep_original_format_and_work_with_existing_prepare(self):
        manifest, questions = self.build()
        original = {packet["id"]: packet for packet in self.packets}
        self.assertEqual(questions, [original[entry["id"]] for entry in manifest["queue"]])
        answers = [dict(id=packet["id"], key=packet["key"], assessment="unknown",
                        reason="人工核对", sources=[]) for packet in questions]
        prepared = exchange.prepare(self.current, map(review.canonical, questions),
                                    map(review.canonical, answers), "local test")
        self.assertEqual([record["id"] for record in prepared["records"]],
                         [packet["id"] for packet in questions])
        self.assertTrue(all(not record["finished"] for record in prepared["records"]))

    def test_personal_note_and_private_packet_do_not_leak_or_block_other_questions(self):
        packets = deepcopy(self.packets)
        for packet in packets:
            if packet["id"] == "real":
                packet["preparation"] = "PRIVATE_CONTENT"
        packets.append(dict(id="second", key="old", reason="PRIVATE_CONTENT", finished=True))
        manifest, questions = self.build(packets)
        self.assertEqual([packet["id"] for packet in questions], ["added", "second", "unlinked"])
        self.assertIn(dict(id="real", reason="personal_record"), manifest["excluded"])
        self.assertNotIn("PRIVATE_CONTENT", review.canonical([manifest, questions]))

    def test_invalid_duplicate_and_unavailable_packets_isolate_only_their_ids(self):
        for kind in ("invalid", "duplicate", "unavailable"):
            packets = deepcopy(self.packets)
            packet = next(packet for packet in packets if packet["id"] == "real")
            if kind == "invalid":
                packet["evidence"] = None
            elif kind == "duplicate":
                packets.append(deepcopy(packet))
            else:
                packet["claimed"] = True
            manifest, questions = self.build(packets)
            with self.subTest(kind=kind):
                reason = dict(invalid="invalid_packet", duplicate="duplicate_packet", unavailable="unavailable")[kind]
                self.assertIn(dict(id="real", reason=reason), manifest["excluded"])
                self.assertEqual([packet["id"] for packet in questions], ["added", "second", "unlinked"])

    def test_no_theorems_without_material_changes_only_warns(self):
        current = data(unlinked("one"), unlinked("two"), unlinked("three"))
        before, after = snapshot(current, "before"), snapshot(current, "after")
        manifest, questions = queue.build_bundle(before, after, None, exchange.packets(current))
        self.assertEqual(manifest["queue"], [])
        self.assertEqual(manifest["excluded"], [])
        self.assertEqual(manifest["evidence"], {})
        self.assertEqual(questions, [])
        self.assertEqual(manifest["coverage"]["unlinked"],
                         {rid: ["before", "after"] for rid in ("one", "two", "three")})

    def test_unresolved_roots_warn_without_manufacturing_or_blocking_changes(self):
        for changed in (False, True):
            current = data(question("one", headline="changed" if changed else "original"))
            before = snapshot(data(question("one", headline="original")), "before")
            after = snapshot(current, "after")
            before["declarations"] = after["declarations"] = {}
            manifest, questions = queue.build_bundle(before, after, None, exchange.packets(current))
            with self.subTest(changed=changed):
                self.assertEqual(len(questions), int(changed))
                self.assertEqual(manifest["excluded"], [])
                self.assertEqual(manifest["coverage"]["unresolved"], {
                    "one": {side: ["Example.main", "Example.support"] for side in ("before", "after")}})

    def test_dependency_changes_export_same_key_paths_and_old_new_declarations(self):
        current = data(question("one"))
        before = snapshot(current, "before")
        before["declarations"] = {
            "Example.main": dict(type="a" * 64, value=None, deps=["Example.window"]),
            "Example.support": dict(type="b" * 64, value=None, deps=["Example.window"]),
            "Example.window": dict(type="c" * 64, value="d" * 64, deps=[]),
        }
        after = deepcopy(before)
        after["head"] = "after"
        after["declarations"]["Example.window"]["value"] = "e" * 64
        report = impact.compare(before, after)
        packets = list(exchange.packets(current))
        with patch.object(impact, "compare", wraps=impact.compare) as compare, \
                patch.object(review, "digest", wraps=review.digest) as digest, \
                patch.object(review, "evidence_material", wraps=review.evidence_material) as project, \
                patch.object(review, "question_key", side_effect=AssertionError("redundant packet hash")):
            manifest, questions = queue.build_bundle(before, after, report, iter(packets))
            compare.assert_called_once_with(before, after)
            self.assertEqual(digest.call_count, 1)
            self.assertEqual(project.call_count, 1)
        entry = manifest["queue"][0]
        self.assertEqual(entry["key"], packets[0]["key"])
        self.assertEqual(entry["material"], [])
        self.assertEqual(entry["paths"], [["Example.main", "Example.window"], ["Example.support", "Example.window"]])
        self.assertEqual(manifest["evidence"]["one"]["before"], manifest["evidence"]["one"]["after"])
        self.assertEqual(manifest["declaration_evidence"]["Example.window"], {
            "before": before["declarations"]["Example.window"],
            "after": after["declarations"]["Example.window"], "changes": ["value"]})
        self.assertEqual(questions, packets)

    def test_removed_declaration_has_explicit_null_new_evidence(self):
        current = data(question("one", theorems=["Example.main"],
                                evidence=dict(files=[], sources=[["scan", "one"]], theorems=["Example.main"])))
        before = snapshot(current, "before")
        before["declarations"] = {"Example.main": dict(type="a" * 64, value=None, deps=[])}
        after = deepcopy(before)
        after["declarations"] = {}
        manifest, questions = queue.build_bundle(before, after, None, exchange.packets(current))
        self.assertEqual(len(questions), 1)
        self.assertEqual(manifest["declaration_evidence"]["Example.main"], {
            "before": before["declarations"]["Example.main"], "after": None, "changes": ["removed"]})
        self.assertIn("one", manifest["coverage"]["unresolved"])

    def test_output_is_independent_and_deterministic_for_packet_iteration_order(self):
        saved = deepcopy((self.before, self.after, self.report, self.packets))
        manifest, questions = self.build()
        reordered = self.build(list(reversed(self.packets)))
        self.assertEqual(review.canonical([manifest, questions]), review.canonical(reordered))
        questions[0]["evidence"]["sources"].append(["local", "edit"])
        manifest["evidence"]["real"]["after"]["material"]["primary"]["title"] = "local edit"
        manifest["coverage"]["unlinked"]["unlinked"].append("local edit")
        self.assertEqual((self.before, self.after, self.report, self.packets), saved)

    def test_bundle_files_are_deterministic_utf8_and_reject_existing_directory(self):
        manifest, questions = self.build()
        with tempfile.TemporaryDirectory() as folder:
            first, second = Path(folder, "first"), Path(folder, "second")
            queue.write_bundle(first, manifest, questions)
            queue.write_bundle(second, *self.build(list(reversed(self.packets))))
            self.assertEqual({path.name for path in first.iterdir()}, {"questions.jsonl", "manifest.json"})
            saved = {}
            for name in ("questions.jsonl", "manifest.json"):
                raw = (first / name).read_bytes()
                saved[name] = raw
                self.assertEqual(raw, (second / name).read_bytes())
                self.assertFalse(raw.startswith(b"\xef\xbb\xbf"))
                self.assertNotIn(b"\r", raw)
                self.assertTrue(raw.endswith(b"\n"))
                raw.decode("utf-8")
            self.assertEqual(json.loads(saved["manifest.json"]), manifest)
            self.assertEqual([json.loads(line) for line in saved["questions.jsonl"].splitlines()], questions)
            with self.assertRaises(FileExistsError):
                queue.write_bundle(first, manifest, [])
            self.assertEqual({name: (first / name).read_bytes() for name in saved}, saved)

    def test_existing_file_and_empty_directory_are_never_overwritten(self):
        manifest, questions = self.build()
        with tempfile.TemporaryDirectory() as folder:
            file, empty = Path(folder, "file"), Path(folder, "empty")
            file.write_text("sentinel", encoding="utf-8")
            empty.mkdir()
            for destination in (file, empty):
                with self.subTest(destination=destination.name), self.assertRaises(FileExistsError):
                    queue.write_bundle(destination, manifest, questions)
            self.assertEqual(file.read_text(encoding="utf-8"), "sentinel")
            self.assertEqual(list(empty.iterdir()), [])

    def test_empty_queue_exports_coverage_with_empty_questions_file(self):
        manifest, questions = queue.build_bundle(self.after, self.after, None, iter(self.packets))
        with tempfile.TemporaryDirectory() as folder:
            output = Path(folder, "bundle")
            queue.write_bundle(output, manifest, questions)
            self.assertEqual((output / "questions.jsonl").read_bytes(), b"")
            exported = json.loads((output / "manifest.json").read_text(encoding="utf-8"))
            self.assertEqual(exported["queue"], [])
            self.assertEqual(exported["coverage"]["unlinked"], {"unlinked": ["before", "after"]})

    def test_serialization_failure_does_not_create_directory(self):
        manifest, _ = self.build()
        with tempfile.TemporaryDirectory() as folder:
            output = Path(folder, "bundle")
            with self.assertRaises(TypeError):
                queue.write_bundle(output, manifest, [dict(unserializable=object())])
            self.assertFalse(output.exists())

    def test_write_failure_removes_only_new_bundle_files(self):
        manifest, questions = self.build()
        real_open = Path.open
        with tempfile.TemporaryDirectory() as folder:
            output = Path(folder, "bundle")
            sentinel = Path(folder, "keep")
            sentinel.write_bytes(b"sentinel")

            def failing_open(path, *args, **kwargs):
                if path == output / "manifest.json":
                    raise OSError("simulated write failure")
                return real_open(path, *args, **kwargs)

            with patch.object(Path, "open", failing_open), self.assertRaisesRegex(OSError, "simulated"):
                queue.write_bundle(output, manifest, questions)
            self.assertFalse(output.exists())
            self.assertEqual(sentinel.read_bytes(), b"sentinel")

    def test_cli_bundle_uses_one_compare_and_prints_queue_only_after_success(self):
        with tempfile.TemporaryDirectory() as folder:
            before, after, bundle = [Path(folder, name) for name in ("before.json", "after.json", "bundle")]
            before.write_text(impact.encode(self.before), encoding="utf-8", newline="\n")
            after.write_text(impact.encode(self.after), encoding="utf-8", newline="\n")
            args = ["review_queue.py", str(before), str(after), "--bundle", str(bundle)]
            with patch.object(sys, "argv", args), \
                    patch.object(review, "collect", return_value=self.packet_data), \
                    patch.object(impact, "compare", wraps=impact.compare) as compare, \
                    redirect_stdout(io.StringIO()) as output:
                queue.main()
                compare.assert_called_once()
                exported = json.loads((bundle / "manifest.json").read_text(encoding="utf-8"))
                self.assertEqual(json.loads(output.getvalue()), exported["queue"])
                self.assertEqual(len(exported["queue"]), 4)
            with patch.object(sys, "argv", args), \
                    patch.object(review, "collect", return_value=self.packet_data), \
                    redirect_stdout(io.StringIO()) as output, redirect_stderr(io.StringIO()):
                with self.assertRaises(SystemExit) as stopped:
                    queue.main()
                self.assertEqual(stopped.exception.code, 2)
                self.assertEqual(output.getvalue(), "")


if __name__ == "__main__":
    unittest.main()
