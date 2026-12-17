"""Temporary Git endpoints; the fixture replaces only the Lean worker."""
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_review_followup_live as fixture
import review_binding_registry as registry


class RegistryTests(fixture.BindingFixture):
    def setUp(self):
        super().setUp()
        self.output = self.home / "derived-test"
        self.bindings[0]["edition"] = "CONTROLLED-v2"
        self.middle = self.changed(graph=False, source=None)
        path = "CnLaw/Semantics/Shared/New.lean"
        self.write(path, "-- controlled new module\n")
        self.after = self.commit([path])

    def replay(self, mode, before=None, after=None):
        with patch.object(registry.driver, "worker", side_effect=self.fake_worker):
            return registry.run(self.repo, before or self.base, after or self.after,
                                self.output, 30, mode)

    def test_roundtrip(self):
        plan = self.replay("plan")
        self.assertEqual(self.replay("plan"), plan)
        self.assertEqual({call[2] for call in self.calls}, {"collect"})
        side = plan["endpoints"]["after"]
        self.assertNotEqual(side["sha"], self.after)
        self.assertEqual(side["source"], self.after)
        self.assertEqual(side["registry"]["paths"], ["CnLaw.lean"])
        result = self.replay("collect")
        self.assertEqual((result["status"], result["packet_count"]), ("review_required", 1))
        self.assertEqual(self.replay("check"), result)
        self.assertEqual([sha for _, sha, mode, _ in self.calls if mode == "bindings"],
                         [self.base, side["sha"]] * 2)
        with self.assertRaises(registry.driver.ReplayError):
            self.replay("check", self.after, self.base)
        manifest = self.output / "sources.json"
        value = json.loads(manifest.read_bytes())
        value["endpoints"]["after"]["registry"]["root_sha256"] = "0" * 64
        manifest.write_text(json.dumps(value))
        with self.assertRaises(registry.driver.ReplayError):
            self.replay("check")

    def test_unmatched_and_corrupt_evidence(self):
        self.bindings.append(dict(self.bindings[0], declaration="Example.off_path"))
        self.graph["Example.off_path"] = fixture.fixtures.declaration()
        a = self.changed(graph=False, source=None)
        self.bindings[-1]["edition"] = "CONTROLLED-v3"
        b = self.changed(graph=False, source=None)
        result = self.replay("collect", a, b)
        self.assertEqual((result["status"], result["packet_count"]), ("incomplete", 0))
        self.assertEqual(self.replay("check", a, b), result)
        evidence = self.output / "derived" / registry.driver.BINDING_EXECUTION_FILE
        evidence.write_bytes(b"{}")
        with self.assertRaises(registry.driver.ReplayError):
            self.replay("check", a, b)

    def test_endpoint_protocol_is_still_required(self):
        path = "scripts/review_queue.py"
        self.write(path, "# incompatible\n")
        bad = self.commit([path])
        with self.assertRaises(registry.driver.ReplayError):
            self.replay("collect", after=bad)
        self.assertFalse(self.calls)
        self.assertFalse(self.output.exists())

    def test_ledger_display_links(self):
        main = next(r for r in self.current["groups"][0] if r["id"] == "main")
        main["links"] = [dict(kind=kind, source="issues/2263#issuecomment-1", ids=["main"])
                         for kind in ("opinion", "self")]
        end = self.changed(graph=False, source=None)
        result = self.replay("collect", after=end)
        self.assertEqual((result["status"], result["packet_count"]), ("review_required", 1))
        self.assertEqual(result, self.replay("check", after=end))
        run = self.output / "derived"
        packet = json.loads((run / "bundle/questions.jsonl").read_bytes())
        self.assertEqual(packet["links"], [])
        self.assertNotIn("issuecomment-1", self.public_text(run))
        for change in (dict(ids=[]), dict(ids=["main", "main"]), dict(source="PRIVATE"),
                       dict(reviewer="PRIVATE"), dict(kind="independent"), dict(note="PRIVATE")):
            link = dict(main["links"][1], **change)
            with self.assertRaisesRegex(registry.driver.ReplayError, "^non_public_binding_input$"):
                registry.live.project_endpoint_packets(registry.driver, {"packets": [dict(id="main", links=[link])]})

    def test_clean_interval_uses_native_path(self):
        with self.assertRaises(registry.driver.ReplayError) as err:
            self.replay("collect", after=self.middle)
        self.assertEqual(err.exception.details["code"], "use_original_binding_auto")
        self.assertEqual({call[2] for call in self.calls}, {"collect"})


if __name__ == "__main__":
    unittest.main()
