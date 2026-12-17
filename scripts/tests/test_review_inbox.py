"""Public event replay into a persistent offline workbench. No network or Lean."""
from contextlib import redirect_stderr, redirect_stdout
import io
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_review_followup as fixtures
import review_followup as driver
import review_inbox as inbox
import review_exchange


class InboxTests(fixtures.ReplayFixture):
    def publish(self, before, after, name="output"):
        report, output = self.replay(before, after, name=name)
        index = []
        complete = driver.prepare_publication(
            output, self.home / "absent", report["artifact_key"], "success",
            on_verified=lambda m, q: index.append(inbox.task_index(m, q)))
        if complete and index[0]["tasks"]:
            driver.write_json(output / "inbox.json", index[0])
        return output

    def deliver(self, output, before, after, expected):
        root = self.home / "inbox"
        stdout, stderr = io.StringIO(), io.StringIO()
        with redirect_stdout(stdout), redirect_stderr(stderr):
            code = inbox.main([str(output), "--before", before, "--after", after, "--inbox", str(root)])
        if expected is None:
            self.assertEqual(code, 2)
            self.assertNotIn("PRIVATE", stdout.getvalue() + stderr.getvalue())
        else:
            self.assertEqual(code, 0)
            self.assertEqual(json.loads(stdout.getvalue()), dict(
                status=expected, tasks=int(expected == "received")))
        return root

    def test_receipt_replay_and_second_change_with_same_question_key(self):
        b = self.changed()
        first = self.publish(self.base, b)
        root = self.deliver(first, self.base, b, "received")
        self.deliver(first, self.base, b, "duplicate")
        self.assertEqual(len(list(root.iterdir())), 1)
        self.graph["Example.helper"]["value"] = "d" * 64
        c = self.changed(graph=False, source="-- Second change\n")
        second = self.publish(b, c, "second")
        self.deliver(second, b, c, "received")
        self.deliver(first, self.base, b, "duplicate")
        self.assertEqual(len(list(root.iterdir())), 2)
        tasks = []
        for source, folder in [(first, root / (self.base + "-" + b)), (second, root / (b + "-" + c))]:
            target = folder / "bundle/questions.jsonl"
            self.assertEqual(target.read_bytes(), (source / "bundle/questions.jsonl").read_bytes())
            questions = review_exchange.indexed(target.read_text(encoding="utf-8").splitlines(), "inbox")
            self.assertEqual(list(questions), ["main"])
            tasks.append(json.loads((folder / "inbox.json").read_bytes())["tasks"]["main"])
        self.assertEqual(tasks[0]["key"], tasks[1]["key"])
        self.assertNotEqual(tasks[0]["task"], tasks[1]["task"])
        target.write_bytes(b"conflict")
        self.deliver(second, b, c, None)
        self.assertEqual(target.read_bytes(), b"conflict")

    def test_missing_modified_wrong_interval_and_private_are_not_received(self):
        b = self.changed()
        output = self.publish(self.base, b)
        root = self.deliver(output, b, self.base, None)
        for name in ("inbox.json", "bundle/questions.jsonl", "report.json"):
            path = output / name
            original = path.read_bytes()
            path.unlink()
            self.deliver(output, self.base, b, None)
            path.write_bytes(b'{"reviewer":"PRIVATE"}')
            self.deliver(output, self.base, b, None)
            path.write_bytes(original)
        self.assertFalse(root.exists())
        self.reopen_current()
        self.save_fixture()
        private = self.commit(["docs/review/links/reopened.jsonl", "data/replay-fixture.json"])
        restricted = self.publish(self.base, private, "restricted")
        self.assertFalse((restricted / "inbox.json").exists())
        self.assertNotIn("PRIVATE", self.public_text(restricted))

    def test_unexpected_and_private_fields_do_not_enter_workbench(self):
        after = self.changed()
        output = self.publish(self.base, after)
        packet = json.loads((output / "bundle/questions.jsonl").read_bytes())
        for extra in (dict(extraPrivate="PRIVATE"), dict(links=[{"reviewer": "PRIVATE"}])):
            with self.assertRaises(ValueError):
                inbox.receive(self.home / "inbox", self.bundle(output), [dict(packet, **extra)])
        self.assertFalse((self.home / "inbox").exists())

    def test_failed_comparison_never_calls_publisher(self):
        after = self.changed(collect_error=True)
        _, output = self.replay(self.base, after)
        self.assertFalse(driver.prepare_publication(output, self.home / "absent", "", "failure",
                                                    on_verified=lambda *_: self.fail("unexpected task")))
        self.assertFalse((output / "inbox.json").exists())


if __name__ == "__main__":
    unittest.main()
