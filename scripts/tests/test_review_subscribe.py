"""Run the actual publisher and receiver. Only GitHub transport and worker are fixtures."""
from contextlib import redirect_stderr, redirect_stdout
import io
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_review_inbox as fixtures
import review_subscribe as sub


class SubscriptionTests(fixtures.fixtures.ReplayFixture):
    publish = fixtures.InboxTests.publish

    def remote(self, before, after, out):
        report = json.loads((out / "report.json").read_bytes())
        raw = io.BytesIO()
        with zipfile.ZipFile(raw, "w") as archive:
            for path in out.rglob("*"):
                if path.is_file():
                    archive.write(path, path.relative_to(out))
        blob = raw.getvalue()
        repo = dict(id=55, full_name=sub.REPO)
        self.run = dict(id=21, path=".github/workflows/" + sub.WORKFLOW,
                        event="push", head_branch="main", status="completed", conclusion="success",
                        run_attempt=1, head_sha=after, repository=repo, head_repository=repo,
                        display_title=f"review-followup {before} {after}")
        self.artifact = dict(id=88, name="review-followup-" + report["artifact_key"],
                             expired=False, size_in_bytes=len(blob), digest="sha256:" + sub.driver.digest(blob),
                             workflow_run=dict(id=21, head_branch="main", head_sha=after,
                                               repository_id=55, head_repository_id=55))
        self.responses = {
            f"workflows/{sub.WORKFLOW}/runs?branch=main&event=push&per_page=5": dict(workflow_runs=[dict(id=21)]),
            "runs/21": self.run, "runs/21/artifacts": dict(total_count=1, artifacts=[self.artifact]),
            "artifacts/88/zip": blob,
        }
        self.root = self.home / "work"

    def check_sync(self, group, expected):
        def get(path):
            value = self.responses[path]
            return value if isinstance(value, bytes) else json.dumps(value).encode()

        stdout, stderr = io.StringIO(), io.StringIO()
        with patch.object(sub, "get", get), redirect_stdout(stdout), redirect_stderr(stderr):
            code = sub.main(["--group", group, "--inbox", str(self.root)])
        self.assertNotIn("PRIVATE", stdout.getvalue() + stderr.getvalue())
        if not expected:
            self.assertEqual(code, 2)
            self.assertEqual(stdout.getvalue(), "")
        else:
            self.assertEqual(code, 0)
            result = json.loads(stdout.getvalue())
            self.assertEqual(result["status"], expected)
            self.assertEqual(result["new"], ["main"] if expected == "received" else [])

    def test_subscription_replay_and_new_event(self):
        b = self.changed()
        out = self.publish(self.base, b)
        self.remote(self.base, b, out)
        group = json.loads((out / "bundle/questions.jsonl").read_bytes())["group"]
        self.check_sync(next(g for g in sub.driver.build_review.GROUP_NAMES if g != group), "filtered")
        self.assertFalse(list(self.root.iterdir()))
        self.check_sync(group, "received")
        self.check_sync(group, "duplicate")
        folder = self.root / "subscriptions" / group / (self.base + "-" + b)
        receipt = json.loads((folder / "receipt.json").read_bytes())
        self.assertEqual((self.root / receipt["bundle"] / "questions.jsonl").read_bytes(),
                         (out / "bundle/questions.jsonl").read_bytes())
        sub.driver.recompute(folder / "artifact")
        self.graph["Example.helper"]["value"] = "d" * 64
        c = self.changed(graph=False, source="-- Second change\n")
        self.remote(b, c, self.publish(b, c, "second"))
        self.check_sync(group, "received")
        self.assertEqual(len(list(folder.parent.iterdir())), 2)

    def test_no_notification_from_wrong_run_archive_or_evidence(self):
        b = self.changed()
        out = self.publish(self.base, b)
        self.remote(self.base, b, out)
        for obj, change in (
                (self.run, dict(head_repository=dict(id=9, full_name="fork/repo"))),
                (self.run, dict(event="pull_request")), (self.run, dict(conclusion="failure")),
                (self.run, dict(head_branch="dev")), (self.run, dict(path="other")),
                (self.run, dict(display_title="wrong before")), (self.run, dict(run_attempt=2)),
                (self.artifact, dict(expired=True)), (self.artifact, dict(digest="wrong")),
                (self.artifact["workflow_run"], dict(id=22)), (self.artifact, dict(name="unrelated"))):
            with self.subTest(change=change), patch.dict(obj, change):
                self.check_sync("premises", None)
        (out / "bundle/questions.jsonl").write_bytes(b'{"reviewer":"PRIVATE"}')
        self.remote(self.base, b, out)
        self.check_sync("premises", None)
        (out / "inbox.json").unlink()
        self.remote(self.base, b, out)
        self.check_sync("premises", None)
        self.assertFalse(list(self.root.iterdir()))


if __name__ == "__main__":
    unittest.main()
