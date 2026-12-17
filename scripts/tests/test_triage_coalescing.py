"""Regression tests for Verify-request triage, with no writes to GitHub."""
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
import repo_rsi_digest as rsi  # noqa: E402


def pr(n, source=10, ref="topic", sha="abc", draft=False):
    return dict(number=n, draft=draft, state="open", head=dict(
        repo={"id": source}, ref=ref, sha=sha,
    ))


class TriageCoalescingTests(unittest.TestCase):
    def test_only_pr_requests_share_pending_slot(self):
        workflow = (ROOT / ".github/workflows/triage-and-label.yml").read_text(encoding="utf-8")
        group = workflow.split("\nconcurrency:\n")[1].split("\njobs:")[0]
        self.assertIn("format('pr-{0}', github.event.workflow_run.pull_requests[0].number)", group)
        self.assertIn("!github.event.workflow_run.pull_requests[1].number", group)
        self.assertIn("!github.event.workflow_run.pull_requests[0].number", group)
        self.assertIn("format('source-{0}-{1}', github.event.workflow_run.head_repository.id, "
                      "github.event.workflow_run.head_branch)", group)
        self.assertIn("format('run-{0}', github.run_id)", group)
        self.assertIn("cancel-in-progress: false", group)
        self.assertNotIn("workflow_run.id", group)

    def simulate(self, numbers, rows, event="workflow_run", *, owner=None, branch="topic"):
        run = dict(event="pull_request", head_repository={"id": 10, "owner": {"login": owner}},
                   head_branch=branch,
                   head_sha="abc", pull_requests=[{"number": n} for n in numbers])
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "event.json"
            path.write_text(json.dumps({"workflow_run": run} if event != "schedule" else {}))
            with patch.object(rsi, "_gh_paginate", return_value=rows) as pages, \
                    patch.object(rsi, "_gh_request", return_value=(rows[0], {})) as get, \
                    patch.object(rsi, "run_triage_item", return_value=[]) as label:
                rsi.run_triage_event(path, event, "o/r", "token", dry_run=True)
                if len(numbers) == 1 and event != "schedule":
                    pages.assert_not_called()
                    get.assert_called_once_with("GET", f"{rsi.API_BASE}/repos/o/r/pulls/{numbers[0]}", "token")
                else:
                    pages.assert_called_once()
                    self.last_url = pages.call_args.args[0]
                    get.assert_not_called()
                return [call.args[1] for call in label.call_args_list]

    def test_unique_link_checks_current_pr(self):
        self.assertEqual(self.simulate([7], [pr(7)]), [7])
        for row in [pr(7, draft=True), pr(7, sha="new"), pr(7, source=20),
                    pr(7, ref="other"), pr(7) | {"state": "closed"}, pr(8)]:
            with self.subTest(row=row):
                self.assertEqual(self.simulate([7], [row]), [])

    def test_fork_and_ambiguous_links_filter_shared_sha(self):
        for numbers in [[], [7, 9]]:
            self.assertEqual(self.simulate(numbers, [
                pr(7), pr(8, source=20), pr(9, ref="other"), pr(10, sha="new")]), [7])

            self.assertNotIn("head=", self.last_url)

    def test_fork_head_filter_is_encoded_and_live_identity_still_checked(self):
        branch = "feat/a+b&state=closed"
        rows = [pr(7, ref=branch), pr(8, source=11, ref=branch),
                pr(9, ref=branch, sha="old"), pr(10)]
        self.assertEqual(self.simulate([], rows, owner="fork", branch=branch), [7])
        self.assertEqual(self.last_url, f"{rsi.API_BASE}/repos/o/r/pulls?state=open&per_page=100"
                         "&head=fork%3Afeat%2Fa%2Bb%26state%3Dclosed")

    def test_schedule_keeps_independent_reconciliation(self):
        self.assertEqual(self.simulate([], [
            pr(7), pr(8, source=20), pr(9, draft=True),
            pr(10) | {"labels": [{"name": rsi.TRACK_LEAN}]},
        ], "schedule"), [7, 8])
        self.assertNotIn("head=", self.last_url)
