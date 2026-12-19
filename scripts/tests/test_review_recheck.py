"""Offline tests for the Ready PR review recheck report."""
from copy import deepcopy
import sys
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import review_recheck as rr  # noqa: E402

HEAD = "a" * 40
OLD = "b" * 40
BODY = f"""### Independent PR Audit (`{HEAD}`)
**Scope**: S, K
- **Intent**: PASS — example
- **System**: PASS — example
- **Safety**: PASS — example
- **S**: PASS — example
- **K**: BLOCK — example
**VERDICT: CHANGES_REQUIRED**"""
BODY_ZH = f"""### 独立 PR 审查（`{HEAD}`）
**审查范围**：法律语义、Lean 内核
- **意图对齐**：通过 — 示例
- **全系统对齐**：通过 — 示例
- **安全底线**：通过 — 示例
- **法律语义**：通过 — 示例
- **Lean 内核**：阻塞 — 示例
**VERDICT: CHANGES_REQUIRED**"""


def request(sha=HEAD, login="reviewer", body=BODY):
    return {"url": f"https://example.org/review/{login}", "state": "CHANGES_REQUESTED",
            "author": {"login": login, "__typename": "User"}, "commit": {"oid": sha},
            "body": body.replace(HEAD, sha)}


def node(*reviews):
    return {
        "number": 123, "url": "https://example.org/123", "isDraft": False, "headRefOid": HEAD,
        "reviewDecision": "CHANGES_REQUESTED", "author": {"login": "author"}, "mergeable": "MERGEABLE",
        "reviews": {"pageInfo": {"hasPreviousPage": False}, "nodes": list(reviews)},
        "latestOpinionatedReviews": {"pageInfo": {"hasNextPage": False}, "nodes": [
            {k: v for k, v in review.items() if k != "body"} for review in reviews
        ]},
        "reviewThreads": {"pageInfo": {"hasNextPage": False}, "nodes": []},
        "commits": {"nodes": [{"commit": {"oid": HEAD, "statusCheckRollup": None}}]},
    }


def page(pr, more=False, total=1):
    return {"data": {"repository": {"nameWithOwner": rr.rsi.DEFAULT_REPO, "pullRequests": {
        "nodes": [pr], "pageInfo": {"hasNextPage": more}, "totalCount": total,
    }}}}


class ReviewRecheckTests(unittest.TestCase):
    def test_paginated_query_uses_read_only_fields(self):
        with patch.object(rr.subprocess, "check_output", return_value=b"[]") as run:
            rr.fetch()
        args = run.call_args.args[0]
        self.assertIn("--paginate", args)
        query = next(a for a in args if a.startswith("query="))
        self.assertIn("isDraft url headRefOid", query)
        self.assertIn("$endCursor", query)
        self.assertEqual(query.count("url state"), 2)
        self.assertNotIn("mutation", query)

    def test_snapshot_integrity(self):
        first = page(node(), more=True, total=2)
        second = page(dict(node(), number=124), total=2)
        self.assertEqual(len(rr.open_prs([first, second])), 2)
        for pages in ([], [first], [second], [first, page(node(), total=2)],
                      [page(node(), more=True, total=3), second],
                      [dict(second, errors=[{"message": "partial"}])]):
            with self.assertRaises(ValueError):
                rr.open_prs(pages)

    def test_population_and_trace(self):
        current = node(request())
        report = rr.report([current, dict(current, number=124, isDraft=True),
                            dict(current, number=125, reviewDecision=None)])
        self.assertEqual((report["open"], report["ready"], report["changes_requested"]), (3, 2, 1))
        self.assertEqual(report["counts"], {"current_k_only": 1})
        row, = report["rows"]
        self.assertEqual(row["checks"], "MISSING")
        self.assertEqual(row["requests"][0]["url"], request()["url"])
        self.assertEqual(row["head"], HEAD)

    def test_checks_belong_to_the_reviewed_head(self):
        pr = node(request())
        commit = pr["commits"]["nodes"][0]["commit"]
        commit["statusCheckRollup"] = {"state": "SUCCESS", "contexts": {
            "pageInfo": {"hasNextPage": False},
            "nodes": [dict(name=name, status="COMPLETED", conclusion="SUCCESS")
                      for name in ("verify", "verify-national")],
        }}
        self.assertEqual(rr.classify(pr)["checks"], "SUCCESS")
        commit["oid"] = OLD
        row = rr.classify(pr)
        self.assertEqual((row["group"], row["checks"]), ("needs_check", "UNKNOWN"))

    def test_stale_is_a_rereview_not_a_current_objection(self):
        result = rr.classify(node(request(OLD)))
        self.assertEqual(result["group"], "stale_review")
        self.assertEqual(result["requests"][0]["sha"], OLD)
        mixed = rr.classify(node(request(OLD), request(login="other")))
        self.assertEqual(mixed["group"], "needs_check")
        self.assertEqual(mixed["requests"][0]["blocked"], ["K"])

    def test_only_latest_formal_review_counts(self):
        pr = node(request())
        pr["reviews"]["nodes"].insert(0, dict(request(OLD), url="https://example.org/old"))
        self.assertEqual(rr.classify(pr)["group"], "current_k_only")

    def test_chinese_and_english_reviews(self):
        self.assertEqual(rr.blocks(BODY_ZH, HEAD), {"K"})
        second = request(login="other", body=BODY_ZH.replace("法律语义**：通过", "法律语义**：阻塞"))
        row = rr.classify(node(request(), second))
        self.assertEqual(row["group"], "current_other")
        self.assertEqual(row["blocked"], ["K", "S"])

    def test_chinese_review_with_pending_ci_and_updated_head(self):
        for sha, group in [(OLD, "stale_review"), (HEAD, "current_k_only")]:
            pr = node(request(sha, body=BODY_ZH))
            commit = pr["commits"]["nodes"][0]["commit"]
            commit["statusCheckRollup"] = {"state": "PENDING", "contexts": {
                "pageInfo": {"hasNextPage": False},
                "nodes": [dict(name="verify", status="IN_PROGRESS", conclusion=None)],
            }}
            row = rr.classify(pr)
            self.assertEqual(row["group"], group)
            self.assertNotIn(row["checks"], ("SUCCESS", "FAILURE"))

    def test_partial_or_ambiguous_evidence(self):
        for body in ("", BODY.replace(HEAD, OLD), BODY.replace("PASS", "UNVERIFIED"),
                     BODY.replace("**S**", "**K**"), BODY.replace("S, K", "K"),
                     BODY_ZH.replace("法律语义**：通过", "法律语义**：通过 / 阻塞"),
                     BODY.replace("**K**", "**D**"), BODY.replace("PASS", "PASS / BLOCK"),
                     BODY.replace("- **K", "```\n- **K").replace("**VERDICT", "```\n**VERDICT"),
                     BODY.replace("Independent PR Audit", "Independent 3-Track Audit")):
            with self.subTest(body=body):
                self.assertIsNone(rr.blocks(body, HEAD))

    def test_truncation_or_pending_evidence(self):
        base = node(request())
        for field in ("reviews", "reviewThreads", "latestOpinionatedReviews"):
            pr = deepcopy(base)
            pr[field]["pageInfo"] = {"hasPreviousPage": True, "hasNextPage": True}
            self.assertEqual(rr.classify(pr)["group"], "needs_check")
        for value in (node(), node(request(login="author")), dict(base, reviews=node()["reviews"])):
            self.assertEqual(rr.classify(value)["group"], "needs_check")
        base["reviewThreads"]["nodes"] = [{"isResolved": False}]
        self.assertEqual(rr.classify(base)["group"], "needs_check")

    def test_separate_objection_is_not_silently_superseded(self):
        for sha in (OLD, HEAD):
            pr = node(request(sha))
            pr["reviews"]["nodes"].append(dict(request(login="other"), state="COMMENTED"))
            self.assertEqual(rr.classify(pr)["group"], "needs_check")


if __name__ == "__main__":
    unittest.main()
