#!/usr/bin/env python3
"""Read-only recheck candidates for Ready PRs with a GitHub change request.

Use --fetch > snapshot.json then --snapshot snapshot.json. The second command is
offline. A classification describes reviews, never the correctness of a PR.
"""
from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys

import repo_rsi_digest as rsi


# Same review/CI connections as the digest, plus the identity of each opinion
# so that its text can be joined by URL, not by author or approximate time.
QUERY = """
query($owner: String!, $name: String!, $endCursor: String) {
  repository(owner: $owner, name: $name) {
    nameWithOwner
    pullRequests(states: OPEN, first: 40, after: $endCursor) {
      totalCount
      pageInfo { hasNextPage endCursor }
      nodes {
        number isDraft url headRefOid mergeable reviewDecision author { login }
        latestOpinionatedReviews(first: 50) {
          pageInfo { hasNextPage }
          nodes { url state submittedAt author { login __typename } commit { oid } }
        }
        reviews(last: 50) {
          pageInfo { hasPreviousPage }
          nodes { url state body submittedAt author { login __typename } commit { oid } }
        }
        reviewThreads(first: 50) {
          pageInfo { hasNextPage }
          nodes { isResolved }
        }
        commits(last: 1) { nodes { commit { oid committedDate statusCheckRollup {
          state contexts(first: 50) {
            pageInfo { hasNextPage }
            nodes { ... on CheckRun { name conclusion status } }
          }
        } } } }
      }
    }
  }
}
"""


def fetch() -> list[dict]:
    owner, name = rsi.DEFAULT_REPO.split("/")
    data = subprocess.check_output([
        "gh", "api", "graphql", "--paginate", "--slurp",
        "-f", f"owner={owner}", "-f", f"name={name}", "-f", f"query={QUERY}",
    ])
    return json.loads(data)


def open_prs(pages: list[dict]) -> list[dict]:
    if not isinstance(pages, list) or not pages:
        raise ValueError("Missing GraphQL pages")
    rows = {}
    total = pages[0]["data"]["repository"]["pullRequests"]["totalCount"]
    for i, page in enumerate(pages):
        if page.get("errors"):
            raise ValueError("GraphQL returned errors")
        repo = page["data"]["repository"]
        if repo["nameWithOwner"] != rsi.DEFAULT_REPO:
            raise ValueError("Wrong repository")
        conn = repo["pullRequests"]
        if type(total) is not int or conn["totalCount"] != total:
            raise ValueError("Open PR count changed during pagination; refresh the snapshot")
        if conn["pageInfo"]["hasNextPage"] is not (i + 1 < len(pages)):
            raise ValueError("Incomplete or unexpected pages")
        for pr in conn["nodes"]:
            number = pr["number"]
            if type(number) is not int or number in rows or type(pr["isDraft"]) is not bool:
                raise ValueError("Invalid or repeated PR")
            rows[number] = pr
    if len(rows) != total:
        raise ValueError("PR total changed or pages missing; refresh the snapshot")
    return list(rows.values())


# V2 labels in the original protocol and its Chinese rendering (#3040).
LABELS = {
    "意图对齐": "Intent", "全系统对齐": "System", "安全底线": "Safety", "高影响基建": "High-Impact",
    "法律语义": "S", "Lean 内核": "K", "Lean内核": "K", "工程与自动化": "E",
    "文档与站点": "W", "治理与协作": "G",
}
ITEM = re.compile(r"^- \*\*([^*]+)\*\*[:：]?\s*(.*)$")
STATUS = re.compile(r"^(?:\*\*|__)?(PASS|BLOCK|通过|阻塞)(?:\*\*|__)?[\s—–:：。,-]+(.+)$")


def blocks(body: str, head: str) -> set[str] | None:
    """Only explicit, complete V2 decisions can establish a track breakdown."""
    header = f"### Independent PR Audit (`{head}`)"
    for template in ("### 独立 PR 审查（`%s`）", "### 独立 PR 审查 (`%s`)"):
        body = body.replace(template % head, header, 1)
    if rsi._audit_details(body, head)[:2] != ("CHANGES_REQUIRED", "v2"):
        return None
    if rsi._AUDIT_HIDDEN.search(body):
        return None
    lines = [line.rstrip() for line in body.splitlines() if line.strip()]
    if lines and rsi._AUDIT_SIGNATURE.fullmatch(lines[-1]):
        lines.pop()
    if not lines or lines[-1] != "**VERDICT: CHANGES_REQUIRED**":
        return None
    scope = []
    items = {}
    required = set(rsi._V2_CORE)
    for line in lines[1:-1]:
        if match := re.fullmatch(r"\*\*(?:Scope|审查范围)\*\*[:：]\s*(.+)", line):
            if scope:
                return None
            scope = [LABELS.get(k.strip(), k.strip()) for k in re.split("[,，、]", match[1])]
        elif re.fullmatch(r"\*\*(?:High-Impact|高影响基建)\*\*[:：]\s*(?:REQUIRED|必查)", line):
            required.add("High-Impact")
        elif item := ITEM.fullmatch(line):
            key = LABELS.get(item[1], item[1])
            status = STATUS.fullmatch(item[2])
            if (not status or key in items or rsi._AUDIT_ANY_CONFLICT.search(status[2])
                    or re.match(r"[/／|｜\s]+(?:\*\*|__)?(?:阻塞|未核实)", status[2])):
                return None
            items[key] = status[1] in ("BLOCK", "阻塞")
        elif rsi._AUDIT_ANY_BULLET.match(line) or rsi._AUDIT_VERDICT.match(line):
            return None
    if not scope or not set(scope) <= rsi._V2_TRACKS or len(scope) != len(set(scope)):
        return None
    if set(items) != required | set(scope):
        return None
    return {key for key, blocked in items.items() if blocked} or None


def classify(pr: dict) -> dict:
    head = pr["headRefOid"]
    opinions = pr["latestOpinionatedReviews"]
    requests = [r for r in opinions["nodes"] if r["state"] == "CHANGES_REQUESTED"]
    reviews = pr["reviews"]
    by_url = {r["url"]: r for r in reviews["nodes"]}
    evidence = [
        {"url": r["url"], "sha": (r.get("commit") or {}).get("oid"),
         "reviewer": (r.get("author") or {}).get("login")}
        for r in requests
    ]
    meta = rsi._review_metadata(pr)
    commits = pr["commits"]["nodes"]
    same_head = bool(rsi._AUDIT_HEAD_SHA.fullmatch(head or "") and commits
                     and commits[-1]["commit"]["oid"] == head)
    row = {"number": pr["number"], "url": pr["url"], "head": head, "requests": evidence,
           "checks": meta.get("checks_detail", "UNKNOWN") if same_head else "UNKNOWN",
           "group": "needs_check"}
    if (not requests or not same_head
            or opinions["pageInfo"]["hasNextPage"] is not False
            or reviews["pageInfo"]["hasPreviousPage"] is not False
            or not meta.get("review_threads_complete") or meta.get("unresolved_review_threads")
            or not (pr.get("author") or {}).get("login")):
        return dict(row, reason="incomplete_or_unresolved")
    for req, info in zip(requests, evidence):
        full = by_url.get(req["url"])
        if (not full or not info["reviewer"] or req["author"]["__typename"] != "User"
                or info["reviewer"].casefold() == pr["author"]["login"].casefold()
                or not rsi._AUDIT_HEAD_SHA.fullmatch(info["sha"] or "")
                or any(req[k] != full.get(k) for k in ("author", "commit", "state"))):
            return dict(row, reason="unmatched_request")
        parsed = blocks(full.get("body") or "", info["sha"])
        info["blocked"] = sorted(parsed) if parsed else None
    if meta["stale_changes_requested_only"]:
        return dict(row, group="stale_review")
    if any(r["sha"] != head for r in evidence):
        return dict(row, reason="mixed_versions_or_current_objection")
    if any(not info["blocked"] for info in evidence):
        return dict(row, reason="unclear_tracks")
    tracks = {track for info in evidence for track in info["blocked"]}
    # A separate unresolved audit comment cannot be dismissed by a formal review.
    comments = [r for r in reviews["nodes"] if r["state"] == "COMMENTED"]
    comment_node = dict(pr, reviews=dict(reviews, nodes=comments))
    if rsi._evaluate_head_reviews(comment_node, pr["author"]["login"])[-1]:
        return dict(row, reason="additional_objection")
    group = "current_k_only" if tracks == {"K"} else "current_other"
    return dict(row, group=group, blocked=sorted(tracks))


def report(prs: list[dict]) -> dict:
    ready = [pr for pr in prs if not pr["isDraft"]]
    rows = [classify(pr) for pr in ready if pr["reviewDecision"] == "CHANGES_REQUESTED"]
    return {
        "open": len(prs), "ready": len(ready), "changes_requested": len(rows),
        "counts": Counter(row["group"] for row in rows),
        "rows": sorted(rows, key=lambda r: r["number"]),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--fetch", action="store_true", help="print raw GitHub GraphQL pages")
    source.add_argument("--snapshot", type=Path, help="classify saved pages offline")
    args = parser.parse_args()
    try:
        if args.fetch:
            result = fetch()
            open_prs(result)
        else:
            result = report(open_prs(json.loads(args.snapshot.read_text(encoding="utf-8-sig"))))
    except (OSError, ValueError, KeyError, TypeError, AttributeError, subprocess.CalledProcessError) as exc:
        print(f"review_recheck: {exc}", file=sys.stderr)
        return 1
    print(json.dumps(result, indent=None if args.fetch else 2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
