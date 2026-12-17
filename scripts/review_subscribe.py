"""Pull one window of trusted main push reports and notify one local review group."""
import argparse
from io import BytesIO
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import zipfile
import zlib

import review_followup as driver
import review_inbox as inbox

REPO = "lean-cn-law/lean-cn-law"
WORKFLOW = "review-evidence-followup.yml"
LIMIT = 64 * 1024 * 1024


def get(path):
    # No local state, reviewer data or subscription filters go into requests.
    return subprocess.run(
        ["gh", "api", "--hostname", "github.com", "--method", "GET",
         f"repos/{REPO}/actions/{path}"], capture_output=True, check=True, timeout=120).stdout


def metadata(path):
    return driver.artifact_json(get(path))


def download(run_id, folder):
    run = metadata(f"runs/{run_id}")
    head = run["head_sha"]
    if (run["id"] != run_id or run["path"] != ".github/workflows/" + WORKFLOW
            or run["event"] != "push" or run["head_branch"] != "main"
            or run["status"] != "completed" or run["conclusion"] != "success"
            or not driver.full_sha(head) or run["run_attempt"] != 1
            or any(run[key]["full_name"] != REPO for key in ("repository", "head_repository"))
            or run["repository"]["id"] != run["head_repository"]["id"]):
        raise ValueError("untrusted run")
    listing = metadata(f"runs/{run_id}/artifacts")
    artifact, = listing["artifacts"]
    origin = artifact["workflow_run"]
    aid, size = artifact["id"], artifact["size_in_bytes"]
    if (listing["total_count"] != 1 or artifact["expired"] is not False
            or type(aid) is not int or aid <= 0 or not 0 < size <= LIMIT
            or origin["id"] != run_id or origin["head_branch"] != "main"
            or origin["head_sha"] != head or origin["repository_id"] != run["repository"]["id"]
            or origin["head_repository_id"] != run["repository"]["id"]
            or not re.fullmatch("review-followup-[a-f0-9]{32}", artifact["name"])):
        raise ValueError("unexpected artifact")
    data = get(f"artifacts/{aid}/zip")
    if len(data) != size or artifact["digest"] != "sha256:" + driver.digest(data):
        raise ValueError("archive mismatch")
    allowed = driver.PUBLIC_FILES | driver.OPTIONAL_PUBLIC_FILES | {"checksums.json", "inbox.json"}
    with zipfile.ZipFile(BytesIO(data)) as archive:
        if sum(e.file_size for e in archive.infolist()) > LIMIT:
            raise ValueError("oversized report")
        for entry in archive.infolist():
            if entry.filename not in allowed:
                raise ValueError("unexpected file")
            path = folder / entry.filename
            path.parent.mkdir(parents=True, exist_ok=True)
            with path.open("xb") as out:
                out.write(archive.read(entry))
    report = driver.artifact_json((folder / "report.json").read_bytes())
    # The trusted push runner records event.before, not necessarily HEAD^.
    interval = report["interval"]
    key = driver.identity({k: interval[k] for k in ("before", "after", "runner_sha256")})[:32]
    if (interval["after"] != head or interval["after"] != report["after"]
            or interval["before"] != report["before"] or interval["before"] == head
            or not driver.full_sha(interval["before"]) or interval["status"] != "ready"
            or key != interval["artifact_key"] or key != report["artifact_key"]
            or artifact["name"] != "review-followup-" + key):
        raise ValueError("interval mismatch")
    # Older, empty reports can be inspected but cannot route a task.
    if report["packet_count"] and run["display_title"] != f"review-followup {interval['before']} {head}":
        raise ValueError("push interval not confirmed by run")
    return report, aid


def sync(run_id, group, root):
    root.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=root) as temp:
        stage = Path(temp) / "ready"
        folder = stage / "artifact"
        report, aid = download(run_id, folder)
        verified = []
        comparison = driver.recompute(folder, on_verified=lambda m, q: verified.append((m, q)))
        manifest, packets = verified[0]
        index = inbox.task_index(manifest, packets)
        before, after = index["before"], index["after"]
        result = dict(run=run_id, artifact=aid, group=group, before=before, after=after,
                      unlinked=len(report["coverage"]["unlinked"]), bindings="unchecked", new=[])
        if (before != report["before"] or after != report["after"] or comparison["unresolved"]
                or (packets and comparison["uncompiled_sides"])):
            raise ValueError("incomplete")
        if packets or (folder / "inbox.json").exists():
            stored = driver.artifact_json((folder / "inbox.json").read_bytes())
            if driver.canonical(stored) != driver.canonical(index):
                raise ValueError("index mismatch")
        if not packets:
            return dict(result, status="empty", comparison=report["status"])
        selected = sorted(rid for rid, task in index["tasks"].items() if task["group"] == group)
        if not selected:
            return dict(result, status="filtered")
        # Keep the whole verified batch intact for review_exchange. Only route alerts.
        inbox.receive(root, manifest, packets)
        interval = before + "-" + after
        target = root / "subscriptions" / group / interval
        target.parent.mkdir(parents=True, exist_ok=True)
        receipt = dict(result, new=selected, status="received", bundle=interval + "/bundle")
        driver.write_json(stage / "receipt.json", receipt)
        try:
            stage.rename(target)
        except OSError:
            previous = driver.artifact_json(driver.artifact_file(target, "receipt.json").read_bytes())
            if (previous["before"], previous["after"], previous["group"], previous["new"]) != (
                    before, after, group, selected):
                raise ValueError("conflicting receipt")
            return dict(result, status="duplicate")
        return receipt


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--group", choices=driver.build_review.GROUP_NAMES, required=True)
    parser.add_argument("--inbox", type=Path, required=True)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--run", type=int)
    source.add_argument("--limit", type=int, default=5)
    args = parser.parse_args(argv)
    if not 1 <= args.limit <= 100 or (args.run is not None and args.run <= 0):
        parser.error("expected a positive run ID or limit 1..100")
    failures = (OSError, RuntimeError, ValueError, TypeError, KeyError, AttributeError,
                subprocess.SubprocessError, zipfile.BadZipFile, EOFError, zlib.error)
    try:
        if args.run is None:
            rows = metadata(f"workflows/{WORKFLOW}/runs?branch=main&event=push&per_page={args.limit}")
            runs = [row["id"] for row in reversed(rows["workflow_runs"])]
            if not runs or not all(type(r) is int and r > 0 for r in runs):
                raise ValueError("no run")
        else:
            runs = [args.run]
    except failures:
        print("Cannot discover main push runs.", file=sys.stderr)
        return 2
    code = 0
    for run_id in runs:
        try:
            print(driver.canonical(sync(run_id, args.group, args.inbox)), flush=True)
        except failures:
            print(f"Run {run_id} not received. Check run, evidence and inbox.", file=sys.stderr)
            code = 2
    return code


if __name__ == "__main__":
    raise SystemExit(main())
