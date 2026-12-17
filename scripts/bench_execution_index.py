"""Compare two downstream runs alongside the mutation evidence view and optional holdout reports."""
from __future__ import annotations

import argparse
from pathlib import Path
import re

import bench_evidence_view as evidence
import evaluate_semantic_agents as frozen
import leanlawbench_tasks as spec
import semantic_agent_runtime as rt

REPLAY = "lean-proposal-replay/2"


def verified(checkout, base, path, folder):
    report = evidence.verify_run(checkout, base, path, folder)
    manifest = evidence.load(folder / "manifest.json")
    rt.require(manifest.pop("run_id") == report["run_id"] == spec.digest(manifest),
               "manifest changed after verification")
    return report, manifest["context"]


def decisions(row):
    # A stop in an earlier task shifts absolute call numbers for every later task.
    checks = [{k: v for k, v in check.items() if k != "call"} for check in row["checks"]]
    return dict(checks=checks, **{k: row[k] for k in ("status", "reason", "skipped", "gaps")})


def compare(first, second):
    left, context = first
    right, other = second
    rt.require(left["run_id"] != right["run_id"], "same run twice")
    rt.require(rt.encode(context) == rt.encode(other), "different execution contexts")
    pairs = {}
    for item in context["plan"]["receipt"]["records"]:
        key = item["task_id"]
        name = key.split("/", 1)[1]
        a, b = left["records"][name], right["records"][name]
        baseline = a["baseline"]
        rt.require(baseline == b["baseline"], "baseline mismatch")
        changes = {}
        for label, record in (("baseline", baseline), ("mutation", name)):
            before = decisions(left["records"][record])
            after = decisions(right["records"][record])
            if rt.encode(before) != rt.encode(after):
                changes[label] = dict(first=before, second=after)
        pairs[key] = dict(**item, baseline=baseline, changes=changes,
                          record_sha256=[r["references"][name + ".json"] for r in (left, right)],
                          incomplete="incomplete" in (a["status"], b["status"]))
    return dict(verification="record_consistency_only", context_sha256=spec.digest(context),
                runs=[dict(run_id=r["run_id"], downstream=r["downstream"], counts=r["counts"])
                      for r in (left, right)], tasks=list(pairs.values()),
                changed=[k for k, p in pairs.items() if p["changes"]],
                incomplete=[k for k, p in pairs.items() if p["incomplete"]])


def holdout(report):
    """Check the reported jobs against frozen events. Never open a cache or trust a hit."""
    tasks = spec.catalog("holdout")
    rt.require(report["schema"] == REPLAY and re.fullmatch("[0-9a-f]{40}", report["revision"]),
               "unexpected replay format")
    spec.check_receipt(report["receipt"], "holdout", tasks)
    traces = dict(frozen.traces())
    state = traces[report["agent"]]
    trace = spec.digest(state)
    rt.require(report["trace_sha256"] == trace, "trace mismatch")
    origins = {spec.digest(s): s["events"] for s in traces.values()}
    graph = report["graph"]
    environment = spec.digest(report["environment"])
    rows = []
    for job, event in zip(report["records"], state["events"], strict=True):
        key = "boundary/" + event["task"]
        task = tasks[key]
        target = task["target"]
        root = graph["roots"][key]
        node = graph["nodes"][root]
        rt.require(root == target["module"][:-5].replace("/", ".") and
                   node["source"] == target["source_sha256"], "wrong replay target")
        checker = spec.digest([environment, node["digest"]])
        proposal = event["answer"]["proposal"]
        identity = spec.digest([REPLAY, checker, spec.digest(task), proposal])
        action, origin = job["action"], job["origin"]
        rt.require((action == "run" and origin == trace) or
                   (action == "reuse" and any(e["task"] == event["task"] and
                    e["answer"]["proposal"] == proposal for e in origins.get(origin, []))),
                   "unexpected replay origin")
        expected = dict(task_id=key, task_sha256=spec.digest(task), turn=event["turn"],
                        proposal=proposal, key=identity, verdict=event["verdict"],
                        action=action, origin=origin)
        rt.require(rt.encode(job) == rt.encode(expected), "frozen job mismatch")
        rows.append(dict(task_id=key, task_sha256=job["task_sha256"], turn=job["turn"],
                         action=action, key=identity, status=job["verdict"]["status"]))
    return dict(verification="reported", agent=report["agent"], revision=report["revision"],
                trace_sha256=trace, report_sha256=spec.digest(report), records=rows)


def build(args):
    tasks = spec.catalog("mutation")
    spec.validate(evidence.load(args.tasks), tasks)
    spec.check_receipt(evidence.load(args.receipt), "mutation", tasks)
    runs = [verified(args.checkout, args.base, args.tasks, path) for path in args.run]
    for _, context in runs:
        spec.check_receipt(context["plan"]["receipt"], "mutation", tasks)
    comparison = compare(*runs)
    view = evidence.view(tasks, evidence.load(args.probe), evidence.load(args.search),
                         evidence.load(args.join), evidence.load(args.supplement) if args.supplement else [],
                         runs[0][0])
    view["base"] = args.base
    reports = [holdout(evidence.load(path)) for path in args.replay]
    rt.require(len({r["report_sha256"] for r in reports}) == len(reports), "duplicate replay")
    return dict(schema="bench-execution-index/0.1-draft", base=args.base,
                mutation=dict(receipt=spec.receipt("mutation", tasks), comparison=comparison,
                              first_run_view=view), holdout=reports)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("tasks", "receipt", "probe", "search", "join", "checkout"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--base", required=True)
    parser.add_argument("--run", type=Path, nargs=2, required=True)
    parser.add_argument("--supplement", type=Path)
    parser.add_argument("--replay", type=Path, action="append", default=[])
    args = parser.parse_args()
    try:
        print(rt.encode(build(args)))
    except (ValueError, KeyError, TypeError, OSError, RecursionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
