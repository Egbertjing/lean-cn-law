"""Replay frozen, bounded proposals on a trusted TaskSpec holdout. No external client."""
from __future__ import annotations

import argparse
from contextlib import closing, nullcontext
from pathlib import Path
import sqlite3
import subprocess
import sys

import evaluate_semantic_agents as frozen
import lean_replay_graph as imports
import leanlawbench_tasks as spec
import replay_cache
import semantic_agent_runtime as rt

TRACES = "9f0c92cc91d32715daf1d6e9e49b4bb5de5ddce6825f87ba715c34f9c3bba84b"
AGENTS = ("coder-1.5b", "general-0.5b", "midpoint")
SCHEMA = "lean-proposal-replay/2"


def command(*args):
    return subprocess.check_output(args, cwd=spec.ROOT, encoding="utf-8", timeout=180).strip()


def environment():
    rt.require(rt.protocol() == frozen.REPLAY_PROTOCOL, "changed verifier or targets")
    version = command("lake", "env", "lean", "--version")
    rt.require(version.startswith("Lean (version " + spec.TOOLCHAIN.split(":v")[1] + ","),
               "wrong Lean version")
    rt.require(not command("git", "status", "--porcelain", "--untracked-files=all",
                           "--", "CnLaw", "lakefile.toml", "lake-manifest.json", "lean-toolchain"),
               "uncommitted Lean inputs")
    sources = [Path(__file__), Path(spec.__file__), Path(replay_cache.__file__), Path(imports.__file__)]
    return dict(lean=version, python=sys.version, protocol=frozen.REPLAY_PROTOCOL,
                project=command("git", "ls-tree", "HEAD", "--", "lakefile.toml",
                                "lake-manifest.json", "lean-toolchain"),
                runner={p.name: rt.digest(p.read_text(encoding="utf-8")) for p in sources})


def traces():
    states = dict(frozen.traces())
    rt.require(spec.digest(states) == TRACES and set(states) == set(AGENTS), "changed traces")
    return states


def identity(checker, task, proposal):
    return spec.digest([SCHEMA, checker, spec.digest(task), proposal])


def execute(tasks, state, checkers, db):
    plan = state["plan"]
    rt.require(plan["protocol"] == frozen.FROZEN_PROTOCOL and plan["split"] == "holdout",
               "unexpected frozen plan")
    targets = {t.fn: t for t in rt.workload.HOLDOUT}
    origin = spec.digest(state)
    records = []
    with db if db is not None else nullcontext():
        for event in state["events"]:
            name, answer = event["task"], event["answer"]
            task = tasks["boundary/" + name]
            target = targets[name]
            rt.check_answer(answer)
            rt.require(answer["kind"] == "answer", "expected a bounded proposal")
            key = identity(checkers[task["task_id"]], task, answer["proposal"])
            source, result, action = replay_cache.resolve(
                db, key, origin, lambda: rt.encode(rt.verdict(target, answer)))
            # Even a cache hit must match the complete frozen proof or counterexample.
            rt.require(result == rt.encode(event["verdict"]), "frozen verdict mismatch")
            records.append(dict(task_id=task["task_id"], task_sha256=spec.digest(task),
                                turn=event["turn"], proposal=answer["proposal"], key=key,
                                action=action, origin=source, verdict=rt.decode(result)))
        rt.require({r["task_id"] for r in records} == tasks.keys(), "incomplete task coverage")
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tasks", type=Path)
    parser.add_argument("agent", choices=AGENTS)
    parser.add_argument("--cache", type=Path, help="Trusted local SQLite file. Omit to force fresh Lean.")
    args = parser.parse_args()
    try:
        tasks = spec.validate(rt.decode(args.tasks.read_bytes()), spec.catalog("holdout"))
        state = traces()[args.agent]
        env = environment()
        graph = imports.snapshot(tasks)
        checkers = imports.checkers(env, graph)
        with closing(replay_cache.cache(args.cache)) if args.cache else nullcontext() as db:
            records = execute(tasks, state, checkers, db)
        print(rt.encode(dict(schema=SCHEMA, receipt=spec.receipt("holdout", tasks),
                             revision=command("git", "rev-parse", "HEAD"), environment=env, graph=graph,
                             agent=args.agent, trace_sha256=spec.digest(state), records=records)))
    except (KeyError, ValueError, TypeError, OSError, RuntimeError, subprocess.SubprocessError,
            sqlite3.Error) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
