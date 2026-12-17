"""Paired subprocess timings of full and incremental Lean proposal replay."""
import argparse
from pathlib import Path
from statistics import median
import subprocess
import sys
import tempfile
import time

import incremental_lean as lean
import semantic_agent_runtime as rt


def timed(tasks, agent, cache):
    cmd = [sys.executable, str(Path(lean.__file__).resolve()), str(tasks), agent]
    if cache is not None:
        cmd.extend(["--cache", str(cache)])
    start = time.perf_counter_ns()
    raw = subprocess.check_output(cmd, timeout=1800)
    elapsed = time.perf_counter_ns() - start
    return elapsed, rt.decode(raw)


def compare(full, cached):
    rt.require({k: v for k, v in full.items() if k != "records"} ==
               {k: v for k, v in cached.items() if k != "records"}, "run context drift")
    hits = wrong = 0
    rt.require(bool(full["records"]), "empty replay")
    for fresh, actual in zip(full["records"], cached["records"], strict=True):
        fields = ("task_id", "task_sha256", "proposal", "turn", "key")
        rt.require(all(rt.encode(fresh[k]) == rt.encode(actual[k]) for k in fields), "wrong job")
        rt.require(fresh["action"] == "run" and actual["action"] in ("run", "reuse"), "wrong action")
        mismatch = rt.encode(fresh["verdict"]) != rt.encode(actual["verdict"])
        if actual["action"] == "reuse":
            hits += 1
            wrong += int(mismatch)
        else:
            rt.require(not mismatch, "fresh Lean results differ")
    return dict(requests=len(full["records"]), hits=hits, wrong_hits=wrong)


def benchmark(tasks, repeats):
    for trial in range(repeats):
        with tempfile.TemporaryDirectory() as tmp:
            db = Path(tmp) / "replay.sqlite"
            for i, agent in enumerate((*lean.AGENTS, lean.AGENTS[0])):
                # Alternate the order of each pair, preserving cache history.
                cached_first = bool((trial + i) % 2)
                print(f"trial {trial + 1}, step {i + 1}, {agent}", file=sys.stderr, flush=True)
                if cached_first:
                    fast_ns, cached = timed(tasks, agent, db)
                    full_ns, full = timed(tasks, agent, None)
                else:
                    full_ns, full = timed(tasks, agent, None)
                    fast_ns, cached = timed(tasks, agent, db)
                counts = compare(full, cached)
                print(rt.encode(dict(trial=trial + 1, step=i + 1, cached_first=cached_first,
                                     full_ns=full_ns, cached_ns=fast_ns, **counts,
                                     full=full, cached=cached)), flush=True)
                rt.require(counts["wrong_hits"] == 0, "incorrect reuse")


def summarize(rows):
    """Aggregate paired wall times by trial. Count only hits that had an uncached oracle."""
    stages = ("cold", "second_agent", "midpoint", "warm")
    agents = (*lean.AGENTS, lean.AGENTS[0])
    rt.require(len(rows) > 0 and len(rows) % 4 == 0, "incomplete trials")
    for i, row in enumerate(rows):
        rt.require((row["trial"], row["step"], row["full"]["agent"]) ==
                   (i // 4 + 1, i % 4 + 1, agents[i % 4]), "incorrect trial order")
        counts = compare(row["full"], row["cached"])
        rt.require(all(row[k] == v for k, v in counts.items()), "incorrect counts")
        for key in ("full_ns", "cached_ns"):
            rt.require(type(row[key]) is int and row[key] > 0, "invalid timing")

    def group(indices):
        batches = [[rows[start + i] for i in indices] for start in range(0, len(rows), 4)]
        def totals(key):
            return [sum(row[key] for row in batch) for batch in batches]

        full, cached = totals("full_ns"), totals("cached_ns")
        requests, hits, wrong = (sum(totals(k)) for k in ("requests", "hits", "wrong_hits"))
        return dict(requests=requests, hits=hits, wrong_hits=wrong, hit_rate=hits / requests,
                    wrong_hit_rate=wrong / hits if hits else None,
                    full_median_s=median(full) / 1e9, cached_median_s=median(cached) / 1e9,
                    paired_median_saving=median(1 - b / a for a, b in zip(full, cached)))

    return dict(trials=len(rows) // 4, **{name: group([i]) for i, name in enumerate(stages)},
                first_pass=group(range(3)), cross_agent=group([1, 2]), total=group(range(4)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("tasks", type=Path, nargs="?")
    source.add_argument("--summarize", type=Path, help="Read paired JSONL from a completed run")
    parser.add_argument("--repeats", type=int, default=1)
    args = parser.parse_args()
    if args.repeats < 1:
        parser.error("expected at least one trial")
    if args.summarize:
        print(rt.encode(summarize([rt.decode(line) for line in args.summarize.read_bytes().splitlines()])))
    else:
        benchmark(args.tasks, args.repeats)
