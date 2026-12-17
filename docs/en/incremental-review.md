# Incremental replay of demo review points

[中文](../incremental-review.md)

This local experiment asks which synthetic T01 binding checks need to run again after a preview changes. [The runner](../../scripts/incremental_review.py) reads two Git blobs from [#2152](https://github.com/lean-cn-law/lean-cn-law/pull/2152), [A](https://github.com/lean-cn-law/lean-cn-law/commit/37a0b0fc8474f34ba190597d4d515896e869300d) and [B](https://github.com/lean-cn-law/lean-cn-law/commit/05c888abf3743147b77de3fc362370a211982dee). It checks their SHA-256 digests before parsing and runs only the checkout's verifier. Skip the fetch if both commits are already local.

```sh
git fetch --no-tags https://github.com/lean-cn-law/lean-cn-law.git refs/pull/2152/head
python scripts/incremental_review.py --audit A B A
python -m unittest scripts.tests.test_incremental_review
```

## Cold replay

| Version | Points | Added | Changed | Removed | Run | Reused |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| A | 193 | 193 | 0 | 0 | 193 | 0 |
| B | 273 | 80 | 137 | 0 | 217 | 56 |
| A | 193 | 0 | 137 | 80 | 0 | 193 |

The previews share a sourceRef. All 193 old point keys survive, yet 16 of 28 questions change version, invalidating 137 bindings. The remaining 12 questions account for 56 hits. Returning to A removes 80 points from the active set and recovers the exact earlier results, including the 137 that differ from B.

The scheduler makes 410 of 659 possible calls to `review_points.validate`. The optional `--audit` separately runs all 659 checks and compares each output with the scheduled result. These are call counts. Preflight always runs. No wall-clock or Lean speedup is inferred.

## Inspect and reproduce

- Add `--details` for one JSON object per snapshot with per-point identities, native T01 keys, input and result digests, original preview hashes and removed IDs. Changes are relative to the previous argument in this invocation. Hits depend on the entire cache history.
- The default cache lives in memory. Use `--cache replay.sqlite` with a trusted local path outside the checkout to persist receipts. Each successful snapshot commits separately. A checksum detects accidental corruption. It cannot authenticate a cache supplied by another party.
- Every lookup follows demo, edition, question, anchor and point-key checks. The task digest covers the complete packet and manifest, point identity, Python version and verifier sources. A sibling edit can invalidate the entire question. Snapshot hashes track provenance separately so unrelated edits allow reuse.
- The probe uses a synthetic model record with assessment `unknown`. The cache holds structural validation summaries. It grants no human approval, imports no opinions and measures no coverage of unlinked legal dependencies. See [#2148](https://github.com/lean-cn-law/lean-cn-law/pull/2148) for the proposed evidence boundaries.

## TaskSpec and Lean replay

[The verifier](../../scripts/incremental_lean.py) validates all six holdout tasks against the [TaskSpec draft](leanlawbench.md). For each bounded proposal in the frozen traces, a miss calls the existing `Task.judge` to search for a counterexample, prove the universal claim or witness in Lean and check the axiom allowlist. Hits require a local receipt checksum and exact canonical agreement with the frozen verdict, including proof text and witness values. A mismatch aborts and rolls back the batch. Failed batches do not enter the statistics.

Use Bash in a trusted Git checkout with project dependencies installed and an empty local output directory.

```sh
mkdir -p .cache/lean-replay
python scripts/leanlawbench_tasks.py export holdout > .cache/lean-replay/tasks.json
python scripts/benchmark_lean_replay.py .cache/lean-replay/tasks.json --repeats 3 > .cache/lean-replay/pairs.jsonl
python scripts/benchmark_lean_replay.py --summarize .cache/lean-replay/pairs.jsonl
```

Run `python scripts/incremental_lean.py .cache/lean-replay/tasks.json coder-1.5b` for a fresh pass. Add `--cache .cache/lean-replay/local.sqlite` for persistent reuse. Both experiments share [SQLite receipts](../../scripts/replay_cache.py) with separate digest domains. Each task key covers the full specification, bounded proposal, toolchain version, verifier, protocol, module dependencies and Lake configuration. Model and turn remain provenance.

[Paired trials](../../scripts/benchmark_lean_replay.py) start with empty evidence caches. Each runs coder-1.5b, general-0.5b, midpoint and coder-1.5b again, alternating the order of fresh and incremental subprocesses per pair. Timing spans process launch through complete output and exit, including binding, environment checks, Lake dependency checks, SQLite operations and Lean calls. Lake and OS caches remain available. Inference, prompt reconstruction and parent aggregation are excluded. The original executor remains responsible for full agent evaluation.

Hit rate divides hits by requests. Wrong-hit rate divides hits that disagree with a fresh Lean verdict by hits, with `null` for zero hits. The summary reports median trial totals and median paired fractional savings separately, separating the initial three runs from the repeated replay.

### Original baseline (replay v1, whole-tree invalidation)

| Phase | Full median (s) | Incremental median (s) | Hits / proposals | Errors / hits |
| --- | ---: | ---: | ---: | ---: |
| coder-1.5b | 11.958 | 11.767 | 0/45 | — |
| general-0.5b | 11.035 | 2.148 | 33/42 | 0/33 |
| midpoint | 11.724 | 5.192 | 21/45 | 0/21 |
| coder-1.5b (repeat) | 11.895 | 0.303 | 45/45 | 0/45 |

Three paired trials on local WSL, Python 3.12.3 and Lean 4.36.0. The median first-pass total fell from 34.717 s to 18.998 s with 54/132 hits. Including the repeat gives 46.612 s and 19.299 s. Across 99 hits (15 distinct keys, 54 proofs and 45 counterexamples) no incorrect reuse was observed. Repeated trials on the same inputs do not establish a zero error rate on unseen tasks.

## Invalidation by module imports

[The graph tool](../../scripts/lean_replay_graph.py) reads tracked CnLaw modules in one batch with the pinned Lean 4.36.0 `--deps-json --stdin` parser. Each task starts at its target module. A node binds the module name, source, direct imports and recursive digests of project children. Init, Std and Lean are covered by the trusted toolchain. Shared nodes are hashed once. Unresolved project modules, cycles, parse failures and unsupported external packages abort the run. Direct project imports are built with `lake --rehash build` before cache lookup.

`lean-proposal-replay/2` binds the task's own root digest. The revision and full graph are provenance. Unrelated module edits permit reuse. Frozen TaskSpec and protocol checks still reject target or protocol drift. A runner or Lake configuration change invalidates all keys. Use a trusted fixed toolchain and clean checkouts. This tracks Lean imports for six tasks only. It cannot establish legal interpretation dependencies or track arbitrary external file reads.

Use the same scripts, task batch and local SQLite path in two trusted checkouts. Start with a separate empty cache per revision pair and producer. The Bash example assumes `OLD` and `NEW` point at prepared directories. Outputs go to the working directory.

```sh
python "$OLD/scripts/incremental_lean.py" tasks.json coder-1.5b --cache check.sqlite > before.json
python "$NEW/scripts/incremental_lean.py" tasks.json coder-1.5b --cache check.sqlite > after.json
python "$NEW/scripts/incremental_lean.py" tasks.json coder-1.5b > fresh.json
python "$NEW/scripts/lean_replay_graph.py" before.json after.json
```

The comparator shows one shortest path per changed module on each side, retaining old paths for removed dependencies. It explains local reports and cannot authorize reuse. Compare the decoded `fresh.json` and `after.json` objects with `benchmark_lean_replay.compare` to check every result.

### Historical replay

In isolated directories, check out the CnLaw sources and Lake configuration at each listed revision and use the same scripts and frozen traces from this branch. Run the two models and midpoint independently, seeding on the old version and comparing reuse on the new version with a fresh run. For all six tasks at each of the six revisions the project import sets matched Lake's `importArts` in the generated `*.setup.json` files.

| Revisions | Invalidated tasks | Rerun | Hits | Wrong hits |
| --- | --- | ---: | ---: | ---: |
| `635c0004 → 991d56a1` | `intakeTimely`, `recoveryClear` | 9 | 35 | 0 |
| `778fd15a → 46558977` | `recoveryClear` | 3 | 41 | 0 |
| `e4124c09 → f22dbdf7` | — | 0 | 44 | 0 |

The first change touches `Basic`, imported directly and transitively. In the second, changes including `LegalModel.Attributes` reach one task via `LookupProvisionGenerated`. The third changes the CnLaw tree outside all six closures. These fixed samples do not establish an error rate for other tasks.
