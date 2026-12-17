# LeanLawBench inputs and execution records (draft)

[中文](../leanlawbench.md) · [Coordination in #2000](https://github.com/lean-cn-law/lean-cn-law/issues/2000) · [Runtime](semantic-agent-runtime.md) · [Source references](element-reference.md)

Run in a trusted checkout with Python 3.11+, Lean 4.36.0 and built dependencies. Keep generated JSON local. Use UTF-8 redirection. The last command runs Lean without any model service.

```sh
python scripts/leanlawbench_tasks.py export paragraph > paragraph.json
python scripts/leanlawbench_tasks.py check paragraph paragraph.json
python scripts/leanlawbench_tasks.py export mutation > mutation.json
python scripts/leanlawbench_tasks.py check mutation mutation.json
python scripts/leanlawbench_tasks.py export holdout > public.json
python scripts/leanlawbench_agents.py frozen holdout public.json --workers 3 > runs.json
```

## Inputs and versions

Exchange complete JSON arrays under `taskspec/0.1-draft`. A stable `task_id` identifies the problem. Increment `task_version` from 1 when facts, applicable edition, goal, required inference chain or intrinsic attempt constraints change. Keep link repairs outside the task. Switching solvers preserves identity. A separate protocol pins budget, search policy, prompts and verifier. All batches are public regression inputs.

| Profile | Scope |
| --- | --- |
| paragraph | Rebuild 1,800 core paragraphs with department, title, edition, position, text and corpus checks. Expose only six field names alongside the source, excluding preliminary answers, Lean predictions and implementations. Input checks only. |
| mutation | Rebuild 32 historical survivors from trusted sources. Bind benchmark, module, declaration, line, edit, fingerprint and both source digests. Compare module-local behavior. |
| dev / holdout | Two development tasks and six previously published holdout tasks. Bind functions and source digests. Prove threshold equivalence over all natural numbers. |

All tasks carry `law_binding.status` of `unreviewed`. Mutation and threshold tasks have empty references. Text alignment does not imply independent legal adjudication. Proofs concern the encoded model.

Hash a task with SHA-256 over UTF-8 Python `json.dumps` output using sorted keys, ASCII escaping, compact separators and no nonfinite numbers. Hash a batch the same way after indexing by ID. Reject duplicate JSON keys, duplicate, unknown or missing tasks and field drift. Order is immaterial. Review versions and input changes before updating pins.

## Pairing

Save the default historical report from [#1891](https://github.com/lean-cn-law/lean-cn-law/pull/1891) as `search.json` separately. The code here has no dependency on that branch.

```sh
python scripts/semantic_survivor_feedback.py > probe.json
python scripts/leanlawbench_tasks.py join probe.json search.json
```

`inputs_only` excludes the property control and preserves the reported outcomes and row hashes. It neither executes report contents nor certifies claims or totals. A universal equivalence proof and exhausted finite search can coexist for `social-24`. A null downstream reference means no attached evidence. Future downstream records should include revision, plan, baseline, actual checks and rejection location, distinguishing no dependents, incomplete checks, checked without detection and new rejection.

## Dispatch and replay

The example assumes a loopback OpenAI-compatible server. The `ollama` adapter is also supported. Ports come only from explicit arguments. Use unique aliases and a new directory and alias for changed weights. Aliases cannot authenticate model identity.

```sh
python scripts/leanlawbench_tasks.py export dev > dev.json
python scripts/leanlawbench_agents.py run dev dev.json --directory runs --agent openai coder 23861 --agent midpoint midpoint 0
python scripts/leanlawbench_agents.py replay dev dev.json --directory runs --agent openai coder 0 --agent midpoint midpoint 0
```

Up to eight agents run independently with one to three workers and separate checkpoints. Each task allows four turns. Repeat the same command to resume. An unanswered reservation still consumes a turn. Output follows argument order. Task hashes link records with protocol, first and final outcomes, actual turns, model latency, known usage and missing usage counts. Replay reconstructs prompts, verdicts and proofs. Timing and usage are recorded observations. Live runs also get a second offline check. A failed worker prevents a complete report while preserving checkpoints.

`frozen` accepts only the three published traces using the specified protocol migration. Lean diagnostics are decoded as JSON. The original plan and traces remain intact. Compare with `--workers 1` for serial replay. Run tests with `python -m unittest discover -s scripts/tests -p test_leanlawbench.py`.

## Executor compatibility

The [JSON Schema](../../scripts/leanlawbench.schema.json) checks the shape of a batch or receipt. The CLI additionally checks exact types, full membership and source bindings. Reject duplicate JSON keys before conversion to a map. Use decimal integers without fractions, exponent notation or booleans for integer fields.

```sh
python scripts/leanlawbench_tasks.py export mutation > mutation.json
python scripts/leanlawbench_tasks.py receipt mutation mutation.json > receipt.json
python scripts/leanlawbench_tasks.py check-receipt mutation receipt.json
python scripts/leanlawbench_tasks.py plan-downstream mutation.json > plan.json
```

An independent executor should derive its own `task-receipt/0.1-draft` after decoding the inputs. The reference command above supplies a comparison vector. For each record emit `task_id`, `task_version` and the full task digest `task_sha256`. Also return the profile and the digest of the ID-to-task map as `tasks_sha256`. Sort object keys recursively, preserve array order, use lowercase four-digit Unicode escapes for non-ASCII UTF-16 code units and skip Unicode normalization. The order of records is irrelevant. A receipt checks input identity only. It does not attest to execution, authorship or correctness.

The development task `boundary/reviewOnTime` moved to version 2 when its original source binding was restored. Re-export dev tasks and start a fresh run. The other three batch hashes are unchanged. A missing or repeated ID, version mismatch, swapped task digest or batch drift causes exit 2. For example, `semantic_mutation/constitutional-01` still hashes to `6509afca887c51299a63b0b0229077e01a00bd4c9ca469fdc2ab00a5bfc918c6`.

`plan-downstream` accepts only the full mutation batch. It asks the mutation engine to reselect edits in dry-run mode, reconstructs both source digests and compares the targets before emitting a receipt. The module plans list direct consumers and unchecked sources at the current checkout. No downstream compilation occurs. Keep actual baseline and mutant evidence separate.

## Checking one direct-import run

Start in a clean Git checkout containing the collector. Collection requires a native Linux or WSL2 filesystem such as ext4, readable `/proc`, `findmnt` and the pinned Lean toolchain. Keep the checkout and output on Linux, with output outside the repository. The collector builds the planned dependencies from scratch, hashes sources and objects and checks them again with Lake builds disabled. Direct Lean invocations run serially with a 120-second timeout each (override with `--timeout`). Keep logs and run directories local.

```sh
BASE=$(git rev-parse HEAD)
OUT=$(mktemp -d "$HOME/bench.XXXXXXXX")
python3 scripts/leanlawbench_tasks.py export mutation > "$OUT/tasks.json"
python3 scripts/leanlawbench_tasks.py receipt mutation "$OUT/tasks.json" > "$OUT/receipt.json"
python3 scripts/leanlawbench_tasks.py check-receipt mutation "$OUT/receipt.json"
python3 scripts/leanlawbench_tasks.py plan-downstream "$OUT/tasks.json" > "$OUT/plan.json"
python3 scripts/downstream_evidence.py collect --base "$BASE" --tasks "$OUT/tasks.json" --out "$OUT/run" > "$OUT/collected.json"
python3 scripts/downstream_evidence.py verify --base "$BASE" --tasks "$OUT/tasks.json" --run "$OUT/run" > "$OUT/report.json"
```

On any supported Python platform, `verify` uses the same clean commit to reconstruct tasks, edits and plans for one run. It invokes neither Lean nor recorded commands. Missing, reordered or mismatched records fail verification. Each collection has its own `run_id`. Success establishes record consistency only. It cannot authenticate the runner or detect a wholesale rewrite with recomputed hashes. For independent replication, collect from another clean checkout of the same commit and compare call order, outcome, first rejection and reasons for skipped calls per task.

These 32 historical survivors passed both local checks and the downstream checks then in scope. They cannot estimate overall detection rates. At `507a4c4d`, the plan lists 13 downstream calls across four baselines and 103 mutant calls. Of the latter, 48 repeat selection conditions and 55 cover four files added to the earlier plan. These are planned counts. The scanner covers ordinary direct imports in CnLaw, CnLawNormVerify and scripts/judgments, excluding aggregate roots and transitive recompilation. Standalone witnesses are compiled without invoking main.

- `no_direct_importers` means local success and an empty plan with no known gaps.
- `complete_no_new_rejection` means both versions passed a nonempty plan.
- `downstream_proof_rejected` requires a passing baseline and local mutant, with the first failure attributable to a downstream proof. Remaining calls stop by protocol.
- `incomplete` preserves baseline or local failure, timeout, environment errors, unconfirmed loading or coverage gaps. Inspect calls, reasons and skipped steps under `records`, then consult the numbered logs.

## Comparing two collections

Start with the files above. Use another trusted, clean checkout of the same commit with built dependencies. Keep the absolute path in `OUT`. The index runs the existing downstream verifier on both directories. Only use a checkout whose scripts you trust.

```sh
BASE=$(git rev-parse HEAD)
python3 scripts/downstream_evidence.py collect --base "$BASE" --tasks "$OUT/tasks.json" --out "$OUT/repeat" > "$OUT/repeated.json"
python3 scripts/semantic_survivor_feedback.py > "$OUT/probe.json"
python3 scripts/semantic_counterexample_agent.py > "$OUT/search.json"
python3 scripts/leanlawbench_tasks.py join "$OUT/probe.json" "$OUT/search.json" > "$OUT/join.json"
python3 scripts/bench_execution_index.py --checkout "$PWD" --base "$BASE" \
  --tasks "$OUT/tasks.json" --receipt "$OUT/receipt.json" --run "$OUT/run" "$OUT/repeat" \
  --probe "$OUT/probe.json" --search "$OUT/search.json" --join "$OUT/join.json" > "$OUT/index.json"
```

In `mutation.comparison`, check `incomplete` even when `changed` is empty. The index rejects duplicate run IDs and different plans or budgets. It compares the baseline and mutant separately, including call order within each record, the first rejection location, coverage gaps and reasons for skipped calls. A stop can shift later call numbers, so absolute numbers and timings do not enter the comparison. Two matching records cannot establish who executed them.

`mutation.first_run_view` joins the first collection to reported behavior and proofs. The optional `--supplement` uses the same format as `bench_evidence_view.py`. Check `paused` for conflicting claims. A skipped call marked `protocol_stop` does not count as executed.

Each optional `--replay FILE` takes one [#2246](https://github.com/lean-cn-law/lean-cn-law/pull/2246) `lean-proposal-replay/2` report. The index checks the six-task receipt, frozen events and job keys against the supplied environment and root digests. It does not rebuild the import graph or rerun Lean. These entries stay under `holdout` as reported observations, separate from the 32 mutations. The index grants no cache reuse or legal approval.
