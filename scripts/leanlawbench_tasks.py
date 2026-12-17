"""LeanLawBench draft. Build trusted task inputs or join two untrusted reports by input only."""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path

import semantic_agent_runtime as rt
import semantic_survivor_feedback as replay

ROOT = rt.workload.ROOT
SCHEMA = "taskspec/0.1-draft"
RECEIPT = "task-receipt/0.1-draft"
TOOLCHAIN = "leanprover/lean4:v4.36.0"
BENCHMARK = "2695145c480b13faddd8ec32068afae3fdf9f61820520321f10100d9629cb1fc"
# A profile change needs an explicit version review even when both endpoints upgrade.
PINS = {
    "paragraph": "2f375afc26d5bd73b780efa56a46f2449f37496b70d37b58aa1766401e71b8d5",
    "mutation": "827ef7f445805c77893b95807975d1d52b6a4496d69298fdbdbeb5af1d336c8a",
    "dev": "48258ddd5583d5e2d371c0ea26d1b44ae62f27c8984bd8d3977caef30d0d9761",
    "holdout": "64f06d1e4f84c9a241683b2798767e4c464e6482f49bda9126c7525e052b5f6e",
}


def check(ok, code, task=""):
    if not ok:
        raise ValueError(f"{code} {task}".strip())


def digest(value):
    return rt.digest(rt.encode(value))


def spec(key, request, scope, target, **fields):
    return dict(schema=SCHEMA, task_id=key, task_version=1, split="public_regression",
                toolchain=TOOLCHAIN, request=request, scope=scope, target=target,
                law_binding=dict(status="unreviewed", refs=[]), **fields)


def paragraphs():
    """Read only source-side records. Rebind every core quote to its checked corpus."""
    import element_reference as source
    from evaluate_elements import load_reference, location

    laws = {s["law_id"]: s for s in rt.decode(source.INDEX.read_bytes())["statutes"]}
    for row in load_reference(source.SOURCE.read_bytes(), laws):
        if row["split"] != "core":
            continue
        law, article, para = location(row)
        key = f"paragraph/{law}/{article}/{para}"
        ref = {k: row[k] for k in ("law_id", "title", "effective_date", "article", "para", "text")}
        ref["department"] = laws[law]["department"]
        task = spec(key, "extract_elements", "paragraph", dict(fields=list(source.FIELDS)))
        task["law_binding"]["refs"].append(ref)
        yield task


def mutation_target(source, edit):
    return dict(module=edit.module_rel, declaration=edit.decl_name, line=edit.line,
                before=edit.original, after=edit.replacement, fingerprint=edit.fingerprint,
                source_sha256=rt.digest(source),
                mutant_sha256=rt.digest(replay.engine.apply_mutant(source, edit)))


def mutations():
    raw = replay.engine.OUT_JSON.read_bytes()
    check(hashlib.sha256(raw).hexdigest() == BENCHMARK, "benchmark_drift")
    for case in replay.benchmark_cases(rt.decode(raw)):
        yield spec("semantic_mutation/" + case.name, "compare_behavior", "module_local",
                   mutation_target(case.source, case.edit), benchmark_sha256=BENCHMARK)


def boundaries(split):
    for task in rt.workload.SPLITS[split]:
        target = dict(module=task.path.relative_to(ROOT).as_posix(), declaration=task.fn,
                      source_sha256=rt.digest(task.path.read_text(encoding="utf-8")))
        row = spec("boundary/" + task.fn, "prove_threshold", "all_nat", target)
        if task.fn == "reviewOnTime":
            row["task_version"] = 2  # Source binding changed since the first public draft.
        yield row


def index(rows):
    result = {}
    check(isinstance(rows, list), "invalid_batch")
    for row in rows:
        check(isinstance(row, dict) and type(row.get("task_id")) is str, "invalid_task")
        key = row["task_id"]
        check(key not in result, "duplicate_task", key)
        result[key] = row
    return dict(sorted(result.items()))


def catalog(profile):
    check((ROOT / "lean-toolchain").read_text(encoding="utf-8").strip() == TOOLCHAIN, "toolchain_drift")
    if profile == "paragraph":
        rows = paragraphs()
    elif profile == "mutation":
        rows = mutations()
    else:
        rows = boundaries(profile)
    tasks = index(list(rows))
    check(digest(tasks) == PINS[profile], "catalog_drift", profile)
    return tasks


def validate(rows, expected):
    actual = index(rows)
    for key in actual:
        check(key in expected, "unknown_task", key)
    for key, task in expected.items():
        check(key in actual, "missing_task", key)
        row = actual[key]
        check(row.keys() == task.keys(), "schema_drift", key)
        for field, value in task.items():
            check(rt.encode(row[field]) == rt.encode(value), field + "_drift", key)
    return actual


def receipt(profile, tasks):
    """Compute from decoded inputs, never copy a sender-supplied digest."""
    return dict(schema=RECEIPT, profile=profile, tasks_sha256=digest(tasks),
                records=[dict(task_id=k, task_version=t["task_version"], task_sha256=digest(t))
                         for k, t in sorted(tasks.items())])


def check_receipt(value, profile, expected):
    reference = receipt(profile, expected)
    check(type(value) is dict and value.keys() == reference.keys(), "invalid_receipt")
    check(value["schema"] == RECEIPT, "schema_drift")
    check(value["profile"] == profile, "profile_drift")
    validate(value["records"], index(reference["records"]))
    check(value["tasks_sha256"] == reference["tasks_sha256"], "batch_drift")


def downstream_plan(rows):
    """Rebind TaskSpec inputs to the mutation engine's independent dry-run selection."""
    tasks = validate(rows, catalog("mutation"))
    engine = replay.engine
    cap = rt.decode(engine.OUT_JSON.read_bytes())["selection_policy"]["max_mutants_per_module"]
    modules = {}
    rebound = []
    for module in engine.BENCHMARK_MODULES:
        path = module.module_rel
        if not any(t["target"]["module"] == path for t in tasks.values()):
            continue
        plan = engine.run_module_mutation(path, id_prefix=module.dept_slug, max_mutants=cap,
                                          check_downstream=True, dry_run=True)
        source = (ROOT / path).read_bytes().decode("utf-8")
        check(plan["module_rel"] == path and plan["module_sha256"] == rt.digest(source),
              "source_drift", path)
        modules[path] = dict(planned=plan["downstream_importers"],
                             unchecked=plan["downstream_unchecked_sources"])
        for item in plan["selected_mutants"]:
            edit = engine.MutantSpec(**item)
            key = "semantic_mutation/" + edit.mutant_id
            if key in tasks:
                rebound.append(dict(tasks[key], target=mutation_target(source, edit)))
    actual = validate(rebound, tasks)
    return dict(verification="plan_only", receipt=receipt("mutation", actual), modules=modules)


def bind(report, tasks, executor):
    """Compare canonical inputs. Do not upgrade imported outcomes to verified evidence."""
    check(isinstance(report, dict) and type(report.get("schema_version")) is int
          and report["schema_version"] == 1, "schema_drift")
    check(report.get("benchmark_sha256") == BENCHMARK, "benchmark_drift")
    check(report.get("lean_version") == rt.decode(replay.engine.OUT_JSON.read_bytes())["lean_version"],
          "toolchain_drift")
    check(report.get("scope") == "module_local", "scope_drift")
    if executor == "search":
        check(report.get("cohort") == "historical", "cohort_drift")
    status = "verdict" if executor == "probe" else "status"
    rows = {}
    check(type(report.get("cases")) is list, "invalid_batch")
    for row in report["cases"]:
        check(isinstance(row, dict) and type(row.get("id")) is str, "invalid_row")
        key = "semantic_mutation/" + row["id"]
        if executor == "probe" and row["id"] == "property-control" and row.get("scope") == "synthetic":
            check(key not in rows, "duplicate_task", key)
            rows[key] = None
            continue
        check(key in tasks, "unknown_task", key)
        check(key not in rows, "duplicate_task", key)
        for field, value in tasks[key]["target"].items():
            check(rt.encode(row.get(field)) == rt.encode(value), field + "_drift", key)
        check(type(row.get(status)) is str and row[status], "missing_outcome", key)
        rows[key] = dict(reported=row[status], evidence_sha256=digest(row))
    control = "semantic_mutation/property-control"
    excluded = control in rows
    rows.pop(control, None)
    check(rows.keys() == tasks.keys(), "missing_task")
    return rows, excluded


def join(tasks, probe, search):
    a, excluded = bind(probe, tasks, "probe")
    b, _ = bind(search, tasks, "search")
    return dict(schema="input-alignment/0.1-draft", verification="inputs_only",
                property_control_excluded=excluded,
                pairs=[dict(task_id=k, task_sha256=digest(t), probe=a[k], search=b[k])
                       for k, t in tasks.items()])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    for name in ("export", "check", "receipt", "check-receipt"):
        command = commands.add_parser(name)
        command.add_argument("profile", choices=PINS)
        if name != "export":
            command.add_argument("file", type=Path)
    commands.add_parser("plan-downstream").add_argument("file", type=Path)
    command = commands.add_parser("join")
    command.add_argument("probe", type=Path)
    command.add_argument("search", type=Path)
    args = parser.parse_args()
    try:
        if args.action == "join":
            result = join(catalog("mutation"), rt.decode(args.probe.read_bytes()),
                          rt.decode(args.search.read_bytes()))
        elif args.action == "plan-downstream":
            result = downstream_plan(rt.decode(args.file.read_bytes()))
        else:
            expected = catalog(args.profile)
            if args.action == "export":
                result = list(expected.values())
            elif args.action == "receipt":
                actual = validate(rt.decode(args.file.read_bytes()), expected)
                result = receipt(args.profile, actual)
            else:
                value = rt.decode(args.file.read_bytes())
                if args.action == "check-receipt":
                    check_receipt(value, args.profile, expected)
                else:
                    validate(value, expected)
                result = dict(count=len(expected), tasks_sha256=digest(expected))
        print(rt.encode(result))
    except (ValueError, KeyError, TypeError, OSError, RecursionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
