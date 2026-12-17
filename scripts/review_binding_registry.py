"""Local-only derived registry experiment. Never a receipt for the original push."""
import argparse
from pathlib import Path
import sys
import tempfile

import review_binding_auto as auto
import review_followup as driver
import review_followup_live as live


def derive(side, protocol):
    root, source = side["root"], side["sha"]
    registry = side["derived"]
    inputs = side["inputs"]

    def git(*args, **kwargs):
        return driver.git(root, *args, **kwargs).decode().strip()

    if (git("rev-parse", "HEAD") != source or git("diff", "--cached", "--name-only")
            or git("diff", "--name-only").splitlines() != registry["paths"]
            or registry["paths"] not in ([], ["CnLaw.lean"])
            or driver.file_hashes(root, protocol) != protocol
            or driver.digest((root / "CnLaw.lean").read_bytes()) != registry["root_sha256"]):
        raise driver.ReplayError("registry_source_mismatch")
    # Only in prepare_endpoint's disposable clone. Never move a branch or
    # present a generated tree as the caller's commit.
    target, tree = source, side["tree"]
    if registry["paths"]:
        git("add", "--", "CnLaw.lean")
        tree = git("write-tree")
        if (git("diff", "--name-status", source, tree) != "M\tCnLaw.lean"
                or git("ls-tree", source, "CnLaw.lean").split()[0] != "100644"
                or git("ls-tree", tree, "CnLaw.lean").split()[0] != "100644"
                or driver.digest(driver.git(root, "show", tree + ":CnLaw.lean")) != registry["root_sha256"]):
            raise driver.ReplayError("unexpected_registry_tree")
        actor = "Derived registry <registry@example.invalid> 946684800 +0000"
        data = (f"tree {tree}\nparent {source}\nauthor {actor}\ncommitter {actor}\n\n"
                "Local registry replay only\n")
        target = git("hash-object", "-t", "commit", "-w", "--stdin", input_bytes=data.encode())
    return dict(source=source, source_tree=side["tree"], original_sha256=inputs["source_sha256"],
                registry=registry, sha=target, tree=tree, compile_sha256=inputs["compile_sha256"],
                effective_sha256=inputs["effective_sha256"], registry_sha256=registry["root_sha256"])


def check(directory, manifest):
    if driver.artifact_json(driver.artifact_file(directory, "sources.json").read_bytes()) != manifest:
        raise driver.ReplayError("registry_manifest_mismatch")
    run = directory / "derived"
    report = driver.artifact_json(driver.artifact_file(run, "report.json").read_bytes())
    execution = driver.artifact_json(driver.artifact_file(run, driver.BINDING_EXECUTION_FILE).read_bytes())
    if (report["execution_status"] != "verified" or driver.recompute(run) != report["compare"]
            or execution["protocol"] != manifest["protocol"]):
        raise driver.ReplayError("registry_recompute_mismatch")
    for name, mapping in manifest["endpoints"].items():
        actual = execution["sides"][name]
        if (report[name] != mapping["sha"] or any(actual[k] != mapping[k] for k in
                ("sha", "tree", "compile_sha256", "effective_sha256", "registry_sha256"))):
            raise driver.ReplayError("registry_execution_mismatch")
    return dict(scope="derived_only", status=report["status"], reason=report["reason"],
                packet_count=report["packet_count"], sources_sha256=driver.identity(manifest))


def run(repo, before, after, output, timeout=1200, mode="collect"):
    repo = repo.resolve()
    if output.is_symlink() or (mode != "check" and output.exists()):
        raise driver.ReplayError("invalid_output")
    if timeout <= 0 or mode not in ("plan", "check", "collect"):
        raise driver.ReplayError("invalid_arguments")
    driver.require_binding_prerequisites()
    plan = driver.plan(repo, before, after)
    if plan["status"] != "ready":
        raise driver.ReplayError(plan["reason"])
    protocol = live.endpoint_protocol(driver, repo, plan)
    with tempfile.TemporaryDirectory(prefix="local-registry-") as tmp:
        endpoints = {}
        for name, sha in (("before", before), ("after", after)):
            side = driver.prepare_endpoint(repo, sha, Path(tmp) / name, timeout)
            endpoints[name] = derive(side, protocol)
        if all(v["source"] == v["sha"] for v in endpoints.values()):
            raise driver.ReplayError("use_original_binding_auto")
        manifest = dict(scope="derived_only", endpoints=endpoints, protocol=protocol)
        if mode == "plan":
            return dict(status="planned_only", **manifest)
        if mode == "collect":
            # Make the first temporary object available to the original runner.
            store = Path(tmp) / "after"
            a, b = endpoints["before"]["sha"], endpoints["after"]["sha"]
            driver.git(store, "fetch", "--no-tags", "--", str(Path(tmp) / "before"), a)
            output.mkdir(mode=0o700)
            driver.write_json(output / "sources.json", manifest)
            auto.run(store, a, b, output / "derived", timeout)
        return check(output, manifest)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("repo", "event", "output"):
        parser.add_argument("--" + arg, required=True, type=Path)
    parser.add_argument("--mode", choices=["plan", "collect", "check"], default="plan")
    parser.add_argument("--timeout", type=int, default=1200)
    args = parser.parse_args(argv)
    try:
        pair = driver.interval_from_event("push", driver.artifact_json(args.event.read_bytes()))
        result = run(args.repo, *pair, args.output, args.timeout, args.mode)
    except (RuntimeError, ValueError, TypeError, KeyError, OSError, AttributeError) as exc:
        reason = exc.details["code"] if isinstance(exc, driver.ReplayError) else "registry_replay_failed"
        print(driver.canonical(dict(status="incomplete", reason=reason)), file=sys.stderr)
        return 2
    print(driver.canonical(result))
    return 2 if result["status"] == "incomplete" else 0


if __name__ == "__main__":
    raise SystemExit(main())
