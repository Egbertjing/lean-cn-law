"""Opt-in execution adapter for #2043; #2063 remains the binding queue owner.

Only stdlib imports run on loading this adapter. Both Git endpoints must pass
the existing preflight AND the collector import closure below before any
endpoint script or optional binding import is executed. This is a trusted-code
boundary, not a sandbox for arbitrary commits, Lake files or Lean metaprograms.
"""
from __future__ import annotations

from pathlib import Path
import re
import sys
import tempfile
import time


FORMAT = "cnlaw.review-followup.binding-execution.v1"
MODE = "verified_public_compiled_endpoints"
# Shared material and ledger dependencies are checked in driver.plan().
# Only binding-specific imports and Lean modules need this second check.
PROTOCOL_FILES = (
    "scripts/review_bindings.py", "scripts/build_norm_verify.py",
    "scripts/generation/__init__.py", "scripts/generation/build_norm_verify.py",
    "scripts/verification/check_semantics_conformance.py",
    "CnLawNormVerify/Discovery.lean", "CnLawNormVerify/ReviewReadings.lean",
)
RUNNER_FILES = ("scripts/review_followup_live.py", "scripts/review_binding_followup.py",
                "scripts/review_binding_impact.py")
SIDE_FIELDS = {"sha", "tree", "toolchain", "lean_version", "lean_version_sha256", "source_sha256",
               "effective_sha256", "compile_sha256", "derived_sha256",
               "registry_sha256", "binding_sha256", "projected_packet_ids"}


def endpoint_protocol(driver, repo, planned):
    """Extra pins only tighten the existing exact-match policy; no endpoint imports."""
    expected = driver.file_hashes(driver.ROOT, (*driver.PROTOCOL_FILES, *PROTOCOL_FILES))
    # Read both complete inventories even when one side will not be compatible.
    sides = [{path: driver.digest(driver.git(repo, "show", planned[name] + ":" + path))
              for path in PROTOCOL_FILES} for name in ("before", "after")]
    if any(any(value != expected[path] for path, value in side.items()) for side in sides):
        raise driver.ReplayError("incompatible_binding_protocol")
    return expected


def preflight(driver, repo, planned):
    return dict(protocol=endpoint_protocol(driver, repo, planned),
                runner_sha256=driver.identity({"base": driver.runner_identity(),
                                               "binding": driver.file_hashes(driver.ROOT, RUNNER_FILES)}),
                python={"version": ".".join(map(str, sys.version_info[:3])),
                        "implementation": sys.implementation.name,
                        "executable_sha256": driver.digest(Path(sys.executable).resolve().read_bytes())})


def validate_public_inputs(driver, pair, packets):
    """Use #2063's fixed public contract BEFORE comparing/filtering any packet.

    The pinned prerequisite exposes the history predicate internally. Reuse it
    here without copying or relaxing its rules, including reopened sources.
    """
    import review_binding_followup as binding
    if driver.personal_metadata([list(side) for side in pair]) or driver.personal_metadata(packets):
        raise driver.ReplayError("non_public_binding_input")
    try:
        for snapshot, _ in pair:
            for material in snapshot["questions"].values():
                binding._public_history(material["changes"])
        binding.public_packets("".join(driver.canonical(packet) + "\n" for packet in packets))
    except (ValueError, TypeError, KeyError, AttributeError):
        raise driver.ReplayError("non_public_binding_input") from None


def read_inputs(driver, paths, heads):
    if len(paths) != 2 or any(not Path(p).is_file() or Path(p).is_symlink() for p in paths):
        raise driver.ReplayError("two_regular_binding_inputs_required")
    if Path(paths[0]).samefile(paths[1]):
        raise driver.ReplayError("independent_binding_inputs_required")
    # Freeze bytes once; later collection and replay never reopen caller files.
    envelopes = [driver.artifact_json(Path(path).read_bytes()) for path in paths]
    pair = driver.decode_public_binding_inputs(envelopes)
    if any(side[0]["head"] != sha for side, sha in zip(pair, heads)):
        raise driver.ReplayError("binding_endpoint_sha_mismatch")
    validate_public_inputs(driver, pair, [])
    return envelopes, pair


def project_endpoint_packets(driver, side):
    """Only for packets produced locally by the exact-pinned ledger worker.

    Opinions, objections and work links are not part of evidence_material.
    Keep every question and every revision/reopening. Never accept these
    display-only fields from supplied JSONL files or binding snapshots.
    """
    projected, ids = [], []
    for packet in side["packets"]:
        links = packet.get("links", [])
        if not isinstance(links, list):
            raise driver.ReplayError("non_public_binding_input")
        for link in links:
            if not isinstance(link, dict) or not isinstance(link.get("kind"), str):
                raise driver.ReplayError("non_public_binding_input")
            kind = link["kind"]
            if kind in {"revision", "reopened"}:
                continue
            fields = set(link)
            if not ((kind in {"opinion", "objection"} and
                     fields in ({"kind", "note", "source"}, {"kind", "note", "source", "pr"}) and
                     isinstance(link["note"], str) and type(link.get("pr", 1)) is int)
                    # build_review.evidence validates these ledger links against
                    # the local records. They never enter evidence_material.
                    or (kind in {"opinion", "self"} and fields == {"kind", "source", "ids"} and
                        isinstance(link["source"], str) and
                        re.fullmatch(r"(?:issues|pull|discussions)/[1-9]\d*(?:#[\w-]+)?", link["source"]) and
                        isinstance(link["ids"], list) and link["ids"] and
                        all(isinstance(x, str) and x for x in link["ids"]) and
                        len(set(link["ids"])) == len(link["ids"]))
                    or (kind == "work" and fields == {"kind", "source", "ids"} and
                        isinstance(link["ids"], list) and all(isinstance(x, str) for x in link["ids"]))):
                raise driver.ReplayError("non_public_binding_input")
            if not isinstance(link["source"], str):
                raise driver.ReplayError("non_public_binding_input")
        changes = driver.build_review.review_changes(packet)
        if len(changes) != len(links):
            ids.append(packet["id"])
            packet = dict(packet, links=changes)
        projected.append(packet)
    # Full public schema, material, original key, status and coverage are
    # checked by the caller before either endpoint is compiled.
    side["packets"] = projected
    side["projected_packet_ids"] = sorted(ids)


def validate_endpoint_packets(driver, side):
    """Check the entire public available inventory, including unaffected rows."""
    expected = {rid for rid, state in side["states"].items() if state["available"]}
    seen = set()
    for packet in side["packets"]:
        rid = packet["id"]  # Closed public schema was checked first.
        if rid not in expected or rid in seen:
            raise driver.ReplayError("invalid_distribution_packet")
        driver.validate_packet_material(packet, side["snapshot"]["questions"][rid], side["states"][rid])
        seen.add(rid)
    if seen != expected:
        raise driver.ReplayError("distribution_packet_coverage_mismatch")


def validate_execution(driver, execution, pair):
    """Portable structural/identity check; this is not remote source authentication."""
    if (not isinstance(execution, dict) or set(execution) !=
            {"format", "collector", "protocol", "runner_sha256", "python", "sides"}
            or execution["format"] != FORMAT or execution["collector"] != "review_bindings.collect"
            or not isinstance(execution["sides"], dict) or set(execution["sides"]) != {"before", "after"}):
        raise driver.ReplayError("invalid_binding_execution")
    protocol = execution["protocol"]
    if (not isinstance(protocol, dict) or set(protocol) != set(driver.PROTOCOL_FILES) | set(PROTOCOL_FILES)
            or any(not isinstance(value, str) or not driver.SHA256.fullmatch(value) for value in protocol.values())
            or not isinstance(execution["runner_sha256"], str)
            or not driver.SHA256.fullmatch(execution["runner_sha256"])):
        raise driver.ReplayError("invalid_binding_execution")
    python = execution["python"]
    if (not isinstance(python, dict) or set(python) != {"version", "implementation", "executable_sha256"}
            or not isinstance(python["version"], str) or not re.fullmatch(r"\d+\.\d+\.\d+", python["version"])
            or python["implementation"] not in {"cpython", "pypy"}
            or not isinstance(python["executable_sha256"], str)
            or not driver.SHA256.fullmatch(python["executable_sha256"])):
        raise driver.ReplayError("invalid_binding_execution")
    versions = set()
    for name, binding in zip(("before", "after"), pair):
        side = execution["sides"][name]
        if (not isinstance(side, dict) or set(side) != SIDE_FIELDS
                or not driver.full_sha(side["sha"]) or not driver.full_sha(side["tree"])
                or side["sha"] != binding[0]["head"]
                or any(not isinstance(side[k], str) or not driver.SHA256.fullmatch(side[k])
                       for k in SIDE_FIELDS if k.endswith("_sha256"))
                or side["binding_sha256"] != driver.identity(binding)):
            raise driver.ReplayError("invalid_binding_execution")
        ids = side["projected_packet_ids"]
        if (not isinstance(ids, list) or not all(isinstance(i, str) and i in binding[0]["questions"] for i in ids)
                or ids != sorted(set(ids))):
            raise driver.ReplayError("invalid_binding_execution")
        if not isinstance(side["toolchain"], str) or not isinstance(side["lean_version"], str):
            raise driver.ReplayError("invalid_binding_execution")
        pin = re.fullmatch(r"leanprover/lean4:v(\d+\.\d+\.\d+)", side["toolchain"])
        actual = re.fullmatch(r"Lean \(version (\d+\.\d+\.\d+)\)", side["lean_version"])
        if pin is None or actual is None or pin[1] != actual[1]:
            raise driver.ReplayError("incompatible_running_lean_versions")
        versions.add((side["toolchain"], side["lean_version"], side["lean_version_sha256"]))
    if len(versions) != 1:
        raise driver.ReplayError("incompatible_running_lean_versions")


def result_fields(driver, execution, pair, public):
    import review_binding_followup as binding
    validate_execution(driver, execution, pair)
    # Keep the prerequisite's complete verdict, including unmatched changes and
    # non-removal queue exclusions. Empty queue never means complete coverage.
    manifest, packets = binding.replay(pair, public["context"]["packets"])
    if packets != public["packets"]:
        raise driver.ReplayError("binding_distribution_mismatch")
    status = {key: manifest[key] for key in ("status", "incomplete_reasons")}
    output = {key: public[key] for key in ("manifest", "packets", "per_question", "coverage", "counts", "removed")}
    artifact_key = binding.cache_identity(pair, public["comparison"], {
        "execution": execution, "distribution": public["context"], "output": output, "status": status})
    return dict(binding_evidence=MODE, execution_status="verified", binding_status=status,
                status=status["status"], reason=(status["incomplete_reasons"][0]
                if status["incomplete_reasons"] else "binding_compared"), artifact_key=artifact_key)


def run(driver, repo, before, after, inputs, output, timeout=1200):
    """No fallback, no endpoint patching, no shared compiled cache, no state writes."""
    output = Path(output)
    if output.exists() or output.is_symlink():
        raise driver.ReplayError("output_already_exists")
    started = time.monotonic()
    cost = dict(format=driver.FORMAT, lean_builds=0, binding_collections=0,
                declaration_reuses=0, phases=[])
    report = dict(format=driver.FORMAT, purpose="human_follow_up", status="incomplete",
                  reason="not_started", execution_status="NOT_RUN",
                  before=before if driver.full_sha(before) else None,
                  after=after if driver.full_sha(after) else None)

    def phase(name, action):
        begin = time.monotonic()
        try:
            return action()
        finally:
            cost["phases"].append(dict(name=name, seconds=round(time.monotonic() - begin, 6)))

    try:
        driver.require_execution_platform()
        if type(timeout) is not int or timeout <= 0:
            raise driver.ReplayError("positive_timeout_required")
        repo = Path(repo).resolve()
        planned = phase("preflight", lambda: driver.plan(repo, before, after))
        if planned["status"] != "ready":
            raise driver.ReplayError(planned["reason"])
        pins = phase("binding_preflight", lambda: preflight(driver, repo, planned))
        envelopes, pair = read_inputs(driver, inputs, (before, after))
        import review_bindings as codec  # Already verified by read_inputs after both preflights.
        with tempfile.TemporaryDirectory(prefix="cnlaw-binding-followup-") as temporary:
            temporary = Path(temporary)
            sides = []
            # BOTH protocols and BOTH supplied inputs were checked above.
            report["execution_status"] = "incomplete"
            for name, sha in (("before", before), ("after", after)):
                side = phase(name + "_prepare", lambda name=name, sha=sha:
                             driver.prepare_endpoint(repo, sha, temporary / name, timeout))
                sides.append(side)
                if driver.file_hashes(side["root"], pins["protocol"]) != pins["protocol"]:
                    raise driver.ReplayError("incompatible_binding_protocol")
                # The official collector marks a dirty checkout SHA with +local.
                # Do not relabel it as a clean Git export or change supplied keys.
                if side["derived"]["paths"]:
                    raise driver.ReplayError("binding_registry_requires_committed_endpoint")
                supplied = pair[len(sides) - 1][0]
                material = {**supplied, "declarations": None}
                if side["snapshot"] != material:
                    raise driver.ReplayError("binding_material_snapshot_mismatch")
            for side in sides:
                project_endpoint_packets(driver, side)
                validate_public_inputs(driver, pair, side["packets"])
                validate_endpoint_packets(driver, side)
            # Collection is independent even for equal commits. The original
            # run path retains its zero/one-build and pure-sync optimizations.
            evidence_sides = {}
            for name, side, supplied in zip(("before", "after"), sides, pair):
                tracked_hash = driver.identity(driver.file_hashes(side["root"], driver.tracked(side["root"])))
                cost["lean_builds"] += 1  # Endpoints attempting the build/collection pipeline.
                cost["binding_collections"] += 1
                collected = phase(name + "_bindings", lambda side=side:
                                  driver.worker(side["root"], side["sha"], "bindings", timeout))
                actual = codec.decode(driver.canonical(collected["binding"]))
                validate_public_inputs(driver, (actual,), [])
                if actual[0]["head"] != side["sha"]:
                    raise driver.ReplayError("binding_collector_endpoint_mismatch")
                if actual[0]["declarations"] != supplied[0]["declarations"]:
                    raise driver.ReplayError("binding_graph_mismatch")
                if actual != supplied:
                    raise driver.ReplayError("binding_collector_input_mismatch")
                if (driver.identity(driver.file_hashes(side["root"], driver.tracked(side["root"]))) != tracked_hash
                        or driver.git(side["root"], "status", "--porcelain", "--untracked-files=all").strip()):
                    raise driver.ReplayError("binding_collection_changed_checkout")
                version = collected["lean_version"]
                actual_version = re.fullmatch(r"Lean \(version (\d+\.\d+\.\d+)(?:, [^\r\n]*)?\)", version)
                if actual_version is None:
                    raise driver.ReplayError("incompatible_running_lean_versions")
                evidence_sides[name] = dict(
                    sha=side["sha"], tree=side["tree"], toolchain=side["protocol"]["toolchain"],
                    lean_version="Lean (version " + actual_version[1] + ")",
                    lean_version_sha256=driver.digest(version.encode("utf-8")),
                    binding_sha256=driver.identity(supplied), projected_packet_ids=side["projected_packet_ids"],
                    source_sha256=side["inputs"]["source_sha256"],
                    effective_sha256=side["inputs"]["effective_sha256"],
                    compile_sha256=side["inputs"]["compile_sha256"],
                    derived_sha256=side["derived"]["digest"], registry_sha256=side["derived"]["root_sha256"])
            execution = dict(format=FORMAT, collector="review_bindings.collect", **pins, sides=evidence_sides)
            validate_execution(driver, execution, pair)
            # Reuse the supplied offline entry and its serialization/recompute
            # contract; frozen input copies prevent caller-side TOCTOU changes.
            frozen = [temporary / (name + "-input.json") for name in ("before", "after")]
            for path, envelope in zip(frozen, envelopes):
                driver.write_json(path, envelope)
            states = temporary / "states.json"
            driver.write_json(states, {name: side["states"] for name, side in zip(("before", "after"), sides)})
            packets = temporary / "packets.jsonl"
            packets.write_text("".join(driver.canonical(p) + "\n" for p in sides[1]["packets"]),
                               encoding="utf-8", newline="\n")
            cost["wall_seconds"] = round(time.monotonic() - started, 6)
            output.parent.mkdir(parents=True, exist_ok=True)
            return driver.replay_public_bindings(*frozen, states, packets, output, execution=execution, cost=cost)
    except (RuntimeError, OSError, ValueError, TypeError, KeyError, AttributeError) as exc:
        # Never publish caller filenames, exception payloads, collected material
        # or binding input digests before public-contract validation succeeds.
        error = exc.details if isinstance(exc, driver.ReplayError) else {"code": "invalid_or_unavailable_binding_input"}
        report.update(reason=error["code"], error=error)
    cost["wall_seconds"] = round(time.monotonic() - started, 6)
    output.parent.mkdir(parents=True, exist_ok=True)
    output.mkdir()
    driver.write_json(output / "report.json", report)
    driver.write_json(output / "cost.json", cost)
    (output / "summary.md").write_text(driver.summary(report), encoding="utf-8", newline="\n")
    driver.write_json(output / "checksums.json", {p.name: driver.digest(p.read_bytes())
                                                for p in sorted(output.iterdir())})
    return report
