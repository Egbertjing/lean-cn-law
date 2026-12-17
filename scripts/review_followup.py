#!/usr/bin/env python3
"""Read-only, advisory replay of an exact push interval using the #1832 protocol.

No event, claim, browser record, generated source, or remote repository is updated.
Only disposable clones are normalized. Public output is new-directory-only; raw
command logs and private checkout paths never enter the downloadable evidence.
"""
from __future__ import annotations

import argparse
from collections import deque
from copy import deepcopy
import hashlib
from io import BytesIO
import json
import os
from pathlib import Path, PurePosixPath
import posixpath
import re
import signal
import subprocess
import sys
import tempfile
import time

import build_review
import review_impact
import review_queue

ROOT = Path(__file__).resolve().parents[1]
FORMAT = "cnlaw.review-followup.v2"
PUBLIC_SNAPSHOT = "cnlaw.review-followup.comparison-witness.v1"
SHA = re.compile(r"[0-9a-f]{40}\Z")
SHA256 = re.compile(r"[0-9a-f]{64}\Z")
TOOLCHAIN = re.compile(r"leanprover/lean4:v[0-9]+\.[0-9]+\.[0-9]+")
COLLECTOR_FILES = (
    # build_review.collect() imports the event parser, ledger builder and
    # source lookup lazily. Their local imports also affect question identity
    # or availability. Pin code, not the per-endpoint data it reads.
    "scripts/review_ledger.py", "scripts/build_defect_ledger.py",
    "scripts/numeric_rule_trace.py", "scripts/national_batch_audit.py",
    "scripts/build_national_skeleton.py", "scripts/china_law_mirror.py",
    "scripts/norm_batch.py", "scripts/norm_sources.py", "scripts/build_skeleton.py",
    "scripts/dated_references.py", "scripts/parsers.py", "scripts/citation_index.py",
    "scripts/civil_sources.py", "scripts/civil_structure.py",
    "scripts/corpus_checksums.py", "scripts/court_sources.py",
    "scripts/pension_payment_schedule.py",
)
PROTOCOL_FILES = (
    "scripts/build_review.py", "scripts/review_impact.py",
    "scripts/review_queue.py", "scripts/review_exchange.py",
    "scripts/review_declarations.py", "CnLawNormVerify/ReviewDeclarations.lean",
    "scripts/verify.py", "scripts/verification/verify.py",
    # Pin the synchronizer and its local import closure, including the lazy
    # semantic_coverage import. Check Git blobs before executing either side.
    "scripts/sync_registry.py", "scripts/law_departments.py",
    "scripts/practice_portal.py",
    "scripts/topic_base.py", "scripts/semantic_coverage.py",
    "scripts/verification/__init__.py",
    *COLLECTOR_FILES,
)
RUNNER_FILES = (
    "scripts/review_followup.py", "scripts/review_followup_worker.py",
    "scripts/review_inbox.py", ".github/workflows/review-evidence-followup.yml",
)
BUILD_CONFIG = {"lean-toolchain", "lakefile.toml", "lakefile.lean", "lake-manifest.json"}
# Only this closed literal form in active code proves a tracked input. Unknown
# syntax takes the all-tracked/no-reuse path; examples are not dependencies.
LITERAL_INCLUDE = re.compile(r'\(\s*(include_str)\s+"([^"\\\r\n]*)"\s*\)')
RAW_STRING = re.compile(r'r(\#*)"')
CHAR_LITERAL = re.compile(r"'(?:[^'\\\r\n]|\\[^\r\n])'")
PERSONAL = frozenset({
    "choice", "reason", "preparation", "finished", "assessment", "reviewer",
    "note", "author", "assignee", "email", "login", "user", "username",
})
STATUSES = {"open", "confirmed", "independent", "adopted", "decision", "reopened"}
PUBLIC_FILES = frozenset({
    "before.json", "after.json", "distribution-inputs.json", "comparison.json",
    "bundle/manifest.json", "bundle/questions.jsonl", "report.json",
    "anonymous-hints.json", "summary.md", "cost.json",
})
BINDING_EVIDENCE_FILE = "binding-inputs.json"
BINDING_EXECUTION_FILE = "binding-execution.json"
OPTIONAL_PUBLIC_FILES = frozenset({"toolchain-setup-cost.json", BINDING_EVIDENCE_FILE,
                                   BINDING_EXECUTION_FILE})


def canonical(value):
    return build_review.canonical(value)


def digest(value):
    return hashlib.sha256(value).hexdigest()


def identity(value):
    return digest(canonical(value).encode("utf-8"))


def write_json(path, value):
    with Path(path).open("x", encoding="utf-8", newline="\n") as stream:
        stream.write(canonical(value) + "\n")


class ReplayError(RuntimeError):
    """Public errors contain a fixed code and optional log digest, never raw logs."""

    def __init__(self, code, *, returncode=None, log_sha256=None):
        super().__init__(code)
        self.details = {"code": code}
        if returncode is not None:
            self.details["returncode"] = returncode
        if log_sha256 is not None:
            self.details["log_sha256"] = log_sha256


def execution_supported():
    return (os.name == "posix" and callable(getattr(os, "killpg", None))
            and hasattr(signal, "SIGKILL"))


def require_execution_platform():
    if not execution_supported():
        raise ReplayError("unsupported_execution_platform")


def command(args, cwd, timeout=1200, *, stage="command", acceptable=(0,), input_bytes=None):
    require_execution_platform()  # Reject before creating any child process.
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONUTF8="1",
               GIT_TERMINAL_PROMPT="0", GIT_CONFIG_NOSYSTEM="1")
    # Do not inherit build paths that could join the two clean environments.
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LAKE_HOME", "LAKE_BUILD_DIR",
                "PYTHONPATH", "GIT_WORK_TREE", "GIT_DIR", "GIT_INDEX_FILE",
                "GIT_ALTERNATE_OBJECT_DIRECTORIES"):
        env.pop(key, None)
    proc = subprocess.Popen(args, cwd=cwd, env=env,
                            stdin=subprocess.PIPE if input_bytes is not None else None,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True)
    try:
        out, err = proc.communicate(input=input_bytes, timeout=timeout)
    except subprocess.TimeoutExpired:
        # Kill the whole Lake/shell process group, not only the Python parent.
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass  # The group may have exited between timeout and kill.
        out, err = proc.communicate()
        raise ReplayError(stage + "_timeout", log_sha256=digest(out + err)) from None
    if proc.returncode not in acceptable:
        raise ReplayError(stage + "_failed", returncode=proc.returncode,
                          log_sha256=digest(out + err))
    return out, proc.returncode


def git(repo, *args, timeout=120, input_bytes=None):
    return command(["git", "-c", "core.hooksPath=/dev/null", *args], repo,
                   timeout, stage="git", input_bytes=input_bytes)[0]


def full_sha(value):
    return isinstance(value, str) and bool(SHA.fullmatch(value)) and value != "0" * 40


def unrelated(path):
    """Narrow documentation/policy whitelist, not an extension-based filter.

    In particular reports/*.md and docs/review/{links,proof-scope} are inputs.
    Unknown paths, all Lean, generators, data, and build configuration are relevant.
    """
    return path in {
        "AGENTS.md", "GOVERNANCE.md", "CONTRIBUTING.md", "CONTRIBUTING_EN.md",
        "README.md", "README_EN.md", "LICENSE", "NOTICE",
        "docs/review/README.md", "docs/en/review/README.md",
        ".github/PULL_REQUEST_TEMPLATE.md",
    } or path.startswith((".agents/", ".github/ISSUE_TEMPLATE/"))


def file_hashes(root, paths):
    result = {}
    for name in paths:
        path = root / name
        if not path.is_file() or path.is_symlink():
            raise ReplayError("required_regular_file_missing")
        result[name] = digest(path.read_bytes())
    return result


def validate_states(snapshot, states):
    if not isinstance(states, dict) or states.keys() != snapshot["questions"].keys():
        raise ReplayError("invalid_state_coverage")
    for value in states.values():
        if (not isinstance(value, dict) or set(value) != {"status", "claimed", "available"}
                or not isinstance(value["status"], str) or value["status"] not in STATUSES
                or type(value["claimed"]) is not bool or type(value["available"]) is not bool):
            raise ReplayError("invalid_public_state")
        if value["available"] != build_review.available(value):
            raise ReplayError("state_protocol_mismatch")


def runner_identity():
    # A new comparator/projection must not reuse an artifact from the old driver.
    return identity(file_hashes(ROOT, (*RUNNER_FILES, *PROTOCOL_FILES)))


def input_code_view(text):
    """Mask examples without joining tokens; retain offsets for literal paths.

    Only comments, ordinary/raw strings and simple character literals are
    recognized. Interpolation, quotation or an unfinished region makes the
    remaining input opaque: build conservatively instead of guessing its syntax.
    """
    view, index, size = list(text), 0, len(text)

    def mask(start, end, token=False):
        view[start:end] = ["\n" if c == "\n" else " " for c in text[start:end]]
        if token:
            view[start] = "?"  # Never erase a non-comment argument as whitespace.

    def interpolation_prefix(index):
        previous = index - 1
        while previous >= 0 and view[previous].isspace():
            previous -= 1
        return previous >= 0 and view[previous] == "!"

    while index < size:
        start = index
        if text.startswith("--", index):
            end = text.find("\n", index)
            index = size if end < 0 else end
            mask(start, index)
        elif text.startswith("/-", index):
            depth, index = 1, index + 2
            while index < size and depth:
                if text.startswith("/-", index):
                    depth, index = depth + 1, index + 2
                elif text.startswith("-/", index):
                    depth, index = depth - 1, index + 2
                else:
                    index += 1
            mask(start, index)
            if depth:
                return "".join(view), True
        elif (text[index] == "r" and (index == 0 or not (text[index - 1].isalnum()
              or text[index - 1] in "_'.")) and (raw := RAW_STRING.match(text, index))):
            end = text.find('"' + raw[1], raw.end())
            index = size if end < 0 else end + 1 + len(raw[1])
            mask(start, index, token=True)
            if end < 0:
                return "".join(view), True
        elif text[index] == "'" and (char := CHAR_LITERAL.match(text, index)):
            index = char.end()
            mask(start, index, token=True)
        elif text[index] in "`«" or (text[index] == '"' and interpolation_prefix(index)):
            mask(start, size, token=True)
            return "".join(view), True
        elif text[index] == '"':
            index += 1
            while index < size and text[index] != '"':
                index += 2 if text[index] == "\\" else 1
            if index >= size:
                mask(start, size, token=True)
                return "".join(view), True
            # Keep quote delimiters, but hide any include_str example inside.
            mask(start + 1, index)
            index += 1
        else:
            index += 1
    return "".join(view), False


def external_inputs(sources, paths):
    """Account for include_str even in modules awaiting root registration."""
    paths = set(paths)
    included, opaque, excluded = set(), set(), {}
    for name, text in sources.items():
        # This standalone verifier is not executed by #1832's collector. Retain
        # its own bytes in the build fingerprint, but do not infer runtime reads
        # from its body unless another Lean source mentions its module.
        if name == "scripts/norm_verify_witnesses.lean" and not any(
            "norm_verify_witnesses" in body for path, body in sources.items() if path != name
        ):
            excluded[name] = "unreferenced_standalone_verification_script"
            continue
        if "include_str" not in text:
            continue
        code, uncertain = input_code_view(text)
        occurrences = {m.start() for m in re.finditer("include_str", code)}
        literals = [m for m in LITERAL_INCLUDE.finditer(code)
                    if not any(c in text[m.start(2):m.end(2)] for c in ("\\", "\r", "\n"))]
        if uncertain or occurrences != {m.start(1) for m in literals}:
            opaque.add(name)
        for match in literals:
            relative = text[match.start(2):match.end(2)]
            target = posixpath.normpath(posixpath.join(posixpath.dirname(name), relative))
            if (relative.startswith("/") or target.startswith("../") or target not in paths):
                raise ReplayError("external_input_not_tracked")
            included.add(target)
    # A programmable Lake configuration can itself read arbitrary input. Do not
    # try to infer its dependency contract from a few source patterns.
    if "lakefile.lean" in paths:
        opaque.add("lakefile.lean")
    return dict(scope="all_tracked" if opaque else "lean_config_and_literal_includes",
                literal_files=sorted(included), opaque_sources=sorted(opaque),
                reuse_allowed=not opaque, excluded_read_sources=excluded)


def preflight_blobs(repo, sha):
    """Read the fixed protocol inputs in one Git process per endpoint."""
    paths = (*PROTOCOL_FILES, "lean-toolchain", "lake-manifest.json")
    # The second copy of each path is echoed as %(rest) to check response order.
    requests = "".join(f"{sha}:{path} {path}\n" for path in paths).encode("utf-8")
    stream = BytesIO(git(repo, "cat-file", "--batch=%(objecttype) %(objectsize) %(rest)",
                         input_bytes=requests))
    blobs = {}
    for path in paths:
        header = re.fullmatch(rb"blob ([0-9]{1,18}) (.+)\n", stream.readline())
        if not header or header[2] != path.encode("utf-8"):
            # Missing objects are reported in-band even when Git exits zero.
            raise ReplayError("git_failed")
        size = int(header[1])
        blobs[path] = stream.read(size)
        if len(blobs[path]) != size or stream.read(1) != b"\n":
            raise ReplayError("git_failed")
    if stream.read(1):
        raise ReplayError("git_failed")
    return blobs


def preflight(repo, before, after):
    """Read Git blobs only; reject BOTH endpoints before running either's code."""
    sides = {}
    for name, sha in (("before", before), ("after", after)):
        blobs = preflight_blobs(repo, sha)
        protocol = {p: digest(blobs[p]) for p in PROTOCOL_FILES}
        toolchain = blobs["lean-toolchain"].decode("utf-8").strip()
        if not TOOLCHAIN.fullmatch(toolchain):
            raise ReplayError("unsupported_toolchain")
        manifest = json.loads(blobs["lake-manifest.json"])
        if not isinstance(manifest, dict) or manifest.get("packages") != []:
            raise ReplayError("external_packages_not_supported")
        sides[name] = dict(files=protocol, digest=identity(protocol), toolchain=toolchain)
    expected = file_hashes(ROOT, PROTOCOL_FILES)
    if any(s["files"] != expected for s in sides.values()):
        raise ReplayError("incompatible_protocol")
    if sides["before"]["toolchain"] != sides["after"]["toolchain"]:
        raise ReplayError("incompatible_toolchain")
    return sides


def tree_external_inputs(repo, sha):
    paths = [p.decode("utf-8") for p in git(repo, "ls-tree", "-r", "--name-only", "-z", sha).split(b"\0") if p]
    matches, _ = command(["git", "grep", "-l", "-z", "-F", "-e", "include_str",
                          "-e", "norm_verify_witnesses", sha, "--", "*.lean"],
                         repo, stage="input_scan", acceptable=(0, 1))
    names = [p.decode("utf-8").removeprefix(sha + ":") for p in matches.split(b"\0") if p]
    return external_inputs({p: git(repo, "show", sha + ":" + p).decode("utf-8") for p in names}, paths)


def plan(repo, before, after):
    """Resolve exact endpoint objects; never substitute a parent or moving ref."""
    result = dict(format=FORMAT, status="incomplete", reason="invalid_interval",
                  before=before if full_sha(before) else None,
                  after=after if full_sha(after) else None, needs_lean=False)
    try:
        require_execution_platform()
        result["runner_sha256"] = runner_identity()
        result["artifact_key"] = identity({key: result[key] for key in
                                          ("before", "after", "runner_sha256")})[:32]
        if not full_sha(before) or not full_sha(after):
            raise ReplayError("full_nonzero_commit_shas_required")
        for side, sha in (("before", before), ("after", after)):
            try:
                obj = git(repo, "cat-file", "-t", sha).decode().strip()
            except ReplayError:
                raise ReplayError(side + "_commit_missing") from None
            if obj != "commit":
                raise ReplayError(side + "_not_a_commit")
        if git(repo, "rev-parse", "--is-shallow-repository").strip() != b"false":
            raise ReplayError("shallow_history")
        result["preflight"] = preflight(repo, before, after)
        result["external_inputs"] = {name: tree_external_inputs(repo, sha)
                                     for name, sha in (("before", before), ("after", after))}
        paths = git(repo, "diff", "--no-renames", "--name-only", "-z", before, after)
        result["changed_paths"] = sorted(p.decode("utf-8") for p in paths.split(b"\0") if p)
        inputs = result["external_inputs"].values()
        opaque = any(not value["reuse_allowed"] for value in inputs)
        literal_files = {p for value in inputs for p in value["literal_files"]}
        result["relevant_paths"] = [p for p in result["changed_paths"]
                                    if opaque or not unrelated(p) or p in literal_files]
        _, ancestry = command(["git", "merge-base", "--is-ancestor", before, after],
                              repo, 120, stage="ancestry", acceptable=(0, 1))
        result["fast_forward"] = ancestry == 0
        result["commits"] = git(repo, "rev-list", "--reverse", "--topo-order",
                                before + ".." + after).decode().splitlines()
        result["scope"] = "exact_endpoint_trees"
        result["status"] = "ready"
        result["reason"] = ("opaque_external_inputs" if opaque else "relevant_interval"
                            if result["relevant_paths"] else "unrelated_paths_hint")
        result["needs_lean"] = opaque or bool(result["relevant_paths"])
    except (ReplayError, OSError, UnicodeError, ValueError, TypeError) as exc:
        result["reason"] = exc.details["code"] if isinstance(exc, ReplayError) else "plan_io_failed"
        result["error"] = exc.details if isinstance(exc, ReplayError) else {"code": "plan_io_failed"}
        result.setdefault("artifact_key", identity({"before": result["before"],
                                                   "after": result["after"]})[:32])
    return result


def interval_from_event(event_name, event):
    if not isinstance(event, dict):
        raise ReplayError("invalid_event_object")
    if event_name == "push" and event.get("ref") == "refs/heads/main":
        return event.get("before"), event.get("after")
    if event_name == "workflow_dispatch":
        inputs = event.get("inputs", {})
        if isinstance(inputs, dict):
            return inputs.get("before"), inputs.get("after")
    raise ReplayError("unsupported_event")


def worker(root, sha, mode, timeout, roots=None):
    """Subprocess boundary: each endpoint imports its own unmodified protocol."""
    with tempfile.TemporaryDirectory(prefix="review-worker-") as temporary:
        output = Path(temporary) / "result.json"
        args = [sys.executable, "-I", "-B", str(ROOT / "scripts/review_followup_worker.py"),
                "--root", str(root), "--sha", sha, "--mode", mode,
                "--output", str(output)]
        if roots is not None:
            roots_path = Path(temporary) / "roots.json"
            write_json(roots_path, roots)
            args += ["--roots", str(roots_path)]
        command(args, root, timeout, stage=mode)
        try:
            return json.loads(output.read_text(encoding="utf-8"),
                              object_pairs_hook=review_impact.unique_fields)
        except (OSError, ValueError, TypeError) as exc:
            raise ReplayError(mode + "_invalid_json") from exc


def tracked(root):
    rows = git(root, "ls-files", "--stage", "-z").split(b"\0")
    paths = []
    for row in rows:
        if not row:
            continue
        meta, name = row.split(b"\t", 1)
        mode = meta.split()[0]
        if mode not in (b"100644", b"100755"):
            # Symlinks and submodules need a new reproducibility policy.
            raise ReplayError("unsupported_tree_entry")
        paths.append(name.decode("utf-8"))
    return sorted(paths)


def prepare_endpoint(repo, sha, destination, timeout):
    # No worktree metadata, hard-linked objects, .lake cache, or files are shared.
    command(["git", "-c", "core.hooksPath=/dev/null", "clone", "--quiet",
             "--no-hardlinks", "--no-checkout", "--", str(repo),
             str(destination)], repo, timeout, stage="clone")
    alternates = destination / git(destination, "rev-parse", "--git-path",
                                   "objects/info/alternates").decode().strip()
    if alternates.exists():
        raise ReplayError("shared_git_object_store")
    # A force-push's before object may exist only in the source object database
    # or FETCH_HEAD, outside advertised refs. Fetch that exact object locally.
    _, present = command(["git", "cat-file", "-e", sha + "^{commit}"], destination,
                         timeout, stage="object_lookup", acceptable=(0, 1, 128))
    if present:
        git(destination, "fetch", "--quiet", "--no-tags", "--", str(repo), sha, timeout=timeout)
    git(destination, "checkout", "--quiet", "--detach", sha, timeout=timeout)
    if git(destination, "rev-parse", "HEAD").decode().strip() != sha:
        raise ReplayError("checkout_sha_mismatch")
    if git(destination, "status", "--porcelain", "--untracked-files=all").strip():
        raise ReplayError("checkout_not_clean")
    if (destination / ".lake").exists():
        raise ReplayError("checkout_has_build_artifacts")
    paths = tracked(destination)
    raw_hashes = file_hashes(destination, paths)
    protocol = file_hashes(destination, PROTOCOL_FILES)
    toolchain = (destination / "lean-toolchain").read_text(encoding="utf-8").strip()
    if not TOOLCHAIN.fullmatch(toolchain):
        raise ReplayError("unsupported_toolchain")
    manifest = json.loads((destination / "lake-manifest.json").read_text(encoding="utf-8"))
    if not isinstance(manifest, dict) or manifest.get("packages") != []:
        raise ReplayError("external_packages_not_supported")
    old_root = digest((destination / "CnLaw.lean").read_bytes())
    command([sys.executable, "-B", "scripts/sync_registry.py", "--sync-imports"],
            destination, timeout, stage="registry_sync")
    dirty = git(destination, "diff", "--name-only", "-z").split(b"\0")
    changed = sorted(name.decode() for name in dirty if name)
    if set(changed) - {"CnLaw.lean"} or git(destination, "ls-files", "--others", "--exclude-standard").strip():
        raise ReplayError("unexpected_derived_file")
    derived_root = digest((destination / "CnLaw.lean").read_bytes())
    effective = file_hashes(destination, [p for p in paths if not unrelated(p)])
    external = external_inputs({p: (destination / p).read_text(encoding="utf-8")
                                for p in paths if p.endswith(".lean")}, paths)
    compile_paths = [p for p in paths if (external["scope"] == "all_tracked"
                     or p.endswith(".lean") or p in BUILD_CONFIG or p in external["literal_files"])]
    # A quoted component (e.g. «CnLaw».AxiomAudit) is the same Lean module.
    # Any AxiomAudit component outside the two standalone audit files, including
    # Lake configuration, prevents omission of either. Audit headers can name
    # themselves without making an otherwise standalone pair reachable.
    omitted = {}
    audits = {"CnLaw/AxiomAudit.lean", "CnLawNational/AxiomAudit.lean"}
    audit_reference = any("AxiomAudit" in (destination / p).read_text(encoding="utf-8")
                          for p in paths if p not in audits and (p.endswith(".lean") or p in BUILD_CONFIG))
    for audit in sorted(audits):
        if (external["reuse_allowed"] and audit not in external["literal_files"]
                and audit in compile_paths and not audit_reference):
            compile_paths.remove(audit)
            omitted[audit] = "unreferenced_standalone_audit_commands"
    compile_hashes = file_hashes(destination, compile_paths)
    public = worker(destination, sha, "collect", timeout)
    snap = review_impact.decode(review_impact.encode(public["snapshot"]))
    if snap["head"] != sha or snap["declarations"] is not None:
        raise ReplayError("invalid_material_snapshot")
    states = public["states"]
    validate_states(snap, states)
    if (not isinstance(public["packets"], list)
            or any(not isinstance(p, dict) or not isinstance(p.get("id"), str)
                   for p in public["packets"])):
        raise ReplayError("invalid_state_coverage")
    return dict(root=destination, sha=sha,
                tree=git(destination, "rev-parse", "HEAD^{tree}").decode().strip(), clean=True,
                protocol=dict(files=protocol, digest=identity(protocol), toolchain=toolchain),
                derived=dict(paths=changed, original_root_sha256=old_root,
                             root_sha256=derived_root,
                             digest=digest(git(destination, "diff", "--binary", "--", "CnLaw.lean"))),
                inputs=dict(source_sha256=identity(raw_hashes), effective_sha256=identity(effective),
                            compile_sha256=identity(compile_hashes), compile=compile_hashes,
                            omitted_build_files=omitted, external=external),
                snapshot=snap, states=states, packets=public["packets"])


def personal_metadata(value):
    if isinstance(value, dict):
        return bool(PERSONAL.intersection(value)) or any(personal_metadata(v) for v in value.values())
    return isinstance(value, list) and any(personal_metadata(v) for v in value)


def side_paths(graph, roots, changed):
    """One actual shortest path per root to a changed declaration on this side."""
    found = []
    if graph is None:
        return found
    for root in sorted(roots):
        if root not in graph:
            continue
        todo, seen = deque([[root]]), {root}
        while todo:
            path = todo.popleft()
            if path[-1] in changed:
                found.append(path)
                break
            for name in sorted(graph[path[-1]]["deps"]):
                if name not in seen:
                    seen.add(name)
                    todo.append([*path, name])
    return found


def state_reason(state):
    if state is None:
        return "removed"
    if state["status"] in {"confirmed", "independent", "adopted", "decision"}:
        return "already_reviewed"
    if state["claimed"] and state["status"] != "reopened":
        return "claimed"
    return None


def project_snapshot(snapshot):
    """Keep every question; commit to private history without exporting its text.

    These are explicitly comparison-only witnesses, not original exchange
    material. The producer checks the complete #1832 result against the private
    originals; no computed key for a projected material is ever published.
    """
    projected, withheld = deepcopy(snapshot), {}
    for rid, material in projected["questions"].items():
        indices = []
        for index, change in enumerate(material["changes"]):
            if personal_metadata(change):
                indices.append(index)
                material["changes"][index] = dict(
                    kind=change["kind"], source="anonymous-comparison-witness",
                    original_change_sha256=identity(change))
        if personal_metadata(material):
            raise ReplayError("unsupported_private_material_projection")
        if indices:
            withheld[rid] = dict(changes=indices,
                                 original_material_sha256=identity(snapshot["questions"][rid]))
    return review_impact.decode(review_impact.encode(projected)), withheld


def validate_packet_material(packet, material, state):
    """Same original key/material/state contract before and after queue filtering."""
    if (packet.get("status", "open") != state["status"]
            or type(packet.get("claimed", False)) is not bool
            or packet.get("claimed", False) != state["claimed"]):
        raise ReplayError("distribution_state_mismatch")
    try:
        actual = build_review.evidence_material(packet)
    except (KeyError, TypeError, ValueError, AttributeError):
        raise ReplayError("invalid_distribution_packet") from None
    if actual != material or packet.get("key") != build_review.digest(canonical(material))[:24]:
        raise ReplayError("distribution_material_mismatch")


def validate_distribution_inputs(pair, context, projections, comparison):
    """Validate producer inputs too: the queue intentionally ignores extra rows.

    This verifies public consistency, not the authenticity of hidden originals
    or of a state read from Git. Keep original packet keys and material intact.
    """
    if (not isinstance(context, dict) or set(context) != {"states", "unsafe_packet_ids", "packets"}
            or not isinstance(context["states"], dict) or set(context["states"]) != {"before", "after"}
            or not isinstance(projections, dict) or set(projections) != {"before", "after"}):
        raise ReplayError("invalid_distribution_inputs")
    for name, snap in zip(("before", "after"), pair):
        validate_states(snap, context["states"][name])
        withheld = projections[name]
        if not isinstance(withheld, dict) or not withheld.keys() <= snap["questions"].keys():
            raise ReplayError("invalid_public_projection")
        for rid, material in snap["questions"].items():
            if personal_metadata(material):
                raise ReplayError("invalid_public_projection")
            indices = []
            for index, change in enumerate(material["changes"]):
                if change.get("source") == "anonymous-comparison-witness" or "original_change_sha256" in change:
                    if (set(change) != {"kind", "source", "original_change_sha256"}
                            or change["source"] != "anonymous-comparison-witness"
                            or not isinstance(change["original_change_sha256"], str)
                            or not SHA256.fullmatch(change["original_change_sha256"])):
                        raise ReplayError("invalid_public_projection")
                    indices.append(index)
            witness = withheld.get(rid)
            if not indices:
                if rid in withheld:
                    raise ReplayError("invalid_public_projection")
                continue
            if (not isinstance(witness, dict) or set(witness) != {"changes", "original_material_sha256"}
                    or not isinstance(witness["changes"], list)
                    or any(type(i) is not int for i in witness["changes"])
                    or witness["changes"] != indices
                    or not isinstance(witness["original_material_sha256"], str)
                    or not SHA256.fullmatch(witness["original_material_sha256"])):
                raise ReplayError("invalid_public_projection")
    after_states = context["states"]["after"]
    unsafe = context["unsafe_packet_ids"]
    if (not isinstance(unsafe, list) or any(not isinstance(rid, str) for rid in unsafe)
            or unsafe != sorted(set(unsafe))
            or any(rid not in after_states or not after_states[rid]["available"] for rid in unsafe)):
        raise ReplayError("invalid_distribution_inputs")
    expected = ((set(comparison["affected"]) &
                 {rid for rid, state in after_states.items() if state["available"]})
                - set(unsafe) - set(projections["after"]) - set(comparison["unresolved"]))
    packets = context["packets"]
    if not isinstance(packets, list):
        raise ReplayError("invalid_distribution_inputs")
    seen = set()
    for packet in packets:
        if (not isinstance(packet, dict) or not isinstance(packet.get("id"), str)
                or packet["id"] not in expected or packet["id"] in seen or personal_metadata(packet)):
            raise ReplayError("invalid_distribution_packet")
        rid = packet["id"]
        state = after_states[rid]
        validate_packet_material(packet, pair[1]["questions"][rid], state)
        seen.add(rid)
    if seen != expected:
        raise ReplayError("distribution_packet_coverage_mismatch")


def evidence_identity(pair, context, projections, public, *, binding_pair=None, execution=None):
    """Same commitment for production and offline recomputation; costs excluded."""
    payload = {
        "snapshots": pair, "manifest": public["manifest"], "packets": public["packets"],
        "per_question": public["per_question"], "projections": projections, "context": context,
    }
    if binding_pair is not None:
        payload["binding_inputs"] = binding_pair
    if execution is not None:
        payload["binding_execution"] = execution
    return identity(payload)


def _followup_comparison(pair, binding_pair):
    """Use matched, independently decoded binding evidence before filtering packets."""
    comparison = review_impact.compare(*pair)
    if binding_pair is None:
        return comparison
    import review_binding_followup
    return review_binding_followup.combine(
        comparison, review_binding_followup.compare_bindings(pair, binding_pair))


def public_analysis(pair, context, projections, *, binding_pair=None):
    """All inputs here are public; recompute uses this exact same composition."""
    if binding_pair is not None and any(projections.values()):
        raise ReplayError("binding_projection_not_supported")
    comparison = _followup_comparison(pair, binding_pair)
    validate_distribution_inputs(pair, context, projections, comparison)
    states = context["states"]
    unsafe_packets = set(context["unsafe_packet_ids"])
    unresolved = set(comparison["unresolved"])
    packets = context["packets"]
    manifest, questions = (review_queue.build_bundle(*pair, comparison, packets)
                           if binding_pair is None else
                           review_queue.build_bundle(*pair, None, packets, binding_pair=binding_pair))
    # build_bundle is unchanged. Its calculated keys for anonymous comparison
    # witnesses are NOT valid original question keys: remove those whole bases
    # and label the replacements, rather than passing them off as exportable.
    for name in ("before", "after"):
        for rid, witness in projections[name].items():
            entry = manifest["evidence"].get(rid)
            if entry is not None and entry[name] is not None:
                material = entry[name]["material"]
                entry[name] = dict(purpose="anonymous_comparison_only",
                                   comparison_material=material,
                                   original_material_sha256=witness["original_material_sha256"])
    exclusions = {row["id"]: row["reason"] for row in manifest["excluded"]}
    published = {p["id"] for p in questions}
    changed = set(comparison["declaration_changes"])
    details = {}
    hints = {}
    for rid in sorted(set(states["before"]) | set(states["after"])):
        old, new = (side["questions"].get(rid) for side in pair)
        state = states["after"].get(rid)
        eligibility_reason = state_reason(state)
        affected = rid in comparison["affected"]
        private_after = rid in unsafe_packets or rid in projections["after"]
        reason = eligibility_reason
        if private_after and reason is None:
            reason = "privacy_original_packet_not_distributable"
        elif rid in unresolved and reason is None:
            reason = "unresolved_root"
        elif rid in exclusions and reason is None:
            reason = exclusions[rid]
        if not affected:
            reason = ("unchanged_material_and_declarations" if comparison["compared_declarations"]
                      else "unchanged_inputs_not_recompiled")

        def coverage(side, material):
            if material is None:
                return "absent"
            roots = review_impact.roots(material)
            if not roots:
                return "unlinked"
            if side["declarations"] is None:
                return "uncompiled"
            return "unresolved" if roots - side["declarations"].keys() else "resolved"

        def original_digest(name, material):
            if material is None:
                return None
            return projections[name].get(rid, {}).get("original_material_sha256", identity(material))

        distribution = ("original_packet" if rid in published else "not_affected" if not affected
                        else "removed" if new is None else "anonymous_only" if private_after
                        else "excluded")
        details[rid] = dict(
            before_paths=side_paths(pair[0]["declarations"], review_impact.roots(old) if old else set(), changed),
            after_paths=side_paths(pair[1]["declarations"], review_impact.roots(new) if new else set(), changed),
            before_files=old["files"] if old else [], after_files=new["files"] if new else [],
            before_material_sha256=original_digest("before", old),
            after_material_sha256=original_digest("after", new),
            affected=affected, exclusion=reason,
            eligibility=dict(available=bool(state and state["available"]), reason=eligibility_reason),
            distribution=dict(status=distribution, reason=reason),
            before_coverage=coverage(pair[0], old), after_coverage=coverage(pair[1], new),
            before_state=states["before"].get(rid), after_state=state,
        )
        if affected and (private_after or rid in projections["before"]):
            hints[rid] = dict(id=rid, purpose="read_only_anonymous_hint", **details[rid],
                              impact=deepcopy(comparison["affected"][rid]),
                              packet_limitation=("original_protocol_requires_unchanged_personal_history"
                                                 if private_after else "historical_payload_withheld"))
    coverage = dict(manifest["coverage"],
                    privacy_projected={name: sorted(rows) for name, rows in projections.items()},
                    anonymous_only=sorted(rid for rid, row in details.items()
                                          if row["distribution"]["status"] == "anonymous_only"),
                    original_questions=[len(s["questions"]) for s in pair],
                    public_questions=[len(s["questions"]) for s in pair])
    counts = dict(affected=len(comparison["affected"]),
                  eligible_affected=sum(row["affected"] and row["eligibility"]["available"] for row in details.values()),
                  original_packets=len(questions), anonymous_only=len(coverage["anonymous_only"]))
    return dict(comparison=comparison, manifest=manifest, packets=questions,
                per_question=details, coverage=coverage, anonymous_hints=hints, counts=counts,
                removed=sorted(set(pair[0]["questions"]) - set(pair[1]["questions"])))


def public_result(before, after, *, binding_pair=None):
    original = [before["snapshot"], after["snapshot"]]
    pair, projections = [], {}
    for name, snap in zip(("before", "after"), original):
        projected, projections[name] = project_snapshot(snap)
        pair.append(projected)
    # Binding-aware offline callers only: never carry an original private
    # snapshot into the public composition. Production collection/recompute
    # do not opt in until they have an explicit public binding envelope.
    if binding_pair is not None and any(projections.values()):
        raise ReplayError("binding_projection_not_supported")
    raw_report = _followup_comparison(original, binding_pair)
    unsafe = {p["id"] for p in after["packets"] if personal_metadata(p)}
    blocked = unsafe | set(projections["after"]) | set(raw_report["unresolved"])
    context = dict(states={"before": before["states"], "after": after["states"]},
                   unsafe_packet_ids=sorted(unsafe),
                   packets=[p for p in after["packets"]
                            if p["id"] in raw_report["affected"] and p["id"] not in blocked])
    result = public_analysis(pair, context, projections, binding_pair=binding_pair)
    if result["comparison"] != raw_report:
        raise ReplayError("anonymous_projection_changed_comparison")
    result.update(pair=pair, projections=projections, context=context)
    return result


def summary(report):
    lines = ["# 证明依据复查建议（只读、非门禁）", "",
             f"状态：**{report['status']}**；原因：`{report['reason']}`。", "",
             f"before：`{report.get('before')}`", f"after：`{report.get('after')}`", "",
             "比较只提出人工复查建议，不改变认领、意见、进度或法律结论。"]
    if "compare" in report:
        cmp, coverage = report["compare"], report["coverage"]
        lines += ["", f"受影响主编号 {len(cmp['affected'])}；可用公开题包 {report['packet_count']}；"
                  f"移除 {len(report['removed'])}；未关联 {len(coverage['unlinked'])}；"
                  f"未解析 {len(coverage['unresolved'])}。",
                  f"受影响且状态可领 {report['counts']['eligible_affected']}；"
                  f"因原包隐私限制仅给匿名提示 {report['counts']['anonymous_only']}。", "",
                  "未关联、未解析、未执行声明比较和无变化分别记录。并集路径仅为影响线索；"
                  "per_question 的 before_paths / after_paths 才是对应端实际成立的路径。", "",
                  "匿名比较见证保留全部主编号和影响结果，但不公开历史署名及理由原文。"
                  "它不能作为原题包回导；核实隐藏材料摘要与原提交的对应关系须可信端点重放。", "",
                  "| 主编号 | 材料字段 / 并集路径 | 状态资格 | 分发 / 排除原因 |", "|---|---|---|---|"]
        for rid, row in cmp["affected"].items():
            # IDs/declaration names are data: HTML/Markdown metacharacters are quoted.
            safe = lambda value: str(value).replace("|", "&#124;").replace("<", "&lt;").replace("\n", " ")
            reasons = ", ".join(row["material"])
            paths = "; ".join(" → ".join(p) for p in row["paths"])
            if report.get("binding_evidence") == "verified_public_compiled_endpoints":
                binding_paths = [side + ": " + match["relation"] + " " + " → ".join(match["path"])
                                 for side in ("before", "after") for match in row.get("bindings", {}).get(side, [])]
                paths = "; ".join(filter(None, [paths, *binding_paths]))
            detail = report["per_question"][rid]
            eligible = "available" if detail["eligibility"]["available"] else detail["eligibility"]["reason"]
            reason = detail["exclusion"] or "原协议公开题包，仅供人工复查"
            lines.append(f"| {safe(rid)} | {safe(reasons + ('; ' if reasons and paths else '') + paths)} | {safe(eligible)} | {safe(reason)} |")
    else:
        lines += ["", "本次未完成比较；没有产出可据以宣称“未发现变化”的结果。"]
    if report["status"] == "skipped":
        lines += ["", "跳过依据是两端规范化输入、材料及状态一致；未运行 Lean，未声称根声明均可解析。"]
    if report.get("binding_evidence") == "supplied_public_compiled_endpoints":
        lines += ["", "本次仅重放外部提供的已编译双端公开证据，未运行 Lean 或核验证据署名。"]
    if report.get("binding_evidence") == "verified_public_compiled_endpoints":
        lines += ["", "本次显式启用了双端绑定执行：先核对固定 Git 端点与协议，再在独立检出中调用官方 collector，"
                  "核对两份输入的完整快照、声明图及绑定行后才合并影响。", "",
                  "绑定结论：`" + report["binding_status"]["status"] + "`；未完成原因：`"
                  + ", ".join(report["binding_status"]["incomplete_reasons"]) + "`。",
                  "binding-execution.json 与缓存身份可离线复算，但不是签名或独立来源认证。"
                  "法律版本、历史 Norm 及独立核验仍未由本入口确认。"]
    lines += ["", "JSON 与公开题包可下载。cost.json 单列本次耗时，不参与证据身份。",
              "完整重算应使用本报告的两个完整提交号与相同 runner / 协议 / 工具链；"
              "快照摘要仅检测传输损坏，不证明来源或署名。", ""]
    return "\n".join(lines)


def run_plan(repo, planned, output, timeout=1200):
    """Execute in fresh clones. Incomplete runs still produce an honest report."""
    output = Path(output)
    output.parent.mkdir(parents=True, exist_ok=True)
    output.mkdir()  # A retry must choose a new directory; never overwrite evidence.
    started = time.monotonic()
    cost = dict(format=FORMAT, phases=[], lean_builds=0, declaration_reuses=0)
    report = dict(format=FORMAT, purpose="human_follow_up", status="incomplete",
                  reason="not_started", before=planned.get("before"), after=planned.get("after"),
                  sides={}, coverage=dict(compared_declarations=False,
                                          uncompiled_sides=["before", "after"],
                                          unlinked={}, unresolved={}, privacy_projected={}))

    def provenance(side):
        return {k: v for k, v in side.items() if k not in {"root", "snapshot", "states", "packets"}}

    def phase(name, action):
        begin = time.monotonic()
        try:
            return action()
        finally:
            cost["phases"].append(dict(name=name, seconds=round(time.monotonic() - begin, 6)))

    try:
        require_execution_platform()
        repo = Path(repo).resolve()
        current = plan(repo, planned.get("before"), planned.get("after"))
        report["interval"] = current
        report["artifact_key"] = current["artifact_key"]
        if current["status"] != "ready":
            raise ReplayError(current["reason"])
        if planned.get("artifact_key") != current["artifact_key"]:
            raise ReplayError("plan_runner_or_interval_changed")
        with tempfile.TemporaryDirectory(prefix="cnlaw-followup-") as temporary:
            sides = []
            for name in ("before", "after"):
                sides.append(phase(name + "_prepare", lambda name=name: prepare_endpoint(
                    repo, current[name], Path(temporary) / name, timeout)))
                report["sides"][name] = provenance(sides[-1])
                for rid, material in sides[-1]["snapshot"]["questions"].items():
                    if not review_impact.roots(material):
                        report["coverage"]["unlinked"].setdefault(rid, []).append(name)
            expected = file_hashes(ROOT, PROTOCOL_FILES)
            if any(s["protocol"]["files"] != expected for s in sides):
                raise ReplayError("incompatible_protocol")
            if sides[0]["protocol"]["toolchain"] != sides[1]["protocol"]["toolchain"]:
                raise ReplayError("incompatible_toolchain")
            reusable = all(side["inputs"]["external"]["reuse_allowed"] for side in sides)
            same_inputs = (reusable and sides[0]["inputs"]["compile_sha256"]
                           == sides[1]["inputs"]["compile_sha256"])
            same_material = sides[0]["snapshot"]["questions"] == sides[1]["snapshot"]["questions"]
            same_states = sides[0]["states"] == sides[1]["states"]
            skip = same_inputs and same_material and same_states
            if not skip:
                roots = [sorted({r for q in side["snapshot"]["questions"].values()
                                 for r in review_impact.roots(q)}) for side in sides]
                same_build = same_inputs and roots[0] == roots[1]
                for index, name in enumerate(("before", "after")):
                    side = sides[index]
                    if index == 1 and same_build:
                        graph = deepcopy(sides[0]["snapshot"]["declarations"])
                        side["declaration_origin"] = dict(kind="identical_inputs", side="before",
                                                          input_sha256=side["inputs"]["compile_sha256"])
                        cost["declaration_reuses"] += 1
                        side["lean_version"] = sides[0].get("lean_version")
                    elif not roots[index]:
                        graph = {}
                        side["declaration_origin"] = dict(kind="no_roots")
                    else:
                        cost["lean_builds"] += 1
                        result = phase(name + "_declarations", lambda side=side, index=index:
                                       worker(side["root"], side["sha"], "declarations", timeout, roots[index]))
                        graph = result["declarations"]
                        if not isinstance(graph, dict):
                            raise ReplayError("invalid_declaration_graph")
                        side["lean_version"] = result["lean_version"]
                        side["declaration_origin"] = dict(kind="built_here")
                    side["snapshot"]["declarations"] = graph
                    side["snapshot"] = review_impact.decode(review_impact.encode(side["snapshot"]))
                    report["sides"][name] = provenance(side)
                    report["coverage"]["uncompiled_sides"].remove(name)
                versions = {s["lean_version"] for s in sides if s.get("lean_version")}
                if len(versions) > 1:
                    raise ReplayError("incompatible_running_lean_versions")
            for side in sides:
                # Build/extraction must not make any further tracked modifications.
                changed = git(side["root"], "diff", "--name-only", "-z").split(b"\0")
                if sorted(p.decode() for p in changed if p) != side["derived"]["paths"]:
                    raise ReplayError("build_changed_sources")
                if digest((side["root"] / "CnLaw.lean").read_bytes()) != side["derived"]["root_sha256"]:
                    raise ReplayError("build_changed_registry")
            public = public_result(*sides)
            report.update(compare=public["comparison"], per_question=public["per_question"],
                          coverage=public["coverage"], removed=public["removed"],
                          anonymous_hints=public["anonymous_hints"], counts=public["counts"],
                          packet_count=len(public["packets"]),
                          states={name: s["states"] for name, s in zip(("before", "after"), sides)},
                          sides={name: {k: v for k, v in s.items() if k not in
                                         {"root", "snapshot", "states", "packets"}}
                                 for name, s in zip(("before", "after"), sides)})
            if public["coverage"]["unresolved"]:
                report.update(status="incomplete", reason="unresolved_roots")
            elif skip:
                report.update(status="skipped", reason="identical_normalized_inputs")
            else:
                report.update(status="completed", reason="compared")
            for name, snap in zip(("before", "after"), public["pair"]):
                # The distinct outer format prevents accidental use as an
                # original snapshot/packet. Only the inner witness goes to #1832.
                write_json(output / (name + ".json"), dict(format=PUBLIC_SNAPSHOT,
                           purpose="comparison_only", evidence=json.loads(review_impact.encode(snap)),
                           withheld=public["projections"][name]))
            review_queue.write_bundle(output / "bundle", public["manifest"], public["packets"])
            write_json(output / "comparison.json", public["comparison"])
            # All data needed to re-run #1832 without Lean or the source checkout.
            write_json(output / "distribution-inputs.json", public["context"])
            write_json(output / "anonymous-hints.json", public["anonymous_hints"])
            report["evidence_sha256"] = evidence_identity(
                public["pair"], public["context"], public["projections"], public)
    except (RuntimeError, OSError, ValueError, TypeError, KeyError, AttributeError,
            subprocess.SubprocessError) as exc:
        error = exc.details if isinstance(exc, ReplayError) else {"code": "invalid_or_unavailable_input",
                                                                 "exception_type": type(exc).__name__}
        report.update(status="incomplete", reason=error["code"], error=error)
    cost["wall_seconds"] = round(time.monotonic() - started, 6)
    write_json(output / "report.json", report)
    write_json(output / "cost.json", cost)
    (output / "summary.md").write_text(summary(report), encoding="utf-8", newline="\n")
    checksums = {p.relative_to(output).as_posix(): digest(p.read_bytes())
                 for p in sorted(output.rglob("*")) if p.is_file()}
    write_json(output / "checksums.json", checksums)
    return report


def artifact_file(directory, name):
    """Use portable relative names and reject links in every path component."""
    relative = PurePosixPath(name)
    if (not name or relative.is_absolute() or relative.as_posix() != name
            or any(part in {".", ".."} for part in relative.parts)
            or any(char in name for char in ("\\", ":", "\0"))):
        raise ReplayError("invalid_checksum_path")
    path = directory
    for part in ("", *relative.parts):
        path = path / part
        if path.is_symlink() or getattr(path, "is_junction", lambda: False)():
            raise ReplayError("invalid_checksum_path")
    try:
        if not path.resolve(strict=True).is_relative_to(directory.resolve(strict=True)) or not path.is_file():
            raise ReplayError("invalid_checksum_path")
    except (OSError, RuntimeError):
        raise ReplayError("invalid_checksum_path") from None
    return path


def artifact_json(contents):
    def reject_constant(_value):
        raise ValueError("non-finite JSON number")

    try:
        return json.loads(contents.decode("utf-8"), object_pairs_hook=review_impact.unique_fields,
                          parse_constant=reject_constant)
    except (ValueError, UnicodeError):
        raise ReplayError("invalid_artifact_json") from None


def require_binding_prerequisites():
    # Keep normal plan/run independent of the optional binding queue.
    for module in ("review_binding_followup", "review_binding_impact", "review_bindings"):
        if not (ROOT / "scripts" / (module + ".py")).is_file():
            raise ReplayError("binding_prerequisites_missing")


def decode_public_binding_inputs(envelopes):
    """Only explicit public evidence, never endpoint scripting or private projections."""
    if not isinstance(envelopes, list) or len(envelopes) != 2 or personal_metadata(envelopes):
        raise ReplayError("invalid_public_binding_inputs")
    require_binding_prerequisites()
    import review_binding_followup
    return review_binding_followup.decode_pair([canonical(doc) for doc in envelopes])


def report_status(public, binding_pair=None):
    if public["coverage"]["unresolved"]:
        return "incomplete", "unresolved_roots"
    if binding_pair is not None and not public["coverage"]["bindings"]["coverage_complete"]:
        return "incomplete", "binding_coverage_incomplete"
    if public["comparison"]["uncompiled_sides"]:
        return "skipped", "identical_normalized_inputs"
    return "completed", "compared"


def replay_public_bindings(before, after, states_file, packets_file, output, *, execution=None, cost=None):
    """Offline entry for two already compiled public #1924 envelopes."""
    started = time.monotonic()
    envelopes = [artifact_json(Path(path).read_bytes()) for path in (before, after)]
    binding_pair = decode_public_binding_inputs(envelopes)
    states = artifact_json(Path(states_file).read_bytes())
    if not isinstance(states, dict) or set(states) != {"before", "after"}:
        raise ReplayError("invalid_distribution_inputs")
    packets = [artifact_json(line) for line in Path(packets_file).read_bytes().split(b"\n") if line.strip()]
    ids = set()
    for packet in packets:
        if (not isinstance(packet, dict) or not isinstance(packet.get("id"), str)
                or not packet["id"].strip() or packet["id"] in ids):
            raise ReplayError("invalid_distribution_packet")
        ids.add(packet["id"])
    import review_followup_live as live
    # Validate the whole supplied public inventory before impact selection, even
    # in offline mode. Unknown history sources/unused private rows are errors.
    live.validate_public_inputs(sys.modules[__name__], binding_pair, packets)
    sides = [dict(snapshot=snapshot, states=states[name], packets=packets if name == "after" else [])
             for name, (snapshot, _) in zip(("before", "after"), binding_pair)]
    public = public_result(*sides, binding_pair=binding_pair)
    status, reason = report_status(public, binding_pair)
    report = {key: public[key] for key in
              ("per_question", "coverage", "counts", "anonymous_hints", "removed")}
    report.update(format=FORMAT, purpose="human_follow_up", status=status, reason=reason,
                  before=public["pair"][0]["head"], after=public["pair"][1]["head"],
                  states=states, compare=public["comparison"], packet_count=len(public["packets"]),
                  binding_evidence="supplied_public_compiled_endpoints")
    if execution is not None:
        report.update(live.result_fields(sys.modules[__name__], execution, binding_pair, public))
    report["evidence_sha256"] = evidence_identity(
        public["pair"], public["context"], public["projections"], public,
        binding_pair=binding_pair, execution=execution)
    output = Path(output)
    output.mkdir()
    for name, snap in zip(("before", "after"), public["pair"]):
        write_json(output / (name + ".json"), dict(format=PUBLIC_SNAPSHOT, purpose="comparison_only",
                   evidence=json.loads(review_impact.encode(snap)), withheld=public["projections"][name]))
    review_queue.write_bundle(output / "bundle", public["manifest"], public["packets"])
    write_json(output / BINDING_EVIDENCE_FILE, envelopes)
    if execution is not None:
        write_json(output / BINDING_EXECUTION_FILE, execution)
    write_json(output / "comparison.json", public["comparison"])
    write_json(output / "distribution-inputs.json", public["context"])
    write_json(output / "anonymous-hints.json", public["anonymous_hints"])
    write_json(output / "report.json", report)
    if cost is None:
        cost = dict(format=FORMAT, lean_builds=0, declaration_reuses=0, phases=[])
    else:
        cost = deepcopy(cost)
        cost["wall_seconds"] += round(time.monotonic() - started, 6)
    write_json(output / "cost.json", cost)
    (output / "summary.md").write_text(summary(report), encoding="utf-8", newline="\n")
    checksums = {path.relative_to(output).as_posix(): digest(path.read_bytes())
                 for path in sorted(output.rglob("*")) if path.is_file()}
    write_json(output / "checksums.json", checksums)
    return report


def validate_skip_inputs(report, pair):
    """Check the recorded zero-build decision without consulting either Git tree."""
    interval, sides = report.get("interval"), report.get("sides")
    if (not isinstance(interval, dict) or interval.get("status") != "ready"
            or not isinstance(sides, dict) or set(sides) != {"before", "after"}):
        raise ReplayError("invalid_skip_evidence")
    preflight_sides = interval.get("preflight")
    if (not isinstance(preflight_sides, dict) or set(preflight_sides) != {"before", "after"}
            or preflight_sides["before"] != preflight_sides["after"]):
        raise ReplayError("invalid_skip_evidence")
    for name, snapshot in zip(("before", "after"), pair):
        side = sides[name]
        if (not isinstance(side, dict) or not full_sha(snapshot["head"])
                or interval.get(name) != snapshot["head"] or side.get("sha") != snapshot["head"]):
            raise ReplayError("invalid_skip_evidence")
        inputs, derived, protocol = side.get("inputs"), side.get("derived"), side.get("protocol")
        if not all(isinstance(record, dict) for record in (inputs, derived, protocol)):
            raise ReplayError("invalid_skip_evidence")
        files, external = inputs.get("compile"), inputs.get("external")
        if (not isinstance(files, dict)
                or not {"CnLaw.lean", "lean-toolchain", "lake-manifest.json"} <= files.keys()
                or any(not path or not isinstance(value, str) or not SHA256.fullmatch(value)
                       for path, value in files.items())
                or inputs.get("compile_sha256") != identity(files)
                or files["CnLaw.lean"] != derived.get("root_sha256")):
            raise ReplayError("invalid_skip_evidence")
        # Even identical inventories cannot drop pinned Lean sources or
        # contradict the copy compiled after registry synchronization.
        pinned = protocol.get("files")
        toolchain = protocol.get("toolchain")
        if (protocol != preflight_sides[name] or not isinstance(pinned, dict)
                or set(pinned) != set(PROTOCOL_FILES)
                or any(not isinstance(value, str) or not SHA256.fullmatch(value) for value in pinned.values())
                or not isinstance(toolchain, str) or not TOOLCHAIN.fullmatch(toolchain)
                or protocol.get("digest") != identity(pinned)
                or any(path not in files or files[path] != pinned.get(path)
                       for path in PROTOCOL_FILES if path.endswith(".lean"))):
            raise ReplayError("invalid_skip_evidence")
        # A programmable Lake file always forces the no-reuse path.
        if ("lakefile.lean" in files or not isinstance(external, dict)
                or external.get("reuse_allowed") is not True
                or external.get("scope") != "lean_config_and_literal_includes"
                or external.get("opaque_sources") != []
                or not isinstance(external.get("literal_files"), list)
                or any(not isinstance(path, str) or path not in files for path in external["literal_files"])):
            raise ReplayError("invalid_skip_evidence")
    if sides["before"]["inputs"]["compile"] != sides["after"]["inputs"]["compile"]:
        raise ReplayError("invalid_skip_evidence")


def recompute(directory, *, on_verified=None):
    """Reproduce the full comparison and anonymous hints, never hidden originals."""
    directory = Path(directory)
    sums = artifact_json(artifact_file(directory, "checksums.json").read_bytes())
    if (not isinstance(sums, dict) or not PUBLIC_FILES <= sums.keys()
            or not sums.keys() <= PUBLIC_FILES | OPTIONAL_PUBLIC_FILES
            or any(not isinstance(value, str) or not SHA256.fullmatch(value) for value in sums.values())):
        raise ReplayError("invalid_checksum_manifest")
    for name in OPTIONAL_PUBLIC_FILES:
        path = directory / name
        if (path.exists() or path.is_symlink()) and name not in sums:
            raise ReplayError("invalid_checksum_manifest")
    # Hash and parse the same bytes. Do not reopen an unchecked path later.
    contents = {name: artifact_file(directory, name).read_bytes() for name in sums}
    if any(digest(contents[name]) != expected for name, expected in sums.items()):
        raise ReplayError("artifact_checksum_mismatch")
    documents = {name: artifact_json(value) for name, value in contents.items() if name.endswith(".json")}
    pair, projections = [], {}
    for name in ("before", "after"):
        doc = documents[name + ".json"]
        if (not isinstance(doc, dict) or set(doc) != {"format", "purpose", "evidence", "withheld"}
                or doc["format"] != PUBLIC_SNAPSHOT or doc["purpose"] != "comparison_only"):
            raise ReplayError("invalid_public_witness")
        pair.append(review_impact.decode(canonical(doc["evidence"])))
        projections[name] = doc["withheld"]
    context = documents["distribution-inputs.json"]
    report = documents["report.json"]
    if not isinstance(report, dict):
        raise ReplayError("recomputed_evidence_mismatch")
    binding_pair = (decode_public_binding_inputs(documents[BINDING_EVIDENCE_FILE])
                    if BINDING_EVIDENCE_FILE in documents else None)
    if (binding_pair is not None) != ("binding_evidence" in report):
        raise ReplayError("binding_evidence_mode_mismatch")
    execution = documents.get(BINDING_EXECUTION_FILE)
    is_live = report.get("binding_evidence") == "verified_public_compiled_endpoints"
    if (BINDING_EXECUTION_FILE in documents) != is_live or (is_live and not isinstance(execution, dict)):
        raise ReplayError("binding_execution_mode_mismatch")
    if binding_pair is not None:
        import review_followup_live as live
        live.validate_public_inputs(sys.modules[__name__], binding_pair, context["packets"])
    public = public_analysis(pair, context, projections, binding_pair=binding_pair)
    public["context"] = context
    cmp, manifest, questions = public["comparison"], public["manifest"], public["packets"]
    actual_packets = [artifact_json(line) for line in contents["bundle/questions.jsonl"].split(b"\n") if line.strip()]
    if report.get("evidence_sha256") != evidence_identity(
            pair, context, projections, public, binding_pair=binding_pair, execution=execution):
        raise ReplayError("evidence_sha256_mismatch")
    if cmp["uncompiled_sides"] and (
            cmp["uncompiled_sides"] != ["before", "after"] or pair[0]["questions"] != pair[1]["questions"]
            or context["states"]["before"] != context["states"]["after"]):
        raise ReplayError("recomputed_evidence_mismatch")
    if cmp["uncompiled_sides"]:
        validate_skip_inputs(report, pair)
    status, reason = report_status(public, binding_pair)
    expected_report = {key: public[key] for key in
                       ("per_question", "coverage", "counts", "anonymous_hints", "removed")}
    expected_report.update(format=FORMAT, purpose="human_follow_up", status=status, reason=reason,
                           before=pair[0]["head"], after=pair[1]["head"], states=context["states"],
                           compare=cmp, packet_count=len(questions))
    if binding_pair is not None:
        expected_report["binding_evidence"] = "supplied_public_compiled_endpoints"
    if is_live:
        expected_report.update(live.result_fields(sys.modules[__name__], execution, binding_pair, public))
    # Canonical comparison distinguishes booleans from numeric counts as well.
    if any(canonical(actual) != canonical(expected) for actual, expected in (
            (documents["comparison.json"], cmp), (documents["bundle/manifest.json"], manifest),
            (actual_packets, questions), (documents["anonymous-hints.json"], public["anonymous_hints"]),
            ({key: report.get(key) for key in expected_report}, expected_report))):
        raise ReplayError("recomputed_evidence_mismatch")
    if contents["summary.md"] != summary(report).encode("utf-8"):
        raise ReplayError("recomputed_evidence_mismatch")
    # Pass only the recomputed objects, never reopen the downloaded bundle.
    if on_verified is not None:
        if status == "incomplete":
            raise ReplayError("incomplete_delivery")
        on_verified(manifest, questions)
    return cmp


def prepare_publication(output, setup, key, compare_outcome, *, on_verified=None):
    """Only a successful comparison with a verified final bundle can be reused."""
    report = artifact_json(artifact_file(output, "report.json").read_bytes())
    artifact_file(output, "summary.md")
    if not isinstance(report, dict) or report.get("status") not in {"completed", "skipped", "incomplete"}:
        raise ReplayError("invalid_publication_report")
    complete = report["status"] != "incomplete"
    if complete and (compare_outcome != "success" or not re.fullmatch(r"[0-9a-f]{32}", key)
                     or report.get("artifact_key") != key):
        raise ReplayError("unverified_publication")
    if setup.is_file():
        checksums = artifact_file(output, "checksums.json")
        entries = artifact_json(checksums.read_bytes())
        appendix = output / "toolchain-setup-cost.json"
        if not isinstance(entries, dict) or appendix.name in entries:
            raise ReplayError("invalid_checksum_manifest")
        data = setup.read_bytes()
        with appendix.open("xb") as stream:
            stream.write(data)
        entries[appendix.name] = digest(data)
        checksums.write_text(canonical(entries) + "\n", encoding="utf-8", newline="\n")
    if complete:
        recompute(output, on_verified=on_verified)
    return complete


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    planning = sub.add_parser("plan")
    planning.add_argument("--repo", type=Path, default=ROOT)
    planning.add_argument("--before")
    planning.add_argument("--after")
    planning.add_argument("--event-name", choices=("push", "workflow_dispatch"))
    planning.add_argument("--event-file", type=Path)
    planning.add_argument("--output", type=Path, required=True)
    running = sub.add_parser("run")
    running.add_argument("--repo", type=Path, default=ROOT)
    running.add_argument("--plan", type=Path, required=True)
    running.add_argument("--output", type=Path, required=True)
    running.add_argument("--timeout", type=int, default=1200)
    supplied = sub.add_parser("replay-bindings", help="offline replay of two public compiled snapshots")
    for arg in ("before", "after", "states", "packets", "output"):
        supplied.add_argument("--" + arg, type=Path, required=True)
    bound = sub.add_parser("run-bindings", help="opt-in verified collection of two fixed Git endpoints")
    bound.add_argument("--repo", type=Path, default=ROOT)
    for arg in ("before", "after"):
        bound.add_argument("--" + arg, required=True)
        bound.add_argument("--" + arg + "-bindings", type=Path, required=True)
    bound.add_argument("--output", type=Path, required=True)
    bound.add_argument("--timeout", type=int, default=1200)
    check = sub.add_parser("recompute")
    check.add_argument("directory", type=Path)
    args = parser.parse_args(argv)
    try:
        if args.command in {"plan", "run"}:
            require_execution_platform()
        if args.command == "plan":
            before, after = args.before, args.after
            event_error = None
            if args.event_name or args.event_file:
                if not args.event_name or not args.event_file or before is not None or after is not None:
                    raise ReplayError("choose_event_or_explicit_shas")
                try:
                    before, after = interval_from_event(args.event_name, json.loads(args.event_file.read_text(encoding="utf-8")))
                except (ReplayError, ValueError, OSError) as exc:
                    event_error = exc.details["code"] if isinstance(exc, ReplayError) else "invalid_event_json"
            result = plan(args.repo.resolve(), before, after)
            if event_error:
                result.update(status="incomplete", reason=event_error, needs_lean=False)
            write_json(args.output, result)
            print(canonical(result))
            return 0  # Planning failures are data, so the report step still runs.
        if args.command == "run":
            if args.timeout <= 0:
                raise ReplayError("positive_timeout_required")
            planned = json.loads(args.plan.read_text(encoding="utf-8"))
            result = run_plan(args.repo, planned, args.output, args.timeout)
            print(canonical({k: result[k] for k in ("status", "reason")}))
            return 2 if result["status"] == "incomplete" else 0
        if args.command == "replay-bindings":
            result = replay_public_bindings(args.before, args.after, args.states, args.packets, args.output)
            print(canonical({k: result[k] for k in ("status", "reason", "packet_count")}))
            return 2 if result["status"] == "incomplete" else 0
        if args.command == "run-bindings":
            require_binding_prerequisites()
            import review_followup_live as live
            result = live.run(sys.modules[__name__], args.repo, args.before, args.after,
                              (args.before_bindings, args.after_bindings), args.output, args.timeout)
            print(canonical({k: result[k] for k in ("status", "reason")}))
            return 2 if result["status"] == "incomplete" else 0
        result = recompute(args.directory)
        print(canonical(result))
        return 0
    except (ReplayError, OSError, ValueError, TypeError, KeyError) as exc:
        print(canonical({"status": "incomplete", "reason": exc.details["code"]
                         if isinstance(exc, ReplayError) else type(exc).__name__}), file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
