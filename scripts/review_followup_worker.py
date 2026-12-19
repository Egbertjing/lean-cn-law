#!/usr/bin/env python3
"""Read one isolated checkout using that checkout's own review protocol.

This process writes only its explicitly requested, new JSON output. The
controller owns checkout isolation, temporary registry synchronization, privacy
screening and publication. Collect output is an internal transfer, not a public
artifact: existing public review metadata may contain attribution fields.
"""
from __future__ import annotations

import argparse
import importlib
import json
from pathlib import Path
import re
import subprocess
import sys


FULL_SHA = re.compile(r"[0-9a-f]{40}")
STABLE_TOOLCHAIN = re.compile(r"leanprover/lean4:v(\d+\.\d+\.\d+)")


def endpoint_modules(root: Path):
    """Import the endpoint implementation, never the controller's copies."""
    scripts = root / "scripts"
    if not scripts.is_dir():
        raise ValueError("checkout has no scripts directory")
    sys.path.insert(0, str(scripts))
    names = ("build_review", "review_impact", "review_exchange", "review_declarations")
    modules = []
    for name in names:
        module = importlib.import_module(name)
        if Path(module.__file__).resolve() != (scripts / (name + ".py")).resolve():
            raise RuntimeError(f"{name} was not loaded from the endpoint checkout")
        modules.append(module)
    return tuple(modules)


def collect_endpoint(root: Path, sha: str):
    review, impact, exchange, _ = endpoint_modules(root)
    data = review.collect()
    snapshot = impact.decode(impact.encode(impact.snapshot(data, sha, lean=False)))
    states = {}
    for group in data["groups"]:
        for row in group:
            if "evidence" not in row:
                continue
            rid = row["id"]
            if rid in states:
                raise ValueError("duplicate review question identifier")
            states[rid] = {
                "status": row.get("status", "open"),
                "claimed": bool(row.get("claimed")),
                "available": review.available(row),
            }
    if states.keys() != snapshot["questions"].keys():
        raise ValueError("state coverage differs from the review snapshot")
    packets = [packet for packet in exchange.packets(data)
               if packet.get("id") in snapshot["questions"]]
    return {"snapshot": snapshot, "states": states, "packets": packets}


def runtime_version(root: Path) -> str:
    """Reject non-stable or mismatched toolchains before declaration extraction."""
    expected = (root / "lean-toolchain").read_text(encoding="utf-8").strip()
    match = STABLE_TOOLCHAIN.fullmatch(expected)
    if match is None:
        raise ValueError("expected a pinned stable leanprover/lean4:vX.Y.Z toolchain")
    verify = importlib.import_module("verify")
    proc = subprocess.run(
        verify.lean_cmd("lake env lean --version"), cwd=root,
        capture_output=True, text=True, encoding="utf-8", check=True,
    )
    version = proc.stdout.strip()
    actual = re.match(r"Lean \(version (\d+\.\d+\.\d+)(?=,|\))", version)
    if actual is None or actual.group(1) != match.group(1) or "\n" in version:
        raise ValueError("running Lean version does not match lean-toolchain")
    return version


def declarations_endpoint(root: Path, roots_file: Path):
    _, _, exchange, declarations = endpoint_modules(root)
    roots = json.loads(roots_file.read_text(encoding="utf-8"),
                       object_pairs_hook=exchange.unique_fields)
    if not isinstance(roots, list) or any(
        not isinstance(name, str) or not name.strip() for name in roots
    ):
        raise ValueError("roots must be a JSON list of non-empty declaration names")
    version = runtime_version(root)
    # The existing collector returns {} immediately for no roots; this does not
    # claim that a project build took place for an unlinked-only ledger.
    graph = declarations.collect(sorted(set(roots)))
    return {"declarations": graph, "lean_version": version}


def bindings_endpoint(root: Path, sha: str):
    """Internal opt-in mode; the controller pins both complete import closures.

    Use the official collector, not a reconstruction from supplied model names.
    Its full graph and binding rows must subsequently equal the supplied input.
    The collector's +local marker is never stripped or relabelled here.
    """
    endpoint_modules(root)
    codec = importlib.import_module("review_bindings")
    if Path(codec.__file__).resolve() != (root / "scripts/review_bindings.py").resolve():
        raise RuntimeError("binding collector was not loaded from the endpoint")
    version = runtime_version(root)
    snapshot, bindings = codec.collect()
    if snapshot["head"] != sha:
        raise ValueError("binding collector did not return the exact clean endpoint")
    return {"binding": json.loads(codec.encode(snapshot, bindings)), "lean_version": version}


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", required=True, type=Path)
    parser.add_argument("--sha", required=True)
    parser.add_argument("--mode", required=True, choices=("collect", "declarations", "bindings"))
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--roots", type=Path)
    args = parser.parse_args(argv)
    if FULL_SHA.fullmatch(args.sha) is None:
        parser.error("--sha requires a complete lowercase 40-character commit SHA")
    if (args.mode == "declarations") != (args.roots is not None):
        parser.error("--roots is required only in declarations mode")
    try:
        root = args.root.resolve(strict=True)
        result = (collect_endpoint(root, args.sha) if args.mode == "collect" else
                  bindings_endpoint(root, args.sha) if args.mode == "bindings" else
                  declarations_endpoint(root, args.roots))
        text = json.dumps(result, ensure_ascii=False, sort_keys=True,
                          separators=(",", ":"), allow_nan=False) + "\n"
        with args.output.open("x", encoding="utf-8", newline="\n") as output:
            output.write(text)
    except Exception as exc:
        parser.error(f"{type(exc).__name__}: {exc}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
