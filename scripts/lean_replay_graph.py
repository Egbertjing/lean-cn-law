"""Lean import closures for the frozen TaskSpec replay, and offline path explanations."""
from __future__ import annotations

import argparse
from collections import deque
from pathlib import Path
import subprocess

import leanlawbench_tasks as spec
import semantic_agent_runtime as rt


def project(name):
    return name.startswith("CnLaw.")


def module(path):
    rt.require(path.startswith("CnLaw/") and path.endswith(".lean")
               and "." not in path[:-5], f"invalid module path {path}")
    return path[:-5].replace("/", ".")


def headers(paths, parsed):
    """Associate Lean's ordered --deps-json responses with exactly the submitted files."""
    entries = parsed["imports"]
    rt.require(isinstance(entries, list) and len(paths) == len(entries), "incomplete Lean dependency output")
    by_name = {}
    for path, entry in zip(paths, entries, strict=True):
        name = module(path)
        rt.require(name not in by_name, "ambiguous module path")
        by_name[name] = (path, entry)
    return by_name


def build(roots, files, read):
    """Hash reachable nodes once. Unresolved imports and cycles cannot produce a cache key."""
    nodes = {}
    visiting = set()

    def visit(name):
        if name in nodes:
            return nodes[name]["digest"]
        rt.require(name not in visiting, f"import cycle at {name}")
        rt.require(name in files, f"unresolved module {name}")
        visiting.add(name)
        path, entry = files[name]
        rt.require(entry["errors"] == [], f"Lean import parse failed for {name}")
        items = entry["result"]["imports"]
        rt.require(isinstance(items, list), f"invalid imports for {name}")
        imports = sorted({item["module"] for item in items})
        for child in imports:
            rt.require(project(child) or child.split(".")[0] in {"Init", "Lean", "Std"},
                       f"unsupported import {child} in {name}")
        children = {child: visit(child) for child in imports if project(child)}
        source = rt.digest(read(path))
        digest = spec.digest(["lean-imports/1", name, source, imports, children])
        nodes[name] = dict(source=source, imports=imports, digest=digest)
        visiting.remove(name)
        return digest

    for name in roots.values():
        visit(name)
    return dict(roots=roots, nodes=nodes)


def snapshot(tasks):
    paths = subprocess.check_output(["git", "ls-files", "-z", "--", "CnLaw/*.lean"],
                                    cwd=spec.ROOT).decode().split("\0")[:-1]
    rt.require(paths and all("\n" not in p and "\r" not in p for p in paths), "invalid Lean paths")
    raw = subprocess.check_output(["lake", "env", "lean", "--deps-json", "--stdin"],
                                  input=("\n".join(paths) + "\n").encode(), cwd=spec.ROOT, timeout=90)
    files = headers(paths, rt.decode(raw))
    roots = {key: module(task["target"]["module"]) for key, task in tasks.items()}
    graph = build(roots, files, lambda p: (spec.ROOT / p).read_text(encoding="utf-8"))
    direct = {child for root in roots.values() for child in graph["nodes"][root]["imports"]
              if project(child)}
    if direct:
        subprocess.run(["lake", "--rehash", "build", *sorted(direct)], cwd=spec.ROOT,
                       check=True, stdout=subprocess.PIPE, timeout=300)
    return graph


def checkers(environment, graph):
    """The entire graph is evidence. Only the task's own root enters its checker key."""
    common = spec.digest(environment)
    return {key: spec.digest([common, graph["nodes"][root]["digest"]])
            for key, root in graph["roots"].items()}


def paths_to_changes(graph, root, changed):
    queue = deque([[root]])
    paths = {}
    seen = {root}
    while queue:
        path = queue.popleft()
        if path[-1] in changed:
            paths[path[-1]] = path
        for child in graph["nodes"][path[-1]]["imports"]:
            if project(child) and child not in seen:
                seen.add(child)
                queue.append([*path, child])
    return paths


def explain(before, after):
    """Compare trusted local reports. This never authorizes cache reuse."""
    left, right = before["graph"], after["graph"]
    rt.require(left["roots"] == right["roots"], "different task roots")
    a, b = left["nodes"], right["nodes"]
    changed = {n for n in a.keys() | b.keys()
               if n not in a or n not in b or a[n]["source"] != b[n]["source"]
               or a[n]["imports"] != b[n]["imports"]}
    impacted, unchanged = {}, []
    for key, root in left["roots"].items():
        old = paths_to_changes(left, root, changed)
        new = paths_to_changes(right, root, changed)
        rt.require(bool(old or new) == (a[root]["digest"] != b[root]["digest"]),
                   "inconsistent dependency report")
        if old or new:
            impacted[key] = dict(before=old, after=new)
        else:
            unchanged.append(key)
    global_change = before["environment"] != after["environment"]
    return dict(environment_changed=global_change, changed_modules=sorted(changed),
                impacted=impacted, unchanged_roots=sorted(unchanged),
                invalidated=sorted(left["roots"] if global_change else impacted))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    args = parser.parse_args()
    print(rt.encode(explain(rt.decode(args.before.read_bytes()), rt.decode(args.after.read_bytes()))))
