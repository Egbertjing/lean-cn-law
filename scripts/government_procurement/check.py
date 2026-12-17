"""Verify the procurement records, independent calculations and kernel replays."""
from collections import Counter
import csv
import json
from pathlib import Path
import re
import subprocess
import sys

import audit_replay
import replay_lean

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DATA = ROOT / "data/government_procurement"
EXAMPLES = ROOT / "CnLaw/Examples/GovernmentProcurement"
sys.path.insert(0, str(ROOT / "scripts"))
from sync_registry import discover_public_theorems_by_module


def require(condition, message):
    if not condition:
        raise ValueError(message)


def records(name):
    with (DATA / name).open(encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream))


def check_catalog(theorems):
    sources = {r["code"] for r in records("sources.csv")}
    core = {r["id"] for r in records("articles.csv")}
    require(len(core) == 255, "incomplete article index")
    for r in records("relations.csv"):
        require({r["from_id"], r["to_id"]} <= core, r)
    seen, names = set(), set()
    for row in records("coverage.csv"):
        key = row["id"]
        require(key not in seen and key.split("-")[0] in sources, key)
        seen.add(key)
        require(row["scope"] and row["gap"], key)
        if row["status"] == "context":
            require(not row["theorem"], key)
            if not row["definition"]:
                continue
        else:
            require(row["status"] in {"modeled", "partial"}, key)
            require(row["definition"] and row["theorem"], key)
        modules = row["module"].split("|")
        for module in modules:
            require((ROOT / (module.replace(".", "/") + ".lean")).is_file(), module)
        for t in filter(None, row["theorem"].split("|")):
            require(any(t in theorems.get(m, ()) for m in modules), f"{key} {t}")
        for name in row["definition"].split("|"):
            require(re.fullmatch(r"RuleGauge(?:\.[\w']+)+", name), name)
            names.add(name)
    require(core <= seen and len(seen) == 500, "incomplete provision mapping")
    # Only identifiers from the bounded grammar above are passed to Lean.
    lines = ["import CnLaw.Examples.GovernmentProcurement.RuleGauge"]
    lines.extend(f"#check {name}" for name in sorted(names))
    proc = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, text=True,
                          input="\n".join(lines) + "\n", stdout=subprocess.PIPE)
    if proc.returncode:
        raise ValueError("\n".join(s for s in proc.stdout.splitlines() if "error:" in s)[:1200])
    print(f"{len(core)} core articles, {len(seen)} rows, {len(names)} compiled declarations")


def check_cases(theorems):
    data = json.loads((DATA / "cases.json").read_text(encoding="utf-8"))
    names = [t.rsplit(".", 1)[-1] for m, ts in theorems.items()
             if m.startswith("CnLaw.Examples.GovernmentProcurement.Real.") for t in ts]
    ids, results = set(), Counter()
    for case in data["cases"]:
        label = case["编号"]
        require(label not in ids and case["文号"] and case["事实要点"], label)
        require(case["url"].startswith(("http://", "https://")), label)
        ids.add(label)
        for q in case["争点"]:
            verdict = q["判定"]
            require(verdict in data["判定取值"], label)
            require(verdict == "未覆盖" or q["Lean"], label)
            if verdict in ("不一致", "未覆盖"):
                require(q["原因"], label)
            for t in q["Lean"]:
                require(names.count(t) == 1, f"{label} {t}")
            results[verdict] += 1
    require(len(ids) == 36 and results == {"一致": 45, "一致（输入决定）": 12,
                                           "不一致": 9, "未覆盖": 14}, results)
    print(f"{len(ids)} cases, {sum(results.values())} issues, {dict(results)}")


def main():
    for script in ["verify.py", "low_price_review/verify.py"]:
        subprocess.run([sys.executable, "-B", str(HERE / script)], cwd=ROOT, check=True)
    scoring = json.loads(replay_lean.DATA.read_text(encoding="utf-8"))
    audit = audit_replay.samples()
    require(len(scoring) == 72 and len(audit) == 110, "missing replay")
    for renderer, rows in [(replay_lean, scoring), (audit_replay, audit)]:
        require(renderer.OUTPUT.read_text(encoding="utf-8") == renderer.render(rows),
                f"stale replay, regenerate with {renderer.__file__}")
    for p, expected in [(audit_replay.DEMO, audit_replay.example()),
                        (audit_replay.SECOND, audit_replay.own())]:
        require(json.loads(p.read_text(encoding="utf-8")) == expected, p)
    targets = ["CnLaw.Examples.GovernmentProcurement." + m for m in
               ("Replay", "AuditReplay", "Check")]
    targets.extend("CnLaw.Semantics.Economic.GovernmentProcurement." + m for m in
                   ("Agreement", "Readings"))
    subprocess.run(["lake", "build", *targets], cwd=ROOT, check=True)
    theorems = discover_public_theorems_by_module(ROOT)
    check_catalog(theorems)
    check_cases(theorems)


if __name__ == "__main__":
    main()
