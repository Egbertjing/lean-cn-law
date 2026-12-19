#!/usr/bin/env python3
"""Sample changed Lean modules after the core build. No review or merge decisions."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

import semantic_mutation_check as engine
from verification.check_semantics_conformance import changed_modules

ROOT = engine.ROOT
MODULE_LIMIT = 2
SAMPLE_SIZE = 6


def sample(rel: str, base: str) -> dict:
    # Follow the same single-file defaults as authors, including new operators.
    with tempfile.TemporaryDirectory() as tmp:
        output = Path(tmp) / "sample.json"
        subprocess.run([
            sys.executable, "scripts/semantic_mutation_check.py", "--file", rel,
            "--prefer-base", base,
            "--check-downstream", "--max-mutants-per-module", str(SAMPLE_SIZE),
            "--jobs", "2", "--timeout", "30", "--json-out", str(output),
        ], cwd=ROOT, check=True, stdout=subprocess.DEVNULL)
        result = json.loads(output.read_text(encoding="utf-8"))
    validate(rel, result)
    return result


def validate(rel: str, result: dict) -> None:
    plan = result["downstream_importers"]
    records = result["mutants"]
    errors = []
    if (result["module_rel"] != rel or result["baseline_ok"] is not True
            or not isinstance(plan, list) or result["baseline_downstream_checked"] != plan
            or not isinstance(result["downstream_unchecked_sources"], list)):
        raise ValueError("Incomplete mutation baseline")
    if len(records) != min(result["candidates_generated"], SAMPLE_SIZE):
        raise ValueError("Incomplete mutation sample")
    for record in records:
        if record["status"] not in engine.VALID_STATUSES:
            raise ValueError("Unknown mutation status")
        engine._validate_mutant_evidence(record, plan, rel, errors)
    if errors or result["summary"] != engine._summarize_records(records):
        raise ValueError("; ".join(errors) or "Mutation counts disagree")


def describe(result: dict) -> str:
    s = result["summary"]
    timeouts = sum(m["reason_category"] in {"timeout", "downstream_timeout"}
                   for m in result["mutants"])
    coverage = "无有效样本" if not s["valid_total"] else "抽样结果"
    return (
        f"{coverage}，候选 {result['candidates_generated']}，有效 {s['valid_total']}，"
        f"模块内检出 {s['killed_local']}，直接下游检出 {s['killed_downstream']}，"
        f"存活 {s['survived']}，无效 {s['invalid']}（含超时 {timeouts}），"
        f"未独立编译的来源 {len(result['downstream_unchecked_sources'])}"
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", required=True, help="Local base commit of the checked-out merge")
    args = parser.parse_args()
    base = subprocess.check_output(
        ["git", "rev-parse", "--verify", "--end-of-options", args.base + "^{commit}"],
        cwd=ROOT, text=True,
    ).strip()
    modules = changed_modules(base)
    if not modules:
        return 0
    print("### 语义变异抽样（仅供复核）", flush=True)
    print(f"变更模块 {len(modules)}，按路径最多抽取 {MODULE_LIMIT} 个。"
          "存活需核对可达输入和实际承诺。详情见步骤日志。", flush=True)
    incomplete = False
    for index, name in enumerate(modules, 1):
        rel = name.replace(".", "/") + ".lean"
        if index > MODULE_LIMIT:
            print(json.dumps({"not_sampled": rel}), file=sys.stderr)
            continue
        start = time.monotonic()
        try:
            result = sample(rel, base)
            print(json.dumps(result), file=sys.stderr, flush=True)
            note = describe(result)
        except (OSError, subprocess.CalledProcessError, KeyError, ValueError, TypeError) as exc:
            print(json.dumps({"module": rel, "error": str(exc)}), file=sys.stderr)
            note = "未核，基线、工具运行或结果校验失败"
            incomplete = True
        label = name if re.fullmatch(r"[\w.]+", name) else f"模块 {index}"
        print(f"- {label}（{time.monotonic() - start:.1f} 秒）{note}", flush=True)
    print(f"未抽取模块 {max(0, len(modules) - MODULE_LIMIT)}。", flush=True)
    return int(incomplete)


if __name__ == "__main__":
    sys.exit(main())
