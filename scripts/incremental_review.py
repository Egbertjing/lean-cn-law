#!/usr/bin/env python3
"""Replay synthetic T01 checks over pinned demo previews. Never import review opinions."""
from __future__ import annotations

import argparse
from collections import Counter
from contextlib import closing
from hashlib import sha256
import json
from pathlib import Path
import sqlite3
import subprocess
import sys

import build_review
import review_exchange
import review_points as t01
from replay_cache import cache, resolve


PREVIEW = "docs/review/formalization-preview.json"
PINS = {
    "A": ("37a0b0fc8474f34ba190597d4d515896e869300d",
          "5a14d86f1ad3f8b7fb607931fea5071cb7ad745a1ede2a27dbc8d9aba58669b1"),
    "B": ("05c888abf3743147b77de3fc362370a211982dee",
          "c24e450c06eb775ed27db62fdd573c820014b2abfaf94e34768ac17652a508b5"),
}


def digest(domain, value):
    return build_review.digest(build_review.canonical(["t01-replay/1", domain, value]))


def checker_key():
    sources = [Path(module.__file__) for module in (build_review, review_exchange, t01)]
    sources.append(Path(__file__))
    return digest("checker", [sys.version, {p.name: sha256(p.read_bytes()).hexdigest() for p in sources}])


def read_pin(label):
    commit, expected = PINS[label]
    raw = subprocess.check_output(["git", "cat-file", "blob", f"{commit}:{PREVIEW}"],
                                  cwd=Path(__file__).resolve().parents[1])
    if sha256(raw).hexdigest() != expected:
        raise ValueError(f"unexpected preview digest at {commit}")
    return t01.read_json(raw.decode("utf-8"))


def prepare(doc):
    """Recheck the complete binding and every anchor even on a warm cache."""
    if doc["schema"] != "formalization-preview/1" or not t01.has_text(doc["sourceRef"]):
        raise ValueError("unsupported preview or missing sourceRef")
    rows = [r for group in doc["groups"] for r in group["reviewQuestions"]]
    if not rows:
        raise ValueError("empty preview")
    groups = [[] for _ in build_review.GROUP_NAMES]
    groups[0] = [r["question"] for r in rows]
    data = dict(edition=doc["sourceRef"], groups=groups)
    jobs = {}
    for row in rows:
        manifest = row["manifest"]
        if manifest["demo"] is not True or manifest["id"] != row["question"]["id"]:
            raise ValueError("expected a matching demo question")
        packet = t01.current_question(data, manifest, True)
        keys = t01.point_keys(manifest, packet)
        if keys != row["pointKeys"]:
            raise ValueError("point keys disagree with validated manifest")
        inputs = digest("inputs", [packet, manifest])
        for pid, key in keys.items():
            identity = (manifest["id"], pid)
            jobs[identity] = (manifest, key, inputs)
    return data, jobs


def probe(data, manifest, pid, key):
    record = {k: manifest[k] for k in t01.BINDING_FIELDS}
    record.update(schema=t01.RECORD_SCHEMA, point_id=pid, point_key=key,
                  actor="probe", kind="model", model="synthetic", snapshot=None,
                  prompt_version="fixture", round=1, revision=1, assessment="unknown",
                  reason="version probe", sources=[])
    return t01.validate(data, manifest, [json.dumps(record)], allow_demo=True)


def replay(db, doc, blob, checker, previous, *, audit=False):
    """Commit a whole snapshot or none. Previous identities classify changes, never hits."""
    data, jobs = prepare(doc)
    current = {}
    counts = Counter()
    details = []
    with db:
        for identity, (manifest, key, inputs) in sorted(jobs.items()):
            qid, pid = identity
            task = digest("task", [checker, inputs, qid, pid, key])
            current[identity] = task
            origin, result, action = resolve(
                db, task, blob, lambda: build_review.canonical(probe(data, manifest, pid, key)))
            if audit:
                fresh = build_review.canonical(probe(data, manifest, pid, key))
                if result != fresh:
                    raise ValueError(f"full replay mismatch for {identity}")
            change = ("added" if identity not in previous else
                      "unchanged" if previous[identity] == task else "changed")
            counts[action] += 1
            counts[change] += 1
            details.append(dict(question=qid, point=pid, questionKey=manifest["key"],
                                pointKey=key, inputs=inputs, task=task, origin=origin,
                                change=change, action=action, result=digest("result", [task, result])))
    removed = sorted(previous.keys() - current.keys())
    summary = dict(points=len(current), removed=len(removed), audited=len(current) if audit else 0,
                   **{k: counts[k] for k in ("added", "changed", "unchanged", "run", "reuse")})
    return current, dict(summary=summary, sourceRef=data["edition"], previewSha256=blob,
                         checker=checker, tasks=details, removed=removed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("versions", nargs="+", choices=PINS, help="Local snapshots in replay order")
    parser.add_argument("--cache", default=":memory:", help="Trusted local SQLite path (default ephemeral)")
    parser.add_argument("--audit", action="store_true", help="Also compare every result to a fresh T01 run")
    parser.add_argument("--details", action="store_true", help="Include task receipts and removed IDs")
    args = parser.parse_args()
    previous = {}
    checker = checker_key()
    try:
        with closing(cache(args.cache)) as db:
            for label in args.versions:
                commit, blob = PINS[label]
                previous, report = replay(db, read_pin(label), blob, checker, previous, audit=args.audit)
                if not args.details:
                    del report["tasks"], report["removed"]
                print(json.dumps(dict(version=label, commit=commit, **report), sort_keys=True))
    except (OSError, subprocess.CalledProcessError, sqlite3.Error, KeyError, TypeError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
