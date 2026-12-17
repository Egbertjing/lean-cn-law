#!/usr/bin/env python3
"""Optional, local compiled-binding evidence for review (Python 3.11+).

Run from the Linux/WSL repository root with ``-o ../before-bindings.json``.
Lake may build its usual artifacts. Evidence is created exclusively after
successful collection, without parsing or editing the legal sources.

decode(text) returns the existing, validated impact dict and binding rows.
Only binding/source sets are sorted, retaining duplicates; declarations must
be unique. Reading lists retain order and duplicates. Text is never trimmed
or Unicode-normalized. Supports are paired BEFORE sorting. A SHA256 detects
changes, not authenticity or independent Norm verification.

Article identity follows compiled Discovery JSON: nonnegative integers for
ordinary/inserted articles (0 is unnumbered body), or ASCII dotted strings such
as "91.03", retaining all digits. Body and dotted articles require suffix 0;
positive integer articles retain their nonnegative inserted suffix. No numeric
coercion or reconstruction of article identity is performed.

Rows are discriminated by kind. scope/value retain their existing fields and
readingDetail. edition_family preserves names [{law, edition, title}], while
historical_projection preserves sources [SourceText fields]. Neither auxiliary
entity is a LegalModel or gets a fabricated reading. Their arrays retain order
and duplicates: historical witness indices refer to the original sources list.
coverage(impact, rows) recomputes kind counts, entities without readingDetail and
unresolved exact declaration anchors; it does not infer question impact or Norm
verification. Existing model-only v1 files remain readable with unchanged fields.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

import build_norm_verify as nv
import build_review
import review_impact
from review_exchange import unique_fields


ROOT = Path(__file__).resolve().parents[1]
FORMAT = "review-bindings-v1"
PREFIX = "review-readings-v1:"
NOTICE = (
    "Review evidence only, not a legal conclusion. reading is a visible status; "
    "readingDetail is compiled interpretation data, not independent verification. "
    "Historical Norm state and independent Norm verification remain unverified. "
    "This export does not determine per-question impact: missing exact declaration "
    "links are not evidence of no impact and require review."
)
SOURCE_FIELDS = (
    "registration", "law", "title", "edition", "article", "suffix",
    "paragraph", "quotation",
)
BINDING_FIELDS = (
    "module", "declaration", "kind", *SOURCE_FIELDS, "reading", "models",
    "modelTypes", "supporting",
)
READING_FIELDS = (
    "methods", "conclusion", "scopeNote", "assumptions", "externalFacts", "supports",
)
MODEL_KINDS = ("scope", "value")
ENTITY_KINDS = (*MODEL_KINDS, "edition_family", "historical_projection")


def _object(value, fields, label, *, project=False):
    if not isinstance(value, dict) or not set(fields) <= value.keys():
        raise ValueError(f"{label}: missing fields or not an object")
    if not project and set(value) != set(fields):
        raise ValueError(f"{label}: unexpected fields")
    return {key: value[key] for key in fields}


def _text(value, label, *, nonempty=False):
    if not isinstance(value, str) or (nonempty and not value.strip()):
        raise ValueError(f"{label}: expected {'nonempty ' if nonempty else ''}string")
    return value


def _strings(value, label, *, ordered=False):
    if not isinstance(value, list) or any(not isinstance(x, str) for x in value):
        raise ValueError(f"{label}: expected string array")
    return list(value) if ordered else sorted(value)


def _source(value, *, project=False):
    result = _object(value, SOURCE_FIELDS, "source", project=project)
    if result["registration"] not in ("registered", "pending"):
        raise ValueError("source: invalid registration")
    for key in ("law", "edition", "paragraph", "quotation"):
        _text(result[key], key)
    # Registered sources may have an empty/null title; never invent one.
    if result["title"] is not None or result["registration"] != "registered":
        _text(result["title"], "title", nonempty=result["registration"] == "pending")
    article, suffix = result["article"], result["suffix"]
    if type(suffix) is not int or suffix < 0:
        raise ValueError("source: invalid suffix")
    dotted = isinstance(article, str) and re.fullmatch(r"[0-9]+\.[0-9]+", article) is not None
    if not ((type(article) is int and article >= 0) or dotted):
        raise ValueError("source: invalid article")
    if (article == 0 or dotted) and suffix != 0:
        raise ValueError("source: body or dotted article requires suffix 0")
    return result


def _detail(value, sources, *, compiled=False):
    result = _object(value, READING_FIELDS, "readingDetail")
    for key in ("methods", "assumptions", "externalFacts"):
        result[key] = _strings(result[key], key, ordered=True)
    for key in ("conclusion", "scopeNote"):
        _text(result[key], key)
    if not isinstance(result["supports"], list):
        raise ValueError("readingDetail.supports: expected array")
    if len(result["supports"]) != len(sources):
        raise ValueError("readingDetail.supports: source count mismatch")
    supports = []
    for index, item in enumerate(result["supports"]):
        fields = ("role", "scopeNote") if compiled else ("source", "role", "scopeNote")
        support = _object(item, fields, "readingDetail.supports item")
        _text(support["role"], "support role", nonempty=True)
        _text(support["scopeNote"], "support scopeNote")
        # Discovery order and compiled reading.supporting order are paired here.
        support["source"] = sources[index] if compiled else _source(support["source"])
        supports.append(support)
    if sorted(build_review.canonical(s["source"]) for s in supports) != sorted(
        build_review.canonical(s) for s in sources
    ):
        raise ValueError("readingDetail.supports: source multiset mismatch")
    result["supports"] = sorted(supports, key=build_review.canonical)
    return result


def _bindings(value, *, discovered=False):
    if not isinstance(value, list) or not value:
        raise ValueError("no compiled bindings discovered, or discovery did not return a list")
    result, seen = [], set()
    for row in value:
        item = _object(row, ("module", "declaration", "kind"), "entity", project=True)
        for key in ("module", "declaration"):
            _text(item[key], key, nonempty=True)
        if item["declaration"] in seen:
            raise ValueError(f"duplicate declaration: {item['declaration']}")
        seen.add(item["declaration"])
        if item["kind"] not in ENTITY_KINDS:
            raise ValueError("binding: invalid kind")
        if item["kind"] not in MODEL_KINDS:
            key = "names" if item["kind"] == "edition_family" else "sources"
            item = _object(row, ("module", "declaration", "kind", key), "entity")
            if not isinstance(item[key], list):
                raise ValueError(f"entity.{key}: expected array")
            entries = []
            for entry in item[key]:
                if key == "sources":
                    entries.append(_source(entry))
                else:
                    name = _object(entry, ("law", "edition", "title"), "edition name")
                    for field in name:
                        _text(name[field], f"edition name {field}")
                    entries.append(name)
            item[key] = entries
            result.append(item)
            continue
        fields = BINDING_FIELDS if discovered else (*BINDING_FIELDS, "readingDetail")
        item = _object(row, fields, "binding", project=discovered)
        if item["reading"] not in ("declared", "incomplete", "missing"):
            raise ValueError("binding: invalid reading status")
        item.update(_source(item, project=True))
        for key in ("models", "modelTypes"):
            item[key] = _strings(item[key], key)
        if not isinstance(item["supporting"], list):
            raise ValueError("binding.supporting: expected array")
        sources = [_source(s, project=discovered) for s in item["supporting"]]
        if discovered:
            item["supporting"] = sources  # Do not sort before reading extraction.
        else:
            item["readingDetail"] = _detail(item["readingDetail"], sources)
            item["supporting"] = sorted(sources, key=build_review.canonical)
        result.append(item)
    return sorted(result, key=lambda row: row["declaration"])


def _reject_constant(value):
    raise ValueError(f"non-JSON constant: {value}")


def _loads(text):
    return json.loads(text, object_pairs_hook=unique_fields, parse_constant=_reject_constant)


def _compiled_impact(impact):
    review_impact.validate(impact)
    if not isinstance(impact.get("declarations"), dict):
        raise ValueError("compiled impact declarations are required")
    return impact


def encode(impact, bindings):
    """Encode assembled evidence; the old impact codec remains authoritative."""
    payload = {
        "format": FORMAT, "notice": NOTICE,
        "impact": _compiled_impact(impact), "bindings": _bindings(bindings),
    }
    payload["sha256"] = build_review.digest(build_review.canonical(payload))
    return json.dumps(payload, ensure_ascii=False, sort_keys=True, indent=2, allow_nan=False) + "\n"


def decode(text):
    """Validate the evidence envelope and return (impact, binding rows)."""
    payload = _object(_loads(text), ("format", "notice", "impact", "bindings", "sha256"), "file")
    checksum = payload.pop("sha256")
    if payload["format"] != FORMAT or payload["notice"] != NOTICE:
        raise ValueError("unsupported binding format or missing evidence boundary")
    if not isinstance(checksum, str) or checksum != build_review.digest(build_review.canonical(payload)):
        raise ValueError("binding evidence checksum mismatch")
    return _compiled_impact(payload["impact"]), _bindings(payload["bindings"])


def _anchors(rows):
    return sorted({b["declaration"] for b in rows} |
                  {name for b in rows if b["kind"] in MODEL_KINDS for name in b["models"]})


def coverage(impact, rows):
    """Recompute evidence gaps for downstream reports, not a coverage verdict.

    names/sources are retained evidence, not LegalModel readings. An anchor's
    presence in the graph does not mean any question depends on that entity.
    """
    declarations = _compiled_impact(impact)["declarations"]
    rows = _bindings(rows)
    return {
        "kinds": {kind: sum(b["kind"] == kind for b in rows) for kind in ENTITY_KINDS},
        "without_reading_detail": [{"declaration": b["declaration"], "kind": b["kind"]}
                                   for b in rows if b["kind"] not in MODEL_KINDS],
        "unresolved_anchors": [name for name in _anchors(rows) if name not in declarations],
        "independent_norm": "unverified",
    }


def _run(arguments, *, input=None):
    completed = subprocess.run(
        arguments, cwd=ROOT, input=input, text=True, encoding="utf-8",
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True,
    )
    if completed.stderr:
        print(completed.stderr, file=sys.stderr, end="" if completed.stderr.endswith("\n") else "\n")
    return completed.stdout


def _git_state():
    head = _run(["git", "rev-parse", "HEAD"]).strip()
    if not head:
        raise ValueError("git returned an empty HEAD")
    return head, _run(["git", "status", "--porcelain"])


def _lean_name(name):
    checked = nv.lean_name(name)
    if not isinstance(checked, str) or not checked.strip():
        raise ValueError("lean_name did not return a validated Lean name")
    return checked


def _binding_term(name, module):
    """Only allow Lean's exact module-private encoding, never arbitrary terms."""
    if not name.startswith("_private."):
        return "_root_." + _lean_name(name)
    prefix = f"_private.{module}.0."
    if not name.startswith(prefix):
        raise ValueError("private declaration module mismatch")
    local = name[len(prefix):]
    _lean_name(local)
    return f"bindingPrivate% {json.dumps(module)} {json.dumps(local)}"


_PRIVATE_TERM = """
open Lean Elab Term
elab "bindingPrivate% " m:str n:str : term => do
  let fullName := mkPrivateNameCore m.getString.toName n.getString.toName
  unless (← getEnv).contains fullName do throwError "unknown private declaration"
  Lean.Meta.mkConstWithFreshMVarLevels fullName
"""


def _readings(bindings):
    """Read compiled values using only validated names, never law text."""
    module_tokens = {b["module"]: _lean_name(b["module"]) for b in bindings}
    tokens = {b["declaration"]: _binding_term(b["declaration"], b["module"]) for b in bindings}
    models = [b for b in bindings if b["kind"] in MODEL_KINDS]
    if not models:
        return list(bindings)
    declarations = [(b["declaration"], tokens[b["declaration"]]) for b in models]
    modules = sorted({module_tokens[b["module"]] for b in models})
    lines = ["import CnLawNormVerify.ReviewReadings", *(f"import {m}" for m in modules)]
    if any(name.startswith("_private.") for name, _ in declarations):
        lines.append(_PRIVATE_TERM)
    for name, token in declarations:
        lines.append(
            "#eval _root_.CnLawNormVerify.ReviewReadings.emit "
            f"{json.dumps(name, ensure_ascii=False)} ({token})"
        )
    diagnostic = _run(["lake", "build", "CnLawNormVerify.ReviewReadings"])
    if diagnostic:
        print(diagnostic, file=sys.stderr, end="" if diagnostic.endswith("\n") else "\n")
    output = _run(["lake", "env", "lean", "--stdin"], input="\n".join(lines) + "\n")
    expected = {b["declaration"]: b for b in models}
    details = {}
    for line in output.split("\n"):
        if not line.startswith(PREFIX):
            if line:
                print(line, file=sys.stderr)  # Diagnostics are not evidence records.
            continue
        record = _object(_loads(line[len(PREFIX):]), ("declaration", "readingDetail"), "Lean record")
        name = _text(record["declaration"], "Lean declaration")
        if name not in expected or name in details:
            raise ValueError(f"unexpected or duplicate Lean record: {name}")
        details[name] = _detail(record["readingDetail"], expected[name]["supporting"], compiled=True)
    if set(details) != set(expected):
        raise ValueError("compiled readings are incomplete")
    return [{**b, "readingDetail": details[b["declaration"]]} if b["kind"] in MODEL_KINDS else b
            for b in bindings]


def collect():
    """Collect from one checkout; refuse observed HEAD/status movement."""
    before = _git_state()
    head = before[0] + ("+local" if before[1] else "")
    registrations = _loads(nv.REGISTRATIONS.read_text(encoding="utf-8"))
    bindings = _bindings(nv.discover_bindings(registrations, all_models=True), discovered=True)
    bindings = _readings(bindings)
    impact = review_impact.snapshot(
        build_review.collect(), head, lean=True,
        modules=sorted({b["module"] for b in bindings}),
        anchors=_anchors(bindings),
    )
    if impact.get("head") != head or _git_state() != before:
        raise ValueError("checkout HEAD/status changed during collection, or snapshot HEAD disagrees")
    return impact, bindings


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-o", "--output", type=Path, required=True, help="new evidence JSON; never overwritten")
    args = parser.parse_args(argv)
    try:
        if args.output.exists() or args.output.is_symlink():
            raise FileExistsError(f"refusing to overwrite {args.output}")
        impact, bindings = collect()
        text = encode(impact, bindings)
        summary = coverage(impact, bindings)
        with args.output.open("x", encoding="utf-8", newline="\n") as stream:
            stream.write(text)
        print(f"Created {args.output}: {len(bindings)} entities; {impact['head']}")
        print("Entity kinds: " + json.dumps(summary["kinds"], sort_keys=True), file=sys.stderr)
        print(f"Without LegalModel readingDetail: {len(summary['without_reading_detail'])}; "
              f"unresolved declaration anchors: {len(summary['unresolved_anchors'])}", file=sys.stderr)
        print(NOTICE, file=sys.stderr)
    except (Exception, SystemExit) as exc:
        print(f"review_bindings: {exc}", file=sys.stderr)
        if isinstance(exc, subprocess.CalledProcessError):
            for diagnostic in (exc.stdout, exc.stderr):
                if diagnostic:
                    print(diagnostic, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
