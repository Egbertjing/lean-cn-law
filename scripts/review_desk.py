"""Open a verified review_queue bundle in the portable pilot, without publishing it."""
import argparse
import json
import tempfile
from pathlib import Path

import build_review
import review_exchange
import review_impact
import review_queue


def export_budget(packet):
    """Measure exchange framing once, with the documented tool label and longest choice."""
    answer = dict(id=packet["id"], key=packet["key"], assessment=max(packet["choices"],
                  key=lambda k: len(packet["choices"][k])), reason="x", sources=["y"])
    note = review_exchange.note(packet, answer, "离线重核及日期")
    # Reserve room for the default missing-source message even with no references.
    return dict(units=len(note["preparation"].encode("utf-16-le")) // 2 + 16,
                size=len(build_review.canonical(note).encode("utf-8")) + 64)


def select(data, before, after, bundle):
    """Keep local public rows only. Neither display strings nor URLs come from the drop."""
    manifest, packets = review_queue.build_bundle(
        before, after, None, review_exchange.packets(data))
    return checked_batch(data, manifest, packets, bundle)


def from_artifact(data, artifact, before, after, bundle):
    """Match the inbox to the verified publication, including anonymous exclusions."""
    import review_followup as driver

    if not all(driver.full_sha(x) for x in (before, after)):
        raise ValueError("specify both full event commits")
    # Freeze just the public files for recompute. Read back the verified bytes,
    # never a later version of the drop or an unwrapped anonymous witness.
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "bundle").mkdir()
        for name in driver.PUBLIC_FILES | driver.OPTIONAL_PUBLIC_FILES | {"checksums.json"}:
            src = artifact / name
            if name in driver.OPTIONAL_PUBLIC_FILES and not src.exists() and not src.is_symlink():
                continue
            (root / name).write_bytes(driver.artifact_file(artifact, name).read_bytes())
        report = driver.recompute(root)
        # recompute returns the comparison. The verified report also covers
        # incomplete bindings, including changes with no matching question.
        status = driver.artifact_json((root / "report.json").read_bytes())["status"]
        if (status == "incomplete" or (report["before"], report["after"]) != (before, after) or
                report["unresolved"] or report["uncompiled_sides"]):
            raise ValueError("wrong interval or incomplete evidence")
        manifest = driver.artifact_json((root / "bundle/manifest.json").read_bytes())
        packets = [driver.artifact_json(line) for line in
                   (root / "bundle/questions.jsonl").read_bytes().splitlines() if line.strip()]
    wanted = {row["id"] for row in packets}
    current = {row["id"]: row for row in review_exchange.packets(data) if row["id"] in wanted}
    if any(build_review.canonical(current.get(row["id"])) != build_review.canonical(row)
           for row in packets):
        raise ValueError("question changed or unavailable in this checkout")
    return checked_batch(data, manifest, packets, bundle)


def checked_batch(data, manifest, packets, bundle):
    with (bundle / "manifest.json").open(encoding="utf-8") as stream:
        received = json.load(stream, object_pairs_hook=review_exchange.unique_fields)
    if build_review.canonical(received) != build_review.canonical(manifest):
        raise ValueError("manifest differs from snapshots and current queue")
    if not packets:
        raise ValueError("no available questions; inspect coverage and exclusions")
    with (bundle / "questions.jsonl").open(encoding="utf-8") as stream:
        actual = review_exchange.indexed(stream, "questions")
    if list(map(build_review.canonical, actual.values())) != list(map(build_review.canonical, packets)):
        raise ValueError("batch differs from the current public questions or their order")

    context = {k: manifest[k] for k in ("comparison", "coverage", "excluded")}
    context["scope"] = build_review.digest(build_review.canonical(manifest))
    changes = {row["id"]: dict(material=row["material"], paths=row["paths"], bindings=row.get("bindings", {}))
               for row in manifest["queue"]}
    groups = [[row for row in group if row["id"] in changes] for group in data["groups"]]
    for packet in packets:
        changes[packet["id"]]["budget"] = export_budget(packet)
    selected = []
    for group in groups:
        for row in group:
            change = changes[row["id"]]
            basis = manifest["evidence"][row["id"]]
            old = basis["before"]
            if any(side and side.get("purpose") == "anonymous_comparison_only"
                   for side in (old, basis["after"])):
                raise ValueError("anonymous comparison is not an original question")
            change["oldKey"] = old["key"] if old else None
            change["added"] = sorted(set(basis["after"]["material"]["theorems"]) -
                                     (set(old["material"]["theorems"]) if old else set()))
            selected.append(row)
    context["changes"] = changes
    return dict(data, groups=groups, pilot=selected, followUp=context)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact", type=Path, help="complete publication; pass event SHAs instead of snapshots")
    parser.add_argument("before")
    parser.add_argument("after")
    for name in ("bundle", "destination"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    try:
        current = build_review.collect()
        if args.artifact:
            data = from_artifact(current, args.artifact, args.before, args.after, args.bundle)
        else:
            snapshots = [review_impact.decode(Path(p).read_text(encoding="utf-8"))
                         for p in (args.before, args.after)]
            data = select(current, *snapshots, args.bundle)
        args.destination.mkdir()
        for lang in ("zh", "en"):
            folder = args.destination / ("en" if lang == "en" else "")
            if lang == "en":
                folder.mkdir()
            for pilot in (False, True):
                page = build_review.render(build_review.ROOT, data, lang, pilot, portable=True)
                name = "pilot.html" if pilot else "review.html"
                (folder / name).write_text(page, encoding="utf-8", newline="\n")
        print(args.destination / "pilot.html")
    except (OSError, ValueError, TypeError, RuntimeError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
