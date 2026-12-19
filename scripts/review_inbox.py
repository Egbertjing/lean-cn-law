"""Receive a trusted follow-up artifact into a local workbench, without assigning anyone."""
import argparse
from pathlib import Path
import re
import sys
import tempfile

import review_followup as driver
import review_queue
import review_exchange


# Public fields shared by ledger questions and approved review cards.
# Future fields need a publication decision.
FIELDS = frozenset("""id key title headline dep edition evidence aliases other quote example summary objection
    date high line number proof issue url theorems related support supportFile links status claimed
    kind overlap choices group question_url""".split())


def public_card(packet):
    return (packet.keys() <= FIELDS
            and packet["group"] in driver.build_review.GROUP_NAMES
            and packet["choices"] == review_exchange.SINGLE
            and packet["question_url"] == "https://lean-cn-law.com/review.html#" + packet["id"]
            and packet["evidence"].keys() <= {"files", "sources", "theorems", "extra"}
            and all(row.keys() <= {"id", "support", "supportFile"}
                    for row in packet["evidence"].get("extra", []))
            and all(row.keys() <= FIELDS for row in packet["other"])
            and all(row.keys() <= {"kind", "source", "ids", "edition", "pr"}
                    and re.fullmatch(r"(?:issues|pull|discussions)/[1-9]\d*(?:#[\w-]+)?", row["source"])
                    for row in packet.get("links", [])))


def task_index(manifest, packets):
    """Index the verified queue by interval and question, independent of run/attempt."""
    comparison = manifest["comparison"]
    before, after = comparison["before"], comparison["after"]
    if not all(driver.full_sha(x) for x in (before, after)):
        raise ValueError("invalid interval")
    queue = manifest["queue"]
    if driver.personal_metadata(packets) or len(queue) != len(packets):
        raise ValueError("invalid public packet set")
    tasks = {}
    for row, packet in zip(queue, packets, strict=True):
        rid = row["id"]
        if (rid in tasks or rid != packet["id"] or row["key"] != packet["key"]
                or not public_card(packet) or not driver.build_review.available(packet)
                or driver.build_review.question_key(packet) != row["key"]):
            raise ValueError("invalid task")
        tasks[rid] = dict(task=driver.identity([before, after, rid]), key=row["key"],
                          edition=packet["edition"], group=packet["group"])
    return dict(target="review_exchange", source="bundle/questions.jsonl",
                before=before, after=after, tasks=tasks)


def receive(root, manifest, packets):
    """Install an already verified queue. One immutable directory per interval."""
    index = task_index(manifest, packets)
    if not packets:
        return "empty"
    root = Path(root)
    root.mkdir(parents=True, exist_ok=True)
    target = root / (index["before"] + "-" + index["after"])
    with tempfile.TemporaryDirectory(dir=root) as temp:
        stage = Path(temp) / "ready"
        stage.mkdir()
        driver.write_json(stage / "inbox.json", index)
        review_queue.write_bundle(stage / "bundle", manifest, packets)
        if not target.exists() and not target.is_symlink():
            try:
                stage.rename(target)
                return "received"
            except OSError:
                if not target.exists():
                    raise
        for name in ("inbox.json", "bundle/manifest.json", "bundle/questions.jsonl"):
            if driver.artifact_file(target, name).read_bytes() != (stage / name).read_bytes():
                raise ValueError("conflicting interval")
    return "duplicate"


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifact", type=Path)
    parser.add_argument("--before", required=True)
    parser.add_argument("--after", required=True)
    parser.add_argument("--inbox", required=True, type=Path)
    args = parser.parse_args(argv)
    try:
        # The index is a routing hint, never a substitute for the replay evidence.
        index = driver.artifact_json(driver.artifact_file(args.artifact, "inbox.json").read_bytes())
        verified = []
        comparison = driver.recompute(args.artifact, on_verified=lambda m, q: verified.append((m, q)))
        manifest, packets = verified[0]
        if (comparison["before"] != args.before or comparison["after"] != args.after
                or comparison["unresolved"] or comparison["uncompiled_sides"] or not packets
                or driver.canonical(task_index(manifest, packets)) != driver.canonical(index)):
            raise ValueError("unverified inbox")
        result = receive(args.inbox, manifest, packets)
    except (OSError, RuntimeError, ValueError, TypeError, KeyError, AttributeError):
        print("Rejected: check public evidence, interval and local inbox.", file=sys.stderr)
        return 2
    print(driver.canonical(dict(status=result, tasks=len(packets) if result == "received" else 0)))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
