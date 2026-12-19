"""Reconstruct a pinned research snapshot and run its own checks outside the checkout."""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[2]


def safe_path(root, name):
    path = (root / name).resolve()
    if not path.is_relative_to(root):
        raise ValueError(name)
    return path


def restore(version, out, fetch_missing):
    for name, (source, digest, tail, crlf) in version["files"].items():
        data = safe_path(ROOT, source).read_bytes().rstrip(b"\n")
        newline = b"\r\n" if crlf else b"\n"
        data = data.replace(b"\n", newline) + newline * (tail // len(newline))
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(source)
        safe_path(out, name).write_bytes(data)
    for name, oid in version["blobs"].items():
        if not re.fullmatch("[0-9a-f]{40}", oid):
            raise ValueError(name)
        dest = safe_path(out, name)
        dest.parent.mkdir(parents=True, exist_ok=True)
        blob = subprocess.run(
            ["git", "cat-file", "blob", oid], cwd=REPO, capture_output=True,
            env={**os.environ, "GIT_NO_LAZY_FETCH": "1"},
        )
        if blob.returncode and fetch_missing:
            endpoint = "repos/lean-cn-law/lean-cn-law/git/blobs/" + oid
            data = base64.b64decode(json.loads(subprocess.check_output(["gh", "api", endpoint]))["content"])
        elif blob.returncode:
            raise SystemExit(f"Missing {oid} ({name}). Fetch its commit or use --fetch-missing.")
        else:
            data = blob.stdout
        if hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest() != oid:
            raise ValueError(name)
        dest.write_bytes(data)


def main():
    if not __debug__:
        raise SystemExit("Replay requires assertions. Remove -O/-OO and unset PYTHONOPTIMIZE.")
    versions = json.loads((ROOT / "versions.json").read_text(encoding="utf-8"))
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("version", nargs="?", choices=versions, default="v8")
    parser.add_argument("--fetch-missing", action="store_true", help="read missing blobs via gh api")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp).resolve()
        restore(versions[args.version], folder, args.fetch_missing)
        # A parent started with -E may have ignored a setting the child would inherit.
        env = os.environ.copy()
        env.pop("PYTHONOPTIMIZE", None)
        subprocess.run([sys.executable, "-B", "verify.py"], cwd=folder, env=env, check=True)


if __name__ == "__main__":
    main()
