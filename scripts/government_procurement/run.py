"""Feed one JSON document on stdin to the Lean example, optionally in audit mode."""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def main():
    root = Path(__file__).resolve().parents[2]
    if sys.argv[1:] not in ([], ["audit"]):
        sys.exit("usage: run.py [audit] < input.json")
    # Keep the standalone entry point out of the shared CnLaw library.
    with TemporaryDirectory() as tmp:
        entry = Path(tmp) / "Main.lean"
        entry.write_text("import CnLaw.Examples.GovernmentProcurement.Check\n"
                         "def main := RuleGauge.App.run\n", encoding="utf-8")
        return subprocess.run(["lake", "env", "lean", "--run", str(entry), *sys.argv[1:]],
                              cwd=root).returncode


if __name__ == "__main__":
    sys.exit(main())
