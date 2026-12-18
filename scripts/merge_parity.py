"""Merge the parity counts of a suite's shards, and check that each runnable case ran once."""

# uv run --no-project --python 3.12 python scripts/merge_parity.py <report.md> <shard.json>...

import argparse
import importlib.util
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# Load the report module by path: the parity tests are no installed package.
_spec = importlib.util.spec_from_file_location(
    "report", ROOT / "bindings" / "python" / "tests" / "parity" / "report.py"
)
assert _spec and _spec.loader
report = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(report)


def main(arguments: list[str]) -> int:
    """Write the merged report, print each problem of the merge, and return the exit code."""
    parser = argparse.ArgumentParser(prog="merge_parity.py", description=__doc__)
    parser.add_argument("report", type=Path, help="the Markdown report to write")
    parser.add_argument("shards", nargs="*", metavar="shard", type=Path, help="a shard count file")
    parsed = parser.parse_args(arguments)
    shards = [json.loads(path.read_text(encoding="utf-8")) for path in parsed.shards]
    problems = report.merge(shards) if shards else ["no shard counts"]
    if shards:
        text = report.markdown()
        # CI publishes the report even when the merge lists problems.
        if problems:
            warning = "**Parity merge check failed.** See the merge log before using the totals."
            text = f"{warning}\n\n{text}"
        parsed.report.write_text(text + "\n", encoding="utf-8")
    for problem in problems:
        print(problem, file=sys.stderr)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
