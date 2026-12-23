"""The `ethlib-statetest` command: run the state tests of files and write their results."""

import argparse
import sys
from collections.abc import Sequence
from pathlib import Path

from ethlib.errors import TransactionError
from ethlib.execution.transactions import state_test

__all__ = ["main"]


def main(argv: Sequence[str] | None = None) -> int:
    """Run each file, write its results to standard output, and fail when an entry fails."""
    parser = argparse.ArgumentParser(prog="ethlib-statetest", description=__doc__)
    parser.add_argument("--trace", action="store_true", help="write the EIP-3155 lines to stderr")
    parser.add_argument("files", nargs="+", type=Path, help="state test files in JSON")
    args = parser.parse_args(argv)
    passed = True
    for path in args.files:
        try:
            lines, results, all_passed = state_test(path.read_text(), args.trace)
        except (OSError, ValueError, TransactionError) as e:
            # A file that cannot be read, or that is no state test file, runs no entry.
            print(f"{path}: {e}", file=sys.stderr)
            passed = False
            continue
        for line in lines:
            print(line, file=sys.stderr)
        print(results)
        passed = passed and all_passed
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main())
