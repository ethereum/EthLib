"""The `ethlib-t8n` command: run a block body on a state, by the t8n tool interface."""

import argparse
import sys
from collections.abc import Sequence
from importlib.metadata import version
from pathlib import Path

from ethlib.errors import TransactionError
from ethlib.execution.transactions import t8n

__all__ = ["main"]


def main(argv: Sequence[str] | None = None) -> int:
    """Read the alloc, env and txs files, run the body, and write result.json and alloc.json."""
    parser = argparse.ArgumentParser(prog="ethlib-t8n", description=__doc__)
    parser.add_argument(
        "-v", "--version", action="version", version=f"ethlib-t8n {version('ethlib')}"
    )
    parser.add_argument("--state.fork", dest="fork", required=True, help="the fork, such as Prague")
    parser.add_argument("--state.chainid", dest="chain_id", default="1", help="decimal or 0x hex")
    # The export reads both numbers, and declines a reward other than -1 and the fork's own.
    parser.add_argument("--state.reward", dest="reward", default="", help="-1, or the fork's")
    parser.add_argument("--input.alloc", dest="alloc", type=Path, required=True)
    parser.add_argument("--input.env", dest="env", type=Path, required=True)
    parser.add_argument("--input.txs", dest="txs", type=Path, required=True)
    parser.add_argument("--output.basedir", dest="basedir", type=Path, default=Path())
    parser.add_argument("--output.result", dest="result", default="result.json")
    parser.add_argument("--output.alloc", dest="alloc_out", default="alloc.json")
    parser.add_argument("--output.body", dest="body", help="the file for the RLP of the body")
    args = parser.parse_args(argv)
    try:
        texts = (args.alloc.read_text(), args.env.read_text(), args.txs.read_text())
        result, alloc, body = t8n(args.fork, args.chain_id, *texts, args.reward)
        args.basedir.mkdir(parents=True, exist_ok=True)
        (args.basedir / args.result).write_text(result)
        (args.basedir / args.alloc_out).write_text(alloc)
        if args.body is not None:
            (args.basedir / args.body).write_text(body)
    except (OSError, ValueError, TransactionError) as e:
        # An input that cannot be read or run, or an output that cannot be written.
        print(e, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
