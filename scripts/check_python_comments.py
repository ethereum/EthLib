"""Check that no sentence of a Python comment runs onto a second line."""

import argparse
import io
import sys
import tokenize
from dataclasses import dataclass
from pathlib import Path

from git_files import GitError, listed_files
from sentences import wrapped_lines

ROOT = Path(__file__).resolve().parent.parent


@dataclass(frozen=True)
class Finding:
    """A wrapped sentence at a line of a file."""

    path: str
    line: int


def comments(text: str) -> list[list[tuple[int, str]]]:
    """
    The comments of a Python file, each as a list of (line number, text after the hash) pairs.

    Comments alone on consecutive lines, at the same column, form one comment.
    A comment after code is a comment of its own.
    """
    found: list[list[tuple[int, str]]] = []
    run: list[tuple[int, str]] = []
    column = -1
    lines = text.split("\n")
    for token in tokenize.generate_tokens(io.StringIO(text).readline):
        if token.type != tokenize.COMMENT:
            continue
        number, start = token.start
        content = token.string[1:]
        if lines[number - 1][:start].strip():
            found.append([(number, content)])
            continue
        if run and (run[-1][0] != number - 1 or column != start):
            found.append(run)
            run = []
        run.append((number, content))
        column = start
    if run:
        found.append(run)
    return found


def check_text(path: str, text: str) -> list[Finding]:
    """The wrapped sentences of one Python file."""
    return [
        Finding(path, number) for comment in comments(text) for number in wrapped_lines(comment)
    ]


def main(argv: list[str]) -> int:
    """Print each wrapped sentence of the files, and return the exit code."""
    parser = argparse.ArgumentParser(description=__doc__.strip())
    parser.add_argument(
        "--all", action="store_true", help="check every Python file that git tracks or would add"
    )
    parser.add_argument("files", nargs="*", help="check these files")
    parser.add_argument("--github", action="store_true", help="print GitHub annotations")
    args = parser.parse_args(argv[1:])
    if args.all == bool(args.files):
        parser.error("give --all or at least one file")
    if args.all:
        try:
            paths = listed_files(ROOT, "*.py")
        except GitError as error:
            parser.error(str(error))
        root = ROOT
    else:
        root = Path.cwd()
        paths = [path for path in args.files if (root / path).is_file()]
    found = []
    for path in paths:
        found += check_text(path, (root / path).read_text(encoding="utf-8"))
    message = "sentence runs onto this line; give each sentence a line of its own"
    for item in found:
        if args.github:
            print(f"::error file={item.path},line={item.line},title=Python comment::{message}")
        else:
            print(f"{item.path}:{item.line}: {message}")
    print(f"{len(found)} wrapped comment line(s)." if found else "No wrapped comment lines.")
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
