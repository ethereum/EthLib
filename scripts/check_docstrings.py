"""Check that every Python module docstring is one line, and that no docstring wraps a sentence."""

import ast
import sys
from pathlib import Path

from git_files import listed_files
from sentences import wrapped_lines

ROOT = Path(__file__).resolve().parent.parent


def docstring_lines(docstring: str, first: int) -> list[tuple[int, str]]:
    """Return each line of a docstring with its number, the first stripped and the rest dedented."""
    # The first line follows the opening quotes, so its indentation says nothing.
    head, *rest = docstring.split("\n")
    indent = min((len(line) - len(line.lstrip(" ")) for line in rest if line.strip()), default=0)
    return [
        (first, head.strip()),
        *((first + offset, line[indent:]) for offset, line in enumerate(rest, 1)),
    ]


def check_text(path: str, text: str) -> list[str]:
    """Each docstring problem of one Python file."""
    tree = ast.parse(text)
    problems: list[str] = []
    module = ast.get_docstring(tree, clean=False)
    if module is not None and "\n" in module:
        problems.append(f"{path}:1: the module docstring has more than one line")
    for node in ast.walk(tree):
        if not isinstance(node, ast.FunctionDef | ast.AsyncFunctionDef | ast.ClassDef):
            continue
        docstring = ast.get_docstring(node, clean=False)
        if docstring is None:
            continue
        # The first statement of the body is the docstring, and its first line holds the quotes.
        first = node.body[0].lineno
        for number in wrapped_lines(docstring_lines(docstring, first)):
            problems.append(
                f"{path}:{number}: a sentence of the docstring of {node.name} wraps onto this line"
            )
    return problems


def check(root: Path) -> list[str]:
    """Each docstring problem of the Python files under the root."""
    problems: list[str] = []
    for path in listed_files(root, "--cached", "--others", "--exclude-standard", "--", "*.py"):
        problems += check_text(path, (root / path).read_text(encoding="utf-8"))
    return problems


def main() -> int:
    """Print each problem that the check finds, and return the exit code."""
    problems = check(ROOT)
    for problem in problems:
        print(problem, file=sys.stderr)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
