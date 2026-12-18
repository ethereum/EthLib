"""Check that the Lean names in backticks of the Markdown documents name declarations of the code.

Run it after `lake build`: `lake exe doc-names` reads the compiled environment.

A name resolves when a declaration or a namespace has a full name that ends with it, part by part.

When the text gives the file of a name, as in "`name` (`Proofs/File.lean`)", that file declares it.
"""

import argparse
import re
import subprocess
import sys
from collections.abc import Callable, Iterable
from dataclasses import dataclass
from pathlib import Path

from git_files import listed_files

ROOT = Path(__file__).resolve().parent.parent

# The documents whose names the check reads.
DOCUMENTS = ("README.md", "ARCHITECTURE.md", "SOUNDNESS.md")
# The module READMEs too.
MODULE_READMES = ":(glob)EthLib/**/README.md"

# A code span on one line, between single backticks.
SPAN = re.compile(r"(?<!`)`([^`\n]+)`(?!`)")
# A name of Lean: parts joined by dots.
PART = r"[A-Za-z_\u0370-\u03ff][\w'!?\u2080-\u2089]*"
NAME = re.compile(rf"{PART}(?:\.{PART})*")
# The path of a Lean file.
PATH = re.compile(r"[\w./-]+\.lean")
# What joins the names or the files of a list.
JOINER = re.compile(r"\s*(?:,\s*(?:and\s+|or\s+)?|\s+and\s+|\s+or\s+)\s*")


@dataclass(frozen=True)
class Cited:
    """A name in backticks, with the place of its line and the files that the text gives for it."""

    document: str
    line: int
    name: str
    files: tuple[str, ...] = ()


def spans(line: str) -> list[re.Match[str]]:
    """The code spans of a line."""
    return list(SPAN.finditer(line))


def lines_outside_fences(text: str) -> Iterable[tuple[int, str]]:
    """The numbered lines of a Markdown text, without those of fenced code blocks."""
    fence = None
    for number, line in enumerate(text.splitlines(), 1):
        stripped = line.lstrip()
        marker = stripped[:3]
        if marker in ("```", "~~~"):
            if fence is None:
                fence = marker
            elif fence == marker:
                fence = None
            continue
        if fence is None:
            yield number, line


def is_name(span: str) -> bool:
    """Whether a code span is a name of Lean that the check reads."""
    return NAME.fullmatch(span) is not None and checked(span)


def checked(name: str) -> bool:
    """Whether the check reads a name, rather than an exception of `EXCEPTIONS`."""
    return not any(rule.fullmatch(name) for rule in EXCEPTIONS)


# What the check skips, each with its reason.
EXCEPTIONS = (
    # The methods of the JSON-RPC and Engine APIs, such as `engine_newPayloadV4`.
    re.compile(r"(?:eth|engine|debug|net|web3|admin|txpool|trace)_\w+"),
    # The name of a file, such as `G1.lean` or `blocks.yaml`.
    re.compile(r".*\.(?:lean|md|py|pyi|sh|yaml|yml|json|toml|txt|tex|tsv|csv|c|h|rs|go|ssz)"),
)


def runs(
    line: str, found: list[re.Match[str]], start: int, kind: Callable[[str], object]
) -> list[int]:
    """The indices of the spans from `start` on that form one list of spans of a kind."""
    taken = [start]
    for index in range(start + 1, len(found)):
        between = line[found[index - 1].end() : found[index].start()]
        if not JOINER.fullmatch(between) or not kind(found[index].group(1)):
            break
        taken.append(index)
    return taken


def cited_in(document: str, text: str) -> list[Cited]:
    """The names of a document, each with the files that the text gives for it."""
    out = []
    for number, line in lines_outside_fences(text):
        found = spans(line)
        files: dict[int, tuple[str, ...]] = {}
        index = 0
        while index < len(found):
            if not is_name(found[index].group(1)):
                index += 1
                continue
            names = runs(line, found, index, is_name)
            after = names[-1] + 1
            # A list of names, then a list of files in parentheses: "`a` and `b` (`A.lean` and `B.lean`)".
            if after < len(found) and line[found[names[-1]].end() : found[after].start()] == " (":
                is_path = PATH.fullmatch
                paths = runs(line, found, after, is_path) if is_path(found[after].group(1)) else []
                if paths and line[found[paths[-1]].end() :].startswith(")"):
                    given = [found[p].group(1) for p in paths]
                    for position, name_index in enumerate(names):
                        # Lists of the same length pair up, in order.
                        if len(given) == len(names):
                            files[name_index] = (given[position],)
                        else:
                            files[name_index] = tuple(given)
            index = after
        for index, match in enumerate(found):
            span = match.group(1)
            if is_name(span):
                out.append(Cited(document, number, span, files.get(index, ())))
    return out


def documents(root: Path) -> list[str]:
    """The documents that the check reads, relative to the root."""
    readmes = listed_files(root, MODULE_READMES)
    return [*DOCUMENTS, *readmes]


def module_file(module: str) -> str:
    """The source file of a module, relative to the root."""
    return module.replace(".", "/") + ".lean"


def declares(module: str, given: str) -> bool:
    """Whether a file that the text gives, a path or the end of one, is the file of a module."""
    return ("/" + module_file(module)).endswith("/" + given.lstrip("./"))


def problems(cited: list[Cited], modules: dict[str, set[str]]) -> list[str]:
    """One message for each name that resolves to nothing, or that its file does not declare."""
    out = []
    for item in cited:
        found = modules.get(item.name, set())
        where = f"{item.document}:{item.line}"
        if not found:
            out.append(f"{where}: `{item.name}` names no declaration or namespace")
        elif item.files and not any(declares(m, f) for m in found if m for f in item.files):
            listed = " or ".join(f"`{f}`" for f in item.files)
            out.append(f"{where}: `{item.name}` is not declared in {listed}")
    return out


def resolve(names: Iterable[str], command: list[str], root: Path) -> dict[str, set[str]]:
    """The modules that declare what each name denotes, from `doc-names`."""
    unique = sorted(set(names))
    result = subprocess.run(
        command, cwd=root, input="\n".join(unique) + "\n", capture_output=True, text=True, check=False
    )
    if result.returncode != 0:
        raise RuntimeError(f"{' '.join(command)} failed:\n{result.stderr}")
    modules: dict[str, set[str]] = {}
    for line in result.stdout.splitlines():
        name, _, module = line.partition("\t")
        modules.setdefault(name, set()).add(module)
    return modules


def main(argv: list[str] | None = None) -> int:
    """Check the documents, print each problem and return 1 when there is one."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument(
        "--resolver",
        nargs="+",
        default=["lake", "env", ".lake/build/bin/doc-names"],
        help="the command that reads names on its input and prints their modules",
    )
    args = parser.parse_args(argv)
    cited = []
    for document in documents(args.root):
        text = (args.root / document).read_text(encoding="utf-8")
        cited.extend(cited_in(document, text))
    modules = resolve((item.name for item in cited), args.resolver, args.root)
    found = problems(cited, modules)
    for message in found:
        print(message)
    print(f"check_doc_names: {len(cited)} names, {len(found)} problems", file=sys.stderr)
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
