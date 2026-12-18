"""Check that each Lean name in backticks of the Markdown documents names a declaration."""

# Run it after `lake build`, since `lake exe doc-names` reads the compiled environment.
# A name resolves when a declaration, namespace or module has a full name that ends with it.
# The end is a whole number of parts: `Json.read` ends `Base.Json.read`, and `son.read` does not.
# When the text gives the file of a name, as in "`name` (`Proofs/A.lean`)", that file declares it.

import argparse
import re
import subprocess
import sys
from collections.abc import Iterable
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
    """Whether a code span is shaped like a name of Lean, and is no exception of `EXCEPTIONS`."""
    return NAME.fullmatch(span) is not None and not any(rule.fullmatch(span) for rule in EXCEPTIONS)


def read(name: str, files: tuple[str, ...]) -> bool:
    """Whether the check reads a name: one with a file, with a dot, or shaped like a theorem."""
    # The text gives the file of the name.
    if files:
        return True
    # A name with a dot whose first part is capitalized, such as `Base.Json.read`.
    # A dotted name whose first part is lower case is dot notation on a term, such as `state.slot`.
    if "." in name:
        return name[0].isupper()
    # A name shaped like a theorem: parts joined by underscores, one of them in camel case.
    if "_" not in name or name.startswith("_"):
        return False
    if CAMEL.search(name) is not None:
        return True
    # Otherwise it is read when a part is in `THEOREM_PARTS`, as in `sum_map_le`.
    # So `compute_cells`, a function of the Python specifications, is not read.
    return any(part in THEOREM_PARTS for part in name.split("_"))


# A lower-case letter or a digit followed by a capital: the hump of a name in camel case.
CAMEL = re.compile(r"[a-z0-9][A-Z]")
# The words that Lean's theorem names use for a relation or a step of a proof.
THEOREM_PARTS = frozenset(
    {"eq", "of", "iff", "ok", "le", "lt", "mem", "ne", "spec", "comm", "congr", "ext", "inj"}
    | {"mono", "trans", "symm"}
)

# What the check skips, each with its reason.
EXCEPTIONS = (
    # The methods of the JSON-RPC and Engine APIs, such as `engine_newPayloadV4`.
    re.compile(r"(?:eth|engine|debug|net|web3|admin|txpool|trace)_\w+"),
    # The name of a file, such as `G1.lean` or `blocks.yaml`.
    re.compile(r".*\.(?:lean|md|py|pyi|sh|yaml|yml|json|toml|txt|tex|tsv|csv|c|h|rs|go|ssz)"),
    # Tactics, which are syntax and not declarations.
    re.compile(r"evm_stepG|evm_stepK"),
    # Dot notation on a term: a field of the checks `SignatureChecks.bls`.
    re.compile(r"SignatureChecks\.bls\.\w+"),
)


def lists(line: str, found: list[re.Match[str]]) -> list[list[int]]:
    """The lists of code spans of a line: spans joined by commas or by "and", in order."""
    out: list[list[int]] = []
    for index in range(len(found)):
        between = line[found[index - 1].end() : found[index].start()] if index else ""
        if index and JOINER.fullmatch(between):
            out[-1].append(index)
        else:
            out.append([index])
    return out


def is_path(span: str) -> bool:
    """Whether a code span is the path of a Lean file."""
    return PATH.fullmatch(span) is not None


def given_files(line: str, found: list[re.Match[str]]) -> dict[int, tuple[str, ...]]:
    """The files that a line gives for its names, by the index of each name's code span."""
    # After a list of names, a list of files in parentheses goes with the last names, one each.
    # An example is "`a` and `b` (`A.lean` and `B.lean`)".
    # With fewer names than files, each name is in one of the files.
    # In parentheses, a file goes with the names listed before it, as in "(`a`, `b`, `A.lean`)".
    files: dict[int, tuple[str, ...]] = {}
    groups = lists(line, found)
    for position, group in enumerate(groups):
        opens = line[: found[group[0]].start()].endswith("(")
        closes = line[found[group[-1]].end() :].startswith(")")
        spans = [found[index].group(1) for index in group]
        if not (opens and closes):
            continue
        if all(is_path(span) for span in spans) and position > 0:
            before = groups[position - 1]
            if line[found[before[-1]].end() : found[group[0]].start()] != " (":
                continue
            # The names at the end of the list before the parentheses.
            names: list[int] = []
            for index in reversed(before):
                if not is_name(found[index].group(1)):
                    break
                names.insert(0, index)
            if len(names) >= len(spans):
                for index, path in zip(names[-len(spans) :], spans, strict=True):
                    files[index] = (path,)
            else:
                for index in names:
                    files[index] = tuple(spans)
        elif is_path(spans[-1]):
            waiting: list[int] = []
            for index, span in zip(group, spans, strict=True):
                if is_path(span):
                    for name in waiting:
                        files[name] = (span,)
                    waiting = []
                elif is_name(span):
                    waiting.append(index)
    return files


def cited_in(document: str, text: str) -> list[Cited]:
    """The names of a document that the check reads, each with the files that the text gives."""
    out = []
    for number, line in lines_outside_fences(text):
        found = spans(line)
        files = given_files(line, found)
        for index, match in enumerate(found):
            span = match.group(1)
            given = files.get(index, ())
            if is_name(span) and read(span, given):
                out.append(Cited(document, number, span, given))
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
        # A name of Lean or of a library, such as `UInt64`, has no file of EthLib.
        ours = {module for module in found if module.startswith("EthLib.")}
        where = f"{item.document}:{item.line}"
        if not found:
            out.append(f"{where}: `{item.name}` names no declaration or namespace")
        elif item.files and ours and not any(declares(m, f) for m in ours for f in item.files):
            listed = " or ".join(f"`{f}`" for f in item.files)
            out.append(f"{where}: `{item.name}` is not declared in {listed}")
    return out


def resolve(names: Iterable[str], command: list[str], root: Path) -> dict[str, set[str]] | None:
    """The modules that declare what each name denotes, from `doc-names`, or none if it fails."""
    unique = sorted(set(names))
    result = subprocess.run(
        command,
        cwd=root,
        input="\n".join(unique) + "\n",
        capture_output=True,
        text=True,
        check=False,
    )
    if result.returncode != 0:
        return None
    modules: dict[str, set[str]] = {}
    for line in result.stdout.splitlines():
        name, _, module = line.partition("\t")
        modules.setdefault(name, set()).add(module)
    return modules


def main(argv: list[str] | None = None) -> int:
    """Print each problem, and return 1 on a problem and 2 when `doc-names` fails."""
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
    if modules is None:
        print(f"check_doc_names: `{' '.join(args.resolver)}` failed", file=sys.stderr)
        return 2
    found = problems(cited, modules)
    for message in found:
        print(message)
    print(f"check_doc_names: {len(cited)} names, {len(found)} problems", file=sys.stderr)
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
