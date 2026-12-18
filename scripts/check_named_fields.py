"""Check that the definitions and statements of Lean files build structures with named fields."""

# CONTRIBUTING.md asks for `{ level := height, index := 0 }`, not the anonymous constructor
# `⟨height, 0⟩`, in a definition or a theorem statement.
# Run it after `lake build` and `lake build named-fields`: the tool elaborates each file again,
# so it knows which structure each `⟨…⟩` builds, and whether it stands in a proof or a pattern.
# With `--base`, only the constructors that start on an added line of EthLib count.

import argparse
import re
import subprocess
import sys
from collections.abc import Iterable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path

from git_files import GitError, added_lines, git, untracked_lines

ROOT = Path(__file__).resolve().parent.parent
TOOL = ROOT / ".lake" / "build" / "bin" / "named-fields"

# The contexts that build a value: a theorem statement and the bodies of these commands.
# Proofs, tactic blocks and patterns keep `⟨…⟩`, as CONTRIBUTING.md allows.
BUILDING = frozenset({"statement", "definition", "abbrev", "instance", "opaque"})

# Files whose anonymous constructors the check leaves alone, each with its reason.
EXEMPT_FILES = {
    # Hundreds of entries of the export tables still use `⟨…⟩`, and most export changes add one.
    # A new entry follows the table until a change converts the whole file.
    "EthLib/Base/Exports/Bindings.lean": "the export tables still build their entries with `⟨…⟩`",
}

# Each file elaborates in its own process, with the imports of the file in memory.
WORKERS = 4


@dataclass(frozen=True)
class Site:
    """An anonymous constructor that builds a structure, as the tool lists it."""

    path: str
    line: int
    column: int
    context: str
    structure: str
    is_class: bool
    fields: tuple[str, ...]
    proofs: frozenset[str]
    depended: frozenset[str]
    text: str


def names(column: str) -> tuple[str, ...]:
    """The names of a comma-separated column, which may be empty."""
    return tuple(filter(None, column.split(",")))


def parse(output: str) -> list[Site]:
    """The sites of the tool's output: one tab-separated line per constructor."""
    sites = []
    for row in output.split("\n"):
        if not row:
            continue
        cells = row.split("\t", 10)
        if len(cells) != 11:
            raise RuntimeError(f"named-fields printed a malformed line: {row!r}")
        path, line, column, _, context, structure, is_class, fields, proofs, depended, text = cells
        sites.append(
            Site(
                path=path,
                line=int(line),
                column=int(column),
                context=context,
                structure=structure,
                is_class=is_class == "true",
                fields=names(fields),
                proofs=frozenset(names(proofs)),
                depended=frozenset(names(depended)),
                text=text,
            )
        )
    return sites


def positional(fields: tuple[str, ...]) -> bool:
    """Whether field names only number positions, as `a0` to `a24`, perhaps with a last `top`."""
    core = fields[:-1] if fields and fields[-1] == "top" else fields
    prefix = core[0].rstrip("0123456789") if core else ""
    return len(core) >= 4 and list(core) == [f"{prefix}{k}" for k in range(len(core))]


def arguments(text: str) -> list[str]:
    """The arguments of `⟨…⟩`, split at the commas outside brackets."""
    inner = text.strip()[1:-1]
    depth, start, out = 0, 0, []
    for index, char in enumerate(inner):
        if char in "([{⟨":
            depth += 1
        elif char in ")]}⟩":
            depth -= 1
        elif char == "," and depth == 0:
            out.append(inner[start:index].strip())
            start = index + 1
    out.append(inner[start:].strip())
    return out


def eta(site: Site) -> bool:
    """Whether the constructor rebuilds a value from its own fields, as `⟨p.x, p.y⟩`."""
    # A structure instance of that form elaborates to `p` itself, so the constructor stays.
    found = arguments(site.text)
    if len(found) != len(site.fields):
        return False
    owners = {arg.rsplit(".", 1)[0] for arg in found}
    if len(owners) != 1:
        return False
    owner = owners.pop()
    # The owner is a name, such as `p` or `state.header`, not an expression such as `-a`.
    if not re.fullmatch(r"[\w'.]+", owner):
        return False
    return all(arg == f"{owner}.{name}" for arg, name in zip(found, site.fields, strict=True))


def exempt(site: Site) -> str | None:
    """Why the rule leaves a constructor alone, or `None` when it applies."""
    data = [name for name in site.fields if name not in site.proofs]
    if site.context not in BUILDING:
        return f"in a {site.context}"
    if site.is_class:
        return "an instance of a class"
    if len(site.fields) == 1:
        return "a wrapper of one field"
    if len(data) == 1:
        return "a value with its proof"
    if len(site.fields) == 2 and site.fields[0] in site.depended:
        return "a dependent pair"
    if positional(site.fields):
        return "fields that only number positions"
    if eta(site):
        return "a value rebuilt from its own fields"
    return None


def module_of(path: str) -> str:
    """The module name of a Lean file: its path with dots, without the extension."""
    return path.removesuffix(".lean").replace("/", ".")


def run_tool(path: str) -> list[Site]:
    """The sites of one file, from the tool."""
    result = subprocess.run(
        ["lake", "env", str(TOOL), path, module_of(path)],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    if result.returncode != 0:
        raise RuntimeError(f"named-fields failed on {path}:\n{result.stderr}")
    return parse(result.stdout)


def squeeze(text: str) -> str:
    """The text with each run of white space replaced by one space."""
    return " ".join(text.split())


def removed_text(base: str) -> str:
    """The lines of EthLib that the branch removes since the merge base, joined by spaces."""
    merge_base = git(ROOT, "merge-base", "--end-of-options", base, "HEAD").strip()
    diff = git(
        ROOT,
        "diff",
        "--no-ext-diff",
        "--no-textconv",
        "--text",
        "--unified=0",
        "--no-color",
        merge_base,
        "--",
        "EthLib",
    )
    removed = (
        line[1:] for line in diff.split("\n") if line.startswith("-") and not line.startswith("---")
    )
    return squeeze(" ".join(removed))


def findings(
    sites: Iterable[Site], added: dict[str, set[int]] | None, removed: str = ""
) -> list[Site]:
    """The sites that the rule applies to, on an added line when `added` is given."""
    # The elaborator may visit one constructor twice, so each place counts once.
    unique = {(site.path, site.line, site.column): site for site in sites}
    return [
        site
        for site in unique.values()
        if exempt(site) is None
        and site.path not in EXEMPT_FILES
        and (added is None or site.line in added.get(site.path, set()))
        # A constructor that the branch also removes, as when it moves or rewraps a line, is old.
        and not (removed and squeeze(site.text) in removed)
    ]


def is_spec(path: str) -> bool:
    """Whether a path names a Lean file of EthLib."""
    return path.startswith("EthLib/") and path.endswith(".lean")


def with_constructor(path: str, lines: set[int]) -> bool:
    """Whether one of the given lines of a file holds `⟨`, so that the tool must read it."""
    file = ROOT / path
    if not file.is_file() or file.is_symlink():
        return False
    text = file.read_text(encoding="utf-8").splitlines()
    return any("⟨" in text[number - 1] for number in lines if number <= len(text))


def message(site: Site) -> str:
    """What a finding says, with the first fields of the structure instance to write."""
    data = [f"{name} := …" for name in site.fields if name not in site.proofs]
    shown = ", ".join(data[:3] + (["…"] if len(data) > 3 else []))
    short = site.structure.rsplit(".", 1)[-1]
    return f"`⟨…⟩` builds `{short}`; name its fields, as `{{ {shown} }}`"


def relative(path: Path) -> str:
    """The path of a file from the root of the checkout, or its absolute path outside it."""
    return str(path.relative_to(ROOT)) if path.is_relative_to(ROOT) else str(path)


def main(argv: list[str]) -> int:
    """Print the findings, and return the exit code."""
    parser = argparse.ArgumentParser(description=__doc__.strip().split("\n")[0])
    parser.add_argument("--base", help="check the lines added since the merge base with BASE")
    parser.add_argument("files", nargs="*", help="check every line of these files")
    parser.add_argument("--github", action="store_true", help="print GitHub annotations")
    args = parser.parse_args(argv[1:])
    if bool(args.base) == bool(args.files):
        parser.error("give either --base or at least one file")
    added: dict[str, set[int]] | None = None
    removed = ""
    if args.base:
        try:
            added = added_lines(ROOT, args.base, is_spec) | untracked_lines(ROOT, is_spec)
            removed = removed_text(args.base)
        except GitError as error:
            parser.error(str(error))
        paths = sorted(
            path
            for path, lines in added.items()
            if path not in EXEMPT_FILES and with_constructor(path, lines)
        )
    else:
        # A file inside the checkout goes by its path from the root, as the tool runs there.
        paths = [relative(Path(name).resolve()) for name in args.files]
    if paths and not TOOL.is_file():
        parser.error("build the tool first: lake build named-fields")
    try:
        with ThreadPoolExecutor(max_workers=WORKERS) as pool:
            sites = [site for found in pool.map(run_tool, paths) for site in found]
    except RuntimeError as error:
        print(error, file=sys.stderr)
        return 2
    found = findings(sites, added, removed)
    for site in found:
        if args.github:
            print(f"::error file={site.path},line={site.line},title=Named fields::{message(site)}")
        else:
            print(f"{site.path}:{site.line}: {message(site)}")
    print(
        f"{len(found)} anonymous constructor(s) to name." if found else "No anonymous constructor."
    )
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
