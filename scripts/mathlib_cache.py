"""Choose the Mathlib cache modules that EthLib needs, and check that a build used no other."""

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

from check_layers import imports

# `lake exe cache get` downloads and unpacks every file of Mathlib and of the packages it requires.
# Given module names, it fetches only those modules and the modules they import.
# EthLib reaches only part of those files, so CI passes it the list that `modules` prints.
#
# The list holds each module of a cached package that a Lean file of the repository imports.
# An import of another package, such as VCVio, is followed into that package's sources.
# Its own imports of cached packages join the list, since the cache does not hold that package.
#
# If the list missed a module, Lake would build it from source, and the run would only be slower.
# `check-log` reads the Lake build logs, and fails if they show a module of Mathlib built.
# A module of another cached package only warns.
# The cache holds such a module only if Mathlib imports it.

ROOT = Path(__file__).resolve().parent.parent
PACKAGES = Path(".lake/packages")

# The package of the Mathlib cache that holds Mathlib itself; its manifest lists the others.
MATHLIB = "mathlib"

# A finished build of one module in a Lake log, such as `✔ [3/9] Built Mathlib.Order.Basic (2.1s)`.
# A facet such as `:c.o` may follow the module name.
BUILT = re.compile(r"\] Built ([^\s:]+)")

# The words of a header, and a module name, which never holds `-` or `/` outside `«»`.
HEADER_WORD = re.compile(r"(module|prelude|public|meta|import|all)\b")
MODULE_NAME = re.compile(r"(?:«[^»]*»|[^\s«/-])+")

# A `srcDir` line of a `lakefile.toml`, such as `srcDir = ".."`.
SRC_DIR = re.compile(r'srcDir\s*=\s*"([^"]*)"')


def manifest_entries(directory: Path) -> list[dict[str, str]]:
    """The packages that the Lake manifest in a directory pins, each a JSON object."""
    manifest = json.loads((directory / "lake-manifest.json").read_text(encoding="utf-8"))
    return manifest["packages"]


def package_name(entry: dict[str, str]) -> str:
    """The name of a package of a manifest, without the quotes `«»` of a Lean identifier."""
    return entry["name"].removeprefix("«").removesuffix("»")


def manifest_packages(directory: Path) -> list[str]:
    """The names of the packages that the Lake manifest in a directory pins."""
    return [package_name(entry) for entry in manifest_entries(directory)]


def cached_packages(root: Path) -> set[str]:
    """Mathlib and the packages it requires, whose builds the Mathlib cache holds."""
    return {MATHLIB, *manifest_packages(root / PACKAGES / MATHLIB)}


def package_dir(root: Path, entry: dict[str, str]) -> Path:
    """
    The directory of a package of the manifest, which holds its Lake configuration.

    A package from git sits in its clone, under the subdirectory that the manifest names.
    A package from a path sits at that path.
    """
    if entry.get("type") == "path":
        return (root / entry["dir"]).resolve()
    return (root / PACKAGES / package_name(entry) / (entry.get("subDir") or "")).resolve()


def source_dirs(root: Path, entry: dict[str, str]) -> list[Path]:
    """
    The directories that hold the modules of a package of the manifest.

    Each library of a `lakefile.toml` may keep its modules in a source directory of its own.
    Lines are read one by one: `tomllib` needs Python 3.11, and `setup.py` runs this on 3.10.
    """
    base = package_dir(root, entry)
    config = base / "lakefile.toml"
    if not config.is_file():
        return [base]
    # The source directory of each `[[lean_lib]]` table, `.` when the table sets none.
    listed: list[str] = []
    table = ""
    for line in config.read_text(encoding="utf-8").splitlines():
        if line.startswith("["):
            table = line.strip()
            if table == "[[lean_lib]]":
                listed.append(".")
        elif table == "[[lean_lib]]" and (match := SRC_DIR.match(line)):
            listed[-1] = match.group(1)
    return sorted({(base / directory).resolve() for directory in listed or ["."]})


def module_roots(root: Path) -> dict[str, list[tuple[str, Path]]]:
    """
    The packages, each with its source directory, that hold each first component of a module name.

    A package keeps a module `A.B` in `A/B.lean` under its source directory.
    So the first component is a file or a directory at the top of that directory.
    """
    roots: dict[str, list[tuple[str, Path]]] = {}
    for entry in manifest_entries(root):
        package = package_name(entry)
        base = package_dir(root, entry)
        for directory in source_dirs(root, entry):
            for item in sorted(directory.iterdir()):
                if item.name.startswith("."):
                    continue
                if item.is_dir():
                    name = item.name
                elif item.suffix == ".lean":
                    name = item.stem
                else:
                    continue
                # With srcDir = "..", the scan also sees sibling Lake packages.
                # For example, leanVM keeps Spec and Security under the same parent.
                if directory == base.parent and name != base.name:
                    sibling = directory / name
                    configs = ("lakefile.toml", "lakefile.lean")
                    if any((sibling / file).is_file() for file in configs):
                        continue
                # A package often has both `A.lean` and `A/`.
                holders = roots.setdefault(name, [])
                if all(holder != package for holder, _ in holders):
                    holders.append((package, directory))
    return roots


def header(text: str) -> str:
    """
    The start of a Lean file up to the end of its header.

    The header is `module` or `prelude` and the imports, with comments between any two words.
    Reading the imports from this part keeps the walk fast.
    Stripping the comments of a whole file is slow.
    The part may end with a word of the code, such as `public` of `public section`.
    That word reads as no import.
    """
    index, name_next = 0, False
    while True:
        rest = text[index:]
        index += len(rest) - len(rest.lstrip())
        if text.startswith("/-", index):
            # Block comments nest, so a depth is kept.
            depth, index = 1, index + 2
            while index < len(text) and depth:
                if text.startswith("/-", index):
                    depth, index = depth + 1, index + 2
                elif text.startswith("-/", index):
                    depth, index = depth - 1, index + 2
                else:
                    index += 1
        elif text.startswith("--", index):
            end = text.find("\n", index)
            index = len(text) if end < 0 else end
        elif (word := HEADER_WORD.match(text, index)) and (not name_next or word.group(1) == "all"):
            index, name_next = word.end(), word.group(1) in ("import", "all")
        elif name_next and (name := MODULE_NAME.match(text, index)):
            index, name_next = name.end(), False
        else:
            return text[:index]


def lean_files(root: Path) -> list[Path]:
    """The Lean files that git tracks in the repository."""
    listed = subprocess.run(
        ["git", "-C", str(root), "ls-files", "-z", "*.lean"],
        capture_output=True,
        check=True,
        text=True,
    ).stdout
    return [root / name for name in listed.split("\0") if name]


def needed_modules(root: Path, files: list[Path]) -> list[str]:
    """
    The modules of cached packages that the given files reach, in sorted order.

    The walk follows imports through every package that the cache does not hold.
    An import of a module that no package holds, such as one of EthLib or of the toolchain, ends it.
    """
    cached = cached_packages(root)
    roots = module_roots(root)
    pending = [
        module for path in files for module in imports(header(path.read_text(encoding="utf-8")))
    ]
    seen: set[str] = set()
    needed: set[str] = set()
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        holders = roots.get(module.split(".")[0], [])
        if not holders:
            continue
        if len(holders) > 1:
            names = [package for package, _ in holders]
            raise SystemExit(f"{module}: several packages hold its first component: {names}")
        package, directory = holders[0]
        if package in cached:
            needed.add(module)
            continue
        path = directory / Path(*module.split(".")).with_suffix(".lean")
        if not path.is_file():
            raise SystemExit(f"{module}: package {package} has no file {path}")
        pending.extend(imports(header(path.read_text(encoding="utf-8"))))
    return sorted(needed)


def built_cached_modules(root: Path, logs: list[Path]) -> list[tuple[str, str]]:
    """Each module of a cached package that the given Lake logs show built, with its package."""
    cached = cached_packages(root)
    roots = module_roots(root)
    built: set[tuple[str, str]] = set()
    for log in logs:
        for match in BUILT.finditer(log.read_text(encoding="utf-8", errors="replace")):
            module = match.group(1)
            for package, _ in roots.get(module.split(".")[0], []):
                if package in cached:
                    built.add((module, package))
    return sorted(built)


def main() -> int:
    """Print the modules to fetch, or check build logs; return the exit code."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--root", type=Path, default=ROOT, help="the repository (default: this one)"
    )
    commands = parser.add_subparsers(dest="command", required=True)
    modules = commands.add_parser(
        "modules", help="print the modules to pass to `lake exe cache get`"
    )
    modules.add_argument(
        "files", nargs="*", type=Path, help="the Lean files to start from (default: every one)"
    )
    check = commands.add_parser("check-log", help="fail if a Lake log built a Mathlib module")
    check.add_argument("logs", nargs="+", type=Path)
    args = parser.parse_args()

    if args.command == "modules":
        files = [args.root / path for path in args.files] or lean_files(args.root)
        for module in needed_modules(args.root, files):
            print(module)
        return 0
    failed = False
    for module, package in built_cached_modules(
        args.root, [log for log in args.logs if log.is_file()]
    ):
        # The cache holds every module of Mathlib, so a Mathlib module built here was not listed.
        if package == MATHLIB:
            print(f"::error::Lake built {module}, which the Mathlib cache holds")
            print("`scripts/mathlib_cache.py modules` did not list it, so fix its walk.")
            failed = True
        # The cache holds a module of another package only if Mathlib imports it.
        else:
            print(
                f"::warning::Lake built {module} of {package}:"
                " the list missed it, or the Mathlib cache does not hold it"
            )
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
