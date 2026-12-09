"""Archive the objects of other packages that the export importing leanVM reaches."""

import argparse
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
# The one C export that imports leanVM, as `ARCHITECTURE.md` names it.
LEANVM_EXPORT = "EthLib.Execution.Exports.LeanSphincs"
# The archive that `setup.py` links, beside the static libraries of the exports.
ARCHIVE = Path(".lake/build/lib/libEthLib_LeanSphincsDeps.a")
# The packages of the Lean toolchain, whose code the shared runtime of Lean holds.
TOOLCHAIN = {"Init", "Std", "Lean", "Lake"}
# The objects that one call of `ar` appends.
CHUNK = 500


def build_dirs(root: Path) -> list[Path]:
    """The build directory of EthLib, then those of each package of its Lake manifest."""
    manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    packages = root / manifest.get("packagesDir", ".lake/packages")
    dirs = [root / ".lake" / "build"]
    for package in manifest["packages"]:
        if package["type"] == "path":
            base = root / package["dir"]
        else:
            base = packages / package["name"] / (package.get("subDir") or "")
        dirs.append(base.resolve() / ".lake" / "build")
    return dirs


def outside_modules(root: Path) -> list[tuple[str, Path]]:
    """
    Each module of another package that the export reaches, with its build directory.

    The walk reads the imports of each module from its `.ilean` file.
    It follows the ordinary imports of EthLib, whose objects `setup.py` links on its own.
    It follows every import of another package, `meta import` included.
    Some runtime initializers of those packages read values of a module that they meta-import.
    The archive must then hold that module, though the linker takes it only if a kept part needs it.
    """
    dirs = build_dirs(root)
    found: dict[str, Path] = {}
    pending, seen = [LEANVM_EXPORT], set()
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        relative = Path(*module.split(".")).with_suffix(".ilean")
        build = next((d for d in dirs if (d / "lib" / "lean" / relative).is_file()), None)
        if build is None:
            raise SystemExit(
                f"{module}: no build directory holds {relative}; build the export first"
            )
        ethlib = module.split(".")[0] == "EthLib"
        if not ethlib:
            found[module] = build
        metadata = json.loads((build / "lib" / "lean" / relative).read_text(encoding="utf-8"))
        # Lean v4.36.0, Lean/Data/Lsp/Internal.lean, `ImportInfo.toJson`.
        for imported, _private, _all, meta in metadata["directImports"]:
            package = imported.split(".")[0]
            if package == "EthLib":
                if ethlib and not meta:
                    pending.append(imported)
            elif package not in TOOLCHAIN:
                pending.append(imported)
    return sorted(found.items())


def object_path(module: str, build: Path) -> Path:
    """The object of a module that exports its symbols, as Lake builds it."""
    return build / "ir" / Path(*module.split(".")).with_suffix(".c.o.export")


def main() -> int:
    """Build the objects with Lake, archive them, and return the exit code."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--root", type=Path, default=ROOT, help="the repository (default: this one)"
    )
    args = parser.parse_args()
    root = args.root.resolve()
    modules = outside_modules(root)
    # Lake compiles each object from the C file of its module, which the package caches hold.
    # The prefix `+` names a module, where a bare name such as `Aesop` could name a library.
    targets = [f"+{module}:c.o.export" for module, _ in modules]
    if subprocess.run(["lake", "build", *targets], cwd=root, check=False).returncode:
        raise SystemExit(f"Lake failed to build the objects of {len(targets)} modules")
    objects = [object_path(module, build) for module, build in modules]
    missing = [str(path) for path in objects if not path.is_file()]
    if missing:
        raise SystemExit(f"Lake built no object at {missing[0]}")
    archive = root / ARCHIVE
    archive.parent.mkdir(parents=True, exist_ok=True)
    archive.unlink(missing_ok=True)
    # Many objects share a file name, so `q` appends each one where `r` would replace it.
    # A few hundred at a time keep the command line short on every platform.
    for start in range(0, len(objects), CHUNK):
        chunk = [str(path) for path in objects[start : start + CHUNK]]
        subprocess.run(["ar", "qc", str(archive), *chunk], check=True)
    # The linker reads the index of the symbols to pick the members that it needs.
    subprocess.run(["ranlib", str(archive)], check=True)
    print(f"{len(objects)} objects in {ARCHIVE}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
