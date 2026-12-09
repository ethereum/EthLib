"""Partition EthLib proof targets into disjoint CI shards and stage their build artifacts."""

import argparse
import re
import shutil
import sys
from pathlib import Path

from check_layers import imports

ROOT = Path(__file__).resolve().parent.parent
WORKFLOW = Path(".github/workflows/ci.yml")

# The shard matrix of the proof build in the workflow: `shard:`, then one `- name` per line.
MATRIX = re.compile(r"^( *)shard:\n((?:\1  - [\w-]+\n)+)", re.MULTILINE)

# The umbrella modules that only gather the proofs of a domain.
# The final `build` job builds them quickly after merging the shards.
UNSHARDED_PROOFS = frozenset(
    {
        "EthLib.Proofs",
        "EthLib.Cryptography.Proofs",
        "EthLib.Consensus.Proofs",
    }
)

# `PythonConversions` owns these proof modules, which `Exports` builds in stage 1.
SPEC_EXPORTS_PROOF_MODULES = frozenset(
    {"EthLib.Base.Proofs.Exports.PyValue", "EthLib.Base.Proofs.HexDigits"}
)

# The owner of each other proof module: the first entry whose prefix starts the name of the module.
# The `build` job builds the Engine proofs, and each other owner is a shard of the proof build.
OWNERS = (
    ("EthLib.Engine.Proofs", "build"),
    ("EthLib.Base.Proofs", "base-ser-net"),
    ("EthLib.Serialization.Proofs", "base-ser-net"),
    ("EthLib.Networking.Proofs", "base-ser-net"),
    ("EthLib.Cryptography.Proofs", "crypto-core"),
    ("EthLib.Execution.Proofs", "execution"),
    ("EthLib.Consensus.Proofs.ForkChoice", "consensus-forkchoice"),
    ("EthLib.Consensus.Proofs.DirectSafety", "consensus-forkchoice"),
    ("EthLib.Consensus.Proofs", "consensus-rest"),
)

SHARDS = tuple(dict.fromkeys(owner for _, owner in OWNERS if owner != "build"))

# The archive of the packages that the leanVM export reaches, which only the Python extension links.
# It has an artifact of its own, so the proof shards do not download it with `spec-exports`.
LEANVM_DEPS = Path("lib/libEthLib_LeanSphincsDeps.a")


def direct_imports(root: Path, module: str) -> list[str]:
    """The direct `EthLib.*` imports of one Lean module, in source order."""
    path = root / Path(*module.split(".")).with_suffix(".lean")
    return [
        m
        for m in imports(path.read_text(encoding="utf-8"))
        if m == "EthLib" or m.startswith("EthLib.")
    ]


def shard_targets(root: Path, shard: str) -> list[str]:
    """The Lake module targets that one proof shard builds."""
    if shard not in SHARDS:
        raise ValueError(f"unknown proof shard: {shard}")
    targets: list[str] = []

    # The targets of a shard are the modules it owns that an umbrella imports.
    def gather(umbrella: str) -> None:
        for module in direct_imports(root, umbrella):
            if module in UNSHARDED_PROOFS:
                gather(module)
            elif owner_of_module(module) == shard:
                targets.append(module)

    gather("EthLib.Proofs")
    return targets


def owner_of_module(module: str) -> str:
    """The unique build stage or proof shard that owns artifacts for `module`."""
    if module in SPEC_EXPORTS_PROOF_MODULES:
        return "spec-exports"
    if module in UNSHARDED_PROOFS:
        return "build"
    return next((owner for prefix, owner in OWNERS if module.startswith(prefix)), "spec-exports")


def module_of_artifact(rel: Path) -> str | None:
    """The EthLib Lean module name for a file under `lib/lean/` or `ir/`, or `None`."""
    parts = rel.parts
    if len(parts) >= 3 and parts[0] == "lib" and parts[1] == "lean":
        sub = parts[2:]
    elif len(parts) >= 2 and parts[0] == "ir":
        sub = parts[1:]
    else:
        return None
    if not sub or sub[0].split(".")[0] != "EthLib":
        return None
    stem = sub[-1].split(".", 1)[0]
    return ".".join((*sub[:-1], stem))


def is_setup_artifact(path: Path) -> bool:
    """Whether a build file embeds runner-specific paths and must not be staged."""
    name = path.name
    return name.endswith(".setup.json") or name.endswith(".irsetup.json")


def stage_owner(build_dir: Path, out_dir: Path, owner: str) -> int:
    """Copy every build artifact owned by `owner` into `out_dir`, returning the file count."""
    if out_dir.exists():
        shutil.rmtree(out_dir)
    out_dir.mkdir(parents=True)
    copied = 0
    for path in sorted(build_dir.rglob("*")):
        if path.is_dir() or is_setup_artifact(path):
            continue
        rel = path.relative_to(build_dir)
        if rel.parts[0] == "bin":
            continue
        module = module_of_artifact(rel)
        if rel == LEANVM_DEPS:
            file_owner = "leanvm-deps"
        elif module is None:
            # Other non-module files (static libraries, metadata) belong to `spec-exports`.
            file_owner = "spec-exports" if rel.parts[0] in ("lib", "ir") else None
        else:
            file_owner = owner_of_module(module)
        if file_owner != owner:
            continue
        dest = out_dir / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(path, dest)
        copied += 1
    return copied


def matrix_shards(workflow: str) -> list[str] | None:
    """The shards that the matrix of the proof build lists, in order, or None without a matrix."""
    match = MATRIX.search(workflow)
    if match is None:
        return None
    return re.findall(r"- ([\w-]+)", match.group(2))


def check_partition(root: Path) -> list[str]:
    """Check that each proof module has one owner, each shard has targets and CI runs each shard."""
    problems: list[str] = []
    workflow = root / WORKFLOW
    matrix = matrix_shards(workflow.read_text(encoding="utf-8")) if workflow.is_file() else None
    if matrix is None:
        problems.append(f"{WORKFLOW} has no shard matrix")
    # The order of a matrix does not matter to CI.
    elif sorted(matrix) != sorted(SHARDS):
        problems.append(
            f"the shard matrix of {WORKFLOW} lists {sorted(matrix)}, expected {sorted(SHARDS)}"
        )
    seen_targets: dict[str, str] = {}
    for shard in SHARDS:
        targets = shard_targets(root, shard)
        if not targets:
            problems.append(f"shard {shard} has no targets")
        for target in targets:
            if target in seen_targets:
                problems.append(
                    f"target {target} listed in both {seen_targets[target]} and {shard}"
                )
            seen_targets[target] = shard
    ethlib_dir = root / "EthLib"
    if ethlib_dir.is_dir():
        for lean in sorted(ethlib_dir.rglob("*.lean")):
            module = ".".join(lean.relative_to(root).with_suffix("").parts)
            owner = owner_of_module(module)
            if (
                ".Proofs" in module
                and owner == "spec-exports"
                and module not in SPEC_EXPORTS_PROOF_MODULES
            ):
                problems.append(f"proof module {module} fell through to spec-exports")
    return problems


def main(argv: list[str] | None = None) -> int:
    """CLI entry point for listing shard targets, staging artifacts and checking the partition."""
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)

    p_targets = sub.add_parser("targets", help="print Lake targets for one proof shard")
    p_targets.add_argument("shard", choices=SHARDS)
    p_targets.add_argument("--root", type=Path, default=ROOT)

    p_stage = sub.add_parser(
        "stage", help="copy one owner's build artifacts to an output directory"
    )
    p_stage.add_argument("owner", choices=("spec-exports", "leanvm-deps", *SHARDS))
    p_stage.add_argument("--build-dir", type=Path, default=ROOT / ".lake" / "build")
    p_stage.add_argument("--out-dir", type=Path, required=True)

    p_check = sub.add_parser("check", help="verify that shards are disjoint and cover all proofs")
    p_check.add_argument("--root", type=Path, default=ROOT)

    args = parser.parse_args(argv)
    if args.command == "targets":
        print(" ".join(shard_targets(args.root, args.shard)))
        return 0
    if args.command == "stage":
        count = stage_owner(args.build_dir, args.out_dir, args.owner)
        print(f"staged {count} files for {args.owner}")
        return 0
    problems = check_partition(args.root)
    for problem in problems:
        print(f"proof_shards: {problem}", file=sys.stderr)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
