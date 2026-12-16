#!/usr/bin/env bash
# Check that a project can keep its own rule for shared libraries when it requires EthLib.
set -euo pipefail
cd "$(dirname "$0")/.."
work_dir="$(mktemp -d)"
trap 'rm -rf "$work_dir"' EXIT
ln -s "$PWD" "$work_dir/EthLib"
cp lean-toolchain "$work_dir"
cd "$work_dir"

# The library has no imports, so its build needs no guest data from leanVM.
echo 'module' > Probe.lean
cat > lakefile.lean <<'LEAN'
import Lake
open Lake DSL System

package Downstream where
  packagesDir := "EthLib/.lake/packages"

require EthLib from "EthLib" with NameMap.empty.insert `disableStatementShared "1"

lean_lib Probe

@[«library_facet»] def customShared : LibraryFacetDecl :=
  ⟨LeanLib.sharedFacet, mkFacetJobConfig fun (lib : LeanLib) => do
    if lib.name == `Probe then
      IO.FS.writeFile (lib.pkg.dir / "custom-rule-ran") ""
    LeanLib.sharedFacetConfig.run lib⟩
LEAN

# Lake's default rule builds the same library, so success alone cannot distinguish the two.
MATHLIB_NO_CACHE_ON_UPDATE=1 lake build --wfail Probe:shared
if [ ! -f custom-rule-ran ]; then
  echo "EthLib replaced the downstream shared rule" >&2
  exit 1
fi
