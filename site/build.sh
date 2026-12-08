#!/usr/bin/env bash
# Build the specification site from the current checkout.
#
# 1. `lake build` the roots, which writes the `.olean` and `.ilean` files of every module.
# 2. Extract every module under the prefix from those files into `site/.build/data`.
# 3. Render one page per module into `site/.build/dist`.
#
# Usage: site/build.sh [prefix [root ...]]; the default is `EthLib.Base` and its proofs.
# Set SITE_NO_CAP=1 where no systemd user session exists, such as on CI.
set -euo pipefail
cd "$(dirname "$0")/.."
prefix="${1:-EthLib.Base}"
shift || true
roots=("$@")
if [ ${#roots[@]} -eq 0 ]; then
  roots=("$prefix" "$prefix.Proofs")
fi
cap=()
if [ -z "${SITE_NO_CAP:-}" ]; then
  cap=(systemd-run --user --scope --quiet --slice=ethlib-builds.slice -p MemoryMax=32G -p MemorySwapMax=0)
fi
"${cap[@]}" lake build "${roots[@]}"
rm -rf site/.build/data site/.build/dist
"${cap[@]}" lake env lean --run site/extract/Extract.lean site/.build/data "$prefix" "${roots[@]}"
python3 site/build.py
