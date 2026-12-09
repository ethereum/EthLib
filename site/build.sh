#!/usr/bin/env bash
# Build the site of the specification from the current checkout.
#
# 1. Build the library and its proofs, which writes the `.olean` and `.ilean` files.
# 2. Extract every module of EthLib from those files into `site/.build/data`.
# 3. Turn the extracted modules into the pages of the model, in `site/.build/model`.
# 4. Check the types of the front end, render the pages with Astro, and index them for search
#    with Pagefind, into `site/dist`.
#
# Environment:
#   SITE_SKIP_LAKE=1   the library is already built, as on CI;
#   SITE_NO_CAP=1      no memory cap, where no systemd user session exists, as on CI;
#   SITE_BASE_URL      the published site of the base branch, whose statements step 3 compares;
#   SITE_BASE, PUBLIC_SITE_ROOT, PUBLIC_SITE_VERSION   where this build is published.
set -euo pipefail
cd "$(dirname "$0")/.."

# The library and the roots of the proofs, as `lakefile.lean` lists them.
# `model.py` fails if a tracked module is missing, so a new root cannot drop pages silently.
mapfile -t proofs < <(grep -o '`EthLib[A-Za-z.]*\.Proofs\b' lakefile.lean | tr -d '`' | sort -u)
roots=(EthLib "${proofs[@]}")

cap=()
if [ -z "${SITE_NO_CAP:-}" ]; then
  cap=(systemd-run --user --scope --quiet --slice=ethlib-builds.slice -p MemoryMax=24G -p MemorySwapMax=0 --)
fi
if [ -z "${SITE_SKIP_LAKE:-}" ]; then
  "${cap[@]}" env LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-6}" lake build "${roots[@]}"
fi

rm -rf site/.build site/dist
"${cap[@]}" lake env lean --run site/extract/Extract.lean site/.build/data EthLib "${roots[@]}"

base=()
if [ -n "${SITE_BASE_URL:-}" ]; then
  # A base branch with no published site yet gives no comparison.
  if curl -fsSL --retry 3 -o site/.build/base.json.gz "${SITE_BASE_URL%/}/statements.json.gz"; then
    base=(--base site/.build/base.json.gz)
  else
    echo "No statements at $SITE_BASE_URL, so the build compares nothing."
  fi
fi
"${cap[@]}" python3 site/model.py site/.build/data site/.build/model "${base[@]}"

cd site
[ -d node_modules ] || npm ci --no-audit --no-fund
# The types of the front end, under TypeScript's strictest settings.
npm run --silent check
SITE_MODEL="$PWD/.build/model" npm run --silent build
# The commit of this build, its statements for the builds that compare with it, and the digests
# of its pages for the previews that leave out the pages it shares.
cp .build/model/build.json .build/model/statements.json.gz .build/model/pages.json dist/
