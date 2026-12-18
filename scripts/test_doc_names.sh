#!/usr/bin/env bash
# `doc-names` must find the declarations, namespaces and modules that
# scripts/DocNamesTest declares, with their modules, a private theorem
# included. The document check must then pass the files that declare a
# name, and fail on a swapped file, on a file given for a namespace that
# declares nothing in it, and on a missing name.
# Run from anywhere.
set -uo pipefail
cd "$(dirname "$0")/.." || exit 1
FAIL=0
WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT

# With ETHLIB_PREBUILT=1, the caller has built these targets already, as CI does.
if [ "${ETHLIB_PREBUILT:-0}" != "1" ]; then
  if ! lake build --wfail DocNamesTest doc-names >"$WORK/build" 2>&1; then
    echo "FAIL: the fixtures or the tool do not build"; cat "$WORK/build"; exit 1
  fi
fi

TOOL="$PWD/.lake/build/bin/doc-names"

# What the tool prints for each name: the name, the module and the kind.
printf '%s\n' Json.read read_le_one Json DocNamesTest.Other missing_name \
  | lake env "$TOOL" DocNamesTest >"$WORK/out" 2>"$WORK/err"
TAB=$'\t'
sed "s/ | /$TAB/g" >"$WORK/expected" <<'END'
Json.read | DocNamesTest.Json | declaration
read_le_one | DocNamesTest.Json | declaration
Json | DocNamesTest.Json | module
Json | DocNamesTest.Json | namespace
DocNamesTest.Other | DocNamesTest.Other | module
DocNamesTest.Other | DocNamesTest.Other | namespace
END
if diff -u "$WORK/expected" "$WORK/out"; then
  echo "ok:   the tool finds each declaration, namespace and module, with its module"
else
  echo "FAIL: the tool prints other lines"; cat "$WORK/err"; FAIL=1
fi

# A repository with the three top documents, which the check reads.
check() {
  local text=$1
  rm -rf "$WORK/repo"
  mkdir -p "$WORK/repo"
  printf '%s\n' "$text" >"$WORK/repo/SOUNDNESS.md"
  : >"$WORK/repo/README.md"
  : >"$WORK/repo/ARCHITECTURE.md"
  git -C "$WORK/repo" init -q
  lake env uv run --no-project --python 3.12 python scripts/check_doc_names.py \
    --root "$WORK/repo" --modules DocNamesTest --resolver "$TOOL" DocNamesTest >"$WORK/out" 2>"$WORK/err"
}

expect() {
  local what=$1 text=$2 code=$3 expected=$4
  check "$text"
  local got=$?
  if [ "$got" = "$code" ] && [ "$(cat "$WORK/out")" = "$expected" ]; then
    echo "ok:   $what"
  else
    echo "FAIL: $what (exit $got, expected $code)"; cat "$WORK/out" "$WORK/err"; FAIL=1
  fi
}

expect "the files that declare each name pass" \
  'They are `Json.read_eq_zero` (`Json.lean`), (`read_le_one`, `DocNamesTest/Json.lean`), `Json` (`Json.lean`) and `write` in `Other.lean`.' \
  0 ''

expect "two names after \"in\" pass with their own files" \
  '(`read_eq_zero` in `Json.lean`, `write` in `Other.lean`)' 0 ''

expect "two names after \"in\" fail with swapped files" \
  '(`read_eq_zero` in `Other.lean`, `write` in `Json.lean`)' 1 \
  'SOUNDNESS.md:1: `read_eq_zero` is not declared in `Other.lean`
SOUNDNESS.md:1: `write` is not declared in `Json.lean`'

expect "a namespace fails with a file that declares nothing in it" \
  '`DocNamesTest.Json` (`Bogus.lean`) and `Json` (`Other.lean`)' 1 \
  'SOUNDNESS.md:1: `DocNamesTest.Json` is not declared in `Bogus.lean`
SOUNDNESS.md:1: `Json` is not declared in `Other.lean`'

expect "a missing name fails" 'It cites `missing_eq_zero`.' 1 \
  'SOUNDNESS.md:1: `missing_eq_zero` names no declaration, namespace or module'

exit "$FAIL"
