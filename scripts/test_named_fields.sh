#!/usr/bin/env bash
# The named-field check must report the anonymous constructors of
# scripts/NamedFieldsTest.lean whose line ends with `-- reported`, and no other:
# not those in a proof, a tactic block, a pattern, a comment or a string, and
# not the exempt structures, classes and propositions.
# Run from anywhere.
set -uo pipefail
cd "$(dirname "$0")/.." || exit 1
WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT

# With ETHLIB_PREBUILT=1, the caller has built the tool already, as CI does.
if [ "${ETHLIB_PREBUILT:-0}" != "1" ]; then
  if ! lake build --wfail named-fields >"$WORK/build" 2>&1; then
    echo "FAIL: the tool does not build"; cat "$WORK/build"; exit 1
  fi
fi

FIXTURE=scripts/NamedFieldsTest.lean
grep -n -- '-- reported$' "$FIXTURE" | cut -d: -f1 >"$WORK/expected"
uv run --no-project --python 3.12 python scripts/check_named_fields.py "$FIXTURE" >"$WORK/out" 2>&1
code=$?
grep -oE "^$FIXTURE:[0-9]+:" "$WORK/out" | cut -d: -f2 >"$WORK/found"
if [ "$code" -eq 1 ] && diff -u "$WORK/expected" "$WORK/found"; then
  echo "ok:   the check reports exactly the marked constructors"
else
  echo "FAIL: the check reports other lines (exit $code)"; cat "$WORK/out"; exit 1
fi
