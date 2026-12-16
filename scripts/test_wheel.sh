#!/usr/bin/env bash
# Run the vector suites against an installed wheel, then check the pinned vectors.
# cibuildwheel runs it with the path of the project, in an environment where the wheel is installed.
#
# The suites rewrite every vector case, so they run on a copy of the tests.
# The copy holds no `ethlib` package, so the tests import the installed wheel.
# The slow cases stay skipped, as in CI.
set -euo pipefail

project="$1"
work_dir="$(mktemp -d)"
trap 'rm -rf "$work_dir"' EXIT

mkdir -p "$work_dir/bindings/python"
cp -R "$project/tests" "$work_dir/tests"
cp -R "$project/bindings/python/tests" "$work_dir/bindings/python/tests"
# The rejection tests read Lean error declarations and the KZG tests read the trusted setup.
cp -R "$project/EthLib" "$work_dir/EthLib"
# The contract tests compare the method table with the C wrappers.
cp -R "$project/bindings/contract" "$work_dir/bindings/contract"
cp "$project"/bindings/python/*.c "$work_dir/bindings/python/"
# The archive helper of the tests and the vector check load the fetcher from the scripts folder.
mkdir -p "$work_dir/scripts"
cp "$project/scripts/fetch_archives.py" "$work_dir/scripts/"
# The pytest settings of the project are in pyproject.toml.
cp "$project/pyproject.toml" "$work_dir/pyproject.toml"

cd "$work_dir"
python -c "import ethlib, sys; print('testing', ethlib.__file__, 'with Python', sys.version)"
# A release wheel holds no module of the tests.
# The test module's exports run the PQ vectors with a stand-in for STARKs.
# An extension built for the CI suites holds it on purpose, so only a release wheel is checked.
if [ "${ETHLIB_TEST_EXPORTS:-}" != "1" ]; then
  python - <<'EOF'
import sys
from pathlib import Path

from ethlib.cryptography import _native

assert "ethlib.cryptography._test_exports" not in sys.modules, "the wheel holds the test exports"
assert not (Path(_native.__file__).parent / "_test_exports.pyi").exists(), "the wheel holds a stub"
EOF
fi
python -m pytest -p no:cacheprovider
python tests/cryptography/check_vectors.py
