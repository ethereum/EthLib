#!/usr/bin/env bash
# Build test and release wheels in turn without cleaning build/, and check what each one holds.
# CI supplies prebuilt Lean objects so a rebuild cannot hide a stale extension.
set -euo pipefail
# A Lake run rewrites the archive of leanVM's packages, which relinks every build.
if [ "${ETHLIB_SKIP_LAKE:-}" != 1 ]; then
  echo "set ETHLIB_SKIP_LAKE=1 and supply prebuilt Lean objects" >&2
  exit 1
fi
cd "$(dirname "$0")/.."
work_dir="$(mktemp -d)"
trap 'rm -rf "$work_dir"' EXIT
python="$(uv python find 3.12)"

for mode in test release test; do
  if [ "$mode" = test ]; then
    export ETHLIB_TEST_EXPORTS=1
  else
    unset ETHLIB_TEST_EXPORTS
  fi
  # Both modes produce the same wheel name.
  dest="$(mktemp -d "$work_dir/$mode.XXXXXX")"
  uv build --wheel --python "$python" --out-dir "$dest"

  # Each import must load this wheel, even when the checkout has an editable install.
  "$python" -I -S - "$dest" "$mode" <<'PY'
from pathlib import Path
import sys
from zipfile import ZipFile

dest = Path(sys.argv[1]).resolve()
test = sys.argv[2] == "test"
(wheel,) = dest.glob("*.whl")
with ZipFile(wheel) as archive:
    archive.extractall(dest)
sys.path.insert(0, str(dest))
from ethlib.cryptography import _native

extension = Path(_native.__file__).resolve()
assert extension.is_relative_to(dest), extension
assert (extension.parent / "_native.pyi").is_file(), "missing public stub"
module = sys.modules.get("ethlib.cryptography._test_exports")
stub = (extension.parent / "_test_exports.pyi").is_file()
print(f"{sys.argv[2]} wheel has test module={module is not None}, test stub={stub}")
assert (module is not None) == test, "wrong test module for this wheel"
assert stub == test, "wrong test stub for this wheel"

sys.path.append("bindings/python/tests")
from json_values import as_list, as_str, load

methods = as_list(load(Path("bindings/contract/test_exports.json")), "methods")
assert methods, "empty test contract"
for entry in methods:
    name = as_str(entry, "method")
    assert not hasattr(_native, name), name
    if test:
        assert callable(getattr(module, name)), name
PY
done
