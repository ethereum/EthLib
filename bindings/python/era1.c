/* Era1 wrappers around the `eth_era1_*` Lean exports. */
#include "wrappers.h"

extern lean_object* eth_era1_decode(lean_object* args);
extern lean_object* eth_era1_encode(lean_object* args);
extern lean_object* eth_era1_accumulator_root(lean_object* args);

PyObject*
py_era1_decode(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_era1_decode, args, 1, ERA1_ERROR);
}

PyObject*
py_era1_encode(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_era1_encode, args, 4, ERA1_ERROR);
}

PyObject*
py_era1_accumulator_root(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_era1_accumulator_root, args, 1, ERA1_ERROR);
}
