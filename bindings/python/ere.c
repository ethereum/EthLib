/* Ere wrappers around the `eth_ere_*` Lean exports. */
#include "wrappers.h"

extern lean_object* eth_ere_decode(lean_object* args);
extern lean_object* eth_ere_file_name(lean_object* args);
extern lean_object* eth_ere_encode(lean_object* args);
extern lean_object* eth_ere_accumulator_root(lean_object* args);

PyObject*
py_ere_decode(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_ere_decode, args, 1, ERE_ERROR);
}

PyObject*
py_ere_file_name(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_ere_file_name, args, 2, ERE_ERROR);
}

PyObject*
py_ere_encode(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_ere_encode, args, 4, ERE_ERROR);
}

PyObject*
py_ere_accumulator_root(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_ere_accumulator_root, args, 1, ERE_ERROR);
}
