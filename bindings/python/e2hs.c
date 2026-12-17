/* E2HS wrappers around the `eth_e2hs_*` Lean exports. */
#include "wrappers.h"

extern lean_object* eth_e2hs_decode(lean_object* args);
extern lean_object* eth_e2hs_file_name(lean_object* args);
extern lean_object* eth_e2hs_encode(lean_object* args);

PyObject*
py_e2hs_decode(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_e2hs_decode, args, 1, E2HS_ERROR);
}

PyObject*
py_e2hs_file_name(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_e2hs_file_name, args, 2, E2HS_ERROR);
}

PyObject*
py_e2hs_encode(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_e2hs_encode, args, 3, E2HS_ERROR);
}
