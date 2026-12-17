/* Header proof wrappers around the `eth_history_*` Lean exports. */
#include "wrappers.h"

extern lean_object* eth_history_frozen_accumulator_root(lean_object* args);
extern lean_object* eth_history_check_mainnet_epoch_roots(lean_object* args);
extern lean_object* eth_history_verify_header_proof(lean_object* args);
extern lean_object* eth_history_verify_ere_proof(lean_object* args);
extern lean_object* eth_history_verify_e2hs_proof(lean_object* args);
extern lean_object* eth_history_check_epoch_root(lean_object* args);

PyObject*
py_history_frozen_accumulator_root(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_history_frozen_accumulator_root, args, 1, HEADER_PROOF_ERROR);
}

PyObject*
py_history_check_mainnet_epoch_roots(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_history_check_mainnet_epoch_roots, args, 1, HEADER_PROOF_ERROR);
}

PyObject*
py_history_verify_header_proof(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_history_verify_header_proof, args, 7, HEADER_PROOF_ERROR);
}

PyObject*
py_history_verify_ere_proof(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_history_verify_ere_proof, args, 6, HEADER_PROOF_ERROR);
}

PyObject*
py_history_verify_e2hs_proof(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_history_verify_e2hs_proof, args, 6, HEADER_PROOF_ERROR);
}

PyObject*
py_history_check_epoch_root(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_history_check_epoch_root, args, 3, HEADER_PROOF_ERROR);
}
