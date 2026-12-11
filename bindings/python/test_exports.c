/* The module `ethlib.cryptography._test_exports`, which only the tests use.
 *
 * `setup.py` compiles this file and links the Lean exports that it calls only when
 * `ETHLIB_TEST_EXPORTS=1`, so no wheel of the release holds it.
 *
 * Its methods run consensus exports with the stand-in for STARK proofs of the PQ vectors:
 * each proof is the leanXMSS signatures of its statements, end to end.
 * That stand-in is no STARK, so the package never calls these methods. */
#include "wrappers.h"
#include "test_docstrings.h"

/* ---- Lean externs ----------------------------------------------------- */

/* The root of these exports, a module of the library `LeanVMExports`. */
extern lean_object*
runtime_initialize_EthLib_EthLib_Engine_Exports_PyspecStark(
  uint8_t builtin
);

/* Each export consumes its object arguments, so the caller never releases them. */
extern lean_object* eth_consensus_pyspec_stark_process_operation(lean_object* args);
extern lean_object* eth_consensus_pyspec_stark_state_transitions(lean_object* args);
extern lean_object* eth_consensus_pyspec_stark_fork_choice(lean_object* args);
extern lean_object* eth_consensus_pyspec_stark_gossip_validation(lean_object* args);

/* ---- Wrappers --------------------------------------------------------- */

static PyObject*
py_consensus_pyspec_stark_process_operation(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(
    eth_consensus_pyspec_stark_process_operation, args, 8, TRANSITION_ERROR);
}

static PyObject*
py_consensus_pyspec_stark_state_transitions(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(
    eth_consensus_pyspec_stark_state_transitions, args, 6, TRANSITION_ERROR);
}

static PyObject*
py_consensus_pyspec_stark_fork_choice(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_consensus_pyspec_stark_fork_choice, args, 7, FORK_CHOICE_ERROR);
}

static PyObject*
py_consensus_pyspec_stark_gossip_validation(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(
    eth_consensus_pyspec_stark_gossip_validation, args, 10, FORK_CHOICE_ERROR);
}

/* ---- Module --------------------------------------------------------- */

static PyMethodDef test_methods[] = {
  {"consensus_pyspec_stark_process_operation", py_consensus_pyspec_stark_process_operation,
   METH_VARARGS, DOC_consensus_pyspec_stark_process_operation},
  {"consensus_pyspec_stark_state_transitions", py_consensus_pyspec_stark_state_transitions,
   METH_VARARGS, DOC_consensus_pyspec_stark_state_transitions},
  {"consensus_pyspec_stark_fork_choice", py_consensus_pyspec_stark_fork_choice, METH_VARARGS,
   DOC_consensus_pyspec_stark_fork_choice},
  {"consensus_pyspec_stark_gossip_validation", py_consensus_pyspec_stark_gossip_validation,
   METH_VARARGS, DOC_consensus_pyspec_stark_gossip_validation},
  {NULL, NULL, 0, NULL},
};

static struct PyModuleDef test_moduledef = {
  PyModuleDef_HEAD_INIT,
  "ethlib.cryptography._test_exports", /* m_name */
  "Exports with the STARK stand-in of the PQ vectors, for the tests only.", /* m_doc */
  -1, /* m_size — global state */
  test_methods,
  NULL, NULL, NULL, NULL,
};

int
test_exports_initialize(void) {
  lean_object* res = runtime_initialize_EthLib_EthLib_Engine_Exports_PyspecStark(1);
  if (lean_io_result_is_ok(res)) {
    lean_dec_ref(res);
    return 0;
  }
  lean_io_result_show_error(res);
  lean_dec(res);
  PyErr_SetString(PyExc_RuntimeError, "failed to initialize the exports of the tests");
  return -1;
}

int
test_exports_register(void) {
  PyObject* m = PyModule_Create(&test_moduledef);
  if (!m) return -1;
#ifdef Py_GIL_DISABLED
  /* The same holds as for the extension module: no two threads share a Lean object. */
  PyUnstable_Module_SetGIL(m, Py_MOD_GIL_NOT_USED);
#endif
  /* No file holds the module, so an import finds it only in `sys.modules`.
   * So an import of it works only once the extension module has loaded. */
  int rc = PyDict_SetItemString(PyImport_GetModuleDict(), "ethlib.cryptography._test_exports", m);
  Py_DECREF(m);
  return rc;
}
