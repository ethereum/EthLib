/* leanSPHINCS wrappers around the `eth_leansphincs_*` Lean exports. */
#include "wrappers.h"

/* ---- Lean externs ----------------------------------------------------- */

/* Each export consumes its object arguments, so the caller never releases them. */

extern lean_object*
eth_leansphincs_verify(
  lean_object* public_key,
  lean_object* message,
  lean_object* signature
);

/* ---- Wrappers --------------------------------------------------------- */

PyObject*
py_leansphincs_verify(
  PyObject* self,
  PyObject* args
) {
  PyObject *pk_obj, *msg_obj, *sig_obj;
  if (!PyArg_ParseTuple(args, "OOO", &pk_obj, &msg_obj, &sig_obj)) return NULL;
  if (!PyBytes_Check(pk_obj)) {
    PyErr_SetString(PyExc_TypeError, "public_key must be bytes");
    return NULL;
  }
  if (!PyBytes_Check(msg_obj)) {
    PyErr_SetString(PyExc_TypeError, "message must be bytes");
    return NULL;
  }
  if (!PyBytes_Check(sig_obj)) {
    PyErr_SetString(PyExc_TypeError, "signature must be bytes");
    return NULL;
  }
  /* Lengths are checked in Lean, which names the bad input. */
  lean_object* res = eth_leansphincs_verify(
    mk_bytearray((const uint8_t*) PyBytes_AS_STRING(pk_obj), PyBytes_GET_SIZE(pk_obj)),
    mk_bytearray((const uint8_t*) PyBytes_AS_STRING(msg_obj), PyBytes_GET_SIZE(msg_obj)),
    mk_bytearray((const uint8_t*) PyBytes_AS_STRING(sig_obj), PyBytes_GET_SIZE(sig_obj)));
  return except_into_pybool(res, BINDING_ERROR);
}
