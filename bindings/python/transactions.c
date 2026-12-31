/* Transaction wrappers around the `eth_tx_*` Lean exports.
 *
 * The checks, the settlement and the run take and return typed values, which the converter
 * passes. */
#include "wrappers.h"

/* ---- Lean externs ----------------------------------------------------- */

/* Each export consumes its object arguments, so the caller never releases them. */

extern lean_object*
eth_tx_type(
  lean_object* fork,
  lean_object* tx
);

extern lean_object*
eth_tx_hash(
  lean_object* fork,
  lean_object* tx
);

extern lean_object*
eth_personal_digest(
  lean_object* message
);

extern lean_object*
eth_tx_network_check(
  lean_object* fork,
  lean_object* network
);

extern lean_object*
eth_tx_elided_check(
  lean_object* fork,
  lean_object* network
);

extern lean_object*
eth_tx_recover_sender(
  lean_object* fork,
  lean_object* tx
);

extern lean_object*
eth_tx_intrinsic_gas(
  lean_object* fork,
  lean_object* tx
);

extern lean_object*
eth_tx_check(
  lean_object* args
);

extern lean_object*
eth_tx_check_in_block(
  lean_object* args
);

extern lean_object*
eth_tx_check_frame_in_block(
  lean_object* args
);

extern lean_object*
eth_tx_admit_to_pool(
  lean_object* args
);

extern lean_object*
eth_tx_run(
  lean_object* args
);

extern lean_object*
eth_tx_trace_eip3155(
  lean_object* args
);

extern lean_object*
eth_state_test(
  lean_object* args
);

extern lean_object*
eth_t8n(
  lean_object* args
);

extern lean_object*
eth_tx_settle(
  lean_object* args
);

/* ---- Wrappers --------------------------------------------------------- */

/* Read a fork name and the bytes of a transaction, as Lean byte arrays.
 *
 * It returns 0 with a TypeError set when an argument has the wrong type. */
static int
parse_fork_and_tx(
  PyObject* fork_obj,
  PyObject* tx_obj,
  lean_object** fork,
  lean_object** tx
) {
  if (!PyUnicode_Check(fork_obj)) {
    PyErr_SetString(PyExc_TypeError, "fork must be str");
    return 0;
  }
  if (!PyBytes_Check(tx_obj)) {
    PyErr_SetString(PyExc_TypeError, "tx must be bytes");
    return 0;
  }
  Py_ssize_t len;
  const char* utf8 = PyUnicode_AsUTF8AndSize(fork_obj, &len);
  if (!utf8) return 0;
  *fork = mk_bytearray((const uint8_t*) utf8, len);
  *tx = mk_bytearray((const uint8_t*) PyBytes_AS_STRING(tx_obj), PyBytes_GET_SIZE(tx_obj));
  return 1;
}

/* Read the two arguments `(fork, tx)`. */
static int
parse_args(
  PyObject* args,
  lean_object** fork,
  lean_object** tx
) {
  PyObject *fork_obj, *tx_obj;
  if (!PyArg_ParseTuple(args, "OO", &fork_obj, &tx_obj)) return 0;
  return parse_fork_and_tx(fork_obj, tx_obj, fork, tx);
}

PyObject*
py_tx_type(
  PyObject* self,
  PyObject* args
) {
  lean_object *fork, *tx;
  if (!parse_args(args, &fork, &tx)) return NULL;
  return except_into_pyint(eth_tx_type(fork, tx), TRANSACTION_ERROR);
}

PyObject*
py_tx_hash(
  PyObject* self,
  PyObject* args
) {
  lean_object *fork, *tx;
  if (!parse_args(args, &fork, &tx)) return NULL;
  return except_into_pybytes(eth_tx_hash(fork, tx), TRANSACTION_ERROR);
}

PyObject*
py_personal_digest(
  PyObject* self,
  PyObject* args
) {
  PyObject* message_obj;
  if (!PyArg_ParseTuple(args, "O", &message_obj)) return NULL;
  lean_object* message;
  if (parse_bytes(message_obj, "message", &message)) return NULL;
  /* The export is total, and returns the digest itself.
   * The helper copies the digest into `bytes` and frees it. */
  return pybytes_of_bytearray(eth_personal_digest(message));
}

PyObject*
py_tx_recover_sender(
  PyObject* self,
  PyObject* args
) {
  lean_object *fork, *tx;
  if (!parse_args(args, &fork, &tx)) return NULL;
  return except_into_pybytes(eth_tx_recover_sender(fork, tx), TRANSACTION_ERROR);
}

PyObject*
py_tx_intrinsic_gas(
  PyObject* self,
  PyObject* args
) {
  lean_object *fork, *tx;
  if (!parse_args(args, &fork, &tx)) return NULL;
  return except_into_pyint(eth_tx_intrinsic_gas(fork, tx), TRANSACTION_ERROR);
}

PyObject*
py_tx_check(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_tx_check, args, 3, TRANSACTION_ERROR);
}

PyObject*
py_tx_check_in_block(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_tx_check_in_block, args, 9, TRANSACTION_ERROR);
}

PyObject*
py_tx_check_frame_in_block(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_tx_check_frame_in_block, args, 10, TRANSACTION_ERROR);
}

PyObject*
py_tx_admit_to_pool(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_tx_admit_to_pool, args, 4, TRANSACTION_ERROR);
}

PyObject*
py_tx_run(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_tx_run, args, 5, TRANSACTION_ERROR);
}

PyObject*
py_tx_trace_eip3155(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_tx_trace_eip3155, args, 5, TRANSACTION_ERROR);
}

PyObject*
py_state_test(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_state_test, args, 2, TRANSACTION_ERROR);
}

PyObject*
py_t8n(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_t8n, args, 6, TRANSACTION_ERROR);
}

PyObject*
py_tx_settle(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_tx_settle, args, 5, TRANSACTION_ERROR);
}

PyObject*
py_tx_network_check(
  PyObject* self,
  PyObject* args
) {
  lean_object *fork, *network;
  if (!parse_args(args, &fork, &network)) return NULL;
  return except_into_pybytes(eth_tx_network_check(fork, network), TRANSACTION_ERROR);
}

PyObject*
py_tx_elided_check(
  PyObject* self,
  PyObject* args
) {
  lean_object *fork, *network;
  if (!parse_args(args, &fork, &network)) return NULL;
  return except_into_pybytes(eth_tx_elided_check(fork, network), TRANSACTION_ERROR);
}
