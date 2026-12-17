/* Python wrappers of the parameter readers and the error codes of the execution JSON-RPC API. */
#include "wrappers.h"

/* ---- Lean externs ----------------------------------------------------- */

extern lean_object*
eth_rpc_read_param(
  lean_object* args
);

extern lean_object*
eth_rpc_error_groups(
  lean_object* args
);

extern lean_object*
eth_rpc_pruned_history_unavailable(
  lean_object* args
);

extern lean_object*
eth_rpc_serve(
  lean_object* args
);

extern lean_object*
eth_rpc_serve_filters(
  lean_object* args
);

extern lean_object*
eth_rpc_serve_testing(
  lean_object* args
);

extern lean_object*
eth_rpc_serve_pool(
  lean_object* args
);

extern lean_object*
eth_rpc_serve_subscriptions(
  lean_object* args
);

extern lean_object*
eth_rpc_encode_block_access_list(
  lean_object* args
);

extern lean_object*
eth_rpc_apply_overrides(
  lean_object* args
);

/* ---- Wrappers --------------------------------------------------------- */

PyObject*
py_rpc_read_param(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_rpc_read_param, args, 2, RPC_ERROR);
}

PyObject*
py_rpc_error_groups(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_rpc_error_groups, args, 0, RPC_ERROR);
}

PyObject*
py_rpc_pruned_history_unavailable(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_rpc_pruned_history_unavailable, args, 0, RPC_ERROR);
}

PyObject*
py_rpc_serve(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_rpc_serve, args, 3, RPC_ERROR);
}

PyObject*
py_rpc_serve_filters(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_rpc_serve_filters, args, 1, RPC_ERROR);
}

PyObject*
py_rpc_serve_testing(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_rpc_serve_testing, args, 3, RPC_ERROR);
}

PyObject*
py_rpc_serve_pool(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_rpc_serve_pool, args, 3, RPC_ERROR);
}

PyObject*
py_rpc_serve_subscriptions(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_rpc_serve_subscriptions, args, 1, RPC_ERROR);
}

PyObject*
py_rpc_encode_block_access_list(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_rpc_encode_block_access_list, args, 1, RPC_ERROR);
}

PyObject*
py_rpc_apply_overrides(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_rpc_apply_overrides, args, 2, RPC_ERROR);
}
