/* Gossip wrappers around the `eth_gossip_*` Lean exports. */
#include "wrappers.h"

/* ---- Lean externs ----------------------------------------------------- */

/* Each export consumes its object arguments, so the caller never releases them. */

extern lean_object*
eth_gossip_message_id(
  lean_object* args
);

extern lean_object*
eth_gossip_decode_payload(
  uint64_t max_payload_size,
  uint64_t type_bound,
  lean_object* data
);

extern lean_object*
eth_gossip_rpc_decode(
  lean_object* args
);

extern lean_object*
eth_gossip_rpc_encode(
  lean_object* args
);

extern lean_object*
eth_gossip_parameters(
  lean_object* args
);

extern lean_object*
eth_gossip_receive_rpc(
  lean_object* args
);

extern lean_object*
eth_gossip_join(
  lean_object* args
);

extern lean_object*
eth_gossip_leave(
  lean_object* args
);

extern lean_object*
eth_gossip_publish(
  lean_object* args
);

extern lean_object*
eth_gossip_heartbeat(
  lean_object* args
);

extern lean_object*
eth_gossip_disconnect(
  lean_object* args
);

extern lean_object*
eth_gossip_publish_partial(
  lean_object* args
);

extern lean_object*
eth_gossip_send_partials(
  lean_object* args
);

extern lean_object*
eth_gossip_report_partial(
  lean_object* args
);

/* ---- Wrappers --------------------------------------------------------- */

/* The bytes of a `bytes` object, or NULL with a TypeError set. */
static lean_object*
bytes_arg(
  PyObject* obj,
  const char* name
) {
  if (!PyBytes_Check(obj)) {
    PyErr_Format(PyExc_TypeError, "%s must be bytes", name);
    return NULL;
  }
  return mk_bytearray((const uint8_t*) PyBytes_AS_STRING(obj), PyBytes_GET_SIZE(obj));
}

PyObject*
py_gossip_message_id(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_gossip_message_id, args, 4, GOSSIP_ERROR);
}

PyObject*
py_gossip_decode_payload(
  PyObject* self,
  PyObject* args
) {
  PyObject *cap_obj, *bound_obj, *data_obj;
  if (!PyArg_ParseTuple(args, "OOO", &cap_obj, &bound_obj, &data_obj)) return NULL;
  uint64_t max_payload_size, type_bound;
  if (parse_uint64(cap_obj, "max_payload_size", &max_payload_size)) return NULL;
  if (parse_uint64(bound_obj, "type_bound", &type_bound)) return NULL;
  lean_object* data = bytes_arg(data_obj, "data");
  if (!data) return NULL;
  return except_into_pybytes(
    eth_gossip_decode_payload(max_payload_size, type_bound, data), GOSSIP_ERROR);
}

PyObject*
py_gossip_rpc_decode(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_gossip_rpc_decode, args, 2, GOSSIP_ERROR);
}

PyObject*
py_gossip_rpc_encode(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_gossip_rpc_encode, args, 1, GOSSIP_ERROR);
}

PyObject*
py_gossip_parameters(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_gossip_parameters, args, 2, GOSSIP_ERROR);
}

PyObject*
py_gossip_receive_rpc(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_gossip_receive_rpc, args, 12, GOSSIP_ERROR);
}

PyObject*
py_gossip_join(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_gossip_join, args, 5, GOSSIP_ERROR);
}

PyObject*
py_gossip_leave(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_gossip_leave, args, 5, GOSSIP_ERROR);
}

PyObject*
py_gossip_publish(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_gossip_publish, args, 8, GOSSIP_ERROR);
}

PyObject*
py_gossip_heartbeat(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_gossip_heartbeat, args, 6, GOSSIP_ERROR);
}

PyObject*
py_gossip_disconnect(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_gossip_disconnect, args, 2, GOSSIP_ERROR);
}

PyObject*
py_gossip_publish_partial(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_gossip_publish_partial, args, 8, GOSSIP_ERROR);
}

PyObject*
py_gossip_send_partials(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_gossip_send_partials, args, 4, GOSSIP_ERROR);
}

PyObject*
py_gossip_report_partial(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_gossip_report_partial, args, 2, GOSSIP_ERROR);
}
