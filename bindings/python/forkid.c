/* Fork identifier wrappers around the `eth_fork_id*` and per-network `eth_*_fork_id` Lean exports. */
#include "wrappers.h"

/* ---- Lean externs ----------------------------------------------------- */

/* Each export consumes its object arguments, so the caller never releases them. */

extern lean_object*
eth_fork_id(
  lean_object* args
);

extern lean_object*
eth_mainnet_fork_id(
  lean_object* args
);

extern lean_object*
eth_sepolia_fork_id(
  lean_object* args
);

extern lean_object*
eth_hoodi_fork_id(
  lean_object* args
);

extern lean_object*
eth_fork_id_validate(
  lean_object* schedule,
  uint64_t number,
  uint64_t timestamp,
  lean_object* remote
);

extern lean_object*
eth_fork_id_schedule(
  lean_object* args
);

extern lean_object*
eth_fork_id_encode(
  lean_object* args
);

/* ---- Wrappers --------------------------------------------------------- */

PyObject*
py_fork_id(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_fork_id, args, 3, FORK_ID_ERROR);
}

PyObject*
py_mainnet_fork_id(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_mainnet_fork_id, args, 2, FORK_ID_ERROR);
}

PyObject*
py_sepolia_fork_id(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_sepolia_fork_id, args, 2, FORK_ID_ERROR);
}

PyObject*
py_hoodi_fork_id(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_hoodi_fork_id, args, 2, FORK_ID_ERROR);
}

PyObject*
py_fork_id_validate(
  PyObject* self,
  PyObject* args
) {
  PyObject *schedule_obj, *number_obj, *timestamp_obj, *remote_obj;
  if (!PyArg_ParseTuple(args, "OOOO", &schedule_obj, &number_obj, &timestamp_obj, &remote_obj))
    return NULL;
  uint64_t number, timestamp;
  if (parse_uint64(number_obj, "number", &number)) return NULL;
  if (parse_uint64(timestamp_obj, "timestamp", &timestamp)) return NULL;
  lean_object *schedule, *remote;
  if (parse_bytes(schedule_obj, "schedule", &schedule)) return NULL;
  if (parse_bytes(remote_obj, "remote", &remote)) { lean_dec(schedule); return NULL; }
  return except_into_pybool(
    eth_fork_id_validate(schedule, number, timestamp, remote), FORK_ID_ERROR);
}

PyObject*
py_fork_id_schedule(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_fork_id_schedule, args, 4, FORK_ID_ERROR);
}

PyObject*
py_fork_id_encode(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_fork_id_encode, args, 2, FORK_ID_ERROR);
}
