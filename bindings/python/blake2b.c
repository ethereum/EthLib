/* Python wrappers of the BLAKE2b exports. */
#include "wrappers.h"

extern lean_object* eth_blake2b_256(lean_object* data, lean_object* personal);
extern lean_object* eth_blake2b_512(lean_object* data, lean_object* personal);

static PyObject*
blake2b(PyObject* args, lean_object* (*hash)(lean_object*, lean_object*)) {
  PyObject *data, *personal;
  if (!PyArg_ParseTuple(args, "OO", &data, &personal)) return NULL;
  if (!PyBytes_Check(data) || !PyBytes_Check(personal)) {
    PyErr_SetString(PyExc_TypeError, "data and personalization must be bytes");
    return NULL;
  }
  lean_object* result = hash(
    mk_bytearray((const uint8_t*) PyBytes_AS_STRING(data), (size_t) PyBytes_GET_SIZE(data)),
    mk_bytearray((const uint8_t*) PyBytes_AS_STRING(personal), (size_t) PyBytes_GET_SIZE(personal)));
  if (lean_is_scalar(result)) {
    PyErr_SetString(PyExc_ValueError, "personalization must be exactly 16 bytes");
    return NULL;
  }
  lean_object* digest = lean_ctor_get(result, 0);
  lean_inc(digest);
  lean_dec(result);
  return pybytes_of_bytearray(digest);
}

PyObject* py_blake2b_256(PyObject* self, PyObject* args) {
  return blake2b(args, eth_blake2b_256);
}

PyObject* py_blake2b_512(PyObject* self, PyObject* args) {
  return blake2b(args, eth_blake2b_512);
}
