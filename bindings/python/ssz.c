/* SSZ wrappers around the `eth_ssz_*` Lean exports. */
#include "wrappers.h"

/* ---- Lean externs ----------------------------------------------------- */

/* Each export takes the tuple of its arguments as one typed value. */

extern lean_object*
eth_ssz_serialize(
  lean_object* args
);

extern lean_object*
eth_ssz_deserialize(
  lean_object* args
);

extern lean_object*
eth_ssz_hash_tree_root(
  lean_object* args
);

extern lean_object*
eth_ssz_generalized_index(
  lean_object* args
);

extern lean_object*
eth_ssz_merkle_proof(
  lean_object* args
);

extern lean_object*
eth_ssz_merkleize_chunks(
  lean_object* args
);

extern lean_object*
eth_ssz_verify_merkle_proof(
  lean_object* args
);

extern lean_object*
eth_ssz_merkle_multiproof(
  lean_object* args
);

extern lean_object*
eth_ssz_verify_merkle_multiproof(
  lean_object* args
);

extern lean_object*
eth_ssz_value_of_json(
  lean_object* args
);

extern lean_object*
eth_ssz_json_of_value(
  lean_object* args
);

extern lean_object*
eth_ssz_eip8526_hash_tree_root(
  lean_object* args
);

extern lean_object*
eth_ssz_eip8526_hash_tree_root_tagged(
  lean_object* args
);

extern lean_object*
eth_ssz_eip8526_merkleize_chunks(
  lean_object* args
);

extern lean_object*
eth_ssz_eip8526_generalized_index(
  lean_object* args
);

extern lean_object*
eth_ssz_eip8526_merkle_proof(
  lean_object* args
);

extern lean_object*
eth_ssz_eip8526_verify_merkle_proof(
  lean_object* args
);

extern lean_object*
eth_ssz_eip8526_verify_path(
  lean_object* args
);

extern lean_object*
eth_ssz_eip8526_merkle_multiproof(
  lean_object* args
);

extern lean_object*
eth_ssz_eip8526_verify_merkle_multiproof(
  lean_object* args
);

/* ---- Wrappers --------------------------------------------------------- */

PyObject*
py_ssz_serialize(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_ssz_serialize, args, 2, SSZ_ERROR);
}

PyObject*
py_ssz_deserialize(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_ssz_deserialize, args, 2, SSZ_ERROR);
}

PyObject*
py_ssz_hash_tree_root(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_ssz_hash_tree_root, args, 2, SSZ_ERROR);
}

PyObject*
py_ssz_generalized_index(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_ssz_generalized_index, args, 2, SSZ_ERROR);
}

PyObject*
py_ssz_merkle_proof(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_ssz_merkle_proof, args, 3, SSZ_ERROR);
}

PyObject*
py_ssz_merkleize_chunks(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_ssz_merkleize_chunks, args, 2, SSZ_ERROR);
}

PyObject*
py_ssz_verify_merkle_proof(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_ssz_verify_merkle_proof, args, 4, SSZ_ERROR);
}

PyObject*
py_ssz_merkle_multiproof(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_ssz_merkle_multiproof, args, 3, SSZ_ERROR);
}

PyObject*
py_ssz_verify_merkle_multiproof(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_ssz_verify_merkle_multiproof, args, 4, SSZ_ERROR);
}

PyObject*
py_ssz_value_of_json(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_ssz_value_of_json, args, 2, SSZ_ERROR);
}

PyObject*
py_ssz_json_of_value(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_ssz_json_of_value, args, 2, SSZ_ERROR);
}

PyObject*
py_ssz_eip8526_hash_tree_root(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_ssz_eip8526_hash_tree_root, args, 2, SSZ_ERROR);
}

PyObject*
py_ssz_eip8526_hash_tree_root_tagged(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_ssz_eip8526_hash_tree_root_tagged, args, 3, SSZ_ERROR);
}

PyObject*
py_ssz_eip8526_merkleize_chunks(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_ssz_eip8526_merkleize_chunks, args, 2, SSZ_ERROR);
}

PyObject*
py_ssz_eip8526_generalized_index(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_ssz_eip8526_generalized_index, args, 2, SSZ_ERROR);
}

PyObject*
py_ssz_eip8526_merkle_proof(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_ssz_eip8526_merkle_proof, args, 3, SSZ_ERROR);
}

PyObject*
py_ssz_eip8526_verify_merkle_proof(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_ssz_eip8526_verify_merkle_proof, args, 4, SSZ_ERROR);
}

PyObject*
py_ssz_eip8526_merkle_multiproof(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_ssz_eip8526_merkle_multiproof, args, 3, SSZ_ERROR);
}

PyObject*
py_ssz_eip8526_verify_merkle_multiproof(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_ssz_eip8526_verify_merkle_multiproof, args, 4, SSZ_ERROR);
}

PyObject*
py_ssz_eip8526_verify_path(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_ssz_eip8526_verify_path, args, 5, SSZ_ERROR);
}
