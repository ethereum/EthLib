/*
 * CPython extension entry point. Boots the Lean runtime, wires up the
 * spec-preset size constants, and assembles the method table from the
 * per-domain wrappers.
 */
#include "wrappers.h"
#include "docstrings.h"

/* ---- Spec sizes (populated in `PyInit__native`) ---------------------- */

size_t BYTES_PER_PUBKEY;
size_t BYTES_PER_SIGNATURE;

size_t BYTES_PER_FIELD_ELEMENT;
size_t BYTES_PER_COMMITMENT;
size_t BYTES_PER_PROOF;
size_t FIELD_ELEMENTS_PER_BLOB;
size_t BYTES_PER_BLOB;
size_t FIELD_ELEMENTS_PER_CELL;
size_t BYTES_PER_CELL;
size_t CELLS_PER_EXT_BLOB;

size_t XMSS_MESSAGE_LEN;
size_t XMSS_SEED_LEN;
size_t XMSS_PUB_KEY_SIZE;
size_t XMSS_SIG_SIZE;
size_t XMSS_DIGEST_LEN;
size_t XMSS_PUBLIC_PARAM_LEN;
size_t XMSS_RANDOMIZER_LEN;
size_t XMSS_CHAINS;
size_t XMSS_LAYER_HEIGHT;
size_t XMSS_LEAF_INDEX_SIZE;
size_t XMSS_CHAIN_LENGTH;
size_t XMSS_TARGET_SUM;

size_t SPHINCS_MESSAGE_LEN;
size_t SPHINCS_SEED_LEN;
size_t SPHINCS_PUB_KEY_SIZE;
size_t SPHINCS_SIG_SIZE;
size_t SPHINCS_N;
size_t SPHINCS_RANDOMIZER_LEN;
size_t SPHINCS_CHAINS;
size_t SPHINCS_COUNTER_LEN;
size_t SPHINCS_TOP_HEIGHT;
size_t SPHINCS_LOWER_HEIGHT;
size_t SPHINCS_FORS_TREES;
size_t SPHINCS_FORS_HEIGHT;


size_t ENR_MAX_RECORD_SIZE;
size_t RLPX_SECRETS_SIZE;
size_t REQRESP_MAX_ERROR_MESSAGE_SIZE;
size_t SECP256K1_HASH_LEN;
size_t SECP256K1_SIGNATURE_LEN;

size_t SECP256R1_PUBLIC_KEY_LEN;
size_t SECP256R1_HASH_LEN;
size_t SECP256R1_SIGNATURE_LEN;
size_t PBKDF2_HASH_LEN;
size_t SALSA_BLOCK_SIZE;
size_t SCRYPT_BLOCK_SIZE;


/* ---- Exception classes (looked up in `PyInit__native`) --------------- */

PyObject* KZG_ERROR;
PyObject* BLS_ERROR;
PyObject* KEY_DERIVATION_ERROR;
PyObject* XMSS_ERROR;
PyObject* SPHINCS_ERROR;
PyObject* SECP256K1_ERROR;
PyObject* SECP256R1_ERROR;
PyObject* ENR_ERROR;
PyObject* NOISE_ERROR;
PyObject* PRECOMPILE_ERROR;
PyObject* STATE_ERROR;
PyObject* KECCAK_ERROR;
PyObject* ETHASH_ERROR;
PyObject* REQRESP_ERROR;
PyObject* CONSENSUS_ERROR;
PyObject* HKDF_ERROR;
PyObject* TLS13_ERROR;
PyObject* TLS_HANDSHAKE_ERROR;
PyObject* TLS_STEP_ERROR;
PyObject* QUIC_PROTECTION_ERROR;
PyObject* PBKDF2_ERROR;
PyObject* BIP39_ERROR;
PyObject* SCRYPT_ERROR;
PyObject* X25519_ERROR;
PyObject* CHACHAPOLY_ERROR;
PyObject* KEYSTORE_ERROR;
PyObject* AES_ERROR;
PyObject* CONCAT_KDF_ERROR;
PyObject* BLOCK_ERROR;
PyObject* ENGINE_ERROR;
PyObject* JWT_ERROR;
PyObject* CHAIN_ERROR;
PyObject* RLP_ERROR;
PyObject* SSZ_ERROR;
PyObject* SNAPPY_ERROR;
PyObject* VARINT_ERROR;
PyObject* UVARINT_ERROR;
PyObject* QUIC_VARINT_ERROR;
PyObject* QUIC_ERROR;
PyObject* MULTISTREAM_ERROR;
PyObject* MPLEX_ERROR;
PyObject* YAMUX_ERROR;
PyObject* LIBP2P_IDENTITY_ERROR;
PyObject* TLS_CERTIFICATE_ERROR;
PyObject* GOSSIP_ERROR;
PyObject* DISCV5_ERROR;
PyObject* RLPX_ERROR;
PyObject* DEVP2P_ERROR;
PyObject* DISCV4_ERROR;
PyObject* DNSDISC_ERROR;
PyObject* FORK_ID_ERROR;
PyObject* ETH_WIRE_ERROR;
PyObject* SNAP_ERROR;
PyObject* ERA1_ERROR;
PyObject* ERE_ERROR;
PyObject* E2HS_ERROR;
PyObject* ERA_ERROR;
PyObject* TRANSACTION_ERROR;
PyObject* VRF_ERROR;
PyObject* TRIE_ERROR;
PyObject* EVM_ERROR;
PyObject* FEES_ERROR;
PyObject* TRANSITION_ERROR;
PyObject* LIGHT_CLIENT_ERROR;
PyObject* FORK_CHOICE_ERROR;
PyObject* WEAK_SUBJECTIVITY_ERROR;
PyObject* DEPOSIT_TREE_ERROR;
PyObject* VALIDATOR_DUTY_ERROR;
PyObject* PROPOSER_ERROR;
PyObject* SLASHING_PROTECTION_ERROR;
PyObject* KEYMANAGER_ERROR;
PyObject* REMOTE_SIGNING_ERROR;
PyObject* BINDING_ERROR;
PyObject* RPC_ERROR;

/* ---- Lean externs: size accessors ------------------------------------ */

extern uint64_t eth_pbkdf2_const_hash_len(lean_object* unit);
extern uint64_t eth_scrypt_const_salsa_block_size(lean_object* unit);
extern uint64_t eth_scrypt_const_block_size(lean_object* unit);
extern uint64_t eth_x25519_const_key_size(lean_object* unit);
extern uint64_t eth_chachapoly_const_key_size(lean_object* unit);
extern uint64_t eth_chachapoly_const_nonce_size(lean_object* unit);
extern uint64_t eth_chachapoly_const_tag_size(lean_object* unit);
extern uint64_t eth_chacha20_const_block_size(lean_object* unit);

extern uint64_t
eth_bls_const_bytes_per_pubkey(
  lean_object* unit
);

extern uint64_t
eth_bls_const_bytes_per_signature(
  lean_object* unit
);

extern uint64_t
eth_kzg_const_bytes_per_field_element(
  lean_object* unit
);

extern uint64_t
eth_kzg_const_bytes_per_commitment(
  lean_object* unit
);

extern uint64_t
eth_kzg_const_bytes_per_proof(
  lean_object* unit
);

extern uint64_t
eth_kzg_const_field_elements_per_blob(
  lean_object* unit
);

extern uint64_t
eth_kzg_const_bytes_per_blob(
  lean_object* unit
);

extern uint64_t
eth_kzg_const_field_elements_per_cell(
  lean_object* unit
);

extern uint64_t
eth_kzg_const_bytes_per_cell(
  lean_object* unit
);

extern uint64_t
eth_kzg_const_cells_per_ext_blob(
  lean_object* unit
);

extern uint64_t
eth_xmss_const_message_len(
  lean_object* unit
);

extern uint64_t
eth_xmss_const_seed_len(
  lean_object* unit
);

extern uint64_t
eth_xmss_const_pub_key_size(
  lean_object* unit
);

extern uint64_t
eth_xmss_const_sig_size(
  lean_object* unit
);

extern uint64_t
eth_sphincs_const_message_len(
  lean_object* unit
);

extern uint64_t
eth_sphincs_const_seed_len(
  lean_object* unit
);

extern uint64_t
eth_sphincs_const_pub_key_size(
  lean_object* unit
);

extern uint64_t
eth_sphincs_const_sig_size(
  lean_object* unit
);

extern uint64_t
eth_xmss_const_digest_len(
  lean_object* unit
);

extern uint64_t
eth_xmss_const_public_param_len(
  lean_object* unit
);

extern uint64_t
eth_xmss_const_randomizer_len(
  lean_object* unit
);

extern uint64_t
eth_xmss_const_chains(
  lean_object* unit
);

extern uint64_t
eth_xmss_const_layer_height(
  lean_object* unit
);

extern uint64_t
eth_xmss_const_leaf_index_size(
  lean_object* unit
);

extern uint64_t
eth_xmss_const_chain_length(
  lean_object* unit
);

extern uint64_t
eth_xmss_const_target_sum(
  lean_object* unit
);

extern uint64_t
eth_sphincs_const_n(
  lean_object* unit
);

extern uint64_t
eth_sphincs_const_randomizer_len(
  lean_object* unit
);

extern uint64_t
eth_sphincs_const_chains(
  lean_object* unit
);

extern uint64_t
eth_sphincs_const_counter_len(
  lean_object* unit
);

extern uint64_t
eth_sphincs_const_top_height(
  lean_object* unit
);

extern uint64_t
eth_sphincs_const_lower_height(
  lean_object* unit
);

extern uint64_t
eth_sphincs_const_fors_trees(
  lean_object* unit
);

extern uint64_t
eth_sphincs_const_fors_height(
  lean_object* unit
);

extern uint64_t
eth_secp256k1_const_hash_len(
  lean_object* unit
);

extern uint64_t
eth_secp256k1_const_signature_len(
  lean_object* unit
);

extern uint64_t
eth_secp256r1_const_public_key_len(
  lean_object* unit
);

extern uint64_t
eth_secp256r1_const_hash_len(
  lean_object* unit
);

extern uint64_t
eth_secp256r1_const_signature_len(
  lean_object* unit
);

extern uint64_t
eth_enr_const_max_record_size(
  lean_object* unit
);

extern uint64_t
eth_rlpx_const_secrets_size(
  lean_object* unit
);

extern uint64_t
eth_reqresp_const_max_error_message_size(
  lean_object* unit
);

/* ---- Lean externs: runtime + module init ----------------------------- */

extern void
lean_initialize_runtime_module(void);

/* Lean 4.35 splits module initialization into runtime and compile-time phases.
 *
 * The export root initializes every runtime dependency, including the specification.
 *
 * Conversion-law proofs enter only at compile time and need no native object here. */
extern lean_object*
runtime_initialize_EthLib_EthLib_Exports(
  uint8_t builtin
);

/* ---- Lean ↔ C marshalling helpers ------------------------------------ */

lean_object*
mk_bytearray(
  const uint8_t* data,
  size_t len
) {
  lean_object* arr = lean_alloc_sarray(1, len, len);
  memcpy(lean_sarray_cptr(arr), data, len);
  return arr;
}

lean_object*
mk_bytearray_array(
  const uint8_t* data,
  size_t n,
  size_t stride
) {
  lean_object* arr = lean_alloc_array(n, n);
  for (size_t i = 0; i < n; i++) {
    lean_array_set_core(arr, i, mk_bytearray(data + i * stride, stride));
  }
  return arr;
}

/* Raise the error of a failed result, and free the result.
 *
 * The error is the pair of a `UInt32` code and a `String` message.
 *
 * `Prod` is polymorphic, so the code is boxed. */
void
raise_lean_error(
  lean_object* result,
  PyObject* error_class
) {
  lean_object* pair = lean_ctor_get(result, 0);
  uint32_t code = lean_unbox_uint32(lean_ctor_get(pair, 0));
  const char* message = lean_string_cstr(lean_ctor_get(pair, 1));
  PyObject* exc = PyObject_CallFunction(error_class, "Is", (unsigned int) code, message);
  if (exc) {
    PyErr_SetObject(error_class, exc);
    Py_DECREF(exc);
  }
  lean_dec(result);
}

/* `Except.error` is the first constructor of `Except`, so its tag is 0. */
static int
is_error(
  lean_object* result
) {
  return lean_obj_tag(result) == 0;
}

/* The value of `Except.ok` is borrowed, so only the result is freed. */
int
except_into_buffer(
  lean_object* result,
  PyObject* error_class,
  uint8_t* out,
  size_t out_len
) {
  if (is_error(result)) {
    raise_lean_error(result, error_class);
    return 1;
  }
  lean_object* ba = lean_ctor_get(result, 0);
  size_t got = lean_sarray_size(ba);
  if (got != out_len) {
    lean_dec(result);
    PyErr_Format(PyExc_RuntimeError, "Lean returned %zu bytes, expected %zu", got, out_len);
    return 1;
  }
  memcpy(out, lean_sarray_cptr(ba), out_len);
  lean_dec(result);
  return 0;
}

int
except_into_flag(
  lean_object* result,
  PyObject* error_class,
  uint8_t* out_ok
) {
  if (is_error(result)) {
    raise_lean_error(result, error_class);
    return 1;
  }
  *out_ok = (uint8_t) lean_unbox(lean_ctor_get(result, 0));
  lean_dec(result);
  return 0;
}

PyObject*
pybytes_of_bytearray(
  lean_object* bytes
) {
  PyObject* out = PyBytes_FromStringAndSize(
    (const char*) lean_sarray_cptr(bytes), (Py_ssize_t) lean_sarray_size(bytes));
  lean_dec(bytes);
  return out;
}

PyObject*
except_into_pybytes(
  lean_object* result,
  PyObject* error_class
) {
  if (is_error(result)) {
    raise_lean_error(result, error_class);
    return NULL;
  }
  lean_object* ba = lean_ctor_get(result, 0);
  PyObject* out = PyBytes_FromStringAndSize(
    (const char*) lean_sarray_cptr(ba), (Py_ssize_t) lean_sarray_size(ba));
  lean_dec(result);
  return out;
}

PyObject*
except_into_pyint(
  lean_object* result,
  PyObject* error_class
) {
  if (is_error(result)) {
    raise_lean_error(result, error_class);
    return NULL;
  }
  uint64_t value = lean_unbox_uint64(lean_ctor_get(result, 0));
  lean_dec(result);
  return PyLong_FromUnsignedLongLong(value);
}

PyObject*
except_into_pybool(
  lean_object* result,
  PyObject* error_class
) {
  uint8_t ok;
  if (except_into_flag(result, error_class, &ok)) return NULL;
  if (ok) Py_RETURN_TRUE; else Py_RETURN_FALSE;
}

/* ---- Argument parsing helpers ---------------------------------------- */

/* A Python `int` in [0, 2^64), or -1 with an exception set: OverflowError outside it. */
int
parse_uint64(
  PyObject* obj,
  const char* name,
  uint64_t* out
) {
  if (!PyLong_Check(obj)) {
    PyErr_Format(PyExc_TypeError, "%s must be int", name);
    return -1;
  }
  unsigned long long value = PyLong_AsUnsignedLongLong(obj);
  if (value == (unsigned long long) -1 && PyErr_Occurred()) {
    PyErr_Format(PyExc_OverflowError, "%s must be in [0, 2^64)", name);
    return -1;
  }
  *out = (uint64_t) value;
  return 0;
}

/* Validate that `obj` is a `bytes` of exactly `expected` length. Returns
 * a pointer to its data on success, NULL on failure (and sets an error). */
const uint8_t*
parse_bytes_of_size(
  PyObject* obj,
  Py_ssize_t expected,
  const char* name
) {
  if (!PyBytes_Check(obj)) {
    PyErr_Format(PyExc_TypeError, "%s: expected bytes", name);
    return NULL;
  }
  Py_ssize_t got = PyBytes_GET_SIZE(obj);
  if (got != expected) {
    PyErr_Format(PyExc_ValueError, "%s: expected %zd bytes, got %zd",
                 name, expected, got);
    return NULL;
  }
  return (const uint8_t*) PyBytes_AS_STRING(obj);
}

/* The items of a sequence, in a tuple or a list that no other thread can change.
 *
 * A list is copied into a tuple, which takes the lock of the list on a free-threaded build.
 * The copy reads the storage of the list, so a subclass that overrides iteration is read the same.
 * So another thread that changes the list cannot free an item while the caller reads it.
 * Any other iterable becomes a new list that only the caller holds.
 * It returns NULL with a TypeError that carries `message` when `seq` is not iterable. */
PyObject*
sequence_snapshot(
  PyObject* seq,
  const char* message
) {
  if (PyTuple_Check(seq)) {
    Py_INCREF(seq);
    return seq;
  }
  if (PyList_Check(seq)) return PyList_AsTuple(seq);
  return PySequence_Fast(seq, message);
}

/* Pack `seq[i]` (each must be `bytes` of `stride`) into a contiguous buffer.
 * Returns malloc'd buffer (caller frees) of size `*out_len * stride`,
 * or NULL on error (sets a Python exception). */
uint8_t*
pack_bytes_sequence(
  PyObject* seq,
  Py_ssize_t stride,
  Py_ssize_t* out_len,
  const char* name
) {
  PyObject* fast = sequence_snapshot(seq, "expected a sequence");
  if (!fast) return NULL;
  Py_ssize_t n = PySequence_Fast_GET_SIZE(fast);
  uint8_t* buf = (uint8_t*) PyMem_Malloc(n * stride);
  if (!buf) {
    Py_DECREF(fast);
    PyErr_NoMemory();
    return NULL;
  }
  for (Py_ssize_t i = 0; i < n; i++) {
    PyObject* item = PySequence_Fast_GET_ITEM(fast, i);
    const uint8_t* p = parse_bytes_of_size(item, stride, name);
    if (!p) { PyMem_Free(buf); Py_DECREF(fast); return NULL; }
    memcpy(buf + i * stride, p, stride);
  }
  Py_DECREF(fast);
  *out_len = n;
  return buf;
}

/* ---- Module table ---------------------------------------------------- */

static PyMethodDef methods[] = {
  {"eth_aggregate_pubkeys", py_eth_aggregate_pubkeys, METH_VARARGS, DOC_eth_aggregate_pubkeys},
  {"eth_fast_aggregate_verify", py_eth_fast_aggregate_verify, METH_VARARGS, DOC_eth_fast_aggregate_verify},
  {"bls_key_gen", py_bls_key_gen, METH_VARARGS, DOC_bls_key_gen},
  {"bls_derive_master_sk", py_bls_derive_master_sk, METH_VARARGS, DOC_bls_derive_master_sk},
  {"bls_derive_child_sk", py_bls_derive_child_sk, METH_VARARGS, DOC_bls_derive_child_sk},
  {"bls_derive_path", py_bls_derive_path, METH_VARARGS, DOC_bls_derive_path},
  {"bls_withdrawal_path", py_bls_withdrawal_path, METH_VARARGS, DOC_bls_withdrawal_path},
  {"bls_signing_path", py_bls_signing_path, METH_VARARGS, DOC_bls_signing_path},
  {"bls_sign", py_bls_sign, METH_VARARGS, DOC_bls_sign},
  {"bls_verify", py_bls_verify, METH_VARARGS, DOC_bls_verify},
  {"bls_aggregate", py_bls_aggregate, METH_VARARGS, DOC_bls_aggregate},
  {"bls_aggregate_verify", py_bls_aggregate_verify, METH_VARARGS, DOC_bls_aggregate_verify},
  {"bls_fast_aggregate_verify", py_bls_fast_aggregate_verify, METH_VARARGS, DOC_bls_fast_aggregate_verify},
  {"bls_pop_prove", py_bls_pop_prove, METH_VARARGS, DOC_bls_pop_prove},
  {"bls_pop_verify", py_bls_pop_verify, METH_VARARGS, DOC_bls_pop_verify},
  {"bls_decode_g1", py_bls_decode_g1, METH_VARARGS, DOC_bls_decode_g1},
  {"bls_decode_g2", py_bls_decode_g2, METH_VARARGS, DOC_bls_decode_g2},
  {"bls_key_validate", py_bls_key_validate, METH_VARARGS, DOC_bls_key_validate},
  {"bls_sk_to_pk", py_bls_sk_to_pk, METH_VARARGS, DOC_bls_sk_to_pk},
  {"bls_bytes48_to_g1", py_bls_bytes48_to_g1, METH_VARARGS, DOC_bls_bytes48_to_g1},
  {"bls_g1_add", py_bls_g1_add, METH_VARARGS, DOC_bls_g1_add},
  {"bls_g1_neg", py_bls_g1_neg, METH_VARARGS, DOC_bls_g1_neg},
  {"bls_expand_message_xmd", py_bls_expand_message_xmd, METH_VARARGS, DOC_bls_expand_message_xmd},
  {"bls_hash_to_g2", py_bls_hash_to_g2, METH_VARARGS, DOC_bls_hash_to_g2},
  {"bls_pairing", py_bls_pairing, METH_VARARGS, DOC_bls_pairing},
  {"blob_to_kzg_commitment", py_blob_to_kzg_commitment, METH_VARARGS, DOC_blob_to_kzg_commitment},
  {"compute_challenge", py_compute_challenge, METH_VARARGS, DOC_compute_challenge},
  {"compute_kzg_proof", py_compute_kzg_proof, METH_VARARGS, DOC_compute_kzg_proof},
  {"verify_kzg_proof", py_verify_kzg_proof, METH_VARARGS, DOC_verify_kzg_proof},
  {"compute_blob_kzg_proof", py_compute_blob_kzg_proof, METH_VARARGS, DOC_compute_blob_kzg_proof},
  {"verify_blob_kzg_proof", py_verify_blob_kzg_proof, METH_VARARGS, DOC_verify_blob_kzg_proof},
  {"verify_blob_kzg_proof_batch", py_verify_blob_kzg_proof_batch, METH_VARARGS, DOC_verify_blob_kzg_proof_batch},
  {"compute_cells", py_compute_cells, METH_VARARGS, DOC_compute_cells},
  {"compute_cells_and_kzg_proofs", py_compute_cells_and_kzg_proofs, METH_VARARGS, DOC_compute_cells_and_kzg_proofs},
  {"compute_verify_cell_kzg_proof_batch_challenge", py_compute_verify_cell_kzg_proof_batch_challenge, METH_VARARGS, DOC_compute_verify_cell_kzg_proof_batch_challenge},
  {"verify_cell_kzg_proof_batch", py_verify_cell_kzg_proof_batch, METH_VARARGS, DOC_verify_cell_kzg_proof_batch},
  {"recover_cells_and_kzg_proofs", py_recover_cells_and_kzg_proofs, METH_VARARGS, DOC_recover_cells_and_kzg_proofs},
  {"xmss_key_gen", py_xmss_key_gen, METH_VARARGS, DOC_xmss_key_gen},
  {"xmss_sign", py_xmss_sign, METH_VARARGS, DOC_xmss_sign},
  {"xmss_verify", py_xmss_verify, METH_VARARGS, DOC_xmss_verify},
  {"xmss_signature_index", py_xmss_signature_index, METH_VARARGS, DOC_xmss_signature_index},
  {"sphincs_key_gen", py_sphincs_key_gen, METH_VARARGS, DOC_sphincs_key_gen},
  {"sphincs_sign", py_sphincs_sign, METH_VARARGS, DOC_sphincs_sign},
  {"sphincs_verify", py_sphincs_verify, METH_VARARGS, DOC_sphincs_verify},
  {"sha256", py_sha256, METH_VARARGS, DOC_sha256},
  {"sha512", py_sha512, METH_VARARGS, DOC_sha512},
  {"keccak256", py_keccak256, METH_VARARGS, DOC_keccak256},
  {"keccak512", py_keccak512, METH_VARARGS, DOC_keccak512},
  {"ethash_cache_size", py_ethash_cache_size, METH_VARARGS, DOC_ethash_cache_size},
  {"ethash_dataset_size", py_ethash_dataset_size, METH_VARARGS, DOC_ethash_dataset_size},
  {"ethash_seed", py_ethash_seed, METH_VARARGS, DOC_ethash_seed},
  {"ethash_cache", py_ethash_cache, METH_VARARGS, DOC_ethash_cache},
  {"ethash_dataset_item", py_ethash_dataset_item, METH_VARARGS, DOC_ethash_dataset_item},
  {"ethash_hashimoto_light", py_ethash_hashimoto_light, METH_VARARGS, DOC_ethash_hashimoto_light},
  {"keccak_f1600", py_keccak_f1600, METH_VARARGS, DOC_keccak_f1600},
  {"trie_root", py_trie_root, METH_VARARGS, DOC_trie_root},
  {"trie_verify_proof", py_trie_verify_proof, METH_VARARGS, DOC_trie_verify_proof},
  {"trie_hex_prefix", py_trie_hex_prefix, METH_VARARGS, DOC_trie_hex_prefix},
  {"trie_verify_range", py_trie_verify_range, METH_VARARGS, DOC_trie_verify_range},
  {"trie_verify_account_proof", py_trie_verify_account_proof, METH_VARARGS, DOC_trie_verify_account_proof},
  {"vrf_verify", py_vrf_verify, METH_VARARGS, DOC_vrf_verify},
  {"vrf_secret", py_vrf_secret, METH_VARARGS, DOC_vrf_secret},
  {"vrf_evaluate", py_vrf_evaluate, METH_VARARGS, DOC_vrf_evaluate},
  {"vrf_mix", py_vrf_mix, METH_VARARGS, DOC_vrf_mix},
  {"crc32", py_crc32, METH_VARARGS, DOC_crc32},
  {"crc32_number", py_crc32_number, METH_VARARGS, DOC_crc32_number},
  {"crc32c", py_crc32c, METH_VARARGS, DOC_crc32c},
  {"crc32c_number", py_crc32c_number, METH_VARARGS, DOC_crc32c_number},
  {"aes_encrypt_block", py_aes_encrypt_block, METH_VARARGS, DOC_aes_encrypt_block},
  {"aes_decrypt_block", py_aes_decrypt_block, METH_VARARGS, DOC_aes_decrypt_block},
  {"aes_ctr", py_aes_ctr, METH_VARARGS, DOC_aes_ctr},
  {"aes_gcm_encrypt", py_aes_gcm_encrypt, METH_VARARGS, DOC_aes_gcm_encrypt},
  {"aes_gcm_decrypt", py_aes_gcm_decrypt, METH_VARARGS, DOC_aes_gcm_decrypt},
  {"hmac_sha256", py_hmac_sha256, METH_VARARGS, DOC_hmac_sha256},
  {"hmac_sha512", py_hmac_sha512, METH_VARARGS, DOC_hmac_sha512},
  {"hkdf_sha256", py_hkdf_sha256, METH_VARARGS, DOC_hkdf_sha256},
  {"tls13_hkdf_label", py_tls13_hkdf_label, METH_VARARGS, DOC_tls13_hkdf_label},
  {"tls13_expand_label", py_tls13_expand_label, METH_VARARGS, DOC_tls13_expand_label},
  {"concat_kdf_sha256", py_concat_kdf_sha256, METH_VARARGS, DOC_concat_kdf_sha256},
  {"pbkdf2_sha256", py_pbkdf2_sha256, METH_VARARGS, DOC_pbkdf2_sha256},
  {"pbkdf2_sha512", py_pbkdf2_sha512, METH_VARARGS, DOC_pbkdf2_sha512},
  {"bip39_entropy_to_mnemonic", py_bip39_entropy_to_mnemonic, METH_VARARGS,
    DOC_bip39_entropy_to_mnemonic},
  {"bip39_mnemonic_to_entropy", py_bip39_mnemonic_to_entropy, METH_VARARGS,
    DOC_bip39_mnemonic_to_entropy},
  {"bip39_seed", py_bip39_seed, METH_VARARGS, DOC_bip39_seed},
  {"salsa208", py_salsa208, METH_VARARGS, DOC_salsa208},
  {"scrypt_block_mix", py_scrypt_block_mix, METH_VARARGS, DOC_scrypt_block_mix},
  {"scrypt_romix", py_scrypt_romix, METH_VARARGS, DOC_scrypt_romix},
  {"scrypt", py_scrypt, METH_VARARGS, DOC_scrypt},
  {"x25519", py_x25519, METH_VARARGS, DOC_x25519},
  {"x25519_public_key", py_x25519_public_key, METH_VARARGS, DOC_x25519_public_key},
  {"chacha20_quarter_round", py_chacha20_quarter_round, METH_VARARGS, DOC_chacha20_quarter_round},
  {"chacha20_quarter_round_state", py_chacha20_quarter_round_state, METH_VARARGS, DOC_chacha20_quarter_round_state},
  {"chacha20_block", py_chacha20_block, METH_VARARGS, DOC_chacha20_block},
  {"chacha20_crypt", py_chacha20_crypt, METH_VARARGS, DOC_chacha20_crypt},
  {"poly1305", py_poly1305, METH_VARARGS, DOC_poly1305},
  {"poly1305_key", py_poly1305_key, METH_VARARGS, DOC_poly1305_key},
  {"chacha20_poly1305_encrypt", py_chacha20_poly1305_encrypt, METH_VARARGS, DOC_chacha20_poly1305_encrypt},
  {"chacha20_poly1305_decrypt", py_chacha20_poly1305_decrypt, METH_VARARGS, DOC_chacha20_poly1305_decrypt},
  {"keystore_nfkd", py_keystore_nfkd, METH_VARARGS, DOC_keystore_nfkd},
  {"keystore_password", py_keystore_password, METH_VARARGS, DOC_keystore_password},
  {"keystore_decrypt", py_keystore_decrypt, METH_VARARGS, DOC_keystore_decrypt},
  {"keystore_encrypt", py_keystore_encrypt, METH_VARARGS, DOC_keystore_encrypt},
  {"secp256k1_verify", py_secp256k1_verify, METH_VARARGS, DOC_secp256k1_verify},
  {"secp256k1_is_low_s", py_secp256k1_is_low_s, METH_VARARGS, DOC_secp256k1_is_low_s},
  {"secp256k1_recover", py_secp256k1_recover, METH_VARARGS, DOC_secp256k1_recover},
  {"secp256k1_sign", py_secp256k1_sign, METH_VARARGS, DOC_secp256k1_sign},
  {"secp256k1_ecdh", py_secp256k1_ecdh, METH_VARARGS, DOC_secp256k1_ecdh},
  {"secp256k1_address", py_secp256k1_address, METH_VARARGS, DOC_secp256k1_address},
  {"secp256r1_verify", py_secp256r1_verify, METH_VARARGS, DOC_secp256r1_verify},
  {"enr_from_text", py_enr_from_text, METH_VARARGS, DOC_enr_from_text},
  {"noise_initialize", py_noise_initialize, METH_VARARGS, DOC_noise_initialize},
  {"noise_write_message", py_noise_write_message, METH_VARARGS, DOC_noise_write_message},
  {"noise_read_message", py_noise_read_message, METH_VARARGS, DOC_noise_read_message},
  {"noise_transport", py_noise_transport, METH_VARARGS, DOC_noise_transport},
  {"noise_cipher_encrypt", py_noise_cipher_encrypt, METH_VARARGS, DOC_noise_cipher_encrypt},
  {"noise_cipher_decrypt", py_noise_cipher_decrypt, METH_VARARGS, DOC_noise_cipher_decrypt},
  {"noise_frame", py_noise_frame, METH_VARARGS, DOC_noise_frame},
  {"noise_unframe", py_noise_unframe, METH_VARARGS, DOC_noise_unframe},
  {"noise_libp2p_initialize", py_noise_libp2p_initialize, METH_VARARGS, DOC_noise_libp2p_initialize},
  {"noise_libp2p_write", py_noise_libp2p_write, METH_VARARGS, DOC_noise_libp2p_write},
  {"noise_libp2p_read", py_noise_libp2p_read, METH_VARARGS, DOC_noise_libp2p_read},
  {"noise_libp2p_complete", py_noise_libp2p_complete, METH_VARARGS, DOC_noise_libp2p_complete},
  {"enr_seq", py_enr_seq, METH_VARARGS, DOC_enr_seq},
  {"enr_verify_v4", py_enr_verify_v4, METH_VARARGS, DOC_enr_verify_v4},
  {"enr_node_id", py_enr_node_id, METH_VARARGS, DOC_enr_node_id},
  {"enr_sign_v4", py_enr_sign_v4, METH_VARARGS, DOC_enr_sign_v4},
  {"enr_make_record_v4", py_enr_make_record_v4, METH_VARARGS, DOC_enr_make_record_v4},
  {"enr_consensus_entries", py_enr_consensus_entries, METH_VARARGS, DOC_enr_consensus_entries},
  {"enr_eth_fork_id", py_enr_eth_fork_id, METH_VARARGS, DOC_enr_eth_fork_id},
  {"enr_endpoints", py_enr_endpoints, METH_VARARGS, DOC_enr_endpoints},
  {"discv5_log_distance", py_discv5_log_distance, METH_VARARGS, DOC_discv5_log_distance},
  {"discv5_ecdh", py_discv5_ecdh, METH_VARARGS, DOC_discv5_ecdh},
  {"discv5_derive_keys", py_discv5_derive_keys, METH_VARARGS, DOC_discv5_derive_keys},
  {"discv5_id_sign", py_discv5_id_sign, METH_VARARGS, DOC_discv5_id_sign},
  {"discv5_id_verify", py_discv5_id_verify, METH_VARARGS, DOC_discv5_id_verify},
  {"discv5_decode_packet", py_discv5_decode_packet, METH_VARARGS, DOC_discv5_decode_packet},
  {"discv5_reencode_packet", py_discv5_reencode_packet, METH_VARARGS, DOC_discv5_reencode_packet},
  {"discv5_encrypt_message", py_discv5_encrypt_message, METH_VARARGS, DOC_discv5_encrypt_message},
  {"discv5_decrypt_message", py_discv5_decrypt_message, METH_VARARGS, DOC_discv5_decrypt_message},
  {"discv5_decode_message", py_discv5_decode_message, METH_VARARGS, DOC_discv5_decode_message},
  {"discv5_reencode_message", py_discv5_reencode_message, METH_VARARGS, DOC_discv5_reencode_message},
  {"discv5_answers_request", py_discv5_answers_request, METH_VARARGS, DOC_discv5_answers_request},
  {"discv5_node_step", py_discv5_node_step, METH_VARARGS, DOC_discv5_node_step},
  {"discv5_node_send", py_discv5_node_send, METH_VARARGS, DOC_discv5_node_send},
  {"discv5_talk_response", py_discv5_talk_response, METH_VARARGS, DOC_discv5_talk_response},
  {"discv5_nodes_match", py_discv5_nodes_match, METH_VARARGS, DOC_discv5_nodes_match},
  {"discv5_make_whoareyou", py_discv5_make_whoareyou, METH_VARARGS, DOC_discv5_make_whoareyou},
  {"discv5_read_whoareyou", py_discv5_read_whoareyou, METH_VARARGS, DOC_discv5_read_whoareyou},
  {"discv5_seal_message", py_discv5_seal_message, METH_VARARGS, DOC_discv5_seal_message},
  {"discv5_open_message", py_discv5_open_message, METH_VARARGS, DOC_discv5_open_message},
  {"discv5_seal_handshake", py_discv5_seal_handshake, METH_VARARGS, DOC_discv5_seal_handshake},
  {"discv5_open_handshake", py_discv5_open_handshake, METH_VARARGS, DOC_discv5_open_handshake},
  {"consensus_preset", py_consensus_preset, METH_VARARGS, DOC_consensus_preset},
  {"consensus_config", py_consensus_config, METH_VARARGS, DOC_consensus_config},
  {"consensus_parameters", py_consensus_parameters, METH_VARARGS, DOC_consensus_parameters},
  {"consensus_get_custody_groups", py_consensus_get_custody_groups, METH_VARARGS, DOC_consensus_get_custody_groups},
  {"consensus_compute_columns_for_custody_group", py_consensus_compute_columns_for_custody_group,
   METH_VARARGS, DOC_consensus_compute_columns_for_custody_group},
  {"consensus_get_custody_column_bits", py_consensus_get_custody_column_bits, METH_VARARGS,
   DOC_consensus_get_custody_column_bits},
  {"consensus_ssz_static", py_consensus_ssz_static, METH_VARARGS, DOC_consensus_ssz_static},
  {"consensus_api_json", py_consensus_api_json, METH_VARARGS, DOC_consensus_api_json},
  {"consensus_api_ssz", py_consensus_api_ssz, METH_VARARGS, DOC_consensus_api_ssz},
  {"consensus_api_resolve", py_consensus_api_resolve, METH_VARARGS, DOC_consensus_api_resolve},
  {"consensus_builder_api_json", py_consensus_builder_api_json, METH_VARARGS,
   DOC_consensus_builder_api_json},
  {"consensus_builder_api_ssz", py_consensus_builder_api_ssz, METH_VARARGS,
   DOC_consensus_builder_api_ssz},
  {"consensus_api_spec", py_consensus_api_spec, METH_VARARGS, DOC_consensus_api_spec},
  {"consensus_api_fork_schedule", py_consensus_api_fork_schedule,
   METH_VARARGS, DOC_consensus_api_fork_schedule},
  {"consensus_api_deposit_contract", py_consensus_api_deposit_contract,
   METH_VARARGS, DOC_consensus_api_deposit_contract},
  {"consensus_api_genesis", py_consensus_api_genesis, METH_VARARGS, DOC_consensus_api_genesis},
  {"consensus_api_state_query", py_consensus_api_state_query, METH_VARARGS,
   DOC_consensus_api_state_query},
  {"consensus_api_state_query_ssz", py_consensus_api_state_query_ssz, METH_VARARGS,
   DOC_consensus_api_state_query_ssz},
  {"consensus_api_validator_status", py_consensus_api_validator_status, METH_VARARGS,
   DOC_consensus_api_validator_status},
  {"consensus_api_builder_status", py_consensus_api_builder_status, METH_VARARGS,
   DOC_consensus_api_builder_status},
  {"consensus_api_registry_query", py_consensus_api_registry_query, METH_VARARGS,
   DOC_consensus_api_registry_query},
  {"consensus_api_validator_balances_ssz", py_consensus_api_validator_balances_ssz,
   METH_VARARGS, DOC_consensus_api_validator_balances_ssz},
  {"consensus_api_validator_identities_ssz", py_consensus_api_validator_identities_ssz,
   METH_VARARGS, DOC_consensus_api_validator_identities_ssz},
  {"consensus_api_block_query", py_consensus_api_block_query, METH_VARARGS,
   DOC_consensus_api_block_query},
  {"consensus_api_blobs", py_consensus_api_blobs, METH_VARARGS,
   DOC_consensus_api_blobs},
  {"consensus_api_blobs_ssz", py_consensus_api_blobs_ssz, METH_VARARGS,
   DOC_consensus_api_blobs_ssz},
  {"consensus_api_block_query_ssz", py_consensus_api_block_query_ssz, METH_VARARGS,
   DOC_consensus_api_block_query_ssz},
  {"consensus_api_header", py_consensus_api_header, METH_VARARGS,
   DOC_consensus_api_header},
  {"consensus_api_headers", py_consensus_api_headers, METH_VARARGS,
   DOC_consensus_api_headers},
  {"consensus_api_pool", py_consensus_api_pool, METH_VARARGS, DOC_consensus_api_pool},
  {"consensus_api_columns", py_consensus_api_columns, METH_VARARGS,
   DOC_consensus_api_columns},
  {"consensus_api_columns_ssz", py_consensus_api_columns_ssz, METH_VARARGS,
   DOC_consensus_api_columns_ssz},
  {"consensus_api_payload_envelope", py_consensus_api_payload_envelope, METH_VARARGS,
   DOC_consensus_api_payload_envelope},
  {"consensus_api_payload_envelope_ssz", py_consensus_api_payload_envelope_ssz, METH_VARARGS,
   DOC_consensus_api_payload_envelope_ssz},
  {"consensus_api_cached_envelope", py_consensus_api_cached_envelope, METH_VARARGS,
   DOC_consensus_api_cached_envelope},
  {"consensus_api_cached_envelope_ssz", py_consensus_api_cached_envelope_ssz, METH_VARARGS,
   DOC_consensus_api_cached_envelope_ssz},
  {"consensus_api_light_client_bootstrap", py_consensus_api_light_client_bootstrap, METH_VARARGS,
   DOC_consensus_api_light_client_bootstrap},
  {"consensus_api_light_client_bootstrap_ssz", py_consensus_api_light_client_bootstrap_ssz, METH_VARARGS,
   DOC_consensus_api_light_client_bootstrap_ssz},
  {"consensus_api_light_client_updates", py_consensus_api_light_client_updates, METH_VARARGS,
   DOC_consensus_api_light_client_updates},
  {"consensus_api_light_client_updates_ssz", py_consensus_api_light_client_updates_ssz, METH_VARARGS,
   DOC_consensus_api_light_client_updates_ssz},
  {"consensus_api_light_client_decode_updates", py_consensus_api_light_client_decode_updates, METH_VARARGS,
   DOC_consensus_api_light_client_decode_updates},
  {"consensus_api_light_client_latest", py_consensus_api_light_client_latest, METH_VARARGS,
   DOC_consensus_api_light_client_latest},
  {"consensus_api_attestation_data", py_consensus_api_attestation_data, METH_VARARGS,
   DOC_consensus_api_attestation_data},
  {"consensus_api_payload_attestation_data", py_consensus_api_payload_attestation_data, METH_VARARGS,
   DOC_consensus_api_payload_attestation_data},
  {"consensus_api_fork_choice", py_consensus_api_fork_choice, METH_VARARGS,
   DOC_consensus_api_fork_choice},
  {"consensus_api_chain_heads", py_consensus_api_chain_heads, METH_VARARGS,
   DOC_consensus_api_chain_heads},
  {"consensus_api_syncing", py_consensus_api_syncing, METH_VARARGS,
   DOC_consensus_api_syncing},
  {"consensus_api_chain_events", py_consensus_api_chain_events, METH_VARARGS,
   DOC_consensus_api_chain_events},
  {"consensus_api_fast_confirmation_event", py_consensus_api_fast_confirmation_event,
   METH_VARARGS, DOC_consensus_api_fast_confirmation_event},
  {"consensus_api_aggregate_attestation", py_consensus_api_aggregate_attestation, METH_VARARGS,
   DOC_consensus_api_aggregate_attestation},
  {"consensus_api_sync_committee_contribution", py_consensus_api_sync_committee_contribution, METH_VARARGS,
   DOC_consensus_api_sync_committee_contribution},
  {"consensus_api_liveness", py_consensus_api_liveness, METH_VARARGS,
   DOC_consensus_api_liveness},
  {"consensus_api_attestation_rewards", py_consensus_api_attestation_rewards, METH_VARARGS,
   DOC_consensus_api_attestation_rewards},
  {"consensus_api_sync_committee_rewards", py_consensus_api_sync_committee_rewards, METH_VARARGS,
   DOC_consensus_api_sync_committee_rewards},
  {"consensus_api_block_rewards", py_consensus_api_block_rewards, METH_VARARGS,
   DOC_consensus_api_block_rewards},
  {"consensus_api_consensus_block_value", py_consensus_api_consensus_block_value,
   METH_VARARGS, DOC_consensus_api_consensus_block_value},
  {"consensus_api_prefer_local_v3", py_consensus_api_prefer_local_v3, METH_VARARGS,
   DOC_consensus_api_prefer_local_v3},
  {"consensus_api_capped_bid_value", py_consensus_api_capped_bid_value, METH_VARARGS,
   DOC_consensus_api_capped_bid_value},
  {"consensus_api_bid_accepted", py_consensus_api_bid_accepted, METH_VARARGS,
   DOC_consensus_api_bid_accepted},
  {"consensus_api_select_payload", py_consensus_api_select_payload, METH_VARARGS,
   DOC_consensus_api_select_payload},
  {"consensus_api_builder_config_terms", py_consensus_api_builder_config_terms, METH_VARARGS,
   DOC_consensus_api_builder_config_terms},
  {"consensus_api_duties", py_consensus_api_duties, METH_VARARGS,
   DOC_consensus_api_duties},
  {"consensus_api_committees", py_consensus_api_committees, METH_VARARGS,
   DOC_consensus_api_committees},
  {"consensus_api_sync_committees", py_consensus_api_sync_committees, METH_VARARGS,
   DOC_consensus_api_sync_committees},
  {"consensus_api_ptc", py_consensus_api_ptc, METH_VARARGS,
   DOC_consensus_api_ptc},
  {"consensus_api_ptc_ssz", py_consensus_api_ptc_ssz, METH_VARARGS,
   DOC_consensus_api_ptc_ssz},
  {"consensus_is_valid_builder_signature", py_consensus_is_valid_builder_signature,
   METH_VARARGS, DOC_consensus_is_valid_builder_signature},
  {"consensus_process_registration", py_consensus_process_registration,
   METH_VARARGS, DOC_consensus_process_registration},
  {"consensus_is_eligible_for_bid", py_consensus_is_eligible_for_bid,
   METH_VARARGS, DOC_consensus_is_eligible_for_bid},
  {"consensus_process_bid", py_consensus_process_bid,
   METH_VARARGS, DOC_consensus_process_bid},
  {"consensus_is_eligible_for_bid_gloas", py_consensus_is_eligible_for_bid_gloas,
   METH_VARARGS, DOC_consensus_is_eligible_for_bid_gloas},
  {"consensus_validate_bid", py_consensus_validate_bid,
   METH_VARARGS, DOC_consensus_validate_bid},
  {"consensus_unblind_signed_blinded_block", py_consensus_unblind_signed_blinded_block,
   METH_VARARGS, DOC_consensus_unblind_signed_blinded_block},
  {"consensus_submit_blinded_block_status", py_consensus_submit_blinded_block_status,
   METH_VARARGS, DOC_consensus_submit_blinded_block_status},
  {"consensus_submit_signed_block_status", py_consensus_submit_signed_block_status,
   METH_VARARGS, DOC_consensus_submit_signed_block_status},
  {"consensus_verify_builder_request_auth_signature",
   py_consensus_verify_builder_request_auth_signature,
   METH_VARARGS, DOC_consensus_verify_builder_request_auth_signature},
  {"consensus_builder_request_auth_failures", py_consensus_builder_request_auth_failures,
   METH_VARARGS, DOC_consensus_builder_request_auth_failures},
  {"consensus_builder_preferences_failures", py_consensus_builder_preferences_failures,
   METH_VARARGS, DOC_consensus_builder_preferences_failures},
  {"consensus_default_auth_data", py_consensus_default_auth_data,
   METH_VARARGS, DOC_consensus_default_auth_data},
  {"consensus_relay_submission_bid", py_consensus_relay_submission_bid,
   METH_VARARGS, DOC_consensus_relay_submission_bid},
  {"consensus_relay_verify_bid_value", py_consensus_relay_verify_bid_value,
   METH_VARARGS, DOC_consensus_relay_verify_bid_value},
  {"consensus_relay_validators", py_consensus_relay_validators,
   METH_VARARGS, DOC_consensus_relay_validators},
  {"consensus_keymanager_json", py_consensus_keymanager_json, METH_VARARGS,
   DOC_consensus_keymanager_json},
  {"consensus_keymanager_run", py_consensus_keymanager_run, METH_VARARGS,
   DOC_consensus_keymanager_run},
  {"consensus_relay_validator_registration", py_consensus_relay_validator_registration,
   METH_VARARGS, DOC_consensus_relay_validator_registration},
  {"consensus_relay_delivered_payload", py_consensus_relay_delivered_payload,
   METH_VARARGS, DOC_consensus_relay_delivered_payload},
  {"consensus_relay_received_bid", py_consensus_relay_received_bid,
   METH_VARARGS, DOC_consensus_relay_received_bid},
  {"consensus_relay_delivered_keeps", py_consensus_relay_delivered_keeps,
   METH_VARARGS, DOC_consensus_relay_delivered_keeps},
  {"consensus_relay_received_keeps", py_consensus_relay_received_keeps,
   METH_VARARGS, DOC_consensus_relay_received_keeps},
  {"consensus_relay_sort_delivered", py_consensus_relay_sort_delivered,
   METH_VARARGS, DOC_consensus_relay_sort_delivered},
  {"consensus_builder_bid_value", py_consensus_builder_bid_value,
   METH_VARARGS, DOC_consensus_builder_bid_value},
  {"consensus_consensus_version", py_consensus_consensus_version,
   METH_VARARGS, DOC_consensus_consensus_version},
  {"consensus_consensus_version_fork", py_consensus_consensus_version_fork,
   METH_VARARGS, DOC_consensus_consensus_version_fork},
  {"consensus_merkle_proof", py_consensus_merkle_proof, METH_VARARGS, DOC_consensus_merkle_proof},
  {"consensus_upgrade_operation", py_consensus_upgrade_operation, METH_VARARGS,
   DOC_consensus_upgrade_operation},
  {"consensus_verify_blob_sidecar_inclusion_proof", py_consensus_verify_blob_sidecar_inclusion_proof,
   METH_VARARGS, DOC_consensus_verify_blob_sidecar_inclusion_proof},
  {"consensus_process_operation", py_consensus_process_operation, METH_VARARGS,
   DOC_consensus_process_operation},
  {"consensus_light_client_sync", py_consensus_light_client_sync, METH_VARARGS,
   DOC_consensus_light_client_sync},
  {"consensus_is_better_update", py_consensus_is_better_update, METH_VARARGS,
   DOC_consensus_is_better_update},
  {"consensus_genesis_block", py_consensus_genesis_block, METH_VARARGS,
   DOC_consensus_genesis_block},
  {"consensus_create_light_client_bootstrap", py_consensus_create_light_client_bootstrap,
   METH_VARARGS, DOC_consensus_create_light_client_bootstrap},
  {"consensus_create_light_client_update", py_consensus_create_light_client_update,
   METH_VARARGS, DOC_consensus_create_light_client_update},
  {"consensus_light_client_update_as", py_consensus_light_client_update_as, METH_VARARGS,
   DOC_consensus_light_client_update_as},
  {"consensus_light_client_gossip_full_node", py_consensus_light_client_gossip_full_node,
   METH_VARARGS, DOC_consensus_light_client_gossip_full_node},
  {"consensus_light_client_gossip_light_client", py_consensus_light_client_gossip_light_client,
   METH_VARARGS, DOC_consensus_light_client_gossip_light_client},
  {"consensus_block_to_light_client_header", py_consensus_block_to_light_client_header,
   METH_VARARGS, DOC_consensus_block_to_light_client_header},
  {"consensus_light_client_update_proofs", py_consensus_light_client_update_proofs,
   METH_VARARGS, DOC_consensus_light_client_update_proofs},
  {"consensus_compute_fork_digest", py_consensus_compute_fork_digest, METH_VARARGS,
   DOC_consensus_compute_fork_digest},
  {"consensus_enr_fork_id", py_consensus_enr_fork_id, METH_VARARGS, DOC_consensus_enr_fork_id},
  {"consensus_next_fork_digest", py_consensus_next_fork_digest, METH_VARARGS,
   DOC_consensus_next_fork_digest},
  {"consensus_bootnode_fork_id", py_consensus_bootnode_fork_id, METH_VARARGS,
   DOC_consensus_bootnode_fork_id},
  {"consensus_enr_record", py_consensus_enr_record, METH_VARARGS, DOC_consensus_enr_record},
  {"consensus_digest_epochs", py_consensus_digest_epochs, METH_VARARGS,
   DOC_consensus_digest_epochs},
  {"consensus_fork_of_digest", py_consensus_fork_of_digest, METH_VARARGS,
   DOC_consensus_fork_of_digest},
  {"consensus_digests_identify", py_consensus_digests_identify, METH_VARARGS,
   DOC_consensus_digests_identify},
  {"consensus_process_epoch", py_consensus_process_epoch, METH_VARARGS,
   DOC_consensus_process_epoch},
  {"consensus_rewards_deltas", py_consensus_rewards_deltas, METH_VARARGS,
   DOC_consensus_rewards_deltas},
  {"consensus_rewards_deltas_batch", py_consensus_rewards_deltas_batch, METH_VARARGS,
   DOC_consensus_rewards_deltas_batch},
  {"consensus_upgrade_state", py_consensus_upgrade_state, METH_VARARGS,
   DOC_consensus_upgrade_state},
  {"consensus_process_slots", py_consensus_process_slots, METH_VARARGS,
   DOC_consensus_process_slots},
  {"consensus_state_transition", py_consensus_state_transition, METH_VARARGS,
   DOC_consensus_state_transition},
  {"consensus_state_transition_across", py_consensus_state_transition_across, METH_VARARGS,
   DOC_consensus_state_transition_across},
  {"consensus_state_transitions", py_consensus_state_transitions, METH_VARARGS,
   DOC_consensus_state_transitions},
  {"consensus_state_transitions_across", py_consensus_state_transitions_across, METH_VARARGS,
   DOC_consensus_state_transitions_across},
  {"consensus_fork_choice", py_consensus_fork_choice, METH_VARARGS, DOC_consensus_fork_choice},
  {"consensus_gossip_validation", py_consensus_gossip_validation, METH_VARARGS,
    DOC_consensus_gossip_validation},
  {"consensus_api_post", py_consensus_api_post, METH_VARARGS,
   DOC_consensus_api_post},
  {"consensus_api_gossip_event", py_consensus_api_gossip_event, METH_VARARGS,
   DOC_consensus_api_gossip_event},
  {"consensus_initialize_genesis", py_consensus_initialize_genesis, METH_VARARGS,
   DOC_consensus_initialize_genesis},
  {"consensus_is_valid_genesis_state", py_consensus_is_valid_genesis_state, METH_VARARGS,
   DOC_consensus_is_valid_genesis_state},
  {"consensus_deposit_tree_new", py_consensus_deposit_tree_new, METH_VARARGS,
   DOC_consensus_deposit_tree_new},
  {"consensus_deposit_tree_push_leaf", py_consensus_deposit_tree_push_leaf, METH_VARARGS,
   DOC_consensus_deposit_tree_push_leaf},
  {"consensus_deposit_tree_push_leaves", py_consensus_deposit_tree_push_leaves, METH_VARARGS,
   DOC_consensus_deposit_tree_push_leaves},
  {"consensus_deposit_tree_get_root", py_consensus_deposit_tree_get_root, METH_VARARGS,
   DOC_consensus_deposit_tree_get_root},
  {"consensus_deposit_tree_finalize", py_consensus_deposit_tree_finalize, METH_VARARGS,
   DOC_consensus_deposit_tree_finalize},
  {"consensus_deposit_tree_get_proof", py_consensus_deposit_tree_get_proof, METH_VARARGS,
   DOC_consensus_deposit_tree_get_proof},
  {"consensus_deposit_tree_get_snapshot", py_consensus_deposit_tree_get_snapshot, METH_VARARGS,
   DOC_consensus_deposit_tree_get_snapshot},
  {"consensus_deposit_tree_from_snapshot", py_consensus_deposit_tree_from_snapshot, METH_VARARGS,
   DOC_consensus_deposit_tree_from_snapshot},
  {"consensus_deposit_tree_snapshot_calculate_root", py_consensus_deposit_tree_snapshot_calculate_root, METH_VARARGS,
   DOC_consensus_deposit_tree_snapshot_calculate_root},
  {"consensus_compute_weak_subjectivity_period", py_consensus_compute_weak_subjectivity_period,
   METH_VARARGS, DOC_consensus_compute_weak_subjectivity_period},
  {"consensus_is_within_weak_subjectivity_period",
   py_consensus_is_within_weak_subjectivity_period, METH_VARARGS,
   DOC_consensus_is_within_weak_subjectivity_period},
  {"consensus_get_committee_assignment", py_consensus_get_committee_assignment, METH_VARARGS,
   DOC_consensus_get_committee_assignment},
  {"consensus_is_proposer", py_consensus_is_proposer, METH_VARARGS,
   DOC_consensus_is_proposer},
  {"consensus_is_assigned_to_sync_committee",
   py_consensus_is_assigned_to_sync_committee, METH_VARARGS,
   DOC_consensus_is_assigned_to_sync_committee},
  {"consensus_compute_subnets_for_sync_committee",
   py_consensus_compute_subnets_for_sync_committee, METH_VARARGS,
   DOC_consensus_compute_subnets_for_sync_committee},
  {"consensus_get_ptc_assignment", py_consensus_get_ptc_assignment, METH_VARARGS,
   DOC_consensus_get_ptc_assignment},
  {"consensus_get_upcoming_proposal_slots", py_consensus_get_upcoming_proposal_slots,
   METH_VARARGS, DOC_consensus_get_upcoming_proposal_slots},
  {"consensus_get_validator_signature", py_consensus_get_validator_signature, METH_VARARGS,
   DOC_consensus_get_validator_signature},
  {"consensus_get_attestation_data", py_consensus_get_attestation_data, METH_VARARGS,
   DOC_consensus_get_attestation_data},
  {"consensus_get_aggregate_signature", py_consensus_get_aggregate_signature, METH_VARARGS,
   DOC_consensus_get_aggregate_signature},
  {"consensus_construct_attestation", py_consensus_construct_attestation, METH_VARARGS,
   DOC_consensus_construct_attestation},
  {"consensus_construct_single_attestation", py_consensus_construct_single_attestation,
   METH_VARARGS, DOC_consensus_construct_single_attestation},
  {"consensus_construct_aggregate", py_consensus_construct_aggregate, METH_VARARGS,
   DOC_consensus_construct_aggregate},
  {"consensus_construct_aggregate_of_single_attestations",
   py_consensus_construct_aggregate_of_single_attestations, METH_VARARGS,
   DOC_consensus_construct_aggregate_of_single_attestations},
  {"consensus_construct_sync_committee_contribution",
   py_consensus_construct_sync_committee_contribution, METH_VARARGS,
   DOC_consensus_construct_sync_committee_contribution},
  {"consensus_process_sync_committee_contributions",
   py_consensus_process_sync_committee_contributions, METH_VARARGS,
   DOC_consensus_process_sync_committee_contributions},
  {"consensus_read_slashing_interchange", py_consensus_read_slashing_interchange, METH_VARARGS,
   DOC_consensus_read_slashing_interchange},
  {"consensus_import_slashing_interchange", py_consensus_import_slashing_interchange,
   METH_VARARGS, DOC_consensus_import_slashing_interchange},
  {"consensus_read_signing_request", py_consensus_read_signing_request, METH_VARARGS,
   DOC_consensus_read_signing_request},
  {"consensus_signing_request_root", py_consensus_signing_request_root, METH_VARARGS,
   DOC_consensus_signing_request_root},
  {"consensus_remote_signer_sign", py_consensus_remote_signer_sign, METH_VARARGS,
   DOC_consensus_remote_signer_sign},
  {"consensus_remote_signer_public_keys", py_consensus_remote_signer_public_keys, METH_VARARGS,
   DOC_consensus_remote_signer_public_keys},
  {"consensus_check_block_signing", py_consensus_check_block_signing, METH_VARARGS,
   DOC_consensus_check_block_signing},
  {"consensus_check_attestation_signing", py_consensus_check_attestation_signing, METH_VARARGS,
   DOC_consensus_check_attestation_signing},
  {"consensus_record_block_signing", py_consensus_record_block_signing, METH_VARARGS,
   DOC_consensus_record_block_signing},
  {"consensus_record_attestation_signing", py_consensus_record_attestation_signing,
   METH_VARARGS, DOC_consensus_record_attestation_signing},
  {"consensus_is_execution_block", py_consensus_is_execution_block, METH_VARARGS,
   DOC_consensus_is_execution_block},
  {"consensus_is_optimistic_candidate_block", py_consensus_is_optimistic_candidate_block,
   METH_VARARGS, DOC_consensus_is_optimistic_candidate_block},
  {"consensus_latest_verified_ancestor", py_consensus_latest_verified_ancestor, METH_VARARGS,
   DOC_consensus_latest_verified_ancestor},
  {"consensus_on_valid_payload", py_consensus_on_valid_payload, METH_VARARGS,
   DOC_consensus_on_valid_payload},
  {"consensus_on_invalidated_payload", py_consensus_on_invalidated_payload, METH_VARARGS,
   DOC_consensus_on_invalidated_payload},
  {"consensus_is_optimistic_node", py_consensus_is_optimistic_node, METH_VARARGS,
   DOC_consensus_is_optimistic_node},
  {"consensus_inclusion_list_satisfaction", py_consensus_inclusion_list_satisfaction,
   METH_VARARGS, DOC_consensus_inclusion_list_satisfaction},
  {"consensus_is_optimistic_restricted_domain", py_consensus_is_optimistic_restricted_domain,
   METH_VARARGS, DOC_consensus_is_optimistic_restricted_domain},
  {"consensus_get_eth1_vote", py_consensus_get_eth1_vote, METH_VARARGS,
   DOC_consensus_get_eth1_vote},
  {"consensus_get_eth1_pending_deposit_count", py_consensus_get_eth1_pending_deposit_count,
   METH_VARARGS, DOC_consensus_get_eth1_pending_deposit_count},
  {"consensus_compute_new_state_root", py_consensus_compute_new_state_root, METH_VARARGS,
   DOC_consensus_compute_new_state_root},
  {"consensus_compute_on_chain_aggregate", py_consensus_compute_on_chain_aggregate,
   METH_VARARGS, DOC_consensus_compute_on_chain_aggregate},
  {"consensus_get_execution_requests", py_consensus_get_execution_requests, METH_VARARGS,
   DOC_consensus_get_execution_requests},
  {"consensus_get_execution_payload_bid", py_consensus_get_execution_payload_bid, METH_VARARGS,
   DOC_consensus_get_execution_payload_bid},
  {"consensus_get_self_built_execution_payload_bid",
   py_consensus_get_self_built_execution_payload_bid, METH_VARARGS,
   DOC_consensus_get_self_built_execution_payload_bid},
  {"consensus_get_execution_payload_envelope", py_consensus_get_execution_payload_envelope,
   METH_VARARGS, DOC_consensus_get_execution_payload_envelope},
  {"consensus_get_validators_custody_requirement",
   py_consensus_get_validators_custody_requirement, METH_VARARGS,
   DOC_consensus_get_validators_custody_requirement},
  {"consensus_verify_data_column_sidecar", py_consensus_verify_data_column_sidecar, METH_VARARGS,
   DOC_consensus_verify_data_column_sidecar},
  {"consensus_verify_data_column_sidecar_inclusion_proof",
   py_consensus_verify_data_column_sidecar_inclusion_proof, METH_VARARGS,
   DOC_consensus_verify_data_column_sidecar_inclusion_proof},
  {"consensus_verify_data_column_sidecar_kzg_proofs",
   py_consensus_verify_data_column_sidecar_kzg_proofs, METH_VARARGS,
   DOC_consensus_verify_data_column_sidecar_kzg_proofs},
  {"consensus_verify_partial_data_column_header_inclusion_proof",
   py_consensus_verify_partial_data_column_header_inclusion_proof, METH_VARARGS,
   DOC_consensus_verify_partial_data_column_header_inclusion_proof},
  {"consensus_verify_partial_data_column_sidecar_kzg_proofs",
   py_consensus_verify_partial_data_column_sidecar_kzg_proofs, METH_VARARGS,
   DOC_consensus_verify_partial_data_column_sidecar_kzg_proofs},
  {"consensus_compute_matrix", py_consensus_compute_matrix, METH_VARARGS,
   DOC_consensus_compute_matrix},
  {"consensus_recover_matrix", py_consensus_recover_matrix, METH_VARARGS,
   DOC_consensus_recover_matrix},
  {"consensus_get_data_column_sidecars_from_block",
   py_consensus_get_data_column_sidecars_from_block, METH_VARARGS,
   DOC_consensus_get_data_column_sidecars_from_block},
  {"consensus_get_data_column_sidecars_from_column_sidecar",
   py_consensus_get_data_column_sidecars_from_column_sidecar, METH_VARARGS,
   DOC_consensus_get_data_column_sidecars_from_column_sidecar},
  {"consensus_compute_shuffled_permutation", py_consensus_compute_shuffled_permutation,
   METH_VARARGS, DOC_consensus_compute_shuffled_permutation},
  {"consensus_compute_shuffled_index", py_consensus_compute_shuffled_index, METH_VARARGS,
   DOC_consensus_compute_shuffled_index},
  {"consensus_reqresp_protocol_ids", py_consensus_reqresp_protocol_ids, METH_VARARGS,
   DOC_consensus_reqresp_protocol_ids},
  {"consensus_reqresp_parse_protocol_id", py_consensus_reqresp_parse_protocol_id, METH_VARARGS,
   DOC_consensus_reqresp_parse_protocol_id},
  {"consensus_reqresp_message", py_consensus_reqresp_message, METH_VARARGS,
   DOC_consensus_reqresp_message},
  {"consensus_compute_min_epochs_for_block_requests",
   py_consensus_compute_min_epochs_for_block_requests, METH_VARARGS,
   DOC_consensus_compute_min_epochs_for_block_requests},
  {"consensus_gossip_topics", py_consensus_gossip_topics, METH_VARARGS,
   DOC_consensus_gossip_topics},
  {"consensus_reqresp_request_bounds", py_consensus_reqresp_request_bounds, METH_VARARGS,
   DOC_consensus_reqresp_request_bounds},
  {"consensus_reqresp_response_bounds", py_consensus_reqresp_response_bounds, METH_VARARGS,
   DOC_consensus_reqresp_response_bounds},
  {"consensus_reqresp_decode_chunk", py_consensus_reqresp_decode_chunk, METH_VARARGS,
   DOC_consensus_reqresp_decode_chunk},
  {"consensus_reqresp_response_valid", py_consensus_reqresp_response_valid, METH_VARARGS,
   DOC_consensus_reqresp_response_valid},
  {"consensus_gossip_topic_bound", py_consensus_gossip_topic_bound, METH_VARARGS,
   DOC_consensus_gossip_topic_bound},
  {"consensus_gossip_decode_at_topic", py_consensus_gossip_decode_at_topic, METH_VARARGS,
   DOC_consensus_gossip_decode_at_topic},
  {"consensus_compute_subnet_for_attestation", py_consensus_compute_subnet_for_attestation,
   METH_VARARGS, DOC_consensus_compute_subnet_for_attestation},
  {"consensus_compute_subnet_for_blob_sidecar", py_consensus_compute_subnet_for_blob_sidecar,
   METH_VARARGS, DOC_consensus_compute_subnet_for_blob_sidecar},
  {"consensus_compute_subnet_for_data_column_sidecar",
   py_consensus_compute_subnet_for_data_column_sidecar, METH_VARARGS,
   DOC_consensus_compute_subnet_for_data_column_sidecar},
  {"consensus_compute_subscribed_subnets", py_consensus_compute_subscribed_subnets,
   METH_VARARGS, DOC_consensus_compute_subscribed_subnets},
  {"reqresp_max_compressed_len", py_reqresp_max_compressed_len, METH_VARARGS, DOC_reqresp_max_compressed_len},
  {"reqresp_decode_payload", py_reqresp_decode_payload, METH_VARARGS, DOC_reqresp_decode_payload},
  {"reqresp_decode_response_chunk", py_reqresp_decode_response_chunk, METH_VARARGS, DOC_reqresp_decode_response_chunk},
  {"reqresp_encode_payload", py_reqresp_encode_payload, METH_VARARGS, DOC_reqresp_encode_payload},
  {"reqresp_encode_response_chunk", py_reqresp_encode_response_chunk, METH_VARARGS,
   DOC_reqresp_encode_response_chunk},
  {"block_header_hash", py_block_header_hash, METH_VARARGS, DOC_block_header_hash},
  {"block_reencode", py_block_reencode, METH_VARARGS, DOC_block_reencode},
  {"pow_block_difficulty", py_pow_block_difficulty, METH_VARARGS, DOC_pow_block_difficulty},
  {"pow_chain_forks", py_pow_chain_forks, METH_VARARGS, DOC_pow_chain_forks},
  {"pow_seal_hash", py_pow_seal_hash, METH_VARARGS, DOC_pow_seal_hash},
  {"pow_check", py_pow_check, METH_VARARGS, DOC_pow_check},
  {"pow_validate_ommers", py_pow_validate_ommers, METH_VARARGS, DOC_pow_validate_ommers},
  {"block_transactions_root", py_block_transactions_root, METH_VARARGS, DOC_block_transactions_root},
  {"block_withdrawals_root", py_block_withdrawals_root, METH_VARARGS, DOC_block_withdrawals_root},
  {"block_deposit_requests", py_block_deposit_requests, METH_VARARGS, DOC_block_deposit_requests},
  {"block_requests_hash", py_block_requests_hash, METH_VARARGS, DOC_block_requests_hash},
  {"block_access_list_hash", py_block_access_list_hash, METH_VARARGS, DOC_block_access_list_hash},
  {"block_access_list_check", py_block_access_list_check, METH_VARARGS, DOC_block_access_list_check},
  {"block_validate_size", py_block_validate_size, METH_VARARGS, DOC_block_validate_size},
  {"fees_base_fee_per_gas", py_fees_base_fee_per_gas, METH_VARARGS, DOC_fees_base_fee_per_gas},
  {"fees_fake_exponential", py_fees_fake_exponential, METH_VARARGS, DOC_fees_fake_exponential},
  {"fees_base_fee_per_blob_gas", py_fees_base_fee_per_blob_gas, METH_VARARGS, DOC_fees_base_fee_per_blob_gas},
  {"fees_blob_data_fee", py_fees_blob_data_fee, METH_VARARGS, DOC_fees_blob_data_fee},
  {"fees_excess_blob_gas", py_fees_excess_blob_gas, METH_VARARGS, DOC_fees_excess_blob_gas},
  {"evm_word_op", py_evm_word_op, METH_VARARGS, DOC_evm_word_op},
  {"evm_immediate_depths", py_evm_immediate_depths, METH_VARARGS, DOC_evm_immediate_depths},
  {"evm_memory_gas_cost", py_evm_memory_gas_cost, METH_VARARGS, DOC_evm_memory_gas_cost},
  {"evm_extend_memory", py_evm_extend_memory, METH_VARARGS, DOC_evm_extend_memory},
  {"evm_create_address", py_evm_create_address, METH_VARARGS, DOC_evm_create_address},
  {"evm_create2_address", py_evm_create2_address, METH_VARARGS, DOC_evm_create2_address},
  {"rlp_encode", py_rlp_encode, METH_VARARGS, DOC_rlp_encode},
  {"rlp_decode", py_rlp_decode, METH_VARARGS, DOC_rlp_decode},
  {"rlp_decode_as", py_rlp_decode_as, METH_VARARGS, DOC_rlp_decode_as},
  {"ssz_serialize", py_ssz_serialize, METH_VARARGS, DOC_ssz_serialize},
  {"ssz_deserialize", py_ssz_deserialize, METH_VARARGS, DOC_ssz_deserialize},
  {"ssz_hash_tree_root", py_ssz_hash_tree_root, METH_VARARGS, DOC_ssz_hash_tree_root},
  {"ssz_generalized_index", py_ssz_generalized_index, METH_VARARGS, DOC_ssz_generalized_index},
  {"ssz_merkle_proof", py_ssz_merkle_proof, METH_VARARGS, DOC_ssz_merkle_proof},
  {"ssz_merkleize_chunks", py_ssz_merkleize_chunks, METH_VARARGS, DOC_ssz_merkleize_chunks},
  {"ssz_verify_merkle_proof", py_ssz_verify_merkle_proof, METH_VARARGS, DOC_ssz_verify_merkle_proof},
  {"ssz_merkle_multiproof", py_ssz_merkle_multiproof, METH_VARARGS, DOC_ssz_merkle_multiproof},
  {"ssz_verify_merkle_multiproof", py_ssz_verify_merkle_multiproof, METH_VARARGS, DOC_ssz_verify_merkle_multiproof},
  {"ssz_value_of_json", py_ssz_value_of_json, METH_VARARGS, DOC_ssz_value_of_json},
  {"ssz_json_of_value", py_ssz_json_of_value, METH_VARARGS, DOC_ssz_json_of_value},
  {"rlpx_ecies_encrypt", py_rlpx_ecies_encrypt, METH_VARARGS, DOC_rlpx_ecies_encrypt},
  {"rlpx_ecies_decrypt", py_rlpx_ecies_decrypt, METH_VARARGS, DOC_rlpx_ecies_decrypt},
  {"devp2p_decode_message", py_devp2p_decode_message, METH_VARARGS, DOC_devp2p_decode_message},
  {"devp2p_encode_message", py_devp2p_encode_message, METH_VARARGS, DOC_devp2p_encode_message},
  {"devp2p_route", py_devp2p_route, METH_VARARGS, DOC_devp2p_route},
  {"devp2p_session", py_devp2p_session, METH_VARARGS, DOC_devp2p_session},
  {"discv4_decode", py_discv4_decode, METH_VARARGS, DOC_discv4_decode},
  {"discv4_encode", py_discv4_encode, METH_VARARGS, DOC_discv4_encode},
  {"discv4_record_signed_by", py_discv4_record_signed_by, METH_VARARGS, DOC_discv4_record_signed_by},
  {"discv4_receive", py_discv4_receive, METH_VARARGS, DOC_discv4_receive},
  {"discv4_accept_enr_response", py_discv4_accept_enr_response, METH_VARARGS,
   DOC_discv4_accept_enr_response},
  {"dnsdisc_parse_entry", py_dnsdisc_parse_entry, METH_VARARGS, DOC_dnsdisc_parse_entry},
  {"dnsdisc_subdomain", py_dnsdisc_subdomain, METH_VARARGS, DOC_dnsdisc_subdomain},
  {"dnsdisc_verify_root", py_dnsdisc_verify_root, METH_VARARGS, DOC_dnsdisc_verify_root},
  {"dnsdisc_parse_url", py_dnsdisc_parse_url, METH_VARARGS, DOC_dnsdisc_parse_url},
  {"dnsdisc_resolve", py_dnsdisc_resolve, METH_VARARGS, DOC_dnsdisc_resolve},
  {"dnsdisc_sign_root", py_dnsdisc_sign_root, METH_VARARGS, DOC_dnsdisc_sign_root},
  {"fork_id", py_fork_id, METH_VARARGS, DOC_fork_id},
  {"fork_id_schedule", py_fork_id_schedule, METH_VARARGS, DOC_fork_id_schedule},
  {"fork_id_encode", py_fork_id_encode, METH_VARARGS, DOC_fork_id_encode},
  {"mainnet_fork_id", py_mainnet_fork_id, METH_VARARGS, DOC_mainnet_fork_id},
  {"fork_id_validate", py_fork_id_validate, METH_VARARGS, DOC_fork_id_validate},
  {"eth_message_decode", py_eth_message_decode, METH_VARARGS, DOC_eth_message_decode},
  {"eth_check_status", py_eth_check_status, METH_VARARGS, DOC_eth_check_status},
  {"eth_check_headers", py_eth_check_headers, METH_VARARGS, DOC_eth_check_headers},
  {"eth_check_pooled", py_eth_check_pooled, METH_VARARGS, DOC_eth_check_pooled},
  {"eth_session", py_eth_session, METH_VARARGS, DOC_eth_session},
  {"eth_wire_hash", py_eth_wire_hash, METH_VARARGS, DOC_eth_wire_hash},
  {"eth_receipts_match", py_eth_receipts_match, METH_VARARGS, DOC_eth_receipts_match},
  {"eth_check_body", py_eth_check_body, METH_VARARGS, DOC_eth_check_body},
  {"eth_access_lists_answer", py_eth_access_lists_answer, METH_VARARGS, DOC_eth_access_lists_answer},
  {"eth_check_partial_receipts", py_eth_check_partial_receipts, METH_VARARGS, DOC_eth_check_partial_receipts},
  {"snap_message_decode", py_snap_message_decode, METH_VARARGS, DOC_snap_message_decode},
  {"snap_codes_answer", py_snap_codes_answer, METH_VARARGS, DOC_snap_codes_answer},
  {"snap_access_lists_answer", py_snap_access_lists_answer, METH_VARARGS, DOC_snap_access_lists_answer},
  {"snap_trie_nodes_answer", py_snap_trie_nodes_answer, METH_VARARGS, DOC_snap_trie_nodes_answer},
  {"snap_full_account", py_snap_full_account, METH_VARARGS, DOC_snap_full_account},
  {"snap_verify_account_range", py_snap_verify_account_range, METH_VARARGS, DOC_snap_verify_account_range},
  {"snap_verify_storage_ranges", py_snap_verify_storage_ranges, METH_VARARGS, DOC_snap_verify_storage_ranges},
  {"era1_decode", py_era1_decode, METH_VARARGS, DOC_era1_decode},
  {"e2hs_decode", py_e2hs_decode, METH_VARARGS, DOC_e2hs_decode},
  {"e2hs_file_name", py_e2hs_file_name, METH_VARARGS, DOC_e2hs_file_name},
  {"ere_decode", py_ere_decode, METH_VARARGS, DOC_ere_decode},
  {"ere_file_name", py_ere_file_name, METH_VARARGS, DOC_ere_file_name},
  {"era_decode", py_era_decode, METH_VARARGS, DOC_era_decode},
  {"snappy_decompress", py_snappy_decompress, METH_VARARGS, DOC_snappy_decompress},
  {"snappy_compress", py_snappy_compress, METH_VARARGS, DOC_snappy_compress},
  {"snappy_decode_frames", py_snappy_decode_frames, METH_VARARGS, DOC_snappy_decode_frames},
  {"snappy_encode_frames_literal", py_snappy_encode_frames_literal, METH_VARARGS, DOC_snappy_encode_frames_literal},
  {"snappy_encode_frames", py_snappy_encode_frames, METH_VARARGS, DOC_snappy_encode_frames},
  {"snappy_masked_crc", py_snappy_masked_crc, METH_VARARGS, DOC_snappy_masked_crc},
  {"varint_encode", py_varint_encode, METH_VARARGS, DOC_varint_encode},
  {"varint_decode", py_varint_decode, METH_VARARGS, DOC_varint_decode},
  {"uvarint_encode", py_uvarint_encode, METH_VARARGS, DOC_uvarint_encode},
  {"uvarint_decode", py_uvarint_decode, METH_VARARGS, DOC_uvarint_decode},
  {"quic_initial_secrets", py_quic_initial_secrets, METH_VARARGS, DOC_quic_initial_secrets},
  {"quic_packet_keys", py_quic_packet_keys, METH_VARARGS, DOC_quic_packet_keys},
  {"quic_tls_client_start", py_quic_tls_client_start, METH_VARARGS, DOC_quic_tls_client_start},
  {"quic_tls_server_start", py_quic_tls_server_start, METH_VARARGS, DOC_quic_tls_server_start},
  {"quic_tls_client_step", py_quic_tls_client_step, METH_VARARGS, DOC_quic_tls_client_step},
  {"quic_tls_server_step", py_quic_tls_server_step, METH_VARARGS, DOC_quic_tls_server_step},
  {"quic_tls_key_schedule", py_quic_tls_key_schedule, METH_VARARGS, DOC_quic_tls_key_schedule},
  {"quic_tls_derive_secret", py_quic_tls_derive_secret, METH_VARARGS, DOC_quic_tls_derive_secret},
  {"quic_tls_finished", py_quic_tls_finished, METH_VARARGS, DOC_quic_tls_finished},
  {"quic_tls_message_encode", py_quic_tls_message_encode, METH_VARARGS, DOC_quic_tls_message_encode},
  {"quic_tls_message_decode", py_quic_tls_message_decode, METH_VARARGS, DOC_quic_tls_message_decode},
  {"quic_tls_payload_encode", py_quic_tls_payload_encode, METH_VARARGS, DOC_quic_tls_payload_encode},
  {"quic_tls_payload_decode", py_quic_tls_payload_decode, METH_VARARGS, DOC_quic_tls_payload_decode},
  {"quic_tls_transcript", py_quic_tls_transcript, METH_VARARGS, DOC_quic_tls_transcript},
  {"quic_tls_certificate_verify_input", py_quic_tls_certificate_verify_input, METH_VARARGS, DOC_quic_tls_certificate_verify_input},
  {"quic_protect", py_quic_protect, METH_VARARGS, DOC_quic_protect},
  {"quic_unprotect", py_quic_unprotect, METH_VARARGS, DOC_quic_unprotect},
  {"quic_retry_tag", py_quic_retry_tag, METH_VARARGS, DOC_quic_retry_tag},
  {"quic_varint_encode", py_quic_varint_encode, METH_VARARGS, DOC_quic_varint_encode},
  {"quic_varint_decode", py_quic_varint_decode, METH_VARARGS, DOC_quic_varint_decode},
  {"quic_header_encode", py_quic_header_encode, METH_VARARGS, DOC_quic_header_encode},
  {"quic_header_decode", py_quic_header_decode, METH_VARARGS, DOC_quic_header_decode},
  {"quic_frame_encode", py_quic_frame_encode, METH_VARARGS, DOC_quic_frame_encode},
  {"quic_frame_decode", py_quic_frame_decode, METH_VARARGS, DOC_quic_frame_decode},
  {"quic_packet_number_width", py_quic_packet_number_width, METH_VARARGS, DOC_quic_packet_number_width},
  {"quic_packet_number_encode", py_quic_packet_number_encode, METH_VARARGS, DOC_quic_packet_number_encode},
  {"quic_packet_number_decode", py_quic_packet_number_decode, METH_VARARGS, DOC_quic_packet_number_decode},
  {"multistream_encode", py_multistream_encode, METH_VARARGS, DOC_multistream_encode},
  {"multistream_decode", py_multistream_decode, METH_VARARGS, DOC_multistream_decode},
  {"multistream_listen", py_multistream_listen, METH_VARARGS, DOC_multistream_listen},
  {"multistream_dial", py_multistream_dial, METH_VARARGS, DOC_multistream_dial},
  {"libp2p_upgrade", py_libp2p_upgrade, METH_VARARGS, DOC_libp2p_upgrade},
  {"mplex_encode", py_mplex_encode, METH_VARARGS, DOC_mplex_encode},
  {"mplex_decode", py_mplex_decode, METH_VARARGS, DOC_mplex_decode},
  {"mplex_session", py_mplex_session, METH_VARARGS, DOC_mplex_session},
  {"yamux_encode", py_yamux_encode, METH_VARARGS, DOC_yamux_encode},
  {"yamux_decode", py_yamux_decode, METH_VARARGS, DOC_yamux_decode},
  {"yamux_session", py_yamux_session, METH_VARARGS, DOC_yamux_session},
  {"libp2p_public_key", py_libp2p_public_key, METH_VARARGS, DOC_libp2p_public_key},
  {"tls_certificate_read", py_tls_certificate_read, METH_VARARGS, DOC_tls_certificate_read},
  {"tls_certificate_authenticate", py_tls_certificate_authenticate, METH_VARARGS, DOC_tls_certificate_authenticate},
  {"tls_certificate_authenticate_peer", py_tls_certificate_authenticate_peer, METH_VARARGS, DOC_tls_certificate_authenticate_peer},
  {"tls_certificate_verify_p256", py_tls_certificate_verify_p256, METH_VARARGS, DOC_tls_certificate_verify_p256},
  {"libp2p_peer_id", py_libp2p_peer_id, METH_VARARGS, DOC_libp2p_peer_id},
  {"libp2p_decode_peer_id", py_libp2p_decode_peer_id, METH_VARARGS, DOC_libp2p_decode_peer_id},
  {"gossip_message_id", py_gossip_message_id, METH_VARARGS, DOC_gossip_message_id},
  {"gossip_decode_payload", py_gossip_decode_payload, METH_VARARGS, DOC_gossip_decode_payload},
  {"gossip_rpc_decode", py_gossip_rpc_decode, METH_VARARGS, DOC_gossip_rpc_decode},
  {"gossip_rpc_encode", py_gossip_rpc_encode, METH_VARARGS, DOC_gossip_rpc_encode},
  {"gossip_parameters", py_gossip_parameters, METH_VARARGS, DOC_gossip_parameters},
  {"gossip_receive_rpc", py_gossip_receive_rpc, METH_VARARGS, DOC_gossip_receive_rpc},
  {"gossip_join", py_gossip_join, METH_VARARGS, DOC_gossip_join},
  {"gossip_leave", py_gossip_leave, METH_VARARGS, DOC_gossip_leave},
  {"gossip_publish", py_gossip_publish, METH_VARARGS, DOC_gossip_publish},
  {"gossip_heartbeat", py_gossip_heartbeat, METH_VARARGS, DOC_gossip_heartbeat},
  {"receipt_reencode", py_receipt_reencode, METH_VARARGS, DOC_receipt_reencode},
  {"receipt_logs_bloom", py_receipt_logs_bloom, METH_VARARGS, DOC_receipt_logs_bloom},
  {"block_make_receipts", py_block_make_receipts, METH_VARARGS, DOC_block_make_receipts},
  {"tx_type", py_tx_type, METH_VARARGS, DOC_tx_type},
  {"tx_hash", py_tx_hash, METH_VARARGS, DOC_tx_hash},
  {"tx_recover_sender", py_tx_recover_sender, METH_VARARGS, DOC_tx_recover_sender},
  {"tx_intrinsic_gas", py_tx_intrinsic_gas, METH_VARARGS, DOC_tx_intrinsic_gas},
  {"tx_check", py_tx_check, METH_VARARGS, DOC_tx_check},
  {"tx_check_in_block", py_tx_check_in_block, METH_VARARGS, DOC_tx_check_in_block},
  {"tx_admit_to_pool", py_tx_admit_to_pool, METH_VARARGS, DOC_tx_admit_to_pool},
  {"tx_run", py_tx_run, METH_VARARGS, DOC_tx_run},
  {"tx_trace_eip3155", py_tx_trace_eip3155, METH_VARARGS, DOC_tx_trace_eip3155},
  {"tx_settle", py_tx_settle, METH_VARARGS, DOC_tx_settle},
  {"tx_network_check", py_tx_network_check, METH_VARARGS, DOC_tx_network_check},
  {"tx_elided_check", py_tx_elided_check, METH_VARARGS, DOC_tx_elided_check},
  {"rlpx_make_auth", py_rlpx_make_auth, METH_VARARGS, DOC_rlpx_make_auth},
  {"rlpx_respond", py_rlpx_respond, METH_VARARGS, DOC_rlpx_respond},
  {"rlpx_recipient_secrets", py_rlpx_recipient_secrets, METH_VARARGS, DOC_rlpx_recipient_secrets},
  {"rlpx_finish", py_rlpx_finish, METH_VARARGS, DOC_rlpx_finish},
  {"rlpx_write_frames", py_rlpx_write_frames, METH_VARARGS, DOC_rlpx_write_frames},
  {"rlpx_read_frames", py_rlpx_read_frames, METH_VARARGS, DOC_rlpx_read_frames},
  {"block_validate_header", py_block_validate_header, METH_VARARGS, DOC_block_validate_header},
  {"block_check_header", py_block_check_header, METH_VARARGS, DOC_block_check_header},
  {"block_dao_extra_data_valid", py_block_dao_extra_data_valid, METH_VARARGS,
   DOC_block_dao_extra_data_valid},
  {"state_transition", py_state_transition, METH_VARARGS, DOC_state_transition},
  {"genesis_block", py_genesis_block, METH_VARARGS, DOC_genesis_block},
  {"precompile_run", py_precompile_run, METH_VARARGS, DOC_precompile_run},
  {"precompile_price", py_precompile_price, METH_VARARGS, DOC_precompile_price},
  {"state_root", py_state_root, METH_VARARGS, DOC_state_root},
  {"state_withdrawals_root", py_state_withdrawals_root, METH_VARARGS, DOC_state_withdrawals_root},
  {"state_dao_fork_root", py_state_dao_fork_root, METH_VARARGS, DOC_state_dao_fork_root},
  {"state_rewards_root", py_state_rewards_root, METH_VARARGS, DOC_state_rewards_root},
  {"mainnet_active_fork", py_mainnet_active_fork, METH_VARARGS, DOC_mainnet_active_fork},
  {"hoodi_active_fork", py_hoodi_active_fork, METH_VARARGS, DOC_hoodi_active_fork},
  {"sepolia_active_fork", py_sepolia_active_fork, METH_VARARGS, DOC_sepolia_active_fork},
  {"chain_config", py_chain_config, METH_VARARGS, DOC_chain_config},
  {"active_fork", py_active_fork, METH_VARARGS, DOC_active_fork},
  {"execution_blob_schedule", py_execution_blob_schedule, METH_VARARGS,
    DOC_execution_blob_schedule},
  {"write_execution_config", py_write_execution_config, METH_VARARGS,
    DOC_write_execution_config},
  {"engine_new_payload", py_engine_new_payload, METH_VARARGS, DOC_engine_new_payload},
  {"engine_jwt_build", py_engine_jwt_build, METH_VARARGS, DOC_engine_jwt_build},
  {"engine_jwt_check", py_engine_jwt_check, METH_VARARGS, DOC_engine_jwt_check},
  {"engine_new_payload_on_chain", py_engine_new_payload_on_chain, METH_VARARGS,
   DOC_engine_new_payload_on_chain},
  {"engine_build_payload", py_engine_build_payload, METH_VARARGS,
   DOC_engine_build_payload},
  {"engine_forkchoice_updated", py_engine_forkchoice_updated, METH_VARARGS,
   DOC_engine_forkchoice_updated},
  {"engine_get_blobs", py_engine_get_blobs, METH_VARARGS, DOC_engine_get_blobs},
  {"engine_get_payload", py_engine_get_payload, METH_VARARGS, DOC_engine_get_payload},
  {"engine_get_payload_bodies", py_engine_get_payload_bodies, METH_VARARGS,
   DOC_engine_get_payload_bodies},
  {"engine_new_payload_routes", py_engine_new_payload_routes, METH_VARARGS,
   DOC_engine_new_payload_routes},
  {"engine_read_payload_status", py_engine_read_payload_status, METH_VARARGS,
   DOC_engine_read_payload_status},
  {"engine_read_forkchoice_response", py_engine_read_forkchoice_response, METH_VARARGS,
   DOC_engine_read_forkchoice_response},
  {"engine_read_get_payload_result", py_engine_read_get_payload_result, METH_VARARGS,
   DOC_engine_read_get_payload_result},
  {"engine_read_payload_bodies_result", py_engine_read_payload_bodies_result, METH_VARARGS,
   DOC_engine_read_payload_bodies_result},
  {"engine_read_get_blobs_result", py_engine_read_get_blobs_result, METH_VARARGS,
   DOC_engine_read_get_blobs_result},
  {"engine_exchange_transition_configuration", py_engine_exchange_transition_configuration,
   METH_VARARGS, DOC_engine_exchange_transition_configuration},
  {"engine_exchange_capabilities", py_engine_exchange_capabilities, METH_VARARGS,
   DOC_engine_exchange_capabilities},
  {"engine_get_client_version", py_engine_get_client_version, METH_VARARGS,
   DOC_engine_get_client_version},
  {"engine_get_inclusion_list", py_engine_get_inclusion_list, METH_VARARGS,
   DOC_engine_get_inclusion_list},
  {"engine_run_node", py_engine_run_node, METH_VARARGS, DOC_engine_run_node},
  {"engine_error_object", py_engine_error_object, METH_VARARGS, DOC_engine_error_object},
  {"engine_rewrite_params", py_engine_rewrite_params, METH_VARARGS,
   DOC_engine_rewrite_params},
  {"engine_prepare_execution_payload", py_engine_prepare_execution_payload, METH_VARARGS,
   DOC_engine_prepare_execution_payload},
  {"engine_prepare_execution_payload_gloas", py_engine_prepare_execution_payload_gloas,
   METH_VARARGS, DOC_engine_prepare_execution_payload_gloas},
  {"engine_payload_attributes_event", py_engine_payload_attributes_event, METH_VARARGS,
   DOC_engine_payload_attributes_event},
  {"engine_payload_attributes_event_gloas", py_engine_payload_attributes_event_gloas,
   METH_VARARGS, DOC_engine_payload_attributes_event_gloas},
  {"engine_finalized_execution_block_hash", py_engine_finalized_execution_block_hash,
   METH_VARARGS, DOC_engine_finalized_execution_block_hash},
  {"rpc_read_param", py_rpc_read_param, METH_VARARGS, DOC_rpc_read_param},
  {"rpc_error_groups", py_rpc_error_groups, METH_VARARGS, DOC_rpc_error_groups},
  {"rpc_pruned_history_unavailable", py_rpc_pruned_history_unavailable, METH_VARARGS,
   DOC_rpc_pruned_history_unavailable},
  {"rpc_serve", py_rpc_serve, METH_VARARGS, DOC_rpc_serve},
  {"rpc_encode_block_access_list", py_rpc_encode_block_access_list, METH_VARARGS,
   DOC_rpc_encode_block_access_list},
  {"rpc_apply_overrides", py_rpc_apply_overrides, METH_VARARGS,
   DOC_rpc_apply_overrides},
  {"pyvalue_echo", py_pyvalue_echo, METH_VARARGS, DOC_pyvalue_echo},
  {NULL, NULL, 0, NULL},
};

static struct PyModuleDef moduledef = {
  PyModuleDef_HEAD_INIT,
  "_native", /* m_name */
  NULL, /* m_doc */
  -1, /* m_size — global state */
  methods,
  NULL, NULL, NULL, NULL,
};

PyMODINIT_FUNC
PyInit__native(void) {
  /* Boot the Lean runtime exactly once when the extension loads. */
  static int initialized = 0;
  if (!initialized) {
    /* The exception classes are plain Python, in `ethlib.errors`.
     * They are looked up before the Lean runtime boots, so a failed import boots nothing.
     * That module imports nothing from this extension, so the import cannot loop. */
    PyObject* errors = PyImport_ImportModule("ethlib.errors");
    if (!errors) return NULL;
    KZG_ERROR = PyObject_GetAttrString(errors, "KzgError");
    BLS_ERROR = PyObject_GetAttrString(errors, "BlsError");
    KEY_DERIVATION_ERROR = PyObject_GetAttrString(errors, "KeyDerivationError");
    XMSS_ERROR = PyObject_GetAttrString(errors, "XmssError");
    SPHINCS_ERROR = PyObject_GetAttrString(errors, "SphincsError");
    SECP256K1_ERROR = PyObject_GetAttrString(errors, "Secp256k1Error");
    SECP256R1_ERROR = PyObject_GetAttrString(errors, "Secp256r1Error");
    ENR_ERROR = PyObject_GetAttrString(errors, "EnrError");
    NOISE_ERROR = PyObject_GetAttrString(errors, "NoiseError");
    PRECOMPILE_ERROR = PyObject_GetAttrString(errors, "PrecompileError");
    STATE_ERROR = PyObject_GetAttrString(errors, "StateError");
    KECCAK_ERROR = PyObject_GetAttrString(errors, "KeccakError");
    ETHASH_ERROR = PyObject_GetAttrString(errors, "EthashError");
    REQRESP_ERROR = PyObject_GetAttrString(errors, "ReqRespError");
    CONSENSUS_ERROR = PyObject_GetAttrString(errors, "ConsensusError");
    HKDF_ERROR = PyObject_GetAttrString(errors, "HkdfError");
    QUIC_PROTECTION_ERROR = PyObject_GetAttrString(errors, "QuicProtectionError");
    TLS13_ERROR = PyObject_GetAttrString(errors, "Tls13Error");
    TLS_HANDSHAKE_ERROR = PyObject_GetAttrString(errors, "TlsHandshakeError");
    TLS_STEP_ERROR = PyObject_GetAttrString(errors, "TlsStepError");
    PBKDF2_ERROR = PyObject_GetAttrString(errors, "Pbkdf2Error");
    BIP39_ERROR = PyObject_GetAttrString(errors, "Bip39Error");
    SCRYPT_ERROR = PyObject_GetAttrString(errors, "ScryptError");
    X25519_ERROR = PyObject_GetAttrString(errors, "X25519Error");
    CHACHAPOLY_ERROR = PyObject_GetAttrString(errors, "ChaCha20Poly1305Error");
    KEYSTORE_ERROR = PyObject_GetAttrString(errors, "KeystoreError");
    AES_ERROR = PyObject_GetAttrString(errors, "AesError");
    CONCAT_KDF_ERROR = PyObject_GetAttrString(errors, "ConcatKdfError");
    BLOCK_ERROR = PyObject_GetAttrString(errors, "BlockError");
    RLP_ERROR = PyObject_GetAttrString(errors, "RlpError");
    SSZ_ERROR = PyObject_GetAttrString(errors, "SszError");
    SNAPPY_ERROR = PyObject_GetAttrString(errors, "SnappyError");
    VARINT_ERROR = PyObject_GetAttrString(errors, "VarintError");
    UVARINT_ERROR = PyObject_GetAttrString(errors, "UvarintError");
    QUIC_VARINT_ERROR = PyObject_GetAttrString(errors, "QuicVarintError");
    QUIC_ERROR = PyObject_GetAttrString(errors, "QuicError");
    MULTISTREAM_ERROR = PyObject_GetAttrString(errors, "MultistreamError");
    MPLEX_ERROR = PyObject_GetAttrString(errors, "MplexError");
    YAMUX_ERROR = PyObject_GetAttrString(errors, "YamuxError");
    TLS_CERTIFICATE_ERROR = PyObject_GetAttrString(errors, "TlsCertificateError");
    LIBP2P_IDENTITY_ERROR = PyObject_GetAttrString(errors, "Libp2pIdentityError");
    GOSSIP_ERROR = PyObject_GetAttrString(errors, "GossipError");
    DISCV5_ERROR = PyObject_GetAttrString(errors, "Discv5Error");
    RLPX_ERROR = PyObject_GetAttrString(errors, "RlpxError");
    DEVP2P_ERROR = PyObject_GetAttrString(errors, "Devp2pError");
    DISCV4_ERROR = PyObject_GetAttrString(errors, "Discv4Error");
    DNSDISC_ERROR = PyObject_GetAttrString(errors, "DnsDiscError");
    FORK_ID_ERROR = PyObject_GetAttrString(errors, "ForkIdError");
    ETH_WIRE_ERROR = PyObject_GetAttrString(errors, "EthWireError");
    SNAP_ERROR = PyObject_GetAttrString(errors, "SnapError");
    ERA1_ERROR = PyObject_GetAttrString(errors, "Era1Error");
    ERE_ERROR = PyObject_GetAttrString(errors, "EreError");
    E2HS_ERROR = PyObject_GetAttrString(errors, "E2hsError");
    ERA_ERROR = PyObject_GetAttrString(errors, "EraError");
    TRANSACTION_ERROR = PyObject_GetAttrString(errors, "TransactionError");
    VRF_ERROR = PyObject_GetAttrString(errors, "VrfError");
    TRIE_ERROR = PyObject_GetAttrString(errors, "TrieError");
    EVM_ERROR = PyObject_GetAttrString(errors, "EvmError");
    FEES_ERROR = PyObject_GetAttrString(errors, "FeesError");
    ENGINE_ERROR = PyObject_GetAttrString(errors, "EngineError");
    JWT_ERROR = PyObject_GetAttrString(errors, "JwtError");
    TRANSITION_ERROR = PyObject_GetAttrString(errors, "TransitionError");
    LIGHT_CLIENT_ERROR = PyObject_GetAttrString(errors, "LightClientError");
    FORK_CHOICE_ERROR = PyObject_GetAttrString(errors, "ForkChoiceError");
    CHAIN_ERROR = PyObject_GetAttrString(errors, "ChainError");
    WEAK_SUBJECTIVITY_ERROR = PyObject_GetAttrString(errors, "WeakSubjectivityError");
    DEPOSIT_TREE_ERROR = PyObject_GetAttrString(errors, "DepositTreeError");
    VALIDATOR_DUTY_ERROR = PyObject_GetAttrString(errors, "ValidatorDutyError");
    PROPOSER_ERROR = PyObject_GetAttrString(errors, "ProposerError");
    SLASHING_PROTECTION_ERROR = PyObject_GetAttrString(errors, "SlashingProtectionError");
    KEYMANAGER_ERROR = PyObject_GetAttrString(errors, "KeymanagerError");
    REMOTE_SIGNING_ERROR = PyObject_GetAttrString(errors, "RemoteSigningError");
    BINDING_ERROR = PyObject_GetAttrString(errors, "BindingError");
    RPC_ERROR = PyObject_GetAttrString(errors, "RpcError");
    Py_DECREF(errors);
    if (PyErr_Occurred()) return NULL;

    lean_initialize_runtime_module();
    lean_object* res = runtime_initialize_EthLib_EthLib_Exports(1);
    if (lean_io_result_is_ok(res)) {
      lean_dec_ref(res);
    } else {
      lean_io_result_show_error(res);
      lean_dec(res);
      PyErr_SetString(PyExc_RuntimeError,
                      "failed to initialize Lean runtime");
      return NULL;
    }
    lean_io_mark_end_initialization();

    /* Start the worker threads that run Lean tasks.
     * Without them, a task runs on the calling thread, and independent work runs in sequence. */
    lean_init_task_manager();

    /* Pull the spec-preset sizes out of the linked Lean static archive */
    BYTES_PER_PUBKEY        = (size_t) eth_bls_const_bytes_per_pubkey(lean_box(0));
    BYTES_PER_SIGNATURE     = (size_t) eth_bls_const_bytes_per_signature(lean_box(0));
    BYTES_PER_FIELD_ELEMENT = (size_t) eth_kzg_const_bytes_per_field_element(lean_box(0));
    BYTES_PER_COMMITMENT    = (size_t) eth_kzg_const_bytes_per_commitment(lean_box(0));
    BYTES_PER_PROOF         = (size_t) eth_kzg_const_bytes_per_proof(lean_box(0));
    FIELD_ELEMENTS_PER_BLOB = (size_t) eth_kzg_const_field_elements_per_blob(lean_box(0));
    BYTES_PER_BLOB          = (size_t) eth_kzg_const_bytes_per_blob(lean_box(0));
    FIELD_ELEMENTS_PER_CELL = (size_t) eth_kzg_const_field_elements_per_cell(lean_box(0));
    BYTES_PER_CELL          = (size_t) eth_kzg_const_bytes_per_cell(lean_box(0));
    CELLS_PER_EXT_BLOB      = (size_t) eth_kzg_const_cells_per_ext_blob(lean_box(0));
    XMSS_MESSAGE_LEN  = (size_t) eth_xmss_const_message_len(lean_box(0));
    XMSS_SEED_LEN     = (size_t) eth_xmss_const_seed_len(lean_box(0));
    XMSS_PUB_KEY_SIZE = (size_t) eth_xmss_const_pub_key_size(lean_box(0));
    XMSS_SIG_SIZE     = (size_t) eth_xmss_const_sig_size(lean_box(0));
    SPHINCS_MESSAGE_LEN  = (size_t) eth_sphincs_const_message_len(lean_box(0));
    SPHINCS_SEED_LEN     = (size_t) eth_sphincs_const_seed_len(lean_box(0));
    SPHINCS_PUB_KEY_SIZE = (size_t) eth_sphincs_const_pub_key_size(lean_box(0));
    SPHINCS_SIG_SIZE     = (size_t) eth_sphincs_const_sig_size(lean_box(0));
    XMSS_DIGEST_LEN = (size_t) eth_xmss_const_digest_len(lean_box(0));
    XMSS_PUBLIC_PARAM_LEN = (size_t) eth_xmss_const_public_param_len(lean_box(0));
    XMSS_RANDOMIZER_LEN = (size_t) eth_xmss_const_randomizer_len(lean_box(0));
    XMSS_CHAINS = (size_t) eth_xmss_const_chains(lean_box(0));
    XMSS_LAYER_HEIGHT = (size_t) eth_xmss_const_layer_height(lean_box(0));
    XMSS_LEAF_INDEX_SIZE = (size_t) eth_xmss_const_leaf_index_size(lean_box(0));
    XMSS_CHAIN_LENGTH = (size_t) eth_xmss_const_chain_length(lean_box(0));
    XMSS_TARGET_SUM = (size_t) eth_xmss_const_target_sum(lean_box(0));
    SPHINCS_N = (size_t) eth_sphincs_const_n(lean_box(0));
    SPHINCS_RANDOMIZER_LEN = (size_t) eth_sphincs_const_randomizer_len(lean_box(0));
    SPHINCS_CHAINS = (size_t) eth_sphincs_const_chains(lean_box(0));
    SPHINCS_COUNTER_LEN = (size_t) eth_sphincs_const_counter_len(lean_box(0));
    SPHINCS_TOP_HEIGHT = (size_t) eth_sphincs_const_top_height(lean_box(0));
    SPHINCS_LOWER_HEIGHT = (size_t) eth_sphincs_const_lower_height(lean_box(0));
    SPHINCS_FORS_TREES = (size_t) eth_sphincs_const_fors_trees(lean_box(0));
    SPHINCS_FORS_HEIGHT = (size_t) eth_sphincs_const_fors_height(lean_box(0));

    SECP256K1_HASH_LEN      = (size_t) eth_secp256k1_const_hash_len(lean_box(0));
    SECP256K1_SIGNATURE_LEN = (size_t) eth_secp256k1_const_signature_len(lean_box(0));
    SECP256R1_PUBLIC_KEY_LEN = (size_t) eth_secp256r1_const_public_key_len(lean_box(0));
    SECP256R1_HASH_LEN       = (size_t) eth_secp256r1_const_hash_len(lean_box(0));
    SECP256R1_SIGNATURE_LEN  = (size_t) eth_secp256r1_const_signature_len(lean_box(0));
    ENR_MAX_RECORD_SIZE     = (size_t) eth_enr_const_max_record_size(lean_box(0));
    RLPX_SECRETS_SIZE       = (size_t) eth_rlpx_const_secrets_size(lean_box(0));
    REQRESP_MAX_ERROR_MESSAGE_SIZE = (size_t) eth_reqresp_const_max_error_message_size(lean_box(0));
    PBKDF2_HASH_LEN = (size_t) eth_pbkdf2_const_hash_len(lean_box(0));
    SALSA_BLOCK_SIZE = (size_t) eth_scrypt_const_salsa_block_size(lean_box(0));
    SCRYPT_BLOCK_SIZE = (size_t) eth_scrypt_const_block_size(lean_box(0));

    if (xmss_key_cache_init() < 0) return NULL;

    initialized = 1;
  }

  PyObject* m = PyModule_Create(&moduledef);
  if (!m) return NULL;
#ifdef Py_GIL_DISABLED
  /* The module runs without the GIL on a free-threaded build.
   *
   * Each call builds its own Lean objects, and no two threads share one.
   * The one exception is the cache of leanXMSS secret keys, which signing reuses across calls.
   * Each key is marked multi-threaded before it is stored, so its reference count is atomic.
   * A lock guards the slots of the cache, and no Lean code runs under it.
   * The objects that the Lean modules build when they load are persistent, so no count of theirs
   * changes after the load.
   * The decoded KZG setup is a closed term evaluated on its first use.
   * It is marked persistent before any thread can read it, so the same holds for it.
   * The exception classes and the sizes are written once, before the module is returned.
   * The wrappers read lists through a snapshot, so a list that another thread changes is safe. */
  PyUnstable_Module_SetGIL(m, Py_MOD_GIL_NOT_USED);
#endif

  /* Expose the spec presets as module-level constants. */
  PyModule_AddIntConstant(m, "BYTES_PER_PUBKEY", BYTES_PER_PUBKEY);
  PyModule_AddIntConstant(m, "BYTES_PER_SIGNATURE", BYTES_PER_SIGNATURE);
  PyModule_AddIntConstant(m, "BYTES_PER_BLOB", BYTES_PER_BLOB);
  PyModule_AddIntConstant(m, "BYTES_PER_FIELD_ELEMENT", BYTES_PER_FIELD_ELEMENT);
  PyModule_AddIntConstant(m, "BYTES_PER_COMMITMENT", BYTES_PER_COMMITMENT);
  PyModule_AddIntConstant(m, "BYTES_PER_PROOF", BYTES_PER_PROOF);
  PyModule_AddIntConstant(m, "FIELD_ELEMENTS_PER_BLOB", FIELD_ELEMENTS_PER_BLOB);
  PyModule_AddIntConstant(m, "FIELD_ELEMENTS_PER_CELL", FIELD_ELEMENTS_PER_CELL);
  PyModule_AddIntConstant(m, "BYTES_PER_CELL", BYTES_PER_CELL);
  PyModule_AddIntConstant(m, "CELLS_PER_EXT_BLOB", CELLS_PER_EXT_BLOB);
  PyModule_AddIntConstant(m, "XMSS_MESSAGE_LEN", XMSS_MESSAGE_LEN);
  PyModule_AddIntConstant(m, "XMSS_SEED_LEN", XMSS_SEED_LEN);
  PyModule_AddIntConstant(m, "XMSS_PUB_KEY_SIZE", XMSS_PUB_KEY_SIZE);
  PyModule_AddIntConstant(m, "XMSS_SIG_SIZE", XMSS_SIG_SIZE);
  PyModule_AddIntConstant(m, "SPHINCS_MESSAGE_LEN", SPHINCS_MESSAGE_LEN);
  PyModule_AddIntConstant(m, "SPHINCS_SEED_LEN", SPHINCS_SEED_LEN);
  PyModule_AddIntConstant(m, "SPHINCS_PUB_KEY_SIZE", SPHINCS_PUB_KEY_SIZE);
  PyModule_AddIntConstant(m, "SPHINCS_SIG_SIZE", SPHINCS_SIG_SIZE);
  PyModule_AddIntConstant(m, "XMSS_DIGEST_LEN", XMSS_DIGEST_LEN);
  PyModule_AddIntConstant(m, "XMSS_PUBLIC_PARAM_LEN", XMSS_PUBLIC_PARAM_LEN);
  PyModule_AddIntConstant(m, "XMSS_RANDOMIZER_LEN", XMSS_RANDOMIZER_LEN);
  PyModule_AddIntConstant(m, "XMSS_CHAINS", XMSS_CHAINS);
  PyModule_AddIntConstant(m, "XMSS_LAYER_HEIGHT", XMSS_LAYER_HEIGHT);
  PyModule_AddIntConstant(m, "XMSS_LEAF_INDEX_SIZE", XMSS_LEAF_INDEX_SIZE);
  PyModule_AddIntConstant(m, "XMSS_CHAIN_LENGTH", XMSS_CHAIN_LENGTH);
  PyModule_AddIntConstant(m, "XMSS_TARGET_SUM", XMSS_TARGET_SUM);
  PyModule_AddIntConstant(m, "SPHINCS_N", SPHINCS_N);
  PyModule_AddIntConstant(m, "SPHINCS_RANDOMIZER_LEN", SPHINCS_RANDOMIZER_LEN);
  PyModule_AddIntConstant(m, "SPHINCS_CHAINS", SPHINCS_CHAINS);
  PyModule_AddIntConstant(m, "SPHINCS_COUNTER_LEN", SPHINCS_COUNTER_LEN);
  PyModule_AddIntConstant(m, "SPHINCS_TOP_HEIGHT", SPHINCS_TOP_HEIGHT);
  PyModule_AddIntConstant(m, "SPHINCS_LOWER_HEIGHT", SPHINCS_LOWER_HEIGHT);
  PyModule_AddIntConstant(m, "SPHINCS_FORS_TREES", SPHINCS_FORS_TREES);
  PyModule_AddIntConstant(m, "SPHINCS_FORS_HEIGHT", SPHINCS_FORS_HEIGHT);
  PyModule_AddIntConstant(m, "SECP256K1_HASH_LEN", SECP256K1_HASH_LEN);
  PyModule_AddIntConstant(m, "SECP256K1_SIGNATURE_LEN", SECP256K1_SIGNATURE_LEN);
  PyModule_AddIntConstant(m, "SECP256R1_PUBLIC_KEY_LEN", SECP256R1_PUBLIC_KEY_LEN);
  PyModule_AddIntConstant(m, "SECP256R1_HASH_LEN", SECP256R1_HASH_LEN);
  PyModule_AddIntConstant(m, "SECP256R1_SIGNATURE_LEN", SECP256R1_SIGNATURE_LEN);
  PyModule_AddIntConstant(m, "ENR_MAX_RECORD_SIZE", ENR_MAX_RECORD_SIZE);
  PyModule_AddIntConstant(m, "RLPX_SECRETS_SIZE", RLPX_SECRETS_SIZE);
  PyModule_AddIntConstant(m, "REQRESP_MAX_ERROR_MESSAGE_SIZE", REQRESP_MAX_ERROR_MESSAGE_SIZE);
  PyModule_AddIntConstant(m, "PBKDF2_HASH_LEN", PBKDF2_HASH_LEN);
  PyModule_AddIntConstant(m, "SALSA_BLOCK_SIZE", SALSA_BLOCK_SIZE);
  PyModule_AddIntConstant(m, "SCRYPT_BLOCK_SIZE", SCRYPT_BLOCK_SIZE);
  PyModule_AddIntConstant(m, "X25519_KEY_SIZE", (long) eth_x25519_const_key_size(lean_box(0)));
  PyModule_AddIntConstant(m, "CHACHAPOLY_KEY_SIZE", (long) eth_chachapoly_const_key_size(lean_box(0)));
  PyModule_AddIntConstant(m, "CHACHAPOLY_NONCE_SIZE", (long) eth_chachapoly_const_nonce_size(lean_box(0)));
  PyModule_AddIntConstant(m, "CHACHAPOLY_TAG_SIZE", (long) eth_chachapoly_const_tag_size(lean_box(0)));
  PyModule_AddIntConstant(m, "CHACHA20_BLOCK_SIZE", (long) eth_chacha20_const_block_size(lean_box(0)));
  return m;
}
