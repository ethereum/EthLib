/*
 * Shared declarations for the EthLib.Cryptography CPython extension.
 *
 * `module.c` defines `PyInit__native`, the method table, the spec-size
 * globals, and the marshalling helpers.
 */
#ifndef ETHCS_WRAPPERS_H
#define ETHCS_WRAPPERS_H

#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <lean/lean.h>
#include <stdint.h>
#include <string.h>

/* ---- Spec sizes (initialized in `PyInit__native`) -------------------- */

extern size_t BYTES_PER_PUBKEY;
extern size_t BYTES_PER_SIGNATURE;

extern size_t BYTES_PER_FIELD_ELEMENT;
extern size_t BYTES_PER_COMMITMENT;
extern size_t BYTES_PER_PROOF;
extern size_t FIELD_ELEMENTS_PER_BLOB;
extern size_t BYTES_PER_BLOB;
extern size_t FIELD_ELEMENTS_PER_CELL;
extern size_t BYTES_PER_CELL;
extern size_t CELLS_PER_EXT_BLOB;

extern size_t SECP256K1_HASH_LEN;
extern size_t SECP256K1_SIGNATURE_LEN;
extern size_t SECP256R1_PUBLIC_KEY_LEN;
extern size_t SECP256R1_HASH_LEN;
extern size_t SECP256R1_SIGNATURE_LEN;


extern size_t KECCAK_STATE_SIZE;
extern size_t ENR_MAX_RECORD_SIZE;
extern size_t RLPX_SECRETS_SIZE;
extern size_t REQRESP_MAX_ERROR_MESSAGE_SIZE;

/* ---- Lean ↔ C marshalling helpers ------------------------------------ */

lean_object*
mk_bytearray(
  const uint8_t* data,
  size_t len
);

lean_object*
mk_bytearray_array(
  const uint8_t* data,
  size_t n,
  size_t stride
);

/* Build an exception from a borrowed `UInt32 × String` pair, or return NULL on failure. */
PyObject*
failure_to_py(
  b_lean_obj_arg pair,
  PyObject* error_class
);

/* Each export that can fail returns a Lean `Except (UInt32 × String) α`.
 *
 * The helpers below consume that result.
 *
 * On an error they raise `error_class` with the code and the message of the error. */

/* Copy the bytes of a successful result into `out`, which holds `out_len` bytes.
 *
 * Returns 0 on success, and 1 with a Python exception set otherwise. */
int
except_into_buffer(
  lean_object* result,
  PyObject* error_class,
  uint8_t* out,
  size_t out_len
);

/* Read the `Bool` or `UInt8` flag of a successful result into `out_ok`.
 *
 * Returns 0 on success, and 1 with a Python exception set otherwise. */
int
except_into_flag(
  lean_object* result,
  PyObject* error_class,
  uint8_t* out_ok
);

/* Raise the error of a failed result as `error_class`, with its code and message.
 *
 * The result is freed. */
void
raise_lean_error(
  lean_object* result,
  PyObject* error_class
);

/* The bytes of a `ByteArray` that a total export returns, as a Python `bytes`.
 *
 * The `ByteArray` is freed. */
PyObject*
pybytes_of_bytearray(
  lean_object* bytes
);

/* The `ByteArray` of a successful result as a Python `bytes`, or NULL with an exception set. */
PyObject*
except_into_pybytes(
  lean_object* result,
  PyObject* error_class
);

/* The `UInt64` of a successful result as a Python `int`, or NULL with an exception set. */
PyObject*
except_into_pyint(
  lean_object* result,
  PyObject* error_class
);

/* The `Bool` or `UInt8` flag as a Python `bool`, or NULL with an exception set. */
PyObject*
except_into_pybool(
  lean_object* result,
  PyObject* error_class
);

/* ---- Exception classes (looked up in `PyInit__native`) --------------- */

/* One class of `ethlib.errors` per primitive. */
extern PyObject* KZG_ERROR;
extern PyObject* BLS_ERROR;
extern PyObject* KEY_DERIVATION_ERROR;
extern PyObject* SECP256K1_ERROR;
extern PyObject* SECP256R1_ERROR;
extern PyObject* ENR_ERROR;
extern PyObject* NOISE_ERROR;
extern PyObject* PRECOMPILE_ERROR;
extern PyObject* STATE_ERROR;
extern PyObject* KECCAK_ERROR;
extern PyObject* ETHASH_ERROR;
extern PyObject* REQRESP_ERROR;
extern PyObject* CONSENSUS_ERROR;
extern PyObject* HKDF_ERROR;
extern PyObject* TLS13_ERROR;
extern PyObject* TLS_HANDSHAKE_ERROR;
extern PyObject* TLS_STEP_ERROR;
extern PyObject* QUIC_PROTECTION_ERROR;
extern PyObject* PBKDF2_ERROR;
extern PyObject* BIP39_ERROR;
extern PyObject* SCRYPT_ERROR;
extern PyObject* X25519_ERROR;
extern PyObject* CHACHAPOLY_ERROR;
extern PyObject* KEYSTORE_ERROR;
extern PyObject* AES_ERROR;
extern PyObject* CONCAT_KDF_ERROR;
extern PyObject* BLOCK_ERROR;
extern PyObject* RLP_ERROR;
extern PyObject* SSZ_ERROR;
extern PyObject* SNAPPY_ERROR;
extern PyObject* VARINT_ERROR;
extern PyObject* UVARINT_ERROR;
extern PyObject* QUIC_VARINT_ERROR;
extern PyObject* QUIC_ERROR;
extern PyObject* MULTISTREAM_ERROR;
extern PyObject* MPLEX_ERROR;
extern PyObject* YAMUX_ERROR;
extern PyObject* LIBP2P_IDENTITY_ERROR;
extern PyObject* MULTIADDR_ERROR;
extern PyObject* TLS_CERTIFICATE_ERROR;
extern PyObject* GOSSIP_ERROR;
extern PyObject* DISCV5_ERROR;
extern PyObject* RLPX_ERROR;
extern PyObject* DEVP2P_ERROR;
extern PyObject* DISCV4_ERROR;
extern PyObject* DNSDISC_ERROR;
extern PyObject* FORK_ID_ERROR;
extern PyObject* ETH_WIRE_ERROR;
extern PyObject* SNAP_ERROR;
extern PyObject* ERA1_ERROR;
extern PyObject* ERE_ERROR;
extern PyObject* HEADER_PROOF_ERROR;
extern PyObject* E2HS_ERROR;
extern PyObject* ERA_ERROR;
extern PyObject* TRANSACTION_ERROR;
extern PyObject* TRIE_ERROR;
extern PyObject* EVM_ERROR;
extern PyObject* FEES_ERROR;
extern PyObject* ENGINE_ERROR;
extern PyObject* JWT_ERROR;
extern PyObject* TRANSITION_ERROR;
extern PyObject* LIGHT_CLIENT_ERROR;
extern PyObject* FORK_CHOICE_ERROR;
extern PyObject* CHAIN_ERROR;
extern PyObject* WEAK_SUBJECTIVITY_ERROR;
extern PyObject* DEPOSIT_TREE_ERROR;
extern PyObject* VALIDATOR_DUTY_ERROR;
extern PyObject* PROPOSER_ERROR;
extern PyObject* SLASHING_PROTECTION_ERROR;
extern PyObject* KEYMANAGER_ERROR;
extern PyObject* REMOTE_SIGNING_ERROR;
extern PyObject* BINDING_ERROR;
extern PyObject* RPC_ERROR;

/* ---- Argument parsing helpers ---------------------------------------- */

/* A Python `int` in [0, 2^64), or -1 with an exception set. */
int
parse_uint64(
  PyObject* obj,
  const char* name,
  uint64_t* out
);

/* Copy the Python `bytes` object `obj` into a Lean `ByteArray`.
 * Returns 0, or 1 with a TypeError that names `name`. */
int
parse_bytes(
  PyObject* obj,
  const char* name,
  lean_object** out
);

const uint8_t*
parse_bytes_of_size(
  PyObject* obj,
  Py_ssize_t expected,
  const char* name
);

/* The items of a sequence, in a tuple or a list that no other thread can change.
 * Returns a new reference, or NULL with a TypeError that carries `message`. */
PyObject*
sequence_snapshot(
  PyObject* seq,
  const char* message
);

uint8_t*
pack_bytes_sequence(
  PyObject* seq,
  Py_ssize_t stride,
  Py_ssize_t* out_len,
  const char* name
);

/* Read a sequence of `bytes` of any lengths into a Lean `Array ByteArray`.
 * Returns 0, or 1 with a Python exception set. */
int
parse_bytes_sequence(
  PyObject* seq,
  const char* name,
  lean_object** out
);

/* ---- Wrapper functions ----------------------------------------------- */

PyObject* py_eth_aggregate_pubkeys                        (PyObject* self, PyObject* args);
PyObject* py_eth_fast_aggregate_verify                    (PyObject* self, PyObject* args);
PyObject* py_bls_key_gen                                  (PyObject* self, PyObject* args);
PyObject* py_bls_derive_master_sk                         (PyObject* self, PyObject* args);
PyObject* py_bls_derive_child_sk                          (PyObject* self, PyObject* args);
PyObject* py_bls_derive_path                              (PyObject* self, PyObject* args);
PyObject* py_bls_withdrawal_path                          (PyObject* self, PyObject* args);
PyObject* py_bls_signing_path                             (PyObject* self, PyObject* args);
PyObject* py_bls_sign                                     (PyObject* self, PyObject* args);
PyObject* py_bls_verify                                   (PyObject* self, PyObject* args);
PyObject* py_bls_aggregate                                (PyObject* self, PyObject* args);
PyObject* py_bls_aggregate_verify                         (PyObject* self, PyObject* args);
PyObject* py_bls_batch_verify                             (PyObject* self, PyObject* args);
PyObject* py_bls_fast_aggregate_verify                    (PyObject* self, PyObject* args);
PyObject* py_bls_pop_prove                                (PyObject* self, PyObject* args);
PyObject* py_bls_pop_verify                               (PyObject* self, PyObject* args);
PyObject* py_bls_decode_g1                                (PyObject* self, PyObject* args);
PyObject* py_bls_decode_g2                                (PyObject* self, PyObject* args);
PyObject* py_bls_key_validate                             (PyObject* self, PyObject* args);
PyObject* py_bls_sk_to_pk                                 (PyObject* self, PyObject* args);
PyObject* py_bls_bytes48_to_g1                            (PyObject* self, PyObject* args);
PyObject* py_bls_g1_add                                   (PyObject* self, PyObject* args);
PyObject* py_bls_g1_neg                                   (PyObject* self, PyObject* args);
PyObject* py_bls_expand_message_xmd                       (PyObject* self, PyObject* args);
PyObject* py_bls_hash_to_g2                               (PyObject* self, PyObject* args);
PyObject* py_bls_pairing                                  (PyObject* self, PyObject* args);

PyObject* py_blob_to_kzg_commitment                       (PyObject* self, PyObject* args);
PyObject* py_compute_challenge                            (PyObject* self, PyObject* args);
PyObject* py_compute_kzg_proof                            (PyObject* self, PyObject* args);
PyObject* py_verify_kzg_proof                             (PyObject* self, PyObject* args);
PyObject* py_compute_blob_kzg_proof                       (PyObject* self, PyObject* args);
PyObject* py_verify_blob_kzg_proof                        (PyObject* self, PyObject* args);
PyObject* py_verify_blob_kzg_proof_batch                  (PyObject* self, PyObject* args);
PyObject* py_compute_cells                                (PyObject* self, PyObject* args);
PyObject* py_compute_cells_and_kzg_proofs                 (PyObject* self, PyObject* args);
PyObject* py_compute_verify_cell_kzg_proof_batch_challenge(PyObject* self, PyObject* args);
PyObject* py_verify_cell_kzg_proof_batch                  (PyObject* self, PyObject* args);
PyObject* py_recover_cells_and_kzg_proofs                 (PyObject* self, PyObject* args);
PyObject* py_sha256                                       (PyObject* self, PyObject* args);
PyObject* py_sha512                                       (PyObject* self, PyObject* args);
PyObject* py_keccak256                                    (PyObject* self, PyObject* args);
PyObject* py_keccak512                                    (PyObject* self, PyObject* args);
PyObject* py_shake256                                     (PyObject* self, PyObject* args);
PyObject* py_ethash_cache_size                            (PyObject* self, PyObject* args);
PyObject* py_ethash_dataset_size                          (PyObject* self, PyObject* args);
PyObject* py_ethash_seed                                  (PyObject* self, PyObject* args);
PyObject* py_ethash_cache                                 (PyObject* self, PyObject* args);
PyObject* py_ethash_dataset_item                          (PyObject* self, PyObject* args);
PyObject* py_ethash_hashimoto_light                       (PyObject* self, PyObject* args);
PyObject* py_keccak_f1600                                 (PyObject* self, PyObject* args);
PyObject* py_trie_root                                    (PyObject* self, PyObject* args);
PyObject* py_trie_verify_proof                            (PyObject* self, PyObject* args);
PyObject* py_trie_hex_prefix                              (PyObject* self, PyObject* args);
PyObject* py_trie_verify_range                            (PyObject* self, PyObject* args);
PyObject* py_trie_verify_account_proof                    (PyObject* self, PyObject* args);
PyObject* py_trie_verify_account_proof_for                (PyObject* self, PyObject* args);
PyObject* py_crc32                                       (PyObject* self, PyObject* args);
PyObject* py_crc32_number                                (PyObject* self, PyObject* args);
PyObject* py_crc32c                                      (PyObject* self, PyObject* args);
PyObject* py_crc32c_number                               (PyObject* self, PyObject* args);
PyObject* py_aes_encrypt_block                            (PyObject* self, PyObject* args);
PyObject* py_aes_decrypt_block                            (PyObject* self, PyObject* args);
PyObject* py_aes_ctr                                      (PyObject* self, PyObject* args);
PyObject* py_aes_gcm_encrypt                              (PyObject* self, PyObject* args);
PyObject* py_aes_gcm_decrypt                              (PyObject* self, PyObject* args);
PyObject* py_hmac_sha256                                 (PyObject* self, PyObject* args);
PyObject* py_hmac_sha512                                 (PyObject* self, PyObject* args);
PyObject* py_hkdf_sha256                                 (PyObject* self, PyObject* args);
PyObject* py_tls13_hkdf_label                            (PyObject* self, PyObject* args);
PyObject* py_tls13_expand_label                          (PyObject* self, PyObject* args);
PyObject* py_concat_kdf_sha256                           (PyObject* self, PyObject* args);
PyObject* py_pbkdf2_sha256                               (PyObject* self, PyObject* args);
PyObject* py_pbkdf2_sha512                               (PyObject* self, PyObject* args);
PyObject* py_bip39_entropy_to_mnemonic                   (PyObject* self, PyObject* args);
PyObject* py_bip39_mnemonic_to_entropy                   (PyObject* self, PyObject* args);
PyObject* py_bip39_seed                                  (PyObject* self, PyObject* args);
PyObject* py_salsa208                                    (PyObject* self, PyObject* args);
PyObject* py_scrypt_block_mix                            (PyObject* self, PyObject* args);
PyObject* py_scrypt_romix                                (PyObject* self, PyObject* args);
PyObject* py_scrypt                                      (PyObject* self, PyObject* args);
PyObject* py_noise_initialize                            (PyObject* self, PyObject* args);
PyObject* py_noise_write_message                         (PyObject* self, PyObject* args);
PyObject* py_noise_read_message                          (PyObject* self, PyObject* args);
PyObject* py_noise_transport                             (PyObject* self, PyObject* args);
PyObject* py_noise_cipher_encrypt                        (PyObject* self, PyObject* args);
PyObject* py_noise_cipher_decrypt                        (PyObject* self, PyObject* args);
PyObject* py_noise_frame                                 (PyObject* self, PyObject* args);
PyObject* py_noise_unframe                               (PyObject* self, PyObject* args);
PyObject* py_noise_libp2p_initialize                      (PyObject* self, PyObject* args);
PyObject* py_noise_libp2p_write                           (PyObject* self, PyObject* args);
PyObject* py_noise_libp2p_read                            (PyObject* self, PyObject* args);
PyObject* py_noise_libp2p_complete                        (PyObject* self, PyObject* args);
PyObject* py_x25519                                      (PyObject* self, PyObject* args);
PyObject* py_x25519_public_key                           (PyObject* self, PyObject* args);
PyObject* py_chacha20_quarter_round                      (PyObject* self, PyObject* args);
PyObject* py_chacha20_quarter_round_state                (PyObject* self, PyObject* args);
PyObject* py_chacha20_block                              (PyObject* self, PyObject* args);
PyObject* py_chacha20_crypt                              (PyObject* self, PyObject* args);
PyObject* py_poly1305                                    (PyObject* self, PyObject* args);
PyObject* py_poly1305_key                                (PyObject* self, PyObject* args);
PyObject* py_chacha20_poly1305_encrypt                    (PyObject* self, PyObject* args);
PyObject* py_chacha20_poly1305_decrypt                    (PyObject* self, PyObject* args);
PyObject* py_keystore_nfkd                               (PyObject* self, PyObject* args);
PyObject* py_keystore_password                           (PyObject* self, PyObject* args);
PyObject* py_keystore_decrypt                            (PyObject* self, PyObject* args);
PyObject* py_keystore_encrypt                            (PyObject* self, PyObject* args);

PyObject* py_secp256k1_verify                             (PyObject* self, PyObject* args);
PyObject* py_secp256k1_is_low_s                           (PyObject* self, PyObject* args);
PyObject* py_secp256k1_recover                            (PyObject* self, PyObject* args);
PyObject* py_secp256k1_sign                               (PyObject* self, PyObject* args);
PyObject* py_secp256k1_ecdh                               (PyObject* self, PyObject* args);
PyObject* py_secp256k1_address                            (PyObject* self, PyObject* args);

PyObject* py_secp256r1_verify                             (PyObject* self, PyObject* args);
PyObject* py_leansphincs_verify                           (PyObject* self, PyObject* args);


PyObject* py_enr_from_text                                (PyObject* self, PyObject* args);
PyObject* py_enr_seq                                      (PyObject* self, PyObject* args);
PyObject* py_enr_verify_v4                                (PyObject* self, PyObject* args);
PyObject* py_enr_node_id                                  (PyObject* self, PyObject* args);
PyObject* py_enr_sign_v4                                  (PyObject* self, PyObject* args);
PyObject* py_enr_make_record_v4                           (PyObject* self, PyObject* args);
PyObject* py_enr_eth_fork_id                              (PyObject* self, PyObject* args);
PyObject* py_enr_endpoints                                (PyObject* self, PyObject* args);
PyObject* py_enr_multiaddrs                               (PyObject* self, PyObject* args);
PyObject* py_enr_consensus_entries                        (PyObject* self, PyObject* args);

PyObject* py_discv5_log_distance                          (PyObject* self, PyObject* args);
PyObject* py_discv5_bucket_index                         (PyObject* self, PyObject* args);
PyObject* py_discv5_ecdh                                  (PyObject* self, PyObject* args);
PyObject* py_discv5_derive_keys                           (PyObject* self, PyObject* args);
PyObject* py_discv5_id_sign                               (PyObject* self, PyObject* args);
PyObject* py_discv5_id_verify                             (PyObject* self, PyObject* args);
PyObject* py_discv5_decode_packet                         (PyObject* self, PyObject* args);
PyObject* py_discv5_reencode_packet                       (PyObject* self, PyObject* args);
PyObject* py_discv5_encrypt_message                       (PyObject* self, PyObject* args);
PyObject* py_discv5_decrypt_message                       (PyObject* self, PyObject* args);
PyObject* py_discv5_decode_message                        (PyObject* self, PyObject* args);
PyObject* py_discv5_reencode_message                      (PyObject* self, PyObject* args);
PyObject* py_discv5_answers_request                       (PyObject* self, PyObject* args);
PyObject* py_discv5_node_step                             (PyObject* self, PyObject* args);
PyObject* py_discv5_node_send                             (PyObject* self, PyObject* args);
PyObject* py_discv5_talk_response                         (PyObject* self, PyObject* args);
PyObject* py_discv5_nodes_match                           (PyObject* self, PyObject* args);
PyObject* py_discv5_findnode_result                       (PyObject* self, PyObject* args);
PyObject* py_discv5_split_nodes                           (PyObject* self, PyObject* args);
PyObject* py_discv5_make_whoareyou                        (PyObject* self, PyObject* args);
PyObject* py_discv5_read_whoareyou                        (PyObject* self, PyObject* args);
PyObject* py_discv5_seal_message                          (PyObject* self, PyObject* args);
PyObject* py_discv5_open_message                          (PyObject* self, PyObject* args);
PyObject* py_discv5_seal_handshake                        (PyObject* self, PyObject* args);
PyObject* py_discv5_open_handshake                        (PyObject* self, PyObject* args);
PyObject* py_consensus_preset                             (PyObject* self, PyObject* args);
PyObject* py_consensus_config                             (PyObject* self, PyObject* args);
PyObject* py_consensus_parameters                         (PyObject* self, PyObject* args);
PyObject* py_consensus_get_custody_groups                 (PyObject* self, PyObject* args);
PyObject* py_consensus_get_sampling_columns (PyObject* self, PyObject* args);
PyObject* py_consensus_get_custody_column_bits            (PyObject* self, PyObject* args);
PyObject* py_consensus_compute_columns_for_custody_group  (PyObject* self, PyObject* args);
PyObject* py_consensus_ssz_static                         (PyObject* self, PyObject* args);
PyObject* py_consensus_api_json                           (PyObject* self, PyObject* args);
PyObject* py_consensus_api_ssz                            (PyObject* self, PyObject* args);
PyObject* py_consensus_api_resolve                        (PyObject* self, PyObject* args);
PyObject* py_consensus_builder_api_json                   (PyObject* self, PyObject* args);
PyObject* py_consensus_builder_api_ssz                    (PyObject* self, PyObject* args);
PyObject* py_consensus_api_spec                           (PyObject* self, PyObject* args);
PyObject* py_consensus_api_fork_schedule                  (PyObject* self, PyObject* args);
PyObject* py_consensus_api_deposit_contract               (PyObject* self, PyObject* args);
PyObject* py_consensus_api_genesis                        (PyObject* self, PyObject* args);
PyObject* py_consensus_api_state_query                    (PyObject* self, PyObject* args);
PyObject* py_consensus_api_state_query_ssz                (PyObject* self, PyObject* args);
PyObject* py_consensus_api_validator_status               (PyObject* self, PyObject* args);
PyObject* py_consensus_api_builder_status                 (PyObject* self, PyObject* args);
PyObject* py_consensus_api_registry_query                 (PyObject* self, PyObject* args);
PyObject* py_consensus_api_validator_balances_ssz         (PyObject* self, PyObject* args);
PyObject* py_consensus_api_validator_identities_ssz       (PyObject* self, PyObject* args);
PyObject* py_consensus_api_block_query             (PyObject* self, PyObject* args);
PyObject* py_consensus_api_blobs                   (PyObject* self, PyObject* args);
PyObject* py_consensus_api_blobs_ssz               (PyObject* self, PyObject* args);
PyObject* py_consensus_api_block_query_ssz       (PyObject* self, PyObject* args);
PyObject* py_consensus_api_header                (PyObject* self, PyObject* args);
PyObject* py_consensus_api_headers               (PyObject* self, PyObject* args);
PyObject* py_consensus_api_pool                  (PyObject* self, PyObject* args);
PyObject* py_consensus_api_columns               (PyObject* self, PyObject* args);
PyObject* py_consensus_api_columns_ssz           (PyObject* self, PyObject* args);
PyObject* py_consensus_api_payload_envelope      (PyObject* self, PyObject* args);
PyObject* py_consensus_api_payload_envelope_ssz  (PyObject* self, PyObject* args);
PyObject* py_consensus_api_cached_envelope       (PyObject* self, PyObject* args);
PyObject* py_consensus_api_cached_envelope_ssz   (PyObject* self, PyObject* args);
PyObject* py_consensus_api_light_client_bootstrap(PyObject* self, PyObject* args);
PyObject* py_consensus_api_light_client_bootstrap_ssz(PyObject* self, PyObject* args);
PyObject* py_consensus_api_light_client_updates(PyObject* self, PyObject* args);
PyObject* py_consensus_api_light_client_updates_ssz(PyObject* self, PyObject* args);
PyObject* py_consensus_api_light_client_decode_updates(PyObject* self, PyObject* args);
PyObject* py_consensus_api_light_client_latest(PyObject* self, PyObject* args);
PyObject* py_consensus_api_attestation_data      (PyObject* self, PyObject* args);
PyObject* py_consensus_api_payload_attestation_data(PyObject* self, PyObject* args);
PyObject* py_consensus_api_fork_choice           (PyObject* self, PyObject* args);
PyObject* py_consensus_status_verdict            (PyObject* self, PyObject* args);
PyObject* py_consensus_api_chain_heads           (PyObject* self, PyObject* args);
PyObject* py_consensus_api_syncing               (PyObject* self, PyObject* args);
PyObject* py_consensus_api_chain_events          (PyObject* self, PyObject* args);
PyObject* py_consensus_api_fast_confirmation_event(PyObject* self, PyObject* args);
PyObject* py_consensus_api_aggregate_attestation (PyObject* self, PyObject* args);
PyObject* py_consensus_api_sync_committee_contribution(PyObject* self, PyObject* args);
PyObject* py_consensus_api_liveness                      (PyObject* self, PyObject* args);
PyObject* py_consensus_api_attestation_rewards(PyObject* self, PyObject* args);
PyObject* py_consensus_api_sync_committee_rewards(PyObject* self, PyObject* args);
PyObject* py_consensus_api_block_rewards(PyObject* self, PyObject* args);
PyObject* py_consensus_api_consensus_block_value(PyObject* self, PyObject* args);
PyObject* py_consensus_api_prefer_local_v3(PyObject* self, PyObject* args);
PyObject* py_consensus_api_capped_bid_value(PyObject* self, PyObject* args);
PyObject* py_consensus_api_bid_accepted(PyObject* self, PyObject* args);
PyObject* py_consensus_api_select_payload(PyObject* self, PyObject* args);
PyObject* py_consensus_api_builder_config_terms(PyObject* self, PyObject* args);
PyObject* py_consensus_api_duties                (PyObject* self, PyObject* args);
PyObject* py_consensus_api_committees              (PyObject* self, PyObject* args);
PyObject* py_consensus_api_sync_committees         (PyObject* self, PyObject* args);
PyObject* py_consensus_api_ptc                     (PyObject* self, PyObject* args);
PyObject* py_consensus_api_ptc_ssz                 (PyObject* self, PyObject* args);
PyObject* py_consensus_is_valid_builder_signature (PyObject* self, PyObject* args);
PyObject* py_consensus_process_registration (PyObject* self, PyObject* args);
PyObject* py_consensus_is_eligible_for_bid (PyObject* self, PyObject* args);
PyObject* py_consensus_process_bid (PyObject* self, PyObject* args);
PyObject* py_consensus_is_eligible_for_bid_gloas (PyObject* self, PyObject* args);
PyObject* py_consensus_validate_bid (PyObject* self, PyObject* args);
PyObject* py_consensus_unblind_signed_blinded_block (PyObject* self, PyObject* args);
PyObject* py_consensus_submit_blinded_block_status (PyObject* self, PyObject* args);
PyObject* py_consensus_submit_signed_block_status  (PyObject* self, PyObject* args);
PyObject* py_consensus_verify_builder_request_auth_signature (PyObject* self, PyObject* args);
PyObject* py_consensus_builder_request_auth_failures (PyObject* self, PyObject* args);
PyObject* py_consensus_builder_preferences_failures (PyObject* self, PyObject* args);
PyObject* py_consensus_default_auth_data (PyObject* self, PyObject* args);
PyObject* py_consensus_relay_submission_bid (PyObject* self, PyObject* args);
PyObject* py_consensus_relay_verify_bid_value (PyObject* self, PyObject* args);
PyObject* py_consensus_relay_validators (PyObject* self, PyObject* args);
PyObject* py_consensus_keymanager_json (PyObject* self, PyObject* args);
PyObject* py_consensus_keymanager_run (PyObject* self, PyObject* args);
PyObject* py_consensus_relay_validator_registration (PyObject* self, PyObject* args);
PyObject* py_consensus_relay_delivered_payload (PyObject* self, PyObject* args);
PyObject* py_consensus_relay_received_bid (PyObject* self, PyObject* args);
PyObject* py_consensus_relay_delivered_keeps (PyObject* self, PyObject* args);
PyObject* py_consensus_relay_received_keeps (PyObject* self, PyObject* args);
PyObject* py_consensus_relay_sort_delivered (PyObject* self, PyObject* args);
PyObject* py_consensus_builder_bid_value (PyObject* self, PyObject* args);
PyObject* py_consensus_consensus_version (PyObject* self, PyObject* args);
PyObject* py_consensus_consensus_version_fork (PyObject* self, PyObject* args);
PyObject* py_consensus_merkle_proof                       (PyObject* self, PyObject* args);
PyObject* py_consensus_upgrade_operation (PyObject* self, PyObject* args);
PyObject* py_consensus_verify_blob_sidecar_inclusion_proof (PyObject* self, PyObject* args);
PyObject* py_consensus_process_operation (PyObject* self, PyObject* args);
PyObject* py_consensus_upgrade_state (PyObject* self, PyObject* args);
PyObject* py_consensus_process_epoch (PyObject* self, PyObject* args);
PyObject* py_consensus_rewards_deltas (PyObject* self, PyObject* args);
PyObject* py_consensus_rewards_deltas_batch (PyObject* self, PyObject* args);
PyObject* py_consensus_process_slots (PyObject* self, PyObject* args);
PyObject* py_consensus_state_transition (PyObject* self, PyObject* args);
PyObject* py_consensus_state_transition_across (PyObject* self, PyObject* args);
PyObject* py_consensus_state_transitions (PyObject* self, PyObject* args);
PyObject* py_consensus_state_transitions_across (PyObject* self, PyObject* args);
PyObject* py_consensus_fork_choice (PyObject* self, PyObject* args);
PyObject* py_consensus_fork_choice_with_sampling (PyObject* self, PyObject* args);
PyObject* py_consensus_gossip_validation (PyObject* self, PyObject* args);
PyObject* py_consensus_api_post (PyObject* self, PyObject* args);
PyObject* py_consensus_api_gossip_event (PyObject* self, PyObject* args);
PyObject* py_consensus_initialize_genesis (PyObject* self, PyObject* args);
PyObject* py_consensus_is_valid_genesis_state (PyObject* self, PyObject* args);
PyObject* py_consensus_deposit_tree_new (PyObject* self, PyObject* args);
PyObject* py_consensus_deposit_tree_push_leaf (PyObject* self, PyObject* args);
PyObject* py_consensus_deposit_tree_push_leaves (PyObject* self, PyObject* args);
PyObject* py_consensus_deposit_tree_get_root (PyObject* self, PyObject* args);
PyObject* py_consensus_deposit_tree_finalize (PyObject* self, PyObject* args);
PyObject* py_consensus_deposit_tree_get_proof (PyObject* self, PyObject* args);
PyObject* py_consensus_deposit_tree_get_snapshot (PyObject* self, PyObject* args);
PyObject* py_consensus_deposit_tree_from_snapshot (PyObject* self, PyObject* args);
PyObject* py_consensus_deposit_tree_snapshot_calculate_root (PyObject* self, PyObject* args);
PyObject* py_consensus_compute_weak_subjectivity_period (PyObject* self, PyObject* args);
PyObject* py_consensus_is_within_weak_subjectivity_period (PyObject* self, PyObject* args);
PyObject* py_consensus_get_committee_assignment (PyObject* self, PyObject* args);
PyObject* py_consensus_is_proposer (PyObject* self, PyObject* args);
PyObject* py_consensus_is_assigned_to_sync_committee (PyObject* self, PyObject* args);
PyObject* py_consensus_compute_subnets_for_sync_committee (PyObject* self, PyObject* args);
PyObject* py_consensus_get_ptc_assignment (PyObject* self, PyObject* args);
PyObject* py_consensus_get_upcoming_proposal_slots (PyObject* self, PyObject* args);
PyObject* py_consensus_get_validator_signature (PyObject* self, PyObject* args);
PyObject* py_consensus_get_eth1_vote (PyObject* self, PyObject* args);
PyObject* py_consensus_is_execution_block (PyObject* self, PyObject* args);
PyObject* py_consensus_is_optimistic_candidate_block (PyObject* self, PyObject* args);
PyObject* py_consensus_is_optimistic_node (PyObject* self, PyObject* args);
PyObject* py_consensus_latest_verified_ancestor (PyObject* self, PyObject* args);
PyObject* py_consensus_on_valid_payload (PyObject* self, PyObject* args);
PyObject* py_consensus_on_invalidated_payload (PyObject* self, PyObject* args);
PyObject* py_consensus_is_optimistic_restricted_domain (PyObject* self, PyObject* args);
PyObject* py_consensus_read_slashing_interchange (PyObject* self, PyObject* args);
PyObject* py_consensus_import_slashing_interchange (PyObject* self, PyObject* args);
PyObject* py_consensus_read_signing_request (PyObject* self, PyObject* args);
PyObject* py_consensus_signing_request_root (PyObject* self, PyObject* args);
PyObject* py_consensus_remote_signer_sign (PyObject* self, PyObject* args);
PyObject* py_consensus_remote_signer_public_keys (PyObject* self, PyObject* args);
PyObject* py_consensus_check_block_signing (PyObject* self, PyObject* args);
PyObject* py_consensus_check_attestation_signing (PyObject* self, PyObject* args);
PyObject* py_consensus_record_block_signing (PyObject* self, PyObject* args);
PyObject* py_consensus_record_attestation_signing (PyObject* self, PyObject* args);
PyObject* py_consensus_get_attestation_data (PyObject* self, PyObject* args);
PyObject* py_consensus_get_aggregate_signature (PyObject* self, PyObject* args);
PyObject* py_consensus_construct_attestation (PyObject* self, PyObject* args);
PyObject* py_consensus_construct_single_attestation (PyObject* self, PyObject* args);
PyObject* py_consensus_construct_aggregate (PyObject* self, PyObject* args);
PyObject* py_consensus_construct_aggregate_of_single_attestations (PyObject* self, PyObject* args);
PyObject* py_consensus_construct_sync_committee_contribution (PyObject* self, PyObject* args);
PyObject* py_consensus_process_sync_committee_contributions (PyObject* self, PyObject* args);
PyObject* py_consensus_get_eth1_pending_deposit_count (PyObject* self, PyObject* args);
PyObject* py_consensus_compute_new_state_root (PyObject* self, PyObject* args);
PyObject* py_consensus_compute_on_chain_aggregate (PyObject* self, PyObject* args);
PyObject* py_consensus_get_execution_requests (PyObject* self, PyObject* args);
PyObject* py_consensus_get_execution_payload_bid          (PyObject* self, PyObject* args);
PyObject* py_consensus_get_self_built_execution_payload_bid (PyObject* self, PyObject* args);
PyObject* py_consensus_get_execution_payload_envelope     (PyObject* self, PyObject* args);
PyObject* py_consensus_get_validators_custody_requirement (PyObject* self, PyObject* args);
PyObject* py_consensus_verify_data_column_sidecar         (PyObject* self, PyObject* args);
PyObject* py_consensus_verify_data_column_sidecar_inclusion_proof(PyObject* self, PyObject* args);
PyObject* py_consensus_verify_data_column_sidecar_kzg_proofs(PyObject* self, PyObject* args);
PyObject* py_consensus_verify_partial_data_column_header_inclusion_proof(PyObject* self, PyObject* args);
PyObject* py_consensus_verify_partial_data_column_sidecar_kzg_proofs(PyObject* self, PyObject* args);
PyObject* py_consensus_compute_matrix                     (PyObject* self, PyObject* args);
PyObject* py_consensus_recover_matrix                     (PyObject* self, PyObject* args);
PyObject* py_consensus_light_client_sync                 (PyObject* self, PyObject* args);
PyObject* py_consensus_is_better_update                  (PyObject* self, PyObject* args);
PyObject* py_consensus_genesis_block                     (PyObject* self, PyObject* args);
PyObject* py_consensus_create_light_client_bootstrap     (PyObject* self, PyObject* args);
PyObject* py_consensus_create_light_client_update        (PyObject* self, PyObject* args);
PyObject* py_consensus_light_client_update_as (PyObject* self, PyObject* args);
PyObject* py_consensus_light_client_gossip_full_node (PyObject* self, PyObject* args);
PyObject* py_consensus_light_client_gossip_light_client (PyObject* self, PyObject* args);
PyObject* py_consensus_block_to_light_client_header      (PyObject* self, PyObject* args);
PyObject* py_consensus_light_client_update_proofs        (PyObject* self, PyObject* args);
PyObject* py_consensus_compute_fork_digest               (PyObject* self, PyObject* args);
PyObject* py_consensus_enr_fork_id                       (PyObject* self, PyObject* args);
PyObject* py_consensus_next_fork_digest                  (PyObject* self, PyObject* args);
PyObject* py_consensus_bootnode_fork_id                  (PyObject* self, PyObject* args);
PyObject* py_consensus_enr_record                        (PyObject* self, PyObject* args);
PyObject* py_consensus_digest_epochs (PyObject* self, PyObject* args);
PyObject* py_consensus_fork_of_digest (PyObject* self, PyObject* args);
PyObject* py_consensus_digests_identify (PyObject* self, PyObject* args);
PyObject* py_consensus_get_data_column_sidecars_from_block(PyObject* self, PyObject* args);
PyObject* py_consensus_get_data_column_sidecars_from_column_sidecar(PyObject* self, PyObject* args);
PyObject* py_consensus_compute_shuffled_permutation      (PyObject* self, PyObject* args);
PyObject* py_consensus_compute_shuffled_index            (PyObject* self, PyObject* args);
PyObject* py_consensus_reqresp_protocol_ids               (PyObject* self, PyObject* args);
PyObject* py_consensus_reqresp_parse_protocol_id          (PyObject* self, PyObject* args);
PyObject* py_consensus_reqresp_may_open_stream           (PyObject* self, PyObject* args);
PyObject* py_consensus_reqresp_message                    (PyObject* self, PyObject* args);
PyObject* py_consensus_compute_min_epochs_for_block_requests(PyObject* self, PyObject* args);
PyObject* py_consensus_gossip_topics                      (PyObject* self, PyObject* args);
PyObject* py_consensus_reqresp_request_bounds             (PyObject* self, PyObject* args);
PyObject* py_consensus_reqresp_response_bounds            (PyObject* self, PyObject* args);
PyObject* py_consensus_reqresp_decode_chunk               (PyObject* self, PyObject* args);
PyObject* py_consensus_reqresp_read_stream                (PyObject* self, PyObject* args);
PyObject* py_consensus_reqresp_handle_request             (PyObject* self, PyObject* args);
PyObject* py_consensus_reqresp_response_valid             (PyObject* self, PyObject* args);
PyObject* py_consensus_gossip_topic_bound                 (PyObject* self, PyObject* args);
PyObject* py_consensus_gossip_decode_at_topic             (PyObject* self, PyObject* args);
PyObject* py_consensus_compute_subnet_for_attestation     (PyObject* self, PyObject* args);
PyObject* py_consensus_compute_subnet_for_blob_sidecar    (PyObject* self, PyObject* args);
PyObject* py_consensus_compute_subnet_for_data_column_sidecar(PyObject* self, PyObject* args);
PyObject* py_consensus_compute_subscribed_subnets         (PyObject* self, PyObject* args);

PyObject* py_reqresp_max_compressed_len                   (PyObject* self, PyObject* args);
PyObject* py_reqresp_decode_payload                       (PyObject* self, PyObject* args);
PyObject* py_reqresp_decode_response_chunk                (PyObject* self, PyObject* args);
PyObject* py_reqresp_read_response_stream                 (PyObject* self, PyObject* args);
PyObject* py_reqresp_handle_request                       (PyObject* self, PyObject* args);
PyObject* py_reqresp_encode_payload                       (PyObject* self, PyObject* args);
PyObject* py_reqresp_encode_response_chunk                (PyObject* self, PyObject* args);
PyObject* py_block_header_hash                            (PyObject* self, PyObject* args);
PyObject* py_block_reencode                               (PyObject* self, PyObject* args);
PyObject* py_pow_block_difficulty                         (PyObject* self, PyObject* args);
PyObject* py_pow_chain_forks                              (PyObject* self, PyObject* args);
PyObject* py_pow_seal_hash                                (PyObject* self, PyObject* args);
PyObject* py_pow_check                                    (PyObject* self, PyObject* args);
PyObject* py_pow_validate_ommers                          (PyObject* self, PyObject* args);
PyObject* py_block_transactions_root                      (PyObject* self, PyObject* args);
PyObject* py_block_withdrawals_root                       (PyObject* self, PyObject* args);
PyObject* py_block_deposit_requests                       (PyObject* self, PyObject* args);
PyObject* py_block_requests_hash                          (PyObject* self, PyObject* args);
PyObject* py_block_access_list_hash                       (PyObject* self, PyObject* args);
PyObject* py_block_access_list_check                      (PyObject* self, PyObject* args);
PyObject* py_block_validate_size                          (PyObject* self, PyObject* args);
PyObject* py_fees_base_fee_per_gas                        (PyObject* self, PyObject* args);
PyObject* py_fees_fake_exponential                        (PyObject* self, PyObject* args);
PyObject* py_fees_base_fee_per_blob_gas                   (PyObject* self, PyObject* args);
PyObject* py_fees_excess_blob_gas                         (PyObject* self, PyObject* args);
PyObject* py_fees_blob_data_fee                           (PyObject* self, PyObject* args);
PyObject* py_evm_word_op                                  (PyObject* self, PyObject* args);
PyObject* py_evm_immediate_depths                         (PyObject* self, PyObject* args);
PyObject* py_evm_memory_gas_cost                          (PyObject* self, PyObject* args);
PyObject* py_evm_extend_memory                            (PyObject* self, PyObject* args);
PyObject* py_evm_create_address                           (PyObject* self, PyObject* args);
PyObject* py_evm_create2_address                          (PyObject* self, PyObject* args);
PyObject* py_rlp_encode                                   (PyObject* self, PyObject* args);
PyObject* py_rlp_decode                                   (PyObject* self, PyObject* args);
PyObject* py_rlp_decode_as                                (PyObject* self, PyObject* args);
PyObject* py_ssz_serialize                                (PyObject* self, PyObject* args);
PyObject* py_ssz_deserialize                              (PyObject* self, PyObject* args);
PyObject* py_ssz_hash_tree_root                           (PyObject* self, PyObject* args);
PyObject* py_ssz_generalized_index                        (PyObject* self, PyObject* args);
PyObject* py_ssz_merkle_proof                             (PyObject* self, PyObject* args);
PyObject* py_ssz_merkleize_chunks                         (PyObject* self, PyObject* args);
PyObject* py_ssz_verify_merkle_proof                      (PyObject* self, PyObject* args);
PyObject* py_ssz_merkle_multiproof                        (PyObject* self, PyObject* args);
PyObject* py_ssz_verify_merkle_multiproof                 (PyObject* self, PyObject* args);
PyObject* py_ssz_value_of_json                            (PyObject* self, PyObject* args);
PyObject* py_ssz_json_of_value                            (PyObject* self, PyObject* args);
PyObject* py_snappy_decompress                            (PyObject* self, PyObject* args);
PyObject* py_snappy_compress                              (PyObject* self, PyObject* args);
PyObject* py_snappy_decode_frames                         (PyObject* self, PyObject* args);
PyObject* py_snappy_encode_frames_literal                 (PyObject* self, PyObject* args);
PyObject* py_snappy_encode_frames                         (PyObject* self, PyObject* args);
PyObject* py_snappy_masked_crc                            (PyObject* self, PyObject* args);
PyObject* py_varint_encode                                (PyObject* self, PyObject* args);
PyObject* py_varint_decode                                (PyObject* self, PyObject* args);
PyObject* py_uvarint_encode                               (PyObject* self, PyObject* args);
PyObject* py_uvarint_decode                               (PyObject* self, PyObject* args);
PyObject* py_quic_initial_secrets                         (PyObject* self, PyObject* args);
PyObject* py_quic_packet_keys                             (PyObject* self, PyObject* args);
PyObject* py_quic_tls_key_schedule                        (PyObject* self, PyObject* args);
PyObject* py_quic_tls_derive_secret                       (PyObject* self, PyObject* args);
PyObject* py_quic_tls_finished                            (PyObject* self, PyObject* args);
PyObject* py_quic_varint_encode                           (PyObject* self, PyObject* args);
PyObject* py_quic_varint_decode                           (PyObject* self, PyObject* args);
PyObject* py_multistream_encode                           (PyObject* self, PyObject* args);
PyObject* py_multistream_decode                           (PyObject* self, PyObject* args);
PyObject* py_multistream_listen                           (PyObject* self, PyObject* args);
PyObject* py_multistream_dial                             (PyObject* self, PyObject* args);
PyObject* py_libp2p_upgrade                               (PyObject* self, PyObject* args);
PyObject* py_mplex_encode                                 (PyObject* self, PyObject* args);
PyObject* py_mplex_decode                                 (PyObject* self, PyObject* args);
PyObject* py_mplex_session                                (PyObject* self, PyObject* args);
PyObject* py_yamux_encode                                 (PyObject* self, PyObject* args);
PyObject* py_yamux_decode                                 (PyObject* self, PyObject* args);
PyObject* py_yamux_session                                (PyObject* self, PyObject* args);
PyObject* py_libp2p_public_key                            (PyObject* self, PyObject* args);
PyObject* py_libp2p_peer_id                               (PyObject* self, PyObject* args);
PyObject* py_libp2p_decode_peer_id                        (PyObject* self, PyObject* args);
PyObject* py_libp2p_peer_id_text                          (PyObject* self, PyObject* args);
PyObject* py_libp2p_peer_id_cid_text                      (PyObject* self, PyObject* args);
PyObject* py_libp2p_multihash_of_peer_id_text             (PyObject* self, PyObject* args);
PyObject* py_libp2p_decode_peer_id_text                   (PyObject* self, PyObject* args);
PyObject* py_libp2p_multiaddr_from_text                   (PyObject* self, PyObject* args);
PyObject* py_libp2p_multiaddr_to_text                     (PyObject* self, PyObject* args);
PyObject* py_gossip_message_id                            (PyObject* self, PyObject* args);
PyObject* py_gossip_decode_payload                        (PyObject* self, PyObject* args);
PyObject* py_gossip_rpc_decode                            (PyObject* self, PyObject* args);
PyObject* py_gossip_rpc_encode                            (PyObject* self, PyObject* args);
PyObject* py_gossip_parameters                            (PyObject* self, PyObject* args);
PyObject* py_gossip_receive_rpc                           (PyObject* self, PyObject* args);
PyObject* py_gossip_join                                  (PyObject* self, PyObject* args);
PyObject* py_gossip_leave                                 (PyObject* self, PyObject* args);
PyObject* py_gossip_publish                               (PyObject* self, PyObject* args);
PyObject* py_gossip_heartbeat                             (PyObject* self, PyObject* args);
PyObject* py_gossip_disconnect                            (PyObject* self, PyObject* args);
PyObject* py_gossip_publish_partial                       (PyObject* self, PyObject* args);
PyObject* py_gossip_send_partials                         (PyObject* self, PyObject* args);
PyObject* py_gossip_report_partial                        (PyObject* self, PyObject* args);

PyObject* py_rlpx_ecies_encrypt                           (PyObject* self, PyObject* args);
PyObject* py_rlpx_ecies_decrypt                           (PyObject* self, PyObject* args);
PyObject* py_devp2p_decode_message                        (PyObject* self, PyObject* args);
PyObject* py_devp2p_encode_message                        (PyObject* self, PyObject* args);
PyObject* py_devp2p_route (PyObject* self, PyObject* args);
PyObject* py_devp2p_session (PyObject* self, PyObject* args);
PyObject* py_discv4_decode                                (PyObject* self, PyObject* args);
PyObject* py_discv4_encode                                (PyObject* self, PyObject* args);
PyObject* py_discv4_record_signed_by                      (PyObject* self, PyObject* args);
PyObject* py_discv4_receive                               (PyObject* self, PyObject* args);
PyObject* py_discv4_accept_enr_response                   (PyObject* self, PyObject* args);
PyObject* py_dnsdisc_parse_entry                          (PyObject* self, PyObject* args);
PyObject* py_dnsdisc_subdomain                            (PyObject* self, PyObject* args);
PyObject* py_dnsdisc_verify_root                          (PyObject* self, PyObject* args);
PyObject* py_dnsdisc_parse_url                            (PyObject* self, PyObject* args);
PyObject* py_dnsdisc_resolve                              (PyObject* self, PyObject* args);
PyObject* py_dnsdisc_sign_root                            (PyObject* self, PyObject* args);
PyObject* py_fork_id                                      (PyObject* self, PyObject* args);
PyObject* py_fork_id_schedule                             (PyObject* self, PyObject* args);
PyObject* py_fork_id_encode                               (PyObject* self, PyObject* args);
PyObject* py_mainnet_fork_id                              (PyObject* self, PyObject* args);
PyObject* py_fork_id_validate                             (PyObject* self, PyObject* args);
PyObject* py_eth_message_decode                           (PyObject* self, PyObject* args);
PyObject* py_eth_check_status                             (PyObject* self, PyObject* args);
PyObject* py_eth_check_headers                            (PyObject* self, PyObject* args);
PyObject* py_eth_check_pooled                             (PyObject* self, PyObject* args);
PyObject* py_eth_check_pooled_delivery                    (PyObject* self, PyObject* args);
PyObject* py_eth_session                                  (PyObject* self, PyObject* args);
PyObject* py_eth_wire_hash                                (PyObject* self, PyObject* args);
PyObject* py_eth_receipts_match                           (PyObject* self, PyObject* args);
PyObject* py_eth_check_body                               (PyObject* self, PyObject* args);
PyObject* py_eth_access_lists_answer                      (PyObject* self, PyObject* args);
PyObject* py_eth_check_partial_receipts                   (PyObject* self, PyObject* args);
PyObject* py_eth_verify_cells                             (PyObject* self, PyObject* args);
PyObject* py_snap_message_decode                          (PyObject* self, PyObject* args);
PyObject* py_snap_codes_answer                            (PyObject* self, PyObject* args);
PyObject* py_snap_access_lists_answer                     (PyObject* self, PyObject* args);
PyObject* py_snap_catch_up                                (PyObject* self, PyObject* args);
PyObject* py_snap_entries_to_fetch                        (PyObject* self, PyObject* args);
PyObject* py_snap_trie_nodes_answer                       (PyObject* self, PyObject* args);
PyObject* py_snap_full_account                            (PyObject* self, PyObject* args);
PyObject* py_snap_verify_account_range                    (PyObject* self, PyObject* args);
PyObject* py_snap_verify_storage_ranges                   (PyObject* self, PyObject* args);
PyObject* py_era1_decode                                  (PyObject* self, PyObject* args);
PyObject* py_era1_encode                                  (PyObject* self, PyObject* args);
PyObject* py_era1_accumulator_root                        (PyObject* self, PyObject* args);
PyObject* py_e2hs_decode                                  (PyObject* self, PyObject* args);
PyObject* py_e2hs_file_name                               (PyObject* self, PyObject* args);
PyObject* py_e2hs_encode                                  (PyObject* self, PyObject* args);
PyObject* py_ere_decode                                   (PyObject* self, PyObject* args);
PyObject* py_ere_file_name                                (PyObject* self, PyObject* args);
PyObject* py_history_frozen_accumulator_root              (PyObject* self, PyObject* args);
PyObject* py_history_check_mainnet_epoch_roots            (PyObject* self, PyObject* args);
PyObject* py_history_verify_header_proof                  (PyObject* self, PyObject* args);
PyObject* py_history_verify_ere_proof                     (PyObject* self, PyObject* args);
PyObject* py_history_verify_e2hs_proof                    (PyObject* self, PyObject* args);
PyObject* py_history_check_epoch_root                     (PyObject* self, PyObject* args);
PyObject* py_ere_encode                                   (PyObject* self, PyObject* args);
PyObject* py_ere_accumulator_root                         (PyObject* self, PyObject* args);
PyObject* py_era_decode                                   (PyObject* self, PyObject* args);
PyObject* py_receipt_reencode                             (PyObject* self, PyObject* args);
PyObject* py_receipt_logs_bloom                           (PyObject* self, PyObject* args);
PyObject* py_block_make_receipts                          (PyObject* self, PyObject* args);
PyObject* py_tx_type                                      (PyObject* self, PyObject* args);
PyObject* py_tx_hash                                      (PyObject* self, PyObject* args);
PyObject* py_personal_digest                              (PyObject* self, PyObject* args);
PyObject* py_tx_recover_sender                            (PyObject* self, PyObject* args);
PyObject* py_tx_intrinsic_gas                             (PyObject* self, PyObject* args);
PyObject* py_tx_check                                     (PyObject* self, PyObject* args);
PyObject* py_tx_check_in_block                           (PyObject* self, PyObject* args);
PyObject* py_tx_check_frame_in_block                     (PyObject* self, PyObject* args);
PyObject* py_tx_admit_to_pool                            (PyObject* self, PyObject* args);
PyObject* py_tx_run                                      (PyObject* self, PyObject* args);
PyObject* py_tx_trace_eip3155                            (PyObject* self, PyObject* args);
PyObject* py_state_test                                  (PyObject* self, PyObject* args);
PyObject* py_t8n                                         (PyObject* self, PyObject* args);
PyObject* py_tx_settle                                    (PyObject* self, PyObject* args);
PyObject* py_tx_network_check                             (PyObject* self, PyObject* args);
PyObject* py_tx_elided_check                              (PyObject* self, PyObject* args);
PyObject* py_rlpx_make_auth                               (PyObject* self, PyObject* args);
PyObject* py_rlpx_respond                                 (PyObject* self, PyObject* args);
PyObject* py_rlpx_recipient_secrets                       (PyObject* self, PyObject* args);
PyObject* py_rlpx_finish                                  (PyObject* self, PyObject* args);
PyObject* py_rlpx_write_frames                            (PyObject* self, PyObject* args);
PyObject* py_rlpx_read_frames                             (PyObject* self, PyObject* args);
PyObject* py_block_validate_header                        (PyObject* self, PyObject* args);
PyObject* py_block_check_header                           (PyObject* self, PyObject* args);
PyObject* py_block_dao_extra_data_valid                   (PyObject* self, PyObject* args);
PyObject* py_state_transition                             (PyObject* self, PyObject* args);
PyObject* py_apply_block_access_list                      (PyObject* self, PyObject* args);
PyObject* py_genesis_block                                (PyObject* self, PyObject* args);
PyObject* py_genesis_block_of_file                        (PyObject* self, PyObject* args);
PyObject* py_pq_registration_predeploys                   (PyObject* self, PyObject* args);
PyObject* py_xmss_registration_message                    (PyObject* self, PyObject* args);

PyObject* py_precompile_run                               (PyObject* self, PyObject* args);
PyObject* py_precompile_price                             (PyObject* self, PyObject* args);

PyObject* py_state_root                                   (PyObject* self, PyObject* args);
PyObject* py_state_withdrawals_root                       (PyObject* self, PyObject* args);
PyObject* py_state_dao_fork_root                         (PyObject* self, PyObject* args);
PyObject* py_state_rewards_root                           (PyObject* self, PyObject* args);

PyObject* py_mainnet_active_fork                          (PyObject* self, PyObject* args);
PyObject* py_hoodi_active_fork                            (PyObject* self, PyObject* args);
PyObject* py_sepolia_active_fork                          (PyObject* self, PyObject* args);
PyObject* py_chain_config                                 (PyObject* self, PyObject* args);
PyObject* py_active_fork                                  (PyObject* self, PyObject* args);
PyObject* py_execution_blob_schedule                      (PyObject* self, PyObject* args);
PyObject* py_write_execution_config                       (PyObject* self, PyObject* args);

PyObject* py_engine_new_payload                          (PyObject* self, PyObject* args);
PyObject* py_engine_jwt_build                            (PyObject* self, PyObject* args);
PyObject* py_engine_jwt_check                            (PyObject* self, PyObject* args);
PyObject* py_engine_new_payload_on_chain                 (PyObject* self, PyObject* args);
PyObject* py_engine_build_payload                        (PyObject* self, PyObject* args);
PyObject* py_engine_forkchoice_updated                   (PyObject* self, PyObject* args);
PyObject* py_engine_get_blobs                            (PyObject* self, PyObject* args);
PyObject* py_engine_get_payload_bodies                   (PyObject* self, PyObject* args);
PyObject* py_engine_get_payload                          (PyObject* self, PyObject* args);
PyObject* py_engine_new_payload_routes                   (PyObject* self, PyObject* args);
PyObject* py_engine_read_payload_status                  (PyObject* self, PyObject* args);
PyObject* py_engine_read_forkchoice_response             (PyObject* self, PyObject* args);
PyObject* py_engine_read_get_payload_result              (PyObject* self, PyObject* args);
PyObject* py_engine_read_payload_bodies_result           (PyObject* self, PyObject* args);
PyObject* py_engine_read_get_blobs_result                (PyObject* self, PyObject* args);
PyObject* py_engine_exchange_transition_configuration     (PyObject* self, PyObject* args);
PyObject* py_engine_exchange_capabilities                (PyObject* self, PyObject* args);
PyObject* py_engine_get_client_version                   (PyObject* self, PyObject* args);
PyObject* py_engine_run_node                             (PyObject* self, PyObject* args);
PyObject* py_engine_error_object                         (PyObject* self, PyObject* args);
PyObject* py_engine_rewrite_params                       (PyObject* self, PyObject* args);
PyObject* py_engine_prepare_execution_payload            (PyObject* self, PyObject* args);
PyObject* py_engine_prepare_execution_payload_gloas      (PyObject* self, PyObject* args);
PyObject* py_engine_payload_attributes_event          (PyObject* self, PyObject* args);
PyObject* py_engine_payload_attributes_event_gloas    (PyObject* self, PyObject* args);
PyObject* py_engine_finalized_execution_block_hash       (PyObject* self, PyObject* args);

/* ---- Execution JSON-RPC API (`rpc.c`) --------------------------------- */

PyObject* py_rpc_read_param                              (PyObject* self, PyObject* args);
PyObject* py_rpc_error_groups                            (PyObject* self, PyObject* args);
PyObject* py_rpc_pruned_history_unavailable              (PyObject* self, PyObject* args);
PyObject* py_rpc_serve                                   (PyObject* self, PyObject* args);
PyObject* py_rpc_serve_filters                           (PyObject* self, PyObject* args);
PyObject* py_rpc_serve_testing                           (PyObject* self, PyObject* args);
PyObject* py_rpc_serve_pool                              (PyObject* self, PyObject* args);
PyObject* py_rpc_serve_subscriptions                     (PyObject* self, PyObject* args);
PyObject* py_rpc_encode_block_access_list                (PyObject* self, PyObject* args);
PyObject* py_rpc_apply_overrides                         (PyObject* self, PyObject* args);

/* ---- Typed values (`pyvalue.c`) --------------------------------------- */

/* The Lean `PyValue` of a Python object, or NULL with an exception set. */
lean_object*
pyvalue_of_py(
  PyObject* obj
);

/* The `PyValue` of a successful result as a Python object.
 *
 * A failure inside it becomes an instance of `error_class`.
 * On an error it returns NULL with an exception set. */
PyObject*
except_into_pyvalue(
  lean_object* result,
  PyObject* error_class
);

/* Convert the argument tuple, checking its arity and the ordinary input budget. */
lean_object* pyvalue_args(PyObject* args, Py_ssize_t arity);

/* Convert a borrowed PyValue to a new Python reference. */
PyObject* pyvalue_to_python(b_lean_obj_arg value, PyObject* error_class);

/* Call an export between `PyValue`s on the tuple of the arguments of a method.
 *
 * A call with another number of arguments than `arity` raises `TypeError`. */
PyObject*
call_pyvalue_export(
  lean_object* (*export)(lean_object*),
  PyObject* args,
  Py_ssize_t arity,
  PyObject* error_class
);

PyObject* py_pyvalue_echo                                 (PyObject* self, PyObject* args);

PyObject* py_quic_header_encode(PyObject* self, PyObject* args);
PyObject* py_quic_header_decode(PyObject* self, PyObject* args);
PyObject* py_quic_frame_encode(PyObject* self, PyObject* args);
PyObject* py_quic_frame_decode(PyObject* self, PyObject* args);
PyObject* py_quic_packet_number_width(PyObject* self, PyObject* args);
PyObject* py_quic_packet_number_encode(PyObject* self, PyObject* args);
PyObject* py_quic_packet_number_decode(PyObject* self, PyObject* args);
PyObject* py_tls_certificate_read(PyObject* self, PyObject* args);
PyObject* py_tls_certificate_authenticate(PyObject* self, PyObject* args);
PyObject* py_tls_certificate_authenticate_peer(PyObject* self, PyObject* args);
PyObject* py_tls_certificate_verify_p256(PyObject* self, PyObject* args);

PyObject* py_quic_protect(PyObject* self, PyObject* args);
PyObject* py_quic_unprotect(PyObject* self, PyObject* args);
PyObject* py_quic_retry_tag(PyObject* self, PyObject* args);

PyObject* py_quic_tls_message_encode(PyObject* self, PyObject* args);
PyObject* py_quic_tls_message_decode(PyObject* self, PyObject* args);
PyObject* py_quic_tls_payload_encode(PyObject* self, PyObject* args);
PyObject* py_quic_tls_payload_decode(PyObject* self, PyObject* args);
PyObject* py_quic_tls_transcript(PyObject* self, PyObject* args);
PyObject* py_quic_tls_certificate_verify_input(PyObject* self, PyObject* args);

PyObject* py_quic_tls_client_start(PyObject* self, PyObject* args);
PyObject* py_quic_tls_server_start(PyObject* self, PyObject* args);
PyObject* py_quic_tls_client_step(PyObject* self, PyObject* args);
PyObject* py_quic_tls_server_step(PyObject* self, PyObject* args);

#ifdef ETHLIB_TEST_EXPORTS
/* The module that only the tests use, in `test_exports.c`.
 * The first runs the Lean initializers of its exports, before the end of initialization.
 * The second adds the module to `sys.modules`, once the extension module exists.
 * Each returns -1 with a Python exception set when it fails. */
int test_exports_initialize(void);
int test_exports_register(void);
#endif

#endif /* ETHCS_WRAPPERS_H */
