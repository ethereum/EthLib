/* Typed wrappers of the libp2p framing, secp256k1 peer ID and TLS certificate exports. */
#include "wrappers.h"

extern lean_object* eth_uvarint_encode(lean_object* args);
extern lean_object* eth_uvarint_decode(lean_object* args);
extern lean_object* eth_multistream_encode(lean_object* args);
extern lean_object* eth_multistream_decode(lean_object* args);
extern lean_object* eth_multistream_listen(lean_object* args);
extern lean_object* eth_multistream_dial(lean_object* args);
extern lean_object* eth_libp2p_upgrade(lean_object* args);
extern lean_object* eth_mplex_encode(lean_object* args);
extern lean_object* eth_mplex_decode(lean_object* args);
extern lean_object* eth_mplex_session(lean_object* args);
extern lean_object* eth_yamux_encode(lean_object* args);
extern lean_object* eth_yamux_decode(lean_object* args);
extern lean_object* eth_yamux_session(lean_object* args);
extern lean_object* eth_libp2p_public_key(lean_object* args);
extern lean_object* eth_libp2p_peer_id(lean_object* args);
extern lean_object* eth_libp2p_decode_peer_id(lean_object* args);
extern lean_object* eth_libp2p_peer_id_text(lean_object* args);
extern lean_object* eth_libp2p_peer_id_cid_text(lean_object* args);
extern lean_object* eth_libp2p_multihash_of_peer_id_text(lean_object* args);
extern lean_object* eth_libp2p_decode_peer_id_text(lean_object* args);
extern lean_object* eth_libp2p_multiaddr_from_text(lean_object* args);
extern lean_object* eth_libp2p_multiaddr_to_text(lean_object* args);

PyObject*
py_uvarint_encode(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_uvarint_encode, args, 1, UVARINT_ERROR);
}

PyObject*
py_uvarint_decode(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_uvarint_decode, args, 1, UVARINT_ERROR);
}

PyObject*
py_multistream_encode(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_multistream_encode, args, 1, MULTISTREAM_ERROR);
}

PyObject*
py_multistream_decode(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_multistream_decode, args, 1, MULTISTREAM_ERROR);
}

PyObject*
py_multistream_listen(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_multistream_listen, args, 2, MULTISTREAM_ERROR);
}

PyObject*
py_multistream_dial(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_multistream_dial, args, 2, MULTISTREAM_ERROR);
}

PyObject*
py_libp2p_upgrade(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_libp2p_upgrade, args, 2, MULTISTREAM_ERROR);
}

PyObject*
py_mplex_encode(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_mplex_encode, args, 1, MPLEX_ERROR);
}

PyObject*
py_mplex_decode(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_mplex_decode, args, 1, MPLEX_ERROR);
}

PyObject*
py_mplex_session(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_mplex_session, args, 1, MPLEX_ERROR);
}

PyObject*
py_yamux_encode(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_yamux_encode, args, 1, YAMUX_ERROR);
}

PyObject*
py_yamux_decode(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_yamux_decode, args, 1, YAMUX_ERROR);
}

PyObject*
py_yamux_session(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_yamux_session, args, 2, YAMUX_ERROR);
}

PyObject*
py_libp2p_public_key(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_libp2p_public_key, args, 1, LIBP2P_IDENTITY_ERROR);
}

PyObject*
py_libp2p_peer_id(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_libp2p_peer_id, args, 1, LIBP2P_IDENTITY_ERROR);
}

PyObject*
py_libp2p_decode_peer_id(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_libp2p_decode_peer_id, args, 1, LIBP2P_IDENTITY_ERROR);
}

PyObject*
py_libp2p_peer_id_text(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_libp2p_peer_id_text, args, 1, LIBP2P_IDENTITY_ERROR);
}

PyObject*
py_libp2p_peer_id_cid_text(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_libp2p_peer_id_cid_text, args, 1, LIBP2P_IDENTITY_ERROR);
}

PyObject*
py_libp2p_multihash_of_peer_id_text(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_libp2p_multihash_of_peer_id_text, args, 1, LIBP2P_IDENTITY_ERROR);
}

PyObject*
py_libp2p_decode_peer_id_text(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_libp2p_decode_peer_id_text, args, 1, LIBP2P_IDENTITY_ERROR);
}

PyObject*
py_libp2p_multiaddr_from_text(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_libp2p_multiaddr_from_text, args, 1, MULTIADDR_ERROR);
}

PyObject*
py_libp2p_multiaddr_to_text(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_libp2p_multiaddr_to_text, args, 1, MULTIADDR_ERROR);
}

extern lean_object* eth_tls_certificate_read(lean_object* args);

PyObject*
py_tls_certificate_read(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_tls_certificate_read, args, 1, TLS_CERTIFICATE_ERROR);
}

extern lean_object* eth_tls_certificate_authenticate(lean_object* args);

PyObject*
py_tls_certificate_authenticate(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_tls_certificate_authenticate, args, 3, TLS_CERTIFICATE_ERROR);
}

extern lean_object* eth_tls_certificate_authenticate_peer(lean_object* args);

PyObject*
py_tls_certificate_authenticate_peer(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_tls_certificate_authenticate_peer, args, 4, TLS_CERTIFICATE_ERROR);
}

extern lean_object* eth_tls_certificate_verify_p256(lean_object* args);

PyObject*
py_tls_certificate_verify_p256(
  PyObject* self,
  PyObject* args
) {
  return call_pyvalue_export(eth_tls_certificate_verify_p256, args, 3, TLS_CERTIFICATE_ERROR);
}
