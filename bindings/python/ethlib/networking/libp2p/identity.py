"""secp256k1 libp2p identities: the public-key protobuf, the peer ID and its two text forms."""

# Every domain links into one extension module.
# That module lives in the `cryptography` package.
from ethlib.cryptography import _native
from ethlib.errors import Libp2pIdentityError


def public_key(secret: bytes) -> bytes:
    """The public-key protobuf of a 32-byte big-endian secret in [1, n), n the group order."""
    return _native.libp2p_public_key(secret)


def peer_id(key: bytes) -> bytes:
    """The peer ID of a canonical 37-byte secp256k1 public-key protobuf."""
    return _native.libp2p_peer_id(key)


def decode_peer_id(identifier: bytes) -> bytes:
    """The public-key protobuf that a binary secp256k1 peer ID names."""
    return _native.libp2p_decode_peer_id(identifier)


def peer_id_text(peer_id: bytes) -> str:
    """The legacy text of a peer ID: its multihash in base58btc."""
    return _native.libp2p_peer_id_text(peer_id)


def peer_id_cid_text(peer_id: bytes) -> str:
    """The text of a peer ID as a CIDv1 of multicodec `libp2p-key`, in lowercase base32."""
    return _native.libp2p_peer_id_cid_text(peer_id)


def multihash_of_peer_id_text(text: str) -> bytes:
    """The multihash that a peer ID text names, in either form, checked as a peer ID."""
    return _native.libp2p_multihash_of_peer_id_text(text)


def decode_peer_id_text(text: str) -> bytes:
    """The public-key protobuf that a secp256k1 peer ID names, in either text form."""
    return _native.libp2p_decode_peer_id_text(text)


__all__ = [
    "Libp2pIdentityError",
    "decode_peer_id",
    "decode_peer_id_text",
    "multihash_of_peer_id_text",
    "peer_id",
    "peer_id_cid_text",
    "peer_id_text",
    "public_key",
]
