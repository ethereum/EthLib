"""HMAC-SHA-256 and HMAC-SHA-512, RFC 2104 §2."""

from ethlib.cryptography._native import (
    hmac_sha256 as native_hmac_sha256,
    hmac_sha512 as native_hmac_sha512,
)


def hmac_sha256(key: bytes, message: bytes) -> bytes:
    """
    The 32-byte HMAC-SHA-256 tag of the message under the key.

    Every key and every message has a tag.

    The key is secret, and EthLib makes no constant-time claim.

    A non-`bytes` argument raises `TypeError`.
    """
    return native_hmac_sha256(key, message)


def hmac_sha512(key: bytes, message: bytes) -> bytes:
    """
    The 64-byte HMAC-SHA-512 tag of the message under the key.

    Every key and every message has a tag.

    The key is secret, and EthLib makes no constant-time claim.

    A non-`bytes` argument raises `TypeError`.
    """
    return native_hmac_sha512(key, message)


__all__ = [
    "hmac_sha256",
    "hmac_sha512",
]
