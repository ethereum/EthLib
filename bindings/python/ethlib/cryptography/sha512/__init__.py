"""The SHA-512 hash function, FIPS 180-4 §6.4."""

from ethlib.cryptography._native import sha512 as native_sha512


def sha512(data: bytes) -> bytes:
    """
    The 64-byte SHA-512 digest of the message.

    Every byte string has a digest.

    A non-`bytes` argument raises `TypeError`.
    """
    return native_sha512(data)


__all__ = [
    "sha512",
]
