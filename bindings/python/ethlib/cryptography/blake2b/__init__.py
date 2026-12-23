"""Unkeyed sequential BLAKE2b with a 16-byte personalization."""

from ethlib.cryptography._native import blake2b_256 as native_blake2b_256
from ethlib.cryptography._native import blake2b_512 as native_blake2b_512


def blake2b_256(data: bytes, personalization: bytes) -> bytes:
    """Return 32 digest bytes. An invalid personalization width raises ValueError."""
    return native_blake2b_256(data, personalization)


def blake2b_512(data: bytes, personalization: bytes) -> bytes:
    """Return 64 digest bytes. An invalid personalization width raises ValueError."""
    return native_blake2b_512(data, personalization)


__all__ = ["blake2b_256", "blake2b_512"]
