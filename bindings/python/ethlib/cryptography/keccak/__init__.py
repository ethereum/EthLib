"""The Keccak-256, Keccak-512 and SHAKE256 hash functions and the Keccak-f[1600] permutation."""

from ethlib.cryptography._native import (
    keccak256 as native_keccak256,
    keccak512 as native_keccak512,
    keccak_f1600 as native_keccak_f1600,
    shake256 as native_shake256,
)
from ethlib.errors import KeccakError


def keccak256(data: bytes) -> bytes:
    """
    The 32-byte Keccak-256 digest of the message.

    Every byte string has a digest.

    It differs from SHA3-256, whose padding starts with `0x06` instead of `0x01`.

    A non-`bytes` argument raises `TypeError`.
    """
    return native_keccak256(data)


def keccak512(data: bytes) -> bytes:
    """The 64-byte Keccak-512 digest of the message."""
    return native_keccak512(data)


def shake256(data: bytes, length: int) -> bytes:
    """
    The first `length` bytes of SHAKE256 of the message, FIPS 202 §6.2.

    A negative length, or one of `2^64` or more, raises `OverflowError`.
    Any other length above `2^24` bytes raises `KeccakError`.
    A non-`bytes` message or a non-`int` length raises `TypeError`.
    """
    return native_shake256(data, length)


def keccak_f1600(state: bytes) -> bytes:
    """
    The Keccak-f[1600] permutation of a 200-byte state string.

    Lane `i` is bytes `8i` to `8i + 7`, the first least significant, as in FIPS 202 §3.1.3.

    A state of another length raises `ValueError`, and a non-`bytes` argument raises `TypeError`.
    The binding checks the length before Lean runs.
    """
    return native_keccak_f1600(state)


__all__ = [
    "KeccakError",
    "keccak256",
    "keccak512",
    "keccak_f1600",
    "shake256",
]
