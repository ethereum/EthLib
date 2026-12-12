"""Keccak-256, Keccak-512, the SHAKE256 extendable-output function and Keccak-f[1600]."""

from ethlib.cryptography._native import (
    KECCAK_STATE_SIZE,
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
    """The first `length` bytes of the SHAKE256 output of the message, FIPS 202 §6.2."""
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
    "KECCAK_STATE_SIZE",
    "KeccakError",
    "keccak256",
    "keccak512",
    "keccak_f1600",
    "shake256",
]
