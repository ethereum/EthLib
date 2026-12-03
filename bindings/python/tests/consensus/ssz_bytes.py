"""The SSZ bytes that the consensus tests build or read by hand."""

import struct
from collections.abc import Mapping, Sequence

from eth_typing import BLSSignature
from py_ecc.bls import G2ProofOfPossession
from py_ecc.bls.g2_primitives import G2_to_signature, signature_to_G2
from py_ecc.optimized_bls12_381 import neg


def container(fields: Sequence[tuple[str, int | None]], values: Mapping[str, bytes]) -> bytes:
    """The SSZ bytes of a container: its fixed part with an offset for each variable field."""
    # Each field has its size, or None for a field of variable size.
    # A field without a value is zero, or empty when its size varies.
    fixed_size = sum(4 if size is None else size for _, size in fields)
    fixed, variable = b"", b""
    for name, size in fields:
        if size is None:
            fixed += struct.pack("<I", fixed_size + len(variable))
            variable += values.get(name, b"")
        else:
            fixed += values.get(name, bytes(size))
    return fixed + variable


def bitlist(bits: Sequence[bool]) -> bytes:
    """The SSZ bytes of a bitlist: the bits from the lowest, then a closing bit."""
    value = sum(1 << i for i, bit in enumerate(bits) if bit) | (1 << len(bits))
    return value.to_bytes(len(bits) // 8 + 1, "little")


def aggregate_signatures(signatures: Sequence[bytes]) -> bytes:
    """The aggregate of py_ecc, which types its signatures as BLSSignature."""
    return G2ProofOfPossession.Aggregate([BLSSignature(signature) for signature in signatures])


def negate_signature(signature: bytes) -> bytes:
    """The signature of the negated point, which cancels the given one in an aggregate."""
    return G2_to_signature(neg(signature_to_G2(BLSSignature(signature))))


def uint(data: bytes) -> int:
    """The little-endian integer of 4 or 8 bytes; any other length raises ValueError."""
    # A slice past the end of the bytes is short, and reads no integer.
    if len(data) not in (4, 8):
        raise ValueError(f"expected 4 or 8 bytes, got {len(data)}")
    return int.from_bytes(data, "little")
