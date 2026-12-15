"""Encodings of 48 bytes that are no compressed G1 point, as commitments and as proofs."""

import pytest
from py_ecc import optimized_bls12_381 as bls

from ethlib.cryptography import kzg
from raising import raises

from . import fixtures

# The verdicts are those of ckzg 2.1.7, the Python binding of c-kzg-4844.
# It rejects each encoding below, as the commitment and as the proof of the point check.
#
# The point at infinity commits to the zero polynomial, whose value at 0 is 0.
# Its proof at 0 is the point at infinity too, so the check holds before one input is replaced.

INFINITY = fixtures.G1_POINT_AT_INFINITY
ZERO = bytes(kzg.BYTES_PER_FIELD_ELEMENT)

# The three top bits of the first byte are flags: compression, infinity and the sign of y.
COMPRESSION = 0x80


def _compressed_x(x: int) -> bytes:
    """The 48 bytes of `x` in big-endian order, with the compression flag set."""
    data = x.to_bytes(48, "big")
    return bytes([data[0] | COMPRESSION]) + data[1:]


ENCODINGS = [
    # The infinity flag allows no sign flag.
    pytest.param(bytes([0xE0]) + bytes(47), id="infinity-with-sign"),
    # The infinity flag requires every other bit to be zero.
    pytest.param(bytes([0xC0]) + bytes(46) + b"\x01", id="infinity-with-last-bit"),
    pytest.param(bytes([0xC1]) + bytes(47), id="infinity-with-first-x-bit"),
    # Forty-eight bytes hold only a compressed point.
    pytest.param(bytes([0x40]) + bytes(47), id="infinity-uncompressed"),
    pytest.param(bytes(48), id="all-zero"),
    pytest.param(bytes([fixtures.G1[0] & 0x7F]) + fixtures.G1[1:], id="generator-uncompressed"),
    # The coordinate x must be below the field modulus p.
    pytest.param(_compressed_x(bls.field_modulus), id="x-equals-p"),
    pytest.param(_compressed_x(bls.field_modulus + 1), id="x-equals-p-plus-1"),
    # The point (0, 2) lies on y^2 = x^3 + 4 and has order 3, so it is outside G1.
    pytest.param(_compressed_x(0), id="x-0-order-3"),
    # x = 4 is the least positive x on the curve, and r times its point is not the identity.
    pytest.param(_compressed_x(4), id="x-4-outside-g1"),
]


def test_infinity_proves_zero_at_zero() -> None:
    """The check that every case below breaks holds as it is."""
    assert kzg.verify_kzg_proof(INFINITY, ZERO, ZERO, INFINITY)


@pytest.mark.parametrize("encoding", ENCODINGS)
def test_rejected_as_commitment(encoding: bytes) -> None:
    """The point check rejects the bytes as a commitment."""
    with raises(kzg.KzgError, "invalid commitment") as info:
        kzg.verify_kzg_proof(encoding, ZERO, ZERO, INFINITY)
    assert info.value.code == 6


@pytest.mark.parametrize("encoding", ENCODINGS)
def test_rejected_as_proof(encoding: bytes) -> None:
    """The point check rejects the bytes as a proof."""
    with raises(kzg.KzgError, "invalid proof") as info:
        kzg.verify_kzg_proof(INFINITY, ZERO, ZERO, encoding)
    assert info.value.code == 7
