"""The little-endian reader that the consensus tests share."""

import pytest

from raising import raises

from .ssz_bytes import uint


def test_reads_4_and_8_bytes():
    assert uint(bytes([1, 2, 0, 0])) == 0x0201
    assert uint(bytes([0xFF] * 8)) == 2**64 - 1


@pytest.mark.parametrize("length", [n for n in range(10) if n not in (4, 8)] + [16])
def test_refuses_another_length(length: int):
    # A slice past the end of the bytes is short, so it must not read as a smaller integer.
    with raises(ValueError, f"expected 4 or 8 bytes, got {length}"):
        uint(bytes(length))
