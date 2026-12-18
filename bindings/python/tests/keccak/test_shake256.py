"""SHAKE256 against the independent implementation of the standard library."""

import hashlib

import pytest
from hypothesis import given, strategies as st

from ethlib.cryptography import keccak

# The rate of SHAKE256: 1088 bits, 136 bytes, so a block of output or of message is 136 bytes.
RATE = 136


# Empty, one byte, around the 40 bytes of a leanXMSS key, around one block, and exactly two.
# The last is several hundred blocks.
@pytest.mark.parametrize(
    "length", [0, 1, 35, 36, 39, 40, 41, RATE - 1, RATE, RATE + 1, 2 * RATE, 40 * 1024]
)
def test_output_lengths(length: int) -> None:
    data = b"abc"
    assert keccak.shake256(data, length) == hashlib.shake_256(data).digest(length)


# Messages around one block, which change the number of absorbed blocks.
@pytest.mark.parametrize("size", [RATE - 1, RATE, RATE + 1])
def test_message_sizes(size: int) -> None:
    data = bytes(i % 251 for i in range(size))
    assert keccak.shake256(data, 36) == hashlib.shake_256(data).digest(36)


# The lengths stop at four blocks, across three squeeze boundaries, to keep each example fast.
@given(data=st.binary(), length=st.integers(min_value=0, max_value=4 * RATE))
def test_matches_hashlib(data: bytes, length: int) -> None:
    assert keccak.shake256(data, length) == hashlib.shake_256(data).digest(length)
