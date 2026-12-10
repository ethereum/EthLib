"""SHAKE256 against the independent implementation of the standard library."""

import hashlib

import pytest
from hypothesis import given, strategies as st

from ethlib.cryptography import keccak
from ethlib.errors import KeccakError
from raising import raises

# The rate of SHAKE256: 1088 bits, 136 bytes, so a block of output or of message is 136 bytes.
RATE = 136

# The largest output that the export gives, 2^24 bytes.
MAX_LENGTH = 2**24


# Empty, one byte, around the 36 bytes of a leanXMSS key, around one block, and exactly two.
# The last is several hundred blocks.
@pytest.mark.parametrize("length", [0, 1, 35, 36, RATE - 1, RATE, RATE + 1, 2 * RATE, 36 * 1024])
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


def test_longest_output() -> None:
    # The cap itself is accepted: 2^24 bytes, about 123,000 squeezed blocks.
    assert keccak.shake256(b"abc", MAX_LENGTH) == hashlib.shake_256(b"abc").digest(MAX_LENGTH)


@pytest.mark.parametrize("length", [MAX_LENGTH + 1, 2**64 - 1])
def test_rejects_long_output(length: int) -> None:
    message = f"SHAKE256: at most {MAX_LENGTH} bytes of output, got {length}"
    with raises(KeccakError, message) as error:
        keccak.shake256(b"", length)
    assert error.value.code == 0


@pytest.mark.parametrize("length", [-1, 2**64])
def test_rejects_length_outside_uint64(length: int) -> None:
    with raises(OverflowError, "length must be in [0, 2^64)"):
        keccak.shake256(b"", length)


def test_rejects_non_bytes() -> None:
    # The binding takes only `bytes`, and an `int` length.
    # Wrong types on purpose: the test asserts the runtime rejections.
    with raises(TypeError, "data must be bytes"):
        keccak.shake256(bytearray(3), 36)  # ty: ignore[invalid-argument-type]
    with raises(TypeError, "length must be int"):
        keccak.shake256(b"", 36.0)  # ty: ignore[invalid-argument-type]
