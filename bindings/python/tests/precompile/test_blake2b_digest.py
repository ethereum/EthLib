"""Whole-message BLAKE2b bindings against published answers and hashlib."""

import hashlib

import pytest

from ethlib.cryptography.blake2b import blake2b_256, blake2b_512
from raising import raises

from .test_blake2b_kat import CASES


# Unkeyed cases from BLAKE2/BLAKE2, commit ed1974ea83433eba7b2d95c5dcd9ac33cb847913.
@pytest.mark.parametrize("case", CASES[:256], ids=lambda c: str(len(c["in"]) // 2))
def test_published_512(case: dict[str, str]) -> None:
    assert blake2b_512(bytes.fromhex(case["in"]), bytes(16)) == bytes.fromhex(case["out"])


@pytest.mark.parametrize("length", [0, 1, 3, 7, 8, 127, 128, 129, 255, 256, 257, 513])
@pytest.mark.parametrize("personal", [bytes(16), bytes(range(16)), bytes(range(240, 256)), b"a\0b\0c\0d\0e\0f\0g\0h\0"])
@pytest.mark.parametrize("size,hash_fn", [(32, blake2b_256), (64, blake2b_512)])
def test_hashlib(length: int, personal: bytes, size: int, hash_fn) -> None:
    message = bytes(i % 256 for i in range(length))
    assert hash_fn(message, personal) == hashlib.blake2b(message, digest_size=size, person=personal).digest()


@pytest.mark.parametrize("hash_fn", [blake2b_256, blake2b_512])
@pytest.mark.parametrize("length", [0, 1, 15, 17, 32])
def test_rejects_personalization_width(hash_fn, length: int) -> None:
    with raises(ValueError, "personalization must be exactly 16 bytes"):
        hash_fn(b"message", bytes(length))


@pytest.mark.parametrize("hash_fn", [blake2b_256, blake2b_512])
def test_rejects_non_bytes(hash_fn) -> None:
    # These calls assert the runtime rejection of non-bytes arguments.
    with raises(TypeError, "data and personalization must be bytes"):
        hash_fn(bytearray(b"message"), bytes(16))
    with raises(TypeError, "data and personalization must be bytes"):
        hash_fn(b"message", bytearray(16))


def test_digest_size_changes_initialization() -> None:
    assert blake2b_256(b"abc", bytes(16)) != blake2b_512(b"abc", bytes(16))[:32]
