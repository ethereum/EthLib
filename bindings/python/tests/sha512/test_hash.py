"""SHA-512 against the NIST CAVP short-message, long-message and Monte Carlo files."""

import hashlib
from collections.abc import Callable
from pathlib import Path

import pytest

from ethlib.cryptography.sha512 import sha512
from raising import raises

# The byte-oriented SHA-512 files of NIST CAVP, CAVS 11.0 and 11.1.
CAVP = Path(__file__).resolve().parent / "cavp"


def _read_messages(name: str) -> list[tuple[bytes, bytes]]:
    """The (message, digest) pairs of one short-message or long-message file."""
    cases: list[tuple[bytes, bytes]] = []
    length: int | None = None
    message: str | None = None
    for line in (CAVP / name).read_text().splitlines():
        key, sep, value = line.partition(" = ")
        if not sep:
            continue
        key, value = key.strip(), value.strip()
        if key == "Len":
            length = int(value)
        elif key == "Msg":
            message = value
        elif key == "MD":
            assert length is not None and message is not None and length % 8 == 0
            # The empty message is written as one placeholder byte, so the length truncates it.
            cases.append((bytes.fromhex(message)[: length // 8], bytes.fromhex(value)))
            length, message = None, None
    return cases


SHORT = _read_messages("SHA512ShortMsg.rsp")
LONG = _read_messages("SHA512LongMsg.rsp")


def test_files_are_read_whole() -> None:
    # Short messages run from 0 to 128 bytes, long ones from 136 to 17408 bytes in steps of 136.
    assert len(SHORT) == 129 and len(LONG) == 128
    # An independent implementation agrees with every digest, so the files are read right.
    assert all(hashlib.sha512(m).digest() == d for m, d in SHORT + LONG)


@pytest.mark.parametrize(("message", "digest"), SHORT + LONG)
def test_hash(message: bytes, digest: bytes) -> None:
    assert sha512(message) == digest


def _read_monte() -> tuple[bytes, list[bytes]]:
    """The seed and the 100 checkpoint digests of the Monte Carlo file, in order."""
    seed: bytes | None = None
    checkpoints: list[bytes] = []
    for line in (CAVP / "SHA512Monte.rsp").read_text().splitlines():
        key, _, value = line.partition(" = ")
        if key.strip() == "Seed":
            seed = bytes.fromhex(value.strip())
        elif key.strip() == "COUNT":
            assert int(value) == len(checkpoints)
        elif key.strip() == "MD":
            checkpoints.append(bytes.fromhex(value.strip()))
    assert seed is not None and len(checkpoints) == 100
    return seed, checkpoints


def _monte(digest: Callable[[bytes], bytes], seed: bytes, rounds: int) -> list[bytes]:
    """The first checkpoints of the SHAVS §6.4 chain, with the given hash."""
    out: list[bytes] = []
    for _ in range(rounds):
        # Each checkpoint hashes 1000 messages, each the last three digests joined.
        md: list[bytes] = [seed, seed, seed]
        for _ in range(1000):
            md = [md[1], md[2], digest(md[0] + md[1] + md[2])]
        seed = md[2]
        out.append(seed)
    return out


def test_monte_carlo() -> None:
    seed, checkpoints = _read_monte()
    assert _monte(sha512, seed, 100) == checkpoints


def test_monte_carlo_procedure_agrees_with_hashlib() -> None:
    # The same chain with hashlib's SHA-512 meets the first checkpoint.
    # So the loop follows SHAVS and the file is read right.
    seed, checkpoints = _read_monte()
    assert _monte(lambda m: hashlib.sha512(m).digest(), seed, 1) == checkpoints[:1]


def test_rejects_non_bytes() -> None:
    # The binding takes only `bytes`.
    with raises(TypeError, "data must be bytes"):
        # A wrong type on purpose: the test asserts the runtime rejection.
        sha512("abc")  # ty: ignore[invalid-argument-type]
