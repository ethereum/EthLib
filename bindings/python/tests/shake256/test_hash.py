"""SHAKE256 against the NIST CAVP short, long, variable-output and Monte Carlo files."""

import hashlib
from collections.abc import Callable
from pathlib import Path

import pytest

from ethlib.cryptography.keccak import shake256
from raising import raises

# The byte-oriented SHAKE256 files of NIST CAVP, CAVS 19.0.
CAVP = Path(__file__).resolve().parent / "cavp"


def _fields(name: str) -> list[tuple[str, str]]:
    """The (key, value) pairs of a file, in order, without comments, headers and blank lines."""
    pairs = []
    for line in (CAVP / name).read_text().splitlines():
        key, sep, value = line.partition(" = ")
        if sep and not key.startswith(("#", "[")):
            pairs.append((key.strip(), value.strip()))
    return pairs


def _read_messages(name: str) -> list[tuple[bytes, bytes]]:
    """The (message, output) pairs of one short-message or long-message file."""
    fields = _fields(name)
    assert [key for key, _ in fields] == ["Len", "Msg", "Output"] * (len(fields) // 3)
    cases = []
    for i in range(0, len(fields), 3):
        bits = int(fields[i][1])
        assert bits % 8 == 0
        # The empty message is written as one placeholder byte, so the length truncates it.
        message = bytes.fromhex(fields[i + 1][1])[: bits // 8]
        cases.append((message, bytes.fromhex(fields[i + 2][1])))
    return cases


def _read_variable() -> list[tuple[bytes, bytes]]:
    """The (message, output) pairs of the variable-output file."""
    fields = _fields("SHAKE256VariableOut.rsp")
    keys = ["COUNT", "Outputlen", "Msg", "Output"]
    assert [key for key, _ in fields] == keys * (len(fields) // 4)
    cases = []
    for i in range(0, len(fields), 4):
        assert int(fields[i][1]) == i // 4
        output = bytes.fromhex(fields[i + 3][1])
        assert int(fields[i + 1][1]) == 8 * len(output)
        cases.append((bytes.fromhex(fields[i + 2][1]), output))
    return cases


SHORT = _read_messages("SHAKE256ShortMsg.rsp")
LONG = _read_messages("SHAKE256LongMsg.rsp")
VARIABLE = _read_variable()


def test_files_are_read_whole() -> None:
    # Short messages have 0 to 272 bytes, at most two full blocks; long ones have 273 or more.
    assert [len(m) for m, _ in SHORT] == list(range(273))
    assert len(LONG) == 100 and all(len(m) >= 273 for m, _ in LONG)
    # Variable outputs run from 2 to 250 bytes, so many span two blocks of 136 bytes.
    assert len(VARIABLE) == 1246
    assert {len(d) for _, d in VARIABLE} == set(range(2, 251))
    # An independent implementation agrees with every output, so the files are read right.
    assert all(hashlib.shake_256(m).digest(len(d)) == d for m, d in SHORT + LONG + VARIABLE)


@pytest.mark.parametrize(("message", "output"), SHORT + LONG + VARIABLE)
def test_hash(message: bytes, output: bytes) -> None:
    assert shake256(message, len(output)) == output


def _read_monte() -> tuple[bytes, list[tuple[int, bytes]]]:
    """The seed and the 100 checkpoints of the Monte Carlo file: output length in bits, output."""
    fields = _fields("SHAKE256Monte.rsp")
    assert fields[0][0] == "Msg"
    seed = bytes.fromhex(fields[0][1])
    rest = fields[1:]
    assert [key for key, _ in rest] == ["COUNT", "Outputlen", "Output"] * 100
    checkpoints = []
    for i in range(0, len(rest), 3):
        assert int(rest[i][1]) == i // 3
        checkpoints.append((int(rest[i + 1][1]), bytes.fromhex(rest[i + 2][1])))
    return seed, checkpoints


# The output lengths of the Monte Carlo chain, in bytes: 16 to 2000 bits.
MIN_BYTES, MAX_BYTES = 2, 250


def _monte(xof: Callable[[bytes, int], bytes], seed: bytes, rounds: int) -> list[tuple[int, bytes]]:
    """The first checkpoints of the SHA3VS §6.3.3 chain, with the given SHAKE256."""
    out: list[tuple[int, bytes]] = []
    length = MAX_BYTES
    output = seed
    for _ in range(rounds):
        for _ in range(1000):
            # Each message is the first 16 bytes of the last output, padded with zeros.
            message = output[:16].ljust(16, b"\x00")
            used = length
            output = xof(message, used)
            # The last 16 bits of the output pick the next length in the range.
            length = MIN_BYTES + int.from_bytes(output[-2:], "big") % (MAX_BYTES - MIN_BYTES + 1)
        out.append((8 * used, output))
    return out


def test_monte_carlo() -> None:
    seed, checkpoints = _read_monte()
    assert _monte(shake256, seed, 100) == checkpoints


def test_monte_carlo_procedure_agrees_with_hashlib() -> None:
    # The same chain with hashlib's SHAKE256 meets the first checkpoint.
    # So the loop follows SHA3VS and the file is read right.
    seed, checkpoints = _read_monte()
    assert _monte(lambda m, n: hashlib.shake_256(m).digest(n), seed, 1) == checkpoints[:1]


def test_zero_length() -> None:
    assert shake256(b"abc", 0) == b""


def test_rejects_bad_arguments() -> None:
    # The binding takes only `bytes`, and a length from 0 to PY_SSIZE_T_MAX.
    with raises(TypeError, "data must be bytes"):
        # A wrong type on purpose: the test asserts the runtime rejection.
        shake256("abc", 32)  # ty: ignore[invalid-argument-type]
    with raises(TypeError, "length must be an int"):
        # A wrong type on purpose: the test asserts the runtime rejection.
        shake256(b"abc", 32.0)  # ty: ignore[invalid-argument-type]
    with raises(OverflowError, "length must not be negative"):
        shake256(b"abc", -1)
