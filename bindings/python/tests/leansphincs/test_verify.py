"""EthLib's leanSPHINCS check against the pinned verification cases of leanVM."""

from collections import Counter
from pathlib import Path

import pytest

import yaml_values
from ethlib import JsonValue
from ethlib.cryptography import leansphincs
from ethlib.errors import BindingError
from json_values import as_object, as_str
from raising import raises

# The cases come from leanEthereum/leanVM, at the commit that `tests/sources.toml` pins.
# `SHA256SUMS` pins their bytes, and this test writes nothing.
#
# A case is three byte strings and a verdict: true, false, or null for an input of a wrong length.

ROOT = Path(__file__).resolve().parents[4] / "tests" / "cryptography" / "leansphincs" / "verify"

# The sizes come from the Lean constants, through the bindings.
PUBLIC_KEY_LEN = leansphincs.PUBLIC_KEY_LEN
MESSAGE_LEN = leansphincs.MESSAGE_LEN
SIGNATURE_LEN = leansphincs.SIGNATURE_LEN


def b(hex_str: str) -> bytes:
    return bytes.fromhex(hex_str.removeprefix("0x"))


def documents() -> list[tuple[str, JsonValue]]:
    """The name and the document of each case."""
    paths = sorted(ROOT.glob("*/data.yaml"))
    assert paths, f"no cases under {ROOT}"
    return [(path.parent.name, yaml_values.load(path)) for path in paths]


def inputs(case: JsonValue) -> tuple[bytes, bytes, bytes]:
    """The public key, the message and the signature of a case."""
    fields = as_object(case, "input")
    return (
        b(as_str(fields, "public_key")),
        b(as_str(fields, "message")),
        b(as_str(fields, "signature")),
    )


def verdict(case: JsonValue) -> bool | None:
    """The output of a case: whether it verifies, or None when its input is rejected."""
    output = as_object(case)["output"]
    assert output is None or isinstance(output, bool), output
    return output


def rejection(public_key: bytes, message: bytes, signature: bytes) -> str:
    """The message of the rejection of an input of a wrong length, for its first wrong field."""
    if len(public_key) != PUBLIC_KEY_LEN:
        return f"public key is not {PUBLIC_KEY_LEN} bytes"
    if len(message) != MESSAGE_LEN:
        return f"message is not {MESSAGE_LEN} bytes"
    assert len(signature) != SIGNATURE_LEN
    return f"signature is not {SIGNATURE_LEN} bytes"


CASES = documents()
VALID = [inputs(case) for _, case in CASES if verdict(case) is True]

# EIP-8141 takes the 128-bit leanSPHINCS of leanVM f26be5b1.
# The leanVM statement that `lakefile.lean` pins defines a 144-bit leanSPHINCS instead.
# So the check rejects every signature, and a test that needs one accepted fails.
# Until then, the tests that expect a rejection pass whatever the check computes.
REJECTS_EVERY_SIGNATURE = pytest.mark.xfail(
    strict=True,
    raises=AssertionError,
    reason="the pinned leanVM statement defines a 144-bit leanSPHINCS, not the one of EIP-8141",
)


def test_sizes_match_the_valid_cases() -> None:
    # EIP-8141 gives the verifier a 32-byte key and a 32-byte message.
    # The valid cases of leanVM fix all three lengths.
    assert (PUBLIC_KEY_LEN, MESSAGE_LEN) == (32, 32)
    assert {tuple(map(len, case)) for case in VALID} == {
        (PUBLIC_KEY_LEN, MESSAGE_LEN, SIGNATURE_LEN)
    }


def test_the_suite_has_its_26_cases() -> None:
    # Three verify, nineteen are rejected signatures, and four have an input of the wrong length.
    assert Counter(verdict(case) for _, case in CASES) == {True: 3, False: 19, None: 4}


@pytest.mark.parametrize(
    "case",
    [
        pytest.param(case, id=name, marks=REJECTS_EVERY_SIGNATURE if verdict(case) is True else ())
        for name, case in CASES
    ],
)
def test_verify(case: JsonValue) -> None:
    public_key, message, signature = inputs(case)
    expected = verdict(case)
    if expected is None:
        with raises(BindingError, rejection(public_key, message, signature)):
            leansphincs.verify(public_key, message, signature)
    else:
        assert leansphincs.verify(public_key, message, signature) is expected


def flip(data: bytes, index: int) -> bytes:
    """The bytes with the lowest bit of one byte flipped."""
    return data[:index] + bytes([data[index] ^ 1]) + data[index + 1 :]


@REJECTS_EVERY_SIGNATURE
@pytest.mark.parametrize("index", [0, 16, 31])
def test_a_flipped_bit_of_a_valid_key_fails(index: int) -> None:
    # A check that rejected everything would pass the rejected cases, but not the valid ones.
    # So each valid case verifies, and fails once one bit of its key changes.
    for public_key, message, signature in VALID:
        assert leansphincs.verify(public_key, message, signature)
        assert not leansphincs.verify(flip(public_key, index), message, signature)


@pytest.mark.parametrize("index", [0, 31])
def test_a_flipped_bit_of_a_valid_message_fails(index: int) -> None:
    for public_key, message, signature in VALID:
        assert not leansphincs.verify(public_key, flip(message, index), signature)


@pytest.mark.parametrize("index", [0, 100, 3000, SIGNATURE_LEN - 1])
def test_a_flipped_bit_of_a_valid_signature_fails(index: int) -> None:
    for public_key, message, signature in VALID:
        assert not leansphincs.verify(public_key, message, flip(signature, index))


KEY = bytes(PUBLIC_KEY_LEN)
MESSAGE = bytes(MESSAGE_LEN)
SIGNATURE = bytes(SIGNATURE_LEN)

# Inputs of wrong lengths beyond the pinned cases: longer, empty, and several fields wrong at once.
# The first wrong field, in the order key, message, signature, names the rejection.

WRONG_LENGTHS = [
    pytest.param(KEY + b"\0", MESSAGE, SIGNATURE, id="long_public_key"),
    pytest.param(b"", MESSAGE, SIGNATURE, id="empty_public_key"),
    pytest.param(KEY, MESSAGE + b"\0", SIGNATURE, id="long_message"),
    pytest.param(KEY, b"", SIGNATURE, id="empty_message"),
    pytest.param(KEY, MESSAGE, b"", id="empty_signature"),
    pytest.param(b"", b"", b"", id="all_empty"),
    pytest.param(KEY, b"", b"", id="message_and_signature"),
]


@pytest.mark.parametrize(("public_key", "message", "signature"), WRONG_LENGTHS)
def test_rejects_wrong_lengths(public_key: bytes, message: bytes, signature: bytes) -> None:
    with raises(BindingError, rejection(public_key, message, signature)):
        leansphincs.verify(public_key, message, signature)


def test_rejects_non_bytes() -> None:
    # The binding takes only `bytes`, and names the argument.
    public_key, message, signature = VALID[0]
    with raises(TypeError, "public_key must be bytes"):
        # A wrong type on purpose: the test asserts the runtime rejection.
        leansphincs.verify(bytearray(public_key), message, signature)  # ty: ignore[invalid-argument-type]
    with raises(TypeError, "message must be bytes"):
        leansphincs.verify(public_key, bytearray(message), signature)  # ty: ignore[invalid-argument-type]
    with raises(TypeError, "signature must be bytes"):
        leansphincs.verify(public_key, message, bytearray(signature))  # ty: ignore[invalid-argument-type]
