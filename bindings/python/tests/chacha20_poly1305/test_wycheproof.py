"""ChaCha20-Poly1305 against the Wycheproof set `chacha20_poly1305_test.json`."""

from pathlib import Path

import pytest

from ethlib import JsonValue
from ethlib.cryptography.chacha20_poly1305 import (
    ChaCha20Poly1305Error,
    chacha20_poly1305_decrypt,
    chacha20_poly1305_encrypt,
)
from json_values import as_int, as_list, as_object, as_str, load
from raising import raises

# The ChaCha20-Poly1305 vectors of Wycheproof.
#
# File: testvectors_v1/chacha20_poly1305_test.json
# Repository: C2SP/wycheproof
# Commit: c0cfeee0654850a5f407628a00381e6e685227cd
# Licence: Apache 2.0 (wycheproof/LICENSE)
SET = Path(__file__).resolve().parent / "wycheproof" / "chacha20_poly1305_test.json"


def _cases() -> list[JsonValue]:
    """Each test of the set."""
    data = as_object(load(SET))
    cases = [test for group in as_list(data, "testGroups") for test in as_list(group, "tests")]
    assert len(cases) == as_int(data, "numberOfTests")
    return cases


CASES = _cases()


def _fields(test: JsonValue) -> tuple[bytes, ...]:
    return tuple(bytes.fromhex(as_str(test, f)) for f in ("key", "iv", "aad", "msg", "ct", "tag"))


def _with(flag: str) -> list[JsonValue]:
    return [t for t in CASES if as_str(t, "result") == "invalid" and as_list(t, "flags") == [flag]]


@pytest.mark.parametrize(
    "test", [t for t in CASES if as_str(t, "result") == "valid"], ids=lambda t: t["tcId"]
)
def test_valid(test: JsonValue) -> None:
    key, iv, aad, msg, ct, tag = _fields(test)
    assert chacha20_poly1305_encrypt(key, iv, aad, msg) == (ct, tag)
    assert chacha20_poly1305_decrypt(key, iv, aad, ct, tag) == msg


@pytest.mark.parametrize("test", _with("ModifiedTag"), ids=lambda t: t["tcId"])
def test_modified_tag(test: JsonValue) -> None:
    key, iv, aad, msg, ct, tag = _fields(test)
    # The ciphertext is the honest one, so only the tag can cause the rejection.
    assert chacha20_poly1305_encrypt(key, iv, aad, msg)[0] == ct
    message = "EthLib.Cryptography.ChaCha20Poly1305.ChaCha20Poly1305Error.authenticationFailed"
    with raises(ChaCha20Poly1305Error, message) as info:
        chacha20_poly1305_decrypt(key, iv, aad, ct, tag)
    assert info.value.code == 3


@pytest.mark.parametrize("test", _with("InvalidNonceSize"), ids=lambda t: t["tcId"])
def test_invalid_nonce_size(test: JsonValue) -> None:
    # RFC 8439 §2.8 takes a 96-bit nonce, so both directions reject any other size.
    #
    # These cases also have an empty tag, so this pins that decryption checks the nonce first.
    key, iv, aad, msg, ct, tag = _fields(test)
    message = f"expected 12 bytes, got {len(iv)}"
    with raises(ChaCha20Poly1305Error, message) as info:
        chacha20_poly1305_encrypt(key, iv, aad, msg)
    assert info.value.code == 0
    with raises(ChaCha20Poly1305Error, message) as info:
        chacha20_poly1305_decrypt(key, iv, aad, ct, tag)
    assert info.value.code == 0


def test_every_invalid_case_has_a_test() -> None:
    # A new kind of invalid case in a later pin must get its own test, not pass unread.
    flags = {tuple(as_list(t, "flags")) for t in CASES if as_str(t, "result") == "invalid"}
    assert flags == {("ModifiedTag",), ("InvalidNonceSize",)}
    assert {as_str(t, "result") for t in CASES} == {"valid", "invalid"}
