"""AES-GCM against the Wycheproof set `aes_gcm_test.json`."""

from pathlib import Path

import pytest

from ethlib import JsonValue
from ethlib.cryptography import aes
from ethlib.errors import AesError
from json_values import as_int, as_list, as_object, as_str, load
from raising import raises

# The AES-GCM vectors of Wycheproof.
#
# File: testvectors_v1/aes_gcm_test.json
# Repository: C2SP/wycheproof
# Commit: d17cc89fa5c8f4f4d378b5385ebf75da5d0926c9
# Licence: Apache 2.0 (wycheproof/LICENSE)
SET = Path(__file__).resolve().parent / "wycheproof" / "aes_gcm_test.json"


def _cases() -> list[tuple[int, JsonValue]]:
    """Each test of the set, with the key size of its group."""
    data = as_object(load(SET))
    cases = [
        (as_int(group, "keySize"), test)
        for group in as_list(data, "testGroups")
        for test in as_list(group, "tests")
    ]
    assert len(cases) == as_int(data, "numberOfTests")
    return cases


CASES = _cases()
# EthLib implements AES-128 and AES-256 only, the two that Ethereum's protocols use.
SUPPORTED = [(size, test) for size, test in CASES if size in (128, 256)]
AES192 = [test for size, test in CASES if size == 192]


def _fields(test: JsonValue) -> tuple[bytes, ...]:
    return tuple(bytes.fromhex(as_str(test, f)) for f in ("key", "iv", "aad", "msg", "ct", "tag"))


@pytest.mark.parametrize(
    "test", [t for _, t in SUPPORTED if as_str(t, "result") == "valid"], ids=lambda t: t["tcId"]
)
def test_valid(test: JsonValue) -> None:
    key, iv, aad, msg, ct, tag = _fields(test)
    assert aes.gcm_encrypt(key, iv, msg, aad, len(tag)) == ct + tag
    assert aes.gcm_decrypt(key, iv, ct, aad, tag, len(tag)) == msg


@pytest.mark.parametrize(
    "test",
    [t for _, t in SUPPORTED if as_list(t, "flags") == ["ModifiedTag"]],
    ids=lambda t: t["tcId"],
)
def test_modified_tag(test: JsonValue) -> None:
    key, iv, aad, _, ct, tag = _fields(test)
    assert as_str(test, "result") == "invalid"
    with raises(AesError, "EthLib.Cryptography.Aes.Gcm.Error.authentication") as info:
        aes.gcm_decrypt(key, iv, ct, aad, tag, len(tag))
    assert info.value.code == 6


@pytest.mark.parametrize(
    "test",
    [t for _, t in SUPPORTED if as_list(t, "flags") == ["ZeroLengthIv"]],
    ids=lambda t: t["tcId"],
)
def test_zero_length_iv(test: JsonValue) -> None:
    # SP 800-38D §5.2.1.1 requires an IV of at least one bit, for encryption and decryption.
    key, iv, aad, msg, ct, tag = _fields(test)
    assert as_str(test, "result") == "invalid" and iv == b""
    with raises(AesError, "EthLib.Cryptography.Aes.Gcm.Error.ivLength 0") as info:
        aes.gcm_encrypt(key, iv, msg, aad, len(tag))
    assert info.value.code == 3
    with raises(AesError, "EthLib.Cryptography.Aes.Gcm.Error.ivLength 0") as info:
        aes.gcm_decrypt(key, iv, ct, aad, tag, len(tag))
    assert info.value.code == 3


def test_every_invalid_case_has_a_test() -> None:
    # A new kind of invalid case in a later pin must get its own test, not pass unread.
    flags = {tuple(as_list(t, "flags")) for _, t in SUPPORTED if as_str(t, "result") == "invalid"}
    assert flags == {("ModifiedTag",), ("ZeroLengthIv",)}
    assert {as_str(t, "result") for _, t in CASES} == {"valid", "invalid"}


def test_aes192_keys_are_rejected() -> None:
    # A 24-byte key selects no cipher of EthLib, so the export rejects it before GCM.
    assert len(AES192) == 103
    for test in AES192:
        key, iv, aad, msg, ct, tag = _fields(test)
        assert len(key) == 24
        with raises(AesError, "bad key size: 24, expected 16 or 32") as info:
            aes.gcm_encrypt(key, iv, msg, aad, len(tag))
        assert info.value.code == 0
        with raises(AesError, "bad key size: 24, expected 16 or 32") as info:
            aes.gcm_decrypt(key, iv, ct, aad, tag, len(tag))
        assert info.value.code == 0
