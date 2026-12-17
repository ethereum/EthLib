"""X25519 against the Wycheproof set `x25519_test.json`."""

from pathlib import Path

import pytest

from ethlib import JsonValue
from ethlib.cryptography.x25519 import x25519
from json_values import as_int, as_list, as_object, as_str, load

# The X25519 vectors of Wycheproof.
#
# File: testvectors_v1/x25519_test.json
# Repository: C2SP/wycheproof
# Commit: c0cfeee0654850a5f407628a00381e6e685227cd
# Licence: Apache 2.0 (wycheproof/LICENSE)
SET = Path(__file__).resolve().parent / "wycheproof" / "x25519_test.json"


def _cases() -> list[JsonValue]:
    """Each test of the set."""
    data = as_object(load(SET))
    cases = [test for group in as_list(data, "testGroups") for test in as_list(group, "tests")]
    assert len(cases) == as_int(data, "numberOfTests")
    return cases


CASES = _cases()


@pytest.mark.parametrize("test", CASES, ids=lambda t: t["tcId"])
def test_shared(test: JsonValue) -> None:
    # X25519 is defined on every input, so an acceptable case must give its shared value too.
    fields = ("private", "public", "shared")
    private, public, shared = (bytes.fromhex(as_str(test, f)) for f in fields)
    assert x25519(private, public) == shared


def test_case_kinds_are_known() -> None:
    # A later pin with an invalid case, or a new kind of acceptable case, must be read first.
    assert {as_str(t, "result") for t in CASES} == {"valid", "acceptable"}
    flags = {f for t in CASES if as_str(t, "result") == "acceptable" for f in as_list(t, "flags")}
    assert flags == {
        "EdgeCaseMultiplication",
        "EdgeCaseShared",
        "Ktv",
        "LowOrderPublic",
        "NonCanonicalPublic",
        "SmallPublicKey",
        "SpecialPublicKey",
        "Twist",
        "ZeroSharedSecret",
    }
