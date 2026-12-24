"""Node records that EIP-778 refuses or treats apart, from tests/networking/enr."""

from pathlib import Path

import pytest

from ethlib import JsonValue
from ethlib.errors import EnrError
from ethlib.networking import enr
from json_values import as_bool, as_int, as_list, as_object, as_optional_str, as_str, load
from raising import raises

FILES = Path(__file__).resolve().parents[4] / "tests" / "networking" / "enr"
CASES = [as_object(case) for case in as_list(load(FILES / "cases.json"))]

# EthLib's message for each reason that the decoder refuses a record, from the Lean exports.
DECODE_ERRORS = {
    "unsorted_keys": "the keys are not sorted: 0x6964 follows 0x6970",
    "repeated_key": "the key 0x6970 is repeated",
    "too_large": "record has 301 bytes, more than 300",
    "invalid_seq": "sequence number is not an RLP scalar below 2^64",
    "not_canonical_rlp": "record is not one RLP item",
}
KEY_ERROR = "secp256k1 value is not a valid compressed public key"
PORT_ERROR = "the 0x746370 entry is not a big-endian integer below 2^16 without leading zeros"


def _record(case: dict[str, JsonValue]) -> bytes:
    return bytes.fromhex(as_str(case, "record").removeprefix("0x"))


def _ids(cases: list[dict[str, JsonValue]]) -> list[str]:
    return [as_str(case, "name") for case in cases]


REFUSED = [case for case in CASES if not as_bool(case, "decodes")]
DECODED = [case for case in CASES if as_bool(case, "decodes")]


def test_every_reason_is_known() -> None:
    """Each case gives a reason that this file maps to an expected behaviour, or none."""
    known = {*DECODE_ERRORS, "signature_length", "public_key", "port", None}
    assert {as_optional_str(case, "reason") for case in CASES} <= known


@pytest.mark.parametrize("case", REFUSED, ids=_ids(REFUSED))
def test_decoder_refuses(case: dict[str, JsonValue]) -> None:
    """The decoder refuses the record, with the message of the reason of the case."""
    with raises(EnrError, DECODE_ERRORS[as_str(case, "reason")]):
        enr.seq(_record(case))


@pytest.mark.parametrize("case", DECODED, ids=_ids(DECODED))
def test_decoder_accepts(case: dict[str, JsonValue]) -> None:
    """The decoder accepts the record, and reads its sequence number 1."""
    assert enr.seq(_record(case)) == 1


@pytest.mark.parametrize("case", DECODED, ids=_ids(DECODED))
def test_verify_v4(case: dict[str, JsonValue]) -> None:
    """The v4 scheme accepts the record exactly when EIP-778 does."""
    assert enr.verify_v4(_record(case)) is as_bool(case, "verifies")


@pytest.mark.parametrize("case", DECODED, ids=_ids(DECODED))
def test_node_id(case: dict[str, JsonValue]) -> None:
    """A record without a compressed curve point has no node ID; the others have the EIP's."""
    record = _record(case)
    if as_optional_str(case, "reason") == "public_key":
        with raises(EnrError, KEY_ERROR):
            enr.node_id(record)
    else:
        # Every other record holds the key of the EIP's test vector, so it has that node ID.
        expected = "a448f24c6d18e575453db13171562b71999873db5b286df957af199ec94617f7"
        assert enr.node_id(record).hex() == expected


def test_three_byte_port() -> None:
    """A port above 16 bits fails the reading of the addresses, though the record verifies."""
    (case,) = [case for case in CASES if as_optional_str(case, "reason") == "port"]
    with raises(EnrError, PORT_ERROR):
        enr.endpoints(_record(case))


def test_ipv6_takes_the_udp_port() -> None:
    """Without udp6, the udp port applies to the IPv6 address."""
    (case,) = [case for case in CASES if "endpoints" in case]
    expected = as_object(case, "endpoints")
    ip6 = bytes.fromhex(as_str(expected, "ip6"))
    assert enr.endpoints(_record(case)) == (
        None,
        enr.Endpoint(ip6, None, as_int(expected, "udp6"), None),
    )
