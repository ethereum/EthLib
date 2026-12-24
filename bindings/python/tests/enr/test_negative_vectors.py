"""Node records that EIP-778 refuses or treats apart, from tests/networking/enr."""

import hashlib
from pathlib import Path

import pytest

from ethlib import JsonValue
from ethlib.errors import EnrError
from ethlib.networking import enr
from json_values import as_bool, as_int, as_list, as_object, as_optional_str, as_str, load
from raising import raises

FILES = Path(__file__).resolve().parents[4] / "tests" / "networking" / "enr"
CASES = [as_object(case) for case in as_list(load(FILES / "cases.json"))]
REFUSED = [case for case in CASES if not as_bool(case, "decodes")]
DECODED = [case for case in CASES if as_bool(case, "decodes")]

# EthLib's message for each record that the decoder refuses, from the Lean exports.
DECODE_ERRORS = {
    "keys_unsorted": "the keys are not sorted: 0x6964 follows 0x6970",
    "key_repeated": "the key 0x6970 is repeated",
    "value_missing": "the last key has no value",
    "size_301_bytes": "record has 301 bytes, more than 300",
    "seq_2_pow_64": "sequence number is not an RLP scalar below 2^64",
    "seq_leading_zero": "sequence number is not an RLP scalar below 2^64",
    "value_not_canonical_rlp": "record is not one RLP item",
}
KEY_ERROR = "secp256k1 value is not a valid compressed public key"
PORT_ERROR = "the 0x746370 entry is not a big-endian integer below 2^16 without leading zeros"


def _ids(cases: list[dict[str, JsonValue]]) -> list[str]:
    return [as_str(case, "name") for case in cases]


def _hex(value: str) -> bytes:
    return bytes.fromhex(value.removeprefix("0x"))


def _record(case: dict[str, JsonValue]) -> bytes:
    return _hex(as_str(case, "record"))


def _endpoint(value: JsonValue) -> enr.Endpoint | None:
    """The endpoint that a case gives, with no QUIC port, since EIP-778 has none."""
    if value is None:
        return None
    tcp, udp = as_object(value)["tcp"], as_object(value)["udp"]
    return enr.Endpoint(
        _hex(as_str(value, "ip")),
        None if tcp is None else as_int(tcp),
        None if udp is None else as_int(udp),
        None,
    )


def test_digests() -> None:
    """Every file of the directory is pinned, and has its pinned digest."""
    lines = (FILES / "SHA256SUMS").read_text().splitlines()
    entries = [line.split("  ", 1) for line in lines if not line.startswith("#")]
    for digest, name in entries:
        assert hashlib.sha256((FILES / name).read_bytes()).hexdigest() == digest, name
    pinned = {name for _, name in entries} | {"SHA256SUMS", "README.md"}
    assert pinned == {path.name for path in FILES.iterdir()}


def test_counts() -> None:
    """The file holds 23 records: 7 that do not decode and 16 that do."""
    assert (len(REFUSED), len(DECODED)) == (7, 16)
    assert set(_ids(REFUSED)) == DECODE_ERRORS.keys()


@pytest.mark.parametrize("case", REFUSED, ids=_ids(REFUSED))
def test_decoder_refuses(case: dict[str, JsonValue]) -> None:
    """The decoder refuses the record, with EthLib's message for it."""
    with raises(EnrError, DECODE_ERRORS[as_str(case, "name")]):
        enr.seq(_record(case))


@pytest.mark.parametrize("case", REFUSED, ids=_ids(REFUSED))
def test_verify_refuses_what_does_not_decode(case: dict[str, JsonValue]) -> None:
    """The v4 check decodes first, so it raises on bytes that are no record."""
    with raises(EnrError, DECODE_ERRORS[as_str(case, "name")]):
        enr.verify_v4(_record(case))


@pytest.mark.parametrize("case", DECODED, ids=_ids(DECODED))
def test_seq(case: dict[str, JsonValue]) -> None:
    """The decoder reads the sequence number of the case."""
    assert enr.seq(_record(case)) == as_int(case, "seq")


@pytest.mark.parametrize("case", DECODED, ids=_ids(DECODED))
def test_verify_v4(case: dict[str, JsonValue]) -> None:
    """The v4 scheme accepts the record exactly when EIP-778 does."""
    assert enr.verify_v4(_record(case)) is as_bool(case, "verifies")


@pytest.mark.parametrize("case", DECODED, ids=_ids(DECODED))
def test_node_id(case: dict[str, JsonValue]) -> None:
    """The node ID is the case's, and a record without a compressed curve point has none."""
    expected = as_optional_str(case, "node_id")
    if expected is None:
        with raises(EnrError, KEY_ERROR):
            enr.node_id(_record(case))
    else:
        assert enr.node_id(_record(case)) == _hex(expected)


@pytest.mark.parametrize("case", DECODED, ids=_ids(DECODED))
def test_endpoints(case: dict[str, JsonValue]) -> None:
    """The endpoints are the case's, and a port above 16 bits refuses them."""
    expected = case["endpoints"]
    if expected is None:
        with raises(EnrError, PORT_ERROR):
            enr.endpoints(_record(case))
    else:
        ip4, ip6 = as_object(expected)["ip4"], as_object(expected)["ip6"]
        assert enr.endpoints(_record(case)) == (_endpoint(ip4), _endpoint(ip6))
