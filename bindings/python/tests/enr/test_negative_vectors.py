"""Node records that EIP-778 refuses or treats apart, from tests/networking/enr."""

import hashlib
from pathlib import Path

import pytest

from ethlib import JsonValue
from ethlib.errors import EnrError
from ethlib.networking import enr
from ethlib.serialization import rlp
from json_values import as_bool, as_int, as_list, as_object, as_optional_str, as_str, load
from raising import raises
from rlp_items import as_bytes

FILES = Path(__file__).resolve().parents[4] / "tests" / "networking" / "enr"
CASES = [as_object(case) for case in as_list(load(FILES / "cases.json"))]
REFUSED = [case for case in CASES if not as_bool(case, "decodes")]
DECODED = [case for case in CASES if as_bool(case, "decodes")]

# EthLib's message for each reason that the decoder refuses a record, from the Lean exports.
DECODE_ERRORS = {
    "unsorted_keys": "the keys are not sorted: 0x6964 follows 0x6970",
    "repeated_key": "the key 0x6970 is repeated",
    "missing_value": "the last key has no value",
    "too_large": "record has 301 bytes, more than 300",
    "invalid_seq": "sequence number is not an RLP scalar below 2^64",
    "not_canonical_rlp": "record is not one RLP item",
    "trailing_bytes": "record is not one RLP item",
    "missing_id": "record has no id",
}
# The reasons that a record which decodes fails the v4 check.
VERIFY_REASONS = {"signature_length", "signature", "public_key", "unknown_scheme"}
# EthLib's message for each reason that a record which decodes has no node ID.
NODE_ID_ERRORS = {
    "public_key": "secp256k1 value is not a valid compressed public key",
    "unknown_scheme": "identity scheme 0x7635 is not v4",
}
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
        ip=_hex(as_str(value, "ip")),
        tcp=None if tcp is None else as_int(tcp),
        udp=None if udp is None else as_int(udp),
        quic=None,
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
    """The file holds 26 records: 9 that do not decode and 17 that do."""
    assert (len(REFUSED), len(DECODED)) == (9, 17)
    assert {as_str(case, "reason") for case in REFUSED} == DECODE_ERRORS.keys()


@pytest.mark.parametrize("case", CASES, ids=_ids(CASES))
def test_schema(case: dict[str, JsonValue]) -> None:
    """A check after a refusal is null, and a case without a reason passes every check."""
    later = [case[field] for field in ("seq", "verifies", "node_id", "endpoints")]
    if not as_bool(case, "decodes"):
        assert later == [None, None, None, None]
    passes = as_bool(case, "decodes") and case["verifies"] is True and None not in later
    assert (case["reason"] is None) is passes
    assert as_str(case, "basis") in {"eip", "reading"}


@pytest.mark.parametrize("case", REFUSED, ids=_ids(REFUSED))
def test_decoder_refuses(case: dict[str, JsonValue]) -> None:
    """The decoder refuses the record, with EthLib's message for it."""
    with raises(EnrError, DECODE_ERRORS[as_str(case, "reason")]):
        enr.seq(_record(case))


@pytest.mark.parametrize("case", REFUSED, ids=_ids(REFUSED))
def test_verify_refuses_what_does_not_decode(case: dict[str, JsonValue]) -> None:
    """The v4 check decodes first, so it raises on bytes that are no record."""
    with raises(EnrError, DECODE_ERRORS[as_str(case, "reason")]):
        enr.verify_v4(_record(case))


@pytest.mark.parametrize("case", DECODED, ids=_ids(DECODED))
def test_seq(case: dict[str, JsonValue]) -> None:
    """The decoder reads the sequence number of the case."""
    assert enr.seq(_record(case)) == as_int(case, "seq")


@pytest.mark.parametrize("case", DECODED, ids=_ids(DECODED))
def test_verify_v4(case: dict[str, JsonValue]) -> None:
    """The v4 check gives the verdict of the case, and a refusal has a reason of the check."""
    verifies = as_bool(case, "verifies")
    assert enr.verify_v4(_record(case)) is verifies
    if not verifies:
        reason = as_str(case, "reason")
        assert reason in VERIFY_REASONS
        # The signature is the first item of the record, and only a length fault is not 64 bytes.
        signature = as_bytes(rlp.decode(_record(case)), 0)
        assert (len(signature) != 64) is (reason == "signature_length")


@pytest.mark.parametrize("case", DECODED, ids=_ids(DECODED))
def test_node_id(case: dict[str, JsonValue]) -> None:
    """The node ID is the case's, and a record of another scheme or without a key has none."""
    expected = as_optional_str(case, "node_id")
    if expected is None:
        with raises(EnrError, NODE_ID_ERRORS[as_str(case, "reason")]):
            enr.node_id(_record(case))
    else:
        assert enr.node_id(_record(case)) == _hex(expected)


@pytest.mark.parametrize("case", DECODED, ids=_ids(DECODED))
def test_endpoints(case: dict[str, JsonValue]) -> None:
    """The endpoints are the case's, and a port above 16 bits refuses them."""
    expected = case["endpoints"]
    if expected is None:
        assert as_str(case, "reason") == "port"
        with raises(EnrError, PORT_ERROR):
            enr.endpoints(_record(case))
    else:
        ip4, ip6 = as_object(expected)["ip4"], as_object(expected)["ip6"]
        assert enr.endpoints(_record(case)) == (_endpoint(ip4), _endpoint(ip6))
