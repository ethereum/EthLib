"""The transaction exchange of the eth capability."""

from pathlib import Path

import pytest

from ethlib.cryptography import keccak
from ethlib.execution import transactions
from ethlib.execution.network import (
    GET_POOLED_TRANSACTIONS,
    NEW_POOLED_TRANSACTION_HASHES,
    POOLED_TRANSACTIONS,
    TRANSACTIONS,
    EthWireError,
    check_pooled,
    decode_message,
    wire_hash,
)
from ethlib.serialization import rlp
from json_values import as_object, as_str, load
from raising import raises

# The hashes come from the TransactionTests of ethereum/tests at the pin in tests/sources.toml.
# The messages are RLP built here, from execution/eth.md, EIP-2976, EIP-5793 and EIP-8070.

FIXTURES = Path(__file__).resolve().parents[4] / "tests/execution/ethereum_tests/TransactionTests"


def _hashed_transactions() -> list[tuple[str, bytes, bytes]]:
    """Each fixture with a hash at some fork: its name, its bytes and its hash."""
    cases: list[tuple[str, bytes, bytes]] = []
    for path in sorted(FIXTURES.rglob("*.json")):
        for name, case in as_object(load(path)).items():
            results = as_object(case, "result").values()
            hashes = {as_str(r, "hash") for r in results if "hash" in as_object(r)}
            if len(hashes) == 1:
                tx = bytes.fromhex(as_str(case, "txbytes")[2:])
                cases.append((name, tx, bytes.fromhex(hashes.pop()[2:])))
    return cases


HASHED = _hashed_transactions()


def _item(tx: bytes) -> bytes:
    """The RLP item of a transaction on the wire: a legacy list as is, a typed one as bytes."""
    return tx if tx[0] >= 0xC0 else rlp.encode(tx)


def test_fixtures_found() -> None:
    assert len(HASHED) >= 50
    assert any(tx[0] < 0xC0 for _, tx, _ in HASHED)


@pytest.mark.parametrize("name, tx, tx_hash", HASHED, ids=[c[0] for c in HASHED])
def test_wire_hash(name: str, tx: bytes, tx_hash: bytes) -> None:
    assert wire_hash("hegota", _item(tx)) == tx_hash


def _p(n: int) -> bytes:
    return n.to_bytes((n.bit_length() + 7) // 8, "big")


def test_blob_network_form_hash() -> None:
    # EIP-4844 "Networking": the network form hashes as the transaction without its blobs.
    body = [
        _p(1),
        b"",
        _p(1),
        _p(10),
        _p(21000),
        b"\x11" * 20,
        b"",
        b"",
        [],
        _p(1),
        [b"\x01" + bytes(31)],
        b"",
        _p(1),
        _p(1),
    ]
    canonical = b"\x03" + rlp.encode(body)
    # The network form of Fusaka, with blobs elided as eth/72 sends them.
    network = b"\x03" + rlp.encode([body, _p(1), [], [bytes(48)], [bytes(48)] * 128])
    assert wire_hash("hegota", rlp.encode(canonical)) == keccak.keccak256(canonical)
    assert wire_hash("hegota", rlp.encode(network)) == keccak.keccak256(canonical)


def test_frame_network_form_hash() -> None:
    # EIP-8141 "Networking": a frame transaction with blobs takes the network form of EIP-7594.
    # It is announced by its transaction hash, computed from the transaction in either form.
    body = [_p(1), [], b"", b"\x11" * 20, [], [_p(10), _p(1)], [b"\x01" + bytes(31)]]
    canonical = b"\x06" + rlp.encode(body)
    network = b"\x06" + rlp.encode([body, _p(1), [], [bytes(48)], [bytes(48)] * 128])
    tx_hash = transactions.tx_hash("hegota", canonical)
    assert tx_hash != keccak.keccak256(canonical)
    assert wire_hash("hegota", rlp.encode(canonical)) == tx_hash
    assert wire_hash("hegota", rlp.encode(network)) == tx_hash
    # Before Hegotá, the type 6 is no transaction type, so the bytes give the hash.
    assert wire_hash("glamsterdam", rlp.encode(canonical)) == keccak.keccak256(canonical)


def test_assert_frame_hash() -> None:
    # EIP-7906: an ASSERT frame decodes from the provisional fork, as in the envelope.
    # Before that fork, the payload holds no frame transaction, so the bytes give the hash.
    assert_frame = [_p(4), b"", b"", [_p(100_000), b""], b"", b""]
    body = [_p(1), [], b"", b"\x11" * 20, [assert_frame], [_p(10), _p(1)], []]
    canonical = b"\x06" + rlp.encode(body)
    tx_hash = transactions.tx_hash("provisional", canonical)
    assert tx_hash != keccak.keccak256(canonical)
    assert wire_hash("hegota", rlp.encode(canonical)) == keccak.keccak256(canonical)
    assert wire_hash("provisional", rlp.encode(canonical)) == tx_hash


TXS = [_item(tx) for _, tx, _ in HASHED[:3]]
HASHES = [h for _, _, h in HASHED[:3]]


def _raw(items: list[bytes]) -> list[rlp.Item]:
    return [rlp.decode(item) for item in items]


@pytest.mark.parametrize("version", [68, 69, 70, 71, 72])
@pytest.mark.parametrize(
    "message_id, data",
    [
        (TRANSACTIONS, rlp.encode(_raw(TXS))),
        (GET_POOLED_TRANSACTIONS, rlp.encode([_p(9), HASHES])),
        (POOLED_TRANSACTIONS, rlp.encode([_p(9), _raw(TXS)])),
    ],
)
def test_round_trip(version: int, message_id: int, data: bytes) -> None:
    assert decode_message(version, message_id, data) == data


def _announcement(types: bytes, sizes: list[int], hashes: list[bytes], cells=None) -> bytes:
    fields = [types, [_p(s) for s in sizes], hashes]
    if cells is not None:
        fields.append(cells)
    return rlp.encode(fields)


@pytest.mark.parametrize("version", [68, 69, 70, 71])
def test_announcement_eth68(version: int) -> None:
    data = _announcement(b"\x00\x02\x03", [100, 120, 300], HASHES)
    assert decode_message(version, NEW_POOLED_TRANSACTION_HASHES, data) == data
    # The form of eth/72 has four fields.
    with raises(EthWireError, "message data is not RLP of the expected shape") as info:
        decode_message(
            version,
            NEW_POOLED_TRANSACTION_HASHES,
            _announcement(b"\x00\x02\x03", [100, 120, 300], HASHES, b""),
        )
    assert info.value.code == 2


# EIP-8070: the mask is 16 bytes, also when no blob transaction is announced.
@pytest.mark.parametrize("cells", [b"\x00" * 16, b"\xff" * 16])
def test_announcement_eth72(cells: bytes) -> None:
    data = _announcement(b"\x00\x02\x03", [100, 120, 300], HASHES, cells)
    assert decode_message(72, NEW_POOLED_TRANSACTION_HASHES, data) == data


def test_announcement_eth72_no_blob() -> None:
    """With no blob transaction announced, the mask is 16 bytes, and an empty one is refused."""
    data = _announcement(b"\x00\x02", [100, 120], HASHES[:2], b"\x00" * 16)
    assert decode_message(72, NEW_POOLED_TRANSACTION_HASHES, data) == data
    empty = _announcement(b"\x00\x02", [100, 120], HASHES[:2], b"")
    with raises(EthWireError, "message data is not RLP of the expected shape") as info:
        decode_message(72, NEW_POOLED_TRANSACTION_HASHES, empty)
    assert info.value.code == 2


@pytest.mark.parametrize(
    "version, data, code, message",
    [
        # Two types for three hashes.
        (
            68,
            _announcement(b"\x00\x02", [100, 120, 300], HASHES),
            3,
            "announcement has 2 types and 3 sizes for 3 hashes",
        ),
        # Two sizes for three hashes.
        (
            69,
            _announcement(b"\x00\x02\x03", [100, 120], HASHES),
            3,
            "announcement has 3 types and 2 sizes for 3 hashes",
        ),
        (
            72,
            _announcement(b"\x00\x02\x03", [100, 120], HASHES, b"\x00" * 16),
            3,
            "announcement has 3 types and 2 sizes for 3 hashes",
        ),
        # An empty mask, which EIP-8070 no longer allows.
        (
            72,
            _announcement(b"\x00\x02\x03", [100, 120, 300], HASHES, b""),
            2,
            "message data is not RLP of the expected shape",
        ),
        # Cells of 15 bytes.
        (
            72,
            _announcement(b"\x00\x02\x03", [100, 120, 300], HASHES, b"\xff" * 15),
            2,
            "message data is not RLP of the expected shape",
        ),
        # eth/72 reads four fields.
        (
            72,
            _announcement(b"\x00\x02\x03", [100, 120, 300], HASHES),
            2,
            "message data is not RLP of the expected shape",
        ),
    ],
)
def test_announcement_refused(version: int, data: bytes, code: int, message: str) -> None:
    with raises(EthWireError, message) as info:
        decode_message(version, NEW_POOLED_TRANSACTION_HASHES, data)
    assert info.value.code == code


def _get(hashes: list[bytes], request_id: int = 9) -> bytes:
    return rlp.encode([_p(request_id), hashes])


def _pooled(items: list[bytes], request_id: int = 9) -> bytes:
    return rlp.encode([_p(request_id), _raw(items)])


@pytest.mark.parametrize(
    "response",
    [
        _pooled(TXS),
        # The peer may leave transactions out, but keeps the order.
        _pooled([TXS[0], TXS[2]]),
        _pooled([]),
    ],
)
def test_pooled_answer(response: bytes) -> None:
    check_pooled(69, "hegota", _get(HASHES), response)


@pytest.mark.parametrize(
    "response, code, message",
    [
        # Out of order.
        (
            _pooled([TXS[1], TXS[0]]),
            302,
            "transactions are not requested ones in the order of the request",
        ),
        # A transaction that was not requested.
        (
            _pooled([_item(HASHED[3][1])]),
            302,
            "transactions are not requested ones in the order of the request",
        ),
        # Another request ID.
        (
            _pooled(TXS, request_id=10),
            303,
            "response is not PooledTransactions with the request ID of the request",
        ),
    ],
)
def test_pooled_refused(response: bytes, code: int, message: str) -> None:
    with raises(EthWireError, message) as info:
        check_pooled(69, "hegota", _get(HASHES), response)
    assert info.value.code == code


def test_pooled_frame_by_fork() -> None:
    # The wire hash of a frame transaction changes at Hegotá, so the check reads the fork.
    # A frame transaction with no frames decodes at Hegotá, so its hash there is the frame hash.
    body = [_p(1), [], b"", b"\x11" * 20, [], [_p(10), _p(1)], []]
    canonical = b"\x06" + rlp.encode(body)
    request = _get([transactions.tx_hash("hegota", canonical)])
    response = _pooled([rlp.encode(canonical)])
    check_pooled(69, "hegota", request, response)
    message = "transactions are not requested ones in the order of the request"
    with raises(EthWireError, message) as info:
        check_pooled(69, "glamsterdam", request, response)
    assert info.value.code == 302


@pytest.mark.parametrize(
    "fork, message",
    [("nope", "no fork named nope"), ("pq", "fork pq not yet specified")],
)
def test_fork_not_specified(fork: str, message: str) -> None:
    with raises(EthWireError, message) as info:
        wire_hash(fork, rlp.encode(b"\x02"))
    assert info.value.code == 0
    with raises(EthWireError, message) as info:
        check_pooled(69, fork, _get(HASHES), _pooled(TXS))
    assert info.value.code == 0


def test_fork_that_is_not_a_string_is_refused() -> None:
    with raises(TypeError, "fork must be str"):
        # A wrong type on purpose: the test asserts the runtime rejection.
        wire_hash(b"hegota", rlp.encode(b"\x02"))  # ty: ignore[invalid-argument-type]
    with raises(TypeError, "fork must be str"):
        # A wrong type on purpose: the test asserts the runtime rejection.
        check_pooled(69, b"hegota", _get(HASHES), _pooled(TXS))  # ty: ignore[invalid-argument-type]
