"""The pending request, payload hashes and full sidecars of an eth/69 reply."""

import hashlib

import pytest

from ethlib.cryptography import keccak, kzg
from ethlib.execution import network, transactions
from ethlib.execution.network import EthWireError
from ethlib.networking import forkid
from ethlib.serialization import rlp
from frame_transactions import int_bytes
from raising import raises

from .test_frame_hashes import _bytes, _fields

# ethereum/devp2p, execution/eth.md, PooledTransactions (0x0a).
# Commit: 9a2eb4d5b9f652063eb28e55753fb877a311e07d
# EIP-8141, Networking and Test Cases, at the frame hash pin in tests/sources.toml.
# The archive tests-hegota-devnet@v1.0.0 covers blob submission and retrieval.
# Here the node has a pending request and gets the actual reply from its peer.
GENESIS = bytes(32)
SCHEDULE = forkid.fork_schedule(
    GENESIS, 0, [("frontier", forkid.BLOCK, 0), ("hegota", forkid.TIME, 100)]
)
FORK_HASH, NEXT = forkid.fork_id(SCHEDULE, 1, 200)
STATUS = rlp.encode([b"E", b"\x01", GENESIS, [FORK_HASH, int_bytes(NEXT)], b"", b"\x01", GENESIS])
Event = tuple[bool, int, bytes]
ACTIVE = [(True, network.STATUS, STATUS), (False, network.STATUS, STATUS)]
PLAIN = _bytes("no-proofs")
PLAIN_HASH = _bytes("no-proofs", "payloadHash")
PAYLOAD = _bytes("mixed")
HASH = _bytes("mixed", "payloadHash")
ORDER = "transactions are not requested ones in the order of the request"

# EIP-7594, Networking. The mixed vector commits to the zero blob.
# Its commitment and all 128 cell proofs are the point at infinity.
ZERO = bytes(32 * kzg.FIELD_ELEMENTS_PER_BLOB)
INFINITY = b"\xc0" + bytes(47)
PROOFS = [INFINITY] * 128
# A different, well-formed point for the wrong commitment and the wrong final proof.
OTHER = kzg.blob_to_kzg_commitment(bytes(31) + b"\x01" + ZERO[32:])


def _wrapper(
    raw: bytes = PAYLOAD,
    *,
    proofs: list[bytes] = PROOFS,
    commitment: bytes = INFINITY,
    version: int = 1,
) -> bytes:
    return b"\x06" + rlp.encode([_fields(raw), int_bytes(version), [ZERO], [commitment], proofs])


def _request(*hashes: bytes) -> Event:
    return True, network.GET_POOLED_TRANSACTIONS, rlp.encode([b"\x07", list(hashes)])


def _reply(*items: bytes) -> bytes:
    return rlp.encode([b"\x07", list(items)])


def _deliver(events: list[Event], response: bytes) -> list[bytes]:
    return network.check_pooled_delivery(69, SCHEDULE, 1, 200, events, response)


def test_delivery_keeps_the_order_and_allows_omissions() -> None:
    events = [*ACTIVE, _request(bytes(32), PLAIN_HASH, bytes(32), HASH, bytes(32))]
    assert _deliver(events, _reply()) == []
    assert _deliver(events, _reply(PLAIN, _wrapper())) == [PLAIN_HASH, HASH]
    for response in (_reply(_wrapper(), PLAIN), _reply(PLAIN, PLAIN)):
        with raises(EthWireError, ORDER) as info:
            _deliver(events, response)
        assert info.value.code == 302


def test_only_the_requested_proof_bytes_count() -> None:
    other = _bytes("replace-sighash-proof")
    identifier = _bytes("mixed", "txHash")
    assert transactions.tx_hash("hegota", other) == identifier != HASH
    with raises(EthWireError, ORDER):
        _deliver([*ACTIVE, _request(HASH)], _reply(_wrapper(other)))
    with raises(EthWireError, ORDER):
        _deliver([*ACTIVE, _request(identifier)], _reply(_wrapper()))


def _versioned(commitment: bytes) -> bytes:
    return b"\x01" + hashlib.sha256(commitment).digest()[1:]


@pytest.mark.parametrize(
    "change, reason",
    [
        ("short", "1 versioned hashes, 1 blobs, 1 commitments and 127 proofs do not match"),
        (
            "commitment",
            f"commitment 0 hashes to 0x{_versioned(OTHER).hex()}, "
            f"not to 0x{_versioned(INFINITY).hex()}",
        ),
        ("proof", "the proofs do not verify"),
    ],
)
def test_bad_sidecar_does_not_reject_the_payload(change: str, reason: str) -> None:
    bad = {
        "short": _wrapper(proofs=PROOFS[:-1]),
        "commitment": _wrapper(commitment=OTHER),
        "proof": _wrapper(proofs=[*PROOFS[:-1], OTHER]),
    }[change]
    request = _request(PLAIN_HASH, HASH)
    events = [*ACTIVE, request]
    reply = _reply(PLAIN, bad)
    assert network.wire_hash("hegota", rlp.encode(bad)) == HASH
    network.check_pooled(69, "hegota", request[2], reply)
    received = [*events, (False, network.POOLED_TRANSACTIONS, reply)]
    assert network.session(69, SCHEDULE, 1, 200, received)[-1] == ("accept", 0)
    with raises(EthWireError, "sidecar: " + reason) as info:
        _deliver(events, reply)
    assert info.value.code == 308
    assert transactions.check("hegota", 1, PAYLOAD).sender == b"\x11" * 20
    assert _deliver(events, _reply(_wrapper())) == [HASH]


def test_required_form_and_version() -> None:
    events = [*ACTIVE, _request(HASH)]
    missing = "a frame transaction with 1 versioned hashes comes without its network form"
    with raises(EthWireError, "pooled form: " + missing) as info:
        _deliver(events, _reply(PAYLOAD))
    assert info.value.code == 306
    with raises(EthWireError, "pooled form: wrapper version 2 is not 1"):
        _deliver(events, _reply(_wrapper(version=2)))
    with raises(EthWireError, "invalid blob count 0 for pooled delivery"):
        _deliver([*ACTIVE, _request(PLAIN_HASH)], _reply(_wrapper(PLAIN)))
    fields = _fields(PAYLOAD)
    fields[-1] = [_versioned(INFINITY)] * 7
    raw = b"\x06" + rlp.encode(fields)
    with raises(EthWireError, "invalid blob count 7 for pooled delivery") as info:
        _deliver([*ACTIVE, _request(keccak.keccak256(raw))], _reply(_wrapper(raw)))
    assert info.value.code == 307


def test_first_pending_request_of_the_right_kind_and_id() -> None:
    request = _request(PLAIN_HASH)
    receipts = (True, network.GET_RECEIPTS, request[2])
    events = [*ACTIVE, receipts, request, _request(HASH)]
    with raises(EthWireError, ORDER):
        _deliver(events, _reply(_wrapper()))
    assert _deliver(events, _reply(PLAIN)) == [PLAIN_HASH]
    first = (False, network.POOLED_TRANSACTIONS, _reply(PLAIN))
    assert _deliver([*events, first], _reply(_wrapper())) == [HASH]
    wrong_id = (True, network.GET_POOLED_TRANSACTIONS, rlp.encode([b"\x08", [PLAIN_HASH]]))
    for prior in ([receipts], [wrong_id], [request, first]):
        with raises(EthWireError, "response with request ID 7 answers no pending request") as info:
            _deliver([*ACTIVE, *prior], _reply(PLAIN))
        assert info.value.code == 703


def test_version_and_status() -> None:
    with raises(EthWireError, "pooled delivery requires eth/69") as info:
        network.check_pooled_delivery(72, SCHEDULE, 1, 200, [], _reply())
    assert info.value.code == 304
    with raises(EthWireError, "message ID 10 came before the peer's Status") as info:
        _deliver([], _reply())
    assert info.value.code == 701


def test_decode_the_entire_reply_and_each_transaction() -> None:
    with raises(EthWireError, "message data is not RLP of the expected shape") as info:
        _deliver([*ACTIVE, _request(PLAIN_HASH)], _reply(PLAIN) + b"\x00")
    assert info.value.code == 2
    with raises(EthWireError, "a transaction is an empty byte string") as info:
        _deliver([*ACTIVE, _request(keccak.keccak256(b""))], _reply(b""))
    assert info.value.code == 305
