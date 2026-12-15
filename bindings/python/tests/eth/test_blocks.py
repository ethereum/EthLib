"""The block exchange of the eth capability, against hand-built messages."""

import pytest

from ethlib.cryptography import keccak
from ethlib.execution.network import (
    BLOCK_BODIES,
    BLOCK_HEADERS,
    GET_BLOCK_BODIES,
    GET_BLOCK_HEADERS,
    NEW_BLOCK,
    NEW_BLOCK_HASHES,
    EthWireError,
    check_headers,
    decode_message,
)
from ethlib.serialization import rlp
from raising import raises

# The forms come from execution/eth.md of ethereum/devp2p at the pin.
# The sections are "Protocol Messages" and "Block Encoding and Validity".
# The request ID comes from EIP-2481.
# No official vectors exist, so each message and each header is RLP built here.


def _p(n: int) -> bytes:
    return n.to_bytes((n.bit_length() + 7) // 8, "big")


def _header(parent: bytes, number: int) -> list[rlp.Item]:
    # The fifteen fields of a Frontier header, with the parent hash first and the number ninth.
    return [
        parent,
        bytes(32),
        bytes(20),
        bytes(32),
        bytes(32),
        bytes(32),
        bytes(256),
        _p(131072),
        _p(number),
        _p(5000),
        b"",
        _p(number),
        b"",
        bytes(32),
        bytes(8),
    ]


def _hash(header: rlp.Item) -> bytes:
    return keccak.keccak256(rlp.encode(header))


def _chain(first: int, count: int) -> list[rlp.Item]:
    headers = [_header(b"\x11" * 32, first)]
    for number in range(first + 1, first + count):
        headers.append(_header(_hash(headers[-1]), number))
    return headers


CHAIN = _chain(100, 10)
REQUEST_ID = 7


def _get_headers(start, limit: int, skip: int, reverse: int, request_id: int = REQUEST_ID) -> bytes:
    start_item = start if isinstance(start, bytes) else _p(start)
    return rlp.encode([_p(request_id), [start_item, _p(limit), _p(skip), _p(reverse)]])


def _headers(headers: list[rlp.Item], request_id: int = REQUEST_ID) -> bytes:
    return rlp.encode([_p(request_id), headers])


@pytest.mark.parametrize(
    "message_id, data",
    [
        (NEW_BLOCK_HASHES, rlp.encode([[_hash(CHAIN[0]), _p(100)], [_hash(CHAIN[1]), _p(101)]])),
        (GET_BLOCK_HEADERS, _get_headers(100, 3, 0, 0)),
        (GET_BLOCK_HEADERS, _get_headers(_hash(CHAIN[2]), 3, 1, 1)),
        (BLOCK_HEADERS, _headers(CHAIN[:3])),
        (GET_BLOCK_BODIES, rlp.encode([_p(REQUEST_ID), [_hash(h) for h in CHAIN[:2]]])),
        (BLOCK_BODIES, rlp.encode([_p(REQUEST_ID), [[[], []], [[], []]]])),
        (NEW_BLOCK, rlp.encode([[CHAIN[0], [], []], _p(17_179_869_184)])),
    ],
)
@pytest.mark.parametrize("version", [68, 69, 70, 71, 72])
def test_round_trip(version: int, message_id: int, data: bytes) -> None:
    assert decode_message(version, message_id, data) == data


@pytest.mark.parametrize(
    "message_id, data",
    [
        # A start block of 31 bytes: neither a hash nor a scalar below 2^64.
        (GET_BLOCK_HEADERS, _get_headers(bytes(range(1, 32)), 3, 0, 0)),
        # reverse is a flag, 0 or 1.
        (GET_BLOCK_HEADERS, _get_headers(100, 3, 0, 2)),
        # A request ID of 2^64 does not fit 64 bits.
        (GET_BLOCK_HEADERS, _get_headers(100, 3, 0, 0, request_id=2**64)),
        # No request ID.
        (GET_BLOCK_BODIES, rlp.encode([[_hash(CHAIN[0])]])),
        # An announcement with three fields.
        (NEW_BLOCK_HASHES, rlp.encode([[_hash(CHAIN[0]), _p(100), b""]])),
    ],
)
def test_malformed(message_id: int, data: bytes) -> None:
    with raises(EthWireError, "message data is not RLP of the expected shape") as info:
        decode_message(69, message_id, data)
    assert info.value.code == 2


@pytest.mark.parametrize(
    "request_, response",
    [
        # Three headers from block 100, rising.
        (_get_headers(100, 3, 0, 0), _headers(CHAIN[:3])),
        # Fewer headers than the limit.
        (_get_headers(100, 5, 0, 0), _headers(CHAIN[:2])),
        # Falling from the hash of block 105.
        (_get_headers(_hash(CHAIN[5]), 3, 0, 1), _headers([CHAIN[5], CHAIN[4], CHAIN[3]])),
        # Every third block: skip 2.
        (_get_headers(100, 4, 2, 0), _headers([CHAIN[0], CHAIN[3], CHAIN[6], CHAIN[9]])),
        # Every second block, falling from block 2 onto block 0.
        (_get_headers(2, 3, 1, 1), _headers([_header(bytes(32), 2), _header(bytes(32), 0)])),
        # No header at all.
        (_get_headers(100, 3, 0, 0), _headers([])),
    ],
)
def test_headers_answer(request_: bytes, response: bytes) -> None:
    check_headers(69, request_, response)


@pytest.mark.parametrize(
    "request_, response, code, message",
    [
        # More headers than the limit.
        (
            _get_headers(100, 2, 0, 0),
            _headers(CHAIN[:3]),
            201,
            "answer holds 3 headers, more than the limit 2",
        ),
        # The first header is not the start block.
        (
            _get_headers(101, 3, 0, 0),
            _headers(CHAIN[:3]),
            203,
            "first header is not the start block",
        ),
        (
            _get_headers(_hash(CHAIN[1]), 3, 0, 0),
            _headers(CHAIN[:3]),
            203,
            "first header is not the start block",
        ),
        # A gap of one block where none was asked.
        (
            _get_headers(100, 3, 0, 0),
            _headers([CHAIN[0], CHAIN[2]]),
            204,
            "header has number 102, not 101",
        ),
        # Rising where falling was asked.
        (
            _get_headers(100, 3, 0, 1),
            _headers(CHAIN[:2]),
            204,
            "header has number 101, not 99",
        ),
        # A falling answer from block 1 that goes on past block 0, where it ends.
        (
            _get_headers(1, 3, 0, 1),
            _headers([*reversed(_chain(0, 2)), _header(bytes(32), 0)]),
            207,
            "header 0 follows header 0, where a falling answer ends",
        ),
        # Every second block, falling from block 3: block 1 is the last, as nothing lies 2 below it.
        (
            _get_headers(3, 3, 1, 1),
            _headers([_header(bytes(32), 3), _header(bytes(32), 1), _header(bytes(32), 0)]),
            207,
            "header 0 follows header 1, where a falling answer ends",
        ),
        # The right numbers, but block 101 does not have block 100 as its parent.
        (
            _get_headers(100, 2, 0, 0),
            _headers([CHAIN[0], _header(bytes(32), 101)]),
            205,
            "header 101 does not chain to the header before it",
        ),
        # Another request ID.
        (
            _get_headers(100, 3, 0, 0),
            _headers(CHAIN[:3], request_id=8),
            206,
            "response is not BlockHeaders with the request ID of the request",
        ),
    ],
)
def test_headers_refused(request_: bytes, response: bytes, code: int, message: str) -> None:
    with raises(EthWireError, message) as info:
        check_headers(69, request_, response)
    assert info.value.code == code
