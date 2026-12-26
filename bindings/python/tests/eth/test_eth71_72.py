"""The access list messages of eth/71 and the cell messages of eth/72."""

import pytest

from ethlib.execution.network import (
    BLOCK_ACCESS_LISTS,
    CELLS,
    GET_BLOCK_ACCESS_LISTS,
    GET_CELLS,
    EthWireError,
    access_lists_answer,
    check_cells,
    decode_message,
)
from ethlib.serialization import rlp
from raising import raises

from .test_snap import BALS, _bal

# The forms come from execution/eth.md of ethereum/devp2p at the pin.
# The access lists and their hashes come from tests/execution/blocks/block_access_lists.json.
# No official vectors exist for the messages, so each one is RLP built here.


def _p(n: int) -> bytes:
    return n.to_bytes((n.bit_length() + 7) // 8, "big")


H = [bytes([i]) * 32 for i in range(1, 4)]
MASK = b"\xff" + bytes(15)
CELL = bytes(2048)

ACCESS_LISTS = [
    (GET_BLOCK_ACCESS_LISTS, rlp.encode([_p(3), H])),
    (BLOCK_ACCESS_LISTS, rlp.encode([_p(3), [rlp.decode(bytes.fromhex(BALS[0]["bal"])), b""]])),
]
CELL_MESSAGES = [
    (GET_CELLS, rlp.encode([_p(3), H[:2], MASK])),
    (CELLS, rlp.encode([_p(3), H[:1], [[CELL] * 8], MASK])),
]


@pytest.mark.parametrize("version", [71, 72])
@pytest.mark.parametrize("message_id, data", ACCESS_LISTS)
def test_access_list_messages(version: int, message_id: int, data: bytes) -> None:
    assert decode_message(version, message_id, data) == data


@pytest.mark.parametrize("message_id, data", CELL_MESSAGES)
def test_cell_messages(message_id: int, data: bytes) -> None:
    assert decode_message(72, message_id, data) == data


@pytest.mark.parametrize(
    "version, message_id, data",
    [(v, m, d) for v in (68, 69, 70) for m, d in ACCESS_LISTS]
    + [(v, m, d) for v in (68, 69, 70, 71) for m, d in CELL_MESSAGES],
)
def test_ids_of_later_versions(version: int, message_id: int, data: bytes) -> None:
    message = f"message ID {message_id} is not used by this eth version, or not read by EthLib yet"
    with raises(EthWireError, message) as info:
        decode_message(version, message_id, data)
    assert info.value.code == 1


def test_check_cells() -> None:
    """A node can omit a transaction and clear an index for every returned blob."""
    request = CELL_MESSAGES[0][1]
    check_cells(72, request, CELL_MESSAGES[1][1], [1])
    # Only the second transaction remains, with two blobs and two requested indices.
    response = rlp.encode([_p(3), H[1:2], [[CELL] * 4], b"\x05" + bytes(15)])
    check_cells(72, request, response, (2,))
    check_cells(72, request, rlp.encode([_p(3), [], [], bytes(16)]), [])
    # The last byte of the bitmap marks indices too.
    last = bytes(15) + b"\x80"
    request = rlp.encode([_p(3), H[:1], last])
    check_cells(72, request, rlp.encode([_p(3), H[:1], [[CELL]], last]), [1])


@pytest.mark.parametrize(
    "hashes, groups, mask, counts, code, message",
    [
        (
            H[:1],
            [[]],
            bytes(1) + MASK[:15],
            [1],
            401,
            "cells bitmap marks an index that the request does not",
        ),
        (
            H[:1],
            [[CELL]],
            bytes(15) + b"\x80",
            [1],
            401,
            "cells bitmap marks an index that the request does not",
        ),
        (
            H[2:],
            [[]],
            bytes(16),
            [1],
            402,
            "transactions are not requested ones in the order of the request",
        ),
        # eth.md fixes no order; EthLib asks the order of the request.
        (
            H[1::-1],
            [[], []],
            bytes(16),
            [1, 1],
            402,
            "transactions are not requested ones in the order of the request",
        ),
        (H[:1], [], MASK, [1], 403, "response has 0 groups of cells for 1 transactions"),
        (
            H[:1],
            [[CELL] * 8, []],
            MASK,
            [1],
            403,
            "response has 2 groups of cells for 1 transactions",
        ),
        (H[:1], [[CELL]], MASK, [1], 404, "group 0 has 1 cells, not 8"),
        (H[:1], [[CELL] * 9], MASK, [1], 404, "group 0 has 9 cells, not 8"),
        (H[:2], [[CELL] * 8, [CELL] * 7], MASK, [1, 1], 404, "group 1 has 7 cells, not 8"),
        (H[:1], [[CELL[:7]] * 8], MASK, [1], 405, "a cell has 7 bytes, not 2048"),
        (
            H[:1],
            [[CELL] * 3 + [CELL + b"\x00"] + [CELL] * 4],
            MASK,
            [1],
            405,
            "a cell has 2049 bytes, not 2048",
        ),
        (H[:1], [[CELL] * 8], MASK, [1, 1], 407, "2 blob counts given for 1 transactions"),
        (H[:1], [[CELL] * 8], MASK, [], 407, "0 blob counts given for 1 transactions"),
    ],
)
def test_cell_answer_errors(
    hashes: list[bytes],
    groups: list[list[bytes]],
    mask: bytes,
    counts: list[int],
    code: int,
    message: str,
) -> None:
    response = rlp.encode([_p(3), hashes, groups, mask])
    with raises(EthWireError, message) as info:
        check_cells(72, CELL_MESSAGES[0][1], response, counts)
    assert info.value.code == code


def test_cell_answer_id() -> None:
    response = rlp.encode([_p(4), [], [], bytes(16)])
    with raises(EthWireError, "response is not Cells with the request ID of the request") as info:
        check_cells(72, CELL_MESSAGES[0][1], response, [])
    assert info.value.code == 406


def test_check_cells_reads_both_messages() -> None:
    request, response = CELL_MESSAGES[0][1], CELL_MESSAGES[1][1]
    message = "message ID 20 is not used by this eth version, or not read by EthLib yet"
    with raises(EthWireError, message) as info:
        check_cells(71, request, response, [1])
    assert info.value.code == 1
    with raises(EthWireError, "eth/73 is not a version that EthLib specifies") as info:
        check_cells(73, request, response, [1])
    assert info.value.code == 0
    for request_data, response_data in ((b"", response), (request, b"")):
        with raises(EthWireError, "message data is not RLP of the expected shape") as info:
            check_cells(72, request_data, response_data, [1])
        assert info.value.code == 2


def test_cell_mask_of_15_bytes() -> None:
    with raises(EthWireError, "message data is not RLP of the expected shape") as info:
        decode_message(72, GET_CELLS, rlp.encode([_p(3), H, MASK[:15]]))
    assert info.value.code == 2


@pytest.mark.parametrize(
    "lists, request_id, accepted",
    [
        ([_bal(c) for c in BALS], 3, True),
        ([_bal(BALS[0]), b"", _bal(BALS[2])], 3, True),
        # The peer may stop at its soft limit, so a response cut at the tail is accepted.
        ([_bal(BALS[0]), b""], 3, True),
        ([_bal(BALS[0])], 3, True),
        ([], 3, True),
        # A list in the wrong position.
        ([_bal(BALS[1])], 3, False),
        # More lists than requested blocks.
        ([_bal(c) for c in BALS] + [b""], 3, False),
        # Another request ID.
        ([_bal(c) for c in BALS], 4, False),
    ],
)
def test_access_lists_answer(lists: list[rlp.Item], request_id: int, accepted: bool) -> None:
    hashes = [bytes.fromhex(c["hash"]) for c in BALS]
    request = rlp.encode([_p(3), H])
    response = rlp.encode([_p(request_id), lists])
    assert access_lists_answer(71, request, response, hashes) is accepted
