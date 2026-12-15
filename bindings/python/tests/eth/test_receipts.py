"""The receipts of the eth capability, against the receipts of the blockchain tests."""

import pytest

from blocks.test_blocks import FORK_OF_NETWORK
from blocks.test_receipts import CASES, ReceiptCase, _case_id
from ethlib.execution import trie
from ethlib.execution.network import (
    GET_RECEIPTS,
    RECEIPTS,
    EthWireError,
    check_partial_receipts,
    decode_message,
    receipts_match,
)
from ethlib.serialization import rlp
from raising import raises
from rlp_items import as_list

# The receipts come from tests/execution/blocks/receipts.json, pinned as its README says.
# Each one is sent as eth/68 and eth/69 send it.
# Each one is checked against the root of a block that holds it alone.
# The messages are RLP built here, from execution/eth.md, EIP-7642 and EIP-7975.


def _p(n: int) -> bytes:
    return n.to_bytes((n.bit_length() + 7) // 8, "big")


def _consensus(case: ReceiptCase) -> bytes:
    return bytes.fromhex(case["rlp"])


def _fields(case: ReceiptCase) -> list[rlp.Item]:
    """The four fields of the consensus receipt: outcome, gas, bloom and logs."""
    receipt = _consensus(case)
    return as_list(rlp.decode(receipt if receipt[0] >= 0xC0 else receipt[1:]))


def _eth68(case: ReceiptCase) -> rlp.Item:
    """The receipt as eth/68 sends it: a legacy one as its list, a typed one as bytes."""
    receipt = _consensus(case)
    return rlp.decode(receipt) if receipt[0] >= 0xC0 else receipt


def _eth69(case: ReceiptCase) -> list[rlp.Item]:
    """The receipt as eth/69 sends it: the type first, and no Bloom filter."""
    outcome, gas, _bloom, logs = _fields(case)
    return [_p(int(case["type"], 16)), outcome, gas, logs]


def _root(case: ReceiptCase) -> bytes:
    # The receipts root of a block whose one receipt is this one: the key is RLP of index 0.
    return trie.root([(rlp.encode(b""), _consensus(case))])


@pytest.mark.parametrize("case", CASES, ids=[_case_id(c) for c in CASES])
def test_receipts_match(case: ReceiptCase) -> None:
    fork = FORK_OF_NETWORK[case["network"]]
    root = _root(case)
    assert receipts_match(68, fork, root, rlp.encode([_eth68(case)]))
    for version in (69, 70, 71, 72):
        assert receipts_match(version, fork, root, rlp.encode([_eth69(case)]))
    # A receipt in the other form does not read.
    assert not receipts_match(69, fork, root, rlp.encode([_eth68(case)]))


# A frame receipt of EIP-8141: the gas so far, the payer, then each frame's status, gas and logs.
_FRAME_FIELDS: list[rlp.Item] = [_p(20843), bytes.fromhex("92" * 20), [[_p(1), [_p(100), b""], []]]]
_FRAME_CONSENSUS = b"\x06" + rlp.encode(_FRAME_FIELDS)


def test_frame_receipt_matches_in_its_own_form() -> None:
    # EIP-8141, Networking: from Hegota the wire form mirrors the consensus payload, type first.
    root = trie.root([(rlp.encode(b""), _FRAME_CONSENSUS)])
    wire = rlp.encode([[_p(6), *_FRAME_FIELDS]])
    assert receipts_match(68, "hegota", root, rlp.encode([_FRAME_CONSENSUS]))
    for version in (69, 70, 71, 72):
        assert receipts_match(version, "hegota", root, wire)
    # Before Hegota no transaction has type 6, so no receipt of that form has the root.
    assert not receipts_match(69, "bpo5", root, wire)


def test_wrong_root() -> None:
    case = CASES[0]
    fork = FORK_OF_NETWORK[case["network"]]
    assert not receipts_match(69, fork, bytes(32), rlp.encode([_eth69(case)]))


def test_logs_changed() -> None:
    # Another log changes the filter and the root, so the receipt no longer matches.
    case = next(c for c in CASES if c["logs"] > 0)
    fork = FORK_OF_NETWORK[case["network"]]
    wire = _eth69(case)
    wire[3] = wire[3][1:]
    assert not receipts_match(69, fork, _root(case), rlp.encode([wire]))


def test_fork_not_specified() -> None:
    with raises(EthWireError, "fork pq not yet specified") as info:
        receipts_match(69, "pq", bytes(32), rlp.encode([]))
    assert info.value.code == 0


HASHES = [bytes([i]) * 32 for i in (1, 2)]
LISTS = [[[_p(2), _p(1), _p(21000), []]], []]


@pytest.mark.parametrize(
    "version, message_id, data",
    [
        (68, GET_RECEIPTS, rlp.encode([_p(5), HASHES])),
        (69, GET_RECEIPTS, rlp.encode([_p(5), HASHES])),
        (70, GET_RECEIPTS, rlp.encode([_p(5), _p(3), HASHES])),
        (72, GET_RECEIPTS, rlp.encode([_p(5), b"", HASHES])),
        (69, RECEIPTS, rlp.encode([_p(5), LISTS])),
        (70, RECEIPTS, rlp.encode([_p(5), _p(1), LISTS])),
        (71, RECEIPTS, rlp.encode([_p(5), b"", LISTS])),
    ],
)
def test_round_trip(version: int, message_id: int, data: bytes) -> None:
    assert decode_message(version, message_id, data) == data


@pytest.mark.parametrize(
    "version, message_id, data",
    [
        # eth/70 adds the first receipt index, and eth/69 has none.
        (69, GET_RECEIPTS, rlp.encode([_p(5), _p(3), HASHES])),
        (70, GET_RECEIPTS, rlp.encode([_p(5), HASHES])),
        # lastBlockIncomplete is a flag, 0 or 1.
        (70, RECEIPTS, rlp.encode([_p(5), _p(2), LISTS])),
    ],
)
def test_wrong_form(version: int, message_id: int, data: bytes) -> None:
    with raises(EthWireError, "message data is not RLP of the expected shape") as info:
        decode_message(version, message_id, data)
    assert info.value.code == 2


# The checks of a partial list from EIP-7975 "Specification".
GAS_LIMITS = rlp.encode([_p(21000), _p(40), _p(21000)])
# Each receipt below has 7 bytes: c7 02 01 82 52 08 c0.


@pytest.mark.parametrize(
    "receipts, block_gas_limit, code, message",
    [
        # Two of three receipts, each within 21000 / 8 = 2625 bytes.
        ([[_p(2), _p(1), _p(21000), []]] * 1, 30_000_000, None, None),
        # The second transaction has gas limit 40, so its receipt may have 5 bytes at most.
        (
            [[_p(2), _p(1), _p(21000), []]] * 2,
            30_000_000,
            502,
            "receipt 1 has 7 bytes, more than 5",
        ),
        # Four receipts for three transactions.
        (
            [[_p(2), _p(1), _p(21000), []]] * 4,
            30_000_000,
            501,
            "4 receipts delivered for 3 transactions",
        ),
        # A block gas limit of 40 allows 5 bytes in total.
        (
            [[_p(2), _p(1), _p(21000), []]] * 1,
            40,
            503,
            "receipts have 7 bytes, more than 5",
        ),
    ],
)
def test_partial_receipts(
    receipts: list[rlp.Item], block_gas_limit: int, code: int | None, message: str | None
) -> None:
    data = rlp.encode(receipts)
    if code is None:
        check_partial_receipts(GAS_LIMITS, block_gas_limit, data)
    else:
        assert message is not None
        with raises(EthWireError, message) as info:
            check_partial_receipts(GAS_LIMITS, block_gas_limit, data)
        assert info.value.code == code
