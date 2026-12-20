"""The snap capability, against hand-built messages and the block access lists of the fixtures."""

from pathlib import Path
from typing import TypedDict

import pytest

import json_values
from ethlib import JsonValue
from ethlib.cryptography import keccak
from ethlib.execution.network.snap import (
    ACCOUNT_RANGE,
    BLOCK_ACCESS_LISTS,
    BYTE_CODES,
    GET_ACCOUNT_RANGE,
    GET_BLOCK_ACCESS_LISTS,
    GET_BYTE_CODES,
    GET_STORAGE_RANGES,
    GET_TRIE_NODES,
    STORAGE_RANGES,
    TRIE_NODES,
    SnapError,
    access_lists_answer,
    codes_answer,
    decode_message,
    full_account,
    trie_nodes_answer,
)
from ethlib.serialization import rlp
from json_values import as_object, as_str, load
from raising import raises
from rlp_items import as_list

# The snap/2 forms come from execution/snap.md of ethereum/devp2p at its pin.
# The trie node messages are those of snap/1, whose text EthLib/Execution/Network/Snap.lean cites.
# The pinned file records only their removal by snap/2.
# The access lists and their hashes come from tests/execution/blocks/block_access_lists.json.

_BALS = Path(__file__).resolve().parents[4] / "tests/execution/blocks/block_access_lists.json"


class AccessList(TypedDict):
    """A valid access list of the fixtures, and its hash, both in hexadecimal."""

    bal: str
    hash: str


def _distinct_valid(cases: list[JsonValue]) -> list[AccessList]:
    """The first three valid access lists with distinct hashes."""
    seen: set[str] = set()
    kept: list[AccessList] = []
    for case in cases:
        if as_object(case)["error"] is None and as_str(case, "hash") not in seen:
            seen.add(as_str(case, "hash"))
            kept.append(AccessList(bal=as_str(case, "bal"), hash=as_str(case, "hash")))
    return kept[:3]


BALS = _distinct_valid(json_values.as_list(load(_BALS)))

EMPTY_ROOT = keccak.keccak256(b"\x80")
EMPTY_CODE = keccak.keccak256(b"")


def _p(n: int) -> bytes:
    return n.to_bytes((n.bit_length() + 7) // 8, "big")


H = [bytes([i]) * 32 for i in range(1, 4)]
SLIM = [_p(1), _p(10), b"", b""]
ACCOUNT = rlp.encode(SLIM)
PROOF = [b"\xc0", b"\xc1\x80"]

COMMON = [
    (GET_ACCOUNT_RANGE, rlp.encode([_p(7), H[0], H[1], H[2], _p(500_000)])),
    (ACCOUNT_RANGE, rlp.encode([_p(7), [[H[0], SLIM], [H[1], SLIM]], PROOF])),
    (GET_STORAGE_RANGES, rlp.encode([_p(7), H[0], [H[1], H[2]], b"", b"", _p(500_000)])),
    (STORAGE_RANGES, rlp.encode([_p(7), [[[H[0], b"\x01"]], []], PROOF])),
    (GET_BYTE_CODES, rlp.encode([_p(7), H, _p(500_000)])),
    (BYTE_CODES, rlp.encode([_p(7), [b"\x60\x00", b""]])),
]
SNAP1 = [
    (GET_TRIE_NODES, rlp.encode([_p(7), H[0], [[b"\x01"], [H[1], b"\x02"]], _p(500_000)])),
    (TRIE_NODES, rlp.encode([_p(7), [b"\xc0"]])),
]
SNAP2 = [
    (GET_BLOCK_ACCESS_LISTS, rlp.encode([_p(7), H, _p(2_000_000)])),
    (BLOCK_ACCESS_LISTS, rlp.encode([_p(7), [rlp.decode(bytes.fromhex(BALS[0]["bal"])), b""]])),
]


@pytest.mark.parametrize("message_id, data", COMMON + SNAP1)
def test_snap1_round_trip(message_id: int, data: bytes) -> None:
    assert decode_message(1, message_id, data) == data


@pytest.mark.parametrize("message_id, data", COMMON + SNAP2)
def test_snap2_round_trip(message_id: int, data: bytes) -> None:
    assert decode_message(2, message_id, data) == data


@pytest.mark.parametrize(
    "version, message_id, data",
    [(2, m, d) for m, d in SNAP1] + [(1, m, d) for m, d in SNAP2] + [(2, 0x0A, rlp.encode([]))],
)
def test_ids_of_the_other_version(version: int, message_id: int, data: bytes) -> None:
    with raises(SnapError, f"message ID {message_id} is not used by this snap version") as info:
        decode_message(version, message_id, data)
    assert info.value.code == 1


def test_full_account() -> None:
    # The slim form writes the root of the empty trie and the hash of empty code as empty strings.
    assert full_account(ACCOUNT) == rlp.encode([_p(1), _p(10), EMPTY_ROOT, EMPTY_CODE])
    full = rlp.encode([_p(1), _p(10), H[0], H[1]])
    assert full_account(full) == full


# AccountRange 1 with one account: nonce 1, balance 2, no storage and no code, no proof.
# On the network its slim form is a list nested in the entry, while execution/snap.md types it `B`.
NESTED = bytes.fromhex("ea01e7e6a0" + "11" * 32 + "c401028080" + "c0")
# The same account as a byte string that holds the list, `accBody: B` read literally.
WRAPPED = bytes.fromhex("eb01e8e7a0" + "11" * 32 + "85c401028080" + "c0")


def test_account_range_nested_body() -> None:
    assert rlp.encode([_p(1), [[b"\x11" * 32, [_p(1), _p(2), b"", b""]]], []]) == NESTED
    assert decode_message(1, ACCOUNT_RANGE, NESTED) == NESTED


def test_account_range_wrapped_body() -> None:
    # The message has the shape of an AccountRange, so it reads.
    # Its body is no account: test_snap_range.py checks that the range check refuses it.
    assert decode_message(1, ACCOUNT_RANGE, WRAPPED) == WRAPPED


CODES = [b"\x60\x00", b"\x60\x01", b"\x60\x02"]
CODE_HASHES = [keccak.keccak256(c) for c in CODES]


@pytest.mark.parametrize(
    "codes, request_id, accepted",
    [
        (CODES, 7, True),
        # The peer skips codes it does not have, and keeps the order.
        ([CODES[0], CODES[2]], 7, True),
        ([], 7, True),
        ([CODES[1], CODES[0]], 7, False),
        ([b"\x00"], 7, False),
        (CODES, 8, False),
    ],
)
def test_codes_answer(codes: list[bytes], request_id: int, accepted: bool) -> None:
    request = rlp.encode([_p(7), CODE_HASHES, _p(500_000)])
    response = rlp.encode([_p(request_id), codes])
    assert codes_answer(2, request, response) is accepted


def _bal(case: AccessList) -> list[rlp.Item]:
    return as_list(rlp.decode(bytes.fromhex(case["bal"])))


def test_fixture_hashes() -> None:
    # Each access list hashes to the hash its fixture gives.
    for case in BALS:
        assert keccak.keccak256(bytes.fromhex(case["bal"])) == bytes.fromhex(case["hash"])


@pytest.mark.parametrize(
    "lists, accepted",
    [
        ([_bal(c) for c in BALS], True),
        # A list the peer does not have is the empty string, in its position.
        ([_bal(BALS[0]), b"", _bal(BALS[2])], True),
        # The peer may cut the tail.
        ([_bal(BALS[0])], True),
        # A list in the wrong position.
        ([_bal(BALS[1]), _bal(BALS[0])], False),
        # More lists than requested blocks.
        ([_bal(c) for c in BALS] + [b""], False),
    ],
)
def test_access_lists_answer(lists: list[rlp.Item], accepted: bool) -> None:
    hashes = [bytes.fromhex(c["hash"]) for c in BALS]
    request = rlp.encode([_p(7), H, _p(2_000_000)])
    response = rlp.encode([_p(7), lists])
    assert access_lists_answer(request, response, hashes) is accepted


# The example of GetTrieNodes: an account node, then two storage nodes of another account.
# 0x3a is the odd leaf path [a], and 0x0012 the even extension path [1, 2].
# The root of the account trie, then two storage nodes of the account with hash H[1].
TRIE_PATHS = [[b"\x00"], [H[1], b"\x3a", b"\x00\x12"]]


def _trie_nodes_request(paths: list[list[bytes]]) -> bytes:
    return rlp.encode([_p(7), H[2], paths, _p(500_000)])


@pytest.mark.parametrize(
    "count, request_id, accepted",
    [
        # One node per account group and one per storage path: three in all.
        (3, 7, True),
        # The peer may cut the answer short.
        (2, 7, True),
        # The empty reply of a peer without the state.
        (0, 7, True),
        # More nodes than requested.
        (4, 7, False),
        # Another request ID.
        (3, 8, False),
    ],
)
def test_trie_nodes_answer(count: int, request_id: int, accepted: bool) -> None:
    response = rlp.encode([_p(request_id), [b"\xc0"] * count])
    assert trie_nodes_answer(_trie_nodes_request(TRIE_PATHS), response) is accepted


@pytest.mark.parametrize(
    "paths",
    [
        # A path of 62 nibbles: flag 0, padding 0, then 31 bytes, 32 bytes in all.
        [[b"\x00" + H[0][:31]]],
        # A path of 63 nibbles: flag 1 and the first nibble, then 31 bytes.
        [[b"\x1a" + H[0][:31]]],
        # The same paths in the storage trie of an account.
        [[H[1], b"\x00" + H[0][:31], b"\x1a" + H[0][:31]]],
    ],
)
def test_trie_nodes_long_compact_path(paths: list[list[bytes]]) -> None:
    # A compact path of 32 bytes names one node, like a shorter one.
    count = max(1, len(paths[0]) - 1)
    request = _trie_nodes_request(paths)
    assert trie_nodes_answer(request, rlp.encode([_p(7), [b"\xc0"] * count])) is True
    assert trie_nodes_answer(request, rlp.encode([_p(7), [b"\xc0"] * (count + 1)])) is False


@pytest.mark.parametrize(
    "paths, message, code",
    [
        ([[b"\x00" * 33]], "a trie node path has 33 bytes, more than 32", 5),
        # A first nibble above 3 is not a compact encoding.
        ([[b"\x40"]], "a trie node path is not a valid compact encoding", 6),
        # A path of 32 bytes alone reads as compact, so these plain bytes, with padding 1, fail.
        ([[b"\x40" + bytes(31)]], "a trie node path is not a valid compact encoding", 6),
        ([[H[0]]], "a trie node path is not a valid compact encoding", 6),
        # The same holds for a storage path.
        ([[H[1], H[0]]], "a trie node path is not a valid compact encoding", 6),
        ([[b"\x00"], []], "a list of trie node paths is empty", 7),
        # The account of a storage group is its full hash, never a compact path.
        (
            [[b"\x00", b"\x00"]],
            "the account hash of a storage path list is not 32 bytes long (it has 1)",
            8,
        ),
        (
            [[H[1][:31], b"\x00"]],
            "the account hash of a storage path list is not 32 bytes long (it has 31)",
            8,
        ),
    ],
)
def test_trie_nodes_bad_path(paths: list[list[bytes]], message: str, code: int) -> None:
    response = rlp.encode([_p(7), []])
    with raises(SnapError, message) as info:
        trie_nodes_answer(_trie_nodes_request(paths), response)
    assert info.value.code == code


def test_trie_nodes_bad_message() -> None:
    with raises(SnapError, "message data is not RLP of the expected shape") as info:
        trie_nodes_answer(_trie_nodes_request(TRIE_PATHS), b"\x80")
    assert info.value.code == 2


def test_rejects_non_bytes() -> None:
    with raises(TypeError, "slim must be bytes"):
        # A wrong type on purpose: the test asserts the runtime rejection.
        full_account("slim")  # ty: ignore[invalid-argument-type]
    with raises(TypeError, "response must be bytes"):
        trie_nodes_answer(b"", "response")  # ty: ignore[invalid-argument-type]
