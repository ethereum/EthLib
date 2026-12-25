"""The block access lists of a snap/2 answer applied to a state, against the state transition."""

from collections.abc import Sequence
from typing import NamedTuple

import pytest

from blocks.test_apply_block_access_list import ACCESS_LIST_HASH, CHAIN, GENESIS, STATE_ROOT, _lists
from engine.cases import config
from ethlib import state
from ethlib.cryptography.keccak import keccak256
from ethlib.execution import blocks
from ethlib.execution.network.snap import SnapError, catch_up
from ethlib.serialization import rlp
from json_values import as_object
from parity.runners import pre_state
from raising import raises
from rlp_items import as_bytes, as_list

DEPOSIT_CONTRACT = bytes.fromhex("00000000219ab540356cbb839cbe05303d7705fa")
EMPTY_STATE = b"\xc0"


class Run(NamedTuple):
    """Three blocks of a chain, with the state before them and the state after each one."""

    states: list[bytes]
    roots: list[bytes]
    lists: list[rlp.Item]
    hashes: list[bytes]


def _by_address(accounts: bytes) -> dict[bytes, rlp.Item]:
    """The accounts of a state by address."""
    return {as_bytes(account, 0): account for account in as_list(rlp.decode(accounts))}


@pytest.fixture(scope="module")
def run() -> Run:
    chain_config = config("Amsterdam")
    genesis = _by_address(pre_state(as_object(GENESIS, "pre")))
    # The exports write the accounts of a state in the order of their addresses.
    states = [rlp.encode([genesis[address] for address in sorted(genesis)])]
    headers = [as_list(rlp.decode(raw), 0) for _, raw in CHAIN]
    recent: list[blocks.RecentBlock] = [("glamsterdam", rlp.encode(headers[0]), [])]
    for (fork, raw), header in zip(CHAIN[1:], headers[1:], strict=True):
        _, after = blocks.state_transition(
            chain_config, states[-1], recent, fork, raw, check_seal=False
        )
        states.append(after)
        recent.append((fork, rlp.encode(header), []))
    return Run(
        states,
        [as_bytes(header[STATE_ROOT]) for header in headers],
        [rlp.decode(bal) for bal in _lists(chain_config, states[0])],
        [as_bytes(header[ACCESS_LIST_HASH]) for header in headers[1:]],
    )


def _answer(lists: Sequence[rlp.Item]) -> bytes:
    """The data of a BlockAccessLists message with the request ID 7."""
    return rlp.encode([b"\x07", list(lists)])


def _entries(run: Run, positions: Sequence[int | None]) -> bytes:
    """An answer with the lists at these positions, and the empty string for an absent list."""
    return _answer([b"" if i is None else run.lists[i] for i in positions])


@pytest.mark.parametrize(
    ("positions", "count"),
    [([0, 1, 2], 3), ([0, None, 2], 1), ([0, 1], 2), ([None, 1, 2], 0), ([], 0)],
    ids=["every list", "absent list", "cut tail", "first list absent", "no entry"],
)
def test_state_after_the_lists(run: Run, positions: list[int | None], count: int) -> None:
    # The root comes from a header of the fixture, and the state from the state transition.
    result = catch_up(run.states[0], _entries(run, positions), run.hashes)
    assert result == (run.roots[count], run.states[count], count)


def test_second_answer(run: Run) -> None:
    _, accounts, count = catch_up(run.states[0], _entries(run, [0, None, 2]), run.hashes)
    # The node asks another peer from the block after the last list applied.
    result = catch_up(accounts, _entries(run, [1, 2]), run.hashes[count:])
    assert result == (run.roots[3], run.states[3], 2)


def test_state_of_another_block(run: Run) -> None:
    # The state is the one before the first block, and the answer starts at the second block.
    root, accounts, count = catch_up(run.states[0], _entries(run, [1, 2]), run.hashes[1:])
    # Every check passes, so only the root shows the error.
    assert count == 2
    assert root == state.state_root(accounts)
    assert root != run.roots[3]


def test_part_of_a_state(run: Run) -> None:
    # The node does not hold the deposit contract yet, and no block of the run writes it.
    part = _by_address(run.states[0])
    del part[DEPOSIT_CONTRACT]
    root, accounts, count = catch_up(
        rlp.encode(list(part.values())), _entries(run, [0, 1, 2]), run.hashes
    )
    expected = _by_address(run.states[3])
    del expected[DEPOSIT_CONTRACT]
    assert (_by_address(accounts), count) == (expected, 3)
    # The root is that of the part, so it is not the one in the header.
    assert root == state.state_root(accounts)
    assert root != run.roots[3]


@pytest.mark.parametrize(
    ("positions", "asked"),
    [([0, 0, 2], 3), ([1, 0, 2], 3), ([0, 1, 2], 2), ([None, 0], 3)],
    ids=["wrong list", "swapped lists", "too many lists", "wrong list after an absent one"],
)
def test_answer_that_fails_the_check(run: Run, positions: list[int | None], asked: int) -> None:
    message = "access lists rejected: EthLib.Execution.Network.CatchUpError.wrongAnswer"
    with raises(SnapError, message) as error:
        catch_up(run.states[0], _entries(run, positions), run.hashes[:asked])
    assert error.value.code == 9


def test_entry_that_is_no_list() -> None:
    # The entry has the hash that its header gives, but it is a byte string.
    entry, digest = b"\x01", keccak256(b"\x01")
    message = (
        "access lists rejected: EthLib.Execution.Network.CatchUpError.decoding "
        "(EthLib.Serialization.Rlp.RlpError.bytesAsList)"
    )
    with raises(SnapError, message) as error:
        catch_up(EMPTY_STATE, _answer([entry]), [digest])
    assert error.value.code == 10
    # After an absent list, the entry passes the check and is never read.
    result = catch_up(EMPTY_STATE, _answer([b"", entry]), [bytes(32), digest])
    assert result == (state.state_root(EMPTY_STATE), EMPTY_STATE, 0)


@pytest.mark.parametrize(
    ("accounts", "response", "digest", "code", "message"),
    [
        (b"\x80", _answer([]), bytes(32), 0, "state is not an RLP list"),
        (EMPTY_STATE, b"\x80", bytes(32), 2, "message data is not RLP of the expected shape"),
        (
            EMPTY_STATE,
            rlp.encode([b"\x07"]),
            bytes(32),
            2,
            "message data is not RLP of the expected shape",
        ),
        (EMPTY_STATE, _answer([]), bytes(31), 0, "expected 32 bytes, got 31"),
    ],
    ids=["state", "response", "short response", "hash"],
)
def test_argument_that_does_not_read(
    accounts: bytes, response: bytes, digest: bytes, code: int, message: str
) -> None:
    with raises(SnapError, message) as error:
        catch_up(accounts, response, [digest])
    assert error.value.code == code
