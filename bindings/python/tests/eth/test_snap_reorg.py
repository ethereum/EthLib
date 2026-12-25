"""What a node on snap/2 fetches after a reorganization, against the state of the new fork."""

from collections.abc import Sequence
from typing import Any

import pytest

from blocks.test_apply_block_access_list import CHAIN, GENESIS, _lists
from engine.cases import config
from engine.test_build_payload import COINBASE, EXTRA_DATA, GAS_LIMIT, _attributes
from ethlib import engine
from ethlib.execution import blocks
from ethlib.execution.network.snap import SnapError, entries_to_fetch
from ethlib.serialization import rlp
from json_values import as_object
from parity.runners import pre_state
from raising import raises
from rlp_items import as_bytes, as_int, as_list

A, B = bytes(19) + b"\x0a", bytes(19) + b"\x0b"
KEY_1, KEY_2 = (1).to_bytes(32, "big"), (2).to_bytes(32, "big")
EMPTY_STATE = b"\xc0"


def _entry(address: bytes, *fields: str, slots: bytes = b"", reads: bytes = b"") -> list[Any]:
    """An entry of a list that changes these fields and slots, and reads other slots."""
    # A change is a block access index and the new value, and a slot here is one byte.
    change = [[b"\x01", b"\x05"]]
    return [
        address,
        [[bytes([slot]), change] for slot in slots],
        [bytes([slot]) for slot in reads],
        *(change if field in fields else [] for field in ("balance", "nonce", "code")),
    ]


# The lists of the old fork and of the new fork, then the accounts and the slots to fetch.
CASES: dict[str, tuple[list[Any], list[Any], list[bytes], list[tuple[bytes, bytes]]]] = {
    "no list": ([], [], [], []),
    "empty lists": ([[]], [[]], [], []),
    # With a whole account as the entry, both forks write it, so a node would keep the old nonce.
    "account that both forks write in different fields": (
        [[_entry(A, "nonce", "balance")]],
        [[_entry(A, "balance")]],
        [A],
        [],
    ),
    # The result does not name the account, and a node needs its storage root to check the slot.
    "slot of an account that both forks write": (
        [[_entry(A, "balance", slots=b"\x01")]],
        [[_entry(A, "balance")]],
        [],
        [(A, KEY_1)],
    ),
    "field that both forks write": (
        [[_entry(A, "balance", slots=b"\x01")]],
        [[_entry(A, "balance", slots=b"\x01")]],
        [],
        [],
    ),
    "field that only the new fork writes": ([[]], [[_entry(A, "code", slots=b"\x01")]], [], []),
    "slot that the old fork reads": ([[_entry(A, reads=b"\x01")]], [[]], [], []),
    "account that only the old fork creates": (
        [[_entry(A, "nonce", "balance", "code", slots=b"\x01")]],
        [[]],
        [A],
        [(A, KEY_1)],
    ),
    # Each block of a fork counts: those of the new one write the first slot of `A`, then of `B`.
    "several blocks": (
        [
            [_entry(B, "nonce", slots=b"\x01\x02")],
            [_entry(A, "code", slots=b"\x01\x02"), _entry(B, "balance", slots=b"\x02")],
        ],
        [[_entry(A, slots=b"\x01")], [_entry(B, slots=b"\x01")]],
        [B, A],
        [(B, KEY_2), (A, KEY_2)],
    ),
}


@pytest.mark.parametrize(("old", "new", "accounts", "slots"), CASES.values(), ids=CASES.keys())
def test_entries_of_two_forks(
    old: list[Any], new: list[Any], accounts: list[bytes], slots: list[tuple[bytes, bytes]]
) -> None:
    result = entries_to_fetch([rlp.encode(bal) for bal in old], [rlp.encode(bal) for bal in new])
    assert result == (accounts, slots)


def _fetch(
    held: bytes, source: bytes, accounts: Sequence[bytes], slots: Sequence[tuple[bytes, bytes]]
) -> bytes:
    """The state `held`, after these accounts and slots came from the state `source`."""
    # An account is its address, nonce, balance, code and storage.
    after, new = (
        {as_bytes(account, 0): list(as_list(account)) for account in as_list(rlp.decode(state))}
        for state in (held, source)
    )
    for address in accounts:
        if address in new:
            after[address] = [*new[address][:4], after[address][4] if address in after else []]
        else:
            # The new fork has no such account, so its storage goes too.
            del after[address]
    for address, key in slots:
        # A node asks for no slot of an account that does not exist at the new pivot.
        if address in new:
            words = [word for word in as_list(after[address][4]) if as_bytes(word, 0) != key]
            found = [word for word in as_list(new[address][4]) if as_bytes(word, 0) == key]
            after[address][4] = words + found
    return rlp.encode(list(after.values()))


def test_account_that_only_the_old_fork_creates() -> None:
    old = rlp.encode([_entry(A, "nonce", "balance", "code", slots=b"\x01")])
    _, held = blocks.apply_block_access_list(EMPTY_STATE, old)
    assert held != EMPTY_STATE
    assert _fetch(held, EMPTY_STATE, *entries_to_fetch([old], [])) == EMPTY_STATE


@pytest.mark.parametrize("pivot", [1, 3])
def test_state_after_a_reorganization(pivot: int) -> None:
    chain_config, ancestor = config("Amsterdam"), pre_state(as_object(GENESIS, "pre"))
    old = _lists(chain_config, ancestor)[:pivot]
    held = ancestor
    for bal in old:
        _, held = blocks.apply_block_access_list(held, bal)
    # The first block of the old fork has one transaction, whose sender gets a nonce and a balance.
    [sender] = [
        as_bytes(entry, 0)
        for entry in as_list(rlp.decode(old[0]))
        if as_list(entry, 3) and as_list(entry, 4)
    ]
    # The new fork has one block with no transaction, and a withdrawal writes the balance alone.
    header = as_list(rlp.decode(CHAIN[1][1]), 0)
    recent: list[blocks.RecentBlock] = [
        ("glamsterdam", rlp.encode(as_list(rlp.decode(CHAIN[0][1]), 0)), [])
    ]
    block, _, _, _ = engine.build_payload(
        chain_config,
        ancestor,
        recent,
        "engine_forkchoiceUpdatedV4",
        _attributes(header, [[b"\x01", b"\x01", sender, b"\x07"]]),
        fee_recipient=as_bytes(header[COINBASE]),
        extra_data=as_bytes(header[EXTRA_DATA]),
        target_gas_limit=as_int(header[GAS_LIMIT]),
        transactions=[],
    )
    expected = blocks.state_transition(
        chain_config, ancestor, recent, "glamsterdam", block, check_seal=False
    )
    new = _lists(chain_config, ancestor, [CHAIN[0], ("glamsterdam", block)])

    accounts, slots = entries_to_fetch(old, new)
    assert sender in accounts
    # The later blocks of the old fork write slots of system contracts that the new fork leaves.
    assert bool(slots) == (pivot > 1)
    node = _fetch(held, expected[1], accounts, slots)
    assert blocks.apply_block_access_list(node, new[0]) == expected
    # Both forks write the account of the sender, and a node that skips it keeps the old nonce.
    others = [address for address in accounts if address != sender]
    root, _ = blocks.apply_block_access_list(_fetch(held, expected[1], others, slots), new[0])
    assert root != expected[0]


@pytest.mark.parametrize(
    ("old", "new"), [([b"\x80"], []), ([], [b"\xc0", b"\x80"])], ids=["old fork", "new fork"]
)
def test_list_that_does_not_decode(old: list[bytes], new: list[bytes]) -> None:
    message = (
        "access lists rejected: EthLib.Execution.Network.CatchUpError.decoding "
        "(EthLib.Serialization.Rlp.RlpError.bytesAsList)"
    )
    with raises(SnapError, message) as error:
        entries_to_fetch(old, new)
    assert error.value.code == 10


def test_argument_that_does_not_read() -> None:
    with raises(SnapError, "expected bytes") as error:
        entries_to_fetch([1], [])  # ty: ignore[invalid-argument-type]
    assert error.value.code == 0
