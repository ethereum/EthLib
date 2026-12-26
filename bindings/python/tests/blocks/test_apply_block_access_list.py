"""A block access list applied to a state, against the state that the block gives."""

from collections.abc import Sequence
from pathlib import Path
from typing import Any

import pytest

from engine.cases import config
from ethlib import state
from ethlib.errors import BlockError
from ethlib.execution import blocks, rpc
from ethlib.serialization import rlp
from json_values import as_list as as_list_json, as_object, as_str, load, parse
from parity.runners import pre_state
from raising import raises
from rlp_items import as_bytes, as_list
from rpc.chain import block_hash, request_text

_FILES = Path(__file__).resolve().parents[4] / "tests" / "execution" / "blocks"
# The test `block_intermediate_state` at Glamsterdam, with the state before its first block.
GENESIS = next(
    case
    for case in as_list_json(load(_FILES / "genesis.json"))
    if as_str(case, "network") == "Amsterdam"
)
# The genesis block of that test, then its three blocks, which are valid.
CHAIN = [
    ("glamsterdam", bytes.fromhex(as_str(vector, "rlp").removeprefix("0x")))
    for vector in as_list_json(load(_FILES / "blockchain_tests.json"))
    if as_str(vector, "test") == as_str(GENESIS, "test")
]
# The positions of two fields of a header, in its RLP list.
STATE_ROOT, ACCESS_LIST_HASH = 3, 21


def _lists(
    chain_config: dict[str, object], accounts: bytes, chain: Sequence[tuple[str, bytes]] = CHAIN
) -> list[bytes]:
    """The list of each block after the genesis, in RLP form, from a node that runs the chain."""
    head = block_hash(chain[-1])
    requests = [request_text("debug_getRawBlockAccessList", [hex(n)]) for n in range(1, len(chain))]
    texts = rpc.serve(
        chain_config, accounts, chain, (head, head, head), 1, requests, check_seal=False
    )
    results = [as_str(parse(text), "result") for text in texts if text is not None]
    return [bytes.fromhex(result.removeprefix("0x")) for result in results]


def test_lists_of_a_chain() -> None:
    # Each list starts from the state that the list before it gave.
    assert len(CHAIN) == 4
    chain_config = config("Amsterdam")
    accounts = pre_state(as_object(GENESIS, "pre"))
    genesis = rlp.encode(as_list(rlp.decode(CHAIN[0][1]), 0))
    recent: list[blocks.RecentBlock] = [("glamsterdam", genesis, [])]
    for (fork, raw), bal in zip(CHAIN[1:], _lists(chain_config, accounts), strict=True):
        header = as_list(rlp.decode(raw), 0)
        # The header is that of the fixture, with the hash of the list and the state root.
        assert blocks.block_access_list_hash(bal) == as_bytes(header[ACCESS_LIST_HASH])
        assert state.state_root(accounts) != as_bytes(header[STATE_ROOT])
        ran = blocks.state_transition(chain_config, accounts, recent, fork, raw, check_seal=False)
        root, accounts = blocks.apply_block_access_list(accounts, bal)
        assert root == as_bytes(header[STATE_ROOT])
        assert (root, accounts) == ran
        recent.append((fork, rlp.encode(header), []))


SLOT_1, SLOT_2 = (1).to_bytes(32, "big"), (2).to_bytes(32, "big")
PAYER, DELEGATED, ABSENT = (bytes(19) + bytes([n]) for n in (1, 2, 3))
# The code of an account that delegates, by EIP-7702.
# No account has the new one before the list, so the list must bring it.
DELEGATION, NEW_DELEGATION = b"\xef\x01\x00" + ABSENT, b"\xef\x01\x00" + DELEGATED
SLOTS: list[Any] = [[SLOT_1, b"\x07"], [SLOT_2, b"\x08"]]
# An account is its address, nonce, balance, code and storage.
PAYER_ACCOUNT: list[Any] = [PAYER, b"", b"\x05", b"", [[SLOT_1, b"\x07"]]]
DELEGATED_ACCOUNT: list[Any] = [DELEGATED, b"\x01", b"", DELEGATION, SLOTS]
BEFORE = rlp.encode([PAYER_ACCOUNT, DELEGATED_ACCOUNT])

# An entry is its address, slot changes, slot reads, balance changes, nonce changes, code changes.
# A change is a block access index and the new value, and the last change of a field holds.
FORMS: dict[str, tuple[list[Any], list[Any]]] = {
    "empty list": ([], [PAYER_ACCOUNT, DELEGATED_ACCOUNT]),
    "account left empty": (
        [[PAYER, [], [], [[b"\x01", b""]], [], []]],
        [DELEGATED_ACCOUNT],
    ),
    "read of no account": (
        [[ABSENT, [], [b"\x01"], [], [], []]],
        [PAYER_ACCOUNT, DELEGATED_ACCOUNT],
    ),
    "slot of no account": (
        [[ABSENT, [[b"\x01", [[b"\x01", b"\x09"]]]], [], [], [], []]],
        [PAYER_ACCOUNT, DELEGATED_ACCOUNT],
    ),
    "two balances of no account": (
        [[ABSENT, [], [], [[b"\x01", b"\x09"], [b"\x02", b"\x03"]], [], []]],
        [PAYER_ACCOUNT, DELEGATED_ACCOUNT, [ABSENT, b"", b"\x03", b"", []]],
    ),
    "slot set, then set to 0": (
        [[DELEGATED, [[b"\x01", [[b"\x01", b"\x09"], [b"\x02", b""]]]], [], [], [], []]],
        [PAYER_ACCOUNT, [DELEGATED, b"\x01", b"", DELEGATION, [[SLOT_2, b"\x08"]]]],
    ),
    "delegation set": (
        [[PAYER, [], [], [], [[b"\x01", b"\x01"]], [[b"\x01", NEW_DELEGATION]]]],
        [[PAYER, b"\x01", b"\x05", NEW_DELEGATION, [[SLOT_1, b"\x07"]]], DELEGATED_ACCOUNT],
    ),
    "delegation cleared": (
        [[DELEGATED, [], [], [], [[b"\x01", b"\x02"]], [[b"\x01", b""]]]],
        [PAYER_ACCOUNT, [DELEGATED, b"\x02", b"", b"", SLOTS]],
    ),
}


@pytest.mark.parametrize(("bal", "after"), FORMS.values(), ids=FORMS.keys())
def test_state_after_a_list(bal: list[Any], after: list[Any]) -> None:
    expected = rlp.encode(after)
    result = blocks.apply_block_access_list(BEFORE, rlp.encode(bal))
    assert result == (state.state_root(expected), expected)


def test_list_out_of_form() -> None:
    # The list names an address twice, so the check of its form rejects it.
    bal = rlp.encode(
        [
            [PAYER, [], [], [[b"\x01", b""]], [], []],
            [PAYER, [], [], [[b"\x01", b"\x03"]], [], []],
        ]
    )
    message = (
        "block access list invalid: "
        "EthLib.Execution.Blocks.BlockAccessList.Error.accountsNotAscending\n"
        "  #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]"
    )
    with raises(BlockError, message):
        blocks.check_block_access_list("glamsterdam", bal, 30_000_000)
    # The list still applies: its first entry deletes the account, and its second one pays it.
    # The storage went with the account, so it does not come back.
    _, after = blocks.apply_block_access_list(BEFORE, bal)
    assert rlp.decode(after) == [[PAYER, b"", b"\x03", b"", []], DELEGATED_ACCOUNT]


@pytest.mark.parametrize(
    ("accounts", "bal", "code", "message"),
    [
        (b"\x80", b"\xc0", 0, "state is not an RLP list"),
        (
            BEFORE,
            b"\x80",
            10,
            "block access list rejected: EthLib.Serialization.Rlp.RlpError.bytesAsList",
        ),
    ],
    ids=["state", "list"],
)
def test_input_that_does_not_read(accounts: bytes, bal: bytes, code: int, message: str) -> None:
    with raises(BlockError, message) as error:
        blocks.apply_block_access_list(accounts, bal)
    assert error.value.code == code
