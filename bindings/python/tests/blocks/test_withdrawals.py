"""Withdrawals against the Shanghai blockchain tests of execution-specs."""

from pathlib import Path

import pytest

import json_values
from ethlib import JsonValue
from ethlib.serialization import rlp
from ethlib.state import StateError, state_root, withdrawals_root
from json_values import as_object, as_str, load
from raising import raises
from rlp_items import as_bytes, as_int, as_list

_REPO = Path(__file__).resolve().parents[4]
_CASES_FILE = _REPO / "tests" / "execution" / "blocks" / "withdrawals.json"
CASES = [as_object(case) for case in json_values.as_list(load(_CASES_FILE))]


def _scalar(value: str) -> bytes:
    number = int(value, 16)
    return number.to_bytes((number.bit_length() + 7) // 8, "big")


def _state(pre: JsonValue) -> bytes:
    """The RLP input of the state export: each account as address, nonce, balance, code, storage."""
    accounts: list[rlp.Item] = []
    for address, account in as_object(pre).items():
        storage: list[rlp.Item] = [
            [int(key, 16).to_bytes(32, "big"), _scalar(as_str(value))]
            for key, value in as_object(account, "storage").items()
        ]
        accounts.append(
            [
                bytes.fromhex(address[2:]),
                _scalar(as_str(account, "nonce")),
                _scalar(as_str(account, "balance")),
                bytes.fromhex(as_str(account, "code")[2:]),
                storage,
            ]
        )
    return rlp.encode(accounts)


def _case_id(case: dict[str, JsonValue]) -> str:
    return as_str(case, "test").split("::")[-1][:90]


@pytest.mark.parametrize("case", CASES, ids=[_case_id(c) for c in CASES])
def test_withdrawals_post_state(case: dict[str, JsonValue]) -> None:
    state = _state(case["pre"])
    # The state before the block has the root of the genesis header.
    assert state_root(state) == bytes.fromhex(as_str(case, "preStateRoot"))
    # A block with withdrawals and no transaction has the root of its header after them.
    block = bytes.fromhex(as_str(case, "rlp"))
    post_state_root = bytes.fromhex(as_str(case, "postStateRoot"))
    assert withdrawals_root("shapella", state, block) == post_state_root


def test_cases_cover_the_edges() -> None:
    blocks = [as_list(rlp.decode(bytes.fromhex(as_str(c, "rlp")))) for c in CASES]
    withdrawals = [[as_list(w) for w in as_list(b[3])] for b in blocks]
    amounts = [as_int(w[3]) for ws in withdrawals for w in ws]
    # Zero amounts, the largest amount, and an address with many withdrawals all appear.
    assert 0 in amounts and 2**64 - 1 in amounts
    assert any(len(ws) != len({as_bytes(w[2]) for w in ws}) for ws in withdrawals)


def test_withdrawals_change_the_root() -> None:
    case = next(c for c in CASES if as_list(rlp.decode(bytes.fromhex(as_str(c, "rlp"))))[3])
    state = _state(case["pre"])
    block = bytes.fromhex(as_str(case, "rlp"))
    assert withdrawals_root("shapella", state, block) != state_root(state)


def test_shapella_block_rejected_at_paris() -> None:
    # A Paris block has no withdrawals field, so a Shapella block does not decode at Paris.
    case = CASES[0]
    with raises(
        StateError, "block rejected: EthLib.Serialization.Rlp.RlpError.wrongFieldCount 3 4"
    ) as error:
        withdrawals_root("paris", _state(case["pre"]), bytes.fromhex(as_str(case, "rlp")))
    assert error.value.code == 0


def test_fork_before_shapella_rejected() -> None:
    # A Paris block decodes at Paris, but Paris has no withdrawals.
    blocks = json_values.as_list(load(_CASES_FILE.parent / "blockchain_tests.json"))
    paris = next(c for c in blocks if as_object(c)["network"] == "Paris")
    block = bytes.fromhex(as_str(paris, "rlp"))
    with raises(StateError, "the fork is before Shapella") as error:
        withdrawals_root("paris", _state(CASES[0]["pre"]), block)
    assert error.value.code == 0
