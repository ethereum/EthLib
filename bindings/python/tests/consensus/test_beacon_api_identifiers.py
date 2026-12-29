"""The identifiers of the Beacon API, resolved against the store of a fork choice case."""

import functools
from pathlib import Path
from typing import Any

import pytest

from ethlib import consensus
from json_values import as_str
from records import conforms

from .containers import FORKS
from .test_fork_choice import _hex, _inputs, _load, _read

# A Capella case whose store finalizes epoch 3 and justifies epoch 4, with its head at slot 43.
CASE = (
    Path(__file__).resolve().parents[4]
    / "tests/consensus/fork_choice/minimal/capella/fork_choice/withholding/pyspec_tests"
    / "withholding_attack"
)
FORK = FORKS["capella"]
# The block at slot 37 on the chain of the head, by its file name; that chain skips slots 38 to 40.
BLOCK_AT_37 = "0x482d10d4d2d90c63b067e573bb11911f0ad852b625f03542695d63fe3fbc6719"


@functools.cache
def _checks() -> dict[str, Any]:
    """The checks of the last step of the case: its head and its checkpoints."""
    return _load(CASE / "steps.yaml")[-1]["checks"]


def _resolve(*queries: consensus.ApiQuery) -> list[consensus.ApiAnswer]:
    """The answer to each query, against the store after every step of the case."""
    steps = [step for raw in _load(CASE / "steps.yaml") for step in _inputs(CASE, raw)]
    return consensus.api_resolve(
        "minimal",
        FORK,
        _read(CASE, "anchor_state"),
        _read(CASE, "anchor_block"),
        steps,
        list(queries),
    )


def _found(*queries: consensus.ApiQuery) -> list[consensus.ApiRead | None]:
    """What each query names, which must be found or be None."""
    answers = _resolve(*queries)
    found: list[consensus.ApiRead | None] = []
    for answer in answers:
        assert answer[0] == "found", answers
        found.append(answer[1])
    assert all(read is None or conforms(read, consensus.ApiRead) for read in found), found
    return found


def _named(root: bytes, slot: int, finalized: bool, index: int | None = None) -> dict[str, Any]:
    """The answer for a block, or for a state without its root."""
    return {"root": root, "slot": slot, "finalized": finalized, "index": index}


def _block_part(read: consensus.ApiRead | None) -> dict[str, Any] | None:
    """The answer without the root of the state, which only a state query gives."""
    if read is None:
        return None
    return {key: value for key, value in read.items() if key != "state_root"}


def _chain_to(root: str) -> list[bytes]:
    """The signed blocks of the case on the chain of a block, from the first after the anchor."""
    blocks: list[bytes] = []
    while (CASE / f"block_{root}.ssz_snappy").exists():
        signed = _read(CASE, f"block_{root}")
        blocks.append(signed)
        block = consensus.api_json("minimal", FORK, "SignedBeaconBlock", signed)
        root = as_str(block, "message", "parent_root")
    return blocks[::-1]


def _state_root(state: bytes) -> bytes:
    """The root of a state, by the state root query of the Beacon API."""
    return _hex(as_str(consensus.api_state_query("minimal", FORK, state, "root"), "data", "root"))


@functools.cache
def _anchor() -> dict[str, Any]:
    """The JSON of the anchor block and of the anchor state."""
    block = consensus.api_json("minimal", FORK, "BeaconBlock", _read(CASE, "anchor_block"))
    state = consensus.api_json("minimal", FORK, "BeaconState", _read(CASE, "anchor_state"))
    return {"block": block, "state": state}


def test_words_and_slots():
    checks = _checks()
    head = _hex(checks["head"]["root"])
    slot = checks["head"]["slot"]
    finalized = _hex(checks["finalized_checkpoint"]["root"])
    justified = _hex(checks["justified_checkpoint"]["root"])
    answers = _found(
        ("block", "head"),
        ("block", str(slot)),
        ("block", "0x" + head.hex().upper()),
        ("state", "head"),
        ("block", "finalized"),
        ("state", "justified"),
    )
    assert [_block_part(answer) for answer in answers[:4]] == [_named(head, slot, False)] * 4
    # A block query gives no state root, and a state query gives the root of its state.
    assert answers[0] is not None and answers[0]["state_root"] is None
    assert answers[3] is not None and answers[3]["state_root"] is not None
    # The finalized block is reported finalized, and the justified one, after it, is not.
    finalized_block, justified_block = answers[4], answers[5]
    assert finalized_block is not None
    assert finalized_block["root"] == finalized
    assert finalized_block["finalized"] is True
    assert justified_block is not None
    assert justified_block["root"] == justified
    assert justified_block["finalized"] is False


def test_genesis():
    # The anchor of the case is the genesis block, an ancestor of the finalized block.
    anchor = _anchor()["block"]
    assert anchor["slot"] == "0"
    genesis, by_slot, by_state_root = _found(
        ("block", "genesis"), ("block", "0"), ("state", anchor["state_root"])
    )
    assert genesis is not None
    assert genesis["slot"] == 0
    assert genesis["finalized"] is True
    assert by_slot == genesis
    assert by_state_root is not None
    assert _block_part(by_state_root) == _block_part(genesis)
    assert by_state_root["state_root"] == _hex(anchor["state_root"])


def test_states_after_empty_slots():
    block = _hex(BLOCK_AT_37)
    at_block, at_38, at_40, block_at_38 = _found(
        ("state", "37"), ("state", "38"), ("state", "40"), ("block", "38")
    )
    # The state after block 37, from the anchor state and the blocks of its chain.
    after_37 = consensus.state_transitions(
        "minimal", FORK, _read(CASE, "anchor_state"), _chain_to(BLOCK_AT_37)
    )
    signed = _read(CASE, f"block_{BLOCK_AT_37}")
    block_json = consensus.api_json("minimal", FORK, "SignedBeaconBlock", signed)
    assert _state_root(after_37) == _hex(as_str(block_json, "message", "state_root"))
    assert at_block == {**_named(block, 37, False), "state_root": _state_root(after_37)}
    # A slot with no block names no block, and the state after the block before it, at the slot.
    assert block_at_38 is None
    after_38 = consensus.process_slots("minimal", FORK, after_37, 1)
    assert at_38 == {**_named(block, 38, False), "state_root": _state_root(after_38)}
    # Slot 40 starts epoch 5, so its state also went through the epoch transition.
    after_40 = consensus.process_slots("minimal", FORK, after_37, 3)
    assert at_40 == {**_named(block, 40, False), "state_root": _state_root(after_40)}


def test_validators():
    pubkey = _anchor()["state"]["validators"][3]["pubkey"]
    count = len(_anchor()["state"]["validators"])
    answers = _found(
        ("validator", "head", "0"),
        ("validator", "head", pubkey),
        ("validator", "head", str(count - 1)),
        ("validator", "head", str(count)),
        ("validator", "head", "0x" + "00" * 48),
    )
    assert [answer and answer["index"] for answer in answers] == [0, 3, count - 1, None, None]
    assert answers[0] is not None and answers[0]["state_root"] is not None


def test_names_of_nothing():
    # Each identifier is well formed, and the store holds nothing that it names.
    # Slot 44 is after the head, at slot 43, so it names no state yet.
    assert _found(
        ("block", "0x" + "00" * 32),
        ("state", "0x" + "00" * 32),
        ("block", "18446744073709551615"),
        ("state", "44"),
    ) == [None, None, None, None]


@pytest.mark.parametrize(
    "query, message",
    [
        pytest.param(("state", "current"), "Invalid state ID: current", id="state-word"),
        pytest.param(("block", "justified"), "Invalid block ID: justified", id="block-justified"),
        pytest.param(("block", "01"), "Invalid block ID: 01", id="leading-zero"),
        pytest.param(("block", "-1"), "Invalid block ID: -1", id="sign"),
        pytest.param(
            ("block", "18446744073709551616"),
            "Invalid block ID: 18446744073709551616",
            id="slot-overflow",
        ),
        pytest.param(("block", "0x" + "00" * 31), "Invalid block ID: 0x" + "00" * 31, id="short"),
        pytest.param(("block", "0X" + "00" * 32), "Invalid block ID: 0X" + "00" * 32, id="0X"),
        pytest.param(
            ("validator", "head", "0x" + "00" * 32),
            "Invalid validator ID: 0x" + "00" * 32,
            id="validator-root",
        ),
        pytest.param(("validator", "now", "0"), "Invalid state ID: now", id="validator-state"),
    ],
)
def test_texts_that_name_nothing(query, message):
    assert _resolve(query) == [("refused", 400, message)]
