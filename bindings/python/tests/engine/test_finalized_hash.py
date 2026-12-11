"""The finalized block hash of a forkchoice update, on the store of a fork choice case."""

from pathlib import Path

import pytest
from ruamel.yaml import YAML

from ethlib import consensus, engine
from ethlib.consensus import ForkChoiceStep
from ethlib.networking import snappy
from raising import raises

_CONSENSUS = Path(__file__).resolve().parents[4] / "tests" / "consensus"

# Each case finalizes a later block than its anchor, whose hash differs from that of the anchor.
# Before Gloas every block of this case names its own payload.
WITHHOLDING = "fork_choice/withholding/pyspec_tests/withholding_attack"
# The withholding case delivers no payload at Gloas, so every bid there names one parent hash.
# This case delivers payloads before it finalizes, so its finalized bid names another one.
DEPOSIT = (
    "fork_choice/deposit_with_reorg/pyspec_tests/"
    "new_validator_deposit_with_multiple_epoch_transitions"
)
CASES = {"bellatrix": WITHHOLDING, "capella": WITHHOLDING, "deneb": WITHHOLDING, "gloas": DEPOSIT}

# The directory of the case of each fork, with PQ from the vectors of its branch.
DIRS = {
    **{fork: _CONSENSUS / "fork_choice" / "minimal" / fork / case for fork, case in CASES.items()},
    "pq": _CONSENSUS / "pq" / "minimal" / "pq" / WITHHOLDING,
}

# The name of each fork in EthLib, by its name in the cases.
NAMES = {
    "bellatrix": "bellatrix",
    "capella": "shapella",
    "deneb": "dencun",
    "gloas": "glamsterdam",
    "pq": "pq",
}

_YAML = YAML(typ="safe")


def _read(fork: str, name: str) -> bytes:
    """The bytes of an SSZ file of the case, without the Snappy framing."""
    return snappy.decompress((DIRS[fork] / f"{name}.ssz_snappy").read_bytes())


def _offset(data: bytes, at: int) -> int:
    return int.from_bytes(data[at : at + 4], "little")


def _steps(fork: str) -> tuple[list[ForkChoiceStep], bytes]:
    """The ticks, blocks and attestations of the case, and its last finalized root."""
    steps: list[ForkChoiceStep] = []
    finalized = b""
    for step in _YAML.load((DIRS[fork] / "steps.yaml").read_text()):
        if "tick" in step:
            steps.append(("tick", step["tick"]))
        elif "checks" in step:
            if "finalized_checkpoint" in step["checks"]:
                root = step["checks"]["finalized_checkpoint"]["root"]
                finalized = bytes.fromhex(root.removeprefix("0x"))
        else:
            # A block step also says that the block is valid, which every one of them is.
            (kind,) = step.keys() - {"valid"}
            steps.append((kind, _read(fork, step[kind])))
    return steps, finalized


def _hash_in_block(fork: str, signed: bytes, block: int | None = None) -> bytes:
    """The hash that the update names, read out of a block by the offsets of its SSZ."""
    # A signed block opens with the offset of the block; a block alone starts at 0.
    block = _offset(signed, 0) if block is None else block
    # The body follows the slot, the proposer index, two roots and its own offset.
    body = block + _offset(signed, block + 8 + 8 + 32 + 32)
    # Before the variable part of the body come its fixed fields and offsets.
    # They are the RANDAO reveal, the Eth1 data, the graffiti, 5 offsets and the sync aggregate.
    # The minimal sync committee has 32 members, so its bits take 4 bytes.
    fixed = 96 + 72 + 32 + 5 * 4 + 4 + 96
    if fork == "gloas":
        # The offset of the changes of withdrawal credentials comes first, then that of the bid.
        bid = body + _offset(signed, body + fixed + 4)
        # The signed bid opens with the offset of the bid, whose parent block hash comes first.
        message = bid + _offset(signed, bid)
        return signed[message : message + 32]
    payload = body + _offset(signed, body + fixed)
    # The block hash follows 12 fields of the payload.
    # They are 4 of 32 bytes, an address, a bloom, 4 numbers, an offset and a fee.
    block_hash = payload + 32 + 20 + 32 + 32 + 256 + 32 + 4 * 8 + 4 + 32
    return signed[block_hash : block_hash + 32]


def finalized_hash(fork: str, steps: list[ForkChoiceStep]) -> bytes:
    """The finalized block hash of the store after the steps of the case."""
    return engine.finalized_execution_block_hash(
        "minimal", NAMES[fork], _read(fork, "anchor_state"), _read(fork, "anchor_block"), steps
    )


@pytest.mark.parametrize("fork", sorted(CASES))
def test_finalized_block(fork: str) -> None:
    # Before Gloas the hash is that of the payload of the finalized block.
    # From Gloas it is the parent block hash in the bid of the finalized block.
    steps, root = _steps(fork)
    want = _hash_in_block(fork, _read(fork, f"block_0x{root.hex()}"))
    # The anchor names another hash, so the store must read the finalized block itself.
    assert want != _hash_in_block(fork, _read(fork, "anchor_block"), 0)
    assert finalized_hash(fork, steps) == want


def test_finalized_block_at_pq() -> None:
    # The case delivers no payload, so every bid, that of the anchor too, names one parent hash.
    # A store that drops every block gives the same hash.
    # So this checks only that the export answers at PQ, with the hash of the bid of the block.
    # The leanXMSS check is tested through the forkchoice update of a proposer.
    # No PQ case yet delivers a payload before it finalizes, which a sharper test would need.
    steps, root = _steps("pq")
    signed = _read("pq", f"block_0x{root.hex()}")
    # The offsets of the PQ body differ from those of Gloas, so the bid is read from its JSON.
    block = consensus.api_json("minimal", "pq", "SignedBeaconBlock", signed)
    bid = block["message"]["body"]["signed_execution_payload_bid"]["message"]
    assert finalized_hash("pq", steps) == bytes.fromhex(bid["parent_block_hash"].removeprefix("0x"))


def test_anchor_before_any_block() -> None:
    # The store finalizes its anchor block, whose payload is empty in this case.
    assert finalized_hash("bellatrix", []) == bytes(32)


@pytest.mark.parametrize("fork", ["phase0", "altair"])
def test_fork_before_bellatrix(fork: str) -> None:
    with raises(consensus.ForkChoiceError, f"no execution block hash at {fork}") as info:
        engine.finalized_execution_block_hash("minimal", fork, b"", b"", [])
    assert info.value.code == 0
