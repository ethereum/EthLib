"""The forkchoice update of an honest proposer from Gloas, on the store of a fork choice case."""

from pathlib import Path
from typing import Any

import pytest

from ethlib import consensus, engine
from ethlib.consensus import ForkChoiceStep
from ethlib.networking import snappy
from raising import raises

PROPOSER_ERROR = engine.ProposerError

_CONSENSUS = Path(__file__).resolve().parents[4] / "tests" / "consensus"

# The minimal cases of each fork: Gloas from a release, PQ from the vectors of its branch.
FILES = {"gloas": _CONSENSUS / "fork_choice" / "minimal", "pq": _CONSENSUS / "pq" / "minimal"}

# The case holds a block of slot 1 and its payload, both valid.
CASE = "fork_choice/on_execution_payload_envelope/pyspec_tests/on_execution_payload_envelope_valid"

# A minimal slot lasts 6 seconds.
SECONDS_PER_SLOT = 6

SAFE = bytes([0x0A]) * 32
FEE_RECIPIENT = bytes([0xFE]) * 20
GAS_LIMIT = 60_000_000

EMPTY, FULL, PENDING = 0, 1, 2

# The name of each fork in EthLib, by its name in the cases.
NAMES = {"gloas": "glamsterdam", "pq": "pq"}


def _read(fork: str, name: str) -> bytes:
    """The bytes of an SSZ file of the case, without the Snappy framing."""
    return snappy.decompress((FILES[fork] / fork / CASE / f"{name}.ssz_snappy").read_bytes())


def _file(fork: str, kind: str) -> str:
    """The name of the one file of a kind in the case, which ends with the root of its content."""
    (path,) = (FILES[fork] / fork / CASE).glob(f"{kind}_0x*.ssz_snappy")
    return path.name.removesuffix(".ssz_snappy")


def block_root(fork: str) -> str:
    """The root of the block of the case, as hex text that starts with 0x."""
    return _file(fork, "block").removeprefix("block_")


def _offset(data: bytes, at: int) -> int:
    return int.from_bytes(data[at : at + 4], "little")


def payload_hashes(fork: str) -> tuple[bytes, bytes]:
    """The parent hash and the block hash of the payload of the case."""
    signed = _read(fork, _file(fork, "execution_payload_envelope"))
    # The signed envelope opens with the offset of the envelope.
    # The envelope opens with the offset of the payload.
    message = _offset(signed, 0)
    payload = message + _offset(signed, message)
    # The parent hash opens the payload.
    # The block hash follows 12 fields.
    # They are 4 of 32 bytes, an address, a bloom, 4 numbers, an offset and a fee.
    block_hash = payload + 32 + 20 + 32 + 32 + 256 + 32 + 4 * 8 + 4 + 32
    return signed[payload : payload + 32], signed[block_hash : block_hash + 32]


def steps(
    fork: str, envelope: bool = True, tick: int = 2 * SECONDS_PER_SLOT
) -> list[ForkChoiceStep]:
    """The block of slot 1, its payload if asked, then a tick to a later slot."""
    taken: list[ForkChoiceStep] = [
        ("tick", SECONDS_PER_SLOT),
        ("block", _read(fork, _file(fork, "block"))),
    ]
    if envelope:
        taken.append(("execution_payload", _read(fork, _file(fork, "execution_payload_envelope"))))
    return [*taken, ("tick", tick)]


def proposer_state(fork: str, slot: int = 2) -> bytes:
    """The state after the block of slot 1, moved on to the slot of the proposal."""
    anchor = _read(fork, "anchor_state")
    after = consensus.state_transition(
        "minimal", NAMES[fork], anchor, _read(fork, _file(fork, "block"))
    )
    return consensus.process_slots("minimal", NAMES[fork], after, slot - 1)


def prepare(
    fork: str,
    status: int,
    state: bytes | None = None,
    taken: list[ForkChoiceStep] | None = None,
    root: bytes | None = None,
    custody_columns: bytes | None = None,
    *,
    verify: bool = True,
) -> dict[str, Any]:
    """The update of a proposer on the store of the case, with the defaults of the case."""
    return engine.prepare_execution_payload_gloas(
        "minimal",
        NAMES[fork],
        _read(fork, "anchor_state"),
        _read(fork, "anchor_block"),
        steps(fork) if taken is None else taken,
        bytes.fromhex(block_root(fork)[2:]) if root is None else root,
        status,
        proposer_state(fork) if state is None else state,
        SAFE,
        FEE_RECIPIENT,
        GAS_LIMIT,
        custody_columns,
        verify,
    )


def _hex(data: bytes) -> str:
    return "0x" + data.hex()


def check_update(fork: str, update: dict[str, Any], head: bytes) -> None:
    """Compare an update with the values worked out from the guide, and the length of the mix."""
    genesis_time = int.from_bytes(_read(fork, "anchor_state")[:8], "little")
    # The store finalizes only its anchor, so the export of a store gives the hash of that block.
    # That export is checked against block files in `test_finalized_hash.py`.
    finalized = engine.finalized_execution_block_hash(
        "minimal",
        NAMES[fork],
        _read(fork, "anchor_state"),
        _read(fork, "anchor_block"),
        steps(fork),
    )
    assert update["forkchoiceState"] == {
        "headBlockHash": _hex(head),
        "safeBlockHash": _hex(SAFE),
        "finalizedBlockHash": _hex(finalized),
    }
    attributes = update["payloadAttributes"]
    assert attributes["timestamp"] == hex(genesis_time + 2 * SECONDS_PER_SLOT)
    assert len(bytes.fromhex(attributes["prevRandao"][2:])) == 32
    assert attributes["suggestedFeeRecipient"] == _hex(FEE_RECIPIENT)
    # No validator and no builder of the case can withdraw.
    assert attributes["withdrawals"] == []
    # The latest block header of the state is the block of slot 1.
    assert attributes["parentBeaconBlockRoot"] == block_root(fork)
    assert attributes["slotNumber"] == hex(2)
    assert attributes["targetGasLimit"] == hex(GAS_LIMIT)
    assert update["custodyColumns"] is None


@pytest.mark.parametrize("fork", sorted(FILES))
def test_full_parent(fork: str) -> None:
    # The payload of the block of the previous slot is verified.
    # No member of the payload timeliness committee voted against it.
    _, block_hash = payload_hashes(fork)
    check_update(fork, prepare(fork, FULL), block_hash)


@pytest.mark.parametrize("fork", sorted(FILES))
def test_empty_parent(fork: str) -> None:
    parent_hash, _ = payload_hashes(fork)
    check_update(fork, prepare(fork, EMPTY), parent_hash)


def test_pq_checks_verify_leanxmss() -> None:
    # The checks verify the leanXMSS signature of the PQ block, so a changed byte drops the block.
    # Without the checks the store keeps it.
    signed = bytearray(_read("pq", _file("pq", "block")))
    # The signature has a fixed size, so it starts right after the 4-byte offset of the block.
    signed[4] ^= 1
    taken: list[ForkChoiceStep] = [
        ("tick", SECONDS_PER_SLOT),
        ("block", bytes(signed)),
        ("tick", 2 * SECONDS_PER_SLOT),
    ]
    message = f"fork choice: no known block has root {block_root('pq')}"
    with raises(PROPOSER_ERROR, message) as info:
        prepare("pq", EMPTY, taken=taken)
    assert info.value.code == 15
    parent_hash, _ = payload_hashes("pq")
    check_update("pq", prepare("pq", EMPTY, taken=taken, verify=False), parent_hash)


def test_custody_columns() -> None:
    bits = consensus.get_custody_column_bits(1, 4, "minimal")
    assert prepare("gloas", FULL, custody_columns=bits)["custodyColumns"] == _hex(bits)


def test_pending_head() -> None:
    message = f"fork choice: the node of the block {block_root('gloas')} is pending"
    with raises(PROPOSER_ERROR, message) as info:
        prepare("gloas", PENDING)
    assert info.value.code == 15


def test_unknown_head() -> None:
    message = f"fork choice: no known block has root 0x{bytes(32).hex()}"
    with raises(PROPOSER_ERROR, message) as info:
        prepare("gloas", FULL, root=bytes(32))
    assert info.value.code == 15


def test_full_head_without_its_payload() -> None:
    # Two slots later, a full head is followed whatever the committee says, but the store lacks it.
    message = f"fork choice: the payload of the block {block_root('gloas')} is not verified"
    with raises(PROPOSER_ERROR, message) as info:
        prepare(
            "gloas", FULL, proposer_state("gloas", 3), steps("gloas", False, 3 * SECONDS_PER_SLOT)
        )
    assert info.value.code == 15


@pytest.mark.parametrize("fork", ["bellatrix", "fusaka"])
def test_fork_without_this_preparation(fork: str) -> None:
    with raises(PROPOSER_ERROR, f"no payload preparation on a store at {fork}") as info:
        engine.prepare_execution_payload_gloas(
            "minimal", fork, b"", b"", [], bytes(32), EMPTY, b"", SAFE, FEE_RECIPIENT, 0
        )
    assert info.value.code == 0


def test_unknown_payload_status() -> None:
    with raises(PROPOSER_ERROR, "a payload status is 0, 1 or 2") as info:
        prepare("gloas", 3)
    assert info.value.code == 0


@pytest.mark.parametrize(
    ("root", "safe", "fee", "custody", "message"),
    [
        (bytes(31), SAFE, FEE_RECIPIENT, None, "Err.scope 32 31"),
        (bytes(32), SAFE[:31], FEE_RECIPIENT, None, "Err.scope 32 31"),
        (bytes(32), SAFE, FEE_RECIPIENT[:19], None, "Err.scope 20 19"),
        (bytes(32), SAFE, FEE_RECIPIENT, bytes(15), "Err.scope 16 15"),
        (bytes(32), SAFE, FEE_RECIPIENT, bytes(17), "Err.scope 16 17"),
    ],
    ids=["head", "safe", "fee recipient", "short custody", "long custody"],
)
def test_input_of_the_wrong_length(
    root: bytes, safe: bytes, fee: bytes, custody: bytes | None, message: str
) -> None:
    with raises(PROPOSER_ERROR, f"input rejected: EthLib.Serialization.Ssz.{message}") as info:
        engine.prepare_execution_payload_gloas(
            "minimal",
            "glamsterdam",
            _read("gloas", "anchor_state"),
            _read("gloas", "anchor_block"),
            [],
            root,
            EMPTY,
            proposer_state("gloas"),
            safe,
            fee,
            GAS_LIMIT,
            custody,
        )
    assert info.value.code == 0


def test_state_that_does_not_decode() -> None:
    with raises(
        PROPOSER_ERROR, "input rejected: EthLib.Serialization.Ssz.Err.scopeTooSmall 14405 0"
    ) as info:
        prepare("gloas", EMPTY, b"")
    assert info.value.code == 0
