"""The status of a Gloas Builder API request that submits a full signed beacon block."""

from pathlib import Path

from ethlib import consensus
from ethlib.errors import SszError
from ethlib.networking import snappy
from raising import raises

# A valid Gloas block of the sanity vectors, on its state before it.
CASE = (
    Path(__file__).resolve().parents[4]
    / "tests"
    / "consensus"
    / "transition"
    / "minimal"
    / "gloas"
    / "sanity"
    / "blocks"
    / "pyspec_tests"
    / "missed_payload_next_block_with_withdrawals_satisfying_payload"
)


def _read(name: str) -> bytes:
    return snappy.decompress((CASE / name).read_bytes())


STATE = _read("pre.ssz_snappy")
BLOCK = _read("blocks_0.ssz_snappy")


def test_valid_block() -> None:
    """A block that passes the transition from the builder's state gets 202."""
    assert consensus.submit_signed_block_status("minimal", "glamsterdam", STATE, BLOCK) == 202


def test_bad_signature() -> None:
    """A changed byte of the signature fails the proposer check of the transition."""
    # A signed block is the offset of its message and its signature, then the message.
    block = bytearray(BLOCK)
    block[4] ^= 1
    assert (
        consensus.submit_signed_block_status("minimal", "glamsterdam", STATE, bytes(block)) == 400
    )


def test_before_gloas() -> None:
    """The full block submission starts at Gloas."""
    with raises(SszError, "no full block submission before Gloas, at bellatrix") as error:
        consensus.submit_signed_block_status("minimal", "bellatrix", STATE, BLOCK)
    assert error.value.code == 0
