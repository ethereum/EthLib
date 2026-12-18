"""The header proofs of history files, against the roots that a verifier trusts."""

# The proofs are the headers with proof of mainnet that header_proofs pins from portal-spec-tests.
# Their Portal text says each proof ties its header to the canonical chain, so each must pass.
# The epoch roots and the accumulator root are those of EIP-7643, which eip7643 pins.
# The refused cases change one byte or one argument of an accepted one.

from pathlib import Path

import pytest

import archives
from e2store_files import rlp, scalar
from ethlib.errors import HeaderProofError
from ethlib.execution.history import (
    EreProof,
    HistoryRoots,
    check_epoch_root,
    check_mainnet_epoch_roots,
    decode_e2hs,
    decode_era1,
    frozen_accumulator_root,
    verify_e2hs_proof,
    verify_ere_proof,
    verify_header_proof,
)
from ethlib.networking import snappy
from ethlib.serialization.ssz import merkleize_chunks
from json_values import as_str
from raising import raises, raises_shape
from yaml_values import load

HERE = Path(__file__).parent
PROOFS = HERE / "header_proofs"
EIP = HERE / "eip7643" / "eip-7643.md.txt"

E2HS_ARCHIVE = "e2hs/mainnet-00000-a6860fef"
ERA1_ARCHIVE = "era1/mainnet-00000-5ec1ffb8"

# The Pre-PoS Root of EIP-7643.
ACCUMULATOR_ROOT = "ec8e040fd6c557b41ca8ddd38f7e9d58a9281918dc92bdb72342a38fb085e701"

# The proof types of the ere document.
ACCUMULATOR, HISTORICAL_ROOTS, CAPELLA, DENEB = 0, 1, 2, 3

# Mainnet froze its historical roots at Capella, after 758 periods.
CAPELLA_PERIOD = 758
SLOTS_PER_PERIOD = 8192


def _epoch_roots() -> list[bytes]:
    """The 1897 epoch roots that the test cases of EIP-7643 list, in order."""
    roots: list[bytes] = []
    for line in EIP.read_text(encoding="utf-8").splitlines():
        epoch, sep, root = line.partition(",0x")
        if sep and epoch.isdigit():
            assert int(epoch) == len(roots)
            roots.append(bytes.fromhex(root))
    return roots


def _header_with_proof(number: int) -> tuple[bytes, bytes]:
    """The header and the proof of a pinned block: the SSZ of a container of two byte lists."""
    content = bytes.fromhex(as_str(load(PROOFS / f"{number}.yaml"), "content_value")[2:])
    header_at = int.from_bytes(content[0:4], "little")
    proof_at = int.from_bytes(content[4:8], "little")
    return content[header_at:proof_at], content[proof_at:]


def _chunks(data: bytes) -> list[bytes]:
    return [data[i : i + 32] for i in range(0, len(data), 32)]


def _historical_roots() -> list[bytes]:
    """Historical roots of mainnet: the root of the pinned batch at its period, zero elsewhere."""
    batch = (PROOFS / "beacon_data" / "15537394" / "historical_batch.ssz").read_bytes()
    # A batch is two vectors of 8192 roots, the block roots then the state roots.
    half = len(batch) // 2
    root = merkleize_chunks(
        [merkleize_chunks(_chunks(batch[:half])), merkleize_chunks(_chunks(batch[half:]))]
    )
    roots = [bytes(32)] * CAPELLA_PERIOD
    # The proof of block 15537394 is at slot 4700013, so in period 573.
    roots[4700013 // SLOTS_PER_PERIOD] = root
    return roots


def _block_summary_roots() -> list[bytes]:
    """The block summary root of each historical summary of mainnet, up to slot 11476992."""
    summaries = (PROOFS / "beacon_data" / "historical_summaries_at_slot_11476992.ssz").read_bytes()
    # A summary is the block summary root, then the state summary root.
    return [summaries[i : i + 32] for i in range(0, len(summaries), 64)]


@pytest.fixture(scope="module")
def roots() -> HistoryRoots:
    return HistoryRoots(
        epoch_roots=_epoch_roots(),
        historical_roots=_historical_roots(),
        block_summary_roots=_block_summary_roots(),
    )


def _error(fault: str) -> str:
    return f"header proof rejected: EthLib.Execution.History.HeaderProofError.{fault}"


def _epoch_error(fault: str) -> str:
    return f"accumulator rejected: EthLib.Execution.History.HeaderProofError.{fault}"


def _roots_error(fault: str) -> str:
    return f"epoch roots rejected: EthLib.Execution.History.HeaderProofError.{fault}"


def _flip(data: bytes, at: int) -> bytes:
    return data[:at] + bytes([data[at] ^ 1]) + data[at + 1 :]


def test_epoch_roots_form_the_root_of_eip_7643() -> None:
    epochs = _epoch_roots()
    assert len(epochs) == 1897
    assert frozen_accumulator_root(epochs).hex() == ACCUMULATOR_ROOT


def test_one_epoch_root_less_changes_the_root() -> None:
    assert frozen_accumulator_root(_epoch_roots()[:-1]).hex() != ACCUMULATOR_ROOT


def test_mainnet_check_accepts_the_epoch_roots_of_eip_7643() -> None:
    check_mainnet_epoch_roots(_epoch_roots())


def test_mainnet_check_rejects_a_changed_epoch_root() -> None:
    epochs = _epoch_roots()
    epochs[5] = _flip(epochs[5], 0)
    actual = frozen_accumulator_root(epochs).hex()
    fault = f"accumulatorRoot (expected := 0x{ACCUMULATOR_ROOT}) (actual := 0x{actual})"
    with raises(HeaderProofError, _roots_error(fault)):
        check_mainnet_epoch_roots(epochs)


@pytest.mark.parametrize(
    ("number", "proof_type"),
    [
        (1000010, ACCUMULATOR),
        # The last block before the Merge.
        (15537393, ACCUMULATOR),
        # The first block after the Merge.
        (15537394, HISTORICAL_ROOTS),
        # The first block of Capella.
        (17034870, CAPELLA),
        # The first block of Deneb.
        (19426587, DENEB),
    ],
)
def test_pinned_proofs_pass(roots: HistoryRoots, number: int, proof_type: int) -> None:
    header, proof = _header_with_proof(number)
    verify_header_proof("mainnet", roots, header, proof_type, proof)


def test_proof_of_another_fork_is_rejected(roots: HistoryRoots) -> None:
    header, proof = _header_with_proof(19426587)
    expected = "EthLib.Execution.History.ProofType.historicalSummariesDeneb"
    actual = "EthLib.Execution.History.ProofType.historicalSummariesCapella"
    with raises(
        HeaderProofError, _error(f"proofType (expected := {expected}) (actual := {actual})")
    ):
        verify_header_proof("mainnet", roots, header, CAPELLA, proof)


def test_changed_accumulator_branch_is_rejected(roots: HistoryRoots) -> None:
    header, proof = _header_with_proof(1000010)
    with raises(HeaderProofError, _error("accumulatorBranch")):
        verify_header_proof("mainnet", roots, header, ACCUMULATOR, _flip(proof, 0))


def test_changed_execution_branch_is_rejected(roots: HistoryRoots) -> None:
    header, proof = _header_with_proof(17034870)
    # The execution branch follows 13 beacon nodes and the beacon block root.
    with raises(HeaderProofError, _error("executionBranch")):
        verify_header_proof("mainnet", roots, header, CAPELLA, _flip(proof, 14 * 32))


def test_changed_beacon_branch_is_rejected(roots: HistoryRoots) -> None:
    header, proof = _header_with_proof(17034870)
    with raises(HeaderProofError, _error("beaconBranch")):
        verify_header_proof("mainnet", roots, header, CAPELLA, _flip(proof, 0))


def test_missing_summary_is_rejected(roots: HistoryRoots) -> None:
    header, proof = _header_with_proof(19426587)
    short = HistoryRoots(
        epoch_roots=roots.epoch_roots,
        historical_roots=roots.historical_roots,
        block_summary_roots=list(roots.block_summary_roots)[:10],
    )
    # Slot 8626176 is in period 1053, the summary 295 after Capella.
    with raises(HeaderProofError, _error("noRoot (index := 295)")):
        verify_header_proof("mainnet", short, header, DENEB, proof)


def test_e2hs_form_of_a_capella_proof_passes(roots: HistoryRoots) -> None:
    header, proof = _header_with_proof(17034870)
    # The e2hs text writes the branch in the beacon block as a list after the slot.
    # Its offset is 13 * 32 + 32 + 4 + 8 = 460 bytes.
    fixed, branch, slot = proof[:448], proof[448:-8], proof[-8:]
    e2hs = fixed + (460).to_bytes(4, "little") + slot + branch
    verify_e2hs_proof("mainnet", roots, header, e2hs)
    # The vector form of the ere document does not read as the e2hs form.
    # The first 4 bytes of its branch, after the beacon block root, read as the offset, not 460.
    with raises_shape(
        HeaderProofError, _error("ssz (EthLib.Serialization.Ssz.Err.firstOffset 460 {n})")
    ):
        verify_e2hs_proof("mainnet", roots, header, proof)


def test_e2hs_branch_of_another_depth_is_rejected(roots: HistoryRoots) -> None:
    header, proof = _header_with_proof(17034870)
    fixed, branch, slot = proof[:448], proof[448:-8], proof[-8:]
    # A Deneb branch of 12 nodes for a Capella header.
    e2hs = fixed + (460).to_bytes(4, "little") + slot + branch + bytes(32)
    with raises(HeaderProofError, _error("branchLength (expected := 11) (actual := 12)")):
        verify_e2hs_proof("mainnet", roots, header, e2hs)


def test_epoch_root_of_another_epoch_is_rejected() -> None:
    epochs = _epoch_roots()
    check_epoch_root(epochs, 8192, epochs[1])
    fault = f"accumulator (expected := 0x{epochs[0].hex()}) (actual := 0x{epochs[1].hex()})"
    with raises(HeaderProofError, _epoch_error(fault)):
        check_epoch_root(epochs, 0, epochs[1])


def test_start_off_an_epoch_is_rejected() -> None:
    epochs = _epoch_roots()
    with raises(HeaderProofError, _epoch_error("startingNumber (number := 100)")):
        check_epoch_root(epochs, 100, epochs[0])


@pytest.mark.archive(E2HS_ARCHIVE)
def test_mainnet_e2hs_era_0(roots: HistoryRoots) -> None:
    e2hs = decode_e2hs(archives.download(E2HS_ARCHIVE).read_bytes())
    for block in e2hs.blocks:
        verify_e2hs_proof("mainnet", roots, block.header, block.proof)


def _proof_record(proof_type: int, proof: bytes) -> bytes:
    """The data of an ere Proof record: the RLP of the type and the object, in Snappy framing."""
    return snappy.encode_frames(rlp([scalar(proof_type), proof]))


def test_typed_ere_proof_passes(roots: HistoryRoots) -> None:
    header, proof = _header_with_proof(1000010)
    verify_ere_proof("mainnet", roots, header, EreProof(proof_type=ACCUMULATOR, proof=proof))


def test_ere_block_without_proof_is_rejected(roots: HistoryRoots) -> None:
    header, _ = _header_with_proof(1000010)
    with raises(HeaderProofError, _error("noProof")):
        verify_ere_proof("mainnet", roots, header, None)


def test_unread_proof_record_before_the_merge_is_read_and_checked(roots: HistoryRoots) -> None:
    # The reader leaves the record of block 0 unread; before the Merge it holds a typed proof.
    header, proof = _header_with_proof(1000010)
    record = _proof_record(ACCUMULATOR, proof)
    verify_ere_proof("mainnet", roots, header, EreProof(proof_type=None, proof=record))
    changed = _proof_record(ACCUMULATOR, _flip(proof, 0))
    with raises(HeaderProofError, _error("accumulatorBranch")):
        verify_ere_proof("mainnet", roots, header, EreProof(proof_type=None, proof=changed))


def test_unread_proof_record_on_a_proof_of_stake_network_is_rejected(roots: HistoryRoots) -> None:
    # Hoodi starts with proof of stake, so its block 0 has no proof to check.
    header, proof = _header_with_proof(1000010)
    record = _proof_record(ACCUMULATOR, proof)
    with raises(HeaderProofError, _error("genesis")):
        verify_ere_proof("hoodi", roots, header, EreProof(proof_type=None, proof=record))


@pytest.mark.archive(ERA1_ARCHIVE)
def test_mainnet_era1_era_0() -> None:
    era1 = decode_era1(archives.download(ERA1_ARCHIVE).read_bytes())
    check_epoch_root(_epoch_roots(), era1.starting_number, era1.accumulator)
