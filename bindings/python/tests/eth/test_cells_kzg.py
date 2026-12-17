"""The cell check of an eth/72 Cells response, against the pinned KZG vectors."""

from pathlib import Path

import pytest

import yaml_values
from ethlib.execution.network import EthWireError, verify_cells
from json_values import as_list, as_str
from raising import raises

# The cells, proofs and commitments come from the pinned vectors of tests/cryptography/kzg.
# The layout of a group comes from execution/eth.md of ethereum/devp2p at the pin.
KZG = Path(__file__).resolve().parents[4] / "tests" / "cryptography" / "kzg"


def _hex(text: str) -> bytes:
    return bytes.fromhex(text[2:])


def _blob(i: int) -> tuple[bytes, list[bytes], list[bytes], bytes]:
    # The blob, its 128 cells and cell proofs, and its commitment from blob_to_kzg_commitment.
    name = f"compute_cells_and_kzg_proofs_case_valid_{i}"
    data = yaml_values.load(KZG / "compute_cells_and_kzg_proofs" / name / "data.yaml")
    blob = _hex(as_str(data, "input", "blob"))
    cells, proofs = ([_hex(as_str(x)) for x in as_list(part)] for part in as_list(data, "output"))
    for case in sorted((KZG / "blob_to_kzg_commitment").glob("*_valid_*")):
        commitment_data = yaml_values.load(case / "data.yaml")
        if _hex(as_str(commitment_data, "input", "blob")) == blob:
            return blob, cells, proofs, _hex(as_str(commitment_data, "output"))
    raise LookupError(f"no commitment vector for the blob of {name}")


BLOBS = [_blob(2), _blob(3)]
COMMITMENTS = [commitment for _, _, _, commitment in BLOBS]
PROOFS = [proof for _, _, proofs, _ in BLOBS for proof in proofs]
INDICES = [0, 5, 64, 127]


def _mask(indices: list[int]) -> bytes:
    # EIP-8070 types the bitmap as a 128-bit number, read here in little-endian order.
    return sum(1 << i for i in indices).to_bytes(16, "little")


def _group(indices: list[int]) -> list[bytes]:
    # Blob after blob, and within a blob the marked indices in increasing order.
    return [cells[i] for _, cells, _, _ in BLOBS for i in indices]


def test_cells_of_the_blobs_pass() -> None:
    assert verify_cells(_mask(INDICES), [_group(INDICES)], [(COMMITMENTS, PROOFS)])


def test_one_cell_per_index_of_a_full_bitmap() -> None:
    every = list(range(128))
    assert verify_cells(_mask(every), [_group(every)], [(COMMITMENTS, PROOFS)])


def test_two_transactions() -> None:
    one = (COMMITMENTS[:1], PROOFS[:128])
    two = (COMMITMENTS[1:], PROOFS[128:])
    groups = [[BLOBS[0][1][i] for i in INDICES], [BLOBS[1][1][i] for i in INDICES]]
    assert verify_cells(_mask(INDICES), groups, [one, two])


@pytest.mark.parametrize(
    "group",
    [
        # Two cells of one blob in the wrong order.
        [BLOBS[0][1][5], BLOBS[0][1][0], *_group(INDICES)[2:]],
        # The blobs in the wrong order.
        _group(INDICES)[4:] + _group(INDICES)[:4],
        # A cell at an index the bitmap does not mark.
        [BLOBS[0][1][1], *_group(INDICES)[1:]],
    ],
    ids=["swapped-cells", "swapped-blobs", "other-index"],
)
def test_misplaced_cells_fail(group: list[bytes]) -> None:
    assert not verify_cells(_mask(INDICES), [group], [(COMMITMENTS, PROOFS)])


def test_same_blob_twice() -> None:
    # A transaction may carry one blob twice, and its two commitments are then equal.
    commitments = [COMMITMENTS[0], COMMITMENTS[0]]
    proofs = PROOFS[:128] * 2
    group = [BLOBS[0][1][i] for _ in range(2) for i in INDICES]
    assert verify_cells(_mask(INDICES), [group], [(commitments, proofs)])


def test_same_commitment_with_a_cell_of_another_blob() -> None:
    # With equal commitments, a cell of another blob at the same index still does not open.
    commitments = [COMMITMENTS[0], COMMITMENTS[0]]
    proofs = PROOFS[:128] * 2
    group = [BLOBS[0][1][i] for _ in range(2) for i in INDICES]
    group[len(INDICES) + 1] = BLOBS[1][1][INDICES[1]]
    assert not verify_cells(_mask(INDICES), [group], [(commitments, proofs)])


def test_proofs_of_the_blobs_swapped() -> None:
    # The proofs of blob 1, then those of blob 0: each cell meets the proof of the other blob.
    swapped = PROOFS[128:] + PROOFS[:128]
    assert not verify_cells(_mask(INDICES), [_group(INDICES)], [(COMMITMENTS, swapped)])


def test_empty_bitmap_with_empty_groups() -> None:
    # This pins EthLib's behaviour: no source says whether an empty bitmap may carry groups.
    assert verify_cells(_mask([]), [[]], [(COMMITMENTS, PROOFS)])


def test_empty_bitmap_with_a_cell() -> None:
    with raises(EthWireError, "group 0 has 1 cells, not 0") as info:
        verify_cells(_mask([]), [[BLOBS[0][1][0]]], [(COMMITMENTS, PROOFS)])
    assert info.value.code == 404


def test_no_transactions() -> None:
    assert verify_cells(_mask(INDICES), [], [])


def test_bitmap_bits_are_little_endian() -> None:
    # This pins EthLib's reading of the bitmap, since the sources give it no byte order.
    # The big-endian bytes of the same number mark four other indices, so the cells do not open.
    big = sum(1 << i for i in INDICES).to_bytes(16, "big")
    assert not verify_cells(big, [_group(INDICES)], [(COMMITMENTS, PROOFS)])


def test_missing_proofs() -> None:
    with raises(EthWireError, "transaction 0 has 255 cell proofs, not 256") as info:
        verify_cells(_mask(INDICES), [_group(INDICES)], [(COMMITMENTS, PROOFS[:-1])])
    assert info.value.code == 408


def test_missing_cell() -> None:
    with raises(EthWireError, "group 0 has 7 cells, not 8") as info:
        verify_cells(_mask(INDICES), [_group(INDICES)[:-1]], [(COMMITMENTS, PROOFS)])
    assert info.value.code == 404


def test_short_cell() -> None:
    group = [*_group(INDICES)[:-1], bytes(2047)]
    with raises(EthWireError, "a cell has 2047 bytes, not 2048") as info:
        verify_cells(_mask(INDICES), [group], [(COMMITMENTS, PROOFS)])
    assert info.value.code == 405


def test_group_count() -> None:
    with raises(EthWireError, "response has 0 groups of cells for 1 transactions") as info:
        verify_cells(_mask(INDICES), [], [(COMMITMENTS, PROOFS)])
    assert info.value.code == 403


# A compressed point with the infinity flag and a nonzero coordinate is no point.
NO_POINT = bytes([0xC0]) + bytes(46) + b"\x01"


def test_commitment_that_is_no_point() -> None:
    # The index in the message is the place in the batch: blob 1 at its first marked index.
    message = "cell check of transaction 0 rejected an input: invalid commitment at index 4"
    with raises(EthWireError, message) as info:
        verify_cells(_mask(INDICES), [_group(INDICES)], [([COMMITMENTS[0], NO_POINT], PROOFS)])
    assert info.value.code == 409


def test_cell_with_a_value_above_the_modulus() -> None:
    # A peer fault: the first value of the cell is 2^256 - 1, not below the modulus of Fr.
    group = [b"\xff" * 32 + _group(INDICES)[0][32:], *_group(INDICES)[1:]]
    message = "cell check of transaction 0 rejected an input: invalid field element at index 0"
    with raises(EthWireError, message) as info:
        verify_cells(_mask(INDICES), [group], [(COMMITMENTS, PROOFS)])
    assert info.value.code == 409


def test_proof_that_is_no_point() -> None:
    # A peer fault: the proof of blob 0 at index 5, place 1 of the batch, is no point.
    proofs = [*PROOFS[:5], NO_POINT, *PROOFS[6:]]
    message = "cell check of transaction 0 rejected an input: invalid proof at index 1"
    with raises(EthWireError, message) as info:
        verify_cells(_mask(INDICES), [_group(INDICES)], [(COMMITMENTS, proofs)])
    assert info.value.code == 409


def test_bitmap_of_15_bytes() -> None:
    with raises(EthWireError, "a cell bitmap is not 16 bytes") as info:
        verify_cells(_mask(INDICES)[:15], [_group(INDICES)], [(COMMITMENTS, PROOFS)])
    assert info.value.code == 0
