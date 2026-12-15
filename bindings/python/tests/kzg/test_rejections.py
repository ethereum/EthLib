"""Which error a bad input of the cell checks produces, by its code and its message."""

import pytest

from ethlib.cryptography import kzg
from raising import raises

# The inputs are all zero.
# Every case fails on a count or an index.
# The checks of the counts and of the indices come before the checks of the points.
# So the zero bytes never reach a point check.
COMMITMENT = bytes(kzg.BYTES_PER_COMMITMENT)
CELL = bytes(kzg.BYTES_PER_CELL)
PROOF = bytes(kzg.BYTES_PER_PROOF)


def test_verify_cells_missing() -> None:
    """A batch with a commitment but no cell fails on the cells."""
    with raises(kzg.KzgError, "input length mismatch: cells has length 0, expected 1") as info:
        kzg.verify_cell_kzg_proof_batch([COMMITMENT], [0], [], [PROOF])
    assert info.value.code == 9


def test_verify_proofs_missing() -> None:
    """A batch with a commitment but no proof fails on the proofs."""
    message = "input length mismatch: proofsBytes has length 0, expected 1"
    with raises(kzg.KzgError, message) as info:
        kzg.verify_cell_kzg_proof_batch([COMMITMENT], [0], [CELL], [])
    assert info.value.code == 9


def test_verify_extra_cell_index() -> None:
    """A batch with two cell indices for one commitment fails on the indices."""
    message = "input length mismatch: cellIndices has length 2, expected 1"
    with raises(kzg.KzgError, message) as info:
        kzg.verify_cell_kzg_proof_batch([COMMITMENT], [0, 1], [CELL], [PROOF])
    assert info.value.code == 9


def test_verify_cell_index_out_of_bounds() -> None:
    """The index 128 is one past the last cell of an extended blob."""
    with raises(kzg.KzgError, "cell index out of bounds: 128") as info:
        kzg.verify_cell_kzg_proof_batch([COMMITMENT], [kzg.CELLS_PER_EXT_BLOB], [CELL], [PROOF])
    assert info.value.code == 12


# ckzg 2.1.7, the Python binding of c-kzg-4844, rejects both indices for an otherwise valid batch.
# The batch is the zero cell, with the point at infinity as its commitment and its proof.
@pytest.mark.parametrize(
    "index", [pytest.param(2**63, id="2^63"), pytest.param(2**64 - 1, id="2^64-1")]
)
def test_verify_cell_index_past_signed_range(index: int) -> None:
    """An index that a signed 64-bit integer cannot hold is out of bounds, not negative."""
    infinity = bytes([0xC0]) + bytes(kzg.BYTES_PER_COMMITMENT - 1)
    with raises(kzg.KzgError, f"cell index out of bounds: {index}") as info:
        kzg.verify_cell_kzg_proof_batch([infinity], [index], [CELL], [infinity])
    assert info.value.code == 12


def test_recover_cells_missing() -> None:
    """An index with no cell fails on the cells."""
    with raises(kzg.KzgError, "input length mismatch: cells has length 0, expected 1") as info:
        kzg.recover_cells_and_kzg_proofs([0], [])
    assert info.value.code == 9


def test_recover_not_enough_cells() -> None:
    """Fewer than half of the 128 cells do not recover the blob."""
    half = kzg.CELLS_PER_EXT_BLOB // 2
    with raises(kzg.KzgError, "not enough cells provided: 63") as info:
        kzg.recover_cells_and_kzg_proofs(list(range(half - 1)), [CELL] * (half - 1))
    assert info.value.code == 14


def test_recover_too_many_cells() -> None:
    """More cells than an extended blob holds are rejected, before their indices are read."""
    count = kzg.CELLS_PER_EXT_BLOB + 1
    with raises(kzg.KzgError, "too many cells provided: 129") as info:
        kzg.recover_cells_and_kzg_proofs(list(range(count)), [CELL] * count)
    assert info.value.code == 15


def test_recover_cell_index_out_of_bounds() -> None:
    """Half of the cells are given, the last at the index 128."""
    indices = [*range(65, kzg.CELLS_PER_EXT_BLOB), kzg.CELLS_PER_EXT_BLOB]
    with raises(kzg.KzgError, "cell index out of bounds: 128") as info:
        kzg.recover_cells_and_kzg_proofs(indices, [CELL] * len(indices))
    assert info.value.code == 12


def test_recover_repeated_index() -> None:
    """Half of the cells are given, the last at the index of the one before."""
    indices = [*range(63), 62]
    with raises(kzg.KzgError, "indices not strictly ascending: 62 after 62") as info:
        kzg.recover_cells_and_kzg_proofs(indices, [CELL] * len(indices))
    assert info.value.code == 13


def test_recover_descending_pair() -> None:
    """The error names the first pair out of order, the earlier index first."""
    indices = [*range(62), 70, 65]
    with raises(kzg.KzgError, "indices not strictly ascending: 65 after 70") as info:
        kzg.recover_cells_and_kzg_proofs(indices, [CELL] * len(indices))
    assert info.value.code == 13


def test_recover_first_out_of_bounds_index() -> None:
    """Of two indices past the extended blob, the error names the first in the list."""
    indices = [*range(62), 200, 130]
    with raises(kzg.KzgError, "cell index out of bounds: 200") as info:
        kzg.recover_cells_and_kzg_proofs(indices, [CELL] * len(indices))
    assert info.value.code == 12


# A batch of at most one blob must still have one commitment and one proof per blob.
# ckzg 2.1.7, the Python binding of c-kzg-4844, rejects each of these counts.
# The binding checks the counts before Lean runs, so the error is a ValueError.
@pytest.mark.parametrize(
    ("blobs", "commitments"),
    [
        pytest.param(0, 1, id="no-blob-one-commitment"),
        pytest.param(1, 0, id="one-blob-no-commitment"),
        pytest.param(1, 2, id="one-blob-two-commitments"),
    ],
)
def test_short_blob_batch_counts_differ(blobs: int, commitments: int) -> None:
    """A batch of zero or one blob fails on the counts, as a longer batch does."""
    blob = bytes(kzg.BYTES_PER_BLOB)
    infinity = bytes([0xC0]) + bytes(kzg.BYTES_PER_COMMITMENT - 1)
    with raises(ValueError, "blobs/commitments/proofs must have equal length"):
        kzg.verify_blob_kzg_proof_batch(
            [blob] * blobs, [infinity] * commitments, [infinity] * commitments
        )


# These two errors come from the C layer.
# They are ValueErrors, and no Lean code has run when they are raised.
def test_blob_batch_counts_differ() -> None:
    """A batch of two blobs with one commitment and one proof fails on the counts."""
    blob = bytes(kzg.BYTES_PER_BLOB)
    with raises(ValueError, "blobs/commitments/proofs must have equal length"):
        kzg.verify_blob_kzg_proof_batch([blob, blob], [COMMITMENT], [PROOF])


def test_challenge_commitment_index_out_of_bounds() -> None:
    """The commitment index 1 names no commitment when only one is given."""
    # 0xc0 then zeros is the compressed point at infinity, a valid commitment.
    infinity = bytes([0xC0]) + bytes(kzg.BYTES_PER_COMMITMENT - 1)
    coset = [bytes(kzg.BYTES_PER_FIELD_ELEMENT)] * kzg.FIELD_ELEMENTS_PER_CELL
    message = "out-of-bounds commitment index: 1, expected below 1"
    with raises(kzg.KzgError, message) as info:
        kzg.compute_verify_cell_kzg_proof_batch_challenge([infinity], [1], [0], [coset], [PROOF])
    assert info.value.code == 11


def test_challenge_short_coset() -> None:
    """A coset of one field element, where a cell holds 64, is rejected."""
    short = [bytes(kzg.BYTES_PER_FIELD_ELEMENT)]
    with raises(ValueError, "each cosets_evals[i] must have FIELD_ELEMENTS_PER_CELL entries"):
        kzg.compute_verify_cell_kzg_proof_batch_challenge([], [], [], [short], [])
