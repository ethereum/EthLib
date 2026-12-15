"""Cells that are no evaluations of one polynomial, in recovery and in the batch cell check."""

import hashlib
from collections.abc import Sequence

import pytest

from ethlib.cryptography import kzg

from . import fixtures

# The digests come from the recovery of the consensus-specs Python specification.
# It ran at v1.7.0-alpha.12 (84454a9d), on the same inputs, with py_arkworks_bls12381 0.5.0.
#
# The reference interpolates the given cells and keeps the first 4096 coefficients.
# It then recomputes every cell and every proof from that polynomial.
# In both cases below, the altered cell does not come back as it was given.
# ckzg 2.1.7 instead returns the given cells unchanged; only its proofs agree with the reference.

# The SHA-256 of the 128 cells of the blob 2^(256 + i) mod r, by the reference.
BLOB_CELLS = "ad36824e971fecdf2991eeafbb60d79e6b6f66173f136d60989402203fa4d222"


def _digest(items: Sequence[bytes]) -> str:
    """The SHA-256 of the items, one after the other."""
    return hashlib.sha256(b"".join(items)).hexdigest()


def _altered(cell: bytes) -> bytes:
    """The cell with the lowest bit of its first field element flipped."""
    return cell[:31] + bytes([cell[31] ^ 1]) + cell[32:]


@pytest.mark.parametrize(
    ("count", "altered", "cells_digest", "proofs_digest"),
    [
        # The cells 0 to 64, with the cell 64 altered.
        pytest.param(
            65,
            64,
            "a6847eaf3f657daf6e13c53be40baf78c615ce283221713750129cd2d9812763",
            "31ce3f54e2d13c983875dc3daf33888ee4d51bbf4c19dc32e02a32928cf5ea6c",
            id="65-cells",
        ),
        # All 128 cells, with the cell 5 altered.
        pytest.param(
            128,
            5,
            "439a8384a17b63a1f42a5342574b86bc8cc4a8a69b02d567eef774b07237b680",
            "b8e0edc2851c061d0c0daae881f1702fbe1a39c1b1872c752dc68fb1793a3fbe",
            id="128-cells",
        ),
    ],
)
def test_recover_with_one_altered_cell(
    count: int, altered: int, cells_digest: str, proofs_digest: str
) -> None:
    """Recovery returns the cells and proofs of the truncated polynomial, as the reference does."""
    cells = kzg.compute_cells(fixtures.BLOB_RANDOM_VALID1)
    assert _digest(cells) == BLOB_CELLS
    given = [_altered(cell) if i == altered else cell for i, cell in enumerate(cells[:count])]
    recovered_cells, recovered_proofs = kzg.recover_cells_and_kzg_proofs(list(range(count)), given)
    assert (_digest(recovered_cells), _digest(recovered_proofs)) == (cells_digest, proofs_digest)


# The verdicts are those of ckzg 2.1.7, the Python binding of c-kzg-4844.
#
# The point at infinity commits to the zero polynomial, and it proves each of its cells.
# The zero cell holds its evaluations at the cell 0.
# The cell whose first field element is 1 holds no evaluations of it.
INFINITY = fixtures.G1_POINT_AT_INFINITY
ZERO_CELL = bytes(kzg.BYTES_PER_CELL)
ONE_CELL = bytes(31) + b"\x01" + bytes(kzg.BYTES_PER_CELL - 32)


@pytest.mark.parametrize(
    ("cells", "expected"),
    [
        pytest.param([ZERO_CELL, ZERO_CELL], True, id="same-cell-twice"),
        pytest.param([ZERO_CELL, ONE_CELL], False, id="wrong-cell-second"),
        pytest.param([ONE_CELL, ZERO_CELL], False, id="wrong-cell-first"),
    ],
)
def test_same_commitment_and_index_with_conflicting_cells(
    cells: list[bytes], expected: bool
) -> None:
    """Two cells for one commitment and one index pass only when both are right."""
    result = kzg.verify_cell_kzg_proof_batch([INFINITY] * 2, [0, 0], cells, [INFINITY] * 2)
    assert result is expected
