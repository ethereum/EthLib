module

public import EthLib.Cryptography.Kzg.Cells
public import EthLib.Execution.Network.Cells

/-!
# `Execution.Network.CellProofs`

The cell check of a Cells (0x15) response of eth/72: each cell opens its commitment.

The layout of a group is that of Cells in [`execution/eth.md`][eth].

The cell proofs and their batch check are those of [EIP-7594][eip-7594].

[eth]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/eth.md#cells-0x15
[eip-7594]: https://eips.ethereum.org/EIPS/eip-7594#networking
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Cryptography.Kzg (Bytes48 KzgError TrustedSetup verifyCellKzgProofBatch)
open EthLib.Cryptography.Kzg.Constants (CELLS_PER_EXT_BLOB)

/-- The cell indices that a bitmap marks, in increasing order. -/
def CellMask.indices (mask : CellMask) : List Nat :=
  (List.range CELL_INDICES).filter mask.has

/-- Why the cells of a response fail the cell check. -/
inductive CellProofError where
  /-- The response breaks a rule of its shape, which keeps its own code. -/
  | shape (error : CellsError)
  /-- Transaction `index` has `actual` cell proofs, not 128 for each of its commitments. -/
  | proofCount (index expected actual : Nat)
  /-- The batch check of the cells rejects an input, such as a commitment that is no point. -/
  | kzg (error : KzgError)
  deriving DecidableEq, Repr

/-- The stable code of an error, for the C exports.

A shape error keeps its own code, and the other codes follow the last one, 407. -/
def CellProofError.code : CellProofError → UInt32
  | .shape e => e.code
  | .proofCount .. => 408
  | .kzg _ => 409

/-- The commitment, the cell index and the cell proof of each cell of a group, in its order.

The cell of blob `b` at the `i`-th marked index is at place `count * b + i`, as eth.md fixes.

The cell proofs of blob `b` are the 128 from place `128 b`, as EIP-7594 orders them. -/
def cellOpenings (mask : CellMask) (commitments proofs : List Bytes48) :
    List (Bytes48 × Nat × Bytes48) :=
  commitments.zipIdx.flatMap fun (commitment, b) =>
    -- The 128 cell proofs of blob `b`, then those at the marked indices.
    let blobProofs := (proofs.drop (CELLS_PER_EXT_BLOB * b)).take CELLS_PER_EXT_BLOB
    (blobProofs.zipIdx.filter fun (_, j) => mask.has j).map fun (proof, j) => (commitment, j, proof)

/-- Whether the cells of a group open the commitments of its transaction, with its cell proofs.

`mask` is the bitmap of the response, and the group is that of transaction `index` in it.

The commitments and the cell proofs are those of the transaction. -/
def verifyCellGroup (setup : TrustedSetup) (mask : CellMask) (index : Nat)
    (group : List ByteArray) (commitments proofs : List Bytes48) :
    Except CellProofError Bool := do
  -- EIP-7594: 128 cell proofs for each blob, so for each commitment.
  if proofs.length ≠ CELLS_PER_EXT_BLOB * commitments.length then
    throw (.proofCount index (CELLS_PER_EXT_BLOB * commitments.length) proofs.length)
  let openings := cellOpenings mask commitments proofs
  -- One cell for each blob and each marked index.
  if group.length ≠ openings.length then
    throw (.shape (.cellCount index openings.length group.length))
  -- Each cell is `B_2048`: it has 2048 bytes.
  let cells ← group.mapM fun cell =>
    exactBytes Cryptography.Kzg.Constants.BYTES_PER_CELL cell fun size => .shape (.cellSize size)
  -- EIP-7594: the batch check of the cells, each at its commitment, its index and its proof.
  (verifyCellKzgProofBatch setup (openings.map (·.1)).toArray (openings.map (·.2.1)).toArray
    cells.toArray (openings.map (·.2.2)).toArray).mapError .kzg

/-- Whether every group of cells of a response opens the commitments of its transaction.

`mask` is the bitmap of the response, and `transactions` holds its transactions in its order.

Each gives the commitments and cell proofs of an elided network form that passed its check.

The shape check against the request is separate, and the caller runs both. -/
def verifyCells (setup : TrustedSetup) (mask : CellMask)
    (groups : List (List ByteArray)) (transactions : List (List Bytes48 × List Bytes48)) :
    Except CellProofError Bool := do
  -- One group of cells for each transaction.
  if groups.length ≠ transactions.length then
    throw (.shape (.groupCount transactions.length groups.length))
  -- Each group passes its batch check.
  --
  -- eth.md: a peer that sends an invalid cell must be disconnected, which the caller does.
  (List.range groups.length |>.zip (groups.zip transactions)).allM
    fun (i, group, commitments, proofs) => verifyCellGroup setup mask i group commitments proofs

end EthLib.Execution.Network
