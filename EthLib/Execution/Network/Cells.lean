module

public import EthLib.Base.Hash32
public import EthLib.Cryptography.Kzg.Cells
public import EthLib.Serialization.Rlp.Codec

/-!
# `Execution.Network.Cells`

The cell exchange of eth/72, GetCells (0x14) and Cells (0x15), which [EIP-8070][eip-8070] adds.

EIP-8070 is in Last Call.

The source is three sections of [`execution/eth.md`][eth].

They are Blob Transaction and Cell Exchange, GetCells and Cells.

[eth]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/eth.md#getcells-0x14
[eip-8070]: https://eips.ethereum.org/EIPS/eip-8070#specification
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Serialization.Rlp
open EthLib.Cryptography.Kzg (Bytes48)

/-- The message ID of GetCells. -/
def GET_CELLS_ID : Nat := 0x14

/-- The message ID of Cells. -/
def CELLS_ID : Nat := 0x15

/-- The size of a cell in bytes, 2 KiB. -/
def BYTES_PER_CELL : Nat := 2048

/-- The number of cell indices of a bitmap, 128. -/
def CELL_INDICES : Nat :=
  -- A cell index refers to the cell at that index in every blob of a transaction.
  128

/-- A bitmap of 16 bytes: the cell indices that a request asks for, or that a response holds. -/
abbrev CellMask := Vector UInt8 16

/-- Whether bit `i` of a bitmap is set: bit `i % 8` of byte `i / 8`. -/
def CellMask.has (mask : CellMask) (i : Nat) : Bool :=
  -- EIP-8070 types the bitmap as a 128-bit number.
  --
  -- EthLib reads its bytes in little-endian order, as the SSZ form of a 128-bit bit vector.
  --
  -- The cell check reads bit `i` as cell index `i`, so it depends on this order.
  if h : i / 8 < 16 then (mask[i / 8] >>> (i % 8).toUInt8) &&& 1 == 1 else false

/-- The cell indices that a bitmap marks, in increasing order. -/
def CellMask.indices (mask : CellMask) : List Nat :=
  (List.range CELL_INDICES).filter mask.has

/-- The number of cell indices that a bitmap marks. -/
def CellMask.count (mask : CellMask) : Nat :=
  mask.indices.length

/-- Whether every index that `a` marks, `b` marks too. -/
def CellMask.subset (a b : CellMask) : Bool :=
  (List.range CELL_INDICES).all fun i => !a.has i || b.has i

/-- Why the cells of a Cells answer do not answer a GetCells. -/
inductive CellsError where
  /-- The response marks a cell index that the request does not ask for. -/
  | maskNotSubset
  /-- The transactions are not requested ones, in the order of the request. -/
  | notRequested
  /-- The response does not have one group of cells for each transaction. -/
  | groupCount (transactions groups : Nat)
  /-- The caller gave the blob count of another number of transactions than the response has. -/
  | blobCount (transactions counts : Nat)
  /-- A group does not have one cell for each blob and each marked index. -/
  | cellCount (index expected actual : Nat)
  /-- A cell is not 2048 bytes. -/
  | cellSize (size : Nat)
  /-- The response is not Cells with the request ID of the request. -/
  | notAnswer
  /-- Transaction `index` has `actual` cell proofs, not 128 for each of its commitments. -/
  | proofCount (index expected actual : Nat)
  /-- The batch check of the cells rejects an input, such as a commitment that is no point. -/
  | kzg (error : Cryptography.Kzg.KzgError)
  deriving Repr

/-- The stable code of an error, one per constructor, for the C exports. -/
def CellsError.code : CellsError → UInt32
  -- The codes start at 401, above every code of the other eth errors.
  --
  -- A new constructor takes a new code, so that each code keeps its meaning.
  | .maskNotSubset => 401
  | .notRequested => 402
  | .groupCount .. => 403
  | .cellCount .. => 404
  | .cellSize _ => 405
  | .notAnswer => 406
  | .blobCount .. => 407
  | .proofCount .. => 408
  | .kzg _ => 409

/-- Whether a response of cells answers a request of the hashes `requested`. -/
def checkCells (requested : List Hash32) (requestMask : CellMask) (blobs : List Nat)
    (hashes : List Hash32) (groups : List (List ByteArray)) (mask : CellMask) :
    Except CellsError Unit := do
  -- The request has the bitmap `requestMask`; the response bitmap is a subset of it.
  if !mask.subset requestMask then throw .maskNotSubset
  -- The transactions are requested ones, and the peer may omit some.
  --
  -- eth.md fixes no order; EthLib asks the order of the request, as for PooledTransactions.
  if !hashes.isSublist requested then throw .notRequested
  -- One group of cells for each transaction.
  if groups.length ≠ hashes.length then throw (.groupCount hashes.length groups.length)
  -- `blobs` gives the number of blobs of each transaction of the response.
  --
  -- Not in the source: the caller gives one blob count for each transaction.
  if blobs.length ≠ hashes.length then throw (.blobCount hashes.length blobs.length)
  -- The group holds one cell for each blob and each marked index.
  for (i, group, n) in (List.range groups.length).zip (groups.zip blobs) do
    if group.length ≠ n * mask.count then throw (.cellCount i (n * mask.count) group.length)
    -- Each cell is `B_2048`: it has 2048 bytes.
    for cell in group do
      if cell.size ≠ BYTES_PER_CELL then throw (.cellSize cell.size)

/-- The commitment, the cell index and the cell proof of each cell of a group, in its order.

The cell of blob `b` at the `i`-th marked index is at place `b * count + i`, as eth.md fixes.

The cell proofs of blob `b` are the 128 from place `128 b`, as EIP-7594 orders them. -/
def cellOpenings (mask : CellMask) (commitments proofs : List Bytes48) :
    List (Bytes48 × Nat × Bytes48) :=
  commitments.zipIdx.flatMap fun (commitment, b) =>
    -- The 128 cell proofs of blob `b`, then those at the marked indices.
    let blobProofs := (proofs.drop (b * CELL_INDICES)).take CELL_INDICES
    (blobProofs.zipIdx.filter fun (_, j) => mask.has j).map fun (proof, j) => (commitment, j, proof)

/-- Whether the cells of a group open the commitments of its transaction, with its cell proofs.

The group is that of transaction `index` of the response.

The commitments and the cell proofs are those of its blob transaction. -/
def verifyCellGroup (setup : Cryptography.Kzg.TrustedSetup) (mask : CellMask) (index : Nat)
    (group : List ByteArray) (commitments proofs : List Bytes48) : Except CellsError Bool := do
  -- EIP-7594: 128 cell proofs for each blob, so for each commitment.
  if proofs.length ≠ CELL_INDICES * commitments.length then
    throw (.proofCount index (CELL_INDICES * commitments.length) proofs.length)
  let openings := cellOpenings mask commitments proofs
  -- One cell for each blob and each marked index.
  if group.length ≠ openings.length then throw (.cellCount index openings.length group.length)
  -- Each cell is `B_2048`: it has 2048 bytes.
  let cells ← group.mapM fun cell =>
    if h : cell.data.size = Cryptography.Kzg.Constants.BYTES_PER_CELL then pure ⟨cell.data, h⟩
    else throw (.cellSize cell.size)
  -- EIP-7594: the batch check of the cells, each at its commitment, its index and its proof.
  (Cryptography.Kzg.verifyCellKzgProofBatch setup (openings.map (·.1)).toArray
    (openings.map (·.2.1)).toArray cells.toArray (openings.map (·.2.2)).toArray).mapError .kzg

/-- Whether every group of a response opens the commitments of its transaction.

`transactions` gives the commitments and the cell proofs of each transaction of the response.

eth.md: a peer that sends an invalid cell must be disconnected. -/
def verifyCells (setup : Cryptography.Kzg.TrustedSetup) (mask : CellMask)
    (groups : List (List ByteArray)) (transactions : List (List Bytes48 × List Bytes48)) :
    Except CellsError Bool := do
  -- One group of cells for each transaction.
  if groups.length ≠ transactions.length then
    throw (.groupCount transactions.length groups.length)
  -- Each group passes its batch check.
  (List.range groups.length |>.zip (groups.zip transactions)).allM
    fun (i, group, commitments, proofs) => verifyCellGroup setup mask i group commitments proofs

end EthLib.Execution.Network
