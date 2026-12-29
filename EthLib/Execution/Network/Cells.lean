module

public import EthLib.Base.Hash32
public import EthLib.Serialization.Rlp.Codec

/-!
# `Execution.Network.Cells`

The cell exchange of eth/72, GetCells (0x14) and Cells (0x15), which [EIP-8070][eip-8070] adds.

EIP-8070 is in Last Call.

The source is three sections of [`execution/eth.md`][eth].

They are Blob Transaction and Cell Exchange, GetCells and Cells.

[eth]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/eth.md#getcells-0x14
[eip-8070]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8070.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Serialization.Rlp

/-- The message ID of GetCells, from the heading [§GetCells (0x14)][message].

[message]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/eth.md#getcells-0x14 -/
def GET_CELLS_ID : Nat := 0x14

/-- The message ID of Cells, from the heading [§Cells (0x15)][message].

[message]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/eth.md#cells-0x15 -/
def CELLS_ID : Nat := 0x15

/-- The size of a cell in bytes, 2 KiB: each cell is a `B_2048` in [§Cells (0x15)][cells].

[cells]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/eth.md#cells-0x15 -/
def BYTES_PER_CELL : Nat := 2048

/-- The number of cell indices of a bitmap, 128.

It is the 128 bits of `cells: B_16` in [§GetCells (0x14)][getcells].

[getcells]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/eth.md#getcells-0x14 -/
def CELL_INDICES : Nat :=
  -- A cell index refers to the cell at that index in every blob of a transaction.
  128

/-- A bitmap of 16 bytes: the cell indices that a request asks for, or that a response holds. -/
abbrev CellMask := Vector UInt8 16

/-- Whether bit `i` of a bitmap is set: bit `i % 8` of byte `i / 8`. -/
def CellMask.has (mask : CellMask) (i : Nat) : Bool :=
  -- EIP-8070 types the bitmap as a 128-bit number.
  --
  -- Neither eth.md nor EIP-8070 fixes a bit order.
  --
  -- EthLib assumes that of an SSZ `Bitvector[128]`, as it reads the bitarray of engine_getBlobsV4.
  --
  -- The open proposal devp2p#293 takes the same order; until it is merged, the order may change.
  --
  -- The shape check needs no order, but the cell check reads bit `i` as cell index `i`.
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
  deriving DecidableEq, Repr

/-- The stable code of an error, one per constructor, for the C exports. -/
def CellsError.code : CellsError → UInt32
  -- The codes start at 401, above every code of the other eth errors within `EthWireError`.
  --
  -- A new constructor takes a new code, so that each code keeps its meaning.
  --
  -- Codes 408 and 409 belong to the errors of the cell proofs.
  | .maskNotSubset => 401
  | .notRequested => 402
  | .groupCount .. => 403
  | .cellCount .. => 404
  | .cellSize _ => 405
  | .notAnswer => 406
  | .blobCount .. => 407

/-- Check the bitmap, hashes and group count before looking up any transaction. -/
def checkCellsHeader (requested : List Hash32) (requestMask : CellMask)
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

/-- Check the blob counts and the groups after the response header passes. -/
def checkCellGroups (blobs : List Nat) (groups : List (List ByteArray)) (mask : CellMask) :
    Except CellsError Unit := do
  -- `blobs` gives the number of blobs of each transaction of the response.
  --
  -- Not in the source: the caller gives one blob count for each transaction.
  if blobs.length ≠ groups.length then throw (.blobCount groups.length blobs.length)
  -- The group holds one cell for each blob and each marked index.
  for (i, group, n) in (List.range groups.length).zip (groups.zip blobs) do
    if group.length ≠ n * mask.count then throw (.cellCount i (n * mask.count) group.length)
    -- Each cell is `B_2048`: it has 2048 bytes.
    for cell in group do
      if cell.size ≠ BYTES_PER_CELL then throw (.cellSize cell.size)

/-- Whether a response of cells answers a request of the hashes `requested`. -/
def checkCells (requested : List Hash32) (requestMask : CellMask) (blobs : List Nat)
    (hashes : List Hash32) (groups : List (List ByteArray)) (mask : CellMask) :
    Except CellsError Unit := do
  checkCellsHeader requested requestMask hashes groups mask
  checkCellGroups blobs groups mask

end EthLib.Execution.Network
