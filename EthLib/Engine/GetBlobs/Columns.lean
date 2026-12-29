module

public import EthLib.Consensus.DataAvailability.Column
public import EthLib.Cryptography.Kzg.VersionedHash
public import EthLib.Engine.GetBlobs

/-!
# Partial columns from an Engine reply

A list answer to [version 4][v4] of the [blob request][request] has one row per hash.

A [partial column][column] sets one bit for each bid position whose cell at that index is present.

From Gloas, a column names its block by root and slot and is checked against the bid ([EIP-7732]).

No source defines this conversion, so it follows the Engine reply and the sidecar containers.

[v4]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/amsterdam.md#engine_getblobsv4
[request]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8070.md#engine-api-extensions
[column]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8136.md#specification
[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#p2p-changes
-/

@[expose] public section

namespace EthLib.Engine

open Base Consensus Cryptography.Kzg Serialization.Ssz
open Consensus.DataAvailability (ColumnIndex)

variable {preset : Preset} {fork : Fork}

/-- The version 4 request for the blobs of a Gloas bid, including repeated hashes. -/
def getBlobsV4Request (gloas : .glamsterdam ≤ fork) (block : BeaconBlock preset fork)
    (bits : CellBitarray) : GetBlobsParams where
  -- Request parameter 1 in bid order, with one hash per commitment.
  versionedHashes := (block.bidCommitments gloas).data.toList.map kzgCommitmentToVersionedHash
  -- Request parameter 2 selects the same indices for every blob.
  indicesBitarray := some bits

/-- Why the consensus client cannot read the reply as columns of this block. -/
inductive BlobColumnError where
  /-- The list answer has a different number of rows from the bid. -/
  | rows (expected actual : Nat)
  /-- A present row has a different length from the number of selected indices. -/
  | width (expected : Nat)
  /-- The block root could not be computed. -/
  | root (error : Err)

/-- The group and unverified partial sidecars of a decoded version 4 reply, in selected order.

A null reply gives no group.

An empty column keeps its index and fails sidecar validation.

The reply must answer the version 4 request for the bid of the block, with the same bitarray. -/
def getBlobsV4Columns (gloas : .glamsterdam ≤ fork) (block : BeaconBlock preset fork)
    (bits : CellBitarray) (reply : Option (List (Option BlobCellsAndProofsV1))) :
    Except BlobColumnError (Option (PartialDataColumnGroupID fork ×
      List (ColumnIndex × PartialDataColumnSidecar preset fork))) := do
  -- Version 4, step 6: null for a pool that cannot serve, unlike a list of missing blobs.
  let some rows := reply | return none
  let commitments := block.bidCommitments gloas
  -- In version 4, steps 1 to 3, a missing blob still takes one position.
  if count : rows.length = commitments.data.size then
    -- EthLib reads the bits in SSZ order and the selected indices in increasing order.
    let indices := selectedCells bits
    -- In version 4, step 4, even an unavailable cell occupies one place in a present row.
    unless rows.all (fun row => row.all (·.cells.length == indices.length)) do
      throw (.width indices.length)
    -- The group names the block whose bid supplied the hashes.
    let root ← (SszType.hashTreeRoot block).mapError BlobColumnError.root
    let group : PartialDataColumnGroupID fork := {
      beaconBlockRoot := root, slot := fun _ => block.slot }
    -- Convert once for indexed reads, keeping a missing row as a gap in every column.
    let matrix := rows.map (fun row => row.map (·.cells.toArray))
    -- Offset j in a row holds the cell at the j-th selected index, which can differ from j.
    return some (group, indices.mapIdx fun j index =>
      let cells := matrix.map fun row => row.bind fun entries => entries[j]?.join
      (index.val.toUInt64, pack gloas cells (by
        simpa only [cells, matrix, List.length_map, count] using commitments.size_le_limit)))
  else throw (.rows commitments.data.size rows.length)
where
  /-- Keep every bit but only the present pairs, in bid order. -/
  pack (after : .glamsterdam ≤ fork) (cells : List (Option (Cell × KZGProof)))
      (fits : cells.length ≤ preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat) :
      PartialDataColumnSidecar preset fork :=
    let pairs := cells.filterMap id
    have bound : pairs.length ≤ preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat :=
      Nat.le_trans (List.length_filterMap_le id cells) fits
    { cellsPresentBitmap := .ofBitlist ⟨(cells.map Option.isSome).toArray, by simpa using fits⟩
      partialColumn := .ofSszList ⟨(pairs.map Prod.fst).toArray, by simpa using bound⟩
      kzgProofs := .ofSszList ⟨(pairs.map Prod.snd).toArray, by simpa using bound⟩
      -- Gloas gets the commitments from the bid and carries no header.
      header := fun before => False.elim (Nat.not_lt.mpr after before) }

end EthLib.Engine
