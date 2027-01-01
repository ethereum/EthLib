module

public import EthLib.Consensus.Gossip.Sidecar
public import EthLib.Engine.GetBlobs.Columns
import EthLib.Consensus.Proofs.Gossip.Sidecar
import EthLib.Engine.Proofs.GetBlobs

/-!
# Partial columns of a version 4 blob reply

The bit at each bid position records the presence of a cell at the selected index.

Only present pairs enter the column, in bid order.
-/

public section

namespace EthLib.Engine

open Base Consensus Cryptography.Kzg Serialization.Ssz
open Consensus.DataAvailability (ColumnIndex)

variable {preset : Preset} {fork : Fork} {gloas : .glamsterdam ≤ fork}
  {block : BeaconBlock preset fork} {bits : CellBitarray}
  {rows : List (Option BlobCellsAndProofsV1)} {group : PartialDataColumnGroupID fork}
  {columns : List (ColumnIndex × PartialDataColumnSidecar preset fork)}

private theorem all_cells_length_iff :
    rows.all (fun row => row.all (·.cells.length == (selectedCells bits).length)) = true ↔
      ∀ row, some row ∈ rows → row.cells.length = (selectedCells bits).length := by
  simp [List.all_eq_true, Option.all_eq_true]
  exact ⟨fun h row mem => h _ mem _ rfl, fun h _ mem row eq => h row (eq ▸ mem)⟩

/-- A list reply gives columns exactly when its dimensions fit and the block has a root. -/
theorem getBlobsV4Columns_exists_iff :
    (∃ result, getBlobsV4Columns gloas block bits (some rows) = .ok (some result)) ↔
      rows.length = (block.bidCommitments gloas).data.size ∧
      (∀ row, some row ∈ rows → row.cells.length = (selectedCells bits).length) ∧
      ∃ root, SszType.hashTreeRoot block = .ok root := by
  rw [← all_cells_length_iff]
  by_cases count : rows.length = (block.bidCommitments gloas).data.size
  · by_cases width : rows.all (fun row =>
        row.all (·.cells.length == (selectedCells bits).length)) = true
    · cases root : SszType.hashTreeRoot block <;>
        simp [getBlobsV4Columns, count, width, root, bind, Except.bind,
          Except.mapError, pure, Except.pure]
    · simp [getBlobsV4Columns, count, width, bind, Except.bind,
        throw, throwThe]
  · simp [getBlobsV4Columns, count, throw, throwThe]

/-- A list answer from the pool fits the bid and the bitarray whenever the block root exists. -/
theorem exists_getBlobsV4Columns_of_getBlobsV4
    -- The block has a root.
    {pool : BlobPool} {root : Root} (hashed : SszType.hashTreeRoot block = .ok root)
    -- The pool answers the bid request with a list.
    (served : getBlobsV4 pool (getBlobsV4Request gloas block bits).versionedHashes bits =
      .ok (some rows)) :
    -- The client can form columns from this reply.
    ∃ result, getBlobsV4Columns gloas block bits (some rows) = .ok (some result) := by
  refine getBlobsV4Columns_exists_iff.mpr ⟨?_, ?_, root, hashed⟩
  · simpa [getBlobsV4Request] using getBlobsV4_length served
  · intro row mem
    -- Every present row is the selection from a pool record for that hash.
    rw [getBlobsV4_eq_some served, List.mem_map] at mem
    obtain ⟨hash, _, found⟩ := mem
    obtain ⟨blob, _, held⟩ := Option.bind_eq_some_iff.mp found
    rw [(PooledBlob.toCellsAndProofsV1_eq_some_iff _ _ _).mp held |>.2]
    simp [PooledBlob.cellsAt]

/-- Each selected index gets exactly the pairs at its offset in the reply. -/
theorem getBlobsV4Columns_spec
    -- The list reply converts to this group and these columns.
    (ok : getBlobsV4Columns gloas block bits (some rows) = .ok (some (group, columns))) :
    -- The group names this block and slot.
    SszType.hashTreeRoot block = .ok group.beaconBlockRoot ∧ group.slot gloas = block.slot ∧
    -- The output has one entry for every selected index, even if it has no cells.
    columns.length = (selectedCells bits).length ∧
    -- At offset j the actual column index is k.
    ∀ (j : Nat) (k : Fin Constants.CELLS_PER_EXT_BLOB), (selectedCells bits)[j]? = some k →
      -- A missing row or a missing cell contributes no pair at this offset.
      let cells := rows.map fun row => row.bind fun blob => blob.cells[j]?.join
      ∃ sidecar : PartialDataColumnSidecar preset fork,
        columns[j]? = some (k.val.toUInt64, sidecar) ∧
        -- Each bid position contributes one bit.
        sidecar.cellsPresentBitmap.bits.toList = cells.map Option.isSome ∧
        -- The cells and their proofs follow the same subsequence of the bid.
        sidecar.partialColumn.data.toList = (cells.filterMap id).map Prod.fst ∧
        sidecar.kzgProofs.data.toList = (cells.filterMap id).map Prod.snd := by
  obtain ⟨count, widthsOk, root, hashed⟩ :=
    getBlobsV4Columns_exists_iff.mp ⟨_, ok⟩
  have width := all_cells_length_iff.mpr widthsOk
  simp [getBlobsV4Columns, count, width, hashed, bind, Except.bind,
    Except.mapError, pure, Except.pure] at ok
  obtain ⟨rfl, rfl⟩ := ok
  refine ⟨hashed, rfl, List.length_mapIdx, ?_⟩
  intro j k selected
  -- The selected index labels the output but its offset indexes each input row.
  rw [List.getElem?_mapIdx, selected, Option.map_some]
  refine ⟨_, rfl, ?_⟩
  simp [getBlobsV4Columns.pack, List.map_map, Function.comp_def, Option.bind_map]

/-- For a known, validated block, a column passes exactly when it has a cell and valid proofs.

That holds for a block from a slot after the finalized slot of the store. -/
theorem validateGloasPartialDataColumnSidecar_eq_accept_iff_of_getBlobsV4Columns
    -- The local setup and the store in which the client checks the sidecar.
    {setup : TrustedSetup} {store : Store preset fork} {state : BeaconState preset fork}
    -- A column index and a candidate sidecar.
    {index : ColumnIndex} {sidecar : PartialDataColumnSidecar preset fork} {finalizedSlot : Slot}
    -- The list reply converts to this group and its columns.
    (ok : getBlobsV4Columns gloas block bits (some rows) = .ok (some (group, columns)))
    -- The sidecar occurs at this column index in the result.
    (member : (index, sidecar) ∈ columns)
    -- The group root resolves to the block used for the request.
    (known : store.blocks[group.beaconBlockRoot]? = some block)
    -- The store holds the state for the same root.
    (held : store.blockStates[group.beaconBlockRoot]? = some state)
    -- The first slot of the finalized epoch of the store is `finalizedSlot`.
    (finalized :
      computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The block is from a slot after `finalizedSlot`.
    (recent : finalizedSlot < block.slot) :
    -- The Gloas validator checks the proofs against the bid at the actual index.
    validateGloasPartialDataColumnSidecar setup store gloas sidecar group index = .ok .accept ↔
      -- An empty column cannot pass.
      sidecar.partialColumn.data.size ≠ 0 ∧
      -- Every present pair must pass the batch check.
      verifyPartialDataColumnSidecarKzgProofs setup sidecar (block.bidCommitments gloas)
        index = true := by
  obtain ⟨_, slot, length, atIndex⟩ := getBlobsV4Columns_spec ok
  -- Recover the offset of this sidecar to read all three fields from the same rows.
  obtain ⟨j, inBounds, found⟩ := List.mem_iff_getElem.mp member
  have selected : j < (selectedCells bits).length := length ▸ inBounds
  obtain ⟨s, entry, bitmap, cells, proofs⟩ :=
    atIndex j _ (List.getElem?_eq_getElem selected)
  rw [List.getElem?_eq_getElem inBounds, found] at entry
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj entry)
  -- Each packed pair accounts for one set bit, even when two hashes coincide.
  have count := (getBlobsV4Columns_exists_iff.mp ⟨_, ok⟩).1
  rw [validateGloasPartialDataColumnSidecar_eq_accept finalized known held rfl,
    partialCountsOutcome_eq_accept, ← Array.count_toList]
  simp only [Array.size_eq_length_toList, cells, proofs, bitmap]
  have after : ¬ fork < .glamsterdam := Nat.not_lt.mpr gloas
  simp [slot, recent, count, PartialDataColumnSidecar.headers, after,
    List.length_filterMap_eq_countP, List.count_eq_countP, List.countP_map,
    Function.comp_def]

end EthLib.Engine
