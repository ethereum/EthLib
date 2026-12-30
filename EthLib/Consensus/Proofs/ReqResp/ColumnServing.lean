module

public import EthLib.Consensus.Proofs.ReqResp.Validity
public import EthLib.Consensus.ReqResp.ColumnServing
import EthLib.Base.Proofs.List
import EthLib.Consensus.Proofs.ReqResp.ColumnJoin
import EthLib.Consensus.Proofs.ReqResp.Serving
import Batteries.Data.UInt

/-!
# `Consensus.Proofs.ReqResp.ColumnServing`

A node answers ResourceUnavailable exactly when the range starts below its earliest slot.

Otherwise the node serves, for its first blocks in the range, each requested column that it holds.

The exact answer has one premise: the slots of the held blocks increase.

That answer passes its check exactly when it is empty or the node holds each requested column.

The fact on the check has one more premise: each requested held column is below the column count.

It also gives the column window's first slot in closed form, and when a node serves from a slot.
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.ReqResp.ColumnServing

open EthLib.Consensus

variable {preset : Preset} {config : Config} {history : ColumnHistory}
  {request : DataColumnSidecarsByRangeRequest preset} {sidecars : List ResponseSidecar}

/-- A node answers ResourceUnavailable exactly when the range starts below its earliest slot. -/
theorem serveColumnsByRange_eq_resourceUnavailable_iff :
    serveColumnsByRange config history request = .resourceUnavailable ↔
      request.startSlot < history.earliestAvailableSlot := by
  unfold serveColumnsByRange
  split <;> simp_all

/-- The first slot of the window of column requests, in closed form, when it has a 64-bit value.

It is the first slot of the Fulu epoch or of the epoch `m` epochs ago, whichever is later.

Before epoch `m`, the difference is zero, so the window starts at the Fulu epoch. -/
theorem columnRequestWindowStart_ok_iff {currentEpoch : Epoch} {start : Slot} :
    -- The window of column requests starts at the slot.
    columnRequestWindowStart (preset := preset) config currentEpoch = .ok start ↔
      -- The first slot of the later epoch is below `2^64`.
      max (currentEpoch.toNat - config.MIN_EPOCHS_FOR_DATA_COLUMN_SIDECARS_REQUESTS.toNat)
          config.FULU_FORK_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 ∧
        -- The window starts at that slot.
        start.toNat =
          max (currentEpoch.toNat - config.MIN_EPOCHS_FOR_DATA_COLUMN_SIDECARS_REQUESTS.toNat)
            config.FULU_FORK_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat := by
  unfold columnRequestWindowStart
  rw [computeStartSlotAtEpoch_ok_iff, UInt64.toNat_max, Base.Uint64.toNat_saturatingSub]

/-- A node does not refuse any request from a slot exactly when it holds its columns from there.

Applied at the start of the column window, it says when a node serves the whole window.

That is the window that the networking text asks a node to serve. -/
theorem serveColumnsByRange_ne_resourceUnavailable_from_iff {start : Slot} :
    -- Every request from the slot is not refused with ResourceUnavailable.
    (∀ request : DataColumnSidecarsByRangeRequest preset, start ≤ request.startSlot →
        serveColumnsByRange config history request ≠ .resourceUnavailable) ↔
      -- The earliest available slot is at most the slot.
      history.earliestAvailableSlot ≤ start := by
  simp only [ne_eq, serveColumnsByRange_eq_resourceUnavailable_iff, UInt64.not_lt]
  exact ⟨fun served => served ⟨start, 0, ⟨#[], Nat.zero_le _⟩⟩ (UInt64.le_refl _),
    fun held _ fromStart => UInt64.le_trans held fromStart⟩

/-- The sidecars of an answer are the join of the blocks in the range, for the held columns only.

That join has the sidecars of every requested column. -/
private theorem serveColumnsByRange_eq_sidecars_iff_filter :
    serveColumnsByRange config history request = .sidecars sidecars ↔
      history.earliestAvailableSlot ≤ request.startSlot ∧
        (ColumnJoin.joinColumnSidecars request (itemsInRange Prod.fst request.startSlot
          request.count config.MAX_REQUEST_BLOCKS_DENEB.toNat history.blocks)).filter
            (·.index ∈ history.columns) = sidecars := by
  unfold serveColumnsByRange
  split
  · simp_all
  · rename_i notBelow
    rw [ColumnsByRangeAnswer.sidecars.injEq]
    exact (and_iff_right (UInt64.not_lt.mp notBelow)).symm

/-- **What a node serves to a request for data column sidecars by range.**

For its first blocks in the range, the node serves every requested column that it holds, once.

The slots of the held blocks must increase. -/
theorem serveColumnsByRange_eq_sidecars_iff
    -- The slots increase along the blocks that the node holds, so no two blocks share a slot.
    (ascending : history.blocks.Pairwise fun a b => a.1 < b.1) :
    -- The node answers with these sidecars exactly when three facts hold.
    serveColumnsByRange config history request = .sidecars sidecars ↔
      -- The range starts at or after the earliest available slot of the node.
      history.earliestAvailableSlot ≤ request.startSlot ∧
        -- The sidecars are in increasing order of slot, then of index.
        sidecars.Pairwise ResponseSidecar.Before ∧
        -- The node serves a sidecar exactly when two facts hold.
        ∀ sidecar, sidecar ∈ sidecars ↔
          -- Its block is one of the first `MAX_REQUEST_BLOCKS_DENEB` held blocks in the range.
          (sidecar.slot, sidecar.blockRoot) ∈ (history.blocks.filter fun block =>
              decide (InCountRange request.startSlot request.count block.1)).take
            config.MAX_REQUEST_BLOCKS_DENEB.toNat ∧
          -- Its index is a requested column that the node holds.
          sidecar.index ∈ request.columns.data ∧ sidecar.index ∈ history.columns := by
  rw [serveColumnsByRange_eq_sidecars_iff_filter,
    Serving.itemsInRange_eq_filter_take_limit ascending]
  have ordered := (ColumnJoin.joinColumnSidecars_pairwise request
    ((ascending.filter fun block =>
      decide (InCountRange request.startSlot request.count block.1)).sublist
        (List.take_sublist config.MAX_REQUEST_BLOCKS_DENEB.toNat _))).filter
          (·.index ∈ history.columns)
  refine and_congr_right fun _ => ⟨?_, fun ⟨before, members⟩ => ?_⟩
  · rintro rfl
    exact ⟨ordered, fun _ => by
      rw [List.mem_filter, ColumnJoin.mem_joinColumnSidecars, decide_eq_true_eq, and_assoc]⟩
  -- Two lists of the same sidecars in increasing order of slot, then of index, are equal.
  · refine ColumnJoin.eq_of_pairwise_before ordered before fun sidecar => ?_
    rw [members sidecar, List.mem_filter, ColumnJoin.mem_joinColumnSidecars, decide_eq_true_eq,
      and_assoc]

/-- **The check accepts a nonempty answer exactly when the node holds each requested column.**

An empty answer passes the check too.

So a node should ask a peer only for columns that the peer holds.

It needs held blocks whose slots increase, and requested held columns below the column count. -/
theorem isValidDataColumnSidecarsByRangeResponse_iff_of_serveColumnsByRange
    -- The slots increase along the blocks that the node holds, so no two blocks share a slot.
    (ascending : history.blocks.Pairwise fun a b => a.1 < b.1)
    -- Each requested column that the node holds is below the number of columns.
    (bounded : ∀ column ∈ request.columns.data, column ∈ history.columns →
      column < preset.NUMBER_OF_COLUMNS)
    -- The node serves these sidecars for the request.
    (served : serveColumnsByRange config history request = .sidecars sidecars) :
    -- They are a valid response to the request exactly in two cases.
    isValidDataColumnSidecarsByRangeResponse preset config request sidecars = true ↔
      -- The node holds each requested column.
      (∀ column ∈ request.columns.data, column ∈ history.columns) ∨
        -- Or it serves no sidecar.
        sidecars = [] := by
  constructor
  · intro valid
    refine Classical.or_iff_not_imp_right.mpr fun some column requested => ?_
    obtain ⟨sidecar, mem⟩ := List.exists_mem_of_ne_nil sidecars some
    -- The check wants every requested column of the block of that sidecar.
    obtain ⟨other, found, -, -, rfl⟩ :=
      Validity.exists_column_of_isValidDataColumnSidecarsByRangeResponse valid mem requested
    exact (((serveColumnsByRange_eq_sidecars_iff ascending).mp served).2.2 other).mp found |>.2.2
  · rintro (held | rfl)
    · obtain ⟨-, rfl⟩ := serveColumnsByRange_eq_sidecars_iff_filter.mp served
      -- The node holds every requested column, so the answer is the whole join.
      rw [List.filter_eq_self.mpr fun _ mem =>
        decide_eq_true (held _ (ColumnJoin.mem_joinColumnSidecars.mp mem).2)]
      -- The limit is on blocks, and each block has at most as many sidecars as there are columns.
      have short := Serving.length_itemsInRange_le (slotOf := Prod.fst)
        (startSlot := request.startSlot) (count := request.count)
        (limit := config.MAX_REQUEST_BLOCKS_DENEB.toNat) (items := history.blocks)
      exact ColumnJoin.isValidDataColumnSidecarsByRangeResponse_joinColumnSidecars
        (ascending.sublist Serving.itemsInRange_sublist)
        (fun _ mem => Serving.inCountRange_of_mem_itemsInRange mem)
        (fun _ _ column requested => bounded column requested (held column requested))
        (Nat.le_trans (ColumnJoin.length_joinColumnSidecars_le request _)
          (Nat.mul_le_mul_right _ (Nat.le_trans short (Nat.min_le_right _ _))))
    -- The empty response is the join of no block.
    · exact ColumnJoin.isValidDataColumnSidecarsByRangeResponse_joinColumnSidecars (keys := [])
        .nil nofun nofun (Nat.zero_le _)

section

variable {rootRequest : DataColumnSidecarsByRootRequest preset config}
  {held : List ResponseSidecar}

/-- Each sidecar served for a request by root is held and has a requested root and index. -/
theorem held_and_requested_of_mem_serveColumnsByRoot
    -- The sidecar occurs in the response.
    {sidecar : ResponseSidecar} (mem : sidecar ∈ serveColumnsByRoot held rootRequest) :
    -- The node holds the sidecar.
    sidecar ∈ held ∧
      -- The request names its block root and column index together.
      ∃ identifier ∈ rootRequest.data,
        identifier.blockRoot = sidecar.blockRoot ∧ sidecar.index ∈ identifier.columns.data := by
  unfold serveColumnsByRoot at mem
  obtain ⟨identifier, requested, inRow⟩ := List.mem_flatMap.mp mem
  obtain ⟨index, column, found⟩ := List.mem_filterMap.mp inRow
  have matched := List.find?_some found
  have same : identifier.blockRoot = sidecar.blockRoot ∧ sidecar.index = index :=
    of_decide_eq_true matched
  exact ⟨List.mem_of_find?_eq_some found, identifier, Array.mem_toList_iff.mp requested, same.1,
    by simpa only [same.2, Array.mem_toList_iff] using column⟩

/-- The response check accepts the sidecars served for a request by root. -/
theorem isValidDataColumnSidecarsByRootResponse_serveColumnsByRoot :
    isValidDataColumnSidecarsByRootResponse rootRequest (serveColumnsByRoot held rootRequest) =
      true := by
  rw [Validity.isValidDataColumnSidecarsByRootResponse_iff]
  refine ⟨?_, fun _ mem => (held_and_requested_of_mem_serveColumnsByRoot mem).2⟩
  -- Each requested index contributes at most one sidecar to the response.
  rw [serveColumnsByRoot, List.length_flatMap]
  refine Base.sum_map_le_sum_map fun identifier _ => ?_
  rw [← Array.length_toList]
  exact List.length_filterMap_le _ _

/-- For each requested pair that the node holds, it serves a sidecar with that root and index.

The served sidecar is the first held one with that root and index, so it may differ in slot. -/
theorem exists_mem_serveColumnsByRoot_of_held
    -- The node holds the sidecar.
    {sidecar : ResponseSidecar} (available : sidecar ∈ held)
    -- An identifier of the request.
    {identifier : DataColumnsByRootIdentifier preset} (requested : identifier ∈ rootRequest.data)
    -- The identifier has the root of the sidecar.
    (root : identifier.blockRoot = sidecar.blockRoot)
    -- The identifier names the index of the sidecar.
    (index : sidecar.index ∈ identifier.columns.data) :
    -- The response has a sidecar with the same root and index.
    ∃ served ∈ serveColumnsByRoot held rootRequest,
      served.blockRoot = sidecar.blockRoot ∧ served.index = sidecar.index := by
  obtain ⟨served, found⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr ⟨sidecar, available, by simp [root]⟩ :
      (held.find? fun other => decide (identifier.blockRoot = other.blockRoot ∧
        other.index = sidecar.index)).isSome)
  have matched := List.find?_some found
  have same : identifier.blockRoot = served.blockRoot ∧ served.index = sidecar.index :=
    of_decide_eq_true matched
  refine ⟨served, ?_, same.1 ▸ root, same.2⟩
  exact List.mem_flatMap.mpr ⟨identifier, Array.mem_toList_iff.mpr requested,
    List.mem_filterMap.mpr ⟨sidecar.index, Array.mem_toList_iff.mpr index, found⟩⟩

/-- The roots and indices of the response are the requested pairs that the node holds, in order. -/
theorem map_serveColumnsByRoot :
    -- Read the block root and column index of each served sidecar.
    (serveColumnsByRoot held rootRequest).map (fun sidecar => (sidecar.blockRoot, sidecar.index)) =
      -- Read the pairs in request order, including repeated identifiers and indices.
      (rootRequest.data.toList.flatMap fun identifier =>
        identifier.columns.data.toList.map fun index => (identifier.blockRoot, index)).filter
          -- Keep every pair for which the node holds a sidecar.
          fun pair => held.any fun sidecar =>
            decide (pair.1 = sidecar.blockRoot ∧ sidecar.index = pair.2) := by
  rw [serveColumnsByRoot, List.map_flatMap, List.filter_flatMap]
  apply List.flatMap_congr
  intro id _
  induction id.columns.data.toList with
  | nil => rfl
  | cons index rest ih =>
    -- A successful lookup keeps one occurrence, even if several held sidecars match.
    let wanted := fun s : ResponseSidecar => decide (id.blockRoot = s.blockRoot ∧ s.index = index)
    have available : held.any wanted = (held.find? wanted).isSome := by
      rw [Bool.eq_iff_iff, List.any_eq_true, List.find?_isSome]
    simp only [List.filterMap_cons, List.map_cons, List.filter_cons]
    unfold wanted at available
    rw [available]
    cases found : held.find? (fun s => decide (id.blockRoot = s.blockRoot ∧ s.index = index)) with
    | none => exact ih
    | some sidecar =>
      have matched := List.find?_some found
      have same : id.blockRoot = sidecar.blockRoot ∧ sidecar.index = index :=
        of_decide_eq_true matched
      simp only [Option.isSome_some, ↓reduceIte, List.map_cons, ih, List.cons.injEq,
        Prod.mk.injEq, and_true]
      exact ⟨same.1.symm, same.2⟩

/-- The answer by root reaches the requested count exactly when the node holds every pair. -/
theorem length_serveColumnsByRoot_eq_iff :
    -- The response contains one sidecar per requested index, counting repetitions.
    (serveColumnsByRoot held rootRequest).length = rootRequest.columnCount ↔
      -- Each identifier has a held match for each of its indices.
      ∀ identifier ∈ rootRequest.data, ∀ index ∈ identifier.columns.data,
        ∃ sidecar ∈ held, identifier.blockRoot = sidecar.blockRoot ∧ sidecar.index = index := by
  let pairs := rootRequest.data.toList.flatMap fun id =>
    id.columns.data.toList.map fun index => (id.blockRoot, index)
  have size : pairs.length =
      (rootRequest.data.toList.map fun id => id.columns.data.size).sum := by
    simp [pairs, List.length_flatMap]
  rw [Validity.columnCount_eq]
  -- Filtering keeps the full length exactly when it keeps every pair.
  rw [← List.length_map (f := fun s : ResponseSidecar => (s.blockRoot, s.index)),
    map_serveColumnsByRoot, ← size, List.length_filter_eq_length_iff]
  simp [List.mem_flatMap, List.mem_map]
  exact ⟨fun h id mem index => h index id mem, fun h index id mem => h id mem index⟩

/-- The response is nonempty exactly when the node holds a requested sidecar. -/
theorem serveColumnsByRoot_ne_nil_iff :
    -- The node serves at least one sidecar.
    serveColumnsByRoot held rootRequest ≠ [] ↔
      -- The node holds a sidecar with a root and index that the request names together.
      ∃ sidecar ∈ held, ∃ identifier ∈ rootRequest.data,
        identifier.blockRoot = sidecar.blockRoot ∧ sidecar.index ∈ identifier.columns.data := by
  constructor
  · intro nonempty
    obtain ⟨sidecar, served⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact ⟨sidecar, held_and_requested_of_mem_serveColumnsByRoot served⟩
  · rintro ⟨sidecar, available, identifier, requested, root, index⟩
    obtain ⟨served, mem, -⟩ :=
      exists_mem_serveColumnsByRoot_of_held available requested root index
    exact List.ne_nil_of_mem mem

end

end EthLib.Consensus.Proofs.ReqResp.ColumnServing
