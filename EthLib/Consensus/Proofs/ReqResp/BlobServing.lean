module

public import EthLib.Consensus.Proofs.ReqResp.Validity
public import EthLib.Consensus.ReqResp.BlobServing
import EthLib.Base.Proofs.ListChain
import EthLib.Consensus.Proofs.ReqResp.Serving
import EthLib.Consensus.Proofs.Time
import EthLib.Base.Proofs.Uint64
import Batteries.Data.UInt
import Mathlib.Data.List.Chain

/-!
# `Consensus.Proofs.ReqResp.BlobServing`

A node answers ResourceUnavailable exactly when the range starts below its earliest slot.

It gives the blob window's first slot in closed form, and when a node serves from a slot.

When the held slots increase and each block has at most the blobs of the fork, two facts hold.

The answer passes its check, and it holds every sidecar of the first block in range with blobs.

The second fact also needs a positive block limit.
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.ReqResp.BlobServing

open EthLib.Base EthLib.Consensus

variable {preset : Preset} {config : Config} {fork : Base.Fork} {history : BlobHistory}
  {request : BlobSidecarsByRangeRequest} {sidecars : List ResponseSidecar}

/-- The first slot of the window of blob requests, in closed form, when it has a 64-bit value.

It is the first slot of the Deneb epoch or of the epoch `m` epochs ago, whichever is later.

Before epoch `m`, the difference is zero, so the window starts at the Deneb epoch. -/
theorem blobRequestWindowStart_ok_iff {currentEpoch : Epoch} {start : Slot} :
    -- The window of blob requests starts at the slot.
    blobRequestWindowStart (preset := preset) config currentEpoch = .ok start ↔
      -- The first slot of the later epoch is below `2^64`.
      max (currentEpoch.toNat - config.MIN_EPOCHS_FOR_BLOB_SIDECARS_REQUESTS.toNat)
          config.DENEB_FORK_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 ∧
        -- The window starts at that slot.
        start.toNat =
          max (currentEpoch.toNat - config.MIN_EPOCHS_FOR_BLOB_SIDECARS_REQUESTS.toNat)
            config.DENEB_FORK_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat := by
  unfold blobRequestWindowStart
  rw [computeStartSlotAtEpoch_ok_iff, UInt64.toNat_max, Uint64.toNat_saturatingSub]

/-- A node answers ResourceUnavailable exactly when the range starts below its earliest slot. -/
theorem serveBlobsByRange_eq_resourceUnavailable_iff :
    serveBlobsByRange config fork history request = .resourceUnavailable ↔
      request.startSlot < history.earliestAvailableSlot := by
  unfold serveBlobsByRange
  split <;> simp_all

/-- A node does not refuse any request from a slot exactly when it holds its blobs from there.

Applied at the start of the blob window, it says when a node refuses no request in the window.

That is the window that the networking text asks a node to serve. -/
theorem serveBlobsByRange_ne_resourceUnavailable_from_iff {start : Slot} :
    -- Every request from the slot is not refused with ResourceUnavailable.
    (∀ request : BlobSidecarsByRangeRequest, start ≤ request.startSlot →
        serveBlobsByRange config fork history request ≠ .resourceUnavailable) ↔
      -- The earliest available slot is at most the slot.
      history.earliestAvailableSlot ≤ start := by
  simp only [ne_eq, serveBlobsByRange_eq_resourceUnavailable_iff, UInt64.not_lt]
  exact ⟨fun served => served ⟨start, 0⟩ (UInt64.le_refl _),
    fun held _ fromStart => UInt64.le_trans held fromStart⟩

/-- A sidecar of a block has its slot and root, and an index below its number of blobs. -/
private theorem mem_blobRow {block : Slot × Root × Nat} {sidecar : ResponseSidecar}
    (mem : sidecar ∈ BlobHistory.blobRow block) :
    sidecar.slot = block.1 ∧ sidecar.blockRoot = block.2.1 ∧
      ∃ index < block.2.2, sidecar.index = index.toUInt64 := by
  obtain ⟨index, inRange, rfl⟩ := List.mem_map.mp mem
  exact ⟨rfl, rfl, index, List.mem_range.mp inRange, rfl⟩

/-- The sidecars of one block follow each other. -/
private theorem isChain_blobRow {block : Slot × Root × Nat} (small : block.2.2 < 2 ^ 64) :
    (BlobHistory.blobRow block).IsChain fun a b => ResponseSidecar.nextBlob a b = true := by
  rw [List.isChain_iff_getElem]
  intro i h
  simp only [BlobHistory.blobRow, List.length_map, List.length_range] at h
  rw [Validity.nextBlob_iff]
  left
  simp only [BlobHistory.blobRow, List.getElem_map, List.getElem_range, Nat.toUInt64_eq,
    UInt64.toNat_ofNat', true_and]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The sidecars of blocks in increasing order of slot form a chain that starts at index 0. -/
private theorem flatten_blobRows {blocks : List (Slot × Root × Nat)}
    -- The slots of the blocks increase.
    (ascending : blocks.Pairwise fun a b => a.1 < b.1)
    -- Each block has fewer than `2^64` blobs.
    (small : ∀ block ∈ blocks, block.2.2 < 2 ^ 64) :
    -- Each sidecar is the next blob of its block, or the first blob of a later block.
    ((blocks.map BlobHistory.blobRow).flatten.IsChain
        fun a b => ResponseSidecar.nextBlob a b = true) ∧
      -- The first sidecar, if any, has index 0.
      (∀ first ∈ (blocks.map BlobHistory.blobRow).flatten.head?, first.index = 0) ∧
      -- Each sidecar has the slot of one of the blocks.
      ∀ sidecar ∈ (blocks.map BlobHistory.blobRow).flatten,
        ∃ block ∈ blocks, sidecar.slot = block.1 := by
  induction blocks with
  | nil => simp
  | cons block rest ih =>
    obtain ⟨later, ascendingRest⟩ := List.pairwise_cons.mp ascending
    obtain ⟨chain, head, slots⟩ :=
      ih ascendingRest fun b mem => small b (List.mem_cons_of_mem _ mem)
    simp only [List.map_cons, List.flatten_cons]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.isChain_append]
      refine ⟨isChain_blobRow (small block List.mem_cons_self), chain, ?_⟩
      intro last lastMem first firstMem
      obtain ⟨lastSlot, -, -⟩ := mem_blobRow (List.mem_of_getLast? lastMem)
      obtain ⟨b, bMem, firstSlot⟩ := slots first (List.mem_of_head? firstMem)
      rw [Validity.nextBlob_iff]
      right
      exact ⟨lastSlot ▸ firstSlot ▸ later b bMem, head first firstMem⟩
    · intro first firstMem
      cases rowEq : BlobHistory.blobRow block with
      | nil => rw [rowEq, List.nil_append] at firstMem; exact head first firstMem
      | cons x xs =>
        rw [rowEq, List.cons_append, List.head?_cons, Option.mem_some_iff] at firstMem
        subst firstMem
        have pos : 0 < block.2.2 := by
          have := congrArg List.length rowEq
          simp only [BlobHistory.blobRow, List.length_map, List.length_range,
            List.length_cons] at this
          omega
        have := congrArg List.head? rowEq
        simp only [BlobHistory.blobRow, List.head?_map, List.head?_range, List.head?_cons] at this
        simp only [show block.2.2 ≠ 0 by omega, ↓reduceIte, Option.map_some,
          Option.some.injEq] at this
        rw [← this]
        rfl
    · intro sidecar mem
      rcases List.mem_append.mp mem with inRow | inRest
      · exact ⟨block, List.mem_cons_self, (mem_blobRow inRow).1⟩
      · obtain ⟨b, bMem, slot⟩ := slots sidecar inRest
        exact ⟨b, List.mem_cons_of_mem _ bMem, slot⟩

/-- The blocks of a list have at most its length times a bound of blobs, when each is within it. -/
private theorem sum_length_blobRow_le {blocks : List (Slot × Root × Nat)} {most : Nat}
    (bounded : ∀ block ∈ blocks, block.2.2 ≤ most) :
    (blocks.map fun block => (BlobHistory.blobRow block).length).sum ≤ blocks.length * most := by
  induction blocks with
  | nil => simp
  | cons block rest ih =>
    have here := bounded block List.mem_cons_self
    have there := ih fun b mem => bounded b (List.mem_cons_of_mem _ mem)
    simp only [List.map_cons, List.sum_cons, List.length_cons, BlobHistory.blobRow,
      List.length_map, List.length_range] at here there ⊢
    rw [Nat.succ_mul]
    omega

/-- **The check accepts the blob sidecars that a node serves for a request by range.**

It needs held blocks whose slots increase, each with at most the blobs of a block at the fork. -/
theorem isValidBlobSidecarsByRangeResponse_of_serveBlobsByRange
    -- The slots increase along the blocks that the node holds, so no two blocks share a slot.
    (ascending : history.blocks.Pairwise fun a b => a.1 < b.1)
    -- Each held block has at most the most blobs of a block at the fork.
    (bounded : ∀ block ∈ history.blocks, block.2.2 ≤ (maxBlobSidecarsPerBlock config fork).toNat)
    -- The node serves these sidecars for the request.
    (served : serveBlobsByRange config fork history request = .sidecars sidecars) :
    -- They are a valid response to the request.
    isValidBlobSidecarsByRangeResponse config fork request sidecars = true := by
  unfold serveBlobsByRange at served
  split at served
  · cases served
  rw [BlobsByRangeAnswer.sidecars.injEq] at served
  subst served
  -- The blocks of the range.
  generalize blocksEq : itemsInRange Prod.fst request.startSlot request.count
    request.count.toNat history.blocks = blocks
  have sub : blocks.Sublist history.blocks := blocksEq ▸ Serving.itemsInRange_sublist
  have inRange : ∀ block ∈ blocks, InCountRange request.startSlot request.count block.1 :=
    fun _ mem => Serving.inCountRange_of_mem_itemsInRange (blocksEq ▸ mem)
  have fewBlocks : blocks.length ≤ request.count.toNat :=
    blocksEq ▸ Nat.le_trans Serving.length_itemsInRange_le (Nat.min_le_left _ _)
  have boundedHere : ∀ block ∈ blocks,
      block.2.2 ≤ (maxBlobSidecarsPerBlock config fork).toNat :=
    fun block mem => bounded block (sub.subset mem)
  have small : ∀ block ∈ blocks, block.2.2 < 2 ^ 64 :=
    fun block mem => Nat.lt_of_le_of_lt (boundedHere block mem) (UInt64.toNat_lt _)
  obtain ⟨chain, head, slots⟩ := flatten_blobRows (ascending.sublist sub) small
  have pre := Serving.wholeRowsWithin_prefix (computeMaxRequestBlobSidecars config fork)
    (blocks.map BlobHistory.blobRow)
  -- Each sidecar is a sidecar of a block of the range.
  have origin : ∀ sidecar ∈ wholeRowsWithin (computeMaxRequestBlobSidecars config fork)
      (blocks.map BlobHistory.blobRow), ∃ block ∈ blocks, sidecar ∈ BlobHistory.blobRow block := by
    intro sidecar mem
    obtain ⟨row, rowMem, inRow⟩ := List.mem_flatten.mp (pre.subset mem)
    obtain ⟨block, blockMem, rfl⟩ := List.mem_map.mp rowMem
    exact ⟨block, blockMem, inRow⟩
  -- The joined rows have at most the count times the most blobs of a block.
  have total : ((blocks.map BlobHistory.blobRow).flatten).length ≤
      request.count.toNat * (maxBlobSidecarsPerBlock config fork).toNat := by
    rw [List.length_flatten]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ fewBlocks)
    rw [List.map_map]
    exact sum_length_blobRow_le boundedHere
  simp only [isValidBlobSidecarsByRangeResponse, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  refine ⟨⟨⟨⟨Nat.le_trans pre.length_le total, Serving.length_wholeRowsWithin_le _ _⟩, ?_⟩, ?_⟩, ?_⟩
  · intro sidecar mem
    obtain ⟨block, blockMem, inRow⟩ := origin sidecar mem
    obtain ⟨slot, -, index, below, indexEq⟩ := mem_blobRow inRow
    refine ⟨?_, ?_⟩
    · rw [slot]; exact inRange block blockMem
    · have bound := boundedHere block blockMem
      rw [indexEq, Nat.toUInt64_eq, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by have := UInt64.toNat_lt (maxBlobSidecarsPerBlock config fork); omega)]
      omega
  · cases firstEq : (wholeRowsWithin (computeMaxRequestBlobSidecars config fork)
      (blocks.map BlobHistory.blobRow)).head? with
    | none => rfl
    | some first =>
      obtain ⟨rest, joined⟩ := pre
      simp only [Option.all_some, beq_iff_eq]
      refine head first ?_
      rw [← joined, List.head?_append, firstEq]
      rfl
  · exact isChain_eq_true.mpr (chain.infix pre.isInfix)

/-- A row of blobs that follows only empty rows, and fits, starts the rows within a cap. -/
private theorem blobRow_prefix_wholeRowsWithin {cap : Nat} {block : Slot × Root × Nat}
    {blocks : List (Slot × Root × Nat)}
    -- Each block has at most `cap` blobs.
    (small : ∀ b ∈ blocks, b.2.2 ≤ cap)
    -- The block is the first one with blobs.
    (first : (blocks.filter fun b => decide (0 < b.2.2)).head? = some block) :
    -- Its row starts the rows within the cap.
    BlobHistory.blobRow block <+: wholeRowsWithin cap (blocks.map BlobHistory.blobRow) := by
  induction blocks with
  | nil => simp at first
  | cons b rest ih =>
    have fits := small b List.mem_cons_self
    have lengthEq : (BlobHistory.blobRow b).length = b.2.2 := by simp [BlobHistory.blobRow]
    simp only [List.map_cons, wholeRowsWithin, lengthEq, fits, ↓reduceIte]
    by_cases pos : 0 < b.2.2
    · rw [List.filter_cons_of_pos (by simpa using pos), List.head?_cons,
        Option.some.injEq] at first
      subst first
      exact List.prefix_append _ _
    · rw [List.filter_cons_of_neg (by simpa using pos)] at first
      have zero : b.2.2 = 0 := by omega
      have empty : BlobHistory.blobRow b = [] := by simp [BlobHistory.blobRow, zero]
      rw [empty, List.nil_append, zero, Nat.sub_zero]
      exact ih (fun other mem => small other (List.mem_cons_of_mem _ mem)) first

/-- **A node serves every blob sidecar of the first block in the range that has blobs.**

It concerns an answer that is not ResourceUnavailable.

The source asks for at least those sidecars, when the node holds them. -/
theorem blobRow_prefix_serveBlobsByRange {block : Slot × Root × Nat}
    -- The slots increase along the blocks that the node holds, so no two blocks share a slot.
    (ascending : history.blocks.Pairwise fun a b => a.1 < b.1)
    -- Each held block has at most the most blobs of a block at the fork.
    (bounded : ∀ block ∈ history.blocks, block.2.2 ≤ (maxBlobSidecarsPerBlock config fork).toNat)
    -- The block limit of Deneb is positive, as on every network.
    (positive : 0 < config.MAX_REQUEST_BLOCKS_DENEB.toNat)
    -- The node serves these sidecars for the request.
    (served : serveBlobsByRange config fork history request = .sidecars sidecars)
    -- The block is the first held block in the requested slots that has blobs.
    (first : (history.blocks.filter fun b => decide (InCountRange request.startSlot
      request.count b.1) && decide (0 < b.2.2)).head? = some block) :
    -- The sidecars start with every blob sidecar of that block.
    BlobHistory.blobRow block <+: sidecars := by
  unfold serveBlobsByRange at served
  split at served
  · cases served
  rw [BlobsByRangeAnswer.sidecars.injEq] at served
  subst served
  -- With a limit at least the count, the blocks of the range are all the held blocks there.
  let inRange := fun b : Slot × Root × Nat =>
    decide (InCountRange request.startSlot request.count b.1)
  have whole : itemsInRange Prod.fst request.startSlot request.count request.count.toNat
      history.blocks = history.blocks.filter inRange := by
    have large := Serving.itemsInRange_eq_filter_take_limit (slotOf := Prod.fst)
      (startSlot := request.startSlot) (count := request.count)
      (limit := history.blocks.length + request.count.toNat) ascending
    have exact := Serving.itemsInRange_eq_filter (slotOf := Prod.fst)
      (startSlot := request.startSlot) (count := request.count)
      (limit := history.blocks.length + request.count.toNat) ascending
    have cut := Serving.itemsInRange_eq_filter (slotOf := Prod.fst)
      (startSlot := request.startSlot) (count := request.count)
      (limit := request.count.toNat) ascending
    rw [List.take_of_length_le (Nat.le_trans (List.length_filter_le _ _)
      (Nat.le_add_right _ _))] at large
    rw [Nat.min_eq_left (Nat.le_add_left _ _)] at exact
    rw [cut, Nat.min_self, ← exact, large]
  rw [whole]
  refine blobRow_prefix_wholeRowsWithin (fun b mem => ?_) ?_
  · have bound := bounded b (List.mem_of_mem_filter mem)
    unfold computeMaxRequestBlobSidecars
    exact Nat.le_trans bound (Nat.le_mul_of_pos_left _ positive)
  · rw [List.filter_filter]
    rw [← first]
    congr 2
    funext b
    exact Bool.and_comm _ _

end EthLib.Consensus.Proofs.ReqResp.BlobServing
