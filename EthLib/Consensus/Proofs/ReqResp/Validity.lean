module

public import EthLib.Consensus.Proofs.ForkDigest
public import EthLib.Consensus.ReqResp.Validity
import Mathlib.Data.List.SplitBy

/-!
# `Consensus.Proofs.ReqResp.Validity`

What the validity of a response says about its blocks or sidecars.
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.ReqResp.Validity

open EthLib.Consensus

/-- A relation holds between each item and the next exactly when the check passes. -/
theorem allAdjacent_iff {α : Type} (r : α → α → Bool) (items : List α) :
    allAdjacent r items = true ↔
      ∀ i (h : i + 1 < items.length), r items[i] items[i + 1] = true := by
  induction items with
  | nil => simp [allAdjacent]
  | cons a rest ih =>
    cases rest with
    | nil => simp [allAdjacent]
    | cons b rest =>
      simp only [allAdjacent, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨first, next⟩ i h
        cases i with
        | zero => simpa using first
        | succ i => exact next i (by simp at h ⊢; omega)
      · intro all
        exact ⟨by simpa using all 0 (by simp),
          fun i h => all (i + 1) (by simp at h ⊢; omega)⟩

/-- When a check passes on each item and the next, a transitive relation it implies holds pairwise.
-/
theorem pairwise_of_allAdjacent {α : Type} {r : α → α → Bool} {s : α → α → Prop}
    (step : ∀ a b, r a b = true → s a b) (trans : ∀ a b c, s a b → s b c → s a c)
    {items : List α} (adjacent : allAdjacent r items = true) : items.Pairwise s := by
  induction items with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    cases rest with
    | nil => exact List.pairwise_singleton _ _
    | cons b rest =>
      simp only [allAdjacent, Bool.and_eq_true] at adjacent
      have tail := ih adjacent.2
      refine List.Pairwise.cons ?_ tail
      intro c mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact step _ _ adjacent.1
      · exact trans _ _ _ (step _ _ adjacent.1) (List.rel_of_pairwise_cons tail mem)

/-- The slots of a list increase from each block to the next exactly when the check passes. -/
theorem slotsAscending_iff (blocks : List ResponseBlock) :
    ResponseBlock.slotsAscending blocks = true ↔
      ∀ i (h : i + 1 < blocks.length), blocks[i].slot < blocks[i + 1].slot := by
  simp [ResponseBlock.slotsAscending, allAdjacent_iff]

/-- Each block of a list names the one before it as its parent exactly when the check passes. -/
theorem parentsLinked_iff (blocks : List ResponseBlock) :
    ResponseBlock.parentsLinked blocks = true ↔
      ∀ i (h : i + 1 < blocks.length), blocks[i + 1].parentRoot = blocks[i].root := by
  simp [ResponseBlock.parentsLinked, allAdjacent_iff]

/-- When the slots increase from each block to the next, they increase along the whole list. -/
theorem pairwise_of_slotsAscending {blocks : List ResponseBlock}
    (ascending : ResponseBlock.slotsAscending blocks = true) :
    blocks.Pairwise (fun a b => a.slot < b.slot) := by
  unfold ResponseBlock.slotsAscending at ascending
  exact pairwise_of_allAdjacent (s := fun (a b : ResponseBlock) => a.slot < b.slot)
    (fun _ _ h => of_decide_eq_true h) (fun _ _ _ => UInt64.lt_trans) ascending

/-- The rules that a valid response to a request for blocks by range meets, and no others. -/
theorem isValidBlocksByRangeResponse_iff (config : Config) (fork : Base.Fork)
    (request : BeaconBlocksByRangeRequest) (blocks : List ResponseBlock) :
    -- The response is valid exactly when these rules hold.
    isValidBlocksByRangeResponse config fork request blocks = true ↔
      -- The response has at most the count of blocks.
      blocks.length ≤ request.count.toNat ∧
      -- The response has at most the most blocks that a request may ask for at the fork.
      blocks.length ≤ (config.maxRequestBlocks fork).toNat ∧
      -- Each block lies in the requested slots, from the start slot for the count of slots.
      (∀ block ∈ blocks, request.startSlot.toNat ≤ block.slot.toNat ∧
        block.slot.toNat < request.startSlot.toNat + request.count.toNat) ∧
      -- The slots increase from each block to the next.
      (∀ i (h : i + 1 < blocks.length), blocks[i].slot < blocks[i + 1].slot) ∧
      -- When the step is 1, each block names the one before it as its parent.
      (request.step = 1 →
        ∀ i (h : i + 1 < blocks.length), blocks[i + 1].parentRoot = blocks[i].root) := by
  simp only [isValidBlocksByRangeResponse, BeaconBlocksByRangeRequest.containsSlot,
    Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, List.all_eq_true,
    slotsAscending_iff, parentsLinked_iff, and_assoc, Decidable.imp_iff_not_or]
  simp only [InCountRange]

/-- A valid response for blocks by range with step 1 is a chain in the requested slots. -/
theorem chain_of_isValidBlocksByRangeResponse {config : Config} {fork : Base.Fork}
    {request : BeaconBlocksByRangeRequest} {blocks : List ResponseBlock}
    -- The response is valid for the request at the fork.
    (valid : isValidBlocksByRangeResponse config fork request blocks = true)
    -- The step of the request is 1.
    (step : request.step = 1) :
    -- The response has at most the count of blocks.
    blocks.length ≤ request.count.toNat ∧
      -- Each block lies in the requested slots, from the start slot for the count of slots.
      (∀ block ∈ blocks, request.startSlot.toNat ≤ block.slot.toNat ∧
        block.slot.toNat < request.startSlot.toNat + request.count.toNat) ∧
      -- The slots increase along the whole list.
      blocks.Pairwise (fun a b => a.slot < b.slot) ∧
      -- Each block names the one before it as its parent.
      ∀ i (h : i + 1 < blocks.length), blocks[i + 1].parentRoot = blocks[i].root := by
  obtain ⟨count, -, slots, ascending, linked⟩ :=
    (isValidBlocksByRangeResponse_iff config fork request blocks).mp valid
  exact ⟨count, slots, pairwise_of_slotsAscending ((slotsAscending_iff blocks).mpr ascending),
    linked step⟩

/-- The rules that a valid response to a request for blocks by root meets, and no others.

It has at most as many blocks as requested roots.

The root of each of its blocks is a requested root. -/
theorem isValidBlocksByRootResponse_iff {config : Config} {fork : Base.Fork}
    (request : BeaconBlocksByRootRequest config fork) (blocks : List ResponseBlock) :
    isValidBlocksByRootResponse request blocks = true ↔
      blocks.length ≤ request.data.size ∧ ∀ block ∈ blocks, block.root ∈ request.data := by
  simp [isValidBlocksByRootResponse, List.all_eq_true]

/-- The rules that a valid response to a request for blocks by head meets, and no others. -/
theorem isValidBlocksByHeadResponse_iff (config : Config) (request : BeaconBlocksByHeadRequest)
    (blocks : List ResponseBlock) :
    -- The response is valid exactly when these rules hold.
    isValidBlocksByHeadResponse config request blocks = true ↔
      -- The response has at most the count of blocks.
      blocks.length ≤ request.count.toNat ∧
      -- The response has at most the most blocks that a request may ask for from Deneb.
      blocks.length ≤ config.MAX_REQUEST_BLOCKS_DENEB.toNat ∧
      -- Its first block, if any, has the requested root.
      (∀ h : 0 < blocks.length, blocks[0].root = request.beaconRoot) ∧
      -- Each block after the first has a lower slot than the one before it.
      (∀ i (h : i + 1 < blocks.length),
        blocks[i + 1].slot < blocks[i].slot ∧
          -- Each block after the first is the parent of the one before it.
          blocks[i].parentRoot = blocks[i + 1].root) := by
  simp only [isValidBlocksByHeadResponse, ResponseBlock.ancestryLinked, Bool.and_eq_true,
    decide_eq_true_eq, allAdjacent_iff, beq_iff_eq, and_assoc]
  cases blocks with
  | nil => simp
  | cons first rest => simp

/-- In a valid response to a request for blocks by head, slots decrease along the whole list.

So no two of its blocks have the same slot. -/
theorem pairwise_of_isValidBlocksByHeadResponse {config : Config}
    {request : BeaconBlocksByHeadRequest} {blocks : List ResponseBlock}
    (valid : isValidBlocksByHeadResponse config request blocks = true) :
    blocks.Pairwise (fun a b => b.slot < a.slot) := by
  simp only [isValidBlocksByHeadResponse, ResponseBlock.ancestryLinked, Bool.and_eq_true] at valid
  exact pairwise_of_allAdjacent (s := fun (a b : ResponseBlock) => b.slot < a.slot)
    (fun _ _ h => of_decide_eq_true (Bool.and_eq_true _ _ ▸ h).1)
    (fun _ _ _ ab bc => UInt64.lt_trans bc ab) valid.2

/-- The rules that a valid response for light client updates by range meets, and no others. -/
theorem isValidLightClientUpdatesByRangeResponse_iff (preset : Preset) (config : Config)
    (genesisValidatorsRoot : Root) (request : LightClientUpdatesByRangeRequest)
    (updates : List ResponseUpdate) :
    -- The response is valid exactly when these rules hold.
    isValidLightClientUpdatesByRangeResponse preset config genesisValidatorsRoot request updates =
        true ↔
      -- The response has at most the count of updates.
      updates.length ≤ request.count.toNat ∧
      -- The response has at most 128 updates.
      updates.length ≤ 128 ∧
      -- The period of the attested header of each update lies in the requested periods.
      (∀ update ∈ updates,
        (request.startPeriod.toNat ≤
            (computeSyncCommitteePeriodAtSlot preset update.attestedSlot).toNat ∧
          (computeSyncCommitteePeriodAtSlot preset update.attestedSlot).toNat <
            request.startPeriod.toNat + request.count.toNat) ∧
        -- The epoch of that header is from Altair.
        Base.Fork.altair ≤ config.consensusForkAtEpoch
          (computeEpochAtSlot preset update.attestedSlot) ∧
        -- The digest of the update is the fork digest of that epoch.
        computeForkDigest config genesisValidatorsRoot
          (computeEpochAtSlot preset update.attestedSlot) = .ok update.digest) ∧
      -- The period of each update is the period after that of the update before it.
      (∀ i (h : i + 1 < updates.length),
        (computeSyncCommitteePeriodAtSlot preset updates[i + 1].attestedSlot).toNat =
          (computeSyncCommitteePeriodAtSlot preset updates[i].attestedSlot).toNat + 1) := by
  have limit : MAX_REQUEST_LIGHT_CLIENT_UPDATES.toNat = 128 := rfl
  simp only [isValidLightClientUpdatesByRangeResponse, ResponseUpdate.digestMatches,
    lightClientDigestMatches, Base.toOption_eq_some_iff, lightClientUpdatesLimit, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, allAdjacent_iff, beq_iff_eq, Nat.le_min]
  simp only [ResponseUpdate.period, InCountRange, limit, and_assoc]
  constructor <;> exact fun h => ⟨h.2.1, h.1, h.2.2.1, h.2.2.2⟩

/-- When each update has the period after that of the update before it, periods have no gap.

The period of each update is the period of the first update plus the index of the update. -/
private theorem period_eq_of_consecutive {preset : Preset} {updates : List ResponseUpdate}
    (next : ∀ i (h : i + 1 < updates.length),
      (computeSyncCommitteePeriodAtSlot preset updates[i + 1].attestedSlot).toNat =
        (computeSyncCommitteePeriodAtSlot preset updates[i].attestedSlot).toNat + 1)
    (i : Nat) (h : i < updates.length) :
    (computeSyncCommitteePeriodAtSlot preset updates[i].attestedSlot).toNat =
      (computeSyncCommitteePeriodAtSlot preset (updates[0]'(by omega)).attestedSlot).toNat + i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [next i h, ih (by omega)]; omega

/-- In a valid response for light client updates by range, periods have no gap. -/
theorem period_eq_of_isValidLightClientUpdatesByRangeResponse {preset : Preset}
    {config : Config} {genesisValidatorsRoot : Root} {request : LightClientUpdatesByRangeRequest}
    {updates : List ResponseUpdate}
    -- The response is valid for the request.
    (valid : isValidLightClientUpdatesByRangeResponse preset config genesisValidatorsRoot request
      updates = true)
    -- An index `i` of an update.
    (i : Nat) (h : i < updates.length) :
    -- The period of the update is the period of the first update plus its index.
    (computeSyncCommitteePeriodAtSlot preset updates[i].attestedSlot).toNat =
      (computeSyncCommitteePeriodAtSlot preset (updates[0]'(by omega)).attestedSlot).toNat + i :=
  period_eq_of_consecutive
    ((isValidLightClientUpdatesByRangeResponse_iff preset config genesisValidatorsRoot request
      updates).mp valid).2.2.2 i h

/-- The check of light client updates by range needs no bound of its length by the count. -/
theorem isValidLightClientUpdatesByRangeResponse_iff_without_count (preset : Preset)
    (config : Config) (genesisValidatorsRoot : Root) (request : LightClientUpdatesByRangeRequest)
    (updates : List ResponseUpdate) :
    -- The response is valid exactly when it meets the other rules of the check.
    isValidLightClientUpdatesByRangeResponse preset config genesisValidatorsRoot request updates =
        true ↔
      -- The response has at most 128 updates.
      updates.length ≤ 128 ∧
      -- The period of the attested header of each update lies in the requested periods.
      (∀ update ∈ updates,
        (request.startPeriod.toNat ≤
            (computeSyncCommitteePeriodAtSlot preset update.attestedSlot).toNat ∧
          (computeSyncCommitteePeriodAtSlot preset update.attestedSlot).toNat <
            request.startPeriod.toNat + request.count.toNat) ∧
        -- The epoch of that header is from Altair.
        Base.Fork.altair ≤ config.consensusForkAtEpoch
          (computeEpochAtSlot preset update.attestedSlot) ∧
        -- The digest of the update is the fork digest of that epoch.
        computeForkDigest config genesisValidatorsRoot
          (computeEpochAtSlot preset update.attestedSlot) = .ok update.digest) ∧
      -- The period of each update is the period after that of the update before it.
      (∀ i (h : i + 1 < updates.length),
        (computeSyncCommitteePeriodAtSlot preset updates[i + 1].attestedSlot).toNat =
          (computeSyncCommitteePeriodAtSlot preset updates[i].attestedSlot).toNat + 1) := by
  rw [isValidLightClientUpdatesByRangeResponse_iff]
  refine ⟨fun ⟨_, rest⟩ => rest, fun ⟨limit, each, next⟩ => ⟨?_, limit, each, next⟩⟩
  -- The first update starts at or after the start, and the last ends before the end of the range.
  rcases Nat.eq_zero_or_pos updates.length with empty | nonempty
  · omega
  have first := (each _ (List.getElem_mem (h := nonempty))).1.1
  have last := (each _ (List.getElem_mem (h := Nat.sub_lt nonempty Nat.one_pos))).1.2
  rw [period_eq_of_consecutive next _ (Nat.sub_lt nonempty Nat.one_pos)] at last
  omega

/-- In a valid response for light client updates by range, periods increase along the whole list.

So no two of its updates have the same period. -/
theorem pairwise_of_isValidLightClientUpdatesByRangeResponse {preset : Preset} {config : Config}
    {genesisValidatorsRoot : Root} {request : LightClientUpdatesByRangeRequest}
    {updates : List ResponseUpdate}
    (valid : isValidLightClientUpdatesByRangeResponse preset config genesisValidatorsRoot request
      updates = true) :
    updates.Pairwise (fun a b => computeSyncCommitteePeriodAtSlot preset a.attestedSlot <
      computeSyncCommitteePeriodAtSlot preset b.attestedSlot) := by
  simp only [isValidLightClientUpdatesByRangeResponse, Bool.and_eq_true] at valid
  exact pairwise_of_allAdjacent (s := fun (a b : ResponseUpdate) =>
      computeSyncCommitteePeriodAtSlot preset a.attestedSlot <
        computeSyncCommitteePeriodAtSlot preset b.attestedSlot)
    (fun _ _ h => UInt64.lt_iff_toNat_lt.mpr (by
      have := beq_iff_eq.mp h
      simp only [ResponseUpdate.period] at this
      omega))
    (fun _ _ _ => UInt64.lt_trans) valid.2

/-- On a chain whose digests name their forks, each digest of a valid response names its fork. -/
theorem firstEpochOfDigest_of_isValidLightClientUpdatesByRangeResponse {preset : Preset}
    {config : Config} {genesisValidatorsRoot : Root} {request : LightClientUpdatesByRangeRequest}
    {updates : List ResponseUpdate}
    -- The digests of the chain identify their forks.
    (identify : digestsIdentify config genesisValidatorsRoot = true)
    -- The response is valid for the request.
    (valid : isValidLightClientUpdatesByRangeResponse preset config genesisValidatorsRoot request
      updates = true)
    -- An update of the response.
    {update : ResponseUpdate} (member : update ∈ updates) :
    -- Its digest names the fork of the epoch of its attested header, the fork to decode it with.
    (firstEpochOfDigest config genesisValidatorsRoot update.digest).map
      config.consensusForkAtEpoch =
      some (config.consensusForkAtEpoch (computeEpochAtSlot preset update.attestedSlot)) :=
  firstEpochOfDigest_recovers identify
    (((isValidLightClientUpdatesByRangeResponse_iff preset config genesisValidatorsRoot request
      updates).mp valid).2.2.1 update member).2.2

/-- The rules that a valid response for a light client bootstrap meets, and no others. -/
theorem isValidLightClientBootstrapResponse_iff (preset : Preset) (config : Config)
    (genesisValidatorsRoot : Root) (request : Root) (bootstraps : List ResponseBootstrap) :
    -- The response is valid exactly when these rules hold.
    isValidLightClientBootstrapResponse preset config genesisValidatorsRoot request bootstraps =
        true ↔
      -- The response has at most one bootstrap.
      bootstraps.length ≤ 1 ∧
      -- The root of each bootstrap is the requested root.
      ∀ bootstrap ∈ bootstraps, bootstrap.root = request ∧
        -- The epoch of its header is from Altair.
        Base.Fork.altair ≤ config.consensusForkAtEpoch (computeEpochAtSlot preset bootstrap.slot) ∧
        -- Its digest is the fork digest of that epoch.
        computeForkDigest config genesisValidatorsRoot (computeEpochAtSlot preset bootstrap.slot) =
          .ok bootstrap.digest := by
  simp only [isValidLightClientBootstrapResponse, lightClientDigestMatches,
    Base.toOption_eq_some_iff, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq]

/-- On a chain whose digests name their forks, the digest of a valid bootstrap names its fork. -/
theorem firstEpochOfDigest_of_isValidLightClientBootstrapResponse {preset : Preset}
    {config : Config}
    {genesisValidatorsRoot : Root} {request : Root} {bootstraps : List ResponseBootstrap}
    -- The digests of the chain identify their forks.
    (identify : digestsIdentify config genesisValidatorsRoot = true)
    -- The response is valid for the requested root.
    (valid : isValidLightClientBootstrapResponse preset config genesisValidatorsRoot request
      bootstraps = true)
    -- A bootstrap of the response.
    {bootstrap : ResponseBootstrap} (member : bootstrap ∈ bootstraps) :
    -- Its digest names the fork of the epoch of its header, the fork to decode it with.
    (firstEpochOfDigest config genesisValidatorsRoot bootstrap.digest).map
      config.consensusForkAtEpoch =
      some (config.consensusForkAtEpoch (computeEpochAtSlot preset bootstrap.slot)) :=
  firstEpochOfDigest_recovers identify
    (((isValidLightClientBootstrapResponse_iff preset config genesisValidatorsRoot request
      bootstraps).mp valid).2 bootstrap member).2.2

/-- A blob sidecar may follow another when it is the next blob of its block or opens a later one.

The later block starts at index 0. -/
theorem nextBlob_iff (a b : ResponseSidecar) :
    ResponseSidecar.nextBlob a b = true ↔
      (a.slot = b.slot ∧ b.blockRoot = a.blockRoot ∧ b.index.toNat = a.index.toNat + 1) ∨
        (a.slot < b.slot ∧ b.index = 0) := by
  unfold ResponseSidecar.nextBlob
  by_cases same : a.slot = b.slot
  · simp [same]
  · simp [same]

/-- A column sidecar may follow another when it is a later column of its block, or at a later slot.
-/
theorem nextColumn_iff (a b : ResponseSidecar) :
    ResponseSidecar.nextColumn a b = true ↔
      (a.slot = b.slot ∧ b.blockRoot = a.blockRoot ∧ a.index < b.index) ∨ a.slot < b.slot := by
  unfold ResponseSidecar.nextColumn
  by_cases same : a.slot = b.slot
  · simp [same]
  · simp [same]

/-- One sidecar comes before another: at a lower slot, or in the same block with a lower index. -/
def _root_.EthLib.Consensus.ResponseSidecar.Before (a b : ResponseSidecar) : Prop :=
  a.slot < b.slot ∨ (a.slot = b.slot ∧ a.blockRoot = b.blockRoot ∧ a.index < b.index)

/-- Coming before is transitive. -/
theorem _root_.EthLib.Consensus.ResponseSidecar.Before.trans (a b c : ResponseSidecar) :
    ResponseSidecar.Before a b → ResponseSidecar.Before b c → ResponseSidecar.Before a c := by
  rintro (ab | ⟨ab, rab, iab⟩) (bc | ⟨bc, rbc, ibc⟩)
  · exact Or.inl (UInt64.lt_trans ab bc)
  · exact Or.inl (bc ▸ ab)
  · exact Or.inl (ab ▸ bc)
  · exact Or.inr ⟨ab.trans bc, rab.trans rbc, UInt64.lt_trans iab ibc⟩

/-- When each sidecar of a list comes before the later ones, two at one slot name one block.

The earlier of the two has the lower index. -/
theorem blockRoot_eq_of_pairwise_before {sidecars : List ResponseSidecar}
    (ordered : sidecars.Pairwise ResponseSidecar.Before) {i j : Nat} (before : i < j)
    (h : j < sidecars.length) (slot : sidecars[i].slot = sidecars[j].slot) :
    sidecars[i].blockRoot = sidecars[j].blockRoot ∧ sidecars[i].index < sidecars[j].index := by
  rcases List.pairwise_iff_getElem.mp ordered i j (by omega) h before with lower | ⟨-, root, index⟩
  · exact absurd slot (UInt64.ne_of_lt lower)
  · exact ⟨root, index⟩

/-- When each sidecar of a list comes before the later ones, any two at one slot name one block. -/
private theorem blockRoot_eq_of_mem {sidecars : List ResponseSidecar}
    (ordered : sidecars.Pairwise ResponseSidecar.Before) {a b : ResponseSidecar}
    (memA : a ∈ sidecars) (memB : b ∈ sidecars) (slot : a.slot = b.slot) :
    a.blockRoot = b.blockRoot := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp memA
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp memB
  rcases Nat.lt_trichotomy i j with lt | rfl | gt
  · exact (blockRoot_eq_of_pairwise_before ordered lt hj slot).1
  · rfl
  · exact (blockRoot_eq_of_pairwise_before ordered gt hi slot.symm).1.symm

/-- The rules that a valid response to a request for blob sidecars by range meets, and no others. -/
theorem isValidBlobSidecarsByRangeResponse_iff (config : Config) (fork : Base.Fork)
    (request : BlobSidecarsByRangeRequest) (sidecars : List ResponseSidecar) :
    -- The response is valid exactly when these rules hold.
    isValidBlobSidecarsByRangeResponse config fork request sidecars = true ↔
      -- The response has at most the count times the most blob sidecars of a block at the fork.
      sidecars.length ≤ request.count.toNat * (maxBlobSidecarsPerBlock config fork).toNat ∧
      -- The response has at most the block limit of Deneb times that most.
      sidecars.length ≤
        config.MAX_REQUEST_BLOCKS_DENEB.toNat * (maxBlobSidecarsPerBlock config fork).toNat ∧
      -- Each sidecar lies in the requested slots, from the start slot for the count of slots.
      (∀ sidecar ∈ sidecars, (request.startSlot.toNat ≤ sidecar.slot.toNat ∧
        sidecar.slot.toNat < request.startSlot.toNat + request.count.toNat) ∧
        -- Its index is below the most blob sidecars of a block.
        sidecar.index.toNat < (maxBlobSidecarsPerBlock config fork).toNat) ∧
      -- The first sidecar, if any, has index 0.
      (∀ h : 0 < sidecars.length, sidecars[0].index = 0) ∧
      -- Each next sidecar is the next blob of the same block, at the same slot.
      (∀ i (h : i + 1 < sidecars.length),
        (sidecars[i].slot = sidecars[i + 1].slot ∧
          sidecars[i + 1].blockRoot = sidecars[i].blockRoot ∧
          sidecars[i + 1].index.toNat = sidecars[i].index.toNat + 1) ∨
        -- Or else the next sidecar is at a later slot and has index 0.
        (sidecars[i].slot < sidecars[i + 1].slot ∧ sidecars[i + 1].index = 0)) := by
  simp only [isValidBlobSidecarsByRangeResponse, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, allAdjacent_iff, nextBlob_iff, and_assoc]
  unfold computeMaxRequestBlobSidecars
  simp only [InCountRange, and_assoc]
  cases sidecars with
  | nil => simp
  | cons first rest => simp

/-- In a valid response to a request for blob sidecars by range, each sidecar precedes later ones.

So along the whole list, its sidecars increase in slot, then in index within one block. -/
theorem pairwise_of_isValidBlobSidecarsByRangeResponse {config : Config} {fork : Base.Fork}
    {request : BlobSidecarsByRangeRequest} {sidecars : List ResponseSidecar}
    (valid : isValidBlobSidecarsByRangeResponse config fork request sidecars = true) :
    sidecars.Pairwise ResponseSidecar.Before := by
  simp only [isValidBlobSidecarsByRangeResponse, Bool.and_eq_true] at valid
  refine pairwise_of_allAdjacent (fun a b next => ?_) ResponseSidecar.Before.trans valid.2
  rcases (nextBlob_iff a b).mp next with ⟨slot, root, index⟩ | ⟨slot, -⟩
  · refine Or.inr ⟨slot, root.symm, ?_⟩
    rw [UInt64.lt_iff_toNat_lt]
    omega
  · exact Or.inl slot

/-- The rules that a valid response for column sidecars by range meets, and no others. -/
theorem isValidDataColumnSidecarsByRangeResponse_iff (preset : Preset) (config : Config)
    (request : DataColumnSidecarsByRangeRequest preset) (sidecars : List ResponseSidecar) :
    -- The response is valid exactly when these rules hold.
    isValidDataColumnSidecarsByRangeResponse preset config request sidecars = true ↔
      -- The response has at most the count times the number of columns.
      sidecars.length ≤ request.count.toNat * preset.NUMBER_OF_COLUMNS.toNat ∧
      -- The response has at most the block limit of Deneb times the number of columns.
      sidecars.length ≤ config.MAX_REQUEST_BLOCKS_DENEB.toNat * preset.NUMBER_OF_COLUMNS.toNat ∧
      -- Each sidecar lies in the requested slots, from the start slot for the count of slots.
      (∀ sidecar ∈ sidecars, (request.startSlot.toNat ≤ sidecar.slot.toNat ∧
        sidecar.slot.toNat < request.startSlot.toNat + request.count.toNat) ∧
        -- Its index is below the number of columns.
        sidecar.index < preset.NUMBER_OF_COLUMNS ∧
        -- Its index is a requested column.
        sidecar.index ∈ request.columns.data) ∧
      -- Each next sidecar is of the same block, at the same slot, with a higher index.
      (∀ i (h : i + 1 < sidecars.length),
        (sidecars[i].slot = sidecars[i + 1].slot ∧
          sidecars[i + 1].blockRoot = sidecars[i].blockRoot ∧
          sidecars[i].index < sidecars[i + 1].index) ∨
        -- Or else the next sidecar is at a later slot.
        sidecars[i].slot < sidecars[i + 1].slot) ∧
      -- Each run of sidecars at one slot holds every requested column.
      (∀ block ∈ ResponseSidecar.groupBySlot sidecars, ∀ column ∈ request.columns.data,
        ∃ sidecar ∈ block, sidecar.index = column) := by
  simp only [isValidDataColumnSidecarsByRangeResponse, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, allAdjacent_iff, nextColumn_iff, Array.contains_iff_mem,
    Array.all_eq_true', List.any_eq_true, beq_iff_eq, and_assoc]
  unfold computeMaxRequestDataColumnSidecars
  simp only [InCountRange, and_assoc]

/-- In a valid response to a request for column sidecars by range, each sidecar precedes later ones.

So along the whole list, its sidecars increase in slot, then in index within one block. -/
theorem pairwise_of_isValidDataColumnSidecarsByRangeResponse {preset : Preset} {config : Config}
    {request : DataColumnSidecarsByRangeRequest preset} {sidecars : List ResponseSidecar}
    (valid : isValidDataColumnSidecarsByRangeResponse preset config request sidecars = true) :
    sidecars.Pairwise ResponseSidecar.Before := by
  simp only [isValidDataColumnSidecarsByRangeResponse, Bool.and_eq_true] at valid
  refine pairwise_of_allAdjacent (fun a b next => ?_) ResponseSidecar.Before.trans valid.1.2
  rcases (nextColumn_iff a b).mp next with ⟨slot, root, index⟩ | slot
  · exact Or.inr ⟨slot, root.symm, index⟩
  · exact Or.inl slot

/-- Two sidecars in one group of a response grouped by slot have one slot. -/
private theorem slot_eq_of_mem_groupBySlot {sidecars block : List ResponseSidecar}
    (group : block ∈ ResponseSidecar.groupBySlot sidecars) {a b : ResponseSidecar}
    (memA : a ∈ block) (memB : b ∈ block) : a.slot = b.slot := by
  cases block with
  | nil => simp at memA
  | cons first rest =>
    have same := (List.isChain_of_mem_splitBy group).induction (fun s => s.slot = first.slot) _
      (fun _ _ step slot => (beq_iff_eq.mp step).symm.trans slot) (fun _ => rfl)
    rw [same a memA, same b memB]

/-- A valid response to a request for column sidecars by range serves whole blocks. -/
theorem exists_column_of_isValidDataColumnSidecarsByRangeResponse {preset : Preset}
    {config : Config} {request : DataColumnSidecarsByRangeRequest preset}
    {sidecars : List ResponseSidecar}
    -- The response is valid for the request.
    (valid : isValidDataColumnSidecarsByRangeResponse preset config request sidecars = true)
    -- A sidecar `served` of the response.
    {served : ResponseSidecar} (mem : served ∈ sidecars) {column : DataAvailability.ColumnIndex}
    -- A requested column.
    (requested : column ∈ request.columns.data) :
    -- Some sidecar of the response has the slot and the block root of `served`.
    ∃ sidecar ∈ sidecars, sidecar.slot = served.slot ∧ sidecar.blockRoot = served.blockRoot ∧
      -- That sidecar has the requested column as its index.
      sidecar.index = column := by
  have flat : (ResponseSidecar.groupBySlot sidecars).flatten = sidecars :=
    List.flatten_splitBy _ sidecars
  obtain ⟨-, -, -, -, complete⟩ :=
    (isValidDataColumnSidecarsByRangeResponse_iff preset config request sidecars).mp valid
  have inGroups : served ∈ (ResponseSidecar.groupBySlot sidecars).flatten := by
    rw [flat]
    exact mem
  obtain ⟨block, group, inBlock⟩ := List.mem_flatten.mp inGroups
  obtain ⟨sidecar, found, index⟩ := complete block group column requested
  have member : sidecar ∈ sidecars := by
    rw [← flat]
    exact List.mem_flatten.mpr ⟨block, group, found⟩
  have slot := slot_eq_of_mem_groupBySlot group found inBlock
  exact ⟨sidecar, member, slot, blockRoot_eq_of_mem
    (pairwise_of_isValidDataColumnSidecarsByRangeResponse valid) member mem slot, index⟩

/-- The rules that a valid response to a request for blob sidecars by root meets, and no others.

It has at most as many sidecars as requested.

Each of its sidecars is one that the request names. -/
theorem isValidBlobSidecarsByRootResponse_iff {config : Config} {fork : Base.Fork}
    (request : BlobSidecarsByRootRequest config fork) (sidecars : List ResponseSidecar) :
    isValidBlobSidecarsByRootResponse request sidecars = true ↔
      sidecars.length ≤ request.data.size ∧
        ∀ sidecar ∈ sidecars, ⟨sidecar.blockRoot, sidecar.index⟩ ∈ request.data := by
  simp [isValidBlobSidecarsByRootResponse, List.all_eq_true]

/-- The number of columns that a request by root names is the sum of the columns of its blocks. -/
theorem columnCount_eq {preset : Preset} {config : Config}
    (request : DataColumnSidecarsByRootRequest preset config) :
    request.columnCount = (request.data.toList.map (·.columns.data.size)).sum := by
  simp [DataColumnSidecarsByRootRequest.columnCount, ← Array.sum_toList]

/-- The rules that a valid response to a request for column sidecars by root meets, and no others.

It has at most as many sidecars as requested.

Each of its sidecars is one that the request names. -/
theorem isValidDataColumnSidecarsByRootResponse_iff {preset : Preset} {config : Config}
    (request : DataColumnSidecarsByRootRequest preset config) (sidecars : List ResponseSidecar) :
    isValidDataColumnSidecarsByRootResponse request sidecars = true ↔
      sidecars.length ≤ (request.data.toList.map (·.columns.data.size)).sum ∧
        ∀ sidecar ∈ sidecars, ∃ identifier ∈ request.data,
          identifier.blockRoot = sidecar.blockRoot ∧ sidecar.index ∈ identifier.columns.data := by
  simp [isValidDataColumnSidecarsByRootResponse, columnCount_eq, List.all_eq_true,
    Array.any_eq_true', -Array.any_eq_true]

/-- An envelope may follow another exactly when its slot is higher and it builds on that payload.

Building on it means that its payload names that payload as its parent. -/
theorem envelopeMayFollow_iff (a b : ResponseEnvelope) :
    ResponseEnvelope.mayFollow a b = true ↔ a.slot < b.slot ∧ b.parentHash = a.blockHash := by
  simp [ResponseEnvelope.mayFollow]

/-- The rules that a valid response for payload envelopes by range meets, and no others. -/
theorem isValidExecutionPayloadEnvelopesByRangeResponse_iff (config : Config) (fork : Base.Fork)
    (request : ExecutionPayloadEnvelopesByRangeRequest) (envelopes : List ResponseEnvelope) :
    -- The response is valid exactly when these rules hold.
    isValidExecutionPayloadEnvelopesByRangeResponse config fork request envelopes = true ↔
      -- The response has at most the count of envelopes.
      envelopes.length ≤ request.count.toNat ∧
      -- The response has at most the most blocks that a request may ask for at the fork.
      envelopes.length ≤ (config.maxRequestBlocks fork).toNat ∧
      -- The response has at most the most payloads that a request may ask for.
      envelopes.length ≤ config.MAX_REQUEST_PAYLOADS.toNat ∧
      -- Each envelope lies in the requested slots, from the start slot for the count of slots.
      (∀ envelope ∈ envelopes, request.startSlot.toNat ≤ envelope.slot.toNat ∧
        envelope.slot.toNat < request.startSlot.toNat + request.count.toNat) ∧
      -- The slots increase from each envelope to the next.
      (∀ i (h : i + 1 < envelopes.length),
        envelopes[i].slot < envelopes[i + 1].slot ∧
          -- Each payload names the one before it as its parent.
          envelopes[i + 1].parentHash = envelopes[i].blockHash) := by
  simp only [isValidExecutionPayloadEnvelopesByRangeResponse, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, allAdjacent_iff, envelopeMayFollow_iff, and_assoc]
  simp only [InCountRange]

/-- In a valid response for payload envelopes by range, slots increase along the whole list. -/
theorem pairwise_of_isValidExecutionPayloadEnvelopesByRangeResponse {config : Config}
    {fork : Base.Fork} {request : ExecutionPayloadEnvelopesByRangeRequest}
    {envelopes : List ResponseEnvelope}
    (valid : isValidExecutionPayloadEnvelopesByRangeResponse config fork request envelopes = true) :
    envelopes.Pairwise (fun a b => a.slot < b.slot) := by
  simp only [isValidExecutionPayloadEnvelopesByRangeResponse, Bool.and_eq_true] at valid
  exact pairwise_of_allAdjacent (s := fun (a b : ResponseEnvelope) => a.slot < b.slot)
    (fun a b next => ((envelopeMayFollow_iff a b).mp next).1)
    (fun _ _ _ => UInt64.lt_trans) valid.2

/-- The rules that a valid response for payload envelopes by root meets, and no others.

It has at most as many envelopes as requested roots.

The block root of each of its envelopes is a requested root. -/
theorem isValidExecutionPayloadEnvelopesByRootResponse_iff {config : Config}
    (request : ExecutionPayloadEnvelopesByRootRequest config) (envelopes : List ResponseEnvelope) :
    isValidExecutionPayloadEnvelopesByRootResponse request envelopes = true ↔
      envelopes.length ≤ request.data.size ∧
        ∀ envelope ∈ envelopes, envelope.beaconBlockRoot ∈ request.data := by
  simp [isValidExecutionPayloadEnvelopesByRootResponse, List.all_eq_true]

end EthLib.Consensus.Proofs.ReqResp.Validity
