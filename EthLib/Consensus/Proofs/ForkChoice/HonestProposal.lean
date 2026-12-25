module

public import EthLib.Consensus.Proofs.ForkChoice.HeadTotality
public import EthLib.Consensus.Proofs.ForkChoice.HonestDuties
public import EthLib.Consensus.Proofs.ForkChoiceNetworkModel
import EthLib.Consensus.Proofs.ForkChoice.BlockStates
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import EthLib.Consensus.Proofs.Time
import EthLib.Consensus.Proofs.Transition.Block
import EthLib.Consensus.Proofs.Transition.PayloadInputs
import EthLib.Consensus.Proofs.Transition.Slot

/-!
# Proofs: an honest proposal is timely and boosted

The duty of an honest proposer, and what a store records of a block of its current slot.

The network model is §2 of [arXiv 2405.00549v4](https://arxiv.org/abs/2405.00549v4).
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config}

namespace Store

variable {store : Store preset}

/-- An update of the boost keeps a boost that a block already holds. -/
theorem updateProposerBoostRoot_of_ne_zero {head root : Root} {after : Store preset}
    (boosted : store.proposerBoostRoot ≠ Vector.replicate 32 0)
    (updated : store.updateProposerBoostRoot config fork head root = .ok after) :
    after.proposerBoostRoot = store.proposerBoostRoot := by
  obtain ⟨_, _, _, _, -, -, -, -, rfl⟩ := updateProposerBoostRoot_eq_ok_iff.mp updated
  split
  · -- The boost is taken only on a store that holds none, and `boosted` says it holds one.
    rename_i taken
    exact absurd taken.2.1 boosted
  · rfl

/-- A new block keeps a boost that another block already holds. -/
theorem addBlock_proposerBoostRoot_of_ne_zero {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork}
    {blockRoot : Root} {after : Store preset}
    (boosted : store.proposerBoostRoot ≠ Vector.replicate 32 0)
    (added : store.addBlock config checks sources signed blockRoot = .ok after) :
    after.proposerBoostRoot = store.proposerBoostRoot := by
  obtain ⟨⟨_, -, _, -, _, -, _, -, _, _, rfl, _, record, _, boost, added⟩⟩ := addBlock_run added
  have kept := recordBlockTimeliness_boost record
  rw [computePulledUpTip_boost added, updateCheckpoints_boost,
    updateProposerBoostRoot_of_ne_zero (kept ▸ boosted) boost, kept]

/-- A block keeps a boost that another block already holds. -/
theorem onBlock_proposerBoostRoot_of_ne_zero {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork}
    {after : Store preset} (boosted : store.proposerBoostRoot ≠ Vector.replicate 32 0)
    (added : store.onBlock config checks sources signed = .ok after) :
    after.proposerBoostRoot = store.proposerBoostRoot := by
  rcases onBlock_cases added with rfl | ⟨_, -, -, added, -⟩
  · rfl
  · exact addBlock_proposerBoostRoot_of_ne_zero boosted added

/-- The dependent slot of the epoch of a slot fits in 64 bits. -/
theorem exists_computeShufflingDependentSlot (slot : Slot) :
    ∃ dependentSlot, computeShufflingDependentSlot preset (computeEpochAtSlot preset slot) =
      .ok dependentSlot := by
  -- The lookahead epoch is at most the epoch, whose first slot is at most the slot.
  have fits : (Uint64.saturatingSub (computeEpochAtSlot preset slot)
      preset.MIN_SEED_LOOKAHEAD).toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
    have le : (Uint64.saturatingSub (computeEpochAtSlot preset slot)
        preset.MIN_SEED_LOOKAHEAD).toNat ≤ slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
      unfold Uint64.saturatingSub computeEpochAtSlot
      split
      · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt ‹_›), UInt64.toNat_div]
        exact Nat.sub_le _ _
      · simp
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_right _ le) (Nat.div_mul_le_self _ _))
      slot.toNat_lt
  have start : computeShufflingLookaheadStartSlot preset (computeEpochAtSlot preset slot) = .ok _ :=
    computeStartSlotAtEpoch_ok_iff.mpr ⟨fits, (UInt64.toNat_mul _ _).trans (Nat.mod_eq_of_lt fits)⟩
  exact ⟨_, by simp only [computeShufflingDependentSlot, start]; rfl⟩

/-- The dependent slot of the epoch of a slot is before that slot, when the slot is not 0. -/
private theorem dependentSlot_lt {slot dependent : Slot} (positive : 0 < slot)
    (computed : computeShufflingDependentSlot preset (computeEpochAtSlot preset slot) =
      .ok dependent) : dependent < slot := by
  simp only [computeShufflingDependentSlot, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨start, startOk, rfl⟩ := computed
  -- The lookahead starts at the first slot of an epoch no later than that of the slot.
  have le : start ≤ slot := by
    refine computeStartSlotAtEpoch_le_of_epoch_le startOk ?_
    simp only [Uint64.saturatingSub]
    split
    · rename_i lt
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt lt)]
      omega
    · simp
  have le := UInt64.le_iff_toNat_le.mp le
  have positive := UInt64.lt_iff_toNat_lt.mp positive
  simp only [Uint64.saturatingSub]
  split
  · rename_i lt
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt lt)]
    simp only [UInt64.toNat_one] at *
    omega
  · exact UInt64.lt_iff_toNat_lt.mpr (by simpa using positive)

/-- A store reads a dependent root only for a root of a block that it holds. -/
theorem exists_of_getShufflingDependentRoot {root : Root} {epoch : Epoch} {dependent : Root}
    (read : store.getShufflingDependentRoot fork root epoch = .ok dependent) :
    ∃ block, store.blocks[root]? = some block := by
  unfold getShufflingDependentRoot at read
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at read
  obtain ⟨slot, -, node, walk, -⟩ := read
  cases found : store.blocks[root]? with
  | some block => exact ⟨block, rfl⟩
  | none =>
    rw [getAncestor] at walk
    split at walk
    · simp at walk
    · rename_i block found'
      simp [found] at found'

/-- A block and a block it descends from read the same dependent root of an epoch.

The second must be at or after the dependent slot, so both walks meet it. -/
theorem getShufflingDependentRoot_eq_of_isAncestor {root common : Root} {epoch : Epoch}
    {block : ForkedBeaconBlock preset} {dependentSlot : Slot}
    -- The epoch has a dependent slot.
    (slotOk : computeShufflingDependentSlot preset epoch = .ok dependentSlot)
    -- The store holds the common block, at or after the dependent slot.
    (found : store.blocks[common]? = some block) (notBefore : dependentSlot ≤ block.slot)
    -- The block descends from the common block.
    (descends :
      store.isAncestor fork { root := root, payloadStatus := .pending }
        { root := common, payloadStatus := .pending } = .ok true) :
    -- Both read the same dependent root.
    store.getShufflingDependentRoot fork root epoch =
      store.getShufflingDependentRoot fork common epoch := by
  -- The walk from the block meets the common block at its slot.
  obtain ⟨reached, walk, sameRoot⟩ := getAncestor_of_isAncestor found descends
  -- Below that slot, it goes on as the walk from the common block, whatever its payload status.
  have rest := getAncestor_trans notBefore walk
  -- The roots of the walks do not depend on the payload status of their start.
  have status := getAncestor_root (store := store) (fork := fork) reached .pending dependentSlot
  -- The reached node has the root of the common block.
  rw [sameRoot] at status
  -- Both sides read the dependent slot, then walk down to it.
  unfold getShufflingDependentRoot
  -- The dependent slot is known.
  simp only [slotOk, Except.mapError, bind, Except.bind, pure, Except.pure]
  -- The walk from the block is the walk from the reached node.
  rw [rest]
  -- The two walks agree on their roots, or fail with one error.
  revert status
  cases store.getAncestor fork reached dependentSlot <;>
    cases store.getAncestor fork ⟨common, .pending⟩ dependentSlot <;>
    simp_all [Functor.map, Except.map]

/-- A new timely block takes the boost when no block holds it and the head suits it. -/
theorem addBlock_proposerBoostRoot {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork} {blockRoot : Root} {after : Store preset}
    {head : ForkChoiceNode} {parent : ForkedBeaconBlock preset} {time due : UInt64}
    {dependent : Root}
    -- No block holds the boost: the boost root is the zero root.
    (unboosted : store.proposerBoostRoot = Vector.replicate 32 0)
    -- The current slot of the store is the slot of the block.
    (current : store.getCurrentSlot config = .ok signed.message.slot)
    -- The time into that slot is `time`.
    (into : store.getTimeIntoSlotMs config = .ok time)
    -- The attestation deadline is `due` into the slot.
    (dueOk : getAttestationDueMs config fork = .ok due)
    -- The block is timely: the time into the slot is before the deadline.
    (early : time < due)
    -- The head of the store is `head`.
    (headOk : store.getHead config
      (config.consensusForkAtEpoch (computeEpochAtSlot preset signed.message.slot)) = .ok head)
    -- The head has the dependent root `dependent` for the epoch of the slot.
    --
    -- That head is the one under the rules of the fork of the slot's epoch.
    (headDependent : store.getShufflingDependentRoot fork head.root
      (computeEpochAtSlot preset signed.message.slot) = .ok dependent)
    -- The parent of the block has the same dependent root for that epoch.
    (parentDependent : store.getShufflingDependentRoot fork signed.message.parentRoot
      (computeEpochAtSlot preset signed.message.slot) = .ok dependent)
    -- The store does not hold the block itself.
    (fresh : store.blocks[blockRoot]? = none)
    -- The store holds the parent of the block.
    (parentFound : store.blocks[signed.message.parentRoot]? = some parent)
    -- The parent is at an earlier slot than the block.
    (lower : parent.slot < signed.message.slot)
    -- Adding the block under the root `blockRoot` gives the store `after`.
    (added : store.addBlock config checks sources signed blockRoot = .ok after) :
    -- The new store boosts the block.
    after.proposerBoostRoot = blockRoot := by
  unfold addBlock at added
  simp only [bind_ok_iff] at added
  obtain ⟨_, _, epoch, epochOk, read, readOk, voted, vote, recorded, record, boosted, boost,
    added⟩ := added
  rw [getCurrentStoreEpoch_eq current epochOk, headOk, Except.ok.injEq] at readOk
  subst readOk
  rw [computePulledUpTip_boost added, updateCheckpoints_boost]
  obtain ⟨_, _, rfl⟩ := recordBlockPtcVotes_onlyPtcVotes vote
  -- The record finds the block timely, and keeps the boost, the blocks and the clock.
  obtain ⟨block, now, elapsed, limit, found, nowOk, elapsedOk, limitOk, timely⟩ :=
    recordBlockTimeliness_blockTimeliness record
  have kept := recordBlockTimeliness_boost record
  obtain ⟨-, blocks, -, clock, -⟩ := Store.recordBlockTimeliness_frame record
  simp only [getElem?_insert_root, ↓reduceIte, Option.some.injEq] at found
  subst found
  have sameNow : now = signed.message.slot := Except.ok.inj (nowOk.symm.trans current)
  have sameElapsed : elapsed = time := Except.ok.inj (elapsedOk.symm.trans into)
  have sameLimit : limit = due := Except.ok.inj (limitOk.symm.trans dueOk)
  subst sameNow sameElapsed sameLimit
  -- The update of the boost reads the epoch of the slot, and the two dependent roots.
  obtain ⟨_, epoch, _, _, entry, epochOk, headRootOk, blockDependentOk, rfl⟩ :=
    updateProposerBoostRoot_eq_ok_iff.mp boost
  rw [timely, Option.some.injEq] at entry
  subst entry
  have epochEq : epoch = computeEpochAtSlot preset signed.message.slot := by
    rw [getCurrentStoreEpoch, (Store.SameClock.getCurrentSlot clock), nowOk] at epochOk
    exact (Except.ok.inj epochOk).symm
  subst epochEq
  -- The new store keeps every block of the old one, since the block is new.
  have keeps : ∀ {root : Root} {block : ForkedBeaconBlock preset},
      store.blocks[root]? = some block → recorded.blocks[root]? = some block := by
    intro root block held
    rw [blocks, getElem?_insert_root]
    split
    · rename_i same
      subst same
      rw [fresh] at held
      cases held
    · exact held
  -- So the walks of the head and of the parent give the same root there.
  unfold getShufflingDependentRoot at headDependent parentDependent headRootOk blockDependentOk
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at headDependent parentDependent
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at headRootOk blockDependentOk
  obtain ⟨slot, slotOk, headNode, headWalk, rfl⟩ := headDependent
  obtain ⟨slot', slotOk', parentNode, parentWalk, parentRoot⟩ := parentDependent
  rw [slotOk, Except.ok.injEq] at slotOk'
  subst slotOk'
  obtain ⟨slot', slotOk', headNode', headWalk', rfl⟩ := headRootOk
  rw [slotOk, Except.ok.injEq] at slotOk'
  subst slotOk'
  obtain ⟨slot', slotOk', blockNode, blockWalk, rfl⟩ := blockDependentOk
  rw [slotOk, Except.ok.injEq] at slotOk'
  subst slotOk'
  rw [getAncestor_of_blocks keeps headWalk, Except.ok.injEq] at headWalk'
  subst headWalk'
  have parentWalk' := getAncestor_of_blocks keeps parentWalk
  have before := dependentSlot_lt
    (UInt64.lt_of_le_of_lt (UInt64.zero_le (a := parent.slot)) lower) (mapError_ok_iff.mp slotOk)
  -- The block is above the dependent slot, so its walk is that of its parent.
  have same : blockNode.root = headNode.root := by
    by_cases loop : blockRoot = signed.message.parentRoot
    · rw [loop, parentWalk', Except.ok.injEq] at blockWalk
      rw [← blockWalk, parentRoot]
    · have step := getAncestor_step (fork := fork) (store := recorded)
        (node := ⟨blockRoot, .pending⟩)
        (slot := slot) (block := ⟨fork, signed.message⟩)
        (by rw [blocks]; simp)
        (UInt64.not_le.mpr before)
        (by rw [blocks, getElem?_insert_root]; simp [loop, parentFound])
        lower
      have roots := getAncestor_root (fork := fork) (store := recorded)
        ⟨signed.message.parentRoot, parentPayloadStatus fork ⟨fork, signed.message⟩ parent⟩
        .pending slot
      rw [ForkedBeaconBlock.parentRoot_mk] at step
      rw [← step, blockWalk, parentWalk'] at roots
      simpa [parentRoot] using roots
  simp only [unboosted, kept, same, early, ForkedBeaconBlock.slot_mk, decide_true, and_self,
    ↓reduceIte]

/-- No held block builds on a held block of the current slot, in a store with a forward clock. -/
theorem ForwardReachable.not_parentRoot_of_current {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork}
    -- The handlers build the store from the anchor, and no tick sets its time back.
    (forward : ForwardReachable config anchorState anchorBlock store)
    -- Slots last a positive time.
    (positive : 0 < config.SLOT_DURATION_MS)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Each held block whose parent is held sits at a later slot than its parent.
    (lower : store.ParentsBelow) {root : Root} {block : ForkedBeaconBlock preset}
    -- The store holds `block` under `root`.
    (found : store.blocks[root]? = some block)
    -- The current slot of the store is the slot of that block.
    (current : store.getCurrentSlot config = .ok block.slot) :
    -- No block that the store holds names `root` as its parent.
    ∀ (child : Root) (other : ForkedBeaconBlock preset), store.blocks[child]? = some other →
      other.parentRoot ≠ root := by
  intro child other childFound builds
  -- Each held block is at or before the current slot.
  obtain ⟨now, nowOk, blocksLe, -⟩ := forward.slots_le_current positive anchorSlot
  rw [current, Except.ok.injEq] at nowOk
  subst nowOk
  -- A child sits after its parent, so after the current slot.
  have below := lower child other block childFound (builds ▸ found)
  exact absurd (blocksLe child other childFound) (UInt64.not_le.mpr below)

end Store

namespace Models.Network

variable (config) {checks : SignatureChecks} {sources : BlockSources preset fork}
  {time : ℕ} {view : Set (Message preset fork)} {store after : Store preset}

/-- A move of the store keeps the timeliness of each block that the store holds. -/
theorem Handles.blockTimeliness_of_contains
    (handles : Handles config checks sources time view store after) {root : Root}
    (held : store.blocks.contains root) :
    after.blockTimeliness[root]? = store.blockTimeliness[root]? := by
  cases handles with
  | tick _ _ step => rw [Store.onTick_blockTimeliness step]
  | block _ step => exact Store.onBlock_blockTimeliness_of_contains step held
  | blockAttestation _ _ _ _ step => rw [Store.onAttestation_blockTimeliness step]
  | blockAttesterSlashing _ _ _ _ step => rw [Store.onAttesterSlashing_blockTimeliness step]
  | attestation _ step => rw [Store.onAttestation_blockTimeliness step]
  | attesterSlashing _ step => rw [Store.onAttesterSlashing_blockTimeliness step]
  | payloadAttestation _ step => rw [Store.onPayloadAttestationMessage_blockTimeliness step]
  | envelope _ step => rw [Store.onExecutionPayloadEnvelope_blockTimeliness step]

variable {config}

/-- A move of the store keeps its time of genesis, and never sets its clock back. -/
private theorem Handles.clock (handles : Handles config checks sources time view store after) :
    after.genesisTimeMs = store.genesisTimeMs ∧ store.timeMs ≤ after.timeMs ∧
      ∀ slot, store.getCurrentSlot config = .ok slot →
        ∃ later, after.getCurrentSlot config = .ok later ∧ slot ≤ later := by
  have same (clock : Store.SameClock store after) :
      after.genesisTimeMs = store.genesisTimeMs ∧ store.timeMs ≤ after.timeMs ∧
        ∀ slot, store.getCurrentSlot config = .ok slot →
          ∃ later, after.getCurrentSlot config = .ok later ∧ slot ≤ later := by
    refine ⟨clock.2, clock.1 ▸ UInt64.le_refl _, fun slot slotOk => ⟨slot, ?_, UInt64.le_refl _⟩⟩
    rw [clock.getCurrentSlot, slotOk]
  cases handles with
  | tick le fits step =>
    have forward : store.timeMs ≤ time.toUInt64 := by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' fits]
      exact le
    refine ⟨?_, (Store.onTick_frame step).1 ▸ forward, fun slot slotOk =>
      Store.exists_getCurrentSlot_onTick_ge forward step slotOk⟩
    unfold Store.onTick at step
    simp only [bind_ok_iff] at step
    obtain ⟨_, _, _, caught, ticked⟩ := step
    exact (Store.onTickPerSlot_frame ticked).2.1.trans (Store.tickToSlot_frame caught).1
  | block _ step => exact same (Store.onBlock_sameClock step)
  | blockAttestation _ _ _ _ step => exact same (Store.onAttestation_sameClock step)
  | blockAttesterSlashing _ _ _ _ step => exact same (Store.onAttesterSlashing_sameClock step)
  | attestation _ step => exact same (Store.onAttestation_sameClock step)
  | attesterSlashing _ step => exact same (Store.onAttesterSlashing_sameClock step)
  | payloadAttestation _ step => exact same (Store.onPayloadAttestationMessage_sameClock step)
  | envelope _ step => exact same (Store.onExecutionPayloadEnvelope_sameClock step)

/-- A move of the store that keeps it in one slot keeps a boost that a block holds. -/
theorem Handles.proposerBoostRoot_of_ne_zero
    (handles : Handles config checks sources time view store after) {slot : Slot}
    (boosted : store.proposerBoostRoot ≠ Vector.replicate 32 0)
    (current : store.getCurrentSlot config = .ok slot)
    (stays : after.getCurrentSlot config = .ok slot) :
    after.proposerBoostRoot = store.proposerBoostRoot := by
  cases handles with
  | tick _ _ step =>
    -- A tick inside the slot only sets the time.
    have slotted : computeSlotAtTimeMs config store.genesisTimeMs time.toUInt64 = .ok slot := by
      rw [Store.getCurrentSlot_onTick step] at stays
      cases computed : computeSlotAtTimeMs config store.genesisTimeMs time.toUInt64 with
      | error e => simp [computed, Except.mapError] at stays
      | ok s => simpa [computed, Except.mapError] using stays
    rw [onTick_sameSlot current slotted, Except.ok.injEq] at step
    rw [← step]
  | block _ step => exact Store.onBlock_proposerBoostRoot_of_ne_zero boosted step
  | blockAttestation _ _ _ _ step => exact Store.onAttestation_boost step
  | blockAttesterSlashing _ _ _ _ step => exact Store.onAttesterSlashing_boost step
  | attestation _ step => exact Store.onAttestation_boost step
  | attesterSlashing _ step => exact Store.onAttesterSlashing_boost step
  | payloadAttestation _ step =>
    obtain ⟨_, _, rfl⟩ := Store.onPayloadAttestationMessage_onlyPtcVotes step
    rfl
  | envelope _ step =>
    obtain ⟨_, rfl⟩ := Store.onExecutionPayloadEnvelope_changes step
    rfl

/-- A move of the store keeps its blocks, or is a block that the block handler accepts. -/
private theorem Handles.blocks_or_onBlock
    (handles : Handles config checks sources time view store after) :
    after.blocks = store.blocks ∨
      ∃ signed, store.onBlock config checks sources signed = .ok after := by
  cases handles with
  | tick _ _ step => exact .inl (Store.onTick_frame step).2.2.1
  | block _ step => exact .inr ⟨_, step⟩
  | blockAttestation _ _ _ _ step => exact .inl (Store.onAttestation_frame step).2.1
  | blockAttesterSlashing _ _ _ _ step => exact .inl (Store.onAttesterSlashing_frame step).2.1
  | attestation _ step => exact .inl (Store.onAttestation_frame step).2.1
  | attesterSlashing _ step => exact .inl (Store.onAttesterSlashing_frame step).2.1
  | payloadAttestation _ step =>
    exact .inl (Store.onPayloadAttestationMessage_onlyPtcVotes step).frame.2.1
  | envelope _ step => exact .inl (Store.onExecutionPayloadEnvelope_frame step).2.1

/-- A move of the store keeps each block that the store holds. -/
private theorem Handles.blocks_of_found
    (handles : Handles config checks sources time view store after) {root : Root}
    {block : ForkedBeaconBlock preset} (found : store.blocks[root]? = some block) :
    after.blocks[root]? = some block := by
  rcases handles.blocks_or_onBlock with same | ⟨_, step⟩
  · rw [same]
    exact found
  · exact Store.onBlock_blocks_of_found step found

/-- Of two clocks with one time of genesis in one slot, the later one is further into the slot. -/
private theorem getTimeIntoSlotMs_le {later : Store preset} {slot : Slot}
    {elapsed elapsedLater : UInt64} (genesis : later.genesisTimeMs = store.genesisTimeMs)
    (forward : store.timeMs ≤ later.timeMs) (current : store.getCurrentSlot config = .ok slot)
    (stays : later.getCurrentSlot config = .ok slot)
    (into : store.getTimeIntoSlotMs config = .ok elapsed)
    (intoLater : later.getTimeIntoSlotMs config = .ok elapsedLater) : elapsed ≤ elapsedLater := by
  unfold Store.getTimeIntoSlotMs at into intoLater
  rw [current] at into
  rw [stays, genesis] at intoLater
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, mapError_ok_iff] at into intoLater
  obtain ⟨_, rfl, start, startOk, rfl⟩ := into
  obtain ⟨_, rfl, start', startOk', rfl⟩ := intoLater
  rw [startOk, Except.ok.injEq] at startOk'
  subst startOk'
  -- The slot starts by the earlier clock.
  have read := mapError_ok_iff.mp current
  obtain ⟨start', startOk', began⟩ := slotStart_le_of_slotAtTime read (UInt64.le_refl slot)
  rw [startOk, Except.ok.injEq] at startOk'
  subst startOk'
  have forward := UInt64.le_iff_toNat_le.mp forward
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr began),
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
  omega

/-- Two stores with one clock are equally far into their slot. -/
private theorem getTimeIntoSlotMs_of_sameClock (clock : Store.SameClock store after) :
    after.getTimeIntoSlotMs config = store.getTimeIntoSlotMs config := by
  unfold Store.getTimeIntoSlotMs
  rw [clock.getCurrentSlot, clock.1, clock.2]

variable {ν κ : Type*} [DecidableEq ν] {signed : Message preset fork → Set (ν × κ)}
  {sends : ν → ℕ → Set (Message preset fork) → Store preset → Message preset fork → Prop}
  {J : Set ν}

/-- What a store has recorded of each block that it did not hold at the start.

The block is at or before the current slot.

The block is timely when the clock is still in its slot, before the attestations are due. -/
private def RecordsTimely (fork : Fork) (initial store : Store preset) : Prop :=
  ∀ (root : Root) (block : ForkedBeaconBlock preset), store.blocks[root]? = some block →
    initial.blocks[root]? = none →
    (∃ current, store.getCurrentSlot config = .ok current ∧ block.slot ≤ current) ∧
    ∀ time due, store.getCurrentSlot config = .ok block.slot →
      store.getTimeIntoSlotMs config = .ok time → getAttestationDueMs config fork = .ok due →
      time < due → store.blockTimeliness[root]? = some true

/-- A move keeps the record of timely blocks. -/
private theorem Handles.recordsTimely {initial : Store preset}
    (handles : Handles config checks sources time view store after)
    (records : RecordsTimely (config := config) fork initial store) :
    RecordsTimely (config := config) fork initial after := by
  intro root block held fresh
  obtain ⟨genesis, forward, slots⟩ := handles.clock
  by_cases old : store.blocks.contains root
  · -- The store held the block, which stays, so its record carries over.
    obtain ⟨heldBefore, foundBefore⟩ := Option.isSome_iff_exists.mp
      (Std.TreeMap.contains_eq_isSome_getElem?.symm.trans old)
    have keep := handles.blocks_of_found foundBefore
    rw [keep, Option.some.injEq] at held
    subst held
    obtain ⟨⟨current, currentOk, inSlot⟩, timely⟩ := records root heldBefore foundBefore fresh
    obtain ⟨later, laterOk, grows⟩ := slots current currentOk
    refine ⟨⟨later, laterOk, UInt64.le_trans inSlot grows⟩, fun elapsed due stays into dueOk
      early => ?_⟩
    rw [laterOk, Except.ok.injEq] at stays
    subst stays
    -- The earlier clock was in the slot of the block too, and less far into it.
    have same : current = heldBefore.slot := UInt64.le_antisymm grows inSlot
    subst same
    obtain ⟨start, startOk⟩ : ∃ start,
        computeTimeAtSlotMs config store.genesisTimeMs heldBefore.slot = .ok start := by
      unfold Store.getTimeIntoSlotMs at into
      rw [laterOk, genesis] at into
      simp only [bind_ok_iff, mapError_ok_iff] at into
      obtain ⟨_, same, start, startOk, -⟩ := into
      obtain rfl := Except.ok.inj same
      exact ⟨start, startOk⟩
    have intoBefore : store.getTimeIntoSlotMs config = .ok (store.timeMs - start) := by
      simp [Store.getTimeIntoSlotMs, currentOk, startOk, Except.mapError, bind, Except.bind,
        pure, Except.pure]
    have le := getTimeIntoSlotMs_le genesis forward currentOk laterOk intoBefore into
    rw [handles.blockTimeliness_of_contains config old]
    exact timely _ due currentOk intoBefore dueOk (UInt64.lt_of_le_of_lt le early)
  · -- The move took the block: it is a block that its handler adds with the clock of the store.
    rcases handles.blocks_or_onBlock with same | ⟨_, step⟩
    · rw [same] at held
      exact absurd (Std.TreeMap.contains_eq_isSome_getElem?.trans (by simp [held])) old
    rcases Store.onBlock_same_or_insert step with same | ⟨blockRoot, hashed, new, blocks, -⟩
    · subst same
      exact absurd (Std.TreeMap.contains_eq_isSome_getElem?.trans (by simp [held])) old
    rw [blocks, getElem?_insert_root] at held
    split at held
    · rename_i same
      subst same
      rw [Option.some.injEq] at held
      subst held
      have fresh' : ¬ store.blocks.contains blockRoot := by simpa using new
      have clock := Store.onBlock_sameClock step
      obtain ⟨current, currentOk, notFuture⟩ := (Store.onBlock_checks hashed fresh' step).1
      refine ⟨⟨current, clock.getCurrentSlot ▸ currentOk, notFuture⟩,
        fun elapsed due stays into dueOk early => ?_⟩
      simp only [Store.onBlock, hashed, fresh', bind, Except.bind, Except.mapError, ↓reduceIte,
        Bool.false_eq_true] at step
      obtain ⟨now, elapsed', due', nowOk, elapsedOk, dueOk', timely⟩ :=
        Store.addBlock_blockTimeliness step
      rw [clock.getCurrentSlot, nowOk, Except.ok.injEq] at stays
      rw [getTimeIntoSlotMs_of_sameClock clock, elapsedOk, Except.ok.injEq] at into
      rw [dueOk', Except.ok.injEq] at dueOk
      subst stays into dueOk
      rw [timely]
      simp [early]
    · exact absurd (Std.TreeMap.contains_eq_isSome_getElem?.trans (by simp [held])) old

/-- A store records as timely each held block of the slot of its clock, before the deadline. -/
theorem Execution.blockTimeliness_eq_true
    -- An execution of the fork choice, a node `u` and an event count `n`.
    (e : Execution (forkChoice config checks sources signed sends) J) {u : ν} {n : ℕ}
    {root : Root} {block : ForkedBeaconBlock preset} {elapsed due : UInt64}
    -- The store of `u` at the start of the execution does not hold `root`.
    (fresh : (e.start u).blocks[root]? = none)
    -- At event `n`, the store of `u` holds `block` under `root`.
    (held : ((e.world n).state u).blocks[root]? = some block)
    -- Its current slot there is the slot of the block.
    (current : ((e.world n).state u).getCurrentSlot config = .ok block.slot)
    -- The time into the slot there is `elapsed`.
    (into : ((e.world n).state u).getTimeIntoSlotMs config = .ok elapsed)
    -- The attestations of a slot are due at the time `due` into it.
    (dueOk : getAttestationDueMs config fork = .ok due)
    -- The time into the slot is less than `due`.
    (early : elapsed < due) :
    -- The store there records the block as timely.
    ((e.world n).state u).blockTimeliness[root]? = some true := by
  -- The block entered the store at an earlier event, since the store did not hold it at the start.
  --
  -- No handler accepts a block from a later slot, so the clock was then in the slot of the block.
  --
  -- The clock never goes back, so the deadline had not passed then either.
  --
  -- Every move keeps that record, and the start holds no block that it speaks of.
  have records : ∀ n, RecordsTimely (config := config) fork (e.start u) ((e.world n).state u) := by
    intro n
    induction n with
    | zero =>
      intro root block found fresh
      change (e.start u).blocks[root]? = some block at found
      rw [found] at fresh
      cases fresh
    | succ n ih =>
      rcases e.state_succ n u with same | ⟨-, moved⟩
      · rw [same]
        exact ih
      · exact Handles.recordsTimely moved ih
  exact (records n root block held fresh).2 elapsed due current into dueOk early

/-- The boost of a store stays with its block while the clock of the store stays in one slot.

The boosted root must not be 32 zero bytes, the value that means no boost. -/
theorem Execution.proposerBoostRoot_of_le
    (e : Execution (forkChoice config checks sources signed sends) J) {u : ν} {k n : ℕ}
    (later : k ≤ n) {slot : Slot}
    (boosted : ((e.world k).state u).proposerBoostRoot ≠ Vector.replicate 32 0)
    (start : ((e.world k).state u).getCurrentSlot config = .ok slot)
    (stays : ((e.world n).state u).getCurrentSlot config = .ok slot) :
    ((e.world n).state u).proposerBoostRoot = ((e.world k).state u).proposerBoostRoot := by
  -- From `k` on the slot never falls, and while it is the slot of `k` the boost stays.
  suffices holds : ∀ j, k ≤ j →
      (∃ now, ((e.world j).state u).getCurrentSlot config = .ok now ∧ slot ≤ now) ∧
      (((e.world j).state u).getCurrentSlot config = .ok slot →
        ((e.world j).state u).proposerBoostRoot = ((e.world k).state u).proposerBoostRoot) from
    (holds n later).2 stays
  intro j le
  induction j, le using Nat.le_induction with
  | base => exact ⟨⟨slot, start, UInt64.le_refl _⟩, fun _ => rfl⟩
  | succ j _ ih =>
    obtain ⟨⟨now, nowOk, after⟩, keep⟩ := ih
    rcases e.state_succ j u with same | ⟨-, moved⟩
    · rw [same]
      exact ⟨⟨now, nowOk, after⟩, keep⟩
    obtain ⟨-, -, slots⟩ := Handles.clock moved
    obtain ⟨next, nextOk, grows⟩ := slots now nowOk
    refine ⟨⟨next, nextOk, UInt64.le_trans after grows⟩, fun inSlot => ?_⟩
    rw [nextOk, Except.ok.injEq] at inSlot
    subst inSlot
    -- The slot did not move, so the move kept the boost.
    have same : now = next := UInt64.le_antisymm grows after
    subst same
    rw [Handles.proposerBoostRoot_of_ne_zero moved (keep nowOk ▸ boosted) nowOk nextOk,
      keep nowOk]

/-- Along an execution, a store keeps its time of genesis, and never sets its clock back. -/
private theorem Execution.clock_of_le
    (e : Execution (forkChoice config checks sources signed sends) J) (u : ν) {j k : ℕ}
    (le : j ≤ k) :
    ((e.world k).state u).genesisTimeMs = ((e.world j).state u).genesisTimeMs ∧
      ((e.world j).state u).timeMs ≤ ((e.world k).state u).timeMs ∧
      ∀ slot, ((e.world j).state u).getCurrentSlot config = .ok slot →
        ∃ later, ((e.world k).state u).getCurrentSlot config = .ok later ∧ slot ≤ later := by
  induction k, le using Nat.le_induction with
  | base => exact ⟨rfl, UInt64.le_refl _, fun slot ok => ⟨slot, ok, UInt64.le_refl _⟩⟩
  | succ k _ ih =>
    obtain ⟨genesis, forward, slots⟩ := ih
    rcases e.state_succ k u with same | ⟨-, moved⟩
    · rw [same]
      exact ⟨genesis, forward, slots⟩
    obtain ⟨genesis', forward', slots'⟩ := Handles.clock moved
    refine ⟨genesis'.trans genesis, UInt64.le_trans forward forward', fun slot ok => ?_⟩
    obtain ⟨mid, midOk, low⟩ := slots slot ok
    obtain ⟨later, laterOk, high⟩ := slots' mid midOk
    exact ⟨later, laterOk, UInt64.le_trans low high⟩

/-- A store boosts a block that it took before the deadline, for the rest of the slot. -/
theorem Execution.proposerBoostRoot_of_held
    (e : Execution (forkChoice config checks sources signed sends) J) {u : ν} {k n : ℕ}
    -- The event `n` is no earlier than `k`.
    (later : k ≤ n)
    -- Up to `k`, each parent that the store holds is at an earlier slot than its child.
    (lower : ∀ m ≤ k, ((e.world m).state u).ParentsBelow) {root : Root}
    -- The root of the block is not zero.
    (nonzero : root ≠ Vector.replicate 32 0) {block : ForkedBeaconBlock preset}
    -- The store at the start does not hold the block.
    {elapsed due : UInt64} (fresh : (e.start u).blocks[root]? = none)
    -- At event `k`, the store holds the block under `root`.
    (held : ((e.world k).state u).blocks[root]? = some block)
    -- Its current slot there is the slot of the block.
    (current : ((e.world k).state u).getCurrentSlot config = .ok block.slot)
    -- The time into the slot there is `elapsed`.
    (into : ((e.world k).state u).getTimeIntoSlotMs config = .ok elapsed)
    -- The attestation deadline is `due` into the slot.
    (dueOk : getAttestationDueMs config fork = .ok due)
    -- That time is before the attestation deadline `due`.
    (early : elapsed < due)
    -- At each event up to `k` where the store does not hold the block yet:
    (headed : ∀ m ≤ k, ((e.world m).state u).blocks[root]? = none →
      -- It holds the parent there.
      (∃ parent, ((e.world m).state u).blocks[block.parentRoot]? = some parent) →
      -- Its current slot is the slot of the block.
      ((e.world m).state u).getCurrentSlot config = .ok block.slot →
      -- Then its head and the parent of the block have one dependent root for the epoch.
      (∃ head dependent, ((e.world m).state u).getHead config
            (config.consensusForkAtEpoch (computeEpochAtSlot preset block.slot)) = .ok head ∧
          ((e.world m).state u).getShufflingDependentRoot fork head.root
            (computeEpochAtSlot preset block.slot) = .ok dependent ∧
          ((e.world m).state u).getShufflingDependentRoot fork block.parentRoot
            (computeEpochAtSlot preset block.slot) = .ok dependent) ∧
        -- And nothing is boosted.
        ((e.world m).state u).proposerBoostRoot = Vector.replicate 32 0)
    -- At event `n`, the store is still in the slot of the block.
    (stays : ((e.world n).state u).getCurrentSlot config = .ok block.slot) :
    -- The store at event `n` boosts the block.
    ((e.world n).state u).proposerBoostRoot = root := by
  classical
  -- Take the first event whose store holds the root.
  have exists_held : ∃ j, ((e.world j).state u).blocks[root]? ≠ none := ⟨k, by simp [held]⟩
  have first := Nat.find_spec exists_held
  have firstLe : Nat.find exists_held ≤ k := Nat.find_min' exists_held (by simp [held])
  have positive : Nat.find exists_held ≠ 0 := by
    intro zero
    rw [zero] at first
    simp [Execution.world_zero, World.initial, fresh] at first
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero positive
  have absent : ((e.world m).state u).blocks[root]? = none := by
    simpa using Nat.find_min exists_held (show m < Nat.find exists_held by omega)
  rw [hm] at first firstLe
  -- The entry at that event stays up to the event that holds the block, so it is the block.
  obtain ⟨entry, entryFound⟩ := Option.ne_none_iff_exists'.mp first
  have found := e.blocks_of_le firstLe entryFound
  rw [held, Option.some.injEq] at found
  subst found
  -- The move at the previous event is a new block that the block handler accepts.
  rcases e.state_succ m u with same | ⟨-, moved⟩
  · rw [same, absent] at entryFound
    cases entryFound
  rcases moved.blocks_or_onBlock with same | ⟨sb, step⟩
  · rw [same, absent] at entryFound
    cases entryFound
  rcases Store.onBlock_same_or_insert step with same | ⟨blockRoot, hashed, new, blocks, -⟩
  · rw [same, absent] at entryFound
    cases entryFound
  rw [blocks, getElem?_insert_root] at entryFound
  split at entryFound
  rotate_left
  · rw [absent] at entryFound
    cases entryFound
  rename_i rootEq
  subst rootEq
  rw [Option.some.injEq] at entryFound
  subst entryFound
  have new' : ¬ ((e.world m).state u).blocks.contains blockRoot := by simpa using new
  have clock := Store.onBlock_sameClock step
  -- The handler refuses a block from a later slot, and the clock never goes back.
  obtain ⟨now, nowOk, notFuture⟩ := (Store.onBlock_checks hashed new' step).1
  obtain ⟨genesis, forward, slots⟩ := e.clock_of_le u (show m ≤ k by omega)
  obtain ⟨later', laterOk, grows⟩ := slots now nowOk
  rw [current, Except.ok.injEq] at laterOk
  subst laterOk
  have same : now = sb.message.slot := UInt64.le_antisymm grows notFuture
  subst same
  -- The clock is no further into the slot than at the later event.
  obtain ⟨start, startOk⟩ : ∃ start,
      computeTimeAtSlotMs config ((e.world m).state u).genesisTimeMs sb.message.slot =
        .ok start := by
    unfold Store.getTimeIntoSlotMs at into
    rw [current, genesis] at into
    simp only [bind_ok_iff, mapError_ok_iff] at into
    obtain ⟨_, same, start, startOk, -⟩ := into
    obtain rfl := Except.ok.inj same
    exact ⟨start, startOk⟩
  have intoBefore : ((e.world m).state u).getTimeIntoSlotMs config =
      .ok (((e.world m).state u).timeMs - start) := by
    simp [Store.getTimeIntoSlotMs, nowOk, startOk, Except.mapError, bind, Except.bind,
      pure, Except.pure]
  have le := getTimeIntoSlotMs_le genesis forward nowOk current intoBefore into
  -- The chain of the parent holds the finalized block, so the store holds the parent.
  have parentKnown :
      ∃ parent, ((e.world m).state u).blocks[sb.message.parentRoot]? = some parent := by
    -- The handler reads the checkpoint block on the chain of the parent.
    have checked := (Store.onBlock_checks hashed new' step).2.2
    -- That read walks down from the parent.
    obtain ⟨_, _, -, walked, -⟩ := Store.getCheckpointBlock_walk_root checked
    -- The walk succeeds, so it starts from a held block: the parent.
    obtain ⟨parent, parentFound, -⟩ := Store.getAncestor_ok_cases walked
    exact ⟨parent, parentFound⟩
  -- Before the block, the head is its parent and nothing is boosted.
  obtain ⟨⟨head, dependent, headOk, headDependent, parentDependent⟩, unboosted⟩ :=
    headed m (by omega) new parentKnown nowOk
  obtain ⟨parent, parentFound⟩ := Store.exists_of_getShufflingDependentRoot parentDependent
  have below := lower (m + 1) (by omega) blockRoot ⟨fork, sb.message⟩ parent
    (by rw [blocks, getElem?_insert_root]; simp)
    (moved.blocks_of_found parentFound)
  simp only [Store.onBlock, hashed, new', bind, Except.bind, Except.mapError, ↓reduceIte,
    Bool.false_eq_true] at step
  have boost := Store.addBlock_proposerBoostRoot unboosted nowOk intoBefore dueOk
    (UInt64.lt_of_le_of_lt le early) headOk headDependent parentDependent new parentFound below
    step
  -- The boost stays while the clock stays in the slot.
  rw [e.proposerBoostRoot_of_le (show m + 1 ≤ n by omega) (boost ▸ nonzero)
    (clock.getCurrentSlot ▸ nowOk) stays, boost]

/-- An up-to-date store holds each block of its view that its block handler accepts. -/
theorem UpToDate.contains_of_onBlock {store : Store preset}
    (upToDate : UpToDate config checks sources time view store)
    {signed : SignedBeaconBlock preset fork} (member : .block signed ∈ view)
    {after : Store preset} (accepted : store.onBlock config checks sources signed = .ok after)
    {root : Root} (hashed : SszType.hashTreeRoot signed.message = .ok root) :
    store.blocks.contains root := by
  -- The accepted block is a move, which leaves an up-to-date store as it is.
  have same := upToDate.2 after (.block member accepted)
  by_contra new
  have found := (Store.onBlock_new hashed new accepted).2.1
  rw [same] at found
  exact new (Std.TreeMap.contains_eq_isSome_getElem?.trans (by simp [found]))

section Duty

variable (config checks fork) in
/-- A store names a validator as the proposer of a slot, when its head is older than the slot.

The state of the head goes through the empty slots up to the slot, and names the validator. -/
def IsProposer (store : Store preset) (slot : Slot) (v : ValidatorIndex) : Prop :=
  ∃ head block headState state, store.getHead config fork = .ok head ∧
    store.blocks[head.root]? = some block ∧ block.slot < slot ∧
    store.blockState fork head.root = .ok headState ∧
    lookaheadState config checks headState slot = .ok state ∧
    getBeaconProposerIndex state = .ok v

variable {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64}

/-- A proposal of an honest validator, as its duty asks, at the `n`-th event of an execution.

The event sends a new block of the slot at its start, on the head of the up-to-date store.

The parent is the head, not the parent of a late head that a proposer may build on instead. -/
structure ProposalAt {J : Set ValidatorIndex}
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J) (v : ValidatorIndex) (slot : Slot) (time n : ℕ)
    (signed : SignedBeaconBlock preset fork) : Prop where
  sends : e.events n = .send v (.block signed)
  atTime : (e.world n).time = time
  -- The time is the start of the slot.
  atStart : ∃ start, computeTimeAtSlotMs config genesisTimeMs slot = .ok start ∧
    time = start.toNat
  inSlot : signed.message.slot = slot
  proposer : signed.message.proposerIndex = v
  genesis : ((e.world n).state v).genesisTimeMs = genesisTimeMs
  upToDate : UpToDate config checks sources time ((e.world n).view v) ((e.world n).state v)
  -- The store names the validator as the proposer of the slot.
  names : IsProposer fork config checks ((e.world n).state v) slot v
  -- The block builds on the head node, with the payload status of the head from Gloas.
  onHead : ∃ head parent, ((e.world n).state v).getHead config fork = .ok head ∧
    head.root = signed.message.parentRoot ∧
    ((e.world n).state v).blocks[signed.message.parentRoot]? = some parent ∧
    Store.parentPayloadStatus fork ⟨fork, signed.message⟩ parent = head.payloadStatus
  -- The store does not hold the block yet, and its block handler accepts it.
  fresh : ∀ root, SszType.hashTreeRoot signed.message = .ok root →
    ((e.world n).state v).blocks.contains root = false
  accepted : ∃ after, ((e.world n).state v).onBlock config checks sources signed = .ok after

/-- The duty to propose, on an execution with honest validators `J`, in the slots `[first, last)`.

At the start of each slot from the start of the execution, each honest store is up to date once.

It follows the time of genesis, and the validator proposes at the first such event when named.

An honest validator sends a block only as its duty asks, at most one in every slot. -/
def Proposes {J : Set ValidatorIndex} (first last : Slot)
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J) : Prop :=
  (∀ v ∈ J, ∀ slot start, first ≤ slot → slot < last →
    computeTimeAtSlotMs config genesisTimeMs slot = .ok start → e.startTime ≤ start.toNat →
    ∃ n, (e.world n).time = start.toNat ∧ ((e.world n).state v).genesisTimeMs = genesisTimeMs ∧
      UpToDate config checks sources start.toNat ((e.world n).view v) ((e.world n).state v) ∧
      (∀ k < n, (e.world k).time = start.toNat →
        ¬ UpToDate config checks sources start.toNat ((e.world k).view v) ((e.world k).state v)) ∧
      (IsProposer fork config checks ((e.world n).state v) slot v →
        ∃ signed, ProposalAt e v slot start.toNat n signed)) ∧
  (∀ v ∈ J, ∀ n m (signed other : SignedBeaconBlock preset fork),
    e.events n = .send v (.block signed) → e.events m = .send v (.block other) →
    signed.message.slot = other.message.slot → signed = other) ∧
  ∀ v ∈ J, ∀ n (signed : SignedBeaconBlock preset fork),
    e.events n = .send v (.block signed) → ∃ slot time, ProposalAt e v slot time n signed

/-- Only its proposer first sends a block that names an honest validator as proposer.

Any validator may send such a block again once it was sent.

It is an assumption on the adversary, in place of the signature of the proposer. -/
def UnforgedProposals {J : Set ValidatorIndex}
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J) : Prop :=
  ∀ v n (signed : SignedBeaconBlock preset fork), e.events n = .send v (.block signed) →
    signed.message.proposerIndex ∈ J →
    signed.message.proposerIndex = v ∨ .block signed ∈ (e.world n).sent

/-- Under synchrony with delay `Δ`, a proposal reaches every honest validator `Δ` later. -/
theorem ProposalAt.mem_view {J : Set ValidatorIndex}
    {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J} {Δ : ℕ} (sync : e.Synchronous Δ) {v u : ValidatorIndex}
    (honest : v ∈ J) (receiver : u ∈ J) {slot : Slot} {time n : ℕ}
    {signed : SignedBeaconBlock preset fork} (proposal : ProposalAt e v slot time n signed)
    {k : ℕ} (late : time + Δ ≤ (e.world k).time) : .block signed ∈ (e.world k).view u := by
  refine e.mem_view_of_send sync proposal.sends honest receiver ?_
  rw [proposal.atTime, Nat.max_zero]
  exact late

/-- The proposed block has a root at which the proposer's store held no block before it. -/
theorem ProposalAt.exists_fresh_root {J : Set ValidatorIndex}
    {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J} {v : ValidatorIndex} {slot : Slot} {time n : ℕ}
    {signed : SignedBeaconBlock preset fork} (proposal : ProposalAt e v slot time n signed) :
    ∃ root, SszType.hashTreeRoot signed.message = .ok root ∧
      ¬ ((e.world n).state v).blocks.contains root := by
  obtain ⟨after, added⟩ := proposal.accepted
  -- The block handler accepts the block only once its root is computed.
  obtain ⟨root, rooted⟩ : ∃ root, SszType.hashTreeRoot signed.message = .ok root := by
    revert added
    unfold Store.onBlock
    cases SszType.hashTreeRoot signed.message <;> simp [Except.mapError, bind, Except.bind]
  exact ⟨root, rooted, by simp [proposal.fresh root rooted]⟩

end Duty

/-! ## An execution where an honest validator proposes -/

/-- Slot one is in epoch zero, when an epoch has more than one slot. -/
private theorem computeEpochAtSlot_one {preset : Preset} (epochs : 1 < preset.SLOTS_PER_EPOCH) :
    computeEpochAtSlot preset 1 = 0 := by
  simp only [computeEpochAtSlot]
  exact UInt64.toNat_inj.mp (by
    simpa [UInt64.toNat_div] using Nat.div_eq_of_lt (UInt64.lt_iff_toNat_lt.mp epochs))

/-- A store in slot zero ticks to the start of slot one by setting its clock and dropping the boost.

Slot one must not start an epoch. -/
private theorem onTick_slotOne {store : Store preset} {timeMs : UInt64}
    (current : store.getCurrentSlot config = .ok 0)
    (startOk : computeTimeAtSlotMs config store.genesisTimeMs 1 = .ok timeMs)
    (slotted : computeSlotAtTimeMs config store.genesisTimeMs timeMs = .ok 1)
    (epochs : 1 < preset.SLOTS_PER_EPOCH) :
    store.onTick config timeMs =
      .ok { store with timeMs, proposerBoostRoot := Vector.replicate 32 0 } := by
  have zero : computeSlotAtTimeMs config store.genesisTimeMs store.timeMs = .ok 0 := by
    unfold Store.getCurrentSlot at current
    cases computed : computeSlotAtTimeMs config store.genesisTimeMs store.timeMs with
    | error e => simp [computed, Except.mapError] at current
    | ok s => simpa [computed, Except.mapError] using current
  have since : computeSlotsSinceEpochStart preset 1 = .ok 1 := by
    simp [computeSlotsSinceEpochStart, computeEpochAtSlot_one epochs, computeStartSlotAtEpoch,
      Uint64.mulChecked, bind, Except.bind, pure, Except.pure]
  -- The first tick enters slot one, which drops the boost and starts no epoch.
  have first : store.onTickPerSlot config timeMs =
      .ok { store with timeMs, proposerBoostRoot := Vector.replicate 32 0 } := by
    simp [Store.onTickPerSlot, Store.getCurrentSlot, zero, slotted, since, bind, Except.bind,
      pure, Except.pure, Except.mapError]
  have caught : Store.tickToSlot config store 1 =
      .ok { store with timeMs, proposerBoostRoot := Vector.replicate 32 0 } := by
    rw [Store.tickToSlot.eq_1]
    simp [Store.getCurrentSlot, zero, Uint64.addChecked, startOk, first, Store.slotsUntil,
      slotted, bind, Except.bind, Except.mapError]
    rw [Store.tickToSlot.eq_1]
    simp [Store.getCurrentSlot, slotted, bind, Except.bind, Except.mapError, pure, Except.pure]
  -- The second tick stays in slot one, so it changes nothing.
  have again : ({ store with timeMs, proposerBoostRoot := Vector.replicate 32 0 } :
      Store preset).onTickPerSlot config timeMs =
      .ok { store with timeMs, proposerBoostRoot := Vector.replicate 32 0 } := by
    simp [Store.onTickPerSlot, Store.getCurrentSlot, slotted, since, bind, Except.bind, pure,
      Except.pure, Except.mapError]
  simp [Store.onTick, slotted, caught, again, Except.mapError, bind, Except.bind]

/-- The events of a witness: wait, tick, send, take the message, wait, tick, then wait on. -/
private def takeEvents {ν μ σ : Type*} (tickTime laterTime : ℕ) (v : ν) (ticked taken caught : σ)
    (m : μ) : ℕ → Event ν μ σ
  | 0 => .wait tickTime
  | 1 => .move v ticked
  | 2 => .send v m
  | 3 => .move v taken
  | 4 => .wait laterTime
  | 5 => .move v caught
  | n + 6 => .wait (laterTime + n + 1)

section Take

variable {ν' μ σ : Type*} [DecidableEq ν'] {time tickTime laterTime : ℕ} {state : ν' → σ}
  {v : ν'} {ticked taken caught : σ} {m : μ}

private theorem worldAt_take_two :
    worldAt (World.initial time state) (takeEvents tickTime laterTime v ticked taken caught m) 2 =
      { time := tickTime
        sent := ∅
        view := fun _ => ∅
        state := Function.update state v ticked } := by
  simp [worldAt, takeEvents, World.initial, World.apply]

private theorem worldAt_take_three :
    worldAt (World.initial time state) (takeEvents tickTime laterTime v ticked taken caught m) 3 =
      { time := tickTime
        sent := {m}
        view := Function.update (fun _ => ∅) v {m}
        state := Function.update state v ticked } := by
  simp [worldAt, takeEvents, World.initial, World.apply]

private theorem worldAt_take_four :
    worldAt (World.initial time state) (takeEvents tickTime laterTime v ticked taken caught m) 4 =
      { time := tickTime
        sent := {m}
        view := Function.update (fun _ => ∅) v {m}
        state := Function.update state v taken } := by
  simp [worldAt, takeEvents, World.initial, World.apply]

private theorem worldAt_take_five :
    worldAt (World.initial time state) (takeEvents tickTime laterTime v ticked taken caught m) 5 =
      { time := laterTime
        sent := {m}
        view := Function.update (fun _ => ∅) v {m}
        state := Function.update state v taken } := by
  simp [worldAt, takeEvents, World.initial, World.apply]

/-- After the second tick, the clock moves on by one at each event. -/
private theorem worldAt_take (n : ℕ) :
    worldAt (World.initial time state) (takeEvents tickTime laterTime v ticked taken caught m)
        (n + 6) =
      { time := laterTime + n
        sent := {m}
        view := Function.update (fun _ => ∅) v {m}
        state := Function.update state v caught } := by
  induction n with
  | zero => simp [worldAt, takeEvents, World.initial, World.apply]
  | succ n ih =>
    rw [worldAt, ih]
    simp [takeEvents, World.apply]
    omega

end Take

/-- A store at its own clock, with a slot, is up to date with one known block without votes. -/
private theorem upToDate_known {checks : SignatureChecks} {sources : BlockSources preset fork}
    {store : Store preset} {slot : Slot} {signed : SignedBeaconBlock preset fork}
    {root : Root} (current : store.getCurrentSlot config = .ok slot)
    (rooted : SszType.hashTreeRoot signed.message = .ok root) (known : store.blocks.contains root)
    (noAttestations : signed.message.body.attestations.data = #[])
    (noSlashings : signed.message.body.attesterSlashings.data = #[]) :
    UpToDate config checks sources store.timeMs.toNat {.block signed} store := by
  refine ⟨rfl, fun after handles => ?_⟩
  cases handles with
  | tick _ _ ticks =>
    rw [Nat.toUInt64_eq, UInt64.ofNat_toNat, onTick_timeMs current] at ticks
    exact (Except.ok.inj ticks).symm
  | block member step =>
    cases Set.mem_singleton_iff.mp member
    rw [Store.onBlock_known rooted known] at step
    exact (Except.ok.inj step).symm
  | blockAttestation member _ _ carried _ =>
    cases Set.mem_singleton_iff.mp member
    simp [noAttestations] at carried
  | blockAttesterSlashing member _ _ carried _ =>
    cases Set.mem_singleton_iff.mp member
    simp [noSlashings] at carried
  | _ => simp_all

/-- From Gloas, a store that holds only an anchor block at slot zero, in slot one, heads empty.

The head is the empty node of the anchor: its payload is not verified, and it has no child. -/
private theorem getHead_anchor_of_gloas {store : Store preset}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {anchorRoot : Root} {rules : Fork} (gloas : .glamsterdam ≤ rules)
    (blocks : store.blocks =
      (∅ : Std.TreeMap Root (ForkedBeaconBlock preset)).insert anchorRoot ⟨fork, anchorBlock⟩)
    (states : store.blockStates =
      (∅ : Std.TreeMap Root (ForkedBeaconState preset)).insert anchorRoot ⟨fork, anchorState⟩)
    (justified : store.justifiedCheckpoint = ⟨getCurrentEpoch anchorState, anchorRoot⟩)
    (finalized : store.finalizedCheckpoint = ⟨getCurrentEpoch anchorState, anchorRoot⟩)
    (epoch : store.getCurrentStoreEpoch config = .ok 0)
    (slotOne : store.getCurrentSlot config = .ok 1)
    (unverified : store.isPayloadVerified anchorRoot = false) (stateZero : anchorState.slot = 0)
    (blockZero : anchorBlock.slot = 0) (parent : anchorBlock.parentRoot ≠ anchorRoot) :
    store.getHead config rules = .ok ⟨anchorRoot, .empty⟩ := by
  have epochZero : getCurrentEpoch anchorState = 0 := by
    simp [getCurrentEpoch, computeEpochAtSlot, stateZero]
  -- The pending node of the anchor has only its empty node as a child.
  have pendingChildren : store.getNodeChildren rules ⟨anchorRoot, .pending⟩ =
      .ok [⟨anchorRoot, .empty⟩] := by
    simp [Store.getNodeChildren, gloas, unverified, pure, Except.pure]
  -- The anchor block is not its own parent, so its empty node has no child.
  have emptyChildren : store.getNodeChildren rules ⟨anchorRoot, .empty⟩ = .ok [] := by
    simp [Store.getNodeChildren, blocks, parent, pure, Except.pure, Std.TreeMap.getElem?_insert]
  have ancestor :
      store.getAncestor rules ⟨anchorRoot, .pending⟩ 0 = .ok ⟨anchorRoot, .pending⟩ :=
    Store.getAncestor_of_le (block := ⟨fork, anchorBlock⟩) (by simp [blocks]) (by simp [blockZero])
  -- Both checkpoints sit at the genesis epoch, so the empty node of the anchor is a viable leaf.
  have viable : store.isViableLeaf config rules ⟨anchorRoot, .empty⟩ = .ok true := by
    simp [Store.isViableLeaf, epoch, Store.getVotingSource, Store.forkedBlockState, Store.block,
      blocks, states, Store.getCheckpointBlock, ancestor, justified, finalized, epochZero,
      GENESIS_EPOCH, computeStartSlotAtEpoch, Uint64.mulChecked, bind, Except.bind, pure,
      Except.pure, Except.mapError, blockZero, computeEpochAtSlot]
  have rank : store.nodeRank ⟨anchorRoot, .empty⟩ < store.nodeRank ⟨anchorRoot, .pending⟩ := by
    simp [Store.nodeRank, blocks]
  have emptyTree : store.filterNodeTree config rules ⟨anchorRoot, .empty⟩ =
      .ok [⟨anchorRoot, .empty⟩] := by
    rw [Store.filterNodeTree]
    simp [emptyChildren, viable, bind, Except.bind, pure, Except.pure]
  have tree : store.getFilteredNodeTree config rules =
      .ok [⟨anchorRoot, .empty⟩, ⟨anchorRoot, .pending⟩] := by
    rw [Store.getFilteredNodeTree, justified, Store.filterNodeTree]
    simp [pendingChildren, rank, emptyTree, bind, Except.bind, pure, Except.pure]
  -- In slot one the empty node of the anchor decides its payload: it weighs nothing, ties at one.
  have decision : store.isPreviousSlotPayloadDecision config ⟨anchorRoot, .empty⟩ = .ok true := by
    simp [Store.isPreviousSlotPayloadDecision, Store.block, blocks, blockZero, slotOne,
      Uint64.addChecked, bind, Except.bind, pure, Except.pure, Except.mapError]
  have weighed (tally : Except ForkChoiceError VoteTally) :
      store.weighNode config rules tally ⟨anchorRoot, .empty⟩ =
        .ok ⟨⟨anchorRoot, .empty⟩, 0, 1⟩ := by
    simp [Store.weighNode, Store.getWeight, Store.tiebreaker, Store.getPayloadStatusTiebreaker,
      gloas, decision, bind, Except.bind, pure, Except.pure]
  -- The walk moves from the pending node to its only child, the empty node, and stops there.
  have first (tally : Except ForkChoiceError VoteTally) (nodes : List ForkChoiceNode)
      (mem : ⟨anchorRoot, .empty⟩ ∈ nodes) :
      store.heaviestChild config rules tally nodes ⟨anchorRoot, .pending⟩ =
        .ok (some ⟨anchorRoot, .empty⟩) := by
    simp [Store.heaviestChild, pendingChildren, mem, weighed, chooseHeaviest, bind, Except.bind,
      pure, Except.pure]
  have last (tally : Except ForkChoiceError VoteTally) (nodes : List ForkChoiceNode) :
      store.heaviestChild config rules tally nodes ⟨anchorRoot, .empty⟩ = .ok none := by
    simp [Store.heaviestChild, emptyChildren, chooseHeaviest, bind, Except.bind, pure,
      Except.pure]
  rw [Store.getHead, tree]
  simp only [gloas, List.isEmpty_cons, Bool.false_eq_true, and_false, ite_false, justified, bind,
    Except.bind]
  rw [Store.getHeadFrom, first _ _ (by simp)]
  simp only [bind, Except.bind, rank, ↓reduceDIte]
  rw [Store.getHeadFrom, last]
  rfl

/-- A transition from slot zero to a block of slot one keeps the finalized checkpoint. -/
private theorem stateTransition_finalized_slotOne {engine : ExecutionEngine preset fork}
    {state post : BeaconState preset fork} {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool} (stateZero : state.slot = 0) (slotOne : signed.message.slot = 1)
    (epochs : 1 < preset.SLOTS_PER_EPOCH)
    (transition : stateTransition config checks engine state signed validateResult = .ok post) :
    post.finalizedCheckpoint = state.finalizedCheckpoint := by
  obtain ⟨run, rfl⟩ := stateTransition_steps transition
  have frame := frame_processBlock run.block.processedOk
  -- The slots run one step, from slot zero to slot one.
  have slotsOk := run.advancedOk
  rw [slotOne, processSlots_ok_iff, stateZero] at slotsOk
  simp only [advanceSlots, UInt64.toNat_one, UInt64.toNat_zero, bind_ok_iff, pure,
    Except.pure, Except.ok.injEq] at slotsOk
  obtain ⟨-, advanced, advancedOk, same⟩ := slotsOk
  obtain ⟨step, rfl⟩ := advanceSlot_steps advancedOk
  have cachedFrame := frame_processSlot step.cachedOk
  have next := step.next_toNat
  rw [stateZero] at next
  rcases processEpochIfLastSlot_cases step.epochedOk with ⟨boundary, -⟩ | ⟨-, epochSame⟩
  -- Slot one does not start an epoch, so no epoch step runs.
  · exfalso
    have mod := congrArg UInt64.toNat boundary
    have big := UInt64.lt_iff_toNat_lt.mp epochs
    rw [UInt64.toNat_mod, next, Nat.mod_eq_of_lt (by simpa using big)] at mod
    simp at mod
  -- The slot and the block leave the finalized checkpoint as it was.
  · rw [frame.finalized, ← same]
    simp only [epochSame]
    exact cachedFrame.finalized

/-- A new block whose state finalizes epoch zero keeps the finalized checkpoint at epoch zero. -/
private theorem onBlock_finalized_of_zero {signed : SignedBeaconBlock preset fork}
    {blockRoot : Root} {state : BeaconState preset fork}
    -- The block has the root `blockRoot`.
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    -- The store does not hold the block yet.
    (new : ¬ store.blocks.contains blockRoot)
    -- The checks on the block pass and give the state `state`.
    (valid : store.validateOnBlock config checks sources signed blockRoot = .ok state)
    -- The store finalizes epoch zero.
    (zero : store.finalizedCheckpoint.epoch = 0)
    -- That state finalizes epoch zero too.
    (stateZero : state.finalizedCheckpoint.epoch = 0)
    -- Justification and finalization leave that state as it is.
    (pulled : processJustificationAndFinalization config state = .ok state)
    -- The block handler accepts the block and gives the store `after`.
    (added : store.onBlock config checks sources signed = .ok after) :
    -- The new store keeps the finalized checkpoint.
    after.finalizedCheckpoint = store.finalizedCheckpoint := by
  obtain ⟨run⟩ := Store.onBlock_run root new added
  -- The state of the run is the state that the checks give.
  have same : run.state = state := Except.ok.inj (run.validOk.symm.trans valid)
  -- Its finalized epoch is not greater, so the store keeps its finalized checkpoint.
  have kept : (run.boosted.updateCheckpoints run.state.currentJustifiedCheckpoint
      run.state.finalizedCheckpoint).finalizedCheckpoint = store.finalizedCheckpoint := by
    rw [Store.updateCheckpoints_finalizedCheckpoint_eq, run.boosted_sameCheckpoints.2.1, same]
    simp [zero, stateZero]
  -- The pull-up runs on the state of the block, which justification leaves as it is.
  obtain ⟨-, -, -, -, held, counted, found, countedOk, moved, cases, sameMoved, -⟩ :=
    Store.computePulledUpTip_frame run.pulledOk
  rw [Store.updateCheckpoints_blockStates, run.boosted_blockStates, same] at found
  simp only [Std.TreeMap.getElem?_insert_self, Option.some.injEq, ForkedBeaconState.mk.injEq,
    heq_eq_eq, true_and] at found
  subst found
  rw [pulled, Except.ok.injEq] at countedOk
  subst countedOk
  rw [sameMoved.2.1]
  -- Whether or not the pull-up moves the realized checkpoints, the finalized one stays.
  rcases cases with rfl | rfl
  · rw [Store.updateUnrealizedCheckpoints_finalizedCheckpoint, kept]
  · rw [Store.updateCheckpoints_finalizedCheckpoint_eq,
      Store.updateUnrealizedCheckpoints_finalizedCheckpoint, kept]
    simp [stateZero]

/-- With one validator, a block held a positive delay before is held, so its handler accepts it. -/
private theorem blocksAdmitted_of_singleton {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {v : ValidatorIndex}
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) {v}) {Δ : ℕ} (positive : 0 < Δ) (last : ℕ) :
    BlocksAdmitted e 0 Δ last := by
  intro w holder u receiver n k _ signedBlock blockRoot _ _ found waited _ hashed _
  rw [Set.mem_singleton_iff] at holder receiver
  subst holder receiver
  -- The block came a positive delay before, so at an earlier event.
  have earlier : n ≤ k := by
    by_contra later
    have : (e.world k).time ≤ (e.world n).time := e.monotone_time (Nat.le_of_not_le later)
    rw [Nat.max_zero] at waited
    omega
  -- The store still holds it, so the handler leaves the store as it is.
  have kept := e.blocks_of_le earlier found
  exact ⟨_, Store.onBlock_known hashed
    (Std.TreeMap.contains_eq_isSome_getElem?.trans (by simp [kept]))⟩

/-- An honest proposer has an execution where it proposes, takes its block and ticks at `L`. -/
private theorem exists_takes_execution {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset}
    {sources : BlockSources preset fork} (assignment : Assignment preset)
    -- The store starts from an anchor.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok store)
    (stateZero : anchorState.slot = 0) (blockZero : anchorBlock.slot = 0)
    (before : fork < .bellatrix) (consensus : fork.consensus = fork)
    {signed : SignedBeaconBlock preset fork} (slotOne : signed.message.slot = 1)
    -- Its parent is the anchor block.
    (onAnchor : SszType.hashTreeRoot anchorBlock = .ok signed.message.parentRoot)
    -- The anchor block does not name its own root as its parent.
    (parent : anchorBlock.parentRoot ≠ signed.message.parentRoot) {root : Root}
    -- The block has the root `root`.
    (rooted : SszType.hashTreeRoot signed.message = .ok root)
    -- That root is not the root of the anchor block.
    (fresh : root ≠ signed.message.parentRoot) {post : BeaconState preset fork}
    -- The state transition accepts the block on the anchor state.
    (transition : stateTransition config .acceptAll sources.engine anchorState signed = .ok post)
    -- The block carries no attestation.
    (noAttestations : signed.message.body.attestations.data = #[])
    -- The block carries no attester slashing.
    (noSlashings : signed.message.body.attesterSlashings.data = #[])
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- Slot one does not start an epoch.
    (epochs : 1 < preset.SLOTS_PER_EPOCH) {due : UInt64}
    -- The attestation deadline is `due` into the slot.
    (dueOk : getAttestationDueMs config fork = .ok due) {Δ : ℕ}
    -- The delay `Δ` is positive.
    (positive : 0 < Δ) {L : ℕ}
    -- The time `L` is at or after the start of slot one.
    (early : store.genesisTimeMs.toNat + config.SLOT_DURATION_MS.toNat ≤ L)
    -- It is before the end of slot one.
    (late : L < store.genesisTimeMs.toNat + config.SLOT_DURATION_MS.toNat +
      config.SLOT_DURATION_MS.toNat)
    -- It fits in 64 bits.
    (fitsL : L < 2 ^ 64) :
    -- An execution of honest fork choice, whose only validator is the proposer.
    ∃ e : Execution (honestForkChoice config .acceptAll sources anchorState anchorBlock
        assignment store.genesisTimeMs) {signed.message.proposerIndex},
      -- It starts at the time of the anchor's store, from that store.
      e.startTime = store.timeMs.toNat ∧ e.start = (fun _ => store) ∧
      -- The third event sends the block.
      e.events 2 = .send signed.message.proposerIndex (.block signed) ∧
      -- The store there names the sender as the proposer of slot one.
      IsProposer fork config .acceptAll ((e.world 2).state signed.message.proposerIndex) 1
        signed.message.proposerIndex ∧
      -- That send is the proposal of slot one, at the start of the slot.
      ProposalAt e signed.message.proposerIndex 1
        (store.genesisTimeMs.toNat + config.SLOT_DURATION_MS.toNat) 2 signed ∧
      -- The proposer does its duty in slot one, and the execution is synchronous with delay `Δ`.
      Proposes 1 2 e ∧ e.Synchronous Δ ∧
      -- The store at each event is reachable from the anchor.
      (∀ n, Store.ReachableAt config anchorState anchorBlock
        ((e.world n).state signed.message.proposerIndex)) ∧
      -- The sixth event is at the time `L`.
      (e.world 6).time = L ∧
      -- The store is up to date there.
      UpToDate config .acceptAll sources L ((e.world 6).view signed.message.proposerIndex)
        ((e.world 6).state signed.message.proposerIndex) ∧
      -- The block handler accepts the block there, since the store holds it.
      (∃ after, ((e.world 6).state signed.message.proposerIndex).onBlock config .acceptAll
        sources signed = .ok after) ∧
      -- The store holds no other block of slot one there.
      (∀ other block, ((e.world 6).state signed.message.proposerIndex).blocks[other]? =
        some block → block.slot = 1 → other = root) ∧
      -- With nothing finalized after epoch zero, the store there holds its finalized block.
      (anchorState.finalizedCheckpoint.epoch = 0 → ∃ finalizedBlock,
        ((e.world 6).state signed.message.proposerIndex).blocks[
          ((e.world 6).state signed.message.proposerIndex).finalizedCheckpoint.root]? =
            some finalizedBlock) ∧
      -- At an event up to the sixth, the store does not hold the block yet.
      ∀ m ≤ 6, ((e.world m).state signed.message.proposerIndex).blocks[root]? = none →
        -- The store holds the parent there.
        (∃ parent, ((e.world m).state signed.message.proposerIndex).blocks[
          signed.message.parentRoot]? = some parent) →
        -- Its current slot is slot one.
        ((e.world m).state signed.message.proposerIndex).getCurrentSlot config = .ok 1 →
        ∃ head dependent,
          ((e.world m).state signed.message.proposerIndex).getHead config
            (config.consensusForkAtEpoch (computeEpochAtSlot preset 1)) = .ok head ∧
          ((e.world m).state signed.message.proposerIndex).getShufflingDependentRoot fork head.root
            (computeEpochAtSlot preset 1) = .ok dependent ∧
          ((e.world m).state signed.message.proposerIndex).getShufflingDependentRoot fork
            signed.message.parentRoot (computeEpochAtSlot preset 1) = .ok dependent := by
  have fits : store.genesisTimeMs.toNat + config.SLOT_DURATION_MS.toNat < 2 ^ 64 := by omega
  have notGloas : fork < .glamsterdam := Nat.lt_trans before (by decide)
  have notGloas' : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt notGloas
  have notBellatrix : ¬ .bellatrix ≤ fork := Nat.not_le_of_lt before
  have notDeneb : ¬ .dencun ≤ fork := fun h => notBellatrix (Nat.le_trans (by decide) h)
  set v := signed.message.proposerIndex with vDef
  set parentRoot := signed.message.parentRoot with parentRootDef
  obtain ⟨anchorRoot, blockRooted, blocks, states⟩ := getForkchoiceStore_maps anchored
  obtain ⟨anchorRun⟩ := getForkchoiceStore_ok anchored
  have justified := anchorRun.justifiedCheckpointOk
  have finalized := anchorRun.finalizedCheckpointOk
  -- The root of the anchor run is the root that the hashing of the anchor block gives.
  rw [anchorRun.anchorRoot_eq blockRooted] at justified finalized
  rw [blockRooted, Except.ok.injEq] at onAnchor
  subst onAnchor
  -- The anchor sits at slot zero, so the clock of the store starts at genesis.
  have clock : store.timeMs = store.genesisTimeMs := by
    have timeOk := (getForkchoiceStore_timeMs anchored).2
    have bounded := UInt64.toNat_lt store.genesisTimeMs
    simp [stateZero, computeTimeAtSlotMs, Uint64.mulChecked, Uint64.addChecked, bind,
      Except.bind, bounded] at timeOk
    exact timeOk.symm
  have epochZero : getCurrentEpoch anchorState = 0 := by
    simp [getCurrentEpoch, computeEpochAtSlot, stateZero]
  have positiveSlot : 0 < config.SLOT_DURATION_MS.toNat := by
    simpa using UInt64.lt_iff_toNat_lt.mp slots
  have clockNat : store.timeMs.toNat = store.genesisTimeMs.toNat := by
    rw [clock]
  -- Slot one starts at the time `start`, one slot after genesis.
  set start := store.genesisTimeMs.toNat + config.SLOT_DURATION_MS.toNat with startDef
  have round : start.toUInt64.toNat = start := by
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt fits
  have startOk : computeTimeAtSlotMs config store.genesisTimeMs 1 = .ok start.toUInt64 := by
    have bounded := UInt64.toNat_lt config.SLOT_DURATION_MS
    have sum : store.genesisTimeMs + config.SLOT_DURATION_MS = start.toUInt64 :=
      UInt64.toNat_inj.mp (by rw [UInt64.toNat_add, round]; exact Nat.mod_eq_of_lt fits)
    have fits' : store.genesisTimeMs.toNat + config.SLOT_DURATION_MS.toNat < 2 ^ 64 := fits
    simp [computeTimeAtSlotMs, Uint64.mulChecked, Uint64.addChecked, bind, Except.bind, bounded,
      sum]
    exact fits'
  have slotted : computeSlotAtTimeMs config store.genesisTimeMs start.toUInt64 = .ok 1 :=
    computeSlotAtTimeMs_inside (due := 0) startOk (by simp [round]) slots
  have startSlot : store.getCurrentSlot config = .ok 0 :=
    stateZero ▸ getCurrentSlot_getForkchoiceStore slots anchored
  -- The validator ticks its store to the start of slot one.
  obtain ⟨ticked, tickedDef⟩ : ∃ ticked : Store preset,
      ticked = { store with timeMs := start.toUInt64
                            proposerBoostRoot := Vector.replicate 32 0 } :=
    ⟨_, rfl⟩
  have onTicked : store.onTick config start.toUInt64 = .ok ticked :=
    tickedDef ▸ onTick_slotOne startSlot startOk slotted epochs
  have tickedBlocks : ticked.blocks =
      (∅ : Std.TreeMap Root (ForkedBeaconBlock preset)).insert parentRoot
        ⟨fork, anchorBlock⟩ := by
    rw [tickedDef, ← blocks]
  have tickedStates : ticked.blockStates =
      (∅ : Std.TreeMap Root (ForkedBeaconState preset)).insert parentRoot ⟨fork, anchorState⟩ := by
    rw [tickedDef, ← states]
  have tickedGenesis : ticked.genesisTimeMs = store.genesisTimeMs := by rw [tickedDef]
  have tickedTime : ticked.timeMs = start.toUInt64 := by rw [tickedDef]
  have tickedSlot : ticked.getCurrentSlot config = .ok 1 := by
    simp [Store.getCurrentSlot, tickedGenesis, tickedTime, slotted, Except.mapError]
  have tickedEpoch : ticked.getCurrentStoreEpoch config = .ok 0 := by
    simp [Store.getCurrentStoreEpoch, tickedSlot, computeEpochAtSlot_one epochs, bind,
      Except.bind, pure, Except.pure]
  have tickedJustified :
      ticked.justifiedCheckpoint = ⟨getCurrentEpoch anchorState, parentRoot⟩ := by
    rw [tickedDef, ← justified]
  have tickedFinalized :
      ticked.finalizedCheckpoint = ⟨getCurrentEpoch anchorState, parentRoot⟩ := by
    rw [tickedDef, ← finalized]
  have upToDate : UpToDate config .acceptAll sources start ∅ ticked := by
    refine ⟨by rw [tickedTime, round], fun after handles => ?_⟩
    cases handles with
    | tick _ _ ticks =>
      rw [show start.toUInt64 = ticked.timeMs from tickedTime.symm,
        onTick_timeMs tickedSlot] at ticks
      exact (Except.ok.inj ticks).symm
    | _ => simp_all
  -- The head of the ticked store is the anchor.
  have head : ticked.getHead config fork = .ok ⟨parentRoot, .pending⟩ :=
    getHead_anchor_of_epoch notGloas tickedBlocks tickedStates tickedJustified tickedFinalized
      tickedEpoch stateZero blockZero parent
  -- Under the rules of the fork of epoch zero, the head is a node of the anchor too.
  --
  -- From Gloas it is the empty node, since the store has verified no payload.
  have unverified : ticked.isPayloadVerified parentRoot = false := by
    obtain ⟨-, -, -, -, -, payloads, -⟩ := getForkchoiceStore_fields anchored
    simp [Store.isPayloadVerified, tickedDef, payloads]
  obtain ⟨status, headRules⟩ : ∃ status,
      ticked.getHead config (config.consensusForkAtEpoch 0) = .ok ⟨parentRoot, status⟩ := by
    by_cases gloas : .glamsterdam ≤ config.consensusForkAtEpoch 0
    · exact ⟨_, getHead_anchor_of_gloas gloas tickedBlocks tickedStates tickedJustified
        tickedFinalized tickedEpoch tickedSlot unverified stateZero blockZero parent⟩
    · exact ⟨_, getHead_anchor_of_epoch (Nat.lt_of_not_le gloas) tickedBlocks tickedStates
        tickedJustified tickedFinalized tickedEpoch stateZero blockZero parent⟩
  have anchorHeld : ticked.blocks[parentRoot]? = some ⟨fork, anchorBlock⟩ := by
    simp [tickedBlocks]
  -- The transition goes through slot one, whose state names the validator as proposer.
  obtain ⟨run, -⟩ := stateTransition_steps transition
  obtain ⟨headed, headedOk⟩ := processBlock_header_of_lt_gloas notGloas run.block.processedOk
  obtain ⟨-, -, proposerOk, -⟩ := processBlockHeader_checks headedOk
  have slotsOk := run.advancedOk
  rw [slotOne] at slotsOk
  have names : IsProposer fork config .acceptAll ticked 1 v :=
    ⟨_, ⟨fork, anchorBlock⟩, anchorState, run.advanced, head, anchorHeld, by simp [blockZero],
      by simp [Store.blockState, tickedStates, pure, Except.pure],
      lookaheadState_eq_ok_iff.mpr (.inl ⟨by simp [stateZero], slotsOk⟩), proposerOk⟩
  -- The store holds only the anchor, so the block is new, and the handler accepts it.
  have notHeld : ticked.blocks.contains root = false := by
    simp [tickedBlocks, Ne.symm fresh]
  have anchorAncestor :
      ticked.getAncestor fork ⟨parentRoot, .pending⟩ 0 = .ok ⟨parentRoot, .pending⟩ :=
    Store.getAncestor_of_le anchorHeld (by simp [blockZero])
  have dependent : computeShufflingDependentSlot preset 0 = .ok 0 := by
    simp [computeShufflingDependentSlot, computeShufflingLookaheadStartSlot,
      computeStartSlotAtEpoch, Uint64.mulChecked, Uint64.saturatingSub, bind, Except.bind, pure,
      Except.pure]
  -- The block is in the first epoch, after the anchor's slot, so it crosses no upgrade.
  have across : stateTransitionAcross config .acceptAll sources.engine ⟨fork, anchorState⟩
      signed = .ok post := by
    have epochsNat : 1 < preset.SLOTS_PER_EPOCH.toNat := UInt64.lt_iff_toNat_lt.mp epochs
    rw [stateTransitionAcross_of_next_slot consensus
      (by simp [slotOne, stateZero]) (by simp [slotOne, Nat.mod_eq_of_lt epochsNat])]
    exact transition
  -- Before Fulu, the handler allows every attester slashing.
  have allowed : attesterSlashingsAllowed config signed.message = true := by
    have notFulu : ¬ .fusaka ≤ fork := fun fulu => notBellatrix (Nat.le_trans (by decide) fulu)
    simp [attesterSlashingsAllowed, notFulu]
  -- The block passes its checks, on the anchor state.
  have valid : ticked.validateOnBlock config .acceptAll sources signed root = .ok post := by
    simp [Store.validateOnBlock, Store.forkedBlockState, tickedStates, across,
      ForkedBeaconState.get?_self, Store.validateParentPayload, allowed,
      notGloas', tickedSlot, slotOne, tickedFinalized, epochZero, computeStartSlotAtEpoch,
      Uint64.mulChecked, Store.getCheckpointBlock, anchorAncestor, validateDataAvailability,
      notDeneb, ← parentRootDef, bind, Except.bind, pure, Except.pure,
      Except.mapError]
    -- The merge check runs only at Bellatrix.
    intro same
    subst same
    exact absurd (by decide) notBellatrix
  have postSlot : post.slot = 1 := slotOne ▸ (stateTransition_slot transition).2
  -- The state after the block is in epoch zero, where justification changes nothing.
  have justifiedPost : processJustificationAndFinalization config post = .ok post := by
    have low : getCurrentEpoch post ≤ GENESIS_EPOCH + 1 := by
      simp [getCurrentEpoch, postSlot, computeEpochAtSlot_one epochs, GENESIS_EPOCH]
    unfold processJustificationAndFinalization processJustificationAndFinalizationAltair
    split <;> simp [pure, Except.pure]
  have accepted : ∃ after, ticked.onBlock config .acceptAll sources signed = .ok after := by
    -- With the block, the walk from either node down to slot zero ends at the anchor.
    have anchorFound : ∀ blocks : Std.TreeMap Root (ForkedBeaconBlock preset),
        blocks = ticked.blocks.insert root ⟨fork, signed.message⟩ →
        blocks[signed.message.parentRoot]? = some ⟨fork, anchorBlock⟩ := by
      rintro _ rfl
      rw [← parentRootDef, Std.TreeMap.getElem?_insert]
      split
      · exact absurd (Std.LawfulEqCmp.eq_of_compare ‹_›) fresh
      · exact anchorHeld
    have anchorWalk : ∀ added : Store preset,
        added.blocks = ticked.blocks.insert root ⟨fork, signed.message⟩ →
        added.getAncestor fork ⟨parentRoot, .pending⟩ 0 = .ok ⟨parentRoot, .pending⟩ :=
      fun _ added => Store.getAncestor_of_le (anchorFound _ added) (by simp [blockZero])
    have blockWalk : ∀ added : Store preset,
        added.blocks = ticked.blocks.insert root ⟨fork, signed.message⟩ →
        added.getAncestor fork ⟨root, .pending⟩ 0 = .ok ⟨parentRoot, .pending⟩ := by
      intro added addedBlocks
      have found : added.blocks[root]? = some ⟨fork, signed.message⟩ := by
        simp [addedBlocks]
      rw [Store.getAncestor_step found (by simp [slotOne]) (anchorFound _ addedBlocks)
        (by simp [blockZero, slotOne]), Store.getAncestor_of_le (anchorFound _ addedBlocks)
          (by simp [blockZero])]
      simp [Store.parentPayloadStatus, notGloas', parentRootDef]
    have notMem : root ∉ ticked.blocks := by
      intro mem
      rw [Std.TreeMap.mem_iff_contains.mp mem] at notHeld
      cases notHeld
    simp only [Store.onBlock, rooted]
    unfold Store.addBlock
    simp [valid, headRules, Store.recordBlockPtcVotes, notGloas', Store.recordBlockTimeliness,
      Store.block, Store.getTimeIntoSlotMs, Store.getCurrentSlot, tickedGenesis, tickedTime,
      slotted, startOk, dueOk, Store.updateProposerBoostRoot, Store.getCurrentStoreEpoch,
      computeEpochAtSlot_one epochs, Store.getShufflingDependentRoot, dependent,
      anchorWalk, blockWalk, notMem, Store.computePulledUpTip, Store.blockState,
      ForkedBeaconBlock.slot_mk, bind, Except.bind, pure, Except.pure, Except.mapError]
    -- Whether or not the block takes the boost, the store then has a pulled-up tip.
    have slotted' : computeSlotAtTimeMs config store.genesisTimeMs (UInt64.ofNat start) = .ok 1 :=
      slotted
    split_ifs <;>
    · simp [justifiedPost, slotted', computeEpochAtSlot_one epochs, slotOne]
  have silent : statements config .acceptAll anchorState anchorBlock (.block signed) = ∅ := by
    simp [statements, noAttestations, noSlashings]
  have slotNat : start ≠ store.timeMs.toNat := by
    omega
  obtain ⟨taken, takenOk⟩ := accepted
  have takenClock := Store.onBlock_sameClock takenOk
  have takenBlocks : taken.blocks = ticked.blocks.insert root ⟨fork, signed.message⟩ :=
    (Store.onBlock_insert rooted (by simp [notHeld]) takenOk).1
  have takenHas : taken.blocks[root]? = some ⟨fork, signed.message⟩ := by
    simp [takenBlocks]
  have takenSlot : taken.getCurrentSlot config = .ok 1 :=
    takenClock.getCurrentSlot.trans tickedSlot
  -- Later in slot one, the validator ticks again, which only sets the clock of its store.
  have roundL : L.toUInt64.toNat = L := by
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt fitsL
  have small : (L - start).toUInt64.toNat = L - start := by
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have slottedL : computeSlotAtTimeMs config store.genesisTimeMs L.toUInt64 = .ok 1 :=
    computeSlotAtTimeMs_inside (due := (L - start).toUInt64) startOk
      (by rw [roundL, round, small]; omega)
      (UInt64.lt_iff_toNat_lt.mpr (by rw [small]; omega))
  obtain ⟨caught, caughtDef⟩ : ∃ caught : Store preset,
      caught = { taken with timeMs := L.toUInt64 } :=
    ⟨_, rfl⟩
  have caughtOk : taken.onTick config L.toUInt64 = .ok caught :=
    caughtDef ▸ onTick_sameSlot takenSlot (by rw [takenClock.2, tickedGenesis]; exact slottedL)
  have caughtSlot : caught.getCurrentSlot config = .ok 1 := by
    rw [caughtDef]
    simp [Store.getCurrentSlot, takenClock.2, tickedGenesis, slottedL, Except.mapError]
  have caughtHas : caught.blocks[root]? = some ⟨fork, signed.message⟩ := by
    rw [caughtDef]
    exact takenHas
  have caughtContains : caught.blocks.contains root :=
    Std.TreeMap.contains_eq_isSome_getElem?.trans (by simp [caughtHas])
  have caughtTime : caught.timeMs.toNat = L := by
    rw [caughtDef]
    exact roundL
  have tickedDependent : ticked.getShufflingDependentRoot fork parentRoot
      (computeEpochAtSlot preset 1) = .ok parentRoot := by
    simp [Store.getShufflingDependentRoot, computeEpochAtSlot_one epochs, dependent,
      anchorAncestor, Except.mapError, bind, Except.bind, pure, Except.pure]
  -- The execution ticks, proposes, takes the block, ticks at `L`, then lets time go on.
  let e : Execution (honestForkChoice config .acceptAll sources anchorState anchorBlock
      assignment store.genesisTimeMs) {v} :=
    { startTime := store.timeMs.toNat
      start := fun _ => store
      events := takeEvents start L v ticked taken caught (.block signed)
      allowed := fun n => by
        match n with
        | 0 =>
          show store.timeMs.toNat ≤ start
          omega
        | 1 =>
          refine ⟨rfl, ?_⟩
          show Handles config .acceptAll sources start ∅ store ticked
          exact .tick (by omega) fits onTicked
        | 2 =>
          -- The block carries no statement, so the proposer may send it.
          refine ⟨fun x mem => ?_, fun _ x mem => ?_⟩ <;>
          · change x ∈ statements config .acceptAll anchorState anchorBlock (.block signed) at mem
            rw [silent] at mem
            exact absurd mem (Set.notMem_empty x)
        | 3 =>
          rw [worldAt_take_three]
          refine ⟨rfl, ?_⟩
          show Handles config .acceptAll sources start _ _ taken
          simp only [Function.update_self]
          exact .block (Set.mem_singleton _) takenOk
        | 4 =>
          rw [worldAt_take_four]
          show start ≤ L
          omega
        | 5 =>
          rw [worldAt_take_five]
          refine ⟨rfl, ?_⟩
          show Handles config .acceptAll sources L _ _ caught
          simp only [Function.update_self]
          exact .tick (by rw [takenClock.1, tickedTime, round]; exact early) fitsL caughtOk
        | n + 6 =>
          rw [worldAt_take]
          show L + n ≤ L + n + 1
          omega }
  have worldOne : e.world 1 = ⟨start, ∅, fun _ => ∅, fun _ => store⟩ := rfl
  have worldTwo :
      e.world 2 = ⟨start, ∅, fun _ => ∅, Function.update (fun _ => store) v ticked⟩ :=
    worldAt_take_two
  have later : ∀ n, e.world (n + 6) = ⟨L + n, {.block signed},
      Function.update (fun _ => ∅) v {.block signed},
      Function.update (fun _ => store) v caught⟩ :=
    worldAt_take
  have stateTwo : (e.world 2).state v = ticked := by
    rw [worldTwo]
    simp
  have worldThree : e.world 3 = ⟨start, {.block signed},
      Function.update (fun _ => ∅) v {.block signed}, Function.update (fun _ => store) v ticked⟩ :=
    worldAt_take_three
  have worldFour : e.world 4 = ⟨start, {.block signed},
      Function.update (fun _ => ∅) v {.block signed}, Function.update (fun _ => store) v taken⟩ :=
    worldAt_take_four
  have worldFive : e.world 5 = ⟨L, {.block signed},
      Function.update (fun _ => ∅) v {.block signed}, Function.update (fun _ => store) v taken⟩ :=
    worldAt_take_five
  have stateThree : (e.world 3).state v = ticked := by
    rw [worldThree]
    simp
  have stateFour : (e.world 4).state v = taken := by
    rw [worldFour]
    simp
  have stateFive : (e.world 5).state v = taken := by
    rw [worldFive]
    simp
  have worldSix : e.world 6 = ⟨L, {.block signed}, Function.update (fun _ => ∅) v {.block signed},
      Function.update (fun _ => store) v caught⟩ :=
    later 0
  have stateSix : (e.world 6).state v = caught := by
    rw [worldSix]
    simp
  have upToDateTwo :
      UpToDate config .acceptAll sources start ((e.world 2).view v) ((e.world 2).state v) := by
    rw [stateTwo, worldTwo]
    exact upToDate
  have proposal : ProposalAt e v 1 start 2 signed :=
    { sends := rfl
      atTime := by rw [worldTwo]
      atStart := ⟨start.toUInt64, startOk, round.symm⟩
      inSlot := slotOne
      proposer := rfl
      genesis := by rw [stateTwo, tickedGenesis]
      upToDate := upToDateTwo
      names := stateTwo ▸ names
      onHead := stateTwo ▸ ⟨_, ⟨fork, anchorBlock⟩, head, rfl, anchorHeld,
        by simp [Store.parentPayloadStatus, notGloas']⟩
      fresh := fun other hashed => by
        rw [rooted, Except.ok.injEq] at hashed
        rw [stateTwo, ← hashed]
        exact notHeld
      accepted := stateTwo ▸ ⟨taken, takenOk⟩ }
  -- The only send is the block, at the third event.
  have only : ∀ k u (x : SignedBeaconBlock preset fork),
      e.events k = .send u (Message.block x) →
      k = 2 ∧ u = v ∧ x = signed := by
    intro k u x sent
    change takeEvents start L v ticked taken caught (Message.block signed) k = _ at sent
    match k with
    | 0 | 1 | 3 | 4 | 5 => simp [takeEvents] at sent
    | 2 =>
      simp only [takeEvents, Event.send.injEq, Message.block.injEq] at sent
      exact ⟨rfl, sent.1.symm, sent.2.symm⟩
    | n + 6 => simp [takeEvents] at sent
  have duty : Proposes 1 2 e := by
    refine ⟨?_, fun u _ n m x y sent sent' _ => ?_, fun u _ n x sent => ?_⟩
    · intro u honest slot startTime first last startTimeOk _
      rw [Set.mem_singleton_iff] at honest
      subst honest
      have one : slot = 1 := by
        have low := UInt64.le_iff_toNat_le.mp first
        have high := UInt64.lt_iff_toNat_lt.mp last
        exact UInt64.toNat_inj.mp (by simp at low high ⊢; omega)
      subst one
      rw [startOk, Except.ok.injEq] at startTimeOk
      subst startTimeOk
      rw [round]
      refine ⟨2, by rw [worldTwo], by rw [stateTwo, tickedGenesis], upToDateTwo, ?_,
        fun _ => ⟨signed, proposal⟩⟩
      -- Before the tick, the clock of the store is at genesis, not at the start of slot one.
      intro k lt atStart upToDate'
      match k, lt with
      | 0, _ => exact slotNat atStart.symm
      | 1, _ =>
        rw [worldOne] at upToDate'
        exact slotNat upToDate'.1.symm
    · obtain ⟨-, -, rfl⟩ := only n u x sent
      obtain ⟨-, -, rfl⟩ := only m u y sent'
      rfl
    · obtain ⟨rfl, rfl, rfl⟩ := only n u x sent
      exact ⟨1, start, proposal⟩
  -- The store holds the anchor block at slot zero and the block, so no other block of slot one.
  have unique : ∀ other block, caught.blocks[other]? = some block → block.slot = 1 →
      other = root := by
    intro other block found slot
    rw [caughtDef] at found
    change taken.blocks[other]? = some block at found
    rw [takenBlocks, tickedBlocks, Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_insert]
      at found
    split at found
    · exact (Std.LawfulEqCmp.eq_of_compare ‹_›).symm
    · split at found
      · cases found
        simp [blockZero] at slot
      · simp at found
  -- Before the store holds the block, its head is the parent, whose walk ends there at once.
  have shared : ∀ m ≤ 6, ((e.world m).state v).blocks[root]? = none →
      (∃ parent, ((e.world m).state v).blocks[parentRoot]? = some parent) →
      ((e.world m).state v).getCurrentSlot config = .ok 1 →
      ∃ head dependent, ((e.world m).state v).getHead config
          (config.consensusForkAtEpoch (computeEpochAtSlot preset 1)) = .ok head ∧
        ((e.world m).state v).getShufflingDependentRoot fork head.root
          (computeEpochAtSlot preset 1) = .ok dependent ∧
        ((e.world m).state v).getShufflingDependentRoot fork parentRoot
          (computeEpochAtSlot preset 1) = .ok dependent := by
    intro m le none _ current
    match m, le with
    | 0, _ | 1, _ =>
      -- Before the tick, the store is in slot zero.
      change store.getCurrentSlot config = _ at current
      rw [startSlot] at current
      cases current
    | 2, _ | 3, _ =>
      first | rw [stateTwo] | rw [stateThree]
      exact ⟨_, _, by rw [computeEpochAtSlot_one epochs]; exact headRules, tickedDependent,
        tickedDependent⟩
    | 4, _ | 5, _ | 6, _ =>
      first
        | (rw [stateFour] at none; rw [takenHas] at none; cases none)
        | (rw [stateFive] at none; rw [takenHas] at none; cases none)
        | (rw [stateSix] at none; rw [caughtHas] at none; cases none)
  -- With nothing finalized after epoch zero, the block keeps the anchor as the finalized block.
  have finalizedHeld : anchorState.finalizedCheckpoint.epoch = 0 →
      ∃ finalizedBlock, caught.blocks[caught.finalizedCheckpoint.root]? = some finalizedBlock := by
    intro finalizedZero
    have kept := onBlock_finalized_of_zero rooted (by simp [notHeld]) valid
      (by simp [tickedFinalized, epochZero])
      ((stateTransition_finalized_slotOne stateZero slotOne epochs transition).symm ▸ finalizedZero)
      justifiedPost takenOk
    refine ⟨⟨fork, anchorBlock⟩, ?_⟩
    -- The tick keeps the blocks and the checkpoints, and the anchor is not the new block.
    rw [caughtDef]
    change taken.blocks[taken.finalizedCheckpoint.root]? = _
    rw [kept, tickedFinalized, takenBlocks, Std.TreeMap.getElem?_insert]
    split
    · exact absurd (Std.LawfulEqCmp.eq_of_compare ‹_›) fresh
    · exact anchorHeld
  refine ⟨e, rfl, rfl, rfl, stateTwo ▸ names, proposal, duty, ⟨positive, fun T => ⟨T + 6, ?_⟩, ?_⟩,
    fun n => e.reachable (fun u _ => .anchor anchored) n v rfl, by rw [worldSix], ?_,
    stateSix ▸ ⟨caught, Store.onBlock_known rooted caughtContains⟩, stateSix ▸ unique,
    fun finalizedZero => stateSix ▸ finalizedHeld finalizedZero, shared⟩
  · rw [later]
    show T ≤ L + T
    omega
  · intro n k le w honest u receiver m member _
    rw [Set.mem_singleton_iff] at honest receiver
    subst honest receiver
    exact e.monotone_view _ le member
  · rw [stateSix, show (e.world 6).view v = {.block signed} by rw [worldSix]; simp, ← caughtTime]
    exact upToDate_known caughtSlot rooted caughtContains noAttestations noSlashings

/-- Honest validators that propose have an execution, where a store names its validator. -/
theorem exists_proposes_execution {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset}
    {sources : BlockSources preset fork} (assignment : Assignment preset)
    -- The store starts from an anchor.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok store)
    -- The state of the anchor sits at slot zero.
    (stateZero : anchorState.slot = 0)
    -- The block of the anchor sits at slot zero.
    (blockZero : anchorBlock.slot = 0)
    -- The fork is before Bellatrix.
    (before : fork < .bellatrix)
    -- The fork is a consensus fork, not one of the execution layer alone.
    --
    -- The handler rejects a block of another fork, which the transition alone would not.
    (consensus : fork.consensus = fork)
    {signed : SignedBeaconBlock preset fork}
    -- The block is at slot one.
    (slotOne : signed.message.slot = 1)
    -- Its parent is the anchor block.
    (onAnchor : SszType.hashTreeRoot anchorBlock = .ok signed.message.parentRoot)
    -- The anchor block does not name its own root as its parent.
    (parent : anchorBlock.parentRoot ≠ signed.message.parentRoot) {root : Root}
    -- The root of the block is not that of the anchor block.
    (rooted : SszType.hashTreeRoot signed.message = .ok root)
    (fresh : root ≠ signed.message.parentRoot) {post : BeaconState preset fork}
    -- The state transition accepts the block on the anchor state, with its state root.
    (transition :
      -- The facts on roots and on this transition are assumed, being too large for the kernel.
      stateTransition config .acceptAll sources.engine anchorState signed = .ok post)
    -- The block carries no vote.
    (noAttestations : signed.message.body.attestations.data = #[])
    (noSlashings : signed.message.body.attesterSlashings.data = #[])
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- Slot one does not start an epoch.
    (epochs : 1 < preset.SLOTS_PER_EPOCH)
    -- The start of slot one fits in 64 bits.
    (fits : store.genesisTimeMs.toNat + config.SLOT_DURATION_MS.toNat < 2 ^ 64) {due : UInt64}
    -- The attestation deadline is `due` into the slot.
    (dueOk : getAttestationDueMs config fork = .ok due) {Δ : ℕ}
    -- The delay `Δ` is positive.
    (positive : 0 < Δ) :
    -- Signature checks accept every signature, as the consensus test vectors with placeholders do.
    ∃ e : Execution (honestForkChoice config .acceptAll sources anchorState anchorBlock
        assignment store.genesisTimeMs) {signed.message.proposerIndex},
      -- The execution starts at the time of the anchor.
      e.startTime = store.timeMs.toNat ∧
      -- Every store starts as the anchor store.
      e.start = (fun _ => store) ∧
      -- The proposer sends the block at the start of slot one.
      e.events 2 = .send signed.message.proposerIndex (.block signed) ∧
      -- Its store then names it as the proposer of slot one.
      IsProposer fork config .acceptAll ((e.world 2).state signed.message.proposerIndex) 1
        signed.message.proposerIndex ∧
      -- That send is its proposal of slot one, at the start of the slot.
      ProposalAt e signed.message.proposerIndex 1
        (store.genesisTimeMs.toNat + config.SLOT_DURATION_MS.toNat) 2 signed ∧
      -- The validator does its duty to propose in slot one.
      Proposes 1 2 e ∧
      -- The execution is synchronous for every positive delay.
      e.Synchronous Δ ∧
      -- The store of the validator stays reachable from the anchor.
      ∀ n, Store.ReachableAt config anchorState anchorBlock
        ((e.world n).state signed.message.proposerIndex) := by
  obtain ⟨e, startTime, start, sends, names, proposal, duty, sync, reachable, -⟩ :=
    exists_takes_execution assignment anchored stateZero blockZero before consensus
      slotOne onAnchor parent rooted fresh transition noAttestations noSlashings slots epochs
          dueOk positive le_rfl
      (by have := UInt64.lt_iff_toNat_lt.mp slots; simp at this; omega) fits
  exact ⟨e, startTime, start, sends, names, proposal, duty, sync, reachable⟩

/-- An honest proposer that takes its own block has an execution where it is up to date in time.

The witness covers the hypotheses on the receiver of a timely honest block, with one validator.

It takes the hypotheses of the witness of a proposal, with a deadline that fits in 64 bits.

The delay is shorter than the deadline, which falls inside the slot. -/
theorem exists_synchronous_receiver_execution {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset}
    {sources : BlockSources preset fork} (assignment : Assignment preset)
    -- The store starts from an anchor.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok store)
    -- The state of the anchor sits at slot zero.
    (stateZero : anchorState.slot = 0)
    -- The block of the anchor sits at slot zero.
    (blockZero : anchorBlock.slot = 0)
    -- The anchor state has finalized nothing after epoch zero.
    (finalizedZero : anchorState.finalizedCheckpoint.epoch = 0)
    -- The fork is before Bellatrix.
    (before : fork < .bellatrix)
    -- The fork is a consensus fork, not one of the execution layer alone.
    --
    -- The handler rejects a block of another fork, which the transition alone would not.
    (consensus : fork.consensus = fork)
    {signed : SignedBeaconBlock preset fork}
    -- The block is at slot one.
    (slotOne : signed.message.slot = 1)
    -- Its parent is the anchor block.
    (onAnchor : SszType.hashTreeRoot anchorBlock = .ok signed.message.parentRoot)
    -- The anchor block does not name its own root as its parent.
    (parent : anchorBlock.parentRoot ≠ signed.message.parentRoot) {root : Root}
    -- The block has the root `root`.
    (rooted : SszType.hashTreeRoot signed.message = .ok root)
    -- That root is not the root of the anchor block.
    (fresh : root ≠ signed.message.parentRoot) {post : BeaconState preset fork}
    -- The state transition accepts the block on the anchor state, with its state root.
    (transition : stateTransition config .acceptAll sources.engine anchorState signed = .ok post)
    -- The block carries no vote.
    (noAttestations : signed.message.body.attestations.data = #[])
    -- The block carries no attester slashing.
    (noSlashings : signed.message.body.attesterSlashings.data = #[])
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- Slot one does not start an epoch.
    (epochs : 1 < preset.SLOTS_PER_EPOCH)
    -- The attestation deadline is `due` into the slot.
    {due : UInt64} (dueOk : getAttestationDueMs config fork = .ok due)
    -- The deadline of slot one fits in 64 bits.
    (fits : store.genesisTimeMs.toNat + config.SLOT_DURATION_MS.toNat + due.toNat < 2 ^ 64)
    -- The delay `Δ` is positive.
    {Δ : ℕ} (positive : 0 < Δ)
    -- The delay is shorter than the deadline.
    (fast : Δ < due.toNat)
    -- The deadline falls inside the slot.
    (inSlot : due < config.SLOT_DURATION_MS) :
    -- An execution whose only validator is the proposer, as a receiver of a timely honest block.
    ∃ e : Execution (honestForkChoice config .acceptAll sources anchorState anchorBlock
        assignment store.genesisTimeMs) {signed.message.proposerIndex},
      -- It starts from the anchor's store, and it is synchronous with delay `Δ`.
      e.start = (fun _ => store) ∧ e.Synchronous Δ ∧
      -- The send at the third event is the proposal of slot one, at the start of the slot.
      ProposalAt e signed.message.proposerIndex 1
        (store.genesisTimeMs.toNat + config.SLOT_DURATION_MS.toNat) 2 signed ∧
      -- An event `k₀` comes at least the delay after the start of slot one.
      ∃ k₀, store.genesisTimeMs.toNat + config.SLOT_DURATION_MS.toNat + Δ ≤ (e.world k₀).time ∧
        -- It comes before the deadline of slot one.
        (e.world k₀).time < store.genesisTimeMs.toNat + config.SLOT_DURATION_MS.toNat + due.toNat ∧
        -- The store is up to date there.
        UpToDate config .acceptAll sources (e.world k₀).time
          ((e.world k₀).view signed.message.proposerIndex)
          ((e.world k₀).state signed.message.proposerIndex) ∧
        -- The store holds its finalized block there.
        (∃ finalizedBlock, ((e.world k₀).state signed.message.proposerIndex).blocks[
          ((e.world k₀).state signed.message.proposerIndex).finalizedCheckpoint.root]? =
            some finalizedBlock) ∧
        -- Up to then, a block held `Δ` before, which passes its checks, passes the handler.
        BlocksAdmitted e 0 Δ (e.world k₀).time ∧
        -- The block handler accepts the block there.
        (∃ after, ((e.world k₀).state signed.message.proposerIndex).onBlock config .acceptAll
          sources signed = .ok after) ∧
        -- The store holds no other block of slot one there.
        (∀ other block, ((e.world k₀).state signed.message.proposerIndex).blocks[other]? =
          some block → block.slot = 1 → other = root) ∧
        -- The anchor block is at or before the dependent slot of the epoch of slot one.
        (∀ dependentSlot, computeShufflingDependentSlot preset (computeEpochAtSlot preset 1) =
          .ok dependentSlot → anchorBlock.slot ≤ dependentSlot) ∧
        -- At an event up to `k₀`, the store does not hold the block yet.
        ∀ m ≤ k₀, ((e.world m).state signed.message.proposerIndex).blocks[root]? = none →
          -- The store holds the parent there.
          (∃ parent, ((e.world m).state signed.message.proposerIndex).blocks[
            signed.message.parentRoot]? = some parent) →
          -- Its current slot is slot one.
          ((e.world m).state signed.message.proposerIndex).getCurrentSlot config = .ok 1 →
          ∃ head dependent,
            ((e.world m).state signed.message.proposerIndex).getHead config
              (config.consensusForkAtEpoch (computeEpochAtSlot preset 1)) = .ok head ∧
            ((e.world m).state signed.message.proposerIndex).getShufflingDependentRoot fork
              head.root (computeEpochAtSlot preset 1) = .ok dependent ∧
            ((e.world m).state signed.message.proposerIndex).getShufflingDependentRoot fork
              signed.message.parentRoot (computeEpochAtSlot preset 1) = .ok dependent := by
  have short : Δ < config.SLOT_DURATION_MS.toNat :=
    Nat.lt_trans fast (UInt64.lt_iff_toNat_lt.mp inSlot)
  obtain ⟨e, -, start, -, -, proposal, -, sync, -, time, upToDate, accepted, unique, held,
      shared⟩ :=
    exists_takes_execution (L := store.genesisTimeMs.toNat + config.SLOT_DURATION_MS.toNat + Δ)
      assignment anchored stateZero blockZero before consensus slotOne onAnchor
      parent rooted fresh transition noAttestations noSlashings slots epochs dueOk positive
          (by omega) (by omega)
      (by omega)
  -- The sixth event fits the times; with one validator, a held block stays held, so it passes.
  exact ⟨e, start, sync, proposal, 6, by omega, by omega, time ▸ upToDate, held finalizedZero,
    blocksAdmitted_of_singleton e positive _, accepted, unique, fun _ _ => by simp [blockZero],
    shared⟩

end Models.Network

end EthLib.Consensus
