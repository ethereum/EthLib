module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalReads
import EthLib.Consensus.Proofs.ForkChoice.BlockAgreement
import EthLib.Consensus.Proofs.ForkChoice.CheckpointBlocks
import EthLib.Consensus.Proofs.ForkChoice.SharedAncestry

/-!
# Proofs: honest nodes agree on justified and finalized checkpoints after one delay

After one quiet network delay under partial synchrony, two honest nodes agree on both checkpoints.
-/

@[expose] public section

namespace EthLib.Consensus

section

open EthLib EthLib.Base EthLib.Base.Uint64 EthLib.Consensus EthLib.Serialization.Ssz

variable {preset : Preset} {fork : Fork}

namespace CheckpointAgreementHelper

open EthLib.Consensus.Store

variable {config : Config} {store : Store preset fork}

private theorem updateCheckpoints_unrealizedFinalizedCheckpoint (justified finalized : Checkpoint) :
    (store.updateCheckpoints justified finalized).unrealizedFinalizedCheckpoint =
      store.unrealizedFinalizedCheckpoint := by
  rw [updateCheckpoints_eq]

private theorem finalized_le_updateCheckpoints (justified finalized : Checkpoint) :
    finalized.epoch ≤ (store.updateCheckpoints justified finalized).finalizedCheckpoint.epoch := by
  simp only [updateCheckpoints_eq, UInt64.le_iff_toNat_le, Checkpoint.toNat_epoch_ite]
  omega

/-- A tick within a slot keeps the unrealized justified checkpoint and may adopt it. -/
private theorem onTickPerSlot_realizes {s t : Store preset fork} {time : UInt64} {old new : Slot}
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The store `s` is at slot `old`.
    (oldOk : s.getCurrentSlot config = .ok old)
    -- The store `t` is at slot `new`.
    (newOk : t.getCurrentSlot config = .ok new)
    -- The tick within a slot takes `s` to `t`.
    (tick : s.onTickPerSlot config time = .ok t) :
    -- The unrealized justified checkpoint stays.
    t.unrealizedFinalizedCheckpoint = s.unrealizedFinalizedCheckpoint ∧
      -- Either the justified checkpoint stays.
      (t.finalizedCheckpoint = s.finalizedCheckpoint ∨
        -- Or it becomes the unrealized one.
        t.finalizedCheckpoint = s.unrealizedFinalizedCheckpoint ∧
          -- Then `new` is in a later epoch than `old`.
          computeEpochAtSlot preset old < computeEpochAtSlot preset new) ∧
      -- Suppose `new` is at most one slot after `old`.
      (new.toNat ≤ old.toNat + 1 →
        -- Suppose too that `new` is in a later epoch than `old`.
        computeEpochAtSlot preset old < computeEpochAtSlot preset new →
        -- Then the justified epoch after is at least the unrealized justified epoch before.
        s.unrealizedFinalizedCheckpoint.epoch ≤ t.finalizedCheckpoint.epoch) := by
  have clock : ({s with timeMs := time} : Store preset fork).getCurrentSlot config = .ok new := by
    simpa only [Store.getCurrentSlot, (Store.onTickPerSlot_frame tick).1,
      (Store.onTickPerSlot_frame tick).2.1] using newOk
  have boundary (step : new.toNat ≤ old.toNat + 1)
      (cross : computeEpochAtSlot preset old < computeEpochAtSlot preset new) :
      old < new ∧ computeSlotsSinceEpochStart preset new = .ok 0 := by
    have lt := UInt64.lt_iff_toNat_lt.mp cross
    simp only [computeEpochAtSlot, UInt64.toNat_div] at lt
    have low := (Nat.div_lt_iff_lt_mul positive).mp lt
    have high := Nat.div_mul_le_self new.toNat preset.SLOTS_PER_EPOCH.toNat
    have rounded := (computeStartSlotAtEpoch_ok_iff.mp
      (computeStartSlotAtEpoch_computeEpochAtSlot (preset := preset) new)).2
    have same : new / preset.SLOTS_PER_EPOCH * preset.SLOTS_PER_EPOCH = new := by
      apply UInt64.toNat_inj.mp
      rw [rounded, computeEpochAtSlot, UInt64.toNat_div]
      omega
    refine ⟨UInt64.lt_iff_toNat_lt.mpr (by omega), ?_⟩
    simp [computeSlotsSinceEpochStart, computeStartSlotAtEpoch_computeEpochAtSlot, same,
      bind, Except.bind, pure, Except.pure]
  unfold Store.onTickPerSlot at tick
  simp only [bind_ok_iff, oldOk, clock, Except.ok.injEq] at tick
  obtain ⟨_, rfl, _, rfl, offset, offsetOk, tick⟩ := tick
  split at tick
  · rename_i realize
    obtain ⟨lt, rfl⟩ := realize
    have cross := epoch_lt_of_offset_zero lt (mapError_ok_iff.mp offsetOk)
    split at tick <;>
    · cases Except.ok.inj tick
      exact ⟨updateCheckpoints_unrealizedFinalizedCheckpoint _ _,
        (updateCheckpoints_finalizedCheckpoint _ _ _).imp id fun eq => ⟨eq, cross⟩,
        fun _ _ => finalized_le_updateCheckpoints _ _⟩
  · rename_i kept
    split at tick <;>
    · cases Except.ok.inj tick
      refine ⟨rfl, .inl rfl, fun step cross => ?_⟩
      obtain ⟨lt, zero⟩ := boundary step cross
      rw [zero] at offsetOk
      have eq : offset = 0 := by simpa [Except.mapError] using offsetOk.symm
      exact (kept ⟨lt, eq⟩).elim

/-- A forward tick keeps the unrealized justified checkpoint, and adopts it across an epoch. -/
private theorem onTick_finalizedCheckpoint_of_unrealized {s t : Store preset fork} {time : UInt64}
    {old : Slot}
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The store `s` is at slot `old`.
    (oldOk : s.getCurrentSlot config = .ok old)
    -- The time of the tick is at or after the time of `s`.
    (forward : s.timeMs ≤ time)
    -- The tick takes `s` to `t`.
    (tick : s.onTick config time = .ok t) :
    -- The store `t` is at a slot `current`, at or after `old`.
    ∃ current, t.getCurrentSlot config = .ok current ∧ old ≤ current ∧
      -- The unrealized justified checkpoint stays.
      t.unrealizedFinalizedCheckpoint = s.unrealizedFinalizedCheckpoint ∧
      -- Either the justified checkpoint stays.
      (t.finalizedCheckpoint = s.finalizedCheckpoint ∨
        -- Or it becomes the unrealized one.
        t.finalizedCheckpoint = s.unrealizedFinalizedCheckpoint ∧
          -- Then `current` is in a later epoch than `old`.
          computeEpochAtSlot preset old < computeEpochAtSlot preset current) ∧
      -- Suppose `current` is in a later epoch than `old`.
      (computeEpochAtSlot preset old < computeEpochAtSlot preset current →
        -- Then the justified epoch after is at least the unrealized justified epoch before.
        s.unrealizedFinalizedCheckpoint.epoch ≤ t.finalizedCheckpoint.epoch) := by
  obtain ⟨current, currentOk, le, pending, justified, realized, -⟩ := onTick_slot_induction
    (fun u slot => u.unrealizedFinalizedCheckpoint = s.unrealizedFinalizedCheckpoint ∧
      (u.finalizedCheckpoint = s.finalizedCheckpoint ∨
        u.finalizedCheckpoint = s.unrealizedFinalizedCheckpoint ∧
          computeEpochAtSlot preset old < computeEpochAtSlot preset slot) ∧
      (computeEpochAtSlot preset old < computeEpochAtSlot preset slot →
        s.unrealizedFinalizedCheckpoint.epoch ≤ u.finalizedCheckpoint.epoch) ∧
      computeEpochAtSlot preset old ≤ computeEpochAtSlot preset slot)
    (fun {u v _ before after} beforeOk afterOk le next ⟨pending, justified, realized, oldLe⟩
        tick => by
      obtain ⟨same, step, stepRealized⟩ := onTickPerSlot_realizes positive beforeOk afterOk tick
      have afterLe : computeEpochAtSlot preset before ≤ computeEpochAtSlot preset after :=
        UInt64.le_iff_toNat_le.mpr (epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp le))
      refine ⟨same.trans pending, ?_, fun cross => ?_, UInt64.le_trans oldLe afterLe⟩
      · rcases step with eq | ⟨eq, cross⟩
        · rcases justified with eq' | ⟨eq', cross'⟩
          · exact .inl (eq.trans eq')
          · exact .inr ⟨eq.trans eq', UInt64.lt_of_lt_of_le cross' afterLe⟩
        · exact .inr ⟨eq.trans pending, UInt64.lt_of_le_of_lt oldLe cross⟩
      · by_cases first : computeEpochAtSlot preset old < computeEpochAtSlot preset before
        · exact UInt64.le_trans (realized first) (Store.onTickPerSlot_frame tick).2.2.1.2.epoch_le
        · rw [← pending]
          exact stepRealized next (UInt64.lt_of_le_of_lt (UInt64.not_lt.mp first) cross))
    oldOk forward
    ⟨rfl, .inl rfl, fun cross => (UInt64.lt_irrefl _ cross).elim, UInt64.le_refl _⟩ tick
  exact ⟨current, currentOk, le, pending, justified, realized⟩


/-- The pull-up of each held block is at most the unrealized justified checkpoint.

It is at most the justified checkpoint once the epoch is past that of the block. -/
private def Adoption (store : Store preset fork) (epoch : Epoch) :
    Prop :=
  ∀ (root : Root) (block : BeaconBlock preset fork) (state pulled : BeaconState preset fork),
    store.blocks[root]? = some block → store.blockStates[root]? = some state →
    processJustificationAndFinalization state = .ok pulled →
    pulled.finalizedCheckpoint.epoch ≤ store.unrealizedFinalizedCheckpoint.epoch ∧
      (computeEpochAtSlot preset block.slot < epoch →
        pulled.finalizedCheckpoint.epoch ≤ store.finalizedCheckpoint.epoch)

/-- Replacing the unrealized checkpoints lowers no unrealized justified epoch. -/
private theorem unrealized_bounds (s : Store preset fork) (j f : Checkpoint) :
    s.unrealizedFinalizedCheckpoint.epoch ≤
        (s.updateUnrealizedCheckpoints j f).unrealizedFinalizedCheckpoint.epoch ∧
      f.epoch ≤ (s.updateUnrealizedCheckpoints j f).unrealizedFinalizedCheckpoint.epoch := by
  simp only [Store.updateUnrealizedCheckpoints_eq, UInt64.le_iff_toNat_le,
    Checkpoint.toNat_epoch_ite]
  omega

/-- A block that the store adds runs the pull-up of its state, on a store with its checkpoints. -/
private theorem onBlock_pulledUp {before after : Store preset fork} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork}
    -- The store handles the signed block and becomes `after`.
    (added : before.onBlock config checks sources signed = .ok after) :
    -- A known block leaves the store as it was.
    after = before ∨ ∃ (blockRoot : Root) (state pulled : BeaconState preset fork)
        (base : Store preset fork) (epoch : Epoch),
      -- Otherwise the block has the root `blockRoot`.
      SszType.hashTreeRoot signed.message = .ok blockRoot ∧
      -- The store before held no block at that root.
      ¬ before.blocks.contains blockRoot ∧
      -- A new block enters the store at its root, with the state after it.
      after.blocks = before.blocks.insert blockRoot signed.message ∧
      after.blockStates = before.blockStates.insert blockRoot state ∧
      -- The store pulls up the state of the block, by justification and finalization.
      processJustificationAndFinalization state = .ok pulled ∧
      -- The store before the block is in the epoch `epoch`.
      before.getCurrentStoreEpoch config = .ok epoch ∧
      -- The store before the pull-up has the old justified checkpoint or the state's current one.
      (base.finalizedCheckpoint = before.finalizedCheckpoint ∨
        base.finalizedCheckpoint = state.finalizedCheckpoint) ∧
      -- Its finalized checkpoint is that of the store before the block or that of the state.
      (base.finalizedCheckpoint = before.finalizedCheckpoint ∨
        base.finalizedCheckpoint = state.finalizedCheckpoint) ∧
      -- Its unrealized justified checkpoint is that of the store before the block.
      base.unrealizedFinalizedCheckpoint = before.unrealizedFinalizedCheckpoint ∧
      -- Either the epoch of the block is before the store's epoch.
      ((computeEpochAtSlot preset signed.message.slot < epoch ∧
          -- Then the pull-up records the pulled-up checkpoints as unrealized, then as realized.
          after = (base.updateUnrealizedCheckpoints pulled.currentJustifiedCheckpoint
            pulled.finalizedCheckpoint).updateCheckpoints pulled.currentJustifiedCheckpoint
              pulled.finalizedCheckpoint) ∨
        -- Or the epoch of the block is not before the store's epoch.
        (¬ computeEpochAtSlot preset signed.message.slot < epoch ∧
          -- Then the pull-up records the pulled-up checkpoints as unrealized only.
          after = base.updateUnrealizedCheckpoints pulled.currentJustifiedCheckpoint
            pulled.finalizedCheckpoint)) := by
  rcases Store.onBlock_cases added with rfl | ⟨blockRoot, hashed, fresh, -, ⟨run⟩⟩
  · exact .inl rfl
  have boostSame := run.boosted_sameCheckpoints
  have added := run.pulledOk
  unfold Store.computePulledUpTip at added
  simp only [bind_ok_iff] at added
  obtain ⟨s, found, pulled, processed, block, blockOk, now, nowOk, added⟩ := added
  have found := Store.blockState_ok_iff.mp found
  rw [Store.updateCheckpoints_blockStates, run.boosted_blockStates] at found
  simp only [Std.TreeMap.getElem?_insert_self, Option.some.injEq] at found
  subst s
  have blockFound := Store.block_ok_iff.mp blockOk
  rw [Store.updateUnrealizedCheckpoints_blocks, Store.updateCheckpoints_blocks,
    run.boosted_blocks] at blockFound
  simp only [Std.TreeMap.getElem?_insert_self, Option.some.injEq] at blockFound
  subst block
  have boostedClock := run.boosted_sameClock
  have clock : before.getCurrentStoreEpoch config = .ok now := by
    simp only [Store.getCurrentStoreEpoch, Store.getCurrentSlot,
      Store.updateUnrealizedCheckpoints_timeMs, Store.updateUnrealizedCheckpoints_genesisTimeMs,
      Store.updateCheckpoints_timeMs, Store.updateCheckpoints_genesisTimeMs, boostedClock.1,
      boostedClock.2] at nowOk
    simpa [Store.getCurrentStoreEpoch, Store.getCurrentSlot] using nowOk
  have finalized : (run.boosted.updateCheckpoints run.state.currentJustifiedCheckpoint
      run.state.finalizedCheckpoint).finalizedCheckpoint = before.finalizedCheckpoint ∨
      (run.boosted.updateCheckpoints run.state.currentJustifiedCheckpoint
        run.state.finalizedCheckpoint).finalizedCheckpoint = run.state.finalizedCheckpoint :=
    (run.boosted.updateCheckpoints_finalizedCheckpoint _ _).imp_left (·.trans boostSame.finalized)
  refine .inr ⟨blockRoot, run.state, pulled,
    { run.boosted.updateCheckpoints run.state.currentJustifiedCheckpoint
        run.state.finalizedCheckpoint with
      unrealizedJustifications :=
        (run.boosted.updateCheckpoints run.state.currentJustifiedCheckpoint
          run.state.finalizedCheckpoint).unrealizedJustifications.insert blockRoot
            pulled.currentJustifiedCheckpoint }, now, hashed, fresh, run.blocks,
    run.blockStates, mapError_ok_iff.mp processed, clock, finalized, finalized, ?_, ?_⟩
  · show (run.boosted.updateCheckpoints _ _).unrealizedFinalizedCheckpoint = _
    rw [Store.updateCheckpoints_unrealizedFinalizedCheckpoint, boostSame.unrealizedFinalized]
  · split at added
    · exact .inl ⟨‹_›, (Except.ok.inj added).symm⟩
    · exact .inr ⟨‹_›, (Except.ok.inj added).symm⟩

/-- Importing a block lowers no pending finalized epoch. -/
private theorem onBlock_raised {before after : Store preset fork}
    {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    (added : before.onBlock config checks sources signed = .ok after) :
    before.unrealizedFinalizedCheckpoint.epoch ≤ after.unrealizedFinalizedCheckpoint.epoch := by
  rcases onBlock_pulledUp added with rfl | ⟨blockRoot, state, pulled, base, epoch, -, -, -,
      states, run, -, mid, -, baseU, moved⟩
  · exact UInt64.le_refl _
  have bounds := unrealized_bounds base pulled.currentJustifiedCheckpoint
    pulled.finalizedCheckpoint
  rw [baseU] at bounds
  rcases moved with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · rw [updateCheckpoints_unrealizedFinalizedCheckpoint]
    exact bounds.1
  · exact bounds.1

/-- Importing a block adopts its pull-up without losing those of the other blocks. -/
private theorem adoption_block {before after : Store preset fork} {epoch : Epoch}
    {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    (clock : before.getCurrentStoreEpoch config = .ok epoch)
    (old : Adoption before epoch)
    (added : before.onBlock config checks sources signed = .ok after) :
    Adoption after epoch := by
  have monotone := Store.onBlock_checkpointsAdvance added
  have raised := onBlock_raised added
  rcases onBlock_pulledUp added with rfl | ⟨blockRoot, state, pulled, base, now, -, -,
      blockFields, fields, run, nowOk, -, -, -, moved⟩
  · exact old
  cases Except.ok.inj (nowOk.symm.trans clock)
  have pending := unrealized_bounds base pulled.currentJustifiedCheckpoint
    pulled.finalizedCheckpoint
  have finish (pendingNew : pulled.finalizedCheckpoint.epoch ≤
        after.unrealizedFinalizedCheckpoint.epoch)
      (realized : computeEpochAtSlot preset signed.message.slot < epoch →
        pulled.finalizedCheckpoint.epoch ≤ after.finalizedCheckpoint.epoch) :
      Adoption after epoch := by
    intro r b s p known held runAt
    rw [fields, Std.TreeMap.getElem?_insert] at held
    rw [blockFields, Std.TreeMap.getElem?_insert] at known
    split at held
    · rename_i eq
      simp only [eq, ↓reduceIte] at known
      cases held
      cases known
      cases Except.ok.inj (run.symm.trans runAt)
      exact ⟨pendingNew, realized⟩
    · rename_i ne
      simp only [ne, ↓reduceIte] at known
      obtain ⟨a, b⟩ := old r b s p known held runAt
      exact ⟨UInt64.le_trans a raised,
        fun earlier => UInt64.le_trans (b earlier) monotone.2.epoch_le⟩
  rcases moved with ⟨-, rfl⟩ | ⟨notEarlier, rfl⟩
  · apply finish
    · rw [updateCheckpoints_unrealizedFinalizedCheckpoint]
      exact pending.2
    · intro _
      exact finalized_le_updateCheckpoints _ _
  · apply finish pending.2
    intro earlier
    exact (notEarlier earlier).elim

end CheckpointAgreementHelper

open CheckpointAgreementHelper

variable {config : Config} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork}

/-- Forward clocks adopt the pull-up of each held block by the epoch after that block. -/
private theorem adoption {store : Store preset fork} (anchor : Invariant anchorState)
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (slots : 0 < config.SLOT_DURATION_MS) :
    ∃ current, store.getCurrentSlot config = .ok current ∧
      Adoption store (computeEpochAtSlot preset current) := by
  induction forward with
  | anchor made =>
    refine ⟨anchorState.slot, getCurrentSlot_getForkchoiceStore slots made, ?_⟩
    obtain ⟨_, _, _, states⟩ := getForkchoiceStore_maps made
    obtain ⟨anchorRun⟩ := getForkchoiceStore_ok made
    intro root block state pulled _ held run
    rw [states, getElem?_insert_root] at held
    split at held
    · cases Option.some.inj held
      have kept := processJustificationAndFinalization_invariant anchor.ordered anchor.settled run
      have bound := UInt64.le_trans (Store.finalized_le_currentJustified kept.1) kept.2.2.1
      exact ⟨anchorRun.unrealizedFinalizedCheckpointOk ▸ bound,
        fun _ => anchorRun.finalizedCheckpointOk ▸ bound⟩
    · simp at held
  | tick _ le tick ih =>
    obtain ⟨old, clock, oldAdoption⟩ := ih
    obtain ⟨current, currentOk, _, same, _, realized⟩ :=
      onTick_finalizedCheckpoint_of_unrealized positive clock le tick
    refine ⟨current, currentOk, ?_⟩
    intro root block state pulled known held run
    obtain ⟨a, b⟩ := oldAdoption root block state pulled
      ((Store.onTick_frame tick).2.2.1 ▸ known) ((Store.onTick_frame tick).2.2.2 ▸ held) run
    refine ⟨same ▸ a, fun earlier => ?_⟩
    by_cases cross : computeEpochAtSlot preset old < computeEpochAtSlot preset current
    · exact UInt64.le_trans a (realized cross)
    · exact UInt64.le_trans (b (UInt64.lt_of_lt_of_le earlier (UInt64.not_lt.mp cross)))
        (Store.onTick_frame tick).2.1.2.epoch_le
  | block _ added ih =>
    obtain ⟨current, clock, h⟩ := ih
    exact ⟨current, (Store.onBlock_sameClock added).getCurrentSlot.trans clock,
      adoption_block (by simp [Store.getCurrentStoreEpoch, clock, bind, Except.bind,
        pure, Except.pure]) h added⟩
  | attestation _ attested ih =>
    obtain ⟨current, clock, h⟩ := ih
    refine ⟨current, (Store.onAttestation_sameClock attested).getCurrentSlot.trans clock, ?_⟩
    have frame := Store.onAttestation_frame attested
    intro root block state pulled known held run
    obtain ⟨a, b⟩ := h root block state pulled (frame.2.1 ▸ known) (frame.2.2.1 ▸ held) run
    exact ⟨by rw [frame.2.2.2.1.unrealizedFinalized]; exact a,
      fun earlier => by rw [frame.2.2.2.1.finalized]; exact b earlier⟩
  | attesterSlashing _ slashed ih =>
    obtain ⟨current, clock, h⟩ := ih
    refine ⟨current, (Store.onAttesterSlashing_sameClock slashed).getCurrentSlot.trans clock, ?_⟩
    have frame := Store.onAttesterSlashing_frame slashed
    intro root block state pulled known held run
    obtain ⟨a, b⟩ := h root block state pulled (frame.2.1 ▸ known) (frame.2.2.1 ▸ held) run
    exact ⟨by rw [frame.2.2.2.1.unrealizedFinalized]; exact a,
      fun earlier => by rw [frame.2.2.2.1.finalized]; exact b earlier⟩
  | payloadAttestation _ voted ih =>
    obtain ⟨_, _, rfl⟩ := Store.onPayloadAttestationMessage_onlyPtcVotes voted
    exact ih
  | envelope _ accepted ih =>
    obtain ⟨_, rfl⟩ := Store.onExecutionPayloadEnvelope_changes accepted
    exact ih

/-- A checkpoint from the anchor, from a held state, or from the pull-up of a held block.

The epoch of that block satisfies `bound`. -/
private def FromHeld (store : Store preset fork) (checkpoint : Checkpoint)
    (bound : Epoch → Prop) : Prop :=
  (∃ root, Serialization.Ssz.SszType.hashTreeRoot anchorBlock = .ok root ∧
    checkpoint = ({ epoch := getCurrentEpoch anchorState, root } : Checkpoint)) ∨
  (∃ (root : Root) (state : BeaconState preset fork),
    store.blockStates[root]? = some state ∧
      checkpoint = state.finalizedCheckpoint) ∨
  ∃ (root : Root) (block : BeaconBlock preset fork) (state pulled : BeaconState preset fork),
    store.blocks[root]? = some block ∧ store.blockStates[root]? = some state ∧
    processJustificationAndFinalization state = .ok pulled ∧
    checkpoint = pulled.finalizedCheckpoint ∧
    bound (computeEpochAtSlot preset block.slot)

/-- A checkpoint from the anchor or a held block keeps that origin as the store grows. -/
private theorem FromHeld.mono
    -- The stores before and after, a checkpoint, and two bounds on an epoch.
    {store after : Store preset fork} {checkpoint : Checkpoint}
    {bound weaker : Epoch → Prop}
    -- In the store before, the checkpoint comes from the anchor or a held block, under `bound`.
    (held : FromHeld (anchorState := anchorState) (anchorBlock :=
      anchorBlock) store checkpoint
      bound)
    -- The store after keeps every block of the store before.
    (blocks : ∀ (r : Root) (b : BeaconBlock preset fork), store.blocks[r]? = some b →
      after.blocks[r]? = some b)
    -- The store after keeps every block state of the store before.
    (states : ∀ (r : Root) (s : BeaconState preset fork), store.blockStates[r]? = some s →
      after.blockStates[r]? = some s)
    -- Each epoch that satisfies `bound` satisfies `weaker`.
    (weaken : ∀ epoch, bound epoch → weaker epoch) :
    -- In the store after, it comes from the anchor or a held block, under `weaker`.
    FromHeld (anchorState := anchorState) (anchorBlock :=
      anchorBlock) after checkpoint
      weaker := by
  rcases held with anchored | ⟨r, s, found, eq⟩ | ⟨r, b, s, p, known, found, run, eq, le⟩
  · exact .inl anchored
  · exact .inr (.inl ⟨r, s, states r s found, eq⟩)
  · exact .inr (.inr ⟨r, b, s, p, blocks r b known, states r s found, run, eq, weaken _ le⟩)

/-- The justified checkpoint comes from before the current epoch; the pending one from no later. -/
private def Origins (store : Store preset fork) (epoch : Epoch) : Prop :=
  FromHeld (anchorState := anchorState) (anchorBlock := anchorBlock) store
      store.finalizedCheckpoint (· < epoch) ∧
    FromHeld (anchorState := anchorState) (anchorBlock := anchorBlock) store
      store.unrealizedFinalizedCheckpoint (· ≤ epoch)

/-- Replacing the unrealized checkpoints keeps the pending one, or adopts the given one. -/
private theorem updateUnrealized_cases (s : Store preset fork) (j f : Checkpoint) :
    (s.updateUnrealizedCheckpoints j f).unrealizedFinalizedCheckpoint =
        s.unrealizedFinalizedCheckpoint ∨
      (s.updateUnrealizedCheckpoints j f).unrealizedFinalizedCheckpoint = f := by
  rw [Store.updateUnrealizedCheckpoints_eq]
  dsimp only
  split
  · exact .inr rfl
  · exact .inl rfl

/-- Importing a block keeps the origins. -/
private theorem origins_block
    -- The stores before and after, and an epoch.
    {before after : Store preset fork} {epoch : Epoch}
    -- The checks of signatures, the sources of the block and the signed block.
    {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    -- The store before is reachable from the anchor.
    (reached : Store.Reachable config anchorState anchorBlock before)
    -- The current epoch of the store before is `epoch`.
    (clock : before.getCurrentStoreEpoch config = .ok epoch)
    -- The store before has the origins at that epoch.
    (old : Origins (anchorState := anchorState) (anchorBlock :=
      anchorBlock) before epoch)
    -- The store imports the block and gives the store after.
    (added : before.onBlock config checks sources signed = .ok after) :
    -- The store after preserves the checkpoint origins at that epoch.
    Origins (anchorState := anchorState) (anchorBlock :=
      anchorBlock) after epoch := by
  -- The new justified checkpoint is the state's, or its pull-up for a block of an earlier epoch.
  have original := added
  -- The new pending checkpoint is the pull-up.
  rcases onBlock_pulledUp added with rfl | ⟨blockRoot, state, pulled, base, now, hashed,
      fresh, blockFields, fields, run, nowOk, baseJ, -, baseU, moved⟩
  · exact old
  cases Except.ok.inj (nowOk.symm.trans clock)
  obtain ⟨⟨current, currentOk, slotLe⟩, _⟩ := Store.onBlock_checks hashed fresh original
  have epochEq : computeEpochAtSlot preset current = epoch :=
    (Store.getCurrentStoreEpoch_eq currentOk clock).symm
  have blockLe : computeEpochAtSlot preset signed.message.slot ≤ epoch := by
    rw [← epochEq, UInt64.le_iff_toNat_le]
    exact epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp slotLe)
  have keepBlocks : ∀ (r : Root) (b : BeaconBlock preset fork),
      before.blocks[r]? = some b → after.blocks[r]? = some b :=
    fun _ _ => Store.onBlock_blocks_of_found original
  have keepStates : ∀ (r : Root) (s : BeaconState preset fork),
      before.blockStates[r]? = some s → after.blockStates[r]? = some s := by
    intro r s found
    obtain ⟨b, known⟩ := reached.known_of_blockState found
    rw [fields, getElem?_insert_root]
    split
    · rename_i same
      subst same
      exact absurd (by rw [Std.TreeMap.contains_eq_isSome_getElem?, known]; rfl) fresh
    · exact found
  have newBlock : after.blocks[blockRoot]? = some signed.message := by
    rw [blockFields, getElem?_insert_root]
    simp
  have newState : after.blockStates[blockRoot]? = some state := by
    rw [fields, getElem?_insert_root]
    simp
  have pulledHeld (bound : Epoch → Prop) (holds : bound (computeEpochAtSlot preset
      signed.message.slot)) :
      -- The store after has the origins at the same epoch.
      FromHeld (anchorState := anchorState) (anchorBlock := anchorBlock) after
        pulled.finalizedCheckpoint bound :=
    .inr (.inr ⟨blockRoot, signed.message, state, pulled, newBlock, newState, run, rfl, holds⟩)
  have oldJ := old.1.mono keepBlocks keepStates (fun _ h => h)
  have oldU := old.2.mono keepBlocks keepStates (fun _ h => h)
  -- The store before the pull-up, with the realized update from the new state.
  have baseJ : FromHeld (anchorState := anchorState) (anchorBlock :=
    anchorBlock) after
      base.finalizedCheckpoint (· < epoch) := by
    rcases baseJ with eq | eq
    · rw [eq]
      exact oldJ
    · rw [eq]
      exact .inr (.inl ⟨blockRoot, state, newState, rfl⟩)
  have baseU : FromHeld (anchorState := anchorState) (anchorBlock :=
    anchorBlock) after
      base.unrealizedFinalizedCheckpoint (· ≤ epoch) := by
    rw [baseU]
    exact oldU
  have pending : FromHeld (anchorState := anchorState) (anchorBlock :=
    anchorBlock) after
      (base.updateUnrealizedCheckpoints pulled.currentJustifiedCheckpoint
        pulled.finalizedCheckpoint).unrealizedFinalizedCheckpoint (· ≤ epoch) := by
    rcases updateUnrealized_cases base pulled.currentJustifiedCheckpoint
      pulled.finalizedCheckpoint with eq | eq
    · rw [eq]
      exact baseU
    · rw [eq]
      exact pulledHeld _ blockLe
  rcases moved with ⟨earlier, rfl⟩ | ⟨-, rfl⟩
  · refine ⟨?_, ?_⟩
    · rcases Store.updateCheckpoints_finalizedCheckpoint _ pulled.currentJustifiedCheckpoint
        pulled.finalizedCheckpoint with eq | eq
      · rw [eq, Store.updateUnrealizedCheckpoints_finalizedCheckpoint]
        exact baseJ
      · rw [eq]
        exact pulledHeld _ earlier
    · rw [updateCheckpoints_unrealizedFinalizedCheckpoint]
      exact pending
  · refine ⟨?_, pending⟩
    rw [Store.updateUnrealizedCheckpoints_finalizedCheckpoint]
    exact baseJ

/-- Forward clocks keep the origins of both justified fields. -/
private theorem origins_forward {store : Store preset fork}
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (slots : 0 < config.SLOT_DURATION_MS)
    (forward : Store.ForwardReachable config anchorState anchorBlock store) :
    ∃ current, store.getCurrentSlot config = .ok current ∧
      Origins (anchorState := anchorState) (anchorBlock := anchorBlock) store
        (computeEpochAtSlot preset current) := by
  induction forward with
  | anchor made =>
    refine ⟨anchorState.slot, getCurrentSlot_getForkchoiceStore slots made, ?_⟩
    obtain ⟨anchorRun⟩ := getForkchoiceStore_ok made
    exact ⟨.inl ⟨anchorRun.anchorRoot, anchorRun.anchorRootOk, anchorRun.finalizedCheckpointOk⟩,
      .inl ⟨anchorRun.anchorRoot, anchorRun.anchorRootOk,
        anchorRun.unrealizedFinalizedCheckpointOk⟩⟩
  | tick _ le tick ih =>
    obtain ⟨old, clock, oldJ, oldU⟩ := ih
    obtain ⟨current, currentOk, slotLe, same, justified, _⟩ :=
      onTick_finalizedCheckpoint_of_unrealized positive clock le tick
    have epochLe : computeEpochAtSlot preset old ≤ computeEpochAtSlot preset current :=
      UInt64.le_iff_toNat_le.mpr (epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp slotLe))
    have frame := Store.onTick_frame tick
    refine ⟨current, currentOk, ?_, ?_⟩
    · rcases justified with eq | ⟨eq, cross⟩
      · rw [eq]
        exact oldJ.mono (fun r b h => by rw [frame.2.2.1]; exact h)
          (fun r s h => by rw [frame.2.2.2]; exact h)
          (fun _ h => UInt64.lt_of_lt_of_le h epochLe)
      · rw [eq]
        exact oldU.mono (fun r b h => by rw [frame.2.2.1]; exact h)
          (fun r s h => by rw [frame.2.2.2]; exact h)
          (fun _ h => UInt64.lt_of_le_of_lt h cross)
    · rw [same]
      exact oldU.mono (fun r b h => by rw [frame.2.2.1]; exact h)
        (fun r s h => by rw [frame.2.2.2]; exact h)
        (fun _ h => UInt64.le_trans h epochLe)
  | block previous added ih =>
    obtain ⟨current, clock, h⟩ := ih
    exact ⟨current, (Store.onBlock_sameClock added).getCurrentSlot.trans clock,
      origins_block previous.reachable (by simp [Store.getCurrentStoreEpoch, clock, bind,
        Except.bind, pure, Except.pure]) h added⟩
  | attestation _ attested ih =>
    obtain ⟨current, clock, h⟩ := ih
    refine ⟨current, (Store.onAttestation_sameClock attested).getCurrentSlot.trans clock, ?_⟩
    have frame := Store.onAttestation_frame attested
    rw [Origins, frame.2.2.2.1.finalized, frame.2.2.2.1.unrealizedFinalized]
    exact ⟨h.1.mono (fun r b k => by rw [frame.2.1]; exact k)
        (fun r s k => by rw [frame.2.2.1]; exact k) (fun _ k => k),
      h.2.mono (fun r b k => by rw [frame.2.1]; exact k)
        (fun r s k => by rw [frame.2.2.1]; exact k) (fun _ k => k)⟩
  | attesterSlashing _ slashed ih =>
    obtain ⟨current, clock, h⟩ := ih
    refine ⟨current, (Store.onAttesterSlashing_sameClock slashed).getCurrentSlot.trans clock, ?_⟩
    have frame := Store.onAttesterSlashing_frame slashed
    rw [Origins, frame.2.2.2.1.finalized, frame.2.2.2.1.unrealizedFinalized]
    exact ⟨h.1.mono (fun r b k => by rw [frame.2.1]; exact k)
        (fun r s k => by rw [frame.2.2.1]; exact k) (fun _ k => k),
      h.2.mono (fun r b k => by rw [frame.2.1]; exact k)
        (fun r s k => by rw [frame.2.2.1]; exact k) (fun _ k => k)⟩
  | payloadAttestation _ voted ih =>
    obtain ⟨_, _, rfl⟩ := Store.onPayloadAttestationMessage_onlyPtcVotes voted
    exact ih
  | envelope _ accepted ih =>
    obtain ⟨_, rfl⟩ := Store.onExecutionPayloadEnvelope_changes accepted
    exact ih


/-- The finalized checkpoint of a store is from the anchor, a held state or a held block. -/
private theorem finalized_origins {store : Store preset fork}
    -- The store is forward-reachable from the anchor.
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    -- An epoch has at least one slot, and slot duration is positive.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (slots : 0 < config.SLOT_DURATION_MS)
    {current : Slot}
    -- The current slot of `store` is `current`.
    (currentOk : store.getCurrentSlot config = .ok current) :
    -- The finalized checkpoint comes from the anchor, a held state, or a pulled-up block.
    (∃ root, Serialization.Ssz.SszType.hashTreeRoot anchorBlock = .ok root ∧
      store.finalizedCheckpoint = ({ epoch := getCurrentEpoch anchorState, root } : Checkpoint)) ∨
    (∃ (root : Root) (state : BeaconState preset fork),
      store.blockStates[root]? = some state ∧
        store.finalizedCheckpoint = state.finalizedCheckpoint) ∨
    ∃ (root : Root) (block : BeaconBlock preset fork) (state pulled : BeaconState preset fork),
      store.blocks[root]? = some block ∧ store.blockStates[root]? = some state ∧
      processJustificationAndFinalization state = .ok pulled ∧
      store.finalizedCheckpoint = pulled.finalizedCheckpoint ∧
      computeEpochAtSlot preset block.slot < computeEpochAtSlot preset current := by
  obtain ⟨now, nowOk, origins, _⟩ := origins_forward positive slots forward
  cases Except.ok.inj (currentOk.symm.trans nowOk)
  exact origins

end

section

open EthLib EthLib.Base EthLib.Consensus EthLib.Consensus.Models EthLib.Consensus.Models.Network

variable {preset : Preset} {config : Config} {fork : Fork}
  {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- A checkpoint read is a walk from any node of the block to the start of the epoch. -/
private theorem checkpoint_walk {store : Store preset fork} {node : ForkChoiceNode} {epoch : Epoch}
    {root : Root} (read : store.getCheckpointBlock node.root epoch = .ok root) :
    ∃ start ancestor, computeStartSlotAtEpoch preset epoch = .ok start ∧
      store.getAncestor node start = .ok ancestor ∧ ancestor.root = root := by
  unfold Store.getCheckpointBlock at read
  simp only [bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at read
  obtain ⟨start, startOk, ancestor, walk, same⟩ := read
  have roots := Store.getAncestor_root (fork := fork) (store := store) node .pending start
  rw [walk] at roots
  cases walked : store.getAncestor node start with
  | error fault => simp [walked, Functor.map, Except.map] at roots
  | ok other =>
    refine ⟨start, other, startOk, walked, ?_⟩
    simp only [walked, Functor.map, Except.map, Except.ok.injEq] at roots
    exact roots.trans same

/-- A walk to the start of an epoch gives the checkpoint read of its first block. -/
private theorem walk_checkpoint {store : Store preset fork} {node ancestor : ForkChoiceNode}
    {epoch : Epoch}
    {start : Slot} (startOk : computeStartSlotAtEpoch preset epoch = .ok start)
    (walk : store.getAncestor node start = .ok ancestor) :
    store.getCheckpointBlock node.root epoch = .ok ancestor.root := by
  have roots := Store.getAncestor_root (fork := fork) (store := store) node .pending start
  rw [walk] at roots
  cases walked : store.getAncestor ⟨node.root, .pending⟩ start with
  | error fault => simp [walked, Functor.map, Except.map] at roots
  | ok other =>
    simp only [walked, Functor.map, Except.map, Except.ok.injEq] at roots
    unfold Store.getCheckpointBlock
    simp only [bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq]
    exact ⟨start, startOk, other, walked, roots.symm⟩

/-- Two stores with the same blocks give one checkpoint read. -/
private theorem read_transfer {a b : Store preset fork} (same : a.blocks = b.blocks)
    {root final : Root}
    {epoch : Epoch} (read : a.getCheckpointBlock root epoch = .ok final) :
    b.getCheckpointBlock root epoch = .ok final := by
  obtain ⟨start, visited, startOk, walk, rfl⟩ :=
    checkpoint_walk (node := ⟨root, .pending⟩) read
  exact walk_checkpoint (node := ⟨root, .pending⟩) startOk
    (Store.getAncestor_of_agree (fun _ _ _ _ => by rw [same]) walk)

/-- A block that a quiet node holds above the finalized checkpoint is at the other node. -/
private theorem delivered {GST Δ last : ℕ}
    -- The network is partially synchronous and admits delayed valid blocks.
    (sync : e.PartiallySynchronous GST Δ)
    -- Delayed valid blocks are admitted by honest stores.
    (admitted : BlocksAdmitted e GST Δ last) {anchor : Store preset fork}
    -- Every honest node starts from the anchor store.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest node starts from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor satisfies the consensus invariant with nonzero state root and 2-epoch window.
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor block has a nonzero state root.
    (nonzero : anchorBlock.stateRoot ≠ Vector.replicate 32 0)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The block roots ring covers at least two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    {v u : ValidatorIndex}
    -- Both validators `v` and `u` are honest.
    (hv : v ∈ J) (hu : u ∈ J) {m n k : ℕ}
    -- Node `v` added no blocks since `m`, and `u` reads at least one delay later.
    (quiet : ((e.world n).state v).blocks = ((e.world m).state v).blocks)
    -- Node `u` reads at least one delay after event `m`.
    (late : max (e.world m).time GST + Δ ≤ (e.world k).time) (bounded : (e.world k).time ≤ last)
    -- Node `u` is up to date with its view at event `k`.
    (ready : UpToDate config checks sources (e.world k).time ((e.world k).view u)
      ((e.world k).state u))
    -- No honest block collision occurred, and `v` holds `block` above `u`'s finalized checkpoint.
    (none : ¬ HonestCollision (e := e) last) {root : Root} {block : BeaconBlock preset fork}
    -- Node `v` holds `block` at `root`.
    (found : ((e.world n).state v).blocks[root]? = some block)
    -- Node `v` reads `u` finalized checkpoint from `root`.
    (read : ((e.world n).state v).getCheckpointBlock root
      ((e.world k).state u).finalizedCheckpoint.epoch =
        .ok ((e.world k).state u).finalizedCheckpoint.root) :
    -- Node `u` holds `block` and reads the same finalized checkpoint from it.
    ((e.world k).state u).blocks[root]? = some block ∧
      ((e.world k).state u).getCheckpointBlock root
        ((e.world k).state u).finalizedCheckpoint.epoch =
          .ok ((e.world k).state u).finalizedCheckpoint.root := by
  have reached := e.reachable_of_start (start u hu ▸ Store.Reachable.anchor anchored) k
  have known := reached.finalized_known sound anchorSlot positive window nonzero
  have arrived := (e.blocks_of_partiallySynchronous sync admitted anchored hv hu (start v hv)
    (start u hu) late bounded ready known (quiet ▸ found) (read_transfer quiet read)).resolve_right
      none
  exact ⟨arrived.1, arrived.2 _ _ (UInt64.le_refl _) (read_transfer quiet read)⟩

/-- The justified epoch of a quiet node is at most that of an up-to-date node a delay later. -/
private theorem justified_le {GST Δ last : ℕ}
    -- Partial synchrony, admission, anchor, timing, and finalized-checkpoint reading premises.
    (sync : e.PartiallySynchronous GST Δ)
    -- Delayed valid blocks are admitted by honest stores.
    (admitted : BlocksAdmitted e GST Δ last) {anchor : Store preset fork}
    -- The anchor store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest node starts from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor state satisfies the consensus invariant.
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor block has a nonzero state root.
    (nonzero : anchorBlock.stateRoot ≠ Vector.replicate 32 0)
    -- The anchor state has a nonzero hash tree root.
    (notZero : Serialization.Ssz.SszType.hashTreeRoot anchorState ≠ .ok (Vector.replicate 32 0))
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (slots : 0 < config.SLOT_DURATION_MS)
    -- The block roots ring covers at least two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    {v u : ValidatorIndex}
    -- Both validators `v` and `u` are honest.
    (hv : v ∈ J) (hu : u ∈ J) {m n k : ℕ}
    -- Node `v` added no blocks since event `m`.
    (quiet : ((e.world n).state v).blocks = ((e.world m).state v).blocks)
    -- Node `u` reads at least one delay after event `m`.
    (late : max (e.world m).time GST + Δ ≤ (e.world k).time)
    -- Both events occur within the time bound.
    (inTime : (e.world n).time ≤ last) (bounded : (e.world k).time ≤ last)
    -- Node `u` is up to date with its view at event `k`.
    (ready : UpToDate config checks sources (e.world k).time ((e.world k).view u)
      ((e.world k).state u))
    -- No honest block collision occurred.
    (none : ¬ HonestCollision (e := e) last)
    -- Both nodes are in the same slot.
    (clock : ((e.world n).state v).getCurrentSlot config =
      ((e.world k).state u).getCurrentSlot config)
    -- Node `v` reads `u` finalized checkpoint from its own.
    (final : ((e.world k).state u).finalizedCheckpoint.epoch ≤
        ((e.world n).state v).justifiedCheckpoint.epoch →
      ((e.world n).state v).getCheckpointBlock ((e.world n).state v).justifiedCheckpoint.root
        ((e.world k).state u).finalizedCheckpoint.epoch =
          .ok ((e.world k).state u).finalizedCheckpoint.root) :
    -- Node `v`'s justified epoch is at most node `u`'s justified epoch.
    ((e.world n).state v).justifiedCheckpoint.epoch ≤
      ((e.world k).state u).justifiedCheckpoint.epoch := by
  have forward (w : ValidatorIndex) (honest : w ∈ J) (i : ℕ) :=
    e.forwardReachable (fun x hx => (start x hx).symm ▸ Store.ForwardReachable.anchor anchored)
      i w honest
  have reachedV := (forward v hv n).reachable
  have reachedU := (forward u hu k).reachable
  have aligned : anchorBlock.slot ≤ anchorState.slot := UInt64.le_of_eq anchorSlot
  by_cases covered : ((e.world n).state v).justifiedCheckpoint.epoch ≤
      ((e.world k).state u).finalizedCheckpoint.epoch
  · exact UInt64.le_trans covered (reachedU.finalized_le_justified sound)
  have below := UInt64.not_le.mp covered
  have later : getCurrentEpoch anchorState < ((e.world n).state v).justifiedCheckpoint.epoch :=
    UInt64.lt_of_le_of_lt reachedU.anchor_le_finalized below
  have finalRead := final (UInt64.le_of_lt below)
  have agree := (e.blocksAgree_or_collision last).resolve_right none
  have carry {root : Root} {state : BeaconState preset fork} {block : BeaconBlock preset fork}
      (known : ((e.world n).state v).blocks[root]? = some block)
      (stored : ((e.world n).state v).blockStates[root]? = some state)
      (read : ((e.world n).state v).getCheckpointBlock root
        ((e.world n).state v).justifiedCheckpoint.epoch =
          .ok ((e.world n).state v).justifiedCheckpoint.root) :
      ((e.world k).state u).blocks[root]? = some block ∧
        ((e.world k).state u).blockStates[root]? = some state := by
    have held := (delivered sync admitted anchored start sound aligned nonzero positive window
      hv hu quiet late bounded ready none known (by
        rw [Store.getCheckpointBlock_trans read (UInt64.le_of_lt below)]
        exact finalRead)).1
    obtain ⟨post, postFound, -, -⟩ := reachedU.blockStatesFromParents held
    have same := e.blockStates_eq anchored (start v hv) (start u hu)
      (agree v hv u hu n k inTime bounded) stored postFound
    subst post
    exact ⟨held, postFound⟩
  obtain ⟨current, currentOk⟩ := (forward v hv n).exists_getCurrentSlot slots
  rcases (forward v hv n).justified_origins_epoch positive slots currentOk with
    ⟨root, _, same⟩ | ⟨root, state, stored, same⟩ |
      ⟨root, block, state, pulled, known, stored, run, same, earlier⟩
  · rw [same] at later
    exact (UInt64.lt_irrefl _ later).elim
  · obtain ⟨block, known⟩ := reachedV.known_of_blockState stored
    have read := (reachedV.getCheckpointBlock_of_blockState sound aligned positive window stored
      (.inl (by simp [same])) later).resolve_right notZero
    obtain ⟨_, held⟩ := carry known stored read.1
    rw [same]
    exact reachedU.justified_le_of_blockState sound held
  · have read := (reachedV.getCheckpointBlock_of_blockState sound aligned positive window stored
      (.inr ⟨pulled, run, by simp [same]⟩) later).resolve_right notZero
    obtain ⟨blockHeld, stateHeld⟩ := carry known stored read.1
    rw [same]
    exact (forward u hu k).justified_le_of_pulledUp sound positive slots (clock ▸ currentOk)
      blockHeld stateHeld run earlier

/-- The finalized epoch of a quiet node is at most that of an up-to-date node a delay later. -/
private theorem finalized_le {GST Δ last : ℕ}
    -- Partial synchrony, admission, anchor, timing, and finalized-checkpoint reading premises.
    (sync : e.PartiallySynchronous GST Δ)
    -- Delayed valid blocks are admitted by honest stores.
    (admitted : BlocksAdmitted e GST Δ last) {anchor : Store preset fork}
    -- The anchor store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest node starts from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor state satisfies the consensus invariant.
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor block has a nonzero state root.
    (nonzero : anchorBlock.stateRoot ≠ Vector.replicate 32 0)
    -- The anchor state has a nonzero hash tree root.
    (notZero : Serialization.Ssz.SszType.hashTreeRoot anchorState ≠ .ok (Vector.replicate 32 0))
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (slots : 0 < config.SLOT_DURATION_MS)
    -- The block roots ring covers at least two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    {v u : ValidatorIndex}
    -- Both validators `v` and `u` are honest.
    (hv : v ∈ J) (hu : u ∈ J) {m n k : ℕ}
    -- Node `v` added no blocks since event `m`.
    (quiet : ((e.world n).state v).blocks = ((e.world m).state v).blocks)
    -- Node `u` reads at least one delay after event `m`.
    (late : max (e.world m).time GST + Δ ≤ (e.world k).time)
    -- Both events occur within the time bound.
    (inTime : (e.world n).time ≤ last) (bounded : (e.world k).time ≤ last)
    -- Node `u` is up to date with its view at event `k`.
    (ready : UpToDate config checks sources (e.world k).time ((e.world k).view u)
      ((e.world k).state u))
    -- No honest block collision occurred.
    (none : ¬ HonestCollision (e := e) last)
    -- Both nodes are in the same slot.
    (clock : ((e.world n).state v).getCurrentSlot config =
      ((e.world k).state u).getCurrentSlot config)
    -- Node `v` reads `u` finalized checkpoint from its own.
    (final : ((e.world k).state u).finalizedCheckpoint.epoch ≤
        ((e.world n).state v).finalizedCheckpoint.epoch →
      ((e.world n).state v).getCheckpointBlock ((e.world n).state v).finalizedCheckpoint.root
        ((e.world k).state u).finalizedCheckpoint.epoch =
          .ok ((e.world k).state u).finalizedCheckpoint.root) :
    -- Node `v`'s finalized epoch is at most node `u`'s finalized epoch.
    ((e.world n).state v).finalizedCheckpoint.epoch ≤
      ((e.world k).state u).finalizedCheckpoint.epoch := by
  have forward (w : ValidatorIndex) (honest : w ∈ J) (i : ℕ) :=
    e.forwardReachable (fun x hx => (start x hx).symm ▸ Store.ForwardReachable.anchor anchored)
      i w honest
  have reachedV := (forward v hv n).reachable
  have reachedU := (forward u hu k).reachable
  have aligned : anchorBlock.slot ≤ anchorState.slot := UInt64.le_of_eq anchorSlot
  by_cases covered : ((e.world n).state v).finalizedCheckpoint.epoch ≤
      ((e.world k).state u).finalizedCheckpoint.epoch
  · exact covered
  have below := UInt64.not_le.mp covered
  have later : getCurrentEpoch anchorState < ((e.world n).state v).finalizedCheckpoint.epoch :=
    UInt64.lt_of_le_of_lt reachedU.anchor_le_finalized below
  have finalRead := final (UInt64.le_of_lt below)
  have agree := (e.blocksAgree_or_collision last).resolve_right none
  have carry {root : Root} {state : BeaconState preset fork} {block : BeaconBlock preset fork}
      (known : ((e.world n).state v).blocks[root]? = some block)
      (stored : ((e.world n).state v).blockStates[root]? = some state)
      (read : ((e.world n).state v).getCheckpointBlock root
        ((e.world n).state v).finalizedCheckpoint.epoch =
          .ok ((e.world n).state v).finalizedCheckpoint.root) :
      ((e.world k).state u).blocks[root]? = some block ∧
        ((e.world k).state u).blockStates[root]? = some state := by
    have held := (delivered sync admitted anchored start sound aligned nonzero positive window
      hv hu quiet late bounded ready none known (by
        rw [Store.getCheckpointBlock_trans read (UInt64.le_of_lt below)]
        exact finalRead)).1
    obtain ⟨post, postFound, -, -⟩ := reachedU.blockStatesFromParents held
    have same := e.blockStates_eq anchored (start v hv) (start u hu)
      (agree v hv u hu n k inTime bounded) stored postFound
    subst post
    exact ⟨held, postFound⟩
  obtain ⟨current, currentOk⟩ := (forward v hv n).exists_getCurrentSlot slots
  rcases finalized_origins (forward v hv n) positive slots currentOk with
    ⟨root, _, same⟩ | ⟨root, state, stored, same⟩ |
      ⟨root, block, state, pulled, known, stored, run, same, earlier⟩
  · rw [same] at later
    exact (UInt64.lt_irrefl _ later).elim
  · obtain ⟨block, known⟩ := reachedV.known_of_blockState stored
    have read := (reachedV.getCheckpointBlock_of_blockState sound aligned positive window stored
      (.inl (by simp [same])) later).resolve_right notZero
    obtain ⟨_, held⟩ := carry known stored read.1
    rw [same]
    exact (reachedU.ordered_finalized sound).2 held
  · have read := (reachedV.getCheckpointBlock_of_blockState sound aligned positive window stored
      (.inr ⟨pulled, run, by simp [same]⟩) later).resolve_right notZero
    obtain ⟨blockHeld, stateHeld⟩ := carry known stored read.1
    rw [same]
    obtain ⟨now, nowOk, adopted⟩ := adoption sound (forward u hu k) positive slots
    cases Except.ok.inj ((clock ▸ currentOk).symm.trans nowOk)
    exact (adopted root _ state pulled blockHeld stateHeld run).2 earlier

/-- Two quiet honest nodes hold one justified and one finalized checkpoint, or evidence holds. -/
theorem Execution.checkpoints_agree_of_partiallySynchronous {GST Δ last : ℕ}
    -- The network is partially synchronous, and a delayed valid block is taken.
    (sync : e.PartiallySynchronous GST Δ) (admitted : BlocksAdmitted e GST Δ last)
    -- Every honest node starts from the store of one anchor, at the start of an epoch.
    {anchor : Store preset fork}
    -- The anchor store is built from `anchorState` and `anchorBlock`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest node starts from `anchor`, at an epoch boundary with positive slot duration.
    (start : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor block lies at the start of an epoch.
    (boundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Slot duration is positive.
    (slots : 0 < config.SLOT_DURATION_MS)
    {horizon : Epoch}
    -- Honest stores stay within the epoch horizon.
    (within : HonestStoreEpochsBounded (e := e) horizon last)
    -- Held blocks have nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) last)
    -- No honest store holds the parent of the anchor block.
    (absent : AnchorParentAbsent (e := e) last)
    -- The preset meets the direct-safety parameters.
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    -- The anchor comes from a genesis by a valid run.
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    -- Held states stay before the next scheduled fork.
    (early : HeldStatesBeforeUpgrade (e := e) last)
    -- Held runs keep the active stake floor through the horizon.
    (enough : HeldRunStakeFloor (e := e) pre horizon last)
    -- Held terminal states keep the active stake floor through the horizon.
    (terminal : HeldTerminalStakeFloor (e := e) horizon last)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The block roots ring covers at least two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    {v u : ValidatorIndex}
    -- Both validators `v` and `u` are honest.
    (hv : v ∈ J) (hu : u ∈ J) {m n k : ℕ}
    -- The worlds after the events `m`, `n` and `k`.
    {wm wn wk : World ValidatorIndex (Message preset fork) (Store preset fork)}
    -- The worlds at events `m`, `n`, and `k`.
    (atM : e.world m = wm) (atN : e.world n = wn) (atK : e.world k = wk)
    -- Event `m` is at least one delay before the two nodes read, at events `n` and `k`.
    (late : max wm.time GST + Δ ≤ min wn.time wk.time) (bound : max wn.time wk.time ≤ last)
    -- The stores of the two nodes at these events.
    {a b : Store preset fork}
    -- The stores of nodes `v` and `u` at events `n` and `k`.
    (atV : wn.state v = a) (atU : wk.state u = b)
    -- Node `v` has handled everything it received by event `n`.
    (readyV : UpToDate config checks sources wn.time (wn.view v) a)
    -- Node `u` has handled everything it received by event `k`.
    (readyU : UpToDate config checks sources wk.time (wk.view u) b)
    -- Neither node has added a block since event `m`.
    (quietV : a.blocks = (wm.state v).blocks) (quietU : b.blocks = (wm.state u).blocks)
    -- The two nodes are in one slot.
    (clock : a.getCurrentSlot config = b.getCurrentSlot config) :
    -- Then the two nodes hold one justified and one finalized checkpoint.
    (a.justifiedCheckpoint = b.justifiedCheckpoint ∧
      a.finalizedCheckpoint = b.finalizedCheckpoint) ∨
      -- Or two honest stores hold two blocks at one root.
      HonestCollision (e := e) last ∨
      -- Or two honest stores justify two checkpoints of one epoch, with the runs that show it.
      CrossStoreJustifiedEvidence (e := e) pre last ∨
      -- Or a finalized checkpoint is off the justified chain of an honest store, with the runs.
      CrossStoreDirectSafetyEvidence (e := e) pre last := by
  subst atM atN atK atV atU
  obtain ⟨lateV, lateU⟩ := le_min_iff.mp late
  obtain ⟨inTime, bounded⟩ := max_le_iff.mp bound
  by_cases none : HonestCollision (e := e) last
  · exact .inr (.inl none)
  rcases e.crossStoreFinality_or_evidence anchored start anchorSlot boundary slots within roots
    absent parameters genesis pre early enough terminal with reads | evidence
  swap
  · exact .inr (.inr (.inr evidence))
  rcases e.selectedCheckpointsAgree_or_evidence anchored start anchorSlot roots absent parameters
    genesis pre early enough terminal with one | evidence
  swap
  · exact .inr (.inr (.inl evidence))
  have sound : Invariant anchorState := (DirectSafety.run_justified_separated pre genesis).1
  have nonzero := e.anchor_stateRoot_nonzero anchored start roots hv inTime
  have notZero := anchorState_hash_nonzero anchored start roots hv inTime
  have forward (w : ValidatorIndex) (honest : w ∈ J) (i : ℕ) :=
    e.forwardReachable (fun x hx => (start x hx).symm ▸ Store.ForwardReachable.anchor anchored)
      i w honest
  have order (w : ValidatorIndex) (honest : w ∈ J) (i : ℕ) :=
    (forward w honest i).reachable.finalized_le_justified sound
  -- The finalized block of one node reads the finalized checkpoint of the other.
  have cross (a : ValidatorIndex) (ha : a ∈ J) (b : ValidatorIndex) (hb : b ∈ J) (i j : ℕ)
      (hi : (e.world i).time ≤ last) (hj : (e.world j).time ≤ last)
      (le : ((e.world j).state b).finalizedCheckpoint.epoch ≤
        ((e.world i).state a).finalizedCheckpoint.epoch) :
      ((e.world i).state a).getCheckpointBlock ((e.world i).state a).finalizedCheckpoint.root
        ((e.world j).state b).finalizedCheckpoint.epoch =
          .ok ((e.world j).state b).finalizedCheckpoint.root := by
    rw [← Store.getCheckpointBlock_trans (reads a ha a ha i i hi hi _ (.inl rfl) (order a ha i)) le]
    exact reads b hb a ha j i hj hi _ (.inl rfl) (UInt64.le_trans le (order a ha i))
  have epochs := UInt64.le_antisymm
    (finalized_le sync admitted anchored start sound anchorSlot nonzero notZero positive
      slots window hv hu quietV lateU inTime bounded readyU none clock
      (cross v hv u hu n k inTime bounded))
    (finalized_le sync admitted anchored start sound anchorSlot nonzero notZero positive
      slots window hu hv quietU lateV bounded inTime readyV none clock.symm
      (cross u hu v hv k n bounded inTime))
  have own := reads v hv v hv n n inTime inTime _ (.inl rfl) (order v hv n)
  have other := reads u hu v hv k n bounded inTime _ (.inl rfl) (epochs ▸ order v hv n)
  rw [← epochs, own] at other
  have roots' := Except.ok.inj other
  refine .inl ⟨one v hv u hu n k inTime bounded _ _ (.inl rfl) (.inl rfl)
    (UInt64.le_antisymm ?_ ?_)
    (e.justified_epoch_le_horizon anchored start sound anchorSlot slots within v hv n inTime).1, ?_⟩
  · exact justified_le sync admitted anchored start sound anchorSlot nonzero notZero positive
      slots window hv hu quietV lateU inTime bounded readyU none clock
      (reads u hu v hv k n bounded inTime _ (.inl rfl))
  · exact justified_le sync admitted anchored start sound anchorSlot nonzero notZero positive
      slots window hu hv quietU lateV bounded inTime readyV none clock.symm
      (reads v hv u hu n k inTime bounded _ (.inl rfl))
  · generalize ((e.world n).state v).finalizedCheckpoint = a at epochs roots'
    generalize ((e.world k).state u).finalizedCheckpoint = b at epochs roots'
    cases a
    cases b
    simp_all

end

end EthLib.Consensus
