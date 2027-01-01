module

public import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Frames

/-!
# Proofs: which RANDAO mixes a block and a slot write, at every fork

A block writes at most the mix of its epoch, in its RANDAO step.

The epoch step writes at most the mix of the next epoch, in its reset of the mixes.

So a slot writes at most the mix of the epoch that it reaches.

The block XORs its hashed reveal into its mix; the epoch step carries the mix to the next epoch.

With the activity facts, a block and a slot then keep the committees of each recent epoch.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}

/-! ## Steps that keep the mixes and the slot -/

/-- Two states with the same RANDAO mixes and the same slot. -/
private def Kept (state after : BeaconState preset fork) : Prop :=
  after.randaoMixes = state.randaoMixes ∧ after.slot = state.slot

/-- Each state keeps its own mixes and slot, and two steps that keep them keep them. -/
private theorem Kept.laws : KeptLaws (@Kept preset fork) :=
  (KeptLaws.eq _).and (KeptLaws.eq _)

/-- A step that keeps the inputs of a payload keeps the mixes and the slot. -/
private theorem Kept.of_payloadInputs (inputs : PayloadInputs state after) : Kept state after :=
  ⟨inputs.randaoMixes, inputs.slot⟩

/-- A write at a later epoch keeps the mix of an epoch still in the window of the buffer. -/
theorem MixesKeptBut.read_of_lt {post : Base.Fork} {written epoch : Epoch}
    {other : BeaconState preset post}
    -- The mixes of `other` are those of `state`, except at the position of `written`.
    (kept : MixesKeptBut written state other)
    -- The write is at a later epoch.
    (lt : epoch.toNat < written.toNat)
    -- The write is less than one buffer length later.
    (near : written.toNat < epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    -- The mix of `epoch` is the same in both states.
    readCircular other.randaoMixes.elements epoch =
      readCircular state.randaoMixes.elements epoch := by
  apply kept epoch
  intro same
  have entries := congrArg UInt64.toNat same
  simp only [UInt64.toNat_mod] at entries
  exact Nat.mod_ne_of_sub_lt lt (by omega) entries.symm

/-! ## The steps of an epoch -/

/-- An epoch stage other than the RANDAO reset keeps the mixes and the slot. -/
private theorem Kept.of_action {stage : EpochStage} {a b : BeaconState preset fork}
    (other : stage ≠ .randaoReset) (computed : EpochStage.action config checks stage a = .ok b) :
    Kept a b := by
  have edge := EpochStage.action_cases.mp computed
  by_cases look : stage = .proposerLookahead
  · subst look
    simp only [EpochStage.Edge] at edge
    split at edge
    · rw [processProposerLookahead_frame edge]
      exact ⟨rfl, rfl⟩
    · exact edge ▸ Kept.laws.refl _
  · exact Kept.of_payloadInputs (edge.payloadInputs ⟨other, look⟩)

/-- An epoch one above another, as natural numbers, is its successor. -/
private theorem eq_add_one_of_toNat {next epoch : Epoch}
    (succ : next.toNat = epoch.toNat + 1) : next = epoch + 1 := by
  simpa only [UInt64.ofNat_add, UInt64.ofNat_toNat, UInt64.ofNat_one] using
    congrArg UInt64.ofNat succ

/-- The epoch step copies the mix of the current epoch into the next one, and writes no other. -/
private theorem processEpoch_mixes (computed : processEpoch config checks state = .ok after) :
    MixesKeptBut (getCurrentEpoch state + 1) state after ∧
      getRandaoMix after (getCurrentEpoch state + 1) =
        getRandaoMix state (getCurrentEpoch state) := by
  obtain ⟨cleared, mixed, initial, mixedOk, rest⟩ := processEpoch_cut .randaoReset computed
  -- The stages before and after the RANDAO reset keep the mixes and the slot.
  have head : Kept state cleared := initial.transport Kept Kept.laws.refl Kept.laws.trans
    fun _ member _ _ ok => Kept.of_action (ne_of_mem_of_not_mem member (by decide)) ok
  have tail : Kept mixed after := rest.transport Kept Kept.laws.refl Kept.laws.trans
    fun _ member _ _ ok => Kept.of_action (ne_of_mem_of_not_mem member (by decide)) ok
  have mixedOk : processRandaoMixesReset cleared = .ok mixed := EpochStage.action_cases.mp mixedOk
  have epoch : getCurrentEpoch cleared = getCurrentEpoch state := by
    simp only [getCurrentEpoch, head.2]
  obtain ⟨next, mix, randaoMixes, nextEq, mixOk, written, rfl⟩ :=
    processRandaoMixesReset_eq mixedOk
  rw [epoch] at nextEq mixOk
  rw [← eq_add_one_of_toNat nextEq]
  have plain := writeCircularRooted_elements cleared.randaoMixes next mix
  rw [written] at plain
  unfold getRandaoMix at mixOk ⊢
  rw [head.1] at mixOk
  refine ⟨fun other apart => ?_, ?_⟩
  · rw [tail.1]
    exact (readCircular_writeCircular_of_ne plain.symm (Ne.symm apart)).trans (by rw [head.1])
  · rw [tail.1, mixOk]
    exact readCircular_writeCircular plain.symm

/-- The epoch step writes at most the RANDAO mix of the next epoch, at every fork. -/
theorem mixesKeptBut_processEpoch (computed : processEpoch config checks state = .ok after) :
    MixesKeptBut (getCurrentEpoch state + 1) state after :=
  (processEpoch_mixes computed).1

/-- The epoch step copies the RANDAO mix of the current epoch into the next one, at every fork. -/
theorem getRandaoMix_processEpoch_next (computed : processEpoch config checks state = .ok after) :
    getRandaoMix after (getCurrentEpoch state + 1) = getRandaoMix state (getCurrentEpoch state) :=
  (processEpoch_mixes computed).2

/-- One slot carries the current mix into the epoch that it reaches, and writes no other mix. -/
private theorem advanceSlot_mixes (computed : advanceSlot config checks state = .ok after) :
    MixesKeptBut (getCurrentEpoch after) state after ∧
      getRandaoMix after (getCurrentEpoch after) = getRandaoMix state (getCurrentEpoch state) := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  -- The slot step writes neither the mixes nor the slot.
  have cachedMixes : run.cached.randaoMixes = state.randaoMixes := by rw [cachedEq]
  have cachedSlot : run.cached.slot = state.slot := by rw [cachedEq]
  obtain ⟨boundary, epochedOk⟩ | ⟨inside, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · have epochs := nextSlot_epoch_of_boundary run.next_toNat boundary
    obtain ⟨mixes, copied⟩ := processEpoch_mixes epochedOk
    have cachedEpoch : getCurrentEpoch run.cached = getCurrentEpoch state := by
      simp only [getCurrentEpoch, cachedSlot]
    -- At the end of an epoch, the epoch that the slot reaches is the next one.
    have written : getCurrentEpoch run.result = getCurrentEpoch run.cached + 1 := by
      apply eq_add_one_of_toNat
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, cachedSlot]
      exact epochs
    rw [written]
    refine ⟨fun other apart => (mixes other apart).trans (by rw [cachedMixes]), ?_⟩
    show getRandaoMix run.epoched _ = _
    rw [copied, cachedEpoch]
    show readCircular run.cached.randaoMixes.elements _ = _
    rw [cachedMixes]
    rfl
  · -- Within an epoch, the slot keeps the epoch and writes no mix.
    have epochs := nextSlot_epoch_of_inside run.next_toNat inside
    have reached : getCurrentEpoch run.result = getCurrentEpoch state := by
      apply UInt64.toNat_inj.mp
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
      exact epochs
    refine ⟨fun other _ => ?_, ?_⟩
    · show readCircular run.epoched.randaoMixes.elements other = _
      rw [same, cachedMixes]
    · rw [reached]
      show readCircular run.epoched.randaoMixes.elements _ = _
      rw [same, cachedMixes]
      rfl

/-- One slot writes at most the RANDAO mix of the epoch that it reaches, at every fork. -/
theorem mixesKeptBut_advanceSlot (computed : advanceSlot config checks state = .ok after) :
    MixesKeptBut (getCurrentEpoch after) state after :=
  (advanceSlot_mixes computed).1

/-- One slot carries the RANDAO mix of the current epoch into the epoch it reaches, at every fork.

Within an epoch, that is the same epoch; at its end, the next one. -/
theorem getRandaoMix_advanceSlot (computed : advanceSlot config checks state = .ok after) :
    getRandaoMix after (getCurrentEpoch after) = getRandaoMix state (getCurrentEpoch state) :=
  (advanceSlot_mixes computed).2

/-! ## The steps of a block -/

/-- Two states with the same slot, whose RANDAO mixes agree except at the current epoch. -/
private def Writes (state after : BeaconState preset fork) : Prop :=
  MixesKeptBut (getCurrentEpoch state) state after ∧ after.slot = state.slot

/-- Every state writes nothing to itself. -/
private theorem Writes.refl (state : BeaconState preset fork) : Writes state state :=
  ⟨fun _ _ => rfl, rfl⟩

/-- The relation chains, since the slot and so the current epoch stay the same. -/
private theorem Writes.trans {first second third : BeaconState preset fork}
    (one : Writes first second) (two : Writes second third) : Writes first third := by
  have epoch : getCurrentEpoch second = getCurrentEpoch first := by
    simp only [getCurrentEpoch, one.2]
  exact ⟨fun other apart => (two.1 other (epoch ▸ apart)).trans (one.1 other apart),
    two.2.trans one.2⟩

/-- A step that keeps the mixes and the slot writes no mix. -/
private theorem Writes.of_kept (kept : Kept state after) : Writes state after :=
  ⟨fun _ _ => by rw [kept.1], kept.2⟩

/-- A block writes at most the RANDAO mix of its epoch, at every fork. -/
theorem mixesKeptBut_processBlock {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    MixesKeptBut (getCurrentEpoch state) state after := by
  suffices writes : Writes state after from writes.1
  have header : ∀ {state after : BeaconState preset fork},
      processBlockHeader state block = .ok after → Writes state after := fun ok =>
    Writes.of_kept ⟨(payloadInputs_processBlockHeader ok).randaoMixes,
      (payloadInputs_processBlockHeader ok).slot⟩
  have randao : ∀ {state after : BeaconState preset fork},
      processRandao config checks state block.body = .ok after → Writes state after := fun ok =>
    ⟨mixesKeptBut_processRandao ok, (frame_processRandao ok).slot⟩
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  -- The steps before the operations write at most the mix of the epoch.
  have head := (OperationsInput.of_run run.input).step_of Writes Writes.refl
    (fun one two => one.trans two)
    (fun _ ok => Writes.of_kept ⟨(payloadInputs_processParentExecutionPayload ok).randaoMixes,
      (payloadInputs_processParentExecutionPayload ok).slot⟩)
    header
    (fun _ ok => Writes.of_kept ⟨randaoMixes_processBlockExecution ok,
      (frame_processBlockExecution ok).slot⟩)
    randao
    (fun _ ok => Writes.of_kept (Kept.of_payloadInputs (payloadInputs_processEth1Data ok)))
  -- From Altair the sync aggregate keeps the mixes and the slot.
  have tail : Writes run.operated run.result := run.syncedStep_of Writes Writes.refl fun _ synced =>
    Writes.of_kept (Kept.of_payloadInputs (payloadInputsLaws.processSyncAggregate synced))
  exact head.trans <| (Writes.of_kept (Kept.of_payloadInputs
    (payloadInputs_processOperations run.operatedOk))).trans tail

/-- A block XORs the hash of its RANDAO reveal into the mix of its epoch, at every fork. -/
theorem getRandaoMix_processBlock {block : BeaconBlock preset fork}
    -- The block transition succeeds from `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after) :
    -- Before the block, its epoch holds some `mix`.
    ∃ mix, getRandaoMix state (getCurrentEpoch state) = .ok mix ∧
      -- After it, that epoch holds `mix` XORed with the hash of the reveal.
      getRandaoMix after (getCurrentEpoch state) = .ok (Vector.zipWith (· ^^^ ·) mix
        (Cryptography.Hash.Sha256.hash32 (bytesOfVector block.body.randaoReveal))) := by
  obtain ⟨whole, rfl⟩ := processBlock_ok computed
  obtain ⟨run, same⟩ := (OperationsInput.of_run whole.input).exists_run
  -- The steps before the RANDAO step keep the mixes and the slot.
  have parented : Kept state run.parented := by
    by_cases gloas : .glamsterdam ≤ fork
    · have inputs := payloadInputs_processParentExecutionPayload (run.parentedOk gloas)
      exact ⟨inputs.randaoMixes, inputs.slot⟩
    · rw [run.parentedBefore (Nat.lt_of_not_le gloas)]
      exact Kept.laws.refl _
  have headed : Kept run.parented run.headed :=
    ⟨(payloadInputs_processBlockHeader run.headedOk).randaoMixes,
      (payloadInputs_processBlockHeader run.headedOk).slot⟩
  have executed : Kept run.headed run.executed := by
    by_cases bellatrix : .bellatrix ≤ fork
    · exact ⟨randaoMixes_processBlockExecution (run.executedOk bellatrix),
        (frame_processBlockExecution (run.executedOk bellatrix)).slot⟩
    · rw [run.executedBefore (Nat.lt_of_not_le bellatrix)]
      exact Kept.laws.refl _
  have before : Kept state run.executed :=
    Kept.laws.trans parented (Kept.laws.trans headed executed)
  -- The steps after it keep them too.
  have voted : Kept run.revealed run.voted := by
    -- Before Heze the votes on the deposit contract keep them; Heze skips that step.
    by_cases early : fork < .heze
    · exact Kept.of_payloadInputs (payloadInputs_processEth1Data (run.votedOk early))
    · rw [run.votedSkipped (Nat.le_of_not_lt early)]
      exact Kept.laws.refl _
  have operated : Kept whole.input.result whole.operated :=
    Kept.of_payloadInputs (payloadInputs_processOperations whole.operatedOk)
  have synced : Kept whole.operated whole.result := whole.syncedStep_of Kept Kept.laws.refl
    fun _ synced => Kept.of_payloadInputs (payloadInputsLaws.processSyncAggregate synced)
  have after : Kept run.revealed whole.result := by
    rw [same] at operated
    exact Kept.laws.trans voted (Kept.laws.trans operated synced)
  obtain ⟨reveal, revealedEq⟩ := processRandao_eq run.revealedOk
  have epoch : getCurrentEpoch run.executed = getCurrentEpoch state := by
    simp only [getCurrentEpoch, before.2]
  have mixOk := reveal.mixOk
  have plain := writeCircularRooted_elements run.executed.randaoMixes
    (getCurrentEpoch run.executed) (Vector.zipWith (· ^^^ ·) reveal.mix
      (Cryptography.Hash.Sha256.hash32 (bytesOfVector block.body.randaoReveal)))
  rw [reveal.randaoMixesOk] at plain
  rw [epoch] at mixOk plain
  unfold getRandaoMix at mixOk ⊢
  rw [before.1] at mixOk
  refine ⟨_, mixOk, ?_⟩
  rw [after.1, revealedEq]
  exact readCircular_writeCircular plain.symm

/-! ## Committees -/

/-- A block keeps the committees of the previous and of the current epoch, at every fork.

There must be more than `MIN_SEED_LOOKAHEAD + 2` epochs of mixes. -/
theorem committeesKept_processBlock
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) {epoch : Epoch}
    (low : getPreviousEpoch state ≤ epoch) (high : epoch ≤ getCurrentEpoch state) :
    CommitteesKept epoch state after := by
  have previous := getPreviousEpoch_toNat state
  have lowNat := UInt64.le_iff_toNat_le.mp low
  -- The block writes at most the mix of the current epoch, which the seed never reads.
  exact CommitteesKept.of_activeKept apart
    ((activeKept_processBlock computed).mono
      (UInt64.le_trans high (getCurrentEpoch_le_activityFixedEpoch state)))
    (mixesKeptBut_processBlock computed) high (by omega)

/-- One slot keeps the committees of each epoch that both states see as recent, at every fork.

Such an epoch is at most the current epoch before the slot.

It is at least the previous epoch after it.

There must be more than `MIN_SEED_LOOKAHEAD + 2` epochs of mixes. -/
theorem committeesKept_advanceSlot
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (computed : advanceSlot config checks state = .ok after) {epoch : Epoch}
    (low : getPreviousEpoch after ≤ epoch) (high : epoch ≤ getCurrentEpoch state) :
    CommitteesKept epoch state after := by
  have slots := advanceSlot_slot computed
  -- The slot never moves the current epoch back.
  have current : (getCurrentEpoch state).toNat ≤ (getCurrentEpoch after).toNat := by
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, slots]
    exact Nat.div_le_div_right (Nat.le_succ _)
  have previous := getPreviousEpoch_toNat after
  have lowNat := UInt64.le_iff_toNat_le.mp low
  have highNat := UInt64.le_iff_toNat_le.mp high
  -- The slot writes at most the mix of the epoch it reaches, which the seed never reads.
  exact CommitteesKept.of_activeKept apart
    ((activeKept_advanceSlot computed).mono
      (UInt64.le_trans high (getCurrentEpoch_le_activityFixedEpoch state)))
    (mixesKeptBut_advanceSlot computed) (UInt64.le_iff_toNat_le.mpr (by omega)) (by omega)

end EthLib.Consensus
