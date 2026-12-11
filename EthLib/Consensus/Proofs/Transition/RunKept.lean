module

public import EthLib.Consensus.Proofs.Transition.MixesKept

/-!
# Proofs: a run of slots and blocks within one fork keeps the committees of nearby epochs

A run keeps the committees of each epoch up to its start plus `MIN_SEED_LOOKAHEAD`.

The epoch must also be within the activity that the run keeps.

The run must end within the ring of mixes.

The run stays within one fork, as the states of a store do.

Two runs from one state agree on the committees of a nearby epoch and on their count.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}

/-- Two states of one fork, of which the second can follow the first by slots and blocks.

The current epoch never moves back, and the registry never shrinks.

Each RANDAO mix is kept at a position that no epoch between the two current epochs takes.

It keeps activity up to the current epoch of the first plus `MAX_SEED_LOOKAHEAD`, capped. -/
structure RunKept (state after : BeaconState preset fork) : Prop where
  later : getCurrentEpoch state ≤ getCurrentEpoch after
  grows : state.validators.data.size ≤ after.validators.data.size
  mixes : ∀ epoch : Epoch, (∀ written : Epoch, getCurrentEpoch state ≤ written →
      written ≤ getCurrentEpoch after →
        written % preset.EPOCHS_PER_HISTORICAL_VECTOR ≠
          epoch % preset.EPOCHS_PER_HISTORICAL_VECTOR) →
    readCircular after.randaoMixes.elements epoch = readCircular state.randaoMixes.elements epoch
  active : ActiveKept (activityFixedEpoch state) state after

theorem RunKept.refl (state : BeaconState preset fork) : RunKept state state :=
  ⟨UInt64.le_refl _, Nat.le_refl _, fun _ _ => rfl, ActiveKept.refl _ _⟩

theorem RunKept.trans {first second third : BeaconState preset fork}
    (one : RunKept first second) (two : RunKept second third) : RunKept first third where
  later := UInt64.le_trans one.later two.later
  grows := Nat.le_trans one.grows two.grows
  mixes epoch apart := by
    rw [two.mixes epoch fun written low high =>
        apart written (UInt64.le_trans one.later low) high,
      one.mixes epoch fun written low high =>
        apart written low (UInt64.le_trans high two.later)]
  active := one.active.trans (two.active.mono (activityFixedEpoch_mono one.later))

/-- One slot is a run step.

A slot writes at most the RANDAO mix of an epoch between the current epochs of the run. -/
theorem runKept_advanceSlot (computed : advanceSlot config checks state = .ok after) :
    RunKept state after := by
  have later : getCurrentEpoch state ≤ getCurrentEpoch after := by
    rw [UInt64.le_iff_toNat_le, getCurrentEpoch_toNat, getCurrentEpoch_toNat,
      advanceSlot_slot computed]
    exact Nat.div_le_div_right (Nat.le_succ _)
  exact ⟨later, advanceSlot_registryGrows computed,
    fun epoch apart => mixesKeptBut_advanceSlot computed epoch fun same =>
      apart _ later (UInt64.le_refl _) same.symm,
    activeKept_advanceSlot computed⟩

/-- A frame within one slot is a run step when it keeps activity and writes at most one mix.

That mix is the one of its current epoch. -/
theorem RunKept.of_frame (frame : Frame state after)
    (active : ActiveKept (activityFixedEpoch state) state after)
    (mixes : MixesKeptBut (getCurrentEpoch state) state after) : RunKept state after := by
  have same : getCurrentEpoch after = getCurrentEpoch state := by
    simp only [getCurrentEpoch, frame.slot]
  exact ⟨same ▸ UInt64.le_refl _, frame.registryGrows,
    fun epoch apart => mixes epoch fun eq =>
      apart _ (UInt64.le_refl _) (same ▸ UInt64.le_refl _) eq.symm,
    active⟩

/-- A block is a run step.

A block writes at most the RANDAO mix of an epoch between the current epochs of the run. -/
theorem runKept_processBlock {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    RunKept state after :=
  .of_frame (frame_processBlock computed) (activeKept_processBlock computed)
    (mixesKeptBut_processBlock computed)

/-- Some count of slots keeps a relation that each slot keeps. -/
private theorem relation_of_advanceSlots
    (R : BeaconState preset fork → BeaconState preset fork → Prop) (refl : ∀ s, R s s)
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    (slot : ∀ {s t : BeaconState preset fork}, advanceSlot config checks s = .ok t → R s t) :
    ∀ {count : Nat} {state after : BeaconState preset fork},
      advanceSlots config checks count state = .ok after → R state after
  | 0, state, after, computed => by
    simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ refl state
  | count + 1, state, after, computed => by
    simp only [advanceSlots, bind_ok_iff] at computed
    obtain ⟨next, nextOk, rest⟩ := computed
    exact trans (slot nextOk) (relation_of_advanceSlots R refl trans slot rest)

/-- Advancing to a later slot keeps a relation that each slot keeps. -/
theorem relation_of_processSlots
    (R : BeaconState preset fork → BeaconState preset fork → Prop) (refl : ∀ s, R s s)
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    (slot : ∀ {s t : BeaconState preset fork}, advanceSlot config checks s = .ok t → R s t)
    {slotTo : Slot} (computed : processSlots config checks state slotTo = .ok after) :
    R state after := by
  simp only [processSlots, bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨-, -, advanced⟩ := computed
  exact relation_of_advanceSlots R refl trans slot advanced

/-- The state transition of a block keeps a relation that each slot and each block keep. -/
theorem relation_of_stateTransition
    (R : BeaconState preset fork → BeaconState preset fork → Prop) (refl : ∀ s, R s s)
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    (slot : ∀ {s t : BeaconState preset fork}, advanceSlot config checks s = .ok t → R s t)
    (block : ∀ {s t : BeaconState preset fork} {b : BeaconBlock preset fork},
      processBlock config checks engine s b = .ok t → R s t)
    {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    (computed : stateTransition config checks engine state signed validateResult = .ok after) :
    R state after := by
  obtain ⟨run, rfl⟩ := stateTransition_steps computed
  exact trans (relation_of_processSlots R refl trans slot run.advancedOk)
    (block run.block.processedOk)

/-- Advancing to a later slot is a run step. -/
theorem runKept_processSlots {slot : Slot}
    (computed : processSlots config checks state slot = .ok after) : RunKept state after :=
  relation_of_processSlots RunKept RunKept.refl (fun one two => one.trans two)
    (fun ok => runKept_advanceSlot ok) computed

/-- The state transition of a block is a run step. -/
theorem runKept_stateTransition {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    (computed : stateTransition config checks engine state signed validateResult = .ok after) :
    RunKept state after :=
  relation_of_stateTransition RunKept RunKept.refl (fun one two => one.trans two)
    (fun ok => runKept_advanceSlot ok) (fun ok => runKept_processBlock ok) computed

/-- Advancing by a sum of slot counts advances by the first count, then by the second. -/
private theorem advanceSlots_add :
    ∀ (first : Nat) {second : Nat} {state after : BeaconState preset fork},
      advanceSlots config checks (first + second) state = .ok after →
        ∃ mid, advanceSlots config checks first state = .ok mid ∧
          advanceSlots config checks second mid = .ok after
  | 0, _, state, _, computed => ⟨state, rfl, by simpa using computed⟩
  | first + 1, second, state, after, computed => by
    rw [Nat.add_right_comm] at computed
    simp only [advanceSlots, bind_ok_iff] at computed ⊢
    obtain ⟨next, nextOk, rest⟩ := computed
    obtain ⟨mid, midOk, restOk⟩ := advanceSlots_add first rest
    exact ⟨mid, ⟨next, nextOk, midOk⟩, restOk⟩

/-- Slots processed to a later slot pass through each slot between.

Both parts run with the same setting of the signature checks. -/
theorem processSlots_split {middle slot : Slot} (low : state.slot < middle)
    (high : middle < slot) (computed : processSlots config checks state slot = .ok after) :
    ∃ mid, processSlots config checks state middle = .ok mid ∧
      processSlots config checks mid slot = .ok after := by
  simp only [processSlots, bind_ok_iff, ensure_ok_iff] at computed ⊢
  obtain ⟨-, -, advanced⟩ := computed
  have lowNat := UInt64.lt_iff_toNat_lt.mp low
  have highNat := UInt64.lt_iff_toNat_lt.mp high
  rw [show slot.toNat - state.slot.toNat =
      (middle.toNat - state.slot.toNat) + (slot.toNat - middle.toNat) by omega] at advanced
  obtain ⟨mid, midOk, restOk⟩ := advanceSlots_add _ advanced
  have midSlot : mid.slot = middle := UInt64.toNat_inj.mp (by
    rw [advanceSlots_slot _ midOk]
    omega)
  exact ⟨mid, ⟨(), low, midOk⟩, (), midSlot ▸ high, midSlot ▸ restOk⟩

/-- Compose a relation from an actual intermediate slot through the remaining slots and block. -/
theorem relation_of_processSlots_of_stateTransition
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    (slots : ∀ {s t : BeaconState preset fork} {slot : Slot},
      processSlots config checks s slot = .ok t → R s t)
    (block : ∀ {s t : BeaconState preset fork} {b : BeaconBlock preset fork},
      processBlock config checks engine s b = .ok t → R s t)
    {middle : Slot}
    {mid : BeaconState preset fork} {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool} (midOk : processSlots config checks state middle = .ok mid)
    (atOrAfter : middle ≤ signed.message.slot)
    (computed : stateTransition config checks engine state signed validateResult = .ok after) :
    R mid after := by
  obtain ⟨run, rfl⟩ := stateTransition_steps computed
  have slotsOk := run.advancedOk
  have blockOk := run.block.processedOk
  rcases UInt64.lt_or_eq_of_le atOrAfter with before | same
  · obtain ⟨mid', midOk', restOk⟩ :=
      processSlots_split (processSlots_slot midOk).1 before slotsOk
    rw [midOk'.symm.trans midOk |> Except.ok.inj] at restOk
    exact trans (slots restOk) (block blockOk)
  · rw [← same] at slotsOk
    -- Rewrite the left side only: the run's type names the state at the slot.
    conv at blockOk => lhs; rw [Except.ok.inj (slotsOk.symm.trans midOk)]
    exact block blockOk

/-- Take the state before a block, with its slots processed to a slot at or before the block.

That state runs on to the state after the block.

The state at that slot and the block use the same setting of the signature checks. -/
theorem runKept_of_processSlots_of_stateTransition {middle : Slot}
    {mid : BeaconState preset fork} {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool} (midOk : processSlots config checks state middle = .ok mid)
    (atOrAfter : middle ≤ signed.message.slot)
    (computed : stateTransition config checks engine state signed validateResult = .ok after) :
    RunKept mid after :=
  relation_of_processSlots_of_stateTransition RunKept (fun one two => one.trans two)
    (fun ok => runKept_processSlots ok) (fun ok => runKept_processBlock ok)
    midOk atOrAfter computed

/-- A run keeps the active indices and the attester seed of each early enough epoch.

The epoch is at most the start's current epoch plus `MIN_SEED_LOOKAHEAD`.

The epoch must also be at most the fixed epoch of activity of the start.

The run must end before the mix that the seed of the epoch reads is written again. -/
private theorem RunKept.seedKept (run : RunKept state after)
    {epoch : Epoch}
    -- The seed of an epoch reads the mix `MIN_SEED_LOOKAHEAD + 1` epochs before it.
    --
    -- That mix is final if the epoch is at most `MIN_SEED_LOOKAHEAD` after the epoch of the start.
    (final : epoch.toNat ≤ (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    (fixed : epoch ≤ activityFixedEpoch state)
    -- A run keeps that mix while it stays within the ring of mixes.
    (inRing : (getCurrentEpoch after).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    getActiveValidatorIndices after epoch = getActiveValidatorIndices state epoch ∧
      getActiveValidatorIndicesChecked after epoch = getActiveValidatorIndicesChecked state epoch ∧
      getSeed after epoch DOMAIN_BEACON_ATTESTER = getSeed state epoch DOMAIN_BEACON_ATTESTER := by
  refine ⟨run.active.getActiveValidatorIndices_eq fixed,
    run.active.getActiveValidatorIndicesChecked_eq fixed,
    getSeed_eq_of_mix _ fun shifted reads => run.mixes shifted fun written low high same => ?_⟩
  have lowLe := UInt64.le_iff_toNat_le.mp low
  have highLe := UInt64.le_iff_toNat_le.mp high
  have same := congrArg UInt64.toNat same
  rw [UInt64.toNat_mod, UInt64.toNat_mod] at same
  exact Nat.mod_ne_of_sub_lt (low := written.toNat) (high := shifted.toNat)
    (length := preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) (by omega) (by omega) same.symm

/-- A run keeps the committees of each epoch up to its start plus `MIN_SEED_LOOKAHEAD`.

The epoch must also be at most the fixed epoch of activity of the start.

The first bound implies it when `MIN_SEED_LOOKAHEAD` is at most `MAX_SEED_LOOKAHEAD`.

The run must end before the mix that the seed of the epoch reads is written again. -/
theorem RunKept.committeesKept (run : RunKept state after)
    {epoch : Epoch}
    (final : epoch.toNat ≤ (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    (fixed : epoch ≤ activityFixedEpoch state)
    (inRing : (getCurrentEpoch after).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    CommitteesKept epoch state after :=
  let ⟨active, checked, seed⟩ := run.seedKept final fixed inRing
  CommitteesKept.of_seed active checked seed

/-- A run keeps the attesters of each attestation of an early enough epoch.

The bounds on the epoch are those of the committees. -/
theorem RunKept.getAttestingIndices_eq (run : RunKept state after)
    {attestation : Attestation preset fork}
    (final : (computeEpochAtSlot preset attestation.data.slot).toNat ≤
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    (fixed : computeEpochAtSlot preset attestation.data.slot ≤ activityFixedEpoch state)
    (inRing : (getCurrentEpoch after).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      (computeEpochAtSlot preset attestation.data.slot).toNat +
        preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    getAttestingIndices after attestation = getAttestingIndices state attestation :=
  let ⟨active, checked, seed⟩ := run.seedKept final fixed inRing
  getAttestingIndices_eq_of_seed active checked seed

/-- A run through the next epoch keeps the attesters of a pending attestation of its start.

The attestation's epoch is at most the start's, and the run ends at most one epoch after it. -/
theorem RunKept.getPendingAttestingIndices_eq (run : RunKept state after)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {pending : PendingAttestation preset}
    (starts : computeEpochAtSlot preset pending.data.slot ≤ getCurrentEpoch state)
    (ends : (getCurrentEpoch after).toNat ≤
      (computeEpochAtSlot preset pending.data.slot).toNat + 1) :
    getPendingAttestingIndices after pending = getPendingAttestingIndices state pending := by
  have startsNat := UInt64.le_iff_toNat_le.mp starts
  have committees : CommitteesKept (computeEpochAtSlot preset pending.data.slot) state after :=
    run.committeesKept (by omega)
      (UInt64.le_trans starts (getCurrentEpoch_le_activityFixedEpoch state)) (by omega)
  unfold getPendingAttestingIndices
  rw [committees pending.data.slot pending.data.index rfl]

/-- A run keeps the committees of an epoch, and their count per slot.

The count needs no bound beyond those the committees need. -/
theorem RunKept.committees_count (run : RunKept state after) {epoch : Epoch}
    (final : epoch.toNat ≤ (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    (fixed : epoch ≤ activityFixedEpoch state)
    (inRing : (getCurrentEpoch after).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    CommitteesKept epoch state after ∧
      getCommitteeCountPerSlot after epoch = getCommitteeCountPerSlot state epoch :=
  ⟨run.committeesKept final fixed inRing, run.active.getCommitteeCountPerSlot_eq fixed⟩

/-- Two runs from one state agree on the committees of an epoch, and on their count per slot.

The epoch must be at most the current epoch of the common state plus `MIN_SEED_LOOKAHEAD`.

It must also be at most the fixed epoch of activity of the common state.

Both runs must end before the mix that the seed of the epoch reads is written again. -/
theorem RunKept.committees_agree {common other : BeaconState preset fork}
    -- Both runs use one setting of the signature checks.
    (one : RunKept common state) (two : RunKept common other) {epoch : Epoch}
    (final : epoch.toNat ≤ (getCurrentEpoch common).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    (fixed : epoch ≤ activityFixedEpoch common)
    (inRing : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (otherInRing : (getCurrentEpoch other).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    CommitteesKept epoch state other ∧
      getCommitteeCountPerSlot other epoch = getCommitteeCountPerSlot state epoch := by
  obtain ⟨keptOne, countOne⟩ := one.committees_count final fixed inRing
  obtain ⟨keptTwo, countTwo⟩ := two.committees_count final fixed otherInRing
  exact ⟨fun slot index inside => (keptTwo slot index inside).trans
    (keptOne slot index inside).symm, countTwo.trans countOne.symm⟩

end EthLib.Consensus
