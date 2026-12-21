module

public import EthLib.Consensus.Proofs.Transition.ActiveKept
public import EthLib.Consensus.Proofs.Transition.Totality.FlagWeight
public import EthLib.Consensus.Proofs.Transition.Totality.PendingBlock
public import EthLib.Consensus.Proofs.Transition.Totality.Quiet

/-!
# Proofs: participation flags are set only at active validators, along a chain

From Altair, a state records the participation flags of each validator in two epochs.

Each step of a chain keeps these flags set only at validators active at their epoch:

- An attestation sets flags only at members of a committee of its target epoch.
  - That epoch is the previous or the current one, and each member is active at it.
- A new validator gets no flag.
- At the end of an epoch the current flags move to the previous epoch, and new ones start unset.
- The upgrade to Altair sets flags only at the attesters of the pending attestations.

The upgrade needs their slots in the previous epoch, which well-formed pending attestations ensure.

The upgrade to PQ runs at the first slot of an epoch, with no current flag.

It exits unregistered validators only from the current epoch, so the previous flags stay.

Each step before it also keeps which validators are active in each epoch up to the current one.

That bounds the weight of the flags by the active balances of the two epochs.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {fork : Fork}
  {state after : BeaconState preset fork}

/-- Each validator with a flag set in an epoch is active at that epoch.

The epochs are the previous and the current one.

Before Altair a state has no flags, so it always holds. -/
def FlagsActive (state : BeaconState preset fork) : Prop :=
  ∀ altair : .altair ≤ fork, ∀ (j : Nat) (flags : ParticipationFlags) (validator : Validator),
    state.validators.data[j]? = some validator → flags ≠ 0 →
      ((state.previousEpochParticipation altair).data[j]? = some flags →
        isActiveValidator validator (getPreviousEpoch state)) ∧
      ((state.currentEpochParticipation altair).data[j]? = some flags →
        isActiveValidator validator (getCurrentEpoch state))

/-- A state with no flag set has its flags only at active validators. -/
theorem FlagsActive.of_unset
    (unset : ∀ altair : .altair ≤ fork,
      (∀ flags ∈ (state.previousEpochParticipation altair).data, flags = 0) ∧
        ∀ flags ∈ (state.currentEpochParticipation altair).data, flags = 0) :
    FlagsActive state := fun altair _ _ _ _ nonzero =>
  ⟨fun found => absurd ((unset altair).1 _ (Array.mem_of_getElem? found)) nonzero,
    fun found => absurd ((unset altair).2 _ (Array.mem_of_getElem? found)) nonzero⟩

/-! ## Frames of the flags -/

/-- A position active at an epoch holds a validator active at it. -/
private theorem isActiveValidator_of_isActiveAt {epoch : Epoch} {j : Nat} {validator : Validator}
    (present : state.validators.data[j]? = some validator)
    (active : isActiveAt state epoch j = true) : isActiveValidator validator epoch = true := by
  simpa [isActiveAt, present] using active

/-- A step after which each set flag was set at that position before, inside the registry. -/
private def FlagsFrame (state after : BeaconState preset fork) : Prop :=
  ∀ (altair : .altair ≤ fork) (j : Nat) (flags : ParticipationFlags), flags ≠ 0 →
    j < after.validators.data.size →
    ((after.previousEpochParticipation altair).data[j]? = some flags →
      (state.previousEpochParticipation altair).data[j]? = some flags ∧
        j < state.validators.data.size) ∧
    ((after.currentEpochParticipation altair).data[j]? = some flags →
      (state.currentEpochParticipation altair).data[j]? = some flags ∧
        j < state.validators.data.size)

/-- Every state is a frame of the flags to itself. -/
private theorem FlagsFrame.refl (state : BeaconState preset fork) : FlagsFrame state state :=
  fun _ _ _ _ inside => ⟨fun found => ⟨found, inside⟩, fun found => ⟨found, inside⟩⟩

/-- Two frames of the flags in a row are one. -/
private theorem FlagsFrame.trans {first second third : BeaconState preset fork}
    (one : FlagsFrame first second) (two : FlagsFrame second third) : FlagsFrame first third :=
  fun altair j flags nonzero inside =>
    ⟨fun found =>
      let ⟨middle, inside'⟩ := (two altair j flags nonzero inside).1 found
      (one altair j flags nonzero inside').1 middle,
    fun found =>
      let ⟨middle, inside'⟩ := (two altair j flags nonzero inside).2 found
      (one altair j flags nonzero inside').2 middle⟩

/-- A step that keeps each flag or zeroes it, and does not grow the registry, is a frame. -/
private theorem FlagsFrame.of_kept (flags : FlagsKeptOrZero state after)
    (le : after.validators.data.size ≤ state.validators.data.size) : FlagsFrame state after :=
  fun altair j value nonzero inside =>
    ⟨fun found => ⟨((flags altair j value).1 found).resolve_right (nonzero ∘ And.left), by omega⟩,
      fun found => ⟨((flags altair j value).2 found).resolve_right (nonzero ∘ And.left), by omega⟩⟩

/-- A step that keeps each flag or zeroes it, and keeps the sizes, is a frame of the flags. -/
private theorem FlagsFrame.of_sizes (flags : FlagsKeptOrZero state after)
    (sizes : SameSizes state after) : FlagsFrame state after :=
  .of_kept flags (Nat.le_of_eq sizes.1)

/-- A block frame that keeps the registry is a frame of the flags. -/
private theorem FlagsFrame.keep (frame : BlockFrame state after)
    (validators : after.validators = state.validators) : FlagsFrame state after :=
  .of_kept frame.flags (by rw [validators])

/-- A new validator gets no flag, and keeps the flags at the other positions. -/
private theorem flagsFrame_addValidatorToRegistry {pubkey : Cryptography.Bls.BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    {extras : DepositExtras}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount extras =
      .ok after) :
    FlagsFrame state after := by
  have pushed := addValidatorToRegistry_validators_eq_push computed
  intro altair j flags nonzero inside
  rw [pushed, Array.size_push] at inside
  obtain ⟨run, rfl⟩ := addValidatorToRegistry_ok computed
  refine ⟨fun found => ?_, fun found => ?_⟩
  · rw [show _ = _ from run.previousOk altair j] at found
    split at found
    · exact absurd (Option.some.inj found).symm nonzero
    · exact ⟨found, by omega⟩
  · rw [show _ = _ from run.currentOk altair j] at found
    split at found
    · exact absurd (Option.some.inj found).symm nonzero
    · exact ⟨found, by omega⟩

/-- The frame of the flags meets the frame laws of the steps of an epoch. -/
private theorem flagsFrameLaws : EpochFrameLaws (@FlagsFrame preset fork) where
  refl := FlagsFrame.refl
  trans := FlagsFrame.trans
  setValidatorAt := fun set found key flag le whole =>
    .of_sizes (mutatorEpochFrameLaws.setValidatorAt set found key flag le whole).flags
      (sameSizes_setValidatorAt set)
  increaseBalance := fun ok =>
    .of_sizes (frame_increaseBalance ok).flags (sameSizes_increaseBalance ok)
  decreaseBalance := fun ok =>
    .of_sizes (frame_decreaseBalance ok).flags (sameSizes_decreaseBalance ok)
  initiateValidatorExit := fun ok =>
    .of_sizes (frame_initiateValidatorExit ok).flags (sameSizes_initiateValidatorExit ok)
  addValidatorToRegistry := fun ok _ => flagsFrame_addValidatorToRegistry ok
  eth1DataVotes _ _ := .refl _
  inactivityScores _ _ := .refl _
  slashings _ _ := .refl _
  randaoMixes _ _ := .refl _
  historicalRoots _ _ := .refl _
  historicalSummaries _ _ := .refl _
  participationRecords _ := .refl _
  pendingDeposits _ _ _ := .refl _
  pendingConsolidations _ _ := .refl _
  syncCommittees _ _ _ := .refl _
  proposerLookahead _ _ := .refl _
  ptcWindow _ _ := .refl _
  aggregationWindow _ _ := .refl _

/-! ## Attestations -/

/-- Each member of a committee is active at the epoch of its slot, at its own position. -/
private theorem isActiveAt_of_getBeaconCommittee {slot : Slot} {index : CommitteeIndex}
    {committee : Array ValidatorIndex}
    (computed : getBeaconCommittee config state slot index = .ok committee)
    {member : ValidatorIndex} (mem : member ∈ committee) :
    isActiveAt state (computeEpochAtSlot preset slot) member.toNat = true := by
  have indicesOk := getActiveValidatorIndicesChecked_of_getBeaconCommittee computed
  have listed := mem_getActiveValidatorIndices_of_getBeaconCommittee computed mem
  exact isActiveAt_eq_true_iff.mpr
    ((mem_iff_of_getActiveValidatorIndicesChecked_ok indicesOk).mp listed)

/-- Setting the flags of attesters changes only the positions of the attesters. -/
private theorem foldlM_addAttesterFlags_positions {total : Gwei} {earned : List UInt64}
    {attesters : List ValidatorIndex} {participation updated : EpochParticipation preset fork}
    {numerator numerator' : Gwei}
    (computed : attesters.foldlM (addAttesterFlags state total earned) (participation, numerator) =
      .ok (updated, numerator')) (j : Nat) (flags : ParticipationFlags)
    (found : updated.data[j]? = some flags) :
    participation.data[j]? = some flags ∨ ∃ attester ∈ attesters, attester.toNat = j := by
  refine foldlM_ok_invariant_of_mem
    (fun (carried : EpochParticipation preset fork × Gwei) => ∀ j flags,
      carried.1.data[j]? = some flags →
        participation.data[j]? = some flags ∨ ∃ attester ∈ attesters, attester.toNat = j)
    (fun ⟨list, _⟩ attester ⟨list', _⟩ mem holds ok => ?_) (fun _ _ found => .inl found)
    computed j flags found
  intro position value present
  unfold addAttesterFlags at ok
  dsimp only at ok
  split at ok
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨_, _, rfl, _⟩ := ok
    dsimp only at present
    rw [Array.getElem?_set] at present
    split at present
    · exact .inr ⟨attester, mem, by assumption⟩
    · exact holds position value present
  · cases ok

/-- Each signer of an attestation is active at the epoch of its slot, at its own position. -/
theorem isActiveAt_of_getAttestingIndices {attestation : Attestation preset fork}
    {attesters : List ValidatorIndex}
    (computed : getAttestingIndices config state attestation = .ok attesters)
    {attester : ValidatorIndex} (mem : attester ∈ attesters) :
    isActiveAt state (computeEpochAtSlot preset attestation.data.slot) attester.toNat = true := by
  obtain ⟨_, _, -, committeeOk, inCommittee⟩ :=
    exists_mem_getBeaconCommittee_of_getAttestingIndices computed mem
  exact isActiveAt_of_getBeaconCommittee committeeOk inCommittee

/-- A step that keeps the registry and the slot, and sets flags only at active positions. -/
private def VoteStep (state after : BeaconState preset fork) : Prop :=
  after.validators = state.validators ∧ after.slot = state.slot ∧
    ∀ (altair : .altair ≤ fork) (j : Nat) (flags : ParticipationFlags), flags ≠ 0 →
      ((after.previousEpochParticipation altair).data[j]? = some flags →
        (state.previousEpochParticipation altair).data[j]? = some flags ∨
          isActiveAt state (getPreviousEpoch state) j = true) ∧
      ((after.currentEpochParticipation altair).data[j]? = some flags →
        (state.currentEpochParticipation altair).data[j]? = some flags ∨
          isActiveAt state (getCurrentEpoch state) j = true)

/-- Every state is a step of votes to itself. -/
private theorem VoteStep.refl (state : BeaconState preset fork) : VoteStep state state :=
  ⟨rfl, rfl, fun _ _ _ _ => ⟨.inl, .inl⟩⟩

/-- Two steps of votes in a row are one. -/
private theorem VoteStep.trans {first second third : BeaconState preset fork}
    (one : VoteStep first second) (two : VoteStep second third) : VoteStep first third := by
  obtain ⟨validators, slot, flags⟩ := one
  obtain ⟨validators', slot', flags'⟩ := two
  have active (epoch : Epoch) (j : Nat) : isActiveAt second epoch j = isActiveAt first epoch j := by
    simp only [isActiveAt, validators]
  have current : getCurrentEpoch second = getCurrentEpoch first := by
    simp only [getCurrentEpoch, slot]
  have previous : getPreviousEpoch second = getPreviousEpoch first := by
    simp only [getPreviousEpoch, current]
  refine ⟨validators'.trans validators, slot'.trans slot, fun altair j value nonzero =>
    ⟨fun found => ?_, fun found => ?_⟩⟩
  · rcases (flags' altair j value nonzero).1 found with old | fresh
    · exact (flags altair j value nonzero).1 old
    · exact .inr (by rwa [active, previous] at fresh)
  · rcases (flags' altair j value nonzero).2 found with old | fresh
    · exact (flags altair j value nonzero).2 old
    · exact .inr (by rwa [active, current] at fresh)

/-- An attestation sets flags only at its signers, who are active at its target epoch. -/
private theorem voteStep_processAttestation {attestation : Attestation preset fork}
    {parentSlot : Slot}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    VoteStep state after := by
  refine ⟨(processAttestation_registry computed).1, (frame_processAttestation computed).slot,
    fun altair j value nonzero => ?_⟩
  rw [processAttestation_of_altair altair] at computed
  obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
  have kept : run.result.previousEpochParticipation altair =
        run.raised.previousEpochParticipation altair ∧
      run.result.currentEpochParticipation altair =
        run.raised.currentEpochParticipation altair := by
    rw [run.result_writes]
    exact ⟨rfl, rfl⟩
  -- The state after the proposer reward is the state with the new flags and one balance set.
  obtain ⟨_, set⟩ := increaseBalance_ok run.raisedOk
  obtain ⟨_, raised⟩ := setBalance_ok set
  have active : ∀ attester ∈ run.attesters,
      isActiveAt state attestation.data.target.epoch attester.toNat = true := fun _ mem => by
    rw [run.slotEpochOk]
    exact isActiveAt_of_getAttestingIndices run.attestersOk mem
  have positions := foldlM_addAttesterFlags_positions run.foldedOk j value
  rw [kept.1, kept.2, raised]
  simp only [BeaconState.putBalance]
  clear kept set raised
  generalize chosen : (attestation.data.target.epoch == getCurrentEpoch state) = same
    at positions
  cases same
  · have previous : attestation.data.target.epoch = getPreviousEpoch state :=
      run.recentOk.resolve_right fun same => by simp [same] at chosen
    refine ⟨fun found => ?_, fun found => .inl found⟩
    rcases positions found with old | ⟨attester, mem, rfl⟩
    · exact .inl (by simpa using old)
    · exact .inr (previous ▸ active attester mem)
  · have current : attestation.data.target.epoch = getCurrentEpoch state := by
      simpa using chosen
    refine ⟨fun found => .inl found, fun found => ?_⟩
    rcases positions found with old | ⟨attester, mem, rfl⟩
    · exact .inl (by simpa using old)
    · exact .inr (current ▸ active attester mem)

/-! ## Activity at the epochs of the flags -/

/-- A set flag of the previous epoch, inside the registry, marks a position active at that epoch. -/
private theorem FlagsActive.previous_at (holds : FlagsActive state) {altair : .altair ≤ fork}
    {j : Nat} {flags : ParticipationFlags}
    (found : (state.previousEpochParticipation altair).data[j]? = some flags)
    (nonzero : flags ≠ 0) (inside : j < state.validators.data.size) :
    isActiveAt state (getPreviousEpoch state) j = true := by
  have present := Array.getElem?_eq_getElem inside
  simpa [isActiveAt, present] using (holds altair j flags _ present nonzero).1 found

/-- A set flag of the current epoch, inside the registry, marks a position active at that epoch. -/
private theorem FlagsActive.current_at (holds : FlagsActive state) {altair : .altair ≤ fork}
    {j : Nat} {flags : ParticipationFlags}
    (found : (state.currentEpochParticipation altair).data[j]? = some flags)
    (nonzero : flags ≠ 0) (inside : j < state.validators.data.size) :
    isActiveAt state (getCurrentEpoch state) j = true := by
  have present := Array.getElem?_eq_getElem inside
  simpa [isActiveAt, present] using (holds altair j flags _ present nonzero).2 found

/-- A position active at an epoch up to the current one stays active at it after a kept step. -/
private theorem isActiveValidator_of_activeKept {post : Fork} {other : BeaconState preset post}
    (kept : ActiveKept (activityFixedEpoch state) state other) {epoch : Epoch}
    (le : epoch ≤ getCurrentEpoch state) {j : Nat} (active : isActiveAt state epoch j = true)
    {validator : Validator} (present : other.validators.data[j]? = some validator) :
    isActiveValidator validator epoch = true := by
  have same := kept epoch (UInt64.le_trans le (getCurrentEpoch_le_activityFixedEpoch state)) j
  rw [← same] at active
  simpa [isActiveAt, present] using active

/-! ## Slots -/

/-- From Altair, an epoch moves the current flags to the previous epoch and unsets the current. -/
private theorem processEpoch_flags (altair : .altair ≤ fork)
    (computed : processEpoch config checks state = .ok after) {j : Nat}
    {flags : ParticipationFlags} (nonzero : flags ≠ 0) (inside : j < after.validators.data.size) :
    ((after.previousEpochParticipation altair).data[j]? = some flags →
      (state.currentEpochParticipation altair).data[j]? = some flags ∧
        j < state.validators.data.size) ∧
    (after.currentEpochParticipation altair).data[j]? ≠ some flags := by
  rw [processEpoch_of_altair altair] at computed
  obtain ⟨justified, rooted, justifiedOk, head, tail⟩ :=
    flagsFrameLaws.processEpochAltair_rotationSplit (fun _ ok => by
      rw [processBuilderPendingPayments_eq ok]
      exact FlagsFrame.refl _) computed
  have keeps := processJustificationAndFinalization_keeps justifiedOk
  have first : FlagsFrame state justified :=
    .of_sizes (FlagsKeptOrZero.of_eq keeps.2.2.2.2.2.2.2.2.1 keeps.2.2.2.2.2.2.2.2.2)
      (sameSizes_processJustificationAndFinalization justifiedOk)
  refine ⟨fun found => ?_, fun found => ?_⟩
  · obtain ⟨rotated, inside'⟩ := (tail altair j flags nonzero inside).1 found
    rw [processParticipationFlagUpdates_previous] at rotated
    obtain ⟨rooted', inside''⟩ := (head altair j flags nonzero inside').2 rotated
    exact (first altair j flags nonzero inside'').2 rooted'
  · obtain ⟨rotated, -⟩ := (tail altair j flags nonzero inside).2 found
    rw [processParticipationFlagUpdates_current, Array.getElem?_replicate] at rotated
    split at rotated
    · exact nonzero (Option.some.inj rotated).symm
    · cases rotated

/-! ## Blocks -/

/-- A block frame that keeps the registry keeps the slot and activity. -/
private theorem activeStep_keep {state after : BeaconState preset fork}
    (frame : BlockFrame state after) (validators : after.validators = state.validators) :
    ActiveStep state after :=
  ActiveStep.of_validators (congrArg (·.data) validators) frame.slot

/-- The steps of a block before its operations are a frame of the flags. -/
private theorem flagsFrame_operationsInput {block : BeaconBlock preset fork}
    {input : BeaconState preset fork}
    (started : OperationsInput config checks engine state block input) :
    FlagsFrame state input :=
  started.step_of FlagsFrame FlagsFrame.refl FlagsFrame.trans
    (fun _ ok => processParentExecutionPayload_step_of FlagsFrame FlagsFrame.refl
      FlagsFrame.trans FlagsFrame.keep (flagsFrameLaws.processWithdrawalRequest FlagsFrame.keep)
      (flagsFrameLaws.processConsolidationRequest FlagsFrame.keep)
      flagsFrameLaws.processVoluntaryExitRequest ok)
    (fun ok => .of_sizes (frame_processBlockHeader ok).flags (sameSizes_processBlockHeader ok))
    (fun _ ok => processBlockExecution_step_of FlagsFrame FlagsFrame.refl FlagsFrame.trans
      FlagsFrame.keep (flagsFrameLaws.processWithdrawals FlagsFrame.keep) ok)
    (fun ok => .of_sizes (frame_processRandao ok).flags (sameSizes_processRandao ok))
    (fun _ ok => .of_sizes (frame_processEth1Data ok).flags (sameSizes_processEth1Data ok))

/-- The steps of a block before its operations keep the slot and activity. -/
theorem activeStep_operationsInput {block : BeaconBlock preset fork}
    {input : BeaconState preset fork}
    (started : OperationsInput config checks engine state block input) :
    ActiveStep state input :=
  started.step_of ActiveStep ActiveStep.refl ActiveStep.trans
    (fun _ ok => processParentExecutionPayload_step_of ActiveStep ActiveStep.refl
      ActiveStep.trans activeStep_keep activeStep_processWithdrawalRequest
      activeStep_processConsolidationRequest activeStep_processVoluntaryExitRequest ok)
    activeStep_processBlockHeader (fun _ ok => activeStep_processBlockExecution ok)
    activeStep_processRandao (fun _ ok => activeStep_processEth1Data ok)

/-- Flags set only at active validators keep their weight within the active balances. -/
theorem FlagsWithinActive.of_flagsActive (holds : FlagsActive state) : FlagsWithinActive state :=
  FlagsWithinActive.of_active
    (fun altair j flags found nonzero validator present =>
      (holds altair j flags validator present nonzero).1 found)
    (fun altair j flags found nonzero validator present =>
      (holds altair j flags validator present nonzero).2 found)

/-- One slot keeps the flags set only at active validators.

At the end of an epoch the current flags become the previous ones, and the current ones start unset.

The validators active at the epoch that ends stay active at it. -/
theorem FlagsActive.of_advanceSlot (holds : FlagsActive state)
    (computed : advanceSlot config checks state = .ok after) : FlagsActive after := by
  have kept := activeKept_advanceSlot computed
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have epochOk := run.epochedOk
  rw [cachedEq] at epochOk
  intro altair j flags validator present nonzero
  have inside : j < run.epoched.validators.data.size := (Array.getElem?_eq_some_iff.mp present).1
  obtain ⟨boundary, epochOk⟩ | ⟨notBoundary, same⟩ := processEpochIfLastSlot_cases epochOk
  · -- The new previous epoch is the epoch that ends.
    have previous : getPreviousEpoch run.result = getCurrentEpoch state := by
      apply UInt64.toNat_inj.mp
      rw [getPreviousEpoch_toNat, getCurrentEpoch_toNat, getCurrentEpoch_toNat]
      exact (congrArg (· - 1) (nextSlot_epoch_of_boundary run.next_toNat boundary)).trans
        (Nat.add_sub_cancel _ _)
    obtain ⟨moved, unset⟩ := processEpoch_flags altair epochOk nonzero inside
    refine ⟨fun found => ?_, fun found => absurd found unset⟩
    obtain ⟨old, inside'⟩ := moved found
    rw [previous]
    exact isActiveValidator_of_activeKept kept (UInt64.le_refl _)
      (holds.current_at old nonzero inside') present
  · rw [AdvanceSlotRun.result, same] at present ⊢
    have epoch : computeEpochAtSlot preset run.next = computeEpochAtSlot preset state.slot := by
      unfold computeEpochAtSlot
      rw [← UInt64.toNat_inj, UInt64.toNat_div, UInt64.toNat_div]
      exact nextSlot_epoch_of_inside run.next_toNat notBoundary
    have := holds altair j flags validator present nonzero
    simp only [getPreviousEpoch, getCurrentEpoch] at this ⊢
    rw [epoch]
    exact this

/-- A block keeps the flags set only at active validators.

Its attestations set flags only at members of a committee of the previous or the current epoch. -/
theorem FlagsActive.of_processBlock {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} (holds : FlagsActive state)
    (computed : processBlock config checks engine state block = .ok after) : FlagsActive after := by
  obtain ⟨run, processed⟩ := processBlock_ok computed
  have started := OperationsInput.of_run run.input
  obtain ⟨proposersDone, slashingsDone, attested, proposersOk, slashingsOk, attestedOk, rest⟩ :=
    processOperations_folds_of FlagsFrame FlagsFrame.refl FlagsFrame.trans
      (flagsFrameLaws.processDeposit FlagsFrame.keep) flagsFrameLaws.processVoluntaryExit
      flagsFrameLaws.processBlsToExecutionChange
      (flagsFrameLaws.processExecutionRequests FlagsFrame.keep) run.operatedOk
  -- Before the attestations: a frame of the flags that keeps activity.
  have headFrame : FlagsFrame state slashingsDone :=
    (flagsFrame_operationsInput started).trans <|
      (flagsFrameLaws.foldlM (fun _ _ _ ok => .of_sizes (frame_processProposerSlashing ok).flags
        (sameSizes_processProposerSlashing ok)) proposersOk).trans <|
      flagsFrameLaws.foldlM (fun _ _ _ ok => .of_sizes (frame_processAttesterSlashing ok).flags
        (sameSizes_processAttesterSlashing ok)) slashingsOk
  have headActive : ActiveStep state slashingsDone :=
    (activeStep_operationsInput started).trans <|
      (foldlM_ok_rel ActiveStep ActiveStep.refl ActiveStep.trans
        (fun _ _ _ ok => activeStep_processProposerSlashing ok) proposersOk).trans <|
      foldlM_ok_rel ActiveStep ActiveStep.refl ActiveStep.trans
        (fun _ _ _ ok => activeStep_processAttesterSlashing ok) slashingsOk
  -- The attestations set flags only at active positions.
  have votes : VoteStep slashingsDone attested :=
    foldlM_ok_rel VoteStep VoteStep.refl VoteStep.trans
      (fun _ _ _ ok => voteStep_processAttestation ok) attestedOk
  -- After them: a frame of the flags.
  have tailFrame : FlagsFrame attested after := rest.trans <| by
    rw [processed]
    exact run.syncedStep_of FlagsFrame FlagsFrame.refl fun _ synced =>
      flagsFrameLaws.processSyncAggregate synced
  have kept := activeKept_processBlock computed
  have slot := (frame_processBlock computed).slot
  have current : getCurrentEpoch after = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slot]
  have previous : getPreviousEpoch after = getPreviousEpoch state := by
    simp only [getPreviousEpoch, current]
  have headCurrent : getCurrentEpoch slashingsDone = getCurrentEpoch state := by
    simp only [getCurrentEpoch, headActive.1]
  have headPrevious : getPreviousEpoch slashingsDone = getPreviousEpoch state := by
    simp only [getPreviousEpoch, headCurrent]
  have headKept (epoch : Epoch) (le : epoch ≤ getCurrentEpoch state) (j : Nat) :
      isActiveAt slashingsDone epoch j = isActiveAt state epoch j :=
    headActive.2 epoch (UInt64.le_trans le (getCurrentEpoch_le_activityFixedEpoch state)) j
  have sizes : attested.validators.data.size = slashingsDone.validators.data.size := by
    rw [votes.1]
  intro altair j flags validator present nonzero
  have inside : j < after.validators.data.size := (Array.getElem?_eq_some_iff.mp present).1
  refine ⟨fun found => ?_, fun found => ?_⟩
  · rw [previous]
    refine isActiveValidator_of_activeKept kept (getPreviousEpoch_le state) ?_ present
    obtain ⟨found', inside'⟩ := (tailFrame altair j flags nonzero inside).1 found
    rcases (votes.2.2 altair j flags nonzero).1 found' with old | fresh
    · obtain ⟨old', inside''⟩ := (headFrame altair j flags nonzero (sizes ▸ inside')).1 old
      exact holds.previous_at old' nonzero inside''
    · rwa [headPrevious, headKept _ (getPreviousEpoch_le state)] at fresh
  · rw [current]
    refine isActiveValidator_of_activeKept kept (UInt64.le_refl _) ?_ present
    obtain ⟨found', inside'⟩ := (tailFrame altair j flags nonzero inside).2 found
    rcases (votes.2.2 altair j flags nonzero).2 found' with old | fresh
    · obtain ⟨old', inside''⟩ := (headFrame altair j flags nonzero (sizes ▸ inside')).2 old
      exact holds.current_at old' nonzero inside''
    · rwa [headCurrent, headKept _ (UInt64.le_refl _)] at fresh

/-! ## Upgrades -/

/-- Equal lists keep each flag. -/
private theorem kept_of_eq {xs ys : Array ParticipationFlags} (same : ys = xs) :
    ∀ (i : Nat) flags, ys[i]? = some flags → xs[i]? = some flags ∨ flags = 0 :=
  fun _ _ found => .inl (same ▸ found)

/-- An upgrade that keeps the slot, activity, and each flag or a zero keeps the flags active. -/
private theorem FlagsActive.of_upgrade
    -- A state `other` at a fork `post`.
    {post : Fork} {other : BeaconState preset post}
    -- The flags of `state` are set only at active validators.
    (holds : FlagsActive state)
    -- The fork of `state` is Altair or later.
    (altair : .altair ≤ fork)
    -- The two states agree on activity in each epoch up to the fixed epoch of `state`.
    (kept : ActiveKept (activityFixedEpoch state) state other)
    -- The slot stays.
    (slot : other.slot = state.slot)
    -- The registry of `other` has at most as many validators as that of `state`.
    (le : other.validators.data.size ≤ state.validators.data.size)
    -- Each flag of the previous epoch in `other` is that of `state`, or zero.
    (previous : ∀ altair' : .altair ≤ post, ∀ (i : Nat) flags,
      (other.previousEpochParticipation altair').data[i]? = some flags →
        (state.previousEpochParticipation altair).data[i]? = some flags ∨ flags = 0)
    -- Each flag of the current epoch in `other` is that of `state`, or zero.
    (current : ∀ altair' : .altair ≤ post, ∀ (i : Nat) flags,
      (other.currentEpochParticipation altair').data[i]? = some flags →
        (state.currentEpochParticipation altair).data[i]? = some flags ∨ flags = 0) :
    -- The flags of `other` are set only at active validators.
    FlagsActive other := by
  have currentEq : getCurrentEpoch other = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slot]
  have previousEq : getPreviousEpoch other = getPreviousEpoch state := by
    simp only [getPreviousEpoch, currentEq]
  intro altair' j flags validator present nonzero
  have inside : j < state.validators.data.size :=
    Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp present).1 le
  refine ⟨fun found => ?_, fun found => ?_⟩
  · rw [previousEq]
    exact isActiveValidator_of_activeKept kept (getPreviousEpoch_le state)
      (holds.previous_at ((previous altair' j flags found).resolve_right nonzero) nonzero inside)
      present
  · rw [currentEq]
    exact isActiveValidator_of_activeKept kept (UInt64.le_refl _)
      (holds.current_at ((current altair' j flags found).resolve_right nonzero) nonzero inside)
      present

/-- Each signer of a pending attestation is active at the epoch of its slot, at its position. -/
theorem isActiveAt_of_getPendingAttestingIndices {attestation : PendingAttestation preset}
    {attesters : List ValidatorIndex}
    (computed : getPendingAttestingIndices config state attestation = .ok attesters)
    {attester : ValidatorIndex} (mem : attester ∈ attesters) :
    isActiveAt state (computeEpochAtSlot preset attestation.data.slot) attester.toNat = true := by
  simp only [getPendingAttestingIndices, bind_ok_iff] at computed
  obtain ⟨_, committeeOk, listedOk⟩ := computed
  exact isActiveAt_of_getBeaconCommittee committeeOk (mem_of_committeeAttesters listedOk mem)

/-- A translated attestation sets flags of the previous epoch only at its signers. -/
private theorem translateAttestation_positions
    -- At Altair or later, a pending attestation.
    {altair : .altair ≤ fork}
    {attestation : PendingAttestation preset}
    -- Its translation into flags takes `state` to `after`.
    (computed : translateAttestation config state altair attestation = .ok after)
    -- A position and its flags.
    {j : Nat}
    {flags : ParticipationFlags}
    -- The previous epoch of `after` holds those flags at that position.
    (found : (after.previousEpochParticipation altair).data[j]? = some flags) :
    -- The previous epoch of `state` already held them there.
    (state.previousEpochParticipation altair).data[j]? = some flags ∨
      -- Or the signers of the attestation are computed, and one of them is at that position.
      ∃ attesters, getPendingAttestingIndices config state attestation = .ok attesters ∧
        ∃ attester ∈ attesters, attester.toNat = j := by
  simp only [translateAttestation, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨_, -, attesters, attestersOk, participation, folded, rfl⟩ := computed
  have positions := foldlM_ok_invariant_of_mem
    (fun (list : EpochParticipation preset fork) => ∀ j flags, list.data[j]? = some flags →
      (state.previousEpochParticipation altair).data[j]? = some flags ∨
        ∃ attester ∈ attesters, attester.toNat = j)
    (fun list attester list' mem holds step => by
      split at step
      · cases step
        intro position value present
        dsimp only at present
        rw [Array.getElem?_set] at present
        split at present
        · exact .inr ⟨attester, mem, by assumption⟩
        · exact holds position value present
      · cases step)
    (fun _ _ present => .inl present) folded j flags found
  rcases positions with old | ⟨attester, mem, place⟩
  · exact .inl old
  · exact .inr ⟨attesters, liftAccessor_ok.mp attestersOk, attester, mem, place⟩

/-- The upgrade to Altair sets flags only at active signers of previous pending attestations. -/
private theorem flagsActive_upgradeToAltair
    -- A Phase 0 state, and two Altair states.
    {pre : BeaconState preset .phase0}
    {middle post : BeaconState preset .altair}
    -- The pending attestations of `pre` are well formed.
    (wellFormed : PendingWellFormed pre)
    -- Translating the previous pending attestations, from the carried fields, gives `middle`.
    (folded : (pre.previousEpochAttestations (by decide)).data.toList.foldlM
      (fun state attestation => translateAttestation config state (by decide) attestation)
      (carryFields config .altair pre (by decide) (by decide)) = .ok middle)
    -- The registry of `post` is that of `middle`.
    (validators : post.validators = middle.validators)
    -- The slot of `post` is that of `pre`.
    (slot : post.slot = pre.slot)
    -- The flags of the previous epoch of `post` are those of `middle`.
    (previous : post.previousEpochParticipation = middle.previousEpochParticipation)
    -- The flags of the current epoch of `post` are those of `middle`.
    (current : post.currentEpochParticipation = middle.currentEpochParticipation) :
    -- The flags of `post` are set only at active validators.
    FlagsActive post := by
  obtain ⟨zeros, zeros', -⟩ := carryFields_of_lt_altair (config := config) (post := .altair) pre
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨participation, rfl, -⟩ := foldlM_translateAttestation folded
  have epochs := (wellFormed (by decide)).1
  obtain ⟨-, -, translated⟩ := foldlM_ok_invariant_of_mem
    (fun (step : BeaconState preset .altair) =>
      step.validators = (carryFields config .altair pre (by decide) (by decide)).validators ∧
      step.slot = (carryFields config .altair pre (by decide) (by decide)).slot ∧
      ∀ j flags, flags ≠ 0 →
        (step.previousEpochParticipation (by decide)).data[j]? = some flags →
          isActiveAt (carryFields config .altair pre (by decide) (by decide))
            (getPreviousEpoch pre) j = true)
    (fun step attestation next mem ⟨validatorsEq, slotEq, flagged⟩ ok => by
      have positions := fun j flags => translateAttestation_positions (j := j) (flags := flags) ok
      obtain ⟨_, rfl, -⟩ := translateAttestation_spec ok
      refine ⟨validatorsEq, slotEq, fun j flags nonzero found => ?_⟩
      rcases positions j flags found with old | ⟨attesters, attestersOk, attester, chosen, rfl⟩
      · exact flagged j flags nonzero old
      · have active := isActiveAt_of_getPendingAttestingIndices attestersOk chosen
        rw [(epochs attestation (Array.mem_toList_iff.mp mem)).1] at active
        simpa only [isActiveAt, validatorsEq] using active)
    ⟨rfl, rfl, fun j flags nonzero found => by
      rw [show _ = _ from zeros, Array.getElem?_replicate] at found
      split at found
      · exact absurd (Option.some.inj found).symm nonzero
      · cases found⟩
    folded
  have previousEq : getPreviousEpoch post = getPreviousEpoch pre := by
    simp only [getPreviousEpoch, getCurrentEpoch, slot]
  intro altair j flags validator present nonzero
  refine ⟨fun found => ?_, fun found => ?_⟩
  · rw [previousEq]
    rw [previous] at found
    refine isActiveValidator_of_isActiveAt present ?_
    simpa only [isActiveAt, validators] using translated j flags nonzero found
  · rw [current] at found
    rw [show _ = _ from zeros', Array.getElem?_replicate] at found
    split at found
    · exact absurd (Option.some.inj found).symm nonzero
    · cases found

/-- A validator active at an epoch before the current one is still active then after the PQ upgrade.

The upgrade keeps its activation epoch, and lowers its exit epoch to the current epoch at most. -/
private theorem PqMigrated.active_of_lt {pre : BeaconState preset .hegota} {index : ValidatorIndex}
    {validator migrated : Validator} (holds : PqMigrated config pre index validator migrated)
    {epoch : Epoch} (before : epoch < getCurrentEpoch pre)
    (active : isActiveValidator validator epoch = true) :
    isActiveValidator migrated epoch = true := by
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active ⊢
  unfold PqMigrated at holds
  split at holds
  · subst holds
    exact active
  · obtain ⟨-, rfl⟩ := holds
    refine ⟨active.1, ?_⟩
    show epoch < min validator.exitEpoch (getCurrentEpoch pre)
    rw [UInt64.min_def]
    split
    · exact active.2
    · exact before

/-- The upgrade to PQ keeps the flags set only at active validators.

No flag of the current epoch may be set, and the current epoch must not be the first.

A validator without a PQ registration exits by the current epoch, so it is not active then. -/
private theorem FlagsActive.of_upgradeToPq {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} (holds : FlagsActive pre) (quiet : QuietCurrent pre)
    (started : 0 < (getCurrentEpoch pre).toNat) (computed : upgradeToPq config pre = .ok after) :
    FlagsActive after := by
  have size := upgradeToPq_validators_size computed
  obtain ⟨_, _, _, _, _, -, -, -, -, -, same⟩ := upgradeToPq_ok_iff.mp computed
  have slot : after.slot = pre.slot := by rw [same]; rfl
  have previousEq : getPreviousEpoch after = getPreviousEpoch pre := by
    simp only [getPreviousEpoch, getCurrentEpoch, slot]
  have previousData : ∀ altair : .altair ≤ Fork.pq, (after.previousEpochParticipation altair).data =
      (pre.previousEpochParticipation (by decide)).data := fun _ => by rw [same]; rfl
  have currentData : ∀ altair : .altair ≤ Fork.pq, (after.currentEpochParticipation altair).data =
      (pre.currentEpochParticipation (by decide)).data := fun _ => by rw [same]; rfl
  intro altair j flags migrated present nonzero
  refine ⟨fun found => ?_, fun found => ?_⟩
  · -- A flag of the previous epoch was set before, at a validator active then.
    rw [previousData] at found
    have inside : j < pre.validators.data.size := by
      have := (Array.getElem?_eq_some_iff.mp present).1
      omega
    have old := Array.getElem?_eq_getElem inside
    obtain ⟨other, read, migratedHolds⟩ := upgradeToPq_validator computed old
    rw [present, Option.some.injEq] at read
    subst read
    have active := (holds (by decide) j flags _ old nonzero).1 found
    rw [previousEq]
    refine migratedHolds.active_of_lt ?_ active
    -- The previous epoch is one before the current one, which is not the first.
    apply UInt64.lt_iff_toNat_lt.mpr
    have := getPreviousEpoch_toNat pre
    omega
  · -- No flag of the current epoch is set.
    rw [currentData] at found
    exact absurd (quiet.2 (by decide) flags (Array.mem_of_getElem? found)) nonzero

/-- An upgrade keeps the flags set only at active validators.

The upgrade to Altair sets flags only at the attesters of the previous-epoch pending attestations.

The pending attestations must be well formed, which puts their slots in the previous epoch.

The upgrade to PQ exits each unregistered validator by the current epoch.

When the upgrade reaches PQ, no flag of the current epoch may be set.

Then the current epoch must not be the first. -/
theorem FlagsActive.of_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (holds : FlagsActive pre.state) (wellFormed : PendingWellFormed pre.state)
    (computed : upgradeNext config checks pre = .ok post)
    (crossing : .pq ≤ post.val.fork →
      QuietCurrent pre.state ∧ 0 < (getCurrentEpoch pre.state).toNat) :
    FlagsActive post.val.state := by
  by_cases late : .pq ≤ post.val.fork
  · -- Only the upgrade from Heze reaches PQ.
    obtain ⟨quiet, started⟩ := crossing late
    have next := upgradeNext_fork computed
    obtain ⟨fork, pre⟩ := pre
    cases fork
    case hegota =>
      simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
      obtain ⟨_, upgraded, rfl⟩ := computed
      exact holds.of_upgradeToPq quiet started upgraded
    all_goals simp only [Config.nextConsensusFork, Option.map_some, Option.map_none,
      Option.some.injEq, reduceCtorEq] at next
    all_goals exact absurd (next ▸ late) (by decide)
  have early : post.val.fork < .pq := Nat.lt_of_not_le late
  have kept := activeKept_upgradeNext computed early
  have slot := (upgradeFrame_upgradeNext computed).slot
  obtain ⟨fork, pre⟩ := pre
  cases fork with
  | phase0 =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨after, afterOk, rfl⟩ := computed
    obtain ⟨middle, folded, _, rfl⟩ := upgradeToAltair_ok afterOk
    exact flagsActive_upgradeToAltair wellFormed folded rfl slot rfl rfl
  | altair =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact holds.of_upgrade (show Fork.altair ≤ .altair by decide) kept slot
      (Nat.le_refl _) (fun _ => kept_of_eq rfl)
      (fun _ => kept_of_eq rfl)
  | bellatrix =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact holds.of_upgrade (show Fork.altair ≤ .bellatrix by decide) kept slot
      (Nat.le_refl _) (fun _ => kept_of_eq rfl)
      (fun _ => kept_of_eq rfl)
  | shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact holds.of_upgrade (show Fork.altair ≤ .shapella by decide) kept slot
      (Nat.le_refl _) (fun _ => kept_of_eq rfl)
      (fun _ => kept_of_eq rfl)
  | dencun =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨after, afterOk, rfl⟩ := computed
    have sizes := (upgradeToElectra_spec afterOk).1
    simp only [upgradeToElectra, bind_ok_iff] at afterOk
    obtain ⟨_, -, _, -, _, -, _, -, middle, queued, compounded⟩ := afterOk
    -- Both folds keep each flag or zero it.
    have frame := (BlockFrame.foldlM (fun _ _ _ ok => frame_queuePreActivation ok) queued).trans
      (BlockFrame.foldlM (fun _ _ _ ok => frame_queueCompoundingExcess ok) compounded)
    exact holds.of_upgrade (show Fork.altair ≤ .dencun by decide) kept slot
      (Nat.le_of_eq sizes)
      (fun _ i flags found => ((frame.flags (by decide) i flags).1 found).imp_right And.left)
      (fun _ i flags found => ((frame.flags (by decide) i flags).2 found).imp_right And.left)
  | pectra =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨after, afterOk, rfl⟩ := computed
    have validators := (upgradeToFulu_spec afterOk).1
    simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at afterOk
    obtain ⟨_, -, rfl⟩ := afterOk
    exact holds.of_upgrade (show Fork.altair ≤ .pectra by decide) kept slot
      (Nat.le_of_eq (by rw [validators]))
      (fun _ => kept_of_eq rfl) (fun _ => kept_of_eq rfl)
  | fusaka =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨after, afterOk, rfl⟩ := computed
    have validators := (upgradeToGloas_spec afterOk).1
    unfold upgradeToGloas at afterOk
    obtain ⟨_, -, rest⟩ := bind_ok_iff.mp afterOk
    obtain ⟨_, -, onboarded⟩ := bind_ok_iff.mp rest
    obtain ⟨⟨_, _, rfl⟩, -⟩ := onboardBuildersFromPendingDeposits_spec onboarded
    exact holds.of_upgrade (show Fork.altair ≤ .fusaka by decide) kept slot
      (Nat.le_of_eq (by rw [validators]))
      (fun _ => kept_of_eq rfl) (fun _ => kept_of_eq rfl)
  | glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨after, afterOk, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp afterOk
    have lists := upgradeHezeFields_lists (config := config) pre
    exact holds.of_upgrade (show Fork.altair ≤ .glamsterdam by decide) kept slot
      (Nat.le_of_eq (by rw [lists.1]))
      (fun _ => kept_of_eq lists.2.2.1) (fun _ => kept_of_eq lists.2.2.2.1)
  | hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, -, rfl⟩ := computed
    exact absurd early (Nat.lt_irrefl _)
  | _ => cases computed

/-- The upgrades due at a slot keep the flags set only at active validators.

The pending attestations before them must be well formed.

When they cross into PQ, no flag of the current epoch may be set.

Then the current epoch must not be the first. -/
theorem FlagsActive.of_processUpgrades {forked after : ForkedBeaconState preset}
    (holds : FlagsActive forked.state) (wellFormed : PendingWellFormed forked.state)
    (computed : processUpgrades config checks forked = .ok after)
    (crossing : forked.fork < .pq → .pq ≤ after.fork →
      QuietCurrent forked.state ∧ 0 < (getCurrentEpoch forked.state).toNat) :
    FlagsActive after.state := by
  by_cases crossed : forked.fork < .pq ∧ .pq ≤ after.fork
  · -- Each upgrade keeps the slot and the absence of current flags.
    obtain ⟨quiet, started⟩ := crossing crossed.1 crossed.2
    refine (processUpgrades_induction
      (property := fun upgraded => FlagsActive upgraded.state ∧
        PendingWellFormed upgraded.state ∧ QuietCurrent upgraded.state ∧
        upgraded.state.slot = forked.state.slot)
      (fun held stepOk => ⟨held.1.of_upgradeNext held.2.1 stepOk fun _ => ⟨held.2.2.1, ?_⟩,
        PendingWellFormed.of_altair (upgradeNext_altair stepOk).1 _,
        (upgradeNext_quiet stepOk).1 held.2.2.1,
        (upgradeFrame_upgradeNext stepOk).slot.trans held.2.2.2⟩)
      ⟨holds, wellFormed, quiet, rfl⟩ computed).1
    simpa only [getCurrentEpoch, held.2.2.2] using started
  · have within : PqUncrossed forked.fork after.fork := by
      unfold PqUncrossed
      by_cases early : forked.fork < .pq
      · exact .inl (Nat.lt_of_not_le fun late => crossed ⟨early, late⟩)
      · exact .inr (Nat.le_of_not_lt early)
    exact (processUpgrades_induction_within
      (property := fun forked => FlagsActive forked.state ∧ PendingWellFormed forked.state)
      (fun held stepOk early => ⟨held.1.of_upgradeNext held.2 stepOk
          fun late => absurd late (Nat.not_le_of_lt early),
        PendingWellFormed.of_altair (upgradeNext_altair stepOk).1 _⟩)
      ⟨holds, wellFormed⟩ computed within).1

/-- One step of a chain keeps the flags set only at active validators.

The pending attestations of the state before must be well formed. -/
theorem ChainStep.flagsActive {forked after : ForkedBeaconState preset}
    (step : ChainStep config checks forked after) (holds : FlagsActive forked.state)
    (wellFormed : PendingWellFormed forked.state) :
    FlagsActive after.state := by
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    refine FlagsActive.of_processUpgrades (forked := ⟨_, advanced⟩)
      (holds.of_advanceSlot advancedOk) (wellFormed.of_advanceSlot advancedOk) upgraded
      fun early late => ?_
    -- An upgrade ran, so the slot reached is the first of its epoch.
    have due : upgradeDue config ⟨forked.fork, advanced⟩ = true := by
      by_contra notDue
      rw [processUpgrades] at upgraded
      simp only [Bool.not_eq_true] at notDue
      simp only [notDue, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq] at upgraded
      subst upgraded
      exact absurd late (Nat.not_le_of_lt early)
    have first : advanced.slot.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 := by
      unfold upgradeDue at due
      simp only [Bool.and_eq_true, beq_iff_eq] at due
      rw [← UInt64.toNat_mod, due.1]
      rfl
    -- The slot before was the last of the epoch before, so the slot ran an epoch.
    have slotNext := advanceSlot_slot advancedOk
    have crossedEpoch : (getCurrentEpoch forked.state).toNat <
        (getCurrentEpoch advanced).toNat := by
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, slotNext]
      rw [slotNext] at first
      have positive : 0 < preset.SLOTS_PER_EPOCH.toNat :=
        Nat.pos_of_ne_zero fun zero => by simp [zero] at first
      rw [Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero first)]
      exact Nat.lt_succ_self _
    exact ⟨advanceSlot_quietCurrent_of_lt advancedOk crossedEpoch,
      Nat.lt_of_le_of_lt (Nat.zero_le _) crossedEpoch⟩
  | block _ _ _ computed =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps computed
    exact holds.of_processBlock blockRun.processedOk

/-- A run of steps of a chain keeps the pending attestations well formed.

The least inclusion delay must be positive; it is one slot on mainnet and minimal.

The Phase 0 beacon chain specification sets one slot on mainnet, §Presets, Time parameters.

The minimal Phase 0 preset sets the same value. -/
theorem pendingWellFormed_of_chainSteps
    (delay : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    (wellFormed : PendingWellFormed first.state) : PendingWellFormed last.state := by
  induction steps with
  | refl => exact wellFormed
  | tail _ step held =>
    cases step with
    | slot computed =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
      exact (held.of_advanceSlot advancedOk).of_processUpgrades upgraded
    | block _ _ _ computed =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps computed
      exact held.of_processBlock delay blockRun.processedOk

/-- A run of steps of a chain keeps the flags set only at active validators.

The pending attestations at its start must be well formed.

The least inclusion delay must be positive; it is one slot on mainnet and minimal.

The Phase 0 beacon chain specification sets one slot on mainnet, §Presets, Time parameters.

The minimal Phase 0 preset sets the same value. -/
theorem flagsActive_of_chainSteps (delay : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    (holds : FlagsActive first.state) (wellFormed : PendingWellFormed first.state) :
    FlagsActive last.state := by
  induction steps with
  | refl => exact holds
  | tail before step held =>
    exact step.flagsActive held (pendingWellFormed_of_chainSteps delay before wellFormed)

end EthLib.Consensus
