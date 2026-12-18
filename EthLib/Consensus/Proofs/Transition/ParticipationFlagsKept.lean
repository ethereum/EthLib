module

public import EthLib.Consensus.Proofs.Transition.TargetFlags
public import EthLib.Consensus.Proofs.Transition.Invariants
import EthLib.Consensus.Proofs.Transition.BlockRewards
import EthLib.Consensus.Proofs.Transition.Totality.SupplyBlock

/-!
# Proofs: a block keeps the target flags it finds

From Altair the state keeps one byte of flags for each validator, in each of two epochs.

A block never clears the timely target flag of a validator that the registry held before it.

Its attestations only add flags.

Its deposits keep the flags below the old size of the registry, and its other steps keep both lists.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-! ## Flags kept forward -/

/-- One flag of one attester keeps each flag already set. -/
private theorem addFlagReward_keeps {total : Gwei} {earned : List UInt64}
    {index : ValidatorIndex} {flags flags' : ParticipationFlags} {numerator numerator' : Gwei}
    {flag kept : Fin PARTICIPATION_FLAG_WEIGHTS.length}
    (computed :
      addFlagReward state total earned index (flags, numerator) flag = .ok (flags', numerator'))
    (set : hasFlag flags kept.val.toUInt64 = true) :
    hasFlag flags' kept.val.toUInt64 = true := by
  unfold addFlagReward at computed
  dsimp only at computed
  split at computed
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨_, _, _, _, _, _, rfl, _⟩ := computed
    by_cases same : flag = kept
    · subst same
      exact hasFlag_addFlag flags _
    · exact (hasFlag_addFlag_of_ne flags (other := kept) (Ne.symm same)).trans set
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, _⟩ := computed
    exact set

/-- One attester keeps the size of the list of flags and each flag already set. -/
theorem addAttesterFlags_keeps {total : Gwei} {earned : List UInt64}
    {index : ValidatorIndex} {participation updated : EpochParticipation preset fork}
    -- The numerator before and after the attester.
    {numerator numerator' : Gwei}
    -- Setting the flags of one attester takes `participation` to `updated`.
    (computed :
      addAttesterFlags state total earned (participation, numerator) index =
        .ok (updated, numerator')) :
    -- The list of flags keeps its size.
    updated.data.size = participation.data.size ∧
      -- At any position, each flag of a known weight already set stays set.
      ∀ (position : Nat) (kept : Fin PARTICIPATION_FLAG_WEIGHTS.length),
        hasFlag ((participation.data[position]?).getD 0) kept.val.toUInt64 = true →
          hasFlag ((updated.data[position]?).getD 0) kept.val.toUInt64 = true := by
  unfold addAttesterFlags at computed
  dsimp only at computed
  split at computed
  · rename_i inside
    simp only [bind_ok_iff] at computed
    obtain ⟨⟨flags, _⟩, fold, final⟩ := computed
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at final
    obtain ⟨rfl, _⟩ := final
    refine ⟨by simp, fun position kept set => ?_⟩
    by_cases same : index.toNat = position
    · subst same
      rw [Array.getElem?_eq_getElem inside, Option.getD_some] at set
      have byte : hasFlag flags kept.val.toUInt64 = true :=
        foldlM_ok_invariant (fun step => hasFlag step.1 kept.val.toUInt64 = true)
          (fun ⟨_, _⟩ _ ⟨_, _⟩ holds step => addFlagReward_keeps step holds) set fold
      simpa [inside] using byte
    · simpa [Array.getElem?_set, same] using set
  · cases computed

/-- From Altair, an attestation keeps each flag of both epochs. -/
private theorem processAttestationAltair_keepsFlag {attestation : Attestation preset fork}
    -- The fork is Altair or later.
    {altair : .altair ≤ fork} {parentSlot : Slot}
    -- The attestation, read with the parent slot, takes `state` to `after`.
    (computed :
      processAttestationAltair config checks state attestation altair parentSlot = .ok after)
    -- An epoch, current or previous, a position, and a flag of a known weight.
    (current : Bool) (position : Nat) (kept : Fin PARTICIPATION_FLAG_WEIGHTS.length)
    -- At the position, the flags of that epoch in `state` have the flag set.
    (flagged : hasFlag (((recentParticipation state altair current).data[position]?).getD 0)
      kept.val.toUInt64 = true) :
    -- The flags at that position in `after` still have it set.
    hasFlag (((recentParticipation after altair current).data[position]?).getD 0)
      kept.val.toUInt64 = true := by
  obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
  have same : recentParticipation run.result altair current =
      recentParticipation run.raised altair current := by
    rw [run.result_writes]
    rfl
  -- The state after the proposer reward is the state with the new flags and one balance set.
  obtain ⟨_, set⟩ := increaseBalance_ok run.raisedOk
  obtain ⟨_, raised⟩ := setBalance_ok set
  rw [raised] at same
  simp only [BeaconState.putBalance, recentParticipation] at same
  unfold recentParticipation at flagged ⊢
  rw [same]
  -- The fold is generalized over the epoch of its flags, so it is named here.
  have fold := run.foldedOk
  generalize (attestation.data.target.epoch == getCurrentEpoch state) = target at fold ⊢
  have moved : hasFlag (((_ : EpochParticipation preset fork).data[position]?).getD 0)
      kept.val.toUInt64 = true →
      hasFlag (((_ : EpochParticipation preset fork).data[position]?).getD 0)
        kept.val.toUInt64 = true := fun holds =>
    foldlM_ok_invariant
      (fun (carried : EpochParticipation preset fork × Gwei) =>
        hasFlag ((carried.1.data[position]?).getD 0) kept.val.toUInt64 = true)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ holds ok => (addAttesterFlags_keeps ok).2 position kept holds)
      holds fold
  cases target <;> cases current
  · simpa [setEpochParticipation] using moved (by simpa using flagged)
  · simpa [setEpochParticipation] using flagged
  · simpa [setEpochParticipation] using flagged
  · simpa [setEpochParticipation] using moved (by simpa using flagged)

/-- From Altair, an attestation keeps each flag of both epochs. -/
theorem processAttestation_keepsFlag {attestation : Attestation preset fork}
    {parentSlot : Slot}
    -- The attestation, read with the parent slot, takes `state` to `after`.
    (computed : processAttestation config checks state parentSlot attestation = .ok after)
    -- From Altair, an epoch, current or previous, and a position.
    (altair : .altair ≤ fork) (current : Bool) (position : Nat)
    -- A flag of a known weight.
    (kept : Fin PARTICIPATION_FLAG_WEIGHTS.length)
    -- The flags of the epoch in `state`, empty past the end, have the flag set at the position.
    (flagged : hasFlag (((recentParticipation state altair current).data[position]?).getD 0)
      kept.val.toUInt64 = true) :
    -- The flags at that position in `after` still have it set.
    hasFlag (((recentParticipation after altair current).data[position]?).getD 0)
      kept.val.toUInt64 = true := by
  rw [processAttestation_of_altair altair] at computed
  exact processAttestationAltair_keepsFlag computed current position kept flagged

/-- The target flag is the flag at position one.

A position past the end reads as the empty flags, which hold no target flag. -/
theorem targetFlagAt_iff {participation : EpochParticipation preset fork}
    {position : Nat} :
    TargetFlagAt participation position ↔
      hasFlag ((participation.data[position]?).getD 0)
        (⟨1, by decide⟩ : Fin PARTICIPATION_FLAG_WEIGHTS.length).val.toUInt64 = true := by
  have target : (⟨1, by decide⟩ : Fin PARTICIPATION_FLAG_WEIGHTS.length).val.toUInt64 =
      TIMELY_TARGET_FLAG_INDEX := by decide
  rw [target]
  constructor
  · rintro ⟨flags, found, set⟩
    rw [found, Option.getD_some]
    exact set
  · intro set
    cases read : participation.data[position]? with
    | none =>
      rw [read, Option.getD_none] at set
      exact absurd set (by decide)
    | some flags =>
      rw [read, Option.getD_some] at set
      exact ⟨flags, read, set⟩

/-- From Altair, a list of attestations keeps each target flag. -/
theorem foldlM_processAttestation_targetFlag {checks : SignatureChecks}
    {parentSlot : Slot} (altair : .altair ≤ fork) (current : Bool) (position : Nat)
    {attestations : List (Attestation preset fork)} {first last : BeaconState preset fork}
    (computed :
      attestations.foldlM (processAttestation config checks · parentSlot ·) first = .ok last)
    (flagged : TargetFlagAt (recentParticipation first altair current) position) :
    TargetFlagAt (recentParticipation last altair current) position :=
  targetFlagAt_iff.mpr (foldlM_ok_invariant
    (fun now : BeaconState preset fork => hasFlag
      (((recentParticipation now altair current).data[position]?).getD 0)
      (⟨1, by decide⟩ : Fin PARTICIPATION_FLAG_WEIGHTS.length).val.toUInt64 = true)
    (fun _ _ _ held ok => processAttestation_keepsFlag ok altair current position _ held)
    (targetFlagAt_iff.mp flagged) computed)

/-- From Altair, an attestation leaves the flags of its target epoch as it wrote them. -/
theorem AttestationAltairRun.recentParticipation_result {fork : Fork}
    {state : BeaconState preset fork} {attestation : Attestation preset fork}
    {altair : .altair ≤ fork} {parentSlot : Slot}
    (run : AttestationAltairRun config checks state attestation altair parentSlot) :
    recentParticipation run.result altair (attestation.data.target.epoch == getCurrentEpoch state) =
      run.updated := by
  -- After the new flags, the step only sets a balance and weighs a payment.
  obtain ⟨_, set⟩ := increaseBalance_ok run.raisedOk
  obtain ⟨inside, raised⟩ := setBalance_ok set
  rw [run.result_writes, raised]
  clear raised
  revert inside
  generalize (attestation.data.target.epoch == getCurrentEpoch state) = current
  intro inside
  cases current <;> rfl

/-- From Altair, each attester of an attestation that earns the target flag holds it after. -/
theorem AttestationAltairRun.targetFlag_of_earned {fork : Fork}
    {state : BeaconState preset fork} {attestation : Attestation preset fork}
    {altair : .altair ≤ fork} {parentSlot : Slot}
    (run : AttestationAltairRun config checks state attestation altair parentSlot)
    (earned : TIMELY_TARGET_FLAG_INDEX ∈ run.earned) {attester : ValidatorIndex}
    (member : attester ∈ run.attesters) :
    TargetFlagAt run.updated attester.toNat := by
  obtain ⟨_, new, -, written, gained⟩ := foldlM_addAttesterFlags_hasFlag
    (getAttestingIndices_nodup run.attestersOk) run.foldedOk attester member
  -- The attester holds every earned flag, and the target flag is the second one.
  have flagged := gained (⟨1, by decide⟩ : Fin PARTICIPATION_FLAG_WEIGHTS.length)
  have second : (⟨1, by decide⟩ : Fin PARTICIPATION_FLAG_WEIGHTS.length).val.toUInt64 =
      TIMELY_TARGET_FLAG_INDEX := rfl
  rw [second] at flagged
  exact ⟨new, written, by simp [flagged, earned]⟩

/-! ## Blocks -/

/-- From Altair, a block keeps each target flag at a position of the registry before it. -/
theorem TargetFlagAt.of_processBlock {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after)
    (altair : .altair ≤ fork) (current : Bool) {position : Nat}
    (inside : position < state.validators.data.size)
    (flagged : TargetFlagAt (recentParticipation state altair current) position) :
    TargetFlagAt (recentParticipation after altair current) position := by
  obtain ⟨first, attested, sized, kept, attestedOk, -, below⟩ :=
    processBlock_participationKept computed
  have head : TargetFlagAt (recentParticipation first altair current) position := by
    cases current <;> simpa [recentParticipation, kept.1, kept.2] using flagged
  obtain ⟨grown, ⟨flags, found, set⟩⟩ := foldlM_ok_invariant
    (fun (now : BeaconState preset fork) => first.validators.data.size ≤ now.validators.data.size ∧
      TargetFlagAt (recentParticipation now altair current) position)
    (fun _ _ _ ⟨grows, held⟩ ok => ⟨Nat.le_trans grows (frame_processAttestation ok).registryGrows,
      targetFlagAt_iff.mpr (processAttestation_keepsFlag ok altair current position ⟨1, by decide⟩
        (targetFlagAt_iff.mp held))⟩)
    ⟨Nat.le_refl _, head⟩ attestedOk
  have same := below altair position (by omega)
  refine ⟨flags, ?_, set⟩
  cases current <;> simpa [recentParticipation, same.1, same.2] using found

end EthLib.Consensus
