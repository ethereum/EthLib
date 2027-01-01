module

public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Proofs.Transition.Block
public import EthLib.Consensus.Proofs.Transition.TargetUpgrades
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.SlashedFlags

/-!
# Proofs: a validator becomes slashed only through a slashing of a block

A block sets a slashed flag only at a position that one of its slashings names.

That is the proposer of a proposer slashing, or an index that an attester slashing names.

A slot sets no slashed flag, so along a run the same holds for the blocks of the run.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}


/-- Each slashed flag of the second state was already set at its position in the first. -/
private def FlagsBack {f g : Fork} (s : BeaconState preset f) (t : BeaconState preset g) : Prop :=
  ∀ position, slashedFlagAt t position = some true → slashedFlagAt s position = some true

namespace FlagsBack

/-- A state sets no slashed flag over itself. -/
private theorem refl {f : Fork} (s : BeaconState preset f) : FlagsBack s s :=
  fun _ => id

/-- Two steps that set no slashed flag make one. -/
private theorem trans {f g h : Fork} {s : BeaconState preset f} {t : BeaconState preset g}
    {u : BeaconState preset h} (one : FlagsBack s t) (two : FlagsBack t u) : FlagsBack s u :=
  fun position marked => one position (two position marked)

/-- A step that keeps every slashed flag sets none. -/
private theorem of_flags {f g : Fork} {s : BeaconState preset f} {t : BeaconState preset g}
    (flags : ∀ position, slashedFlagAt t position = slashedFlagAt s position) :
    FlagsBack s t :=
  fun position marked => flags position ▸ marked

/-- A step that keeps the registry sets no slashed flag. -/
private theorem of_validators {f g : Fork} {s : BeaconState preset f} {t : BeaconState preset g}
    (same : t.validators.data = s.validators.data := by rfl) : FlagsBack s t :=
  of_flags fun position => by simp only [slashedFlagAt, same]

/-- A step that appends a validator that is not slashed sets no slashed flag. -/
private theorem of_push {fork : Fork} {s t : BeaconState preset fork} {v : Validator}
    (added : t.validators.data = s.validators.data.push v) (flag : v.slashed = false) :
    FlagsBack s t := by
  intro position marked
  simp only [slashedFlagAt, added, Array.getElem?_push] at marked ⊢
  split at marked
  · simp [flag] at marked
  · exact marked

/-- A slot sets no slashed flag. -/
private theorem of_advanceSlot {fork : Fork} {s t : BeaconState preset fork}
    (ok : advanceSlot config checks s = .ok t) : FlagsBack s t := by
  intro position marked
  have same := slashedFlagAt_advanceSlot ok position
  rw [marked] at same
  revert same
  cases slashedFlagAt s position with
  | none => simp
  | some flag => simp_all

/-- Each step of an epoch, a deposit and the other writes of a block set no slashed flag. -/
private theorem laws {fork : Fork} :
    EpochFrameLaws (preset := preset) (fork := fork) fun s t => FlagsBack s t where
  refl := refl
  trans := trans
  setValidatorAt set found _ flag _ _ := of_flags (slashedFlagAt_setValidatorAt found set flag)
  increaseBalance ok := of_validators (congrArg (·.data) (increaseBalance_validators ok))
  decreaseBalance ok := of_validators (congrArg (·.data) (decreaseBalance_validators ok))
  initiateValidatorExit ok := of_flags (slashedFlagAt_initiateValidatorExit ok)
  addValidatorToRegistry added _ := of_push (addValidatorToRegistry_validators_eq_push added) rfl
  eth1DataVotes _ _ := of_validators
  inactivityScores _ _ := of_validators
  slashings _ _ := of_validators
  randaoMixes _ _ := of_validators
  historicalRoots _ _ := of_validators
  historicalSummaries _ _ := of_validators
  participationRecords _ := of_validators
  pendingDeposits _ _ _ := of_validators
  pendingConsolidations _ _ := of_validators
  syncCommittees _ _ _ := of_validators
  proposerLookahead _ _ := of_validators
  ptcWindow _ _ := of_validators

end FlagsBack

/-- The positions that the slashings of a block name. -/
def BeaconBlock.SlashingNames {fork : Fork} (block : BeaconBlock preset fork) (position : Nat) :
    Prop :=
  -- The proposer of a proposer slashing of the block.
  (∃ slashing ∈ block.body.proposerSlashings.data.toList,
    slashing.signedHeader1.message.proposerIndex.toNat = position) ∨
  -- An index that both attestations of an attester slashing of the block hold.
  ∃ slashing ∈ block.body.attesterSlashings.data.toList,
    ∃ index ∈ slashingIndices slashing, index.toNat = position

/-- The slashings of a block keep the slashed flag at each position that none of them names. -/
theorem slashedFlagAt_slashings {fork : Fork} {block : BeaconBlock preset fork}
    {state proposed slashed : BeaconState preset fork}
    -- The proposer slashings of the block take `state` to `proposed`.
    (proposersOk : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) state = .ok proposed)
    -- The attester slashings of the block take `proposed` to `slashed`.
    (attestersOk : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposed = .ok slashed)
    -- No slashing of the block names `position`.
    {position : Nat} (outside : ¬ block.SlashingNames position) :
    -- The flag at `position` is the same after the slashings.
    slashedFlagAt slashed position = slashedFlagAt state position :=
  (slashedFlagAt_foldlM id slashingIndices
    (fun _ _ _ ok position => slashedFlagAt_processAttesterSlashing ok position) attestersOk
    position fun slashing member index named same =>
      outside (.inr ⟨slashing, member, index, named, same⟩)).trans
  (slashedFlagAt_foldlM id (fun slashing => [slashing.signedHeader1.message.proposerIndex])
    (fun _ _ _ ok position other =>
      slashedFlagAt_processProposerSlashing ok position (other _ List.mem_cons_self))
    proposersOk position fun slashing member _ named same =>
      outside (.inl ⟨slashing, member, List.mem_singleton.mp named ▸ same⟩))

/-- **A block sets a slashed flag only at a validator that one of its slashings names.**

It is the proposer of a proposer slashing.

Otherwise both attestations of an attester slashing hold its index. -/
theorem processBlock_slashed_of_slashed {fork : Fork} {state after : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    -- The block takes `state` to `after`.
    (ok : processBlock config checks engine state block = .ok after)
    -- The validator at `position` is slashed after the block.
    {position : Nat} (marked : slashedFlagAt after position = some true) :
    -- Either it was slashed before the block, or a slashing of the block names it.
    slashedFlagAt state position = some true ∨ block.SlashingNames position := by
  by_cases named : block.SlashingNames position
  · exact .inr named
  refine .inl ?_
  have keep {s t : BeaconState preset fork} (_ : BlockFrame s t)
      (same : t.validators = s.validators) : FlagsBack s t :=
    FlagsBack.of_validators (congrArg (·.data) same)
  obtain ⟨run, rfl⟩ := processBlock_ok ok
  -- The steps before the operations set no slashed flag.
  have first : FlagsBack state run.input.result := by
    refine (OperationsInput.of_run run.input).step_of (fun s t => FlagsBack s t) FlagsBack.refl
      (fun one two => one.trans two)
      (fun _ ok => processParentExecutionPayload_step_of _ FlagsBack.refl
        (fun one two => one.trans two) keep (FlagsBack.laws.processWithdrawalRequest keep)
        (FlagsBack.laws.processConsolidationRequest keep) ok)
      (fun ok => ?_)
      (fun _ ok => processBlockExecution_step_of _ FlagsBack.refl (fun one two => one.trans two)
        keep (fun ok => FlagsBack.laws.processWithdrawals keep ok) ok)
      (fun ok => ?_) (fun _ ok => ?_)
    · obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok
      exact FlagsBack.of_validators
    · obtain ⟨_, rfl⟩ := processRandao_eq ok
      exact FlagsBack.of_validators
    · obtain ⟨_, _, rest⟩ := processEth1Data_eq ok
      exact FlagsBack.of_validators (by rw [← rest])
  -- The other operations set no slashed flag.
  obtain ⟨proposed, slashed, attested, proposersOk, attestersOk, attestations, tail⟩ :=
    processOperations_folds_of (fun s t => FlagsBack s t) FlagsBack.refl
      (fun one two => one.trans two) (FlagsBack.laws.processDeposit keep)
      FlagsBack.laws.processVoluntaryExit FlagsBack.laws.processBlsToExecutionChange
      (FlagsBack.laws.processExecutionRequests keep) run.operatedOk
  -- No slashing of the block names the position, so the two folds of slashings keep its flag.
  have slashedSame := slashedFlagAt_slashings proposersOk attestersOk named
  have attestedBack : FlagsBack slashed attested := FlagsBack.laws.foldlM
    (fun _ _ _ ok => FlagsBack.of_validators (by rw [(processAttestation_registry ok).1]))
    attestations
  -- From Altair the sync aggregate follows, and it sets no slashed flag.
  have synced : FlagsBack attested _ := (tail.trans (FlagsBack.refl _)).trans <|
    run.syncedStep_of (fun s t => FlagsBack s t) FlagsBack.refl
      fun _ synced => FlagsBack.laws.processSyncAggregate synced
  have atSlashed := attestedBack position (synced position marked)
  rw [slashedSame] at atSlashed
  exact first position atSlashed

/-- The positions that the slashings of the block of a step name; a slot step names none. -/
def Step.SlashingNames {x y : ForkedBeaconState preset} :
    Step config checks x y → Nat → Prop
  | .slot _, _ => False
  | .block (fork := fork) _ signed _ _, position => signed.message.SlashingNames position

/-- A step sets a slashed flag only at a position that the slashings of its block name. -/
theorem Step.slashed_of_slashed {x y : ForkedBeaconState preset}
    -- A step from `x` to `y`.
    (step : Step config checks x y)
    -- The validator at `position` is slashed at `y`.
    {position : Nat} (marked : slashedFlagAt y.state position = some true) :
    -- Either it was slashed at `x`, or a slashing of the block of the step names it.
    slashedFlagAt x.state position = some true ∨ step.SlashingNames position := by
  cases step with
  | slot ok =>
    -- Slots and upgrades set no slashed flag.
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    have back : FlagsBack x.state y.state := (FlagsBack.of_advanceSlot advancedOk).trans <|
      processUpgrades_induction (property := fun z => FlagsBack advanced z.state)
        (fun held ok => held.trans (FlagsBack.of_flags (upgradeFrame_upgradeNext ok).slashed))
        (FlagsBack.refl _) upgraded
    exact .inl (back position marked)
  | block engine signed due ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact processBlock_slashed_of_slashed blockRun.processedOk marked

/-- **Along a run, a validator becomes slashed only through a slashing of a block of the run.**

A validator slashed at the end of the run was slashed at its start.

Otherwise a block of the run has a slashing that names it. -/
theorem Run.slashed_of_slashed {x y : ForkedBeaconState preset}
    -- A run from `x` to `y`.
    (run : Run config checks x y)
    -- The validator at `position` is slashed at `y`.
    {position : Nat} (marked : slashedFlagAt y.state position = some true) :
    -- Either it was slashed at `x`.
    slashedFlagAt x.state position = some true ∨
      -- Or a step of the run carries a block whose slashings name it.
      ∃ (u w : ForkedBeaconState preset) (step : Step config checks u w),
        run.Contains step ∧ step.SlashingNames position := by
  induction run with
  | nil => exact .inl marked
  | snoc pre step ih =>
    rcases step.slashed_of_slashed marked with before | named
    · rcases ih before with start | ⟨u, w, earlier, member, named⟩
      · exact .inl start
      · exact .inr ⟨u, w, earlier, .earlier member step, named⟩
    · exact .inr ⟨_, _, step, .last pre step, named⟩

end EthLib.Consensus
