module

public import EthLib.Consensus.Proofs.Transition.Committees
public import EthLib.Consensus.Proofs.Transition.SlashedFlags
public import EthLib.Consensus.Proofs.Transition.StateTransition

/-!
# Proofs: a block sets a slashed flag only where one of its slashings points

A slashed flag is set only by a proposer slashing or an attester slashing.

Each slashing sets flags only at the positions of the indices that it names.

Every other step of a block keeps each flag, or appends a validator that is not slashed.

So a flag set after a block was set before it, or one of its slashings names its position.

A slot step, at any fork and across any upgrade, sets no flag.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Each slashed flag of the second state was already set at its position in the first. -/
def SlashedFlagsBack {f g : Fork} (s : BeaconState preset f) (t : BeaconState preset g) : Prop :=
  ∀ position, slashedFlagAt t position = some true → slashedFlagAt s position = some true

namespace SlashedFlagsBack

/-- A state sets no slashed flag over itself. -/
theorem refl {f : Fork} (s : BeaconState preset f) : SlashedFlagsBack s s :=
  fun _ => id

/-- Two steps that set no slashed flag make one. -/
theorem trans {f g h : Fork} {s : BeaconState preset f} {t : BeaconState preset g}
    {u : BeaconState preset h} (one : SlashedFlagsBack s t) (two : SlashedFlagsBack t u) :
    SlashedFlagsBack s u :=
  fun position marked => one position (two position marked)

/-- A step that keeps every slashed flag sets none. -/
theorem of_flags {f g : Fork} {s : BeaconState preset f} {t : BeaconState preset g}
    (flags : ∀ position, slashedFlagAt t position = slashedFlagAt s position) :
    SlashedFlagsBack s t :=
  fun position marked => flags position ▸ marked

/-- A step that keeps the registry sets no slashed flag. -/
theorem of_validators {f g : Fork} {s : BeaconState preset f} {t : BeaconState preset g}
    (same : t.validators.data = s.validators.data := by rfl) : SlashedFlagsBack s t :=
  of_flags fun position => by simp only [slashedFlagAt, same]

/-- A step that appends a validator that is not slashed sets no slashed flag. -/
theorem of_push {fork : Fork} {s t : BeaconState preset fork} {v : Validator}
    (added : t.validators.data = s.validators.data.push v) (flag : v.slashed = false) :
    SlashedFlagsBack s t := by
  intro position marked
  simp only [slashedFlagAt, added, Array.getElem?_push] at marked ⊢
  split at marked
  · simp [flag] at marked
  · exact marked

/-- A slot step sets no slashed flag, at any fork and across any upgrade.

The registry may grow, and its new entries are not slashed. -/
theorem of_advanceSlotAcross {m n : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks m = .ok n) : SlashedFlagsBack m.state n.state := by
  intro position marked
  have same := slashedFlagAt_advanceSlotAcross ok position
  rw [marked] at same
  revert same
  cases slashedFlagAt m.state position with
  | none => simp
  | some flag => simp_all

/-- Each step of an epoch, a deposit and the other writes of a block set no slashed flag. -/
private theorem laws {fork : Fork} :
    EpochFrameLaws (preset := preset) (fork := fork) fun s t => SlashedFlagsBack s t where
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
  aggregationWindow _ _ := of_validators
  preregistrations _ _ _ := of_validators

end SlashedFlagsBack

open SlashedFlagsBack in
/-- A slashed flag after a block was set before it, or a slashing of the block names its position.

The slashing is a proposer slashing of the proposer at that index.

Otherwise it is an attester slashing with that index among its attesters. -/
theorem slashedFlagAt_processBlock {fork : Fork} {state after : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine state block = .ok after) (position : Nat)
    (marked : slashedFlagAt after position = some true) :
    slashedFlagAt state position = some true ∨
      (∃ sl ∈ block.body.proposerSlashings.data.toList,
        sl.signedHeader1.message.proposerIndex.toNat = position) ∨
      ∃ sl ∈ block.body.attesterSlashings.data.toList, ∃ i ∈ slashingIndices sl,
        i.toNat = position := by
  have keep {s t : BeaconState preset fork} (_ : BlockFrame s t)
      (same : t.validators = s.validators) : SlashedFlagsBack s t :=
    of_validators (congrArg (·.data) same)
  obtain ⟨input, last, started, operated, -, synced⟩ := processBlock_operationsInput ok
  -- The steps before the operations set no slashed flag.
  have first : SlashedFlagsBack state input := by
    refine started.step_of (fun s t => SlashedFlagsBack s t) SlashedFlagsBack.refl
      (fun one two => one.trans two)
      (fun _ ok => processParentExecutionPayload_step_of _ SlashedFlagsBack.refl
        (fun one two => one.trans two) keep (laws.processWithdrawalRequest keep)
        (laws.processConsolidationRequest keep) laws.processVoluntaryExitRequest ok)
      (fun ok => ?_)
      (fun _ ok => processBlockExecution_step_of _ SlashedFlagsBack.refl
        (fun one two => one.trans two) keep (fun ok => laws.processWithdrawals keep ok) ok)
      (fun ok => ?_) (fun _ ok => ?_)
    · obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok
      exact of_validators
    · obtain ⟨_, rfl⟩ := processRandao_eq ok
      exact of_validators
    · obtain ⟨_, _, rest⟩ := processEth1Data_eq ok
      exact of_validators (by rw [← rest])
  -- The operations after the slashings set no slashed flag.
  obtain ⟨proposed, slashed, attested, proposersOk, attestersOk, attestations, tail⟩ :=
    processOperations_folds_of (fun s t => SlashedFlagsBack s t) SlashedFlagsBack.refl
      (fun one two => one.trans two) (laws.processDeposit keep) laws.processVoluntaryExit
      laws.processBlsToExecutionChange (laws.processExecutionRequests keep) operated
  have attestedBack : SlashedFlagsBack slashed attested := laws.foldlM
    (fun _ _ _ ok => of_validators (by rw [(processAttestation_registry ok).1])) attestations
  -- From Altair to Heze the sync aggregate follows, and it sets no slashed flag.
  have afterBack : SlashedFlagsBack slashed after := by
    split at synced
    · exact (attestedBack.trans tail).trans (laws.processSyncAggregate synced)
    · cases synced
      exact attestedBack.trans tail
  have slashedMarked := afterBack position marked
  -- Outside the named positions, the slashings keep the flag.
  by_contra outside
  simp only [not_or, not_exists, not_and] at outside
  obtain ⟨before, notProposer, notAttester⟩ := outside
  have same : slashedFlagAt slashed position = slashedFlagAt input position :=
    (slashedFlagAt_foldlM id slashingIndices
      (fun _ _ _ ok position => slashedFlagAt_processAttesterSlashing ok position) attestersOk
      position fun sl member i named equal => notAttester sl member i named equal).trans
    (slashedFlagAt_foldlM id (fun sl => [sl.signedHeader1.message.proposerIndex])
      (fun _ _ _ ok position outside =>
        slashedFlagAt_processProposerSlashing ok position (outside _ List.mem_cons_self))
      proposersOk position fun sl member i named equal =>
        notProposer sl member (List.mem_singleton.mp named ▸ equal))
  exact before (first position (same ▸ slashedMarked))

end EthLib.Consensus
