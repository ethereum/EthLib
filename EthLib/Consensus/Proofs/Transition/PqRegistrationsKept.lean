module

public import EthLib.Consensus.Proofs.Frames
public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Proofs.Transition.PqRegistrations
import EthLib.Consensus.Proofs.Transition.RegistryWrites

/-!
# Proofs: the PQ registrations are never removed

From Heze, only the PQ registration requests of a parent payload write the two lists.

So each slot and each block only overwrites or appends registrations, and keeps them unique.

The Heze beacon chain specification notes that an exit keeps them, §Containers and §Operations.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- The laws that carry a relation through each slot and each block.

Each step that keeps both lists of PQ registrations must relate its states.

So must the PQ registration requests of a parent payload, the only step that writes them. -/
structure PqRegistrationLaws (R : BeaconState preset fork → BeaconState preset fork → Prop) :
    Prop where
  -- Each step that keeps both lists relates its states.
  same : ∀ {state after : BeaconState preset fork},
    after.validatorPqRegistrations = state.validatorPqRegistrations →
    after.builderPqRegistrations = state.builderPqRegistrations → R state after
  -- The relation chains.
  trans : ∀ {first second third}, R first second → R second third → R first third
  -- The PQ registration requests of a payload relate their states.
  requests : ∀ {state after : BeaconState preset fork} {requests : ExecutionRequests preset fork},
    processParentPqRegistrations state requests = .ok after → R state after

namespace PqRegistrationLaws

variable {R : BeaconState preset fork → BeaconState preset fork → Prop}
  (laws : PqRegistrationLaws R)

include laws

theorem refl (state : BeaconState preset fork) : R state state :=
  laws.same rfl rfl

/-- A step that keeps both lists relates its states. -/
theorem of_eq
    (validators : after.validatorPqRegistrations = state.validatorPqRegistrations := by rfl)
    (builders : after.builderPqRegistrations = state.builderPqRegistrations := by rfl) :
    R state after :=
  laws.same validators builders

/-- A step that writes only the fields of the registry mutators relates its states. -/
theorem of_writes (step : WritesRegistry state after) : R state after :=
  step.keeps fun _ _ => laws.of_eq

theorem foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (keeps : ∀ s x t, step s x = .ok t → R s t) {items : List α}
    (computed : items.foldlM step state = .ok after) : R state after :=
  foldlM_ok_rel R laws.refl laws.trans keeps computed

/-! ## The steps of a block -/

/-- The payload of the parent writes the registrations only through its PQ requests. -/
theorem processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : Consensus.processParentExecutionPayload config checks state gloas body =
      .ok after) : R state after := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, _, _, _, _, _, _, settledOk, depositsOk, withdrawalsOk, consolidationsOk,
      buildersOk, exitsOk, registered, -, rfl⟩
  · exact laws.refl _
  have settling : R state settled := by
    rw [settleParentPayment_eq settledOk]
    exact laws.of_eq
  -- The requests of validators write only the registry fields.
  have validatorRequests := laws.of_writes <| (WritesRegistry.laws.foldlM
    (fun _ _ _ ok => writesRegistry_processDepositRequest ok) depositsOk).trans <|
    (WritesRegistry.laws.foldlM
      (fun _ _ _ ok => writesRegistry_processWithdrawalRequest ok) withdrawalsOk).trans <|
    WritesRegistry.laws.foldlM
      (fun _ _ _ ok => writesRegistry_processConsolidationRequest ok) consolidationsOk
  -- The requests of builders write only the registry of builders.
  have builderRequests := laws.trans (laws.foldlM (fun _ _ _ ok => by
      obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
      exact laws.of_eq) buildersOk) <|
    laws.foldlM (fun _ _ _ ok => by
      obtain ⟨_, rfl⟩ := processBuilderExitRequest_builders ok
      exact laws.of_eq) exitsOk
  -- The PQ requests run last; the bit of the parent and its block hash follow.
  exact laws.trans settling <| laws.trans (laws.trans validatorRequests builderRequests) <|
    laws.trans (laws.requests registered) laws.of_eq

private theorem processWithdrawals {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : Consensus.processWithdrawals state capella payload = .ok after) :
    R state after :=
  processWithdrawals_of R (laws.refl _) (fun _ applied =>
    applyExpectedWithdrawals_of_setters R laws.refl laws.trans
      (fun step => by
        rw [applyWithdrawal_eq step]
        exact laws.of_eq)
      (fun _ _ => laws.of_eq) (fun _ _ => laws.of_eq) (fun _ _ => laws.of_eq)
      (fun _ _ => laws.of_eq) (fun _ _ => laws.of_eq) (fun _ _ => laws.of_eq) applied) computed

private theorem operationsInput {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork}
    (started : OperationsInput config checks engine state block after) : R state after :=
  OperationsInput.step_of R laws.refl laws.trans
    (fun _ paid => laws.processParentExecutionPayload paid)
    (fun ok => by
      obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok
      exact laws.of_eq)
    (fun _ executed => processBlockExecution_of_writes R (laws.refl _) laws.trans
      laws.processWithdrawals (fun _ _ => laws.of_eq) executed)
    (fun ok => by
      obtain ⟨_, rfl⟩ := processRandao_eq ok
      exact laws.of_eq)
    (fun _ voted => by
      obtain ⟨_, _, rest⟩ := processEth1Data_eq voted
      rw [← rest]
      exact laws.of_eq)
    started

private theorem processAttestation {attestation : Attestation preset fork} {parentSlot : Slot}
    (computed : Consensus.processAttestation config checks state parentSlot attestation =
      .ok after) : R state after := by
  by_cases altair : Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair] at computed
    obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
    have last : R run.raised run.result := by
      rw [run.result_writes]
      exact laws.of_eq
    have flags : ∀ (current : Bool) (participation : EpochParticipation preset fork),
        R state (setEpochParticipation state current participation) := by
      intro current participation
      rw [setEpochParticipation_eq]
      exact laws.of_eq
    exact laws.trans (flags _ _)
      (laws.trans (laws.of_writes (writesRegistry_increaseBalance run.raisedOk)) last)
  obtain ⟨_, _, _, _, _, recorded, _⟩ :=
    processAttestation_records (Nat.lt_of_not_le altair) computed
  have kept := recordPendingAttestation_ok recorded
  split at kept <;>
  · obtain ⟨_, rest⟩ := kept
    rw [← rest]
    exact laws.of_eq

private theorem processOperations {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    (computed : Consensus.processOperations config checks state body parentSlot = .ok after) :
    R state after := by
  obtain ⟨_, _, _, proposersOk, slashingsOk, attestedOk, rest⟩ :=
    processOperations_folds_of R laws.refl laws.trans
      (fun ok => laws.of_writes (writesRegistry_processDeposit ok))
      (fun exited => laws.of_writes
        (writesRegistry_initiateValidatorExit (processVoluntaryExit_initiates exited)))
      (fun ok => by
        obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
        exact laws.of_writes (writesRegistry_setValidator run.nextOk))
      (fun ok => laws.of_writes (writesRegistry_processExecutionRequests ok)) computed
  -- Each validator that an attester slashing slashes writes only the registry fields.
  have slashOne : ∀ {step next : BeaconState preset fork × Bool} {index : ValidatorIndex},
      slashIfSlashable config step index = .ok next → R step.1 next.1 := by
    rintro ⟨_, slashedAny⟩ _ _ ok
    obtain ⟨run, rfl⟩ := slashIfSlashable_steps ok
    exact run.result_of slashedAny (laws.refl _) fun _ _ slashed =>
      laws.of_writes (writesRegistry_slashValidator slashed)
  exact laws.trans (laws.foldlM (fun _ _ _ ok => laws.of_writes
      (writesRegistry_slashValidator (slashValidator_of_processProposerSlashing ok)))
      proposersOk) <|
    laws.trans (laws.foldlM (fun _ _ _ ok =>
      foldlM_ok_invariant (fun step => R _ step.1)
        (fun _ _ _ before ok => laws.trans before (slashOne ok))
        (show R _ (_, false).1 from laws.refl _)
        (foldlM_slashIfSlashable_of_processAttesterSlashing ok)) slashingsOk) <|
    laws.trans (laws.foldlM (fun _ _ _ ok => laws.processAttestation ok) attestedOk) rest

/-- A block relates its states. -/
theorem processBlock {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (computed : Consensus.processBlock config checks engine state block = .ok after) :
    R state after := by
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  exact laws.trans (laws.operationsInput (.of_run run.input)) <|
    laws.trans (laws.processOperations run.operatedOk) <|
    run.syncedStep_of R laws.refl fun _ synced => by
      obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
      exact laws.of_eq

/-! ## The steps of an epoch -/

/-- No step of an epoch writes the registrations, so the laws of the epoch steps hold. -/
theorem epochFrameLaws : EpochFrameLaws R where
  refl := laws.refl
  trans := laws.trans
  setValidatorAt set _ _ _ _ _ := laws.of_writes (writesRegistry_setValidatorAt set)
  increaseBalance computed := laws.of_writes (writesRegistry_increaseBalance computed)
  decreaseBalance computed := laws.of_writes (writesRegistry_decreaseBalance computed)
  initiateValidatorExit computed := laws.of_writes (writesRegistry_initiateValidatorExit computed)
  addValidatorToRegistry added _ := laws.of_writes (writesRegistry_addValidatorToRegistry added)
  eth1DataVotes _ _ := laws.of_eq
  inactivityScores _ _ := laws.of_eq
  slashings _ _ := laws.of_eq
  historicalRoots _ _ := laws.of_eq
  historicalSummaries _ _ := laws.of_eq
  participationRecords _ := laws.of_eq
  pendingConsolidations _ _ := laws.of_eq
  syncCommittees _ _ _ := laws.of_eq
  ptcWindow _ _ := laws.of_eq
  randaoMixes _ _ := laws.of_eq
  proposerLookahead _ _ := laws.of_eq
  pendingDeposits _ _ _ := laws.of_eq

/-- The epoch transition relates its states. -/
theorem processEpoch (computed : Consensus.processEpoch config checks state = .ok after) :
    R state after := by
  have justification : ∀ {state after : BeaconState preset fork},
      processJustificationAndFinalization state = .ok after → R state after := fun ok => by
    rw [processJustificationAndFinalization_eq ok]
    exact laws.of_eq
  by_cases altair : .altair ≤ fork
  · rw [processEpoch_of_altair altair] at computed
    obtain ⟨_, rooted, justifiedOk, head, tail⟩ :=
      laws.epochFrameLaws.processEpochAltair_rotationSplit (fun _ paid => by
        rw [processBuilderPendingPayments_eq paid]
        exact laws.of_eq) computed
    have rotated : R rooted (processParticipationFlagUpdates rooted altair) := laws.of_eq
    exact laws.trans (justification justifiedOk) (laws.trans head (laws.trans rotated tail))
  obtain ⟨_, justifiedOk, rest⟩ :=
    laws.epochFrameLaws.processEpoch_split_of_lt_altair (Nat.lt_of_not_le altair) computed
  exact laws.trans (justification justifiedOk) rest

/-! ## Slots and blocks -/

/-- One slot relates its states. -/
theorem advanceSlot (computed : Consensus.advanceSlot config checks state = .ok after) :
    R state after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have cached : R state run.cached := by
    obtain ⟨_, same⟩ := processSlot_ok run.cachedOk
    rw [same]
    exact laws.of_eq
  have epoched : R run.cached run.epoched := by
    rcases processEpochIfLastSlot_cases run.epochedOk with ⟨-, epochOk⟩ | ⟨-, same⟩
    · exact laws.processEpoch epochOk
    · exact same ▸ laws.refl _
  exact laws.trans cached (laws.trans epoched laws.of_eq)

/-- Moving to a later slot relates its states. -/
theorem processSlots {slot : Slot}
    (computed : Consensus.processSlots config checks state slot = .ok after) : R state after :=
  relation_of_processSlots R laws.refl laws.trans laws.advanceSlot computed

/-- The transition of a block relates its states. -/
theorem stateTransition {engine : ExecutionEngine preset fork}
    {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    (computed : Consensus.stateTransition config checks engine state signed validateResult =
      .ok after) : R state after :=
  relation_of_stateTransition R laws.refl laws.trans laws.advanceSlot laws.processBlock computed

end PqRegistrationLaws

/-! ## Registrations are only overwritten or appended -/

/-- From Heze: each registration keeps its position and its owner, and new ones join the end.

The owner of a validator registration is its validator index, and that of a builder's its BLS key.

So the lists never shrink, while the data of a registration may change. -/
def PqRegistrationsKept (state after : BeaconState preset fork) : Prop :=
  ∀ heze : .heze ≤ fork,
    -- The validator indices of the registrations before are a prefix of those after.
    (state.validatorPqRegistrations heze).data.toList.map (·.validatorIndex) <+:
      (after.validatorPqRegistrations heze).data.toList.map (·.validatorIndex) ∧
    -- The BLS keys of the builder registrations before are a prefix of those after.
    (state.builderPqRegistrations heze).data.toList.map (·.builderPubkey) <+:
      (after.builderPqRegistrations heze).data.toList.map (·.builderPubkey)

/-- Writing an entry with the owner of the entry it replaces keeps the owners before as a prefix. -/
theorem overwriteOrAppend_owners_prefix {α β : Type} {entries : Array α} {isOwn : α → Bool}
    {entry : α} {owner : α → β}
    -- Each entry that the test accepts has the owner of the new entry.
    (sameOwner : ∀ other, isOwn other = true → owner other = owner entry) :
    -- The owners before are a prefix of the owners after.
    entries.toList.map owner <+: (overwriteOrAppend entries isOwn entry).toList.map owner := by
  unfold overwriteOrAppend
  cases found : entries.findFinIdx? isOwn with
  | none =>
    rw [Array.toList_push, List.map_append]
    exact List.prefix_append _ _
  | some position =>
    have own := (Array.findFinIdx?_eq_some_iff.mp found).1
    -- The new entry has the owner of the entry it replaces.
    have same : owner entry = (entries.toList.map owner)[position.val]'(by simp) := by
      simpa using (sameOwner _ own).symm
    rw [Array.toList_set, List.map_set, same, List.set_getElem_self]
    exact List.prefix_refl _

/-- A validator registration that a request writes belongs to the validator of the request. -/
theorem validatorIndex_of_validatorPqRegistration? {heze : .heze ≤ fork}
    {index : ValidatorIndex} {request : ValidatorPQRegistrationRequest}
    {registration : ValidatorPQRegistration}
    -- The request of the validator at `index` writes `registration`.
    (computed : validatorPqRegistration? state heze index request = .ok (some registration)) :
    -- The registration belongs to that validator.
    registration.validatorIndex = index := by
  cases target : pqConsolidationTarget request.pqData with
  | none =>
    rw [validatorPqRegistration?_of_no_target target] at computed
    split at computed
    · cases computed
    · cases computed
      rfl
  | some _ =>
    obtain ⟨_, _, -, -, -, -, -, -, -, rfl⟩ :=
      validatorPqRegistration?_of_target target computed
    rfl

/-- The PQ registration requests of a payload keep the owners before them as a prefix. -/
theorem pqRegistrationsKept_processParentPqRegistrations
    {requests : ExecutionRequests preset fork}
    (computed : processParentPqRegistrations state requests = .ok after) :
    PqRegistrationsKept state after := by
  let Kept := @PqRegistrationsKept preset fork
  have refl : ∀ s, Kept s s := fun _ _ => ⟨List.prefix_refl _, List.prefix_refl _⟩
  have trans : ∀ {s m t}, Kept s m → Kept m t → Kept s t := fun one two heze =>
    ⟨(one heze).1.trans (two heze).1, (one heze).2.trans (two heze).2⟩
  unfold processParentPqRegistrations at computed
  split at computed
  · obtain ⟨_, validators, builders⟩ := bind_ok_iff.mp computed
    rw [← Array.foldlM_toList] at validators builders
    refine trans (foldlM_ok_rel Kept refl trans (fun _ _ _ step => ?_) validators)
      (foldlM_ok_rel Kept refl trans (fun _ _ _ step => ?_) builders)
    -- A validator request overwrites the registration of its validator, or appends one.
    · rcases processValidatorPqRegistrationRequest_cases step with
        rfl | ⟨_, _, _, -, -, -, -, -, written, rfl⟩
      · exact refl _
      have owner := validatorIndex_of_validatorPqRegistration? written
      exact fun _ => ⟨overwriteOrAppend_owners_prefix fun _ own => by simpa [owner] using own,
        List.prefix_refl _⟩
    -- A builder request overwrites the registration of its key, or appends one.
    · rcases processBuilderPqRegistrationRequest_cases step with rfl | ⟨_, -, -, -, -, rfl⟩
      · exact refl _
      exact fun _ => ⟨List.prefix_refl _, overwriteOrAppend_owners_prefix fun _ own => by
        simpa using own⟩
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ refl _

/-- The owners of the registrations follow the laws of the slots and blocks. -/
theorem pqRegistrationsKeptLaws : PqRegistrationLaws (@PqRegistrationsKept preset fork) where
  same validators builders := by
    rw [PqRegistrationsKept, validators, builders]
    exact fun _ => ⟨List.prefix_refl _, List.prefix_refl _⟩
  trans one two heze := ⟨(one heze).1.trans (two heze).1, (one heze).2.trans (two heze).2⟩
  requests := pqRegistrationsKept_processParentPqRegistrations

/-- From Heze, the transition of a block only overwrites or appends PQ registrations.

Exits and consolidation requests remove none of them. -/
theorem pqRegistrationsKept_stateTransition {engine : ExecutionEngine preset fork}
    {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    -- The transition of the signed block takes `state` to `after`.
    (computed : stateTransition config checks engine state signed validateResult = .ok after) :
    -- Each registration of `state` keeps its position and its owner in `after`.
    PqRegistrationsKept state after :=
  pqRegistrationsKeptLaws.stateTransition computed

/-! ## Registrations stay unique -/

/-- Unique registrations stay unique under the laws of the slots and blocks. -/
theorem pqRegistrationsUniqueLaws : PqRegistrationLaws (preset := preset) (fork := fork)
    fun state after =>
      ∀ heze, PqRegistrationsUnique state heze → PqRegistrationsUnique after heze where
  same validators builders _ unique := by
    obtain ⟨validatorIndices, validatorKeys, builderPubkeys, builderPqData⟩ := unique
    rw [← validators] at validatorIndices validatorKeys
    rw [← builders] at builderPubkeys builderPqData
    exact ⟨validatorIndices, validatorKeys, builderPubkeys, builderPqData⟩
  trans one two heze unique := two heze (one heze unique)
  requests computed _ unique := pqRegistrationsUnique_processParentPqRegistrations unique computed

/-- From Heze, the transition of a block keeps the registrations unique.

With the prefix above, a request never appends a second registration for an owner. -/
theorem pqRegistrationsUnique_stateTransition {engine : ExecutionEngine preset fork}
    {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    -- The fork is Heze or later.
    {heze : .heze ≤ fork}
    -- The registrations of `state` are unique.
    (unique : PqRegistrationsUnique state heze)
    -- The transition of the signed block takes `state` to `after`.
    (computed : stateTransition config checks engine state signed validateResult = .ok after) :
    -- The registrations of `after` are unique.
    PqRegistrationsUnique after heze :=
  pqRegistrationsUniqueLaws.stateTransition computed heze unique

end EthLib.Consensus
