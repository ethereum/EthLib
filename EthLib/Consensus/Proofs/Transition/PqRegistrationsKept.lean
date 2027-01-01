module

public import EthLib.Consensus.Proofs.Frames
public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Proofs.Transition.PqRegistrations
import EthLib.Consensus.Proofs.Transition.RegistryWrites

/-!
# Proofs: the PQ registrations are never removed

From Heze, a request overwrites the registration of its validator or builder, or appends one.

No other step writes the registrations: exits, consolidations and builder exits keep them.

So the owners of the registrations before a slot or a block are a prefix of those after it.

The Heze beacon chain specification notes this, §Containers and §Block processing, Operations.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- From Heze: each registration keeps its position and its owner, and new ones join the end.

The owner of a validator registration is its validator index; that of a builder's, its BLS key. -/
def PqRegistrationsKept (state after : BeaconState preset fork) : Prop :=
  ∀ heze : .heze ≤ fork,
    -- The validator indices of the registrations before are a prefix of those after.
    (state.validatorPqRegistrations heze).data.toList.map (·.validatorIndex) <+:
      (after.validatorPqRegistrations heze).data.toList.map (·.validatorIndex) ∧
    -- The BLS keys of the builder registrations before are a prefix of those after.
    (state.builderPqRegistrations heze).data.toList.map (·.builderPubkey) <+:
      (after.builderPqRegistrations heze).data.toList.map (·.builderPubkey)

namespace PqRegistrationsKept

/-- Each state keeps its own registrations. -/
theorem refl (state : BeaconState preset fork) : PqRegistrationsKept state state :=
  fun _ => ⟨List.prefix_refl _, List.prefix_refl _⟩

/-- Two steps that keep the registrations keep them one after the other. -/
theorem trans {middle : BeaconState preset fork} (one : PqRegistrationsKept state middle)
    (two : PqRegistrationsKept middle after) : PqRegistrationsKept state after :=
  fun heze => ⟨(one heze).1.trans (two heze).1, (one heze).2.trans (two heze).2⟩

/-- A fold keeps the registrations when each of its steps does. -/
theorem foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (keeps : ∀ s x t, step s x = .ok t → PqRegistrationsKept s t) {items : List α}
    (computed : items.foldlM step state = .ok after) : PqRegistrationsKept state after :=
  foldlM_ok_rel PqRegistrationsKept refl (fun one two => one.trans two) keeps computed

/-- A step that keeps both lists of registrations keeps their owners. -/
theorem of_eq
    (validators : after.validatorPqRegistrations = state.validatorPqRegistrations := by rfl)
    (builders : after.builderPqRegistrations = state.builderPqRegistrations := by rfl) :
    PqRegistrationsKept state after := by
  rw [PqRegistrationsKept, validators, builders]
  exact fun _ => ⟨List.prefix_refl _, List.prefix_refl _⟩

/-- A step that writes only the fields of the registry mutators keeps the registrations. -/
theorem of_writes (step : WritesRegistry state after) : PqRegistrationsKept state after :=
  step.keeps fun _ _ => of_eq

/-- The lists of registrations never shrink. -/
theorem size_le (kept : PqRegistrationsKept state after) (heze : .heze ≤ fork) :
    -- The list of validator registrations does not shrink.
    (state.validatorPqRegistrations heze).data.size ≤
        (after.validatorPqRegistrations heze).data.size ∧
      -- Nor does the list of builder registrations.
      (state.builderPqRegistrations heze).data.size ≤
        (after.builderPqRegistrations heze).data.size := by
  have validators := (kept heze).1.length_le
  have builders := (kept heze).2.length_le
  simp only [List.length_map, Array.length_toList] at validators builders
  exact ⟨validators, builders⟩

/-- A validator that has registered still has a registration, and so does a builder. -/
theorem registered (kept : PqRegistrationsKept state after) (heze : .heze ≤ fork) :
    -- Each validator with a registration before has one after.
    (∀ registration ∈ (state.validatorPqRegistrations heze).data,
      ∃ written ∈ (after.validatorPqRegistrations heze).data,
        written.validatorIndex = registration.validatorIndex) ∧
    -- Each BLS key of a builder registration before has a registration after.
    ∀ registration ∈ (state.builderPqRegistrations heze).data,
      ∃ written ∈ (after.builderPqRegistrations heze).data,
        written.builderPubkey = registration.builderPubkey := by
  constructor
  · intro registration member
    have owner := (kept heze).1.subset
      (List.mem_map_of_mem (f := (·.validatorIndex)) (Array.mem_toList_iff.mpr member))
    obtain ⟨written, writtenMember, same⟩ := List.mem_map.mp owner
    exact ⟨written, Array.mem_toList_iff.mp writtenMember, same⟩
  · intro registration member
    have owner := (kept heze).2.subset
      (List.mem_map_of_mem (f := (·.builderPubkey)) (Array.mem_toList_iff.mpr member))
    obtain ⟨written, writtenMember, same⟩ := List.mem_map.mp owner
    exact ⟨written, Array.mem_toList_iff.mp writtenMember, same⟩

end PqRegistrationsKept

/-! ## The registration requests -/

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

/-- A validator registration that a request writes is of the validator of the request. -/
theorem validatorIndex_of_validatorPqRegistration? {heze : .heze ≤ fork}
    {index : ValidatorIndex} {request : ValidatorPQRegistrationRequest}
    {registration : ValidatorPQRegistration}
    -- The request of the validator at `index` writes `registration`.
    (computed : validatorPqRegistration? state heze index request = .ok (some registration)) :
    -- The registration is of that validator.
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

/-- A validator PQ registration request overwrites its validator's registration, or appends one.
-/
theorem pqRegistrationsKept_processValidatorPqRegistrationRequest {heze : .heze ≤ fork}
    {request : ValidatorPQRegistrationRequest}
    (computed : processValidatorPqRegistrationRequest state heze request = .ok after) :
    PqRegistrationsKept state after := by
  rcases processValidatorPqRegistrationRequest_cases computed with
    rfl | ⟨_, index, registration, -, -, -, -, -, written, rfl⟩
  · exact .refl _
  have owner := validatorIndex_of_validatorPqRegistration? written
  exact fun _ => ⟨overwriteOrAppend_owners_prefix fun _ own => by simpa [owner] using own,
    List.prefix_refl _⟩

/-- A builder PQ registration request overwrites the registration of its key, or appends one. -/
theorem pqRegistrationsKept_processBuilderPqRegistrationRequest {heze : .heze ≤ fork}
    {request : BuilderPQRegistrationRequest}
    (computed : processBuilderPqRegistrationRequest state heze request = .ok after) :
    PqRegistrationsKept state after := by
  rcases processBuilderPqRegistrationRequest_cases computed with rfl | ⟨_, -, -, -, -, rfl⟩
  · exact .refl _
  exact fun _ => ⟨List.prefix_refl _, overwriteOrAppend_owners_prefix fun _ own => by
    simpa using own⟩

/-- The PQ registration requests of a payload keep the registrations before them. -/
theorem pqRegistrationsKept_processParentPqRegistrations
    {requests : ExecutionRequests preset fork}
    (computed : processParentPqRegistrations state requests = .ok after) :
    PqRegistrationsKept state after := by
  unfold processParentPqRegistrations at computed
  split at computed
  · obtain ⟨middle, validators, builders⟩ := bind_ok_iff.mp computed
    rw [← Array.foldlM_toList] at validators builders
    exact (PqRegistrationsKept.foldlM (fun _ _ _ step =>
      pqRegistrationsKept_processValidatorPqRegistrationRequest step) validators).trans
      (PqRegistrationsKept.foldlM (fun _ _ _ step =>
        pqRegistrationsKept_processBuilderPqRegistrationRequest step) builders)
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ .refl _

/-! ## The steps of a block -/

/-- A builder deposit request writes no registration. -/
theorem pqRegistrationsKept_processBuilderDepositRequest {gloas : .glamsterdam ≤ fork}
    {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    PqRegistrationsKept state after := by
  unfold processBuilderDepositRequest addBuilderToRegistry at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first | (cases computed; done) | (cases computed; exact .of_eq)

/-- A builder exit request keeps the registration of the builder. -/
theorem pqRegistrationsKept_processBuilderExitRequest {gloas : .glamsterdam ≤ fork}
    {request : BuilderExitRequest}
    (computed : processBuilderExitRequest config state gloas request = .ok after) :
    PqRegistrationsKept state after := by
  rcases processBuilderExitRequest_cases computed with rfl | ⟨_, _, _, _, _, exited⟩
  · exact .refl _
  · simp only [initiateBuilderExit, bind_ok_iff] at exited
    obtain ⟨_, _, _, _, set⟩ := exited
    obtain ⟨_, rfl⟩ := setBuilder_ok set
    exact .of_eq

/-- The payload of the parent writes the registrations only through its PQ requests. -/
theorem pqRegistrationsKept_processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    PqRegistrationsKept state after := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, _, _, _, _, _, _, settledOk, depositsOk, withdrawalsOk, consolidationsOk,
      buildersOk, exitsOk, registered, -, rfl⟩
  · exact .refl _
  have first : PqRegistrationsKept state settled := by
    rw [settleParentPayment_eq settledOk]
    exact .of_eq
  -- The last writes of the step keep the registrations that the requests wrote.
  have last := pqRegistrationsKept_processParentPqRegistrations registered
  exact first.trans <|
    (PqRegistrationsKept.of_writes <| (WritesRegistry.laws.foldlM
      (fun _ _ _ ok => writesRegistry_processDepositRequest ok) depositsOk).trans <|
      (WritesRegistry.laws.foldlM
        (fun _ _ _ ok => writesRegistry_processWithdrawalRequest ok) withdrawalsOk).trans <|
      WritesRegistry.laws.foldlM
        (fun _ _ _ ok => writesRegistry_processConsolidationRequest ok) consolidationsOk).trans <|
    (PqRegistrationsKept.foldlM
      (fun _ _ _ ok => pqRegistrationsKept_processBuilderDepositRequest ok) buildersOk).trans <|
    (PqRegistrationsKept.foldlM
      (fun _ _ _ ok => pqRegistrationsKept_processBuilderExitRequest ok) exitsOk).trans
    fun heze => last heze

/-- The withdrawals write no registration. -/
theorem pqRegistrationsKept_processWithdrawals {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals state capella payload = .ok after) :
    PqRegistrationsKept state after :=
  processWithdrawals_of PqRegistrationsKept (.refl _) (fun _ applied =>
    applyExpectedWithdrawals_of_setters PqRegistrationsKept .refl (fun one two => one.trans two)
      (fun step => by
        rw [applyWithdrawal_eq step]
        exact .of_eq)
      (fun _ _ => .of_eq) (fun _ _ => .of_eq) (fun _ _ => .of_eq) (fun _ _ => .of_eq)
      (fun _ _ => .of_eq) (fun _ _ => .of_eq) applied) computed

/-- The execution part of a block writes no registration. -/
theorem pqRegistrationsKept_processBlockExecution {engine : ExecutionEngine preset fork}
    {body : BeaconBlockBody preset fork} {bellatrix : .bellatrix ≤ fork}
    (computed : processBlockExecution config checks engine state body bellatrix = .ok after) :
    PqRegistrationsKept state after :=
  processBlockExecution_of_writes PqRegistrationsKept (.refl _) (fun one two => one.trans two)
    pqRegistrationsKept_processWithdrawals (fun _ _ => .of_eq) computed

/-- The steps of a block before its operations keep the registrations. -/
theorem pqRegistrationsKept_operationsInput {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork}
    (started : OperationsInput config checks engine state block after) :
    PqRegistrationsKept state after :=
  OperationsInput.step_of PqRegistrationsKept .refl (fun one two => one.trans two)
    (fun _ paid => pqRegistrationsKept_processParentExecutionPayload paid)
    (fun ok => by obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok; exact .of_eq)
    (fun _ executed => pqRegistrationsKept_processBlockExecution executed)
    (fun ok => by obtain ⟨_, rfl⟩ := processRandao_eq ok; exact .of_eq)
    (fun _ voted => by
      obtain ⟨_, _, rest⟩ := processEth1Data_eq voted
      rw [← rest]
      exact .of_eq)
    started

/-- A slashing of one validator of an attester slashing writes no registration. -/
theorem pqRegistrationsKept_slashIfSlashable {step next : BeaconState preset fork × Bool}
    {index : ValidatorIndex} (computed : slashIfSlashable config step index = .ok next) :
    PqRegistrationsKept step.1 next.1 := by
  obtain ⟨state, slashedAny⟩ := step
  obtain ⟨run, rfl⟩ := slashIfSlashable_steps computed
  exact run.result_of slashedAny (.refl _) fun _ _ slashed =>
    .of_writes (writesRegistry_slashValidator slashed)

/-- An attestation writes no registration. -/
theorem pqRegistrationsKept_processAttestation {attestation : Attestation preset fork}
    {parentSlot : Slot}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    PqRegistrationsKept state after := by
  by_cases altair : Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair] at computed
    obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
    have last : PqRegistrationsKept run.raised run.result := by
      rw [run.result_writes]
      exact .of_eq
    have flags : ∀ (current : Bool) (participation : EpochParticipation preset fork),
        PqRegistrationsKept state (setEpochParticipation state current participation) := by
      intro current participation
      rw [setEpochParticipation_eq]
      exact .of_eq
    exact (flags _ _).trans
      ((PqRegistrationsKept.of_writes (writesRegistry_increaseBalance run.raisedOk)).trans last)
  obtain ⟨_, _, _, _, _, recorded, _⟩ :=
    processAttestation_records (Nat.lt_of_not_le altair) computed
  have kept := recordPendingAttestation_ok recorded
  split at kept <;>
  · obtain ⟨_, rest⟩ := kept
    rw [← rest]
    exact .of_eq

/-- The operations of a block, exits included, write no registration. -/
theorem pqRegistrationsKept_processOperations {body : BeaconBlockBody preset fork}
    {parentSlot : Slot}
    (computed : processOperations config checks state body parentSlot = .ok after) :
    PqRegistrationsKept state after := by
  obtain ⟨_, _, _, proposersOk, slashingsOk, attestedOk, rest⟩ :=
    processOperations_folds_of PqRegistrationsKept .refl (fun one two => one.trans two)
      (fun ok => .of_writes (writesRegistry_processDeposit ok))
      (fun exited => .of_writes
        (writesRegistry_initiateValidatorExit (processVoluntaryExit_initiates exited)))
      (fun ok => by
        obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
        exact .of_writes (writesRegistry_setValidator run.nextOk))
      (fun ok => .of_writes (writesRegistry_processExecutionRequests ok)) computed
  exact (PqRegistrationsKept.foldlM (fun _ _ _ ok =>
      .of_writes (writesRegistry_slashValidator (slashValidator_of_processProposerSlashing ok)))
      proposersOk).trans <|
    (PqRegistrationsKept.foldlM (fun _ _ _ ok =>
      foldlM_ok_invariant (fun step => PqRegistrationsKept _ step.1)
        (fun _ _ _ before ok => before.trans (pqRegistrationsKept_slashIfSlashable ok))
        (show PqRegistrationsKept _ (_, false).1 from .refl _)
        (foldlM_slashIfSlashable_of_processAttesterSlashing ok)) slashingsOk).trans <|
    (PqRegistrationsKept.foldlM (fun _ _ _ ok => pqRegistrationsKept_processAttestation ok)
      attestedOk).trans rest

/-- A block only overwrites or appends PQ registrations. -/
theorem pqRegistrationsKept_processBlock {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork}
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after) :
    -- Each registration of `state` keeps its position and its owner in `after`.
    PqRegistrationsKept state after := by
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  exact (pqRegistrationsKept_operationsInput (.of_run run.input)).trans <|
    (pqRegistrationsKept_processOperations run.operatedOk).trans <|
    run.syncedStep_of PqRegistrationsKept .refl fun _ synced => by
      obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
      exact .of_eq

/-! ## The steps of an epoch -/

/-- No step of an epoch writes the registrations. -/
theorem pqRegistrationsKeptEpochFrameLaws : EpochFrameLaws (@PqRegistrationsKept preset fork) where
  refl := .refl
  trans one two := one.trans two
  setValidatorAt set _ _ _ _ _ := .of_writes (writesRegistry_setValidatorAt set)
  increaseBalance computed := .of_writes (writesRegistry_increaseBalance computed)
  decreaseBalance computed := .of_writes (writesRegistry_decreaseBalance computed)
  initiateValidatorExit computed := .of_writes (writesRegistry_initiateValidatorExit computed)
  addValidatorToRegistry added _ := .of_writes (writesRegistry_addValidatorToRegistry added)
  eth1DataVotes _ _ := .of_eq
  inactivityScores _ _ := .of_eq
  slashings _ _ := .of_eq
  historicalRoots _ _ := .of_eq
  historicalSummaries _ _ := .of_eq
  participationRecords _ := .of_eq
  pendingConsolidations _ _ := .of_eq
  syncCommittees _ _ _ := .of_eq
  ptcWindow _ _ := .of_eq
  randaoMixes _ _ := .of_eq
  proposerLookahead _ _ := .of_eq
  pendingDeposits _ _ _ := .of_eq

/-- Justification and finalization write no registration. -/
theorem pqRegistrationsKept_processJustificationAndFinalization
    (computed : processJustificationAndFinalization state = .ok after) :
    PqRegistrationsKept state after := by
  rw [processJustificationAndFinalization_eq computed]
  exact .of_eq

/-- The epoch transition keeps the PQ registrations. -/
theorem pqRegistrationsKept_processEpoch
    (computed : processEpoch config checks state = .ok after) :
    PqRegistrationsKept state after := by
  by_cases altair : .altair ≤ fork
  · rw [processEpoch_of_altair altair] at computed
    obtain ⟨_, rooted, justifiedOk, head, tail⟩ :=
      pqRegistrationsKeptEpochFrameLaws.processEpochAltair_rotationSplit (fun _ paid => by
        rw [processBuilderPendingPayments_eq paid]
        exact .of_eq) computed
    have rotated : PqRegistrationsKept rooted (processParticipationFlagUpdates rooted altair) :=
      .of_eq
    exact (pqRegistrationsKept_processJustificationAndFinalization justifiedOk).trans <|
      head.trans (rotated.trans tail)
  obtain ⟨_, justifiedOk, rest⟩ :=
    pqRegistrationsKeptEpochFrameLaws.processEpoch_split_of_lt_altair
      (Nat.lt_of_not_le altair) computed
  exact (pqRegistrationsKept_processJustificationAndFinalization justifiedOk).trans rest

/-! ## Slots and blocks -/

/-- One slot keeps the PQ registrations. -/
theorem pqRegistrationsKept_advanceSlot
    (computed : advanceSlot config checks state = .ok after) :
    PqRegistrationsKept state after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have cached : PqRegistrationsKept state run.cached := by
    obtain ⟨_, same⟩ := processSlot_ok run.cachedOk
    rw [same]
    exact .of_eq
  have epoched : PqRegistrationsKept run.cached run.epoched := by
    rcases processEpochIfLastSlot_cases run.epochedOk with ⟨-, epochOk⟩ | ⟨-, same⟩
    · exact pqRegistrationsKept_processEpoch epochOk
    · exact same ▸ .refl _
  exact cached.trans (epoched.trans .of_eq)

/-- Moving to a later slot keeps the PQ registrations. -/
theorem pqRegistrationsKept_processSlots {slot : Slot}
    -- Moving to `slot` takes `state` to `after`.
    (computed : processSlots config checks state slot = .ok after) :
    -- Each registration of `state` keeps its position and its owner in `after`.
    PqRegistrationsKept state after :=
  relation_of_processSlots PqRegistrationsKept .refl (fun one two => one.trans two)
    pqRegistrationsKept_advanceSlot computed

/-- From Heze, the transition of a block only overwrites or appends PQ registrations.

So the lists never shrink, and a validator or builder that has registered stays registered. -/
theorem pqRegistrationsKept_stateTransition {engine : ExecutionEngine preset fork}
    {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    -- The transition of the signed block takes `state` to `after`.
    (computed : stateTransition config checks engine state signed validateResult = .ok after) :
    -- Each registration of `state` keeps its position and its owner in `after`.
    PqRegistrationsKept state after := by
  obtain ⟨run, rfl⟩ := stateTransition_steps computed
  exact (pqRegistrationsKept_processSlots run.advancedOk).trans
    (pqRegistrationsKept_processBlock run.block.processedOk)

end EthLib.Consensus
