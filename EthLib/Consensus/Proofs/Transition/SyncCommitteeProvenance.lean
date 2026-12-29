module

public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Proofs.Transition.Committees
public import EthLib.Consensus.Proofs.Transition.Genesis
public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Proofs.SyncCommittee
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.RegistryWrites
import EthLib.Consensus.Proofs.Transition.RunKept
import EthLib.Consensus.Proofs.Transition.ValidatorKeys

/-!
# Registry provenance of sync committees

A successful draw reads each public key from the validator registry.

The block and epoch proofs traverse the concrete operations to retain the two committee fields.

The registry keys only grow by appending, so membership survives those operations and admissions.

Altair initializes both committees, and epoch rotation samples the next one again.

The same induction carries any property that every draw gives, such as the aggregate key.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork} {P : SyncCommittee preset → Prop}

/-- Every key of a drawn committee belongs to a validator active in the next epoch. -/
theorem getNextSyncCommittee_active {committee : SyncCommittee preset}
    (ok : getNextSyncCommittee state = .ok committee) :
    ∀ key ∈ committee.pubkeys.toList, ∃ (i : Nat) (v : Validator),
      state.validators.data[i]? = some v ∧ v.pubkey = key ∧
        isActiveValidator v (getCurrentEpoch state + 1) = true := by
  obtain ⟨indices, drawn, reads, _⟩ := getNextSyncCommittee_eq_ok_iff.mp ok
  intro key member
  obtain ⟨i, inside, equal⟩ := List.getElem_of_mem member
  obtain ⟨validator, found, keyEq⟩ := reads ⟨i, by simpa using inside⟩
  obtain ⟨_, candidatesOk, selected⟩ := getNextSyncCommitteeIndices_checked drawn
  have member := selected _
    (by simpa using indices.getElem_mem (i := i) (by simpa using inside))
  obtain ⟨v, read, isActive⟩ :=
    (mem_iff_of_getActiveValidatorIndicesChecked_ok candidatesOk).mp member
  have same : v = validator := Option.some.inj (read.symm.trans (getValidator_eq_ok_iff.mp found))
  subst v
  exact ⟨_, validator, getValidator_eq_ok_iff.mp found,
    keyEq.symm.trans (by simpa using equal), isActive⟩

/-- Every drawn key has a validator with an assigned activation epoch. -/
private theorem getNextSyncCommittee_keys {committee : SyncCommittee preset}
    (ok : getNextSyncCommittee state = .ok committee) :
    ∀ key ∈ committee.pubkeys.toList, ∃ (i : Nat) (v : Validator),
      state.validators.data[i]? = some v ∧ v.pubkey = key ∧
        v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
        v.activationEpoch.toNat ≤ (getCurrentEpoch state).toNat + 1 := by
  intro key member
  obtain ⟨i, v, found, keyEq, isActive⟩ := getNextSyncCommittee_active ok key member
  refine ⟨i, v, found, keyEq, Consensus.Internal.assigned_of_active isActive, ?_⟩
  exact Nat.le_trans (UInt64.le_iff_toNat_le.mp (activationLe_of_active isActive)) (by
    rw [UInt64.toNat_add]
    exact Nat.mod_le _ _)

/-- Every successful draw of a sync committee, at any fork, returns a committee with `P`. -/
private abbrev DrawGives (P : SyncCommittee preset → Prop) : Prop :=
  ∀ (fork : Fork) (state : BeaconState preset fork) (committee : SyncCommittee preset),
    getNextSyncCommittee state = .ok committee → P committee

/-- Both committees contain only keys whose activation epoch has been assigned.

Both committees also have the property `P`. -/
private def SyncCommitteeKeys (P : SyncCommittee preset → Prop)
    (state : BeaconState preset fork) : Prop :=
  ∀ altair : .altair ≤ fork ∧ fork < .pq,
    (∀ key ∈ (state.currentSyncCommittee altair).value.pubkeys.toList,
      ∃ (i : Nat) (v : Validator), state.validators.data[i]? = some v ∧ v.pubkey = key ∧
        v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
        v.activationEpoch.toNat ≤ (getCurrentEpoch state).toNat + 1) ∧
    (∀ key ∈ (state.nextSyncCommittee altair).value.pubkeys.toList,
      ∃ (i : Nat) (v : Validator), state.validators.data[i]? = some v ∧ v.pubkey = key ∧
        v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
        v.activationEpoch.toNat ≤ (getCurrentEpoch state).toNat + 1) ∧
    P (state.currentSyncCommittee altair).value ∧ P (state.nextSyncCommittee altair).value

/-- Both sync committees, the proposer lookahead and both windows of committees. -/
private def SameSyncCommittees (state after : BeaconState preset fork) : Prop :=
  after.currentSyncCommittee = state.currentSyncCommittee ∧
    after.nextSyncCommittee = state.nextSyncCommittee ∧
    after.proposerLookahead = state.proposerLookahead ∧ after.ptcWindow = state.ptcWindow ∧
    after.aggregationCommitteeWindow = state.aggregationCommitteeWindow

private theorem SameSyncCommittees.laws : KeptLaws (@SameSyncCommittees preset fork) :=
  (KeptLaws.eq _).and ((KeptLaws.eq _).and ((KeptLaws.eq _).and
    ((KeptLaws.eq _).and (KeptLaws.eq _))))

private theorem SameSyncCommittees.refl (state : BeaconState preset fork) :
    SameSyncCommittees state state :=
  laws.refl state

private theorem SameSyncCommittees.trans {a b c : BeaconState preset fork}
    (ab : SameSyncCommittees a b) (bc : SameSyncCommittees b c) : SameSyncCommittees a c :=
  laws.trans ab bc

/-- A step that writes only registry fields keeps the committees, the lookahead and the windows. -/
private theorem SameSyncCommittees.of_writes (step : WritesRegistry state after) :
    SameSyncCommittees state after :=
  step.keeps fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A step keeps the current and next sync committees. -/
private abbrev KeepsCommittees (state after : BeaconState preset fork) : Prop :=
  after.currentSyncCommittee = state.currentSyncCommittee ∧
    after.nextSyncCommittee = state.nextSyncCommittee

private theorem KeepsCommittees.trans {a b c : BeaconState preset fork}
    (ab : KeepsCommittees a b) (bc : KeepsCommittees b c) : KeepsCommittees a c :=
  ⟨bc.1.trans ab.1, bc.2.trans ab.2⟩

private theorem SameSyncCommittees.keeps {a b : BeaconState preset fork}
    (same : SameSyncCommittees a b) : KeepsCommittees a b := ⟨same.1, same.2.1⟩

private theorem SameSyncCommittees.foldlM {α ε : Type}
    {step : BeaconState preset fork → α → Except ε (BeaconState preset fork)}
    (keeps : ∀ s x t, step s x = .ok t → SameSyncCommittees s t) {items : List α}
    (ok : items.foldlM step state = .ok after) : SameSyncCommittees state after :=
  laws.foldlM keeps ok

namespace SameSyncCommittees

private theorem processBuilderDepositRequest {gloas : .glamsterdam ≤ fork}
    {request : BuilderDepositRequest}
    (ok : Consensus.processBuilderDepositRequest config checks state gloas request = .ok after) :
    SameSyncCommittees state after := by
  obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem processBuilderExitRequest {gloas : .glamsterdam ≤ fork}
    {request : BuilderExitRequest}
    (ok : Consensus.processBuilderExitRequest config state gloas request = .ok after) :
    SameSyncCommittees state after := by
  rcases processBuilderExitRequest_cases ok with rfl | ⟨_, _, _, _, _, exited⟩
  · exact .refl _
  · simp only [initiateBuilderExit, bind_ok_iff] at exited
    obtain ⟨_, _, _, _, set⟩ := exited
    obtain ⟨_, rfl⟩ := setBuilder_ok set
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (ok : Consensus.processParentExecutionPayload config checks state gloas body = .ok after) :
    SameSyncCommittees state after := by
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, _, _, exited, validatorRegistrations, builderRegistrations, _, _, settledOk,
      depositsOk, withdrawalsOk, consolidationsOk, buildersOk, exitsOk, -, requestedOk, -, rfl⟩
  · exact .refl _
  · have first : SameSyncCommittees state settled := by
      rw [settleParentPayment_eq settledOk]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    have kept := first.trans <|
      (of_writes <| (WritesRegistry.laws.foldlM
        (fun _ _ _ ok => writesRegistry_processDepositRequest ok) depositsOk).trans <|
        (WritesRegistry.laws.foldlM
          (fun _ _ _ ok => writesRegistry_processWithdrawalRequest ok) withdrawalsOk).trans <|
        WritesRegistry.laws.foldlM
          (fun _ _ _ ok => writesRegistry_processConsolidationRequest ok) consolidationsOk).trans <|
      (foldlM (fun _ _ _ ok => processBuilderDepositRequest ok) buildersOk).trans <|
      (foldlM (fun _ _ _ ok => processBuilderExitRequest ok) exitsOk).trans <|
      (show SameSyncCommittees exited { exited with
        validatorPqRegistrations := validatorRegistrations
        builderPqRegistrations := builderRegistrations } from ⟨rfl, rfl, rfl, rfl, rfl⟩).trans <|
      processParentVoluntaryExits_rel SameSyncCommittees .refl (fun one two => one.trans two)
        (fun ok => of_writes (writesRegistry_processVoluntaryExitRequest ok)) requestedOk
    exact kept

private theorem applyExpectedWithdrawals {capella : .shapella ≤ fork}
    {expected : ExpectedWithdrawals}
    (ok : Consensus.applyExpectedWithdrawals state capella expected = .ok after) :
    SameSyncCommittees state after := by
  apply applyExpectedWithdrawals_of_setters SameSyncCommittees .refl
    (fun one two => one.trans two) (fun step => by
      rw [applyWithdrawal_eq step]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩) (computed := ok)
  all_goals exact fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem processWithdrawals {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (ok : Consensus.processWithdrawals state capella payload = .ok after) :
    SameSyncCommittees state after :=
  processWithdrawals_of SameSyncCommittees (.refl _) (fun _ => applyExpectedWithdrawals) ok

private theorem processProposerSlashing {slashing : ProposerSlashing _}
    (ok : Consensus.processProposerSlashing config checks state slashing = .ok after) :
    SameSyncCommittees state after := by
  have slashed := slashValidator_of_processProposerSlashing ok
  exact of_writes (writesRegistry_slashValidator slashed)

private theorem slashIfSlashable {step next : BeaconState preset fork × Bool}
    {index : ValidatorIndex} (ok : Consensus.slashIfSlashable config step index = .ok next) :
    SameSyncCommittees step.1 next.1 := by
  obtain ⟨state, slashedAny⟩ := step
  obtain ⟨run, rfl⟩ := slashIfSlashable_steps ok
  exact run.result_of slashedAny (.refl _) fun _ _ slashed =>
    of_writes (writesRegistry_slashValidator slashed)

private theorem processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (ok : Consensus.processAttesterSlashing config checks state slashing = .ok after) :
    SameSyncCommittees state after := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing ok
  exact foldlM_ok_invariant (fun step => SameSyncCommittees state step.1)
    (fun _ _ _ before ok => before.trans (slashIfSlashable ok))
    (show SameSyncCommittees state (state, false).1 from .refl state) folded

private theorem processAttestation {attestation : Attestation preset fork} {parentSlot : Slot}
    (ok : Consensus.processAttestation config checks state parentSlot attestation = .ok after) :
    SameSyncCommittees state after := by
  by_cases altair : Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair] at ok
    obtain ⟨run, rfl⟩ := processAttestationAltair_steps ok
    have last : SameSyncCommittees run.raised run.result := by
      rw [run.result_writes]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    have flags : ∀ (current : Bool) (participation : EpochParticipation preset fork),
        SameSyncCommittees state (setEpochParticipation state current participation) := by
      intro current participation
      rw [setEpochParticipation_eq]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact (flags _ _).trans ((of_writes (writesRegistry_increaseBalance run.raisedOk)).trans last)
  obtain ⟨_, _, _, _, _, recorded, _⟩ := processAttestation_records (Nat.lt_of_not_le altair) ok
  have kept := recordPendingAttestation_ok recorded
  split at kept <;>
  · obtain ⟨_, rest⟩ := kept
    rw [← rest]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    (ok : Consensus.processBlsToExecutionChange config checks state signed = .ok after) :
    SameSyncCommittees state after := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
  have set := run.nextOk
  exact of_writes (writesRegistry_setValidator set)

/-- Block operations keep both committees, one fold of the operations at a time. -/
private theorem processOperations {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    (ok : Consensus.processOperations config checks state body parentSlot = .ok after) :
    SameSyncCommittees state after ∧ RegistryLifecycle state after := by
  let R := fun a b : BeaconState preset fork =>
    SameSyncCommittees a b ∧ RegistryLifecycle a b
  have refl (a) : R a a := ⟨.refl a, .refl a⟩
  have trans {a b c} (one : R a b) (two : R b c) : R a c :=
    ⟨one.1.trans two.1, one.2.trans two.2⟩
  have fold {α : Type} {step : BeaconState preset fork → α → Except TransitionError _}
      (each : ∀ a x b, step a x = .ok b → R a b)
      {a b : BeaconState preset fork} {items : List α} (ok : items.foldlM step a = .ok b) :
      R a b := (foldlM_ok_steps R refl (fun one two => trans one two) each ok).1
  obtain ⟨_, _, _, proposersOk, slashingsOk, attestedOk, rest⟩ :=
    processOperations_folds_of R refl (fun one two => trans one two)
      (fun ok => ⟨of_writes (writesRegistry_processDeposit ok),
        registryLifecycle_processDeposit ok⟩)
      (fun exited => ⟨of_writes
        (writesRegistry_initiateValidatorExit (processVoluntaryExit_initiates exited)),
        registryLifecycle_processVoluntaryExit exited⟩)
      (fun ok => ⟨processBlsToExecutionChange ok, registryLifecycle_processBlsToExecutionChange ok⟩)
      (fun ok => ⟨of_writes (writesRegistry_processExecutionRequests ok),
        registryLifecycle_processExecutionRequests ok⟩) ok
  exact trans (fold (fun _ _ _ ok =>
    ⟨processProposerSlashing ok, registryLifecycle_processProposerSlashing ok⟩) proposersOk) <|
    trans (fold (fun _ _ _ ok =>
      ⟨processAttesterSlashing ok, registryLifecycle_processAttesterSlashing ok⟩) slashingsOk) <|
    trans (fold (fun _ _ _ ok =>
      ⟨processAttestation ok, registryLifecycle_processAttestation ok⟩) attestedOk) rest

private theorem processBlockExecution {body : BeaconBlockBody preset fork}
    {engine : ExecutionEngine preset fork} {bellatrix : .bellatrix ≤ fork}
    (ok : Consensus.processBlockExecution config checks engine state body bellatrix = .ok after) :
    SameSyncCommittees state after :=
  processBlockExecution_of_writes SameSyncCommittees (.refl _) (fun one two => one.trans two)
    processWithdrawals (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) ok

private theorem processBlockHeader {block : BeaconBlock preset fork}
    (ok : Consensus.processBlockHeader state block = .ok after) :
    SameSyncCommittees state after := by
  obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem processRandao {body : BeaconBlockBody preset fork}
    (ok : Consensus.processRandao config checks state body = .ok after) :
    SameSyncCommittees state after := by
  obtain ⟨_, rfl⟩ := processRandao_eq ok
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem processEth1Data {before : fork < .hegota} {body : BeaconBlockBody preset fork}
    (ok : Consensus.processEth1Data before state body = .ok after) :
    SameSyncCommittees state after := by
  obtain ⟨_, _, rest⟩ := processEth1Data_eq ok
  rw [← rest]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The steps of a block before its operations keep both committees.

A block frame does not carry the committees.

So the parent payload and the execution part keep their own short proofs. -/
private theorem operationsInput {block : BeaconBlock preset fork}
    {engine : ExecutionEngine preset fork}
    (started : OperationsInput config checks engine state block after) :
    SameSyncCommittees state after :=
  OperationsInput.step_of SameSyncCommittees .refl (fun one two => one.trans two)
    (fun _ paid => processParentExecutionPayload paid) processBlockHeader
    (fun _ executed => processBlockExecution executed) processRandao
    (fun _ voted => processEth1Data voted) started

/-- A block keeps both committees, through each step of the block. -/
private theorem processBlock {block : BeaconBlock preset fork}
    {engine : ExecutionEngine preset fork}
    (ok : Consensus.processBlock config checks engine state block = .ok after) :
    SameSyncCommittees state after := by
  obtain ⟨run, rfl⟩ := processBlock_ok ok
  have head : SameSyncCommittees state run.input.result := operationsInput (.of_run run.input)
  have tail : SameSyncCommittees run.operated run.result :=
    run.syncedStep_of SameSyncCommittees .refl fun _ synced => by
      obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
      exact .refl _
  exact head.trans ((processOperations run.operatedOk).1.trans tail)

private theorem applyDeltas {rewards penalties : Array Gwei} {index : Nat}
    (ok : Consensus.applyDeltas rewards penalties state index = .ok after) :
    SameSyncCommittees state after := by
  simp only [Consensus.applyDeltas, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨_, _, _, _, _, raised, _, _, lowered⟩ := ok
  exact of_writes ((writesRegistry_increaseBalance raised).trans
    (writesRegistry_decreaseBalance lowered))

private theorem applyAllDeltas {deltas : RewardsAndPenalties}
    (ok : Consensus.applyAllDeltas state deltas = .ok after) : SameSyncCommittees state after :=
  foldlM (fun _ _ _ ok => applyDeltas ok) ok

private theorem processRewardsAndPenalties
    (ok : Consensus.processRewardsAndPenalties config state = .ok after) :
    SameSyncCommittees state after := by
  unfold Consensus.processRewardsAndPenalties at ok
  split at ok
  · cases ok; exact .refl _
  split at ok
  · simp only [bind_ok_iff] at ok
    obtain ⟨_, _, _, _, applied⟩ := ok
    exact foldlM (fun _ _ _ ok => applyAllDeltas ok) applied
  · obtain ⟨_, _, applied⟩ := bind_ok_iff.mp ok
    exact applyAllDeltas applied

private theorem updateRegistryEntry {index : Nat}
    (ok : Consensus.updateRegistryEntry config state index = .ok after) :
    SameSyncCommittees state after := by
  simp only [Consensus.updateRegistryEntry, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨_, _, _, _, _, marked, ok⟩ := ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, exited⟩ := ok
    exact of_writes ((writesRegistry_setValidatorAt marked).trans
      (writesRegistry_initiateValidatorExit exited))
  · cases ok; exact of_writes (writesRegistry_setValidatorAt marked)

private theorem activateValidator {index : ValidatorIndex}
    (ok : Consensus.activateValidator state index = .ok after) :
    SameSyncCommittees state after := by
  simp only [Consensus.activateValidator, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨_, _, _, _, set⟩ := ok
  exact of_writes (writesRegistry_setValidator set)

private theorem updateRegistryEntryElectra {activationEpoch : Epoch} {index : Nat}
    (ok : Consensus.updateRegistryEntryElectra config activationEpoch state index = .ok after) :
    SameSyncCommittees state after := by
  obtain ⟨_, -, ⟨-, _, -, set⟩ | ⟨-, -, _, -, exited⟩ | ⟨-, -, -, set⟩ | ⟨-, -, -, rfl⟩⟩ :=
    updateRegistryEntryElectra_steps ok
  · exact of_writes (writesRegistry_setValidatorAt set)
  · exact of_writes (writesRegistry_initiateValidatorExit exited)
  · exact of_writes (writesRegistry_setValidatorAt set)
  · exact .refl _

private theorem processRegistryUpdates
    (ok : Consensus.processRegistryUpdates config state = .ok after) :
    SameSyncCommittees state after := by
  by_cases electra : .pectra ≤ fork
  · exact processRegistryUpdates_invariant_of_electra electra (SameSyncCommittees state)
      (fun _ _ _ _ _ before ok => before.trans (updateRegistryEntryElectra ok)) (.refl state) ok
  obtain ⟨_, _, updated, _, activated⟩ :=
    processRegistryUpdates_ok_of_lt_electra (Nat.lt_of_not_le electra) ok
  exact (foldlM (fun _ _ _ ok => updateRegistryEntry ok) updated).trans
    (foldlM (fun _ _ _ ok => activateValidator ok) activated)

private theorem processSlashings (ok : Consensus.processSlashings state = .ok after) :
    SameSyncCommittees state after :=
  processSlashings_rel SameSyncCommittees SameSyncCommittees.refl SameSyncCommittees.trans
    (fun lowered => of_writes (writesRegistry_decreaseBalance lowered)) ok

private theorem processEffectiveBalanceUpdates
    (ok : Consensus.processEffectiveBalanceUpdates state = .ok after) :
    SameSyncCommittees state after := by
  refine Consensus.processEffectiveBalanceUpdates_induction (SameSyncCommittees state)
    (fun _ _ _ before ok => before.trans ?_) (.refl state) ok
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨_, _, _, _, _, _, set⟩ := ok
  exact of_writes (writesRegistry_setValidatorAt set)

private theorem passPendingConsolidations {nextEpoch : Epoch} :
    ∀ {consolidations : List PendingConsolidation} {state : BeaconState preset fork}
      {result : BeaconState preset fork × Nat},
      Consensus.passPendingConsolidations nextEpoch state consolidations = .ok result →
      SameSyncCommittees state result.1
  | [], _, _, ok => by
    cases ok; exact .refl _
  | consolidation :: rest, state, result, ok => by
    obtain ⟨_, -, ⟨-, passed, read, passedOk, rfl⟩ | ⟨-, -, rfl⟩ |
      ⟨-, -, _, _, _, passed, read, -, loweredOk, raisedOk, passedOk, rfl⟩⟩ :=
      passPendingConsolidations_steps ok
    · exact passPendingConsolidations (result := (passed, read)) passedOk
    · exact .refl _
    exact (of_writes ((writesRegistry_decreaseBalance loweredOk).trans
      (writesRegistry_increaseBalance raisedOk))).trans
      (passPendingConsolidations (result := (passed, read)) passedOk)

private theorem processPendingDeposits {electra : .pectra ≤ fork}
    (ok : Consensus.processPendingDeposits config checks state electra = .ok after) :
    SameSyncCommittees state after := by
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied ok
  -- Each deposit applied keeps the sync committees, and the writes after them touch neither.
  exact (foldlM_ok_invariant (SameSyncCommittees state)
    (fun _ _ _ prior step => prior.trans (of_writes (writesRegistry_applyPendingDeposit step)))
    (.refl _) run.applies :)

private theorem processPendingConsolidations {electra : .pectra ≤ fork}
    (ok : Consensus.processPendingConsolidations state electra = .ok after) :
    SameSyncCommittees state after := by
  obtain ⟨-, _, _, _, passed, -, rfl⟩ := processPendingConsolidations_eq ok
  exact passPendingConsolidations passed

private theorem processInactivityUpdates {altair : .altair ≤ fork}
    (ok : Consensus.processInactivityUpdates config state altair = .ok after) :
    SameSyncCommittees state after := by
  unfold Consensus.processInactivityUpdates at ok
  split at ok
  · cases ok; exact .refl _
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, _, _, _, rfl⟩ := ok
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem processEth1DataReset {before : fork < .hegota}
    (ok : Consensus.processEth1DataReset before state = .ok after) :
    SameSyncCommittees state after := by
  simp only [Consensus.processEth1DataReset, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨_, _, ok⟩ := ok
  split at ok
  · cases ok
  split at ok <;> cases ok <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem processSlashingsReset (ok : Consensus.processSlashingsReset state = .ok after) :
    SameSyncCommittees state after := by
  obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq ok
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem processRandaoMixesReset (ok : Consensus.processRandaoMixesReset state = .ok after) :
    SameSyncCommittees state after := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq ok
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem processHistoricalRootsUpdate {before : fork < .shapella}
    (ok : Consensus.processHistoricalRootsUpdate state before = .ok after) :
    SameSyncCommittees state after := by
  unfold Consensus.processHistoricalRootsUpdate at ok
  simp only [bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨_, _, ok⟩ := ok
  split at ok
  · cases ok
  split at ok
  · simp only [bind_ok_iff, liftSsz_ok, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, _, _, _, rfl⟩ := ok
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases ok; exact .refl _

private theorem processHistoricalSummariesUpdate {capella : .shapella ≤ fork}
    (ok : Consensus.processHistoricalSummariesUpdate state capella = .ok after) :
    SameSyncCommittees state after := by
  unfold Consensus.processHistoricalSummariesUpdate at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  repeat' (split at ok <;> try cases ok)
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem processJustificationAndFinalization
    (ok : Consensus.processJustificationAndFinalization config state = .ok after) :
    SameSyncCommittees state after := by
  rcases processJustificationAndFinalization_ok ok with rfl | ⟨_, _, _, weighed⟩
  · exact .refl _
  · -- The weighing writes only the three checkpoints and the bits of justification.
    rw [← weighJustificationAndFinalization_frame weighed]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem queuePreActivation {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (ok : Consensus.queuePreActivation state electra index = .ok after) :
    SameSyncCommittees state after := by
  obtain ⟨_, _, _, rfl⟩ := queuePreActivation_writes ok
  exact of_writes .of_eq

private theorem queueCompoundingExcess {electra : .pectra ≤ fork} {index : Nat}
    (ok : Consensus.queueCompoundingExcess state electra index = .ok after) :
    SameSyncCommittees state after := by
  rcases queueCompoundingExcess_cases ok with rfl | ⟨_, -, -, queued⟩
  · exact .refl _
  · exact of_writes (writesRegistry_queueExcessActiveBalance queued)

end SameSyncCommittees

/-- A key with an assigned activation epoch keeps it, and its property, in a later registry.

The later state may be of another fork. -/
private theorem assigned_key_transfer {post : Fork} {later : BeaconState preset post}
    -- A property of an epoch.
    (P : Epoch → Prop)
    -- The keys of `state` are a prefix of the keys of `after`.
    (keys : validatorKeys state <+: validatorKeys later)
    -- The registry keeps each validator at its index, with its assigned epochs.
    (life : RegistryLifecycle state later)
    -- A key.
    (key : BLSPubkey)
    -- In `state`, a validator `v` at a position `i` has the key.
    (prior : ∃ (i : Nat) (v : Validator),
      state.validators.data[i]? = some v ∧ v.pubkey = key ∧
      -- Its activation epoch is assigned.
      v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ P v.activationEpoch) :
    -- In `after`, a validator `v` at a position `i` has the key.
    ∃ (i : Nat) (v : Validator), later.validators.data[i]? = some v ∧ v.pubkey = key ∧
      v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ P v.activationEpoch := by
  obtain ⟨i, v, found, keyEq, assigned, property⟩ := prior
  obtain ⟨w, read, kept⟩ := life.validators i v found
  have pubkey : w.pubkey = v.pubkey := by
    obtain ⟨suffix, eq⟩ := keys
    have entry : (validatorKeys later)[i]? = (validatorKeys state)[i]? := by
      rw [← eq, List.getElem?_append_left]
      simpa [validatorKeys] using (Array.getElem?_eq_some_iff.mp found).1
    simpa [validatorKeys, List.getElem?_map, found, read] using entry
  exact ⟨i, w, read, pubkey.trans keyEq,
    (fun far => assigned ((kept.activationEpoch assigned).symm.trans far)),
    (kept.activationEpoch assigned) ▸ property⟩

private theorem SyncCommitteeKeys.transfer
    -- In `state`, both committees hold keys assigned activation by the next epoch, and have `P`.
    (holds : SyncCommitteeKeys P state)
    -- The current sync committee stays.
    (same : after.currentSyncCommittee = state.currentSyncCommittee ∧
      -- The next sync committee stays.
      after.nextSyncCommittee = state.nextSyncCommittee)
    -- The keys of `state` are a prefix of the keys of `after`.
    (keys : validatorKeys state <+: validatorKeys after)
    -- The registry keeps each validator at its index, with its assigned epochs.
    (life : RegistryLifecycle state after)
    -- The current epoch does not move back.
    (forward : (getCurrentEpoch state).toNat ≤ (getCurrentEpoch after).toNat := by
      first | assumption | exact Nat.le_refl _) :
    -- In `after`, both committees hold keys assigned activation by the next epoch, and have `P`.
    SyncCommitteeKeys P after := by
  intro altair
  obtain ⟨current, next, currentHas, nextHas⟩ := holds altair
  refine ⟨?_, ?_, by rw [same.1]; exact currentHas, by rw [same.2]; exact nextHas⟩
  · intro key member
    rw [same.1] at member
    obtain ⟨i, v, found, keyed, assigned, bounded⟩ :=
      assigned_key_transfer (fun e => e.toNat ≤ (getCurrentEpoch state).toNat + 1)
        keys life key (current key member)
    exact ⟨i, v, found, keyed, assigned, by omega⟩
  · intro key member
    rw [same.2] at member
    obtain ⟨i, v, found, keyed, assigned, bounded⟩ :=
      assigned_key_transfer (fun e => e.toNat ≤ (getCurrentEpoch state).toNat + 1)
        keys life key (next key member)
    exact ⟨i, v, found, keyed, assigned, by omega⟩

/-- A step keeps the provenance of the committees and the slot.

It keeps both sync committees unless the epoch ahead starts a period. -/
private def CommitteeStep (P : SyncCommittee preset → Prop)
    (state after : BeaconState preset fork) : Prop :=
  (SyncCommitteeKeys P state → SyncCommitteeKeys P after) ∧ after.slot = state.slot ∧
    ((getCurrentEpoch state + 1) % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD ≠ 0 →
      KeepsCommittees state after)

private theorem CommitteeStep.refl (state : BeaconState preset fork) :
    CommitteeStep P state state :=
  ⟨id, rfl, fun _ => ⟨rfl, rfl⟩⟩

private theorem CommitteeStep.trans {a b c : BeaconState preset fork}
    (ab : CommitteeStep P a b) (bc : CommitteeStep P b c) : CommitteeStep P a c := by
  refine ⟨bc.1 ∘ ab.1, bc.2.1.trans ab.2.1, fun inside => ?_⟩
  have epoch : getCurrentEpoch b = getCurrentEpoch a := by simp only [getCurrentEpoch, ab.2.1]
  exact (ab.2.2 inside).trans (bc.2.2 (by rw [epoch]; exact inside))

namespace SyncCommitteeKeys

/-- Genesis initialization returns only a Phase 0 state, which has no sync committees. -/
private theorem genesis {g : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) :
    SyncCommitteeKeys P g.state := by
  intro altair
  exact (Nat.not_le_of_lt genesis.before altair.1).elim

/-- Altair initializes both committees by a successful draw from the resulting registry. -/
private theorem upgradeToAltair (drawn : DrawGives P) {pre : BeaconState preset .phase0}
    {post : BeaconState preset .altair}
    (ok : Consensus.upgradeToAltair config pre = .ok post) : SyncCommitteeKeys P post := by
  simp only [Consensus.upgradeToAltair, bind_ok_iff, liftAccessor_ok,
    pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨translated, _, committee, committeeOk, rfl⟩ := ok
  intro _
  exact ⟨getNextSyncCommittee_keys committeeOk, getNextSyncCommittee_keys committeeOk,
    drawn _ _ _ committeeOk, drawn _ _ _ committeeOk⟩

/-- Rotation retains the previous next committee and draws the new next one from the registry. -/
private theorem processSyncCommitteeUpdates (drawn : DrawGives P)
    {altair : .altair ≤ fork ∧ fork < .pq} (holds : SyncCommitteeKeys P state)
    (ok : Consensus.processSyncCommitteeUpdates state altair = .ok after) :
    SyncCommitteeKeys P after := by
  simp only [Consensus.processSyncCommitteeUpdates, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨next, _, ok⟩ := ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨committee, committeeOk, rfl⟩ := ok
    intro _
    obtain ⟨-, next, -, nextHas⟩ := holds altair
    exact ⟨next, getNextSyncCommittee_keys committeeOk, nextHas, drawn _ _ _ committeeOk⟩
  · cases ok
    exact holds

/-- An epoch stage other than the four updates keeps the committees and both windows. -/
private theorem stage_same (altair : .altair ≤ fork) {k : EpochStage}
    (other : k ≠ .syncCommittees) (look : k ≠ .proposerLookahead) (ptc : k ≠ .ptcWindow)
    (agg : k ≠ .aggregationWindow) {a b : BeaconState preset fork}
    (edge : EpochStage.Edge config checks k a b) : SameSyncCommittees a b := by
  cases k <;> simp only [EpochStage.Edge, altair, ↓reduceDIte] at edge
  case justification => exact (SameSyncCommittees.processJustificationAndFinalization edge)
  case inactivity => exact (SameSyncCommittees.processInactivityUpdates edge)
  case rewards => exact (SameSyncCommittees.processRewardsAndPenalties edge)
  case registry => exact (SameSyncCommittees.processRegistryUpdates edge)
  case slashings => exact (SameSyncCommittees.processSlashings edge)
  case eth1Reset =>
    split at edge
    · exact (SameSyncCommittees.processEth1DataReset edge)
    · subst edge
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  case pendingDeposits =>
    split at edge
    · exact (SameSyncCommittees.processPendingDeposits edge)
    · subst edge
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  case pendingConsolidations =>
    split at edge
    · exact (SameSyncCommittees.processPendingConsolidations edge)
    · subst edge
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  case payments =>
    split at edge
    · rw [processBuilderPendingPayments_eq edge]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · subst edge
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  case effectiveBalances => exact (SameSyncCommittees.processEffectiveBalanceUpdates edge)
  case slashingsReset => exact (SameSyncCommittees.processSlashingsReset edge)
  case randaoReset => exact (SameSyncCommittees.processRandaoMixesReset edge)
  case history =>
    split at edge
    · exact (SameSyncCommittees.processHistoricalSummariesUpdate edge)
    · exact (SameSyncCommittees.processHistoricalRootsUpdate edge)
  case participation =>
    subst edge
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  case syncCommittees => exact absurd rfl other
  case proposerLookahead => exact absurd rfl look
  case ptcWindow => exact absurd rfl ptc
  case aggregationWindow => exact absurd rfl agg

/-- The payload window update keeps the committees, the lookahead and the aggregation window. -/
private theorem stage_ptcWindow {a b : BeaconState preset fork}
    (edge : EpochStage.Edge config checks .ptcWindow a b) :
    KeepsCommittees a b ∧ b.proposerLookahead = a.proposerLookahead ∧
      b.aggregationCommitteeWindow = a.aggregationCommitteeWindow := by
  simp only [EpochStage.Edge] at edge
  split at edge
  · simp only [processPtcWindow, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
    obtain ⟨_, _, _, _, rfl⟩ := edge
    exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  · subst edge
    exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- The aggregation window update keeps the committees, the lookahead and the payload window. -/
private theorem stage_aggregationWindow {a b : BeaconState preset fork}
    (edge : EpochStage.Edge config checks .aggregationWindow a b) :
    KeepsCommittees a b ∧ b.proposerLookahead = a.proposerLookahead ∧
      b.ptcWindow = a.ptcWindow := by
  simp only [EpochStage.Edge] at edge
  split at edge
  · simp only [processAggregationCommitteeWindow, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at edge
    obtain ⟨_, _, rfl⟩ := edge
    exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  · subst edge
    exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- Every epoch stage but the committee update keeps both committees. -/
private theorem stage_keeps (altair : .altair ≤ fork) {k : EpochStage}
    (other : k ≠ .syncCommittees) {a b : BeaconState preset fork}
    (edge : EpochStage.Edge config checks k a b) : KeepsCommittees a b := by
  by_cases look : k = .proposerLookahead
  · subst look
    simp only [EpochStage.Edge] at edge
    split at edge
    · simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      exact ⟨rfl, rfl⟩
    · subst edge
      exact ⟨rfl, rfl⟩
  by_cases ptc : k = .ptcWindow
  · subst ptc
    exact (stage_ptcWindow edge).1
  by_cases agg : k = .aggregationWindow
  · subst agg
    exact (stage_aggregationWindow edge).1
  · exact (stage_same altair other look ptc agg edge).keeps

/-- Every epoch stage but the lookahead update keeps the lookahead. -/
private theorem stage_lookahead (altair : .altair ≤ fork) {k : EpochStage}
    (look : k ≠ .proposerLookahead) {a b : BeaconState preset fork}
    (edge : EpochStage.Edge config checks k a b) : b.proposerLookahead = a.proposerLookahead := by
  by_cases sync : k = .syncCommittees
  · subst sync
    simp only [EpochStage.Edge] at edge
    split at edge
    · unfold Consensus.processSyncCommitteeUpdates at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals rfl
    · subst edge
      rfl
  by_cases ptc : k = .ptcWindow
  · subst ptc
    exact (stage_ptcWindow edge).2.1
  by_cases agg : k = .aggregationWindow
  · subst agg
    exact (stage_aggregationWindow edge).2.1
  · exact (stage_same altair sync look ptc agg edge).2.2.1

/-- Every epoch stage but the window update keeps the window of payload committees. -/
private theorem stage_ptcWindow_kept (altair : .altair ≤ fork) {k : EpochStage}
    (ptc : k ≠ .ptcWindow) {a b : BeaconState preset fork}
    (edge : EpochStage.Edge config checks k a b) : b.ptcWindow = a.ptcWindow := by
  by_cases sync : k = .syncCommittees
  · subst sync
    simp only [EpochStage.Edge] at edge
    split at edge
    · unfold Consensus.processSyncCommitteeUpdates at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals rfl
    · subst edge
      rfl
  by_cases look : k = .proposerLookahead
  · subst look
    simp only [EpochStage.Edge] at edge
    split at edge
    · simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      rfl
    · subst edge
      rfl
  by_cases agg : k = .aggregationWindow
  · subst agg
    exact (stage_aggregationWindow edge).2.2
  · exact (stage_same altair sync look ptc agg edge).2.2.2.1

/-- Every epoch stage but the window update keeps the window of aggregation committees. -/
private theorem stage_aggregationWindow_kept (altair : .altair ≤ fork) {k : EpochStage}
    (agg : k ≠ .aggregationWindow) {a b : BeaconState preset fork}
    (edge : EpochStage.Edge config checks k a b) :
    b.aggregationCommitteeWindow = a.aggregationCommitteeWindow := by
  by_cases sync : k = .syncCommittees
  · subst sync
    simp only [EpochStage.Edge] at edge
    split at edge
    · unfold Consensus.processSyncCommitteeUpdates at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals rfl
    · subst edge
      rfl
  by_cases look : k = .proposerLookahead
  · subst look
    simp only [EpochStage.Edge] at edge
    split at edge
    · simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      rfl
    · subst edge
      rfl
  by_cases ptc : k = .ptcWindow
  · subst ptc
    exact (stage_ptcWindow edge).2.2
  · exact (stage_same altair sync look ptc agg edge).2.2.2.2

/-- An epoch keeps committee provenance and the slot.

It keeps both committees unless the epoch ahead starts a period.

Every stage but the committee update keeps both committees and the key prefix of the registry. -/
private theorem processEpochStep (drawn : DrawGives P)
    (ok : Consensus.processEpoch config checks state = .ok after) :
    CommitteeStep P state after := by
  -- Before Altair there are no sync committees, so the provenance holds.
  by_cases altair : Fork.altair ≤ fork
  case neg =>
    obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame ok
    exact ⟨fun _ altair' => absurd altair'.1 altair,
      frame.slot.trans (processJustificationAndFinalization_slot justifiedOk),
      fun _ => ⟨funext fun altair' => absurd altair'.1 altair,
        funext fun altair' => absurd altair'.1 altair⟩⟩
  refine (processEpoch_trace ok).transport (fun s t => CommitteeStep P s t) CommitteeStep.refl
    (fun one two => one.trans two) ?_
  intro k _ a b computed
  have edge := EpochStage.action_cases.mp computed
  have life := edge.registryLifecycle
  have slot := edge.slot_eq
  have keeps : k ≠ .syncCommittees → KeepsCommittees a b := fun other =>
    stage_keeps altair other edge
  have forward : (getCurrentEpoch a).toNat ≤ (getCurrentEpoch b).toNat := by
    simp only [getCurrentEpoch, slot, Nat.le_refl]
  cases k <;> simp only [EpochStage.Edge, altair, ↓reduceDIte] at edge
  case justification =>
    refine ⟨fun held => ?_, slot, fun _ => keeps nofun⟩
    exact held.transfer (And.imp_right And.left
      (SameSyncCommittees.processJustificationAndFinalization edge))
      (by
        simp only [validatorKeys, (processJustificationAndFinalization_keeps edge).2.2.2.2.2.1]
        exact List.prefix_refl _) life
  case inactivity =>
    refine ⟨fun held => ?_, slot, fun _ => keeps nofun⟩
    exact held.transfer (And.imp_right And.left (SameSyncCommittees.processInactivityUpdates edge))
      (frame_processInactivityUpdates edge).pubkeysPrefix life
  case rewards =>
    refine ⟨fun held => ?_, slot, fun _ => keeps nofun⟩
    exact held.transfer (And.imp_right And.left
      (SameSyncCommittees.processRewardsAndPenalties edge))
      (frame_processRewardsAndPenalties edge).pubkeysPrefix life
  case registry =>
    refine ⟨fun held => ?_, slot, fun _ => keeps nofun⟩
    exact held.transfer (And.imp_right And.left (SameSyncCommittees.processRegistryUpdates edge))
      (frame_processRegistryUpdates edge).pubkeysPrefix life
  case slashings =>
    refine ⟨fun held => ?_, slot, fun _ => keeps nofun⟩
    exact held.transfer (And.imp_right And.left (SameSyncCommittees.processSlashings edge))
      (frame_processSlashings edge).pubkeysPrefix life
  case eth1Reset =>
    split at edge
    · refine ⟨fun held => ?_, slot, fun _ => keeps nofun⟩
      exact held.transfer (And.imp_right And.left (SameSyncCommittees.processEth1DataReset edge))
        (frame_processEth1DataReset edge).pubkeysPrefix life
    · subst edge
      exact CommitteeStep.refl _
  case pendingDeposits =>
    split at edge
    · refine ⟨fun held => ?_, slot, fun _ => keeps nofun⟩
      exact held.transfer (And.imp_right And.left (SameSyncCommittees.processPendingDeposits edge))
        (frame_processPendingDeposits edge).pubkeysPrefix life
    · subst edge
      exact CommitteeStep.refl _
  case pendingConsolidations =>
    split at edge
    · refine ⟨fun held => ?_, slot, fun _ => keeps nofun⟩
      exact held.transfer (And.imp_right And.left
        (SameSyncCommittees.processPendingConsolidations edge))
        (frame_processPendingConsolidations edge).pubkeysPrefix life
    · subst edge
      exact CommitteeStep.refl _
  case payments =>
    split at edge
    · have kept := keeps nofun
      rw [processBuilderPendingPayments_eq edge] at kept ⊢
      exact ⟨fun held => held.transfer ⟨rfl, rfl⟩ (List.prefix_refl _) (.of_data rfl), rfl,
        fun _ => kept⟩
    · subst edge
      exact CommitteeStep.refl _
  case effectiveBalances =>
    refine ⟨fun held => ?_, slot, fun _ => keeps nofun⟩
    exact held.transfer (And.imp_right And.left
      (SameSyncCommittees.processEffectiveBalanceUpdates edge))
      (frame_processEffectiveBalanceUpdates edge).pubkeysPrefix life
  case slashingsReset =>
    refine ⟨fun held => ?_, slot, fun _ => keeps nofun⟩
    exact held.transfer (And.imp_right And.left (SameSyncCommittees.processSlashingsReset edge))
      (frame_processSlashingsReset edge).pubkeysPrefix life
  case randaoReset =>
    refine ⟨fun held => ?_, slot, fun _ => keeps nofun⟩
    exact held.transfer (And.imp_right And.left (SameSyncCommittees.processRandaoMixesReset edge))
      (frame_processRandaoMixesReset edge).pubkeysPrefix life
  case history =>
    split at edge
    · refine ⟨fun held => ?_, slot, fun _ => keeps nofun⟩
      exact held.transfer (And.imp_right And.left
        (SameSyncCommittees.processHistoricalSummariesUpdate edge))
        (frame_processHistoricalSummariesUpdate edge).pubkeysPrefix life
    · refine ⟨fun held => ?_, slot, fun _ => keeps nofun⟩
      exact held.transfer (And.imp_right And.left
        (SameSyncCommittees.processHistoricalRootsUpdate edge))
        (frame_processHistoricalRootsUpdate edge).pubkeysPrefix life
  case participation =>
    subst edge
    exact ⟨fun held => held.transfer ⟨rfl, rfl⟩ (List.prefix_refl _) life, slot,
      fun _ => keeps nofun⟩
  case syncCommittees =>
    split at edge
    · exact ⟨fun held => processSyncCommitteeUpdates drawn held edge, slot,
        fun inside => by
          rw [processSyncCommitteeUpdates_eq_of_inside inside edge]
          exact ⟨rfl, rfl⟩⟩
    · subst edge
      exact CommitteeStep.refl _
  case proposerLookahead =>
    split at edge
    · simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      exact ⟨fun held => held.transfer ⟨rfl, rfl⟩ (List.prefix_refl _) life, slot,
        fun _ => keeps nofun⟩
    · subst edge
      exact CommitteeStep.refl _
  case ptcWindow =>
    split at edge
    · simp only [processPtcWindow, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      exact ⟨fun held => held.transfer ⟨rfl, rfl⟩ (List.prefix_refl _) life, slot,
        fun _ => keeps nofun⟩
    · subst edge
      exact CommitteeStep.refl _
  case aggregationWindow =>
    split at edge
    · simp only [processAggregationCommitteeWindow, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at edge
      obtain ⟨_, _, rfl⟩ := edge
      exact ⟨fun held => held.transfer ⟨rfl, rfl⟩ (List.prefix_refl _) life, slot,
        fun _ => keeps nofun⟩
    · subst edge
      exact CommitteeStep.refl _

/-- An epoch keeps committee provenance through registry changes, rotation and the new draw.

Every stage but the committee update keeps both committees and the key prefix of the registry. -/
private theorem processEpoch (drawn : DrawGives P) (holds : SyncCommitteeKeys P state)
    (ok : Consensus.processEpoch config checks state = .ok after) : SyncCommitteeKeys P after :=
  (processEpochStep drawn ok).1 holds

/-- A remainder of an epoch is zero exactly when it is zero for the integers. -/
private theorem epoch_mod_iff (epoch period : UInt64) :
    epoch % period = 0 ↔ epoch.toNat % period.toNat = 0 := by
  constructor
  · intro zero
    simpa only [UInt64.toNat_mod, UInt64.toNat_zero] using congrArg UInt64.toNat zero
  · intro zero
    apply UInt64.toNat_inj.mp
    simpa only [UInt64.toNat_mod, UInt64.toNat_zero] using zero

/-- A run of epoch stages without the committee update keeps both committees and the slot. -/
private theorem stages_keep (altair : .altair ≤ fork) {stages : List EpochStage}
    (absent : EpochStage.syncCommittees ∉ stages) {a b : BeaconState preset fork}
    (trace : EpochTrace (EpochStage.action config checks) stages a b) :
    b.slot = a.slot ∧ KeepsCommittees a b :=
  trace.transport (fun a b => b.slot = a.slot ∧ KeepsCommittees a b)
    (fun _ => ⟨rfl, rfl, rfl⟩)
    (by
      intro _ _ _ ab bc
      exact ⟨bc.1.trans ab.1, KeepsCommittees.trans ab.2 bc.2⟩)
    (fun k member _ _ computed =>
      have edge := EpochStage.action_cases.mp computed
      ⟨edge.slot_eq,
        stage_keeps altair (fun same => absurd (by rw [← same]; exact member) absent) edge⟩)

/-- An epoch that ends a period of sync committees makes the next committee the current one. -/
private theorem processEpoch_boundary (altair : .altair ≤ fork ∧ fork < .pq)
    (boundary : (getCurrentEpoch state + 1) % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD = 0)
    (ok : Consensus.processEpoch config checks state = .ok after) :
    after.currentSyncCommittee altair = state.nextSyncCommittee altair := by
  obtain ⟨mid, _, early, update, later⟩ := processEpoch_cut .syncCommittees ok
  have first := stages_keep altair.1 (by decide) early
  have last := stages_keep altair.1 (by decide) later
  have edge := EpochStage.action_cases.mp update
  simp only [EpochStage.Edge, altair, and_self, ↓reduceDIte] at edge
  have epoch : getCurrentEpoch mid = getCurrentEpoch state := by
    simp only [getCurrentEpoch, first.1]
  have rotated := processSyncCommitteeUpdates_current (processSyncCommitteeUpdates_epoch edge)
    (by rw [epoch]; exact boundary) edge
  exact (congrFun last.2.1 altair).trans (rotated.trans (congrFun first.2.2 altair))

/-- A slot updates committees only through the epoch transition. -/
private theorem advanceSlotStep
    -- Every successful draw of a sync committee has the property `P`.
    (drawn : DrawGives P)
    -- One slot takes `state` to `after`.
    (ok : Consensus.advanceSlot config checks state = .ok after) :
    -- Both committees keep holding keys assigned activation by the next epoch, and having `P`.
    (SyncCommitteeKeys P state → SyncCommitteeKeys P after) ∧
      -- Either the epoch stays.
      ((getCurrentEpoch after).toNat = (getCurrentEpoch state).toNat ∧
        -- Both committees stay with it.
        KeepsCommittees state after ∨
        -- Or the epoch ahead starts.
        (getCurrentEpoch after).toNat = (getCurrentEpoch state).toNat + 1 ∧
          -- An epoch that does not start a period keeps both committees.
          ((getCurrentEpoch after).toNat % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat ≠ 0 →
            KeepsCommittees state after) ∧
          -- An epoch that starts a period makes the next committee current.
          ((getCurrentEpoch after).toNat % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat = 0 →
            ∀ altair : .altair ≤ fork ∧ fork < .pq,
              after.currentSyncCommittee altair = state.nextSyncCommittee altair)) := by
  have later := (runKept_advanceSlot ok).later
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have cachedEpoch : getCurrentEpoch run.cached = getCurrentEpoch state := by
    rw [cachedEq]
    rfl
  have cachedKeeps : KeepsCommittees state run.cached := by
    rw [cachedEq]
    exact ⟨rfl, rfl⟩
  have cachedKeys : SyncCommitteeKeys P state → SyncCommitteeKeys P run.cached := by
    rw [cachedEq]
    exact id
  obtain ⟨last, epochOk⟩ | ⟨inside, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · have step := processEpochStep drawn epochOk
    have nextEpoch : (getCurrentEpoch
        run.result).toNat =
          (getCurrentEpoch state).toNat + 1 := by
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
      exact nextSlot_epoch_of_boundary run.next_toNat last
    refine ⟨fun holds => ?_, ?_⟩
    · apply (processEpoch drawn (cachedKeys holds) epochOk).transfer
        (after := run.result) ⟨rfl, rfl⟩ (List.prefix_refl _) (.of_data rfl) ?_
      simpa only [getCurrentEpoch, step.2.1, cachedEq, UInt64.le_iff_toNat_le] using later
    · have bound := (getCurrentEpoch
        run.result).toNat_lt
      have plus : getCurrentEpoch run.cached + 1 =
          getCurrentEpoch run.result := by
        apply UInt64.toNat_inj.mp
        have cachedNat := congrArg UInt64.toNat cachedEpoch
        rw [toNat_add_of_lt (by simp only [UInt64.toNat_one]; omega), UInt64.toNat_one]
        omega
      refine .inr ⟨nextEpoch, fun inside => ?_, fun boundary altair => ?_⟩
      · rw [← plus] at inside
        exact cachedKeeps.trans
          (step.2.2 fun zero => inside ((epoch_mod_iff _ _).mp zero))
      · rw [← plus] at boundary
        exact (processEpoch_boundary altair ((epoch_mod_iff _ _).mpr boundary) epochOk).trans
          (congrFun cachedKeeps.2 altair)
  · -- Without the epoch step, the facts on the cached state hold of the state after the epoch step.
    rw [← same] at cachedKeeps cachedKeys cachedEpoch
    have sameEpoch : (getCurrentEpoch
        run.result).toNat =
          (getCurrentEpoch state).toNat := by
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
      exact nextSlot_epoch_of_inside run.next_toNat inside
    refine ⟨fun holds => ?_, .inl ⟨sameEpoch, cachedKeeps⟩⟩
    apply (cachedKeys holds).transfer (after := run.result)
      ⟨rfl, rfl⟩ (List.prefix_refl _) (.of_data rfl) ?_
    rw [sameEpoch, cachedEpoch]

/-- A slot updates committees only through the epoch transition. -/
private theorem advanceSlot (drawn : DrawGives P) (holds : SyncCommitteeKeys P state)
    (ok : Consensus.advanceSlot config checks state = .ok after) : SyncCommitteeKeys P after :=
  (advanceSlotStep drawn ok).1 holds

/-- Blocks preserve the committees and retain all existing validator keys. -/
private theorem processBlock {block : BeaconBlock preset fork}
    {engine : ExecutionEngine preset fork} (holds : SyncCommitteeKeys P state)
    (ok : Consensus.processBlock config checks engine state block = .ok after) :
    SyncCommitteeKeys P after :=
  holds.transfer ((SameSyncCommittees.processBlock ok).imp_right And.left)
    (frame_processBlock ok).pubkeysPrefix
    (registryLifecycle_processBlock ok)
    (by simp only [getCurrentEpoch, (frame_processBlock ok).slot, Nat.le_refl])

private theorem carryFields {post : Fork} (upgrade : fork < post)
    (before : post < .glamsterdam) (altair : .altair ≤ fork)
    (holds : SyncCommitteeKeys P state) :
    SyncCommitteeKeys P (Consensus.carryFields config post state upgrade before) := by
  intro _
  simpa [Consensus.carryFields, altair, validatorKeys, carryRooted, getCurrentEpoch]
    using holds ⟨altair, Nat.lt_trans (Nat.lt_trans upgrade before) (by decide)⟩

private theorem carryFields_committees {post : Fork}
    -- The fork `post` is after the fork of the state.
    (upgrade : fork < post)
    -- The fork `post` is before Gloas.
    (before : post < .glamsterdam)
    -- The fork of the state is Altair or later.
    (altair : .altair ≤ fork ∧ fork < .pq)
    -- The fork `post` is Altair or later.
    (a : .altair ≤ post ∧ post < .pq) :
    -- The carried fields keep the keys of the current sync committee.
    ((Consensus.carryFields config post state upgrade before).currentSyncCommittee
      a).value.pubkeys.toList =
      (state.currentSyncCommittee altair).value.pubkeys.toList ∧
    -- They keep the keys of the next sync committee.
    ((Consensus.carryFields config post state upgrade before).nextSyncCommittee
      a).value.pubkeys.toList =
      (state.nextSyncCommittee altair).value.pubkeys.toList := by
  simp [Consensus.carryFields, altair]

private theorem upgradeToElectra {checks : SignatureChecks} {pre : BeaconState preset .dencun}
    -- An Electra state.
    {post : BeaconState preset .pectra}
    -- The upgrade to Electra takes `pre` to `post`.
    (ok : Consensus.upgradeToElectra config pre = .ok post) :
    -- Both committees keep holding keys assigned activation by the next epoch, and having `P`.
    (SyncCommitteeKeys P pre → SyncCommitteeKeys P post) ∧
      -- The keys of the current sync committee stay.
      ∀ (a : .altair ≤ Fork.pectra ∧ Fork.pectra < .pq)
        (a' : .altair ≤ Fork.dencun ∧ Fork.dencun < .pq),
      (post.currentSyncCommittee a).value.pubkeys.toList =
        (pre.currentSyncCommittee a').value.pubkeys.toList ∧
      -- The keys of the next sync committee stay.
      (post.nextSyncCommittee a).value.pubkeys.toList =
        (pre.nextSyncCommittee a').value.pubkeys.toList := by
  have life := registryLifecycle_upgradeNext (pre := ⟨.dencun, pre⟩)
    (config := config) (checks := checks)
    (post := ⟨⟨.pectra, post⟩, by change Fork.dencun < Fork.pectra; decide⟩)
    (by simp [Consensus.upgradeNext, ok, Functor.map, Except.map])
    (show Fork.pectra < .pq by decide)
  simp only [Consensus.upgradeToElectra, bind_ok_iff] at ok
  obtain ⟨_, _, _, _, _, _, _, _, _, queued, compounded⟩ := ok
  have same := (SameSyncCommittees.foldlM
    (fun _ _ _ ok => SameSyncCommittees.queuePreActivation ok) queued).trans
    (SameSyncCommittees.foldlM (fun _ _ _ ok => SameSyncCommittees.queueCompoundingExcess ok)
      compounded)
  have keys := ((BlockFrame.foldlM (fun _ _ _ ok => frame_queuePreActivation ok) queued).trans
    (BlockFrame.foldlM (fun _ _ _ ok => frame_queueCompoundingExcess ok)
      compounded)).pubkeysPrefix
  refine ⟨fun holds => ?_, fun a a' => ?_⟩
  · apply transfer ?_ (same.imp_right And.left) keys ?_ ?_
    · exact carryFields (config := config) (post := .pectra)
        (by decide) (by decide) (by decide) holds
    · exact ⟨life.size_le, life.validators⟩
    · have frame := (BlockFrame.foldlM (fun _ _ _ ok => frame_queuePreActivation ok) queued).trans
        (BlockFrame.foldlM (fun _ _ _ ok => frame_queueCompoundingExcess ok) compounded)
      simp only [getCurrentEpoch, frame.slot, Nat.le_refl]
  · rw [congrFun same.1 a, congrFun same.2.1 a]
    exact carryFields_committees (config := config) (post := .pectra) (by decide) (by decide) a' a

/-- Each upgrade either samples the first committees or carries their keys into the new registry. -/
private theorem upgradeNextStep
    -- Every successful draw of a sync committee has the property `P`.
    (drawn : DrawGives P)
    -- The state `pre` is the state before the upgrade.
    {pre : ForkedBeaconState preset}
    -- The state `post` is the state after the upgrade, at a later fork than `pre`.
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    -- The upgrade takes `pre` to `post`.
    (ok : Consensus.upgradeNext config checks pre = .ok post) :
    -- Both committees keep holding keys assigned activation by the next epoch, and having `P`.
    (SyncCommitteeKeys P pre.state → SyncCommitteeKeys P post.val.state) ∧
      -- At every upgrade from Altair, the keys of the current sync committee stay.
      ∀ (a : .altair ≤ post.val.fork ∧ post.val.fork < .pq)
        (a' : .altair ≤ pre.fork ∧ pre.fork < .pq),
        (post.val.state.currentSyncCommittee a).value.pubkeys.toList =
          (pre.state.currentSyncCommittee a').value.pubkeys.toList ∧
        -- The keys of the next sync committee stay.
        (post.val.state.nextSyncCommittee a).value.pubkeys.toList =
          (pre.state.nextSyncCommittee a').value.pubkeys.toList := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  case phase0 =>
    simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, upgraded, rfl⟩ := ok
    exact ⟨fun _ => upgradeToAltair drawn upgraded,
      fun _ a' => absurd a'.1 (by change ¬ Fork.altair ≤ Fork.phase0; decide)⟩
  case altair | bellatrix | shapella =>
    simp only [Consensus.upgradeNext, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact ⟨fun holds => carryFields (by dsimp; decide) (by dsimp; decide) (by decide) holds,
      fun a a' => carryFields_committees (by dsimp; decide) (by dsimp; decide) a' a⟩
  case dencun =>
    simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, upgraded, rfl⟩ := ok
    have electra := upgradeToElectra (P := P) (checks := checks) upgraded
    exact ⟨electra.1, electra.2⟩
  case pectra =>
    simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [Consensus.upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at upgraded
    obtain ⟨_, _, rfl⟩ := upgraded
    exact ⟨fun holds => carryFields (config := config) (post := .fusaka)
      (by decide) (by decide) (by decide) holds,
      fun a a' => carryFields_committees (config := config) (post := .fusaka)
        (by change Fork.pectra < Fork.fusaka; decide) (by decide) a' a⟩
  case fusaka =>
    simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, upgraded, rfl⟩ := ok
    obtain ⟨_, _, _, _, rfl, -⟩ := upgradeToGloas_steps upgraded
    exact ⟨fun holds _ => holds (by dsimp; decide), fun _ _ => ⟨rfl, rfl⟩⟩
  case glamsterdam =>
    simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, upgraded, rfl⟩ := ok
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact ⟨fun holds _ => holds (by dsimp; decide), fun _ _ => ⟨rfl, rfl⟩⟩
  case hegota =>
    simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, -, rfl⟩ := ok
    -- PQ has no sync committees.
    exact ⟨fun _ altair => absurd altair.2 (Nat.lt_irrefl _),
      fun altair _ => absurd altair.2 (Nat.lt_irrefl _)⟩
  all_goals simp only [Consensus.upgradeNext] at ok; cases ok

/-- Each upgrade either samples the first committees or carries their keys into the new registry. -/
private theorem upgradeNext (drawn : DrawGives P) {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (holds : SyncCommitteeKeys P pre.state)
    (ok : Consensus.upgradeNext config checks pre = .ok post) :
    SyncCommitteeKeys P post.val.state :=
  (upgradeNextStep drawn ok).1 holds

end SyncCommitteeKeys

/-- Block operations retain the current sync committee, including when they admit validators. -/
theorem processOperations_currentSyncCommittee {body : BeaconBlockBody preset fork}
    {parentSlot : Slot} (altair : .altair ≤ fork ∧ fork < .pq)
    (ok : processOperations config checks state body parentSlot = .ok after) :
    after.currentSyncCommittee altair = state.currentSyncCommittee altair :=
  congrFun (SameSyncCommittees.processOperations ok).1.1 altair

/-- Block operations retain assigned activation epochs for every current sync committee key. -/
theorem processOperations_syncCommittee_activation_assigned
    -- A block body and a parent slot, from Altair on.
    {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    (altair : .altair ≤ fork ∧ fork < .pq)
    -- Each key of the current sync committee has a validator `v` at a position `i` of `state`.
    (holds : ∀ key ∈ (state.currentSyncCommittee altair).value.pubkeys.toList,
      ∃ (i : Nat) (v : Validator), state.validators.data[i]? = some v ∧ v.pubkey = key ∧
        -- Its activation epoch is assigned.
        v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- The operations of the body take `state` to `after`.
    (ok : processOperations config checks state body parentSlot = .ok after) :
    -- Each key of the current sync committee has a validator `v` at a position `i` of `after`.
    ∀ key ∈ (after.currentSyncCommittee altair).value.pubkeys.toList,
      ∃ (i : Nat) (v : Validator), after.validators.data[i]? = some v ∧ v.pubkey = key ∧
        v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
  intro key member
  rw [processOperations_currentSyncCommittee altair ok] at member
  obtain ⟨i, v, found, keyed, assigned, _⟩ := assigned_key_transfer (fun _ => True)
    (frame_processOperations ok).pubkeysPrefix
    (SameSyncCommittees.processOperations ok).2 key (by
      obtain ⟨i, v, found, keyed, assigned⟩ := holds key member
      exact ⟨i, v, found, keyed, assigned, trivial⟩)
  exact ⟨i, v, found, keyed, assigned⟩

/-- The steps of a block before its operations keep the current sync committee. -/
theorem OperationsInput.currentSyncCommittee_eq {block : BeaconBlock preset fork}
    {engine : ExecutionEngine preset fork} {input : BeaconState preset fork}
    (altair : .altair ≤ fork ∧ fork < .pq)
    (started : OperationsInput config checks engine state block input) :
    input.currentSyncCommittee altair = state.currentSyncCommittee altair :=
  congrFun (SameSyncCommittees.operationsInput started).1 altair

/-- Block execution retains the current sync committee. -/
theorem processBlockExecution_currentSyncCommittee {body : BeaconBlockBody preset fork}
    {engine : ExecutionEngine preset fork} {bellatrix : .bellatrix ≤ fork}
    (altair : .altair ≤ fork ∧ fork < .pq)
    (ok : processBlockExecution config checks engine state body bellatrix = .ok after) :
    after.currentSyncCommittee altair = state.currentSyncCommittee altair :=
  congrFun (SameSyncCommittees.processBlockExecution ok).1 altair

/-- The payload of the parent, with its requests, retains the current sync committee. -/
theorem processParentExecutionPayload_currentSyncCommittee {body : BeaconBlockBody preset fork}
    {gloas : .glamsterdam ≤ fork} (altair : .altair ≤ fork ∧ fork < .pq)
    (ok : processParentExecutionPayload config checks state gloas body = .ok after) :
    after.currentSyncCommittee altair = state.currentSyncCommittee altair :=
  congrFun (SameSyncCommittees.processParentExecutionPayload ok).1 altair

/-- The payload of the parent leaves the proposer lookahead unchanged. -/
theorem processParentExecutionPayload_proposerLookahead {body : BeaconBlockBody preset fork}
    {gloas : .glamsterdam ≤ fork}
    (ok : processParentExecutionPayload config checks state gloas body = .ok after) :
    after.proposerLookahead = state.proposerLookahead :=
  (SameSyncCommittees.processParentExecutionPayload ok).2.2.1

/-- A block retains the current sync committee. -/
theorem processBlock_currentSyncCommittee {block : BeaconBlock preset fork}
    {engine : ExecutionEngine preset fork} (altair : .altair ≤ fork ∧ fork < .pq)
    (ok : processBlock config checks engine state block = .ok after) :
    after.currentSyncCommittee altair = state.currentSyncCommittee altair :=
  congrFun (SameSyncCommittees.processBlock ok).1 altair

/-- A block leaves the proposer lookahead unchanged. -/
theorem processBlock_proposerLookahead {block : BeaconBlock preset fork}
    {engine : ExecutionEngine preset fork}
    (ok : processBlock config checks engine state block = .ok after) :
    after.proposerLookahead = state.proposerLookahead :=
  (SameSyncCommittees.processBlock ok).2.2.1

/-- A block leaves the window of payload timeliness committees unchanged. -/
theorem processBlock_ptcWindow {block : BeaconBlock preset fork}
    {engine : ExecutionEngine preset fork}
    (ok : processBlock config checks engine state block = .ok after) :
    after.ptcWindow = state.ptcWindow :=
  (SameSyncCommittees.processBlock ok).2.2.2.1

/-- A block leaves the window of aggregation committees unchanged. -/
theorem processBlock_aggregationCommitteeWindow {block : BeaconBlock preset fork}
    {engine : ExecutionEngine preset fork}
    (ok : processBlock config checks engine state block = .ok after) :
    after.aggregationCommitteeWindow = state.aggregationCommitteeWindow :=
  (SameSyncCommittees.processBlock ok).2.2.2.2

/-- A run of epoch stages without the lookahead update keeps the slot and the lookahead. -/
private theorem stages_lookahead (altair : .altair ≤ fork) {stages : List EpochStage}
    (absent : EpochStage.proposerLookahead ∉ stages) {a b : BeaconState preset fork}
    (trace : EpochTrace (EpochStage.action config checks) stages a b) :
    b.slot = a.slot ∧ b.proposerLookahead = a.proposerLookahead :=
  trace.transport (fun a b => b.slot = a.slot ∧ b.proposerLookahead = a.proposerLookahead)
    (fun _ => ⟨rfl, rfl⟩)
    (by
      intro _ _ _ ab bc
      exact ⟨bc.1.trans ab.1, bc.2.trans ab.2⟩)
    (fun k member _ _ computed =>
      have edge := EpochStage.action_cases.mp computed
      ⟨edge.slot_eq,
        SyncCommitteeKeys.stage_lookahead altair
          (fun same => absurd (by rw [← same]; exact member) absent) edge⟩)

/-- From Fulu, an epoch draws its new last epoch of proposers from a state just before the draw.

That state has the slot and the lookahead of the epoch's start.

Only the window update follows it, so the registry of the epoch's end is its registry. -/
theorem processEpoch_lookahead_cut (fulu : .fusaka ≤ fork)
    (ok : Consensus.processEpoch config checks state = .ok after) :
    ∃ (m looked : BeaconState preset fork), m.slot = state.slot ∧
      m.proposerLookahead = state.proposerLookahead ∧
      processProposerLookahead m fulu = .ok looked ∧
      after.validators.data = m.validators.data ∧
      after.proposerLookahead = looked.proposerLookahead ∧ after.slot = state.slot := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) fulu
  obtain ⟨m, _, early, draw, rest⟩ := processEpoch_cut .proposerLookahead ok
  have kept := stages_lookahead altair (by decide) early
  have last := stages_lookahead altair (by decide) rest
  -- The stages after the lookahead keep the registry.
  have registry := (EpochTrace.records (by decide) rest).1
  have drawEdge := EpochStage.action_cases.mp draw
  have slot := last.1.trans (drawEdge.slot_eq.trans kept.1)
  simp only [EpochStage.Edge, fulu, ↓reduceDIte] at drawEdge
  refine ⟨m, _, kept.1, kept.2, drawEdge, ?_⟩
  have shape := drawEdge
  simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at shape
  obtain ⟨_, _, _, _, rfl⟩ := shape
  exact ⟨by rw [registry], last.2, slot⟩

/-- A run of epoch stages without the window update keeps the slot and the window. -/
private theorem stages_ptcWindow (altair : .altair ≤ fork) {stages : List EpochStage}
    (absent : EpochStage.ptcWindow ∉ stages) {a b : BeaconState preset fork}
    (trace : EpochTrace (EpochStage.action config checks) stages a b) :
    b.slot = a.slot ∧ b.ptcWindow = a.ptcWindow :=
  trace.transport (fun a b => b.slot = a.slot ∧ b.ptcWindow = a.ptcWindow)
    (fun _ => ⟨rfl, rfl⟩)
    (by
      intro _ _ _ ab bc
      exact ⟨bc.1.trans ab.1, bc.2.trans ab.2⟩)
    (fun k member _ _ computed =>
      have edge := EpochStage.action_cases.mp computed
      ⟨edge.slot_eq,
        SyncCommitteeKeys.stage_ptcWindow_kept altair
          (fun same => absurd (by rw [← same]; exact member) absent) edge⟩)

/-- From Gloas, one stage of an epoch shifts the window of payload committees.

The state before that stage has the slot and the window of the epoch's start.

From PQ one stage follows it, and it keeps the slot, the window and the registry. -/
theorem processEpoch_ptcWindow_cut (gloas : .glamsterdam ≤ fork)
    -- The epoch step takes `state` to `after`.
    (ok : Consensus.processEpoch config checks state = .ok after) :
    -- The state `m` before the window update has the slot of the epoch's start,
    ∃ m moved : BeaconState preset fork, m.slot = state.slot ∧
      -- and its window,
      m.ptcWindow = state.ptcWindow ∧
      -- the update takes `m` to `moved`,
      processPtcWindow config m gloas = .ok moved ∧
      -- the epoch ends with the slot of `moved`,
      after.slot = moved.slot ∧
      -- with the window of `moved`,
      after.ptcWindow = moved.ptcWindow ∧
      -- and with the registry of `m`.
      after.validators = m.validators := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) gloas
  obtain ⟨m, moved, early, move, rest⟩ := processEpoch_cut .ptcWindow ok
  have kept := stages_ptcWindow altair (by decide) early
  -- The stages after the window update keep the slot, the window and the registry.
  have later := stages_ptcWindow altair (by decide) rest
  have registry := (EpochTrace.records (by decide) rest).1
  have moveEdge := EpochStage.action_cases.mp move
  simp only [EpochStage.Edge, gloas, ↓reduceDIte] at moveEdge
  refine ⟨m, moved, kept.1, kept.2, moveEdge, later.1, later.2, ?_⟩
  simp only [processPtcWindow, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at moveEdge
  obtain ⟨_, _, _, _, rfl⟩ := moveEdge
  exact registry

/-- A run of epoch stages without the window update keeps the slot and the aggregation window. -/
private theorem stages_aggregationWindow (altair : .altair ≤ fork) {stages : List EpochStage}
    (absent : EpochStage.aggregationWindow ∉ stages) {a b : BeaconState preset fork}
    (trace : EpochTrace (EpochStage.action config checks) stages a b) :
    b.slot = a.slot ∧ b.aggregationCommitteeWindow = a.aggregationCommitteeWindow :=
  trace.transport
    (fun a b => b.slot = a.slot ∧ b.aggregationCommitteeWindow = a.aggregationCommitteeWindow)
    (fun _ => ⟨rfl, rfl⟩)
    (by
      intro _ _ _ ab bc
      exact ⟨bc.1.trans ab.1, bc.2.trans ab.2⟩)
    (fun k member _ _ computed =>
      have edge := EpochStage.action_cases.mp computed
      ⟨edge.slot_eq,
        SyncCommitteeKeys.stage_aggregationWindow_kept altair
          (fun same => absurd (by rw [← same]; exact member) absent) edge⟩)

/-- From PQ, the last stage of an epoch shifts the window of aggregation committees.

The state before that stage has the slot and the window of the epoch's start. -/
theorem processEpoch_aggregationWindow_cut (pq : .pq ≤ fork)
    -- The epoch step takes `state` to `after`.
    (ok : Consensus.processEpoch config checks state = .ok after) :
    -- The state `m` before the window update has the slot of the epoch's start,
    ∃ m moved : BeaconState preset fork, m.slot = state.slot ∧
      -- and its window,
      m.aggregationCommitteeWindow = state.aggregationCommitteeWindow ∧
      -- the update takes `m` to `moved`,
      processAggregationCommitteeWindow config m pq = .ok moved ∧
      -- the epoch ends with the slot of `moved`,
      after.slot = moved.slot ∧
      -- with the window of `moved`,
      after.aggregationCommitteeWindow = moved.aggregationCommitteeWindow ∧
      -- and with the registry of `m`.
      after.validators = m.validators := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨m, moved, early, move, rest⟩ := processEpoch_cut .aggregationWindow ok
  have kept := stages_aggregationWindow altair (by decide) early
  have later := stages_aggregationWindow altair (by decide) rest
  have registry := (EpochTrace.records (by decide) rest).1
  have moveEdge := EpochStage.action_cases.mp move
  simp only [EpochStage.Edge, pq, ↓reduceDIte] at moveEdge
  refine ⟨m, moved, kept.1, kept.2, moveEdge, later.1, later.2, ?_⟩
  simp only [processAggregationCommitteeWindow, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at moveEdge
  obtain ⟨_, _, rfl⟩ := moveEdge
  exact registry

/-- Block execution leaves the proposer lookahead unchanged. -/
theorem processBlockExecution_proposerLookahead {body : BeaconBlockBody preset fork}
    {engine : ExecutionEngine preset fork} {bellatrix : .bellatrix ≤ fork}
    (ok : processBlockExecution config checks engine state body bellatrix = .ok after) :
    after.proposerLookahead = state.proposerLookahead :=
  (SameSyncCommittees.processBlockExecution ok).2.2.1

/-- Attestations leave the proposer lookahead unchanged. -/
theorem processAttestation_proposerLookahead {attestation : Attestation preset fork}
    {parentSlot : Slot}
    (ok : processAttestation config checks state parentSlot attestation = .ok after) :
    after.proposerLookahead = state.proposerLookahead :=
  (SameSyncCommittees.processAttestation ok).2.2.1

/-- Along a run from genesis, both committees keep their provenance and each property of a draw. -/
private theorem Run.syncCommitteeProvenance {g x : ForkedBeaconState preset}
    (run : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g) (drawn : DrawGives P) :
    SyncCommitteeKeys P x.state := by
  induction run with
  | nil => exact SyncCommitteeKeys.genesis genesis
  | snoc _ step ih =>
    cases step with
    | slot ok =>
      obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
      exact processUpgrades_induction (property := fun post => SyncCommitteeKeys P post.state)
        (forked := ⟨_, advanced⟩)
        (fun before ok => SyncCommitteeKeys.upgradeNext drawn before ok)
        (SyncCommitteeKeys.advanceSlot drawn ih slotOk) upgrades
    | block engine signed _ ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact SyncCommitteeKeys.processBlock ih blockRun.processedOk

/-- Along a run from genesis, both committees hold only keys that activate by the next epoch. -/
private theorem Run.syncCommitteeKeys {g x : ForkedBeaconState preset}
    (run : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g) :
    SyncCommitteeKeys (fun _ => True) x.state :=
  run.syncCommitteeProvenance genesis fun _ _ _ _ => trivial

/-- From Altair to Heze, every sync committee key activates by the next epoch of its state. -/
theorem Run.syncCommittee_activation_bounded {g x : ForkedBeaconState preset}
    -- A run from `g` to `x`.
    (run : Run config checks g x)
    -- The run starts at a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    (during : .altair ≤ x.fork ∧ x.fork < .pq) :
    -- Each key of the current sync committee has a validator `v` at a position `i` of `x`.
    (∀ key ∈ (x.state.currentSyncCommittee during).value.pubkeys.toList,
      ∃ (i : Nat) (v : Validator), x.state.validators.data[i]? = some v ∧ v.pubkey = key ∧
        -- Its activation epoch is assigned.
        v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
        -- Its activation epoch is at most the next epoch.
        v.activationEpoch.toNat ≤ (getCurrentEpoch x.state).toNat + 1) ∧
    -- Each key of the next sync committee has a validator `v` at a position `i` of `x`.
    (∀ key ∈ (x.state.nextSyncCommittee during).value.pubkeys.toList,
      ∃ (i : Nat) (v : Validator), x.state.validators.data[i]? = some v ∧ v.pubkey = key ∧
        v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
        v.activationEpoch.toNat ≤ (getCurrentEpoch x.state).toNat + 1) := by
  obtain ⟨current, next, -⟩ := run.syncCommitteeKeys genesis during
  exact ⟨current, next⟩

/-- A property that every successful draw gives holds of both sync committees.

It holds in every state `x` of a run from genesis, from Altair and before PQ.

Altair draws both committees, and each rotation draws the next one.

Every other step keeps both committees. -/
theorem Run.syncCommittees_of_draw {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (drawn : ∀ (fork : Fork) (state : BeaconState preset fork) (committee : SyncCommittee preset),
      getNextSyncCommittee state = .ok committee → P committee)
    (during : .altair ≤ x.fork ∧ x.fork < .pq) :
    P (x.state.currentSyncCommittee during).value ∧ P (x.state.nextSyncCommittee during).value := by
  obtain ⟨-, -, current, next⟩ := run.syncCommitteeProvenance genesis drawn during
  exact ⟨current, next⟩

/-- The aggregate key of the current and of the next sync committee is the aggregate of its keys.

It holds in every state `x` of a run from genesis, from Altair and before PQ. -/
theorem Run.syncCommittee_aggregate {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (during : .altair ≤ x.fork ∧ x.fork < .pq) :
    aggregatePubkeys (x.state.currentSyncCommittee during).value.pubkeys.toArray =
        .ok (x.state.currentSyncCommittee during).value.aggregatePubkey ∧
      aggregatePubkeys (x.state.nextSyncCommittee during).value.pubkeys.toArray =
        .ok (x.state.nextSyncCommittee during).value.aggregatePubkey :=
  run.syncCommittees_of_draw (P := fun committee =>
      aggregatePubkeys committee.pubkeys.toArray = .ok committee.aggregatePubkey) genesis
    (fun _ _ _ ok => by
      obtain ⟨-, -, -, aggregate⟩ := getNextSyncCommittee_eq_ok_iff.mp ok
      exact aggregate) during

/-- From Altair to Heze, every sync committee key in a run from genesis has an activation epoch. -/
theorem Run.syncCommittee_activation_assigned {g x : ForkedBeaconState preset}
    -- A run from `g` to `x`.
    (run : Run config checks g x)
    -- The run starts at a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    (during : .altair ≤ x.fork ∧ x.fork < .pq) :
    -- Each key of the current sync committee has a validator `v` at a position `i` of `x`.
    (∀ key ∈ (x.state.currentSyncCommittee during).value.pubkeys.toList,
      ∃ (i : Nat) (v : Validator), x.state.validators.data[i]? = some v ∧ v.pubkey = key ∧
        -- Its activation epoch is assigned.
        v.activationEpoch ≠ FAR_FUTURE_EPOCH) ∧
    -- Each key of the next sync committee has a validator `v` at a position `i` of `x`.
    (∀ key ∈ (x.state.nextSyncCommittee during).value.pubkeys.toList,
      ∃ (i : Nat) (v : Validator), x.state.validators.data[i]? = some v ∧ v.pubkey = key ∧
        v.activationEpoch ≠ FAR_FUTURE_EPOCH) := by
  obtain ⟨current, next⟩ := run.syncCommittee_activation_bounded genesis during
  constructor
  · intro key member
    obtain ⟨i, v, found, keyed, assigned, _⟩ := current key member
    exact ⟨i, v, found, keyed, assigned⟩
  · intro key member
    obtain ⟨i, v, found, keyed, assigned, _⟩ := next key member
    exact ⟨i, v, found, keyed, assigned⟩

/-- Both sync committees hold only keys that belong to the validator registry. -/
private def SyncCommitteeKeysHeld (state : BeaconState preset fork) : Prop :=
  ∀ during : .altair ≤ fork ∧ fork < .pq,
    (∀ key ∈ (state.currentSyncCommittee during).value.pubkeys.toList,
      key ∈ validatorKeys state) ∧
    (∀ key ∈ (state.nextSyncCommittee during).value.pubkeys.toList,
      key ∈ validatorKeys state)

/-- Every key of a drawn sync committee belongs to the validator registry. -/
private theorem getNextSyncCommittee_keys_mem {committee : SyncCommittee preset}
    (ok : getNextSyncCommittee state = .ok committee) :
    ∀ key ∈ committee.pubkeys.toList, key ∈ validatorKeys state := by
  intro key member
  obtain ⟨_, v, found, keyed, -⟩ := getNextSyncCommittee_keys ok key member
  exact List.mem_map.mpr ⟨v, by simpa using Array.mem_of_getElem? found, keyed⟩

/-- Keeping both committees and retaining all registry keys preserves membership. -/
private theorem SyncCommitteeKeysHeld.transfer (holds : SyncCommitteeKeysHeld state)
    (same : KeepsCommittees state after)
    (keys : validatorKeys state <+: validatorKeys after) :
    SyncCommitteeKeysHeld after := by
  intro during
  obtain ⟨current, next⟩ := holds during
  rw [congrFun same.1 during, congrFun same.2 during]
  exact ⟨fun key member => keys.subset (current key member),
    fun key member => keys.subset (next key member)⟩

/-- Each stage of an epoch keeps the keys of both sync committees in the registry. -/
private theorem syncCommitteeKeysHeld_epochStage {k : EpochStage}
    {a b : BeaconState preset fork} (holds : SyncCommitteeKeysHeld a)
    (edge : EpochStage.Edge config checks k a b) : SyncCommitteeKeysHeld b := by
  by_cases altair : .altair ≤ fork
  case neg => exact fun later => absurd later.1 altair
  by_cases sync : k = .syncCommittees
  · -- At a period boundary, the next committee becomes current and a new one is drawn.
    subst sync
    simp only [EpochStage.Edge] at edge
    split at edge
    · rename_i during
      simp only [Consensus.processSyncCommitteeUpdates, bind_ok_iff, liftAccessor_ok] at edge
      obtain ⟨_, _, edge⟩ := edge
      split at edge
      · simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at edge
        obtain ⟨committee, committeeOk, rfl⟩ := edge
        intro _
        exact ⟨(holds during).2, getNextSyncCommittee_keys_mem committeeOk⟩
      · cases edge
        exact holds
    · subst edge
      exact holds
  -- Every other stage keeps both committees, and the registry keys only grow.
  have keys : validatorKeys a <+: validatorKeys b := by
    by_cases justification : k = .justification
    · subst justification
      simp only [EpochStage.Edge] at edge
      simp only [validatorKeys, (processJustificationAndFinalization_keeps edge).2.2.2.2.2.1]
      exact List.prefix_refl _
    · exact (edge.frame justification).pubkeysPrefix
  exact holds.transfer (SyncCommitteeKeys.stage_keeps altair sync edge) keys

/-- An epoch keeps the keys of both sync committees in the validator registry. -/
private theorem syncCommitteeKeysHeld_processEpoch (holds : SyncCommitteeKeysHeld state)
    (ok : Consensus.processEpoch config checks state = .ok after) :
    SyncCommitteeKeysHeld after :=
  (processEpoch_trace ok).transport (fun a b => SyncCommitteeKeysHeld a → SyncCommitteeKeysHeld b)
    (fun _ => id) (fun ab bc held => bc (ab held))
    (fun _ _ _ _ computed held =>
      syncCommitteeKeysHeld_epochStage held (EpochStage.action_cases.mp computed)) holds

/-- A slot keeps the keys of both sync committees in the validator registry. -/
private theorem syncCommitteeKeysHeld_advanceSlot (holds : SyncCommitteeKeysHeld state)
    (ok : Consensus.advanceSlot config checks state = .ok after) :
    SyncCommitteeKeysHeld after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have cachedHeld : SyncCommitteeKeysHeld run.cached := by
    rw [cachedEq]; exact holds
  obtain ⟨_, epochOk⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · exact (syncCommitteeKeysHeld_processEpoch cachedHeld epochOk).transfer
      ⟨rfl, rfl⟩ (List.prefix_refl _)
  · rw [← same] at cachedHeld
    exact cachedHeld.transfer ⟨rfl, rfl⟩ (List.prefix_refl _)

/-- Each fork upgrade either draws both sync committees from the registry or carries them. -/
private theorem syncCommitteeKeysHeld_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (holds : SyncCommitteeKeysHeld pre.state)
    (ok : Consensus.upgradeNext config checks pre = .ok post) :
    SyncCommitteeKeysHeld post.val.state := by
  have step := SyncCommitteeKeys.upgradeNextStep (P := fun _ => True) (fun _ _ _ _ => trivial) ok
  intro during
  by_cases before : .altair ≤ pre.fork
  · -- From Altair, the upgrade carries the keys of both committees, and the registry keys grow.
    have preDuring : .altair ≤ pre.fork ∧ pre.fork < .pq := ⟨before, Nat.lt_trans post.2 during.2⟩
    have keys := (upgradeFrame_upgradeNext ok).pubkeysPrefix during.2
    obtain ⟨current, next⟩ := holds preDuring
    obtain ⟨currentSame, nextSame⟩ := step.2 during preDuring
    rw [currentSame, nextSame]
    exact ⟨fun key member => keys.subset (current key member),
      fun key member => keys.subset (next key member)⟩
  · -- From Phase 0, the upgrade to Altair draws both committees from the registry.
    obtain ⟨current, next, -⟩ := step.1 (fun later => absurd later.1 before) during
    have project (key) (found : ∃ (i : Nat) (v : Validator),
        post.val.state.validators.data[i]? = some v ∧ v.pubkey = key ∧
        v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
        v.activationEpoch.toNat ≤ (getCurrentEpoch post.val.state).toNat + 1) :
        key ∈ validatorKeys post.val.state := by
      obtain ⟨_, v, read, rfl, -⟩ := found
      exact List.mem_map.mpr ⟨v, by simpa using Array.mem_of_getElem? read, rfl⟩
    exact ⟨fun key member => project key (current key member),
      fun key member => project key (next key member)⟩

/-- A chain step keeps the keys of both sync committees in the validator registry. -/
private theorem syncCommitteeKeysHeld_chainStep {first last : ForkedBeaconState preset}
    (holds : SyncCommitteeKeysHeld first.state) (step : ChainStep config checks first last) :
    SyncCommitteeKeysHeld last.state := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
    exact processUpgrades_induction (property := fun post => SyncCommitteeKeysHeld post.state)
      (forked := ⟨_, advanced⟩)
      (fun before ok => syncCommitteeKeysHeld_upgradeNext before ok)
      (syncCommitteeKeysHeld_advanceSlot holds slotOk) upgrades
  | block engine signed _ ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact SyncCommitteeKeysHeld.transfer holds
      (SameSyncCommittees.processBlock blockRun.processedOk).keeps
      (frame_processBlock blockRun.processedOk).pubkeysPrefix

/-- Along a chain from a state whose registry holds the sync committee keys, every state does.

The first state may be at any fork, with no run behind it. -/
theorem syncCommittee_keys_of_chainSteps {first last : ForkedBeaconState preset}
    -- A chain of slot and block steps from `first` to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    -- From Altair to Heze, the registry of `first` holds every key of both sync committees.
    (holds : ∀ during : .altair ≤ first.fork ∧ first.fork < .pq,
      (∀ key ∈ (first.state.currentSyncCommittee during).value.pubkeys.toList,
        key ∈ validatorKeys first.state) ∧
      (∀ key ∈ (first.state.nextSyncCommittee during).value.pubkeys.toList,
        key ∈ validatorKeys first.state))
    -- The fork of `last` is from Altair to Heze.
    (during : .altair ≤ last.fork ∧ last.fork < .pq) :
    -- Every key of the current sync committee of `last` belongs to its registry.
    (∀ key ∈ (last.state.currentSyncCommittee during).value.pubkeys.toList,
      key ∈ validatorKeys last.state) ∧
    -- Every key of the next sync committee of `last` belongs to its registry.
    (∀ key ∈ (last.state.nextSyncCommittee during).value.pubkeys.toList,
      key ∈ validatorKeys last.state) := by
  induction steps with
  | refl => exact holds during
  | tail _ step ih => exact syncCommitteeKeysHeld_chainStep (fun _ => ih _) step during

/-- From Altair to Heze, each current and next sync committee key from genesis is registered. -/
theorem Run.syncCommittee_keys {g x : ForkedBeaconState preset} (run : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g)
    (during : .altair ≤ x.fork ∧ x.fork < .pq) :
    (∀ key ∈ (x.state.currentSyncCommittee during).value.pubkeys.toList,
      key ∈ validatorKeys x.state) ∧
    (∀ key ∈ (x.state.nextSyncCommittee during).value.pubkeys.toList,
      key ∈ validatorKeys x.state) :=
  syncCommittee_keys_of_chainSteps run.chainSteps
    (fun before => (Nat.not_le_of_lt genesis.before before.1).elim) during

/-- The epoch of a state. -/
private abbrev epochOf (state : ForkedBeaconState preset) : Nat :=
  (getCurrentEpoch state.state).toNat

/-- The keys of the current sync committee of a state. -/
private abbrev curKeys (state : ForkedBeaconState preset)
    (altair : .altair ≤ state.fork ∧ state.fork < .pq) :=
  (state.state.currentSyncCommittee altair).value.pubkeys.toList

/-- The keys of the next sync committee of a state. -/
private abbrev nxtKeys (state : ForkedBeaconState preset)
    (altair : .altair ≤ state.fork ∧ state.fork < .pq) :=
  (state.state.nextSyncCommittee altair).value.pubkeys.toList

/-- The upgrades due at a slot keep the keys of both sync committees. -/
private theorem processUpgrades_committees {forked after : ForkedBeaconState preset}
    (upgrades : processUpgrades config checks forked = .ok after)
    (altair' : .altair ≤ forked.fork ∧ forked.fork < .pq)
    (altair : .altair ≤ after.fork ∧ after.fork < .pq) :
    curKeys after altair = curKeys forked altair' ∧
      nxtKeys after altair = nxtKeys forked altair' := by
  have kept := processUpgrades_induction (config := config) (checks := checks)
    (property := fun post => forked.fork ≤ post.fork ∧
      ∀ a : .altair ≤ post.fork ∧ post.fork < .pq,
        curKeys post a = curKeys forked altair' ∧ nxtKeys post a = nxtKeys forked altair')
    (fun {pre post} holds next => by
      have later : forked.fork ≤ post.val.fork := Nat.le_trans holds.1 (Nat.le_of_lt post.property)
      refine ⟨later, fun a => ?_⟩
      have earlier : .altair ≤ pre.fork ∧ pre.fork < .pq :=
        ⟨Nat.le_trans altair'.1 holds.1, Nat.lt_trans post.property a.2⟩
      have moved := (SyncCommitteeKeys.upgradeNextStep (P := fun _ => True)
        (fun _ _ _ _ => trivial) next).2 a earlier
      have prior := holds.2 earlier
      exact ⟨moved.1.trans prior.1, moved.2.trans prior.2⟩)
    (forked := forked) ⟨Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩ upgrades
  exact kept.2 altair

/-- A slot with its upgrades keeps the keys of both sync committees inside a period. -/
private theorem advanceSlotAcross_committees {forked after : ForkedBeaconState preset}
    -- A slot with its upgrades takes `forked` to `after`.
    (ok : advanceSlotAcross config checks forked = .ok after)
    -- The state `after` is at Altair or later.
    (altair : .altair ≤ after.fork ∧ after.fork < .pq)
    -- The state `forked` is at Altair or later.
    (altair' : .altair ≤ forked.fork ∧ forked.fork < .pq) :
    -- Either the epoch stays.
    (epochOf after = epochOf forked ∧
      -- The keys of the current committee stay.
      curKeys after altair = curKeys forked altair' ∧
      -- The keys of the next committee stay.
      nxtKeys after altair = nxtKeys forked altair') ∨
    -- Or the epoch ahead starts.
    (epochOf after = epochOf forked + 1 ∧
      -- Inside a period, the keys of the current committee stay.
      (epochOf after % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat ≠ 0 →
        curKeys after altair = curKeys forked altair' ∧
          -- Inside a period, the keys of the next committee stay.
          nxtKeys after altair = nxtKeys forked altair') ∧
      -- At the start of a period, the keys of the current committee are the next ones before.
      (epochOf after % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat = 0 →
        curKeys after altair = nxtKeys forked altair')) := by
  obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
  have epoch : getCurrentEpoch after.state = getCurrentEpoch advanced := by
    simp only [getCurrentEpoch, processUpgrades_slot upgrades]
  have epochNat : epochOf after = (getCurrentEpoch advanced).toNat := congrArg UInt64.toNat epoch
  have moved := processUpgrades_committees upgrades altair' altair
  rw [epochNat]
  rcases (SyncCommitteeKeys.advanceSlotStep (P := fun _ => True)
    (fun _ _ _ _ => trivial) slotOk).2 with ⟨same, keeps⟩ | ⟨plus, inside, boundary⟩
  · exact .inl ⟨same, moved.1.trans (by simp only [curKeys, keeps.1]),
      moved.2.trans (by simp only [nxtKeys, keeps.2])⟩
  · refine .inr ⟨plus, fun h => ?_, fun h => ?_⟩
    · have kept := inside h
      exact ⟨moved.1.trans (by simp only [curKeys, kept.1]),
        moved.2.trans (by simp only [nxtKeys, kept.2])⟩
    · exact moved.1.trans (by simp only [curKeys, nxtKeys, boundary h altair'])

/-- Along a step, the keys of the committees follow the periods of the epochs. -/
private theorem committees_step {α : Type} {period ex em el : Nat}
    -- The current and next keys at the start `x`, the middle `m` and the end `l`.
    {cx nx cm nm cl nl : List α}
    -- The middle epoch is at or after the start epoch.
    (low : ex ≤ em)
    -- Either the last step keeps the epoch and both keys.
    (step : (el = em ∧ cl = cm ∧ nl = nm) ∨
      -- Or it moves to the next epoch.
      (el = em + 1 ∧
        -- Inside a period, both keys stay.
        (el % period ≠ 0 → cl = cm ∧ nl = nm) ∧
        -- At the start of a period, the current keys are the next keys of the middle.
        (el % period = 0 → cl = nm)))
    -- In the period of the start, the middle keeps the keys of the start.
    (prior : (em / max 1 period = ex / max 1 period → cm = cx ∧ nm = nx) ∧
      -- In the next period, the current keys of the middle are the next keys of the start.
      (period ≠ 0 → em / max 1 period = ex / max 1 period + 1 → cm = nx)) :
    -- In the period of the start, the end keeps the keys of the start.
    (el / max 1 period = ex / max 1 period → cl = cx ∧ nl = nx) ∧
      -- In the next period, the current keys of the end are the next keys of the start.
      (period ≠ 0 → el / max 1 period = ex / max 1 period + 1 → cl = nx) := by
  rcases step with ⟨rfl, rfl, rfl⟩ | ⟨rfl, inside, boundary⟩
  · exact prior
  rcases Nat.eq_zero_or_pos period with zero | positive
  · subst zero
    refine ⟨fun h => ?_, fun nonzero => absurd rfl nonzero⟩
    have one : max 1 0 = 1 := by decide
    rw [one, Nat.div_one, Nat.div_one] at h
    exfalso
    omega
  have positive' : max 1 period = period := Nat.max_eq_right (Nat.succ_le_of_lt positive)
  rw [positive'] at prior ⊢
  have mono := Nat.div_le_div_right (c := period) low
  by_cases divides : period ∣ em + 1
  · have succ := Nat.succ_div_of_dvd divides
    have rotated := boundary (Nat.mod_eq_zero_of_dvd divides)
    refine ⟨fun h => ?_, fun _ h => ?_⟩
    · rw [succ] at h
      exfalso
      omega
    · rw [succ] at h
      exact rotated.trans (prior.1 (by omega)).2
  · have succ := Nat.succ_div_of_not_dvd divides
    have kept := inside fun zero => divides (Nat.dvd_of_mod_eq_zero zero)
    refine ⟨fun h => ?_, fun nonzero h => ?_⟩
    · rw [succ] at h
      have before := prior.1 h
      exact ⟨kept.1.trans before.1, kept.2.trans before.2⟩
    · rw [succ] at h
      exact kept.1.trans (prior.2 nonzero h)

/-- Along a run, the keys of the committees follow the periods of the epochs. -/
private theorem Run.committees_of_periods {x y : ForkedBeaconState preset}
    -- A run from `x` to `y`.
    (tail : Run config checks x y)
    -- The state `y` is at Altair or later.
    (altair : .altair ≤ y.fork ∧ y.fork < .pq)
    -- The state `x` is at Altair or later.
    (altair' : .altair ≤ x.fork ∧ x.fork < .pq) :
    -- Inside the period of the start, the keys of both committees stay.
    (epochOf y / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat =
        epochOf x / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat →
      curKeys y altair = curKeys x altair' ∧ nxtKeys y altair = nxtKeys x altair') ∧
    -- With a nonzero period, in the next period the current keys are the next ones at the start.
    (preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat ≠ 0 →
      epochOf y / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat =
        epochOf x / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat + 1 →
      curKeys y altair = nxtKeys x altair') := by
  induction tail with
  | nil => exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ h => absurd h (by omega)⟩
  | @snoc middle last pre step ih =>
    have midAltair : .altair ≤ middle.fork ∧ middle.fork < .pq :=
      ⟨Nat.le_trans altair'.1 (fork_le_of_chainSteps pre.chainSteps),
        Nat.lt_of_le_of_lt (fork_le_of_chainSteps (Relation.ReflTransGen.single step.chainStep))
          altair.2⟩
    have low := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    refine committees_step low ?_ (ih midAltair)
    cases step with
    | block engine signed _ ok =>
      obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
      have processed := run.processedOk
      have same := SameSyncCommittees.processBlock processed
      have slot := (frame_processBlock processed).slot
      refine .inl ⟨?_, ?_, ?_⟩
      · simp only [epochOf, getCurrentEpoch, slot]
      · simp only [curKeys, same.1]
      · simp only [nxtKeys, same.2.1]
    | slot ok => exact advanceSlotAcross_committees ok altair midAltair

/-- Inside one sync committee period, before PQ, the keys of the current committee stay. -/
theorem Run.currentSyncCommittee_eq_of_same_period {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (same : (getCurrentEpoch y.state).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat =
      (getCurrentEpoch x.state).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat)
    (altair : .altair ≤ y.fork) (altair' : .altair ≤ x.fork) (early : y.fork < .pq) :
    (y.state.currentSyncCommittee ⟨altair, early⟩).value.pubkeys.toList =
      (x.state.currentSyncCommittee
        ⟨altair', Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early⟩
        ).value.pubkeys.toList :=
  ((tail.committees_of_periods _ _).1 same).1

/-- Across one sync-period boundary, the current sync committee is the next one of the start. -/
theorem Run.currentSyncCommittee_eq_nextSyncCommittee_of_next_period
    -- A run from `x` to `y`.
    {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    -- The sync committee period is not zero.
    (syncPeriod : preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD ≠ 0)
    -- The period of `y` is the one after the period of `x`.
    (next : (getCurrentEpoch y.state).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat =
      (getCurrentEpoch x.state).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat + 1)
    -- The state `y` is at Altair or later.
    (altair : .altair ≤ y.fork)
    -- The state `x` is at Altair or later.
    (altair' : .altair ≤ x.fork) (early : y.fork < .pq) :
    -- The keys of the current committee of `y` are those of the next committee of `x`.
    (y.state.currentSyncCommittee ⟨altair, early⟩).value.pubkeys.toList =
      (x.state.nextSyncCommittee
        ⟨altair', Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early⟩
        ).value.pubkeys.toList :=
  (tail.committees_of_periods _ _).2
    (fun zero => syncPeriod (UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; exact zero))) next

/-! ### Activation past the Altair fork epoch -/

/-- The upgrade to Altair is due only at the Altair fork epoch. -/
private theorem epoch_of_upgradeDue_phase0 {state : BeaconState preset .phase0}
    (due : upgradeDue config ⟨.phase0, state⟩ = true) :
    getCurrentEpoch state = config.ALTAIR_FORK_EPOCH := by
  simp only [upgradeDue, Config.nextConsensusFork, Option.any_some, Bool.and_eq_true,
    beq_iff_eq] at due
  exact due.2

/-- The upgrades at a slot keep its slot and the keys of the current sync committee.

The exception is the upgrade to Altair, which draws the first committees at its fork epoch. -/
private theorem processUpgrades_currentKeys {u y : ForkedBeaconState preset}
    (ok : processUpgrades config checks u = .ok y) :
    y.state.slot = u.state.slot ∧
      ∀ a : .altair ≤ y.fork ∧ y.fork < .pq,
        (∃ a' : .altair ≤ u.fork ∧ u.fork < .pq,
          (y.state.currentSyncCommittee a).value.pubkeys.toList =
            (u.state.currentSyncCommittee a').value.pubkeys.toList) ∨
        getCurrentEpoch y.state = config.ALTAIR_FORK_EPOCH := by
  refine processUpgrades_induction_due
    (property := fun p => p.state.slot = u.state.slot ∧
      ∀ a : .altair ≤ p.fork ∧ p.fork < .pq,
        (∃ a' : .altair ≤ u.fork ∧ u.fork < .pq,
          (p.state.currentSyncCommittee a).value.pubkeys.toList =
            (u.state.currentSyncCommittee a').value.pubkeys.toList) ∨
        getCurrentEpoch p.state = config.ALTAIR_FORK_EPOCH)
    (fun {pre post} due held stepOk => ?_) ⟨rfl, fun a => .inl ⟨a, rfl⟩⟩ ok
  have slot := (upgradeFrame_upgradeNext stepOk).slot
  have epoch : getCurrentEpoch post.val.state = getCurrentEpoch pre.state := by
    simp only [getCurrentEpoch, slot]
  refine ⟨slot.trans held.1, fun a => ?_⟩
  by_cases altair : .altair ≤ pre.fork
  · -- From Altair, an upgrade carries the keys of both committees.
    have a' : .altair ≤ pre.fork ∧ pre.fork < .pq :=
      ⟨altair, Nat.lt_trans post.property a.2⟩
    rw [((SyncCommitteeKeys.upgradeNextStep (P := fun _ => True)
      (fun _ _ _ _ => trivial) stepOk).2 a a').1, epoch]
    exact held.2 a'
  · -- The only upgrade before Altair is the upgrade to Altair, due at its fork epoch.
    obtain ⟨fork, state⟩ := pre
    cases fork
    case phase0 =>
      exact .inr (epoch.trans (epoch_of_upgradeDue_phase0 due))
    all_goals first
      | exact absurd (by dsimp only; decide) altair
      | (simp only [Consensus.upgradeNext] at stepOk; cases stepOk)

/-- Past the Altair fork epoch, each key of the current sync committee is activated by the epoch.

The keys drawn at the upgrade to Altair activate at most one epoch after its fork epoch.

Each later current committee was the next one before the epoch began, and activates by it. -/
theorem Run.syncCommittee_activation_settled {g x : ForkedBeaconState preset}
    (run : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g)
    (during : .altair ≤ x.fork ∧ x.fork < .pq)
    (settled : config.ALTAIR_FORK_EPOCH.toNat < (getCurrentEpoch x.state).toNat) :
    ∀ key ∈ (x.state.currentSyncCommittee during).value.pubkeys.toList,
      ∃ (i : Nat) (v : Validator), x.state.validators.data[i]? = some v ∧ v.pubkey = key ∧
        v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
        v.activationEpoch.toNat ≤ (getCurrentEpoch x.state).toNat := by
  revert during settled
  induction run with
  | nil =>
    intro during
    exact (Nat.not_le_of_lt genesis.before during.1).elim
  | @snoc middle last pre step ih =>
    intro during settled key member
    have within : PqUncrossed middle.fork last.fork := .inl during.2
    -- The step keeps the keys of the registry and the lifecycle of each validator.
    have keys := (validatorKeys_prefix_and_distinct_of_chainSteps
      (.single step.chainStep) within).1
    have life := RegistryLifecycle.chainStep step.chainStep within
    have held := pre.syncCommitteeKeys genesis
    -- A key activated by the epoch of `last` at `middle` stays so at `last`.
    have carry : (∃ (i : Nat) (v : Validator), middle.state.validators.data[i]? = some v ∧
        v.pubkey = key ∧ v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
        v.activationEpoch.toNat ≤ (getCurrentEpoch last.state).toNat) →
        ∃ (i : Nat) (v : Validator), last.state.validators.data[i]? = some v ∧
          v.pubkey = key ∧ v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
          v.activationEpoch.toNat ≤ (getCurrentEpoch last.state).toNat :=
      assigned_key_transfer (fun e => e.toNat ≤ (getCurrentEpoch last.state).toNat) keys life key
    apply carry
    cases step with
    | block engine signed _ ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      -- A block keeps the committees and the epoch.
      rw [congrFun (SameSyncCommittees.processBlock blockRun.processedOk).1 during] at member
      simp only [getCurrentEpoch, (frame_processBlock blockRun.processedOk).slot] at settled ⊢
      exact ih during settled key member
    | slot ok =>
      obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
      obtain ⟨slot, carried⟩ := processUpgrades_currentKeys upgrades
      have epoch : getCurrentEpoch last.state = getCurrentEpoch advanced := by
        simp only [getCurrentEpoch, slot]
      -- The upgrade to Altair runs at its fork epoch, so it is not this one.
      obtain ⟨a', same⟩ := (carried during).resolve_right fun altairEpoch => by
        rw [altairEpoch] at settled
        exact Nat.lt_irrefl _ settled
      rw [same] at member
      dsimp only at member a'
      rw [epoch]
      rw [epoch] at settled
      obtain ⟨current, next, -⟩ := held a'
      rcases (SyncCommitteeKeys.advanceSlotStep (P := fun _ => True)
          (fun _ _ _ _ => trivial) slotOk).2 with ⟨stays, kept⟩ |
        ⟨ahead, inside, boundary⟩
      · -- Within an epoch, the committee and the epoch stay.
        rw [congrFun kept.1 a'] at member
        rw [stays] at settled ⊢
        exact ih a' settled key member
      · -- Into a new epoch, the committee was the current or the next one, drawn by then.
        rw [ahead]
        by_cases start : (getCurrentEpoch advanced).toNat %
            preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat = 0
        · rw [boundary start a'] at member
          exact next key member
        · rw [congrFun (inside start).1 a'] at member
          exact current key member

/-! ### No seat in the current committee after an exit -/

/-- Each key of the next committee belongs to a validator active in the epoch `drawEpoch`. -/
private def NextDrawnFrom (drawEpoch : Epoch) (z : ForkedBeaconState preset) : Prop :=
  ∀ altair : .altair ≤ z.fork ∧ z.fork < .pq,
    ∀ key ∈ (z.state.nextSyncCommittee altair).value.pubkeys.toList,
      ∃ (j : Nat) (w : Validator), z.state.validators.data[j]? = some w ∧ w.pubkey = key ∧
        isActiveAt z.state drawEpoch j = true

/-- A slot that enters an epoch which starts a period draws the next committee in that epoch. -/
private theorem advanceSlotAcross_draws {u z : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks u = .ok z) (altair : .altair ≤ u.fork)
    (early : z.fork < .pq)
    (boundary : epochOf z % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat = 0)
    (crossing : epochOf u < epochOf z) : NextDrawnFrom (getCurrentEpoch z.state) z := by
  obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
  have during : .altair ≤ u.fork ∧ u.fork < .pq :=
    ⟨altair, Nat.lt_of_le_of_lt (ChainStep.slot ok).fork_le early⟩
  have epochEq : getCurrentEpoch z.state = getCurrentEpoch advanced := by
    simp only [getCurrentEpoch, processUpgrades_slot upgrades]
  simp only [epochOf] at boundary crossing
  rw [epochEq] at boundary crossing ⊢
  obtain ⟨run, rfl⟩ := advanceSlot_steps slotOk
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  obtain ⟨last, epochOk⟩ | ⟨inside, -⟩ := processEpochIfLastSlot_cases run.epochedOk
  swap
  · -- Without an epoch step the slot stays in its epoch.
    have : (getCurrentEpoch run.result).toNat = (getCurrentEpoch u.state).toNat := by
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
      exact nextSlot_epoch_of_inside run.next_toNat inside
    omega
  have next : (getCurrentEpoch run.result).toNat = (getCurrentEpoch u.state).toNat + 1 := by
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
    exact nextSlot_epoch_of_boundary run.next_toNat last
  -- The epoch step draws the next committee, and the stages after the draw keep it.
  obtain ⟨mid, drawn, before, update, later⟩ := processEpoch_cut .syncCommittees epochOk
  have first := SyncCommitteeKeys.stages_keep altair (by decide) before
  have kept := SyncCommitteeKeys.stages_keep altair (by decide) later
  have edge := EpochStage.action_cases.mp update
  have drawnValidators := (edge.records (by decide)).1
  simp only [EpochStage.Edge, during, and_self, ↓reduceDIte] at edge
  have validators : run.epoched.validators = drawn.validators := by
    refine later.transport (fun a b : BeaconState preset u.fork => b.validators = a.validators)
      (fun _ => rfl) (fun one two => two.trans one) ?_
    intro k member _ _ stepOk
    have listed : k ∈ [EpochStage.proposerLookahead, .ptcWindow, .aggregationWindow] := member
    have other : k ≠ .rewards ∧ k ≠ .registry ∧ k ≠ .slashings ∧ k ≠ .pendingDeposits ∧
        k ≠ .pendingConsolidations ∧ k ≠ .effectiveBalances := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl <;> decide
    exact ((EpochStage.action_cases.mp stepOk).records other).1
  have plus : getCurrentEpoch mid + 1 = getCurrentEpoch run.result := by
    apply UInt64.toNat_inj.mp
    have midEpoch : getCurrentEpoch mid = getCurrentEpoch u.state := by
      simp only [getCurrentEpoch, first.1, cachedEq]
    have bound := (getCurrentEpoch run.result).toNat_lt
    rw [midEpoch, next, UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  have start : NextDrawnFrom (getCurrentEpoch run.result) ⟨u.fork, run.result⟩ := by
    intro altair' key member
    change key ∈ (run.epoched.nextSyncCommittee altair').value.pubkeys.toList at member
    rw [congrFun kept.2.2 altair'] at member
    have period : (getCurrentEpoch mid + 1) % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD = 0 := by
      rw [plus]
      exact (SyncCommitteeKeys.epoch_mod_iff _ _).mpr boundary
    obtain ⟨j, w, found, keyEq, active⟩ :=
      getNextSyncCommittee_active (processSyncCommitteeUpdates_next period edge) key member
    have found' : run.result.validators.data[j]? = some w := by
      change run.epoched.validators.data[j]? = some w
      rw [validators, drawnValidators]
      exact found
    exact ⟨j, w, found', keyEq, plus ▸ isActiveAt_eq_true_iff.mpr ⟨w, found', active⟩⟩
  -- The upgrades keep the slot, the keys of the next committee and the activity of each key.
  refine (processUpgrades_induction (property := fun q => q.fork < .pq →
    (.altair ≤ q.fork ∧ getCurrentEpoch q.state = getCurrentEpoch run.result ∧
      NextDrawnFrom (getCurrentEpoch run.result) q))
    (forked := ⟨u.fork, run.result⟩) ?_ (fun _ => ⟨altair, rfl, start⟩) upgrades early).2.2
  intro pre post held upgradeOk early
  obtain ⟨altairPre, epochPre, drawnPre⟩ := held (Nat.lt_trans post.property early)
  have duringPre : .altair ≤ pre.fork ∧ pre.fork < .pq :=
    ⟨altairPre, Nat.lt_trans post.property early⟩
  have frame := upgradeFrame_upgradeNext upgradeOk
  refine ⟨Nat.le_trans altairPre (Nat.le_of_lt post.property), ?_, fun duringPost key member => ?_⟩
  · rw [← epochPre]
    simp only [getCurrentEpoch, frame.slot]
  · rw [((SyncCommitteeKeys.upgradeNextStep (P := fun _ => True) (fun _ _ _ _ => trivial)
      upgradeOk).2 duringPost duringPre).2] at member
    obtain ⟨j, w, found, keyEq, active⟩ := drawnPre duringPre key member
    have activeKept := activeKept_upgradeNext upgradeOk early (getCurrentEpoch run.result)
      (by rw [← epochPre]; exact getCurrentEpoch_le_activityFixedEpoch _) j
    obtain ⟨w', found', keyEq'⟩ :=
      validators_getElem?_of_validatorKeys_prefix (frame.pubkeysPrefix early) found
    exact ⟨j, w', found', keyEq'.trans keyEq, activeKept.trans active⟩

/-- A run that enters an epoch which starts a period passes a state there with a fresh draw. -/
private theorem Run.draws_at {u x : ForkedBeaconState preset} (run : Run config checks u x)
    (altair : .altair ≤ u.fork) (early : x.fork < .pq) {drawEpoch : Nat}
    (boundary : drawEpoch % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat = 0)
    (low : epochOf u < drawEpoch) (high : drawEpoch ≤ epochOf x) :
    ∃ z, Nonempty (Run config checks z x) ∧ .altair ≤ z.fork ∧ epochOf z = drawEpoch ∧
      NextDrawnFrom (getCurrentEpoch z.state) z := by
  induction run with
  | nil => omega
  | @snoc middle last pre step ih =>
    have forks := step.chainStep.fork_le
    by_cases reached : drawEpoch ≤ epochOf middle
    · obtain ⟨z, ⟨tail⟩, rest⟩ := ih (Nat.lt_of_le_of_lt forks early) reached
      exact ⟨z, ⟨tail.snoc step⟩, rest⟩
    have altairMiddle : .altair ≤ middle.fork :=
      Nat.le_trans altair (fork_le_of_chainSteps pre.chainSteps)
    cases step with
    | @block _ before _ engine signed _ ok =>
      -- A block keeps the slot, so it enters no epoch.
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have same : getCurrentEpoch blockRun.result = getCurrentEpoch before := by
        simp only [getCurrentEpoch, (frame_processBlock blockRun.processedOk).slot]
      have high : drawEpoch ≤ (getCurrentEpoch blockRun.result).toNat := high
      rw [same] at high
      exact absurd high reached
    | slot ok =>
      have one : epochOf last ≤ epochOf middle + 1 := by
        obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
        have epochEq : getCurrentEpoch last.state = getCurrentEpoch advanced := by
          simp only [getCurrentEpoch, processUpgrades_slot upgrades]
        simp only [epochOf]
        rw [epochEq, getCurrentEpoch_toNat, getCurrentEpoch_toNat, advanceSlot_slot slotOk,
          Nat.succ_div]
        by_cases divides : preset.SLOTS_PER_EPOCH.toNat ∣ middle.state.slot.toNat + 1 <;>
          simp [divides]
      have entered : epochOf last = drawEpoch := by omega
      exact ⟨last, ⟨.nil⟩, Nat.le_trans altairMiddle forks, entered,
        advanceSlotAcross_draws ok altairMiddle early (by rw [entered]; exact boundary)
          (by omega)⟩

/-- A run from before Altair to Altair passes a state at Altair in the Altair fork epoch. -/
private theorem Run.altair_entry {g x : ForkedBeaconState preset} (run : Run config checks g x)
    (start : g.fork < .altair) (altair : .altair ≤ x.fork) :
    ∃ u, Nonempty (Run config checks u x) ∧ .altair ≤ u.fork ∧
      getCurrentEpoch u.state = config.ALTAIR_FORK_EPOCH := by
  induction run with
  | nil => exact absurd altair (Nat.not_le_of_lt start)
  | @snoc middle last pre step ih =>
    by_cases already : .altair ≤ middle.fork
    · obtain ⟨u, ⟨tail⟩, rest⟩ := ih already
      exact ⟨u, ⟨tail.snoc step⟩, rest⟩
    refine ⟨last, ⟨.nil⟩, altair, ?_⟩
    cases step with
    | block engine signed due ok => exact absurd altair already
    | slot ok =>
      -- The upgrade to Altair runs in its fork epoch, and the later upgrades keep the slot.
      obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
      refine processUpgrades_induction_due (forked := ⟨middle.fork, advanced⟩)
        (property := fun q => .altair ≤ q.fork → getCurrentEpoch q.state = config.ALTAIR_FORK_EPOCH)
        (fun {pre post} due held upgradeOk _ => ?_) (fun later => absurd later already) upgrades
        altair
      have epoch : getCurrentEpoch post.val.state = getCurrentEpoch pre.state := by
        simp only [getCurrentEpoch, (upgradeFrame_upgradeNext upgradeOk).slot]
      rw [epoch]
      by_cases altairPre : .altair ≤ pre.fork
      · exact held altairPre
      obtain ⟨fork, state⟩ := pre
      cases fork
      case phase0 => exact epoch_of_upgradeDue_phase0 due
      all_goals first
        | exact absurd (by dsimp only; decide) altairPre
        | (simp only [Consensus.upgradeNext] at upgradeOk; cases upgradeOk)

/-- A validator that exits by the start of a period has no seat once that period has finished.

The current committee is then drawn from validators active at a later start of a period. -/
theorem Run.currentSyncCommittee_not_mem_of_exited {g x : ForkedBeaconState preset}
    -- A run from genesis reaches `x`.
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    -- The state `x` is from Altair and before PQ.
    (during : .altair ≤ x.fork ∧ x.fork < .pq)
    -- The keys of the registry at `x` are distinct, as every run from genesis before PQ shows.
    (distinct : PubkeysDistinct x.state)
    -- The validator `v` sits at position `i` of `x`.
    {i : Nat} {v : Validator} (found : x.state.validators.data[i]? = some v)
    -- Period `n` starts after the Altair fork epoch.
    {n : Nat} (afterAltair : config.ALTAIR_FORK_EPOCH.toNat <
      n * preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat)
    -- The validator exits by the start of period `n`.
    (exited : v.exitEpoch.toNat ≤ n * preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat)
    -- Period `n` has finished by `x`.
    (finished : (n + 1) * preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat ≤
      (getCurrentEpoch x.state).toNat) :
    -- The validator has no seat in the current sync committee.
    v.pubkey ∉ (x.state.currentSyncCommittee during).value.pubkeys.toList := by
  obtain ⟨u, ⟨fromAltair⟩, altairU, epochU⟩ := run.altair_entry genesis.before during.1
  have positive : 0 < preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat :=
    Nat.pos_of_ne_zero fun zero => by rw [zero, Nat.mul_zero] at afterAltair; omega
  have syncPeriod : preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD ≠ 0 := fun zero => by
    rw [zero] at positive
    exact absurd positive (by decide)
  have maxed : max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat =
      preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat := Nat.max_eq_right positive
  -- The current period of `x` is `k + 1`, past period `n`.
  generalize current : (getCurrentEpoch x.state).toNat /
    preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat = period
  have past : n + 1 ≤ period := by
    rw [← current]
    exact (Nat.le_div_iff_mul_le positive).mpr finished
  have within : period * preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat ≤
      (getCurrentEpoch x.state).toNat := by
    rw [← current]
    exact Nat.div_mul_le_self ..
  obtain ⟨k, rfl⟩ : ∃ k, period = k + 1 := ⟨period - 1, by omega⟩
  have nk := Nat.mul_le_mul_right preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat
    (Nat.le_of_succ_le_succ past)
  -- The committee current at `x` was drawn at the start of period `k`.
  obtain ⟨z, ⟨tail⟩, altairZ, epochZ, drawnZ⟩ := fromAltair.draws_at altairU during.2
    (drawEpoch := k * preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat) (Nat.mul_mod_left ..)
    (by simp only [epochOf]; rw [epochU]; omega)
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ k)) within)
  have earlyZ : z.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) during.2
  rw [tail.currentSyncCommittee_eq_nextSyncCommittee_of_next_period syncPeriod
    (by rw [maxed, current]; simp only [epochOf] at epochZ; rw [epochZ,
      Nat.mul_div_cancel _ positive]) during.1 altairZ during.2]
  intro member
  obtain ⟨j, w, foundZ, keyEq, active⟩ := drawnZ ⟨altairZ, earlyZ⟩ _ member
  -- Distinct keys make that drawn validator the one at `i`.
  have uncrossed : PqUncrossed z.fork x.fork := .inl during.2
  obtain ⟨w', foundX, keyEq'⟩ := validators_getElem?_of_validatorKeys_prefix
    (validatorKeys_prefix_and_distinct_of_chainSteps tail.chainSteps uncrossed).1 foundZ
  obtain rfl := distinct.index_eq foundX found (keyEq'.trans keyEq)
  -- It was active at the start of period `k`, after its exit.
  have activeX := activeKept_of_chainSteps tail.chainSteps uncrossed _
    (getCurrentEpoch_le_activityFixedEpoch _) j
  rw [active] at activeX
  obtain ⟨v', read, isActive⟩ := isActiveAt_eq_true_iff.mp activeX
  cases found.symm.trans read
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at isActive
  have := UInt64.lt_iff_toNat_lt.mp isActive.2
  simp only [epochOf] at epochZ
  omega

end EthLib.Consensus
