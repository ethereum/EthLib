module

public import EthLib.Consensus.Proofs.AggregationCommittee
public import EthLib.Consensus.Proofs.Transition.Chain
public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.RegistryWrites
import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance

/-!
# Proofs: activity of payload timeliness and aggregation committees across PQ

Each member of a payload timeliness committee from Gloas is active, except in PQ-carried epochs.

Each member of an aggregation committee from PQ is active in its slot's epoch.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base Uint64

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- A step keeps the window of payload timeliness committees and of aggregation committees. -/
private def SameWin (state after : BeaconState preset fork) : Prop :=
  after.ptcWindow = state.ptcWindow ∧
    after.aggregationCommitteeWindow = state.aggregationCommitteeWindow


private theorem SameWin.laws : KeptLaws (@SameWin preset fork) :=
  (KeptLaws.eq _).and (KeptLaws.eq _)

private theorem SameWin.refl (state : BeaconState preset fork) :
    SameWin state state :=
  laws.refl state

private theorem SameWin.trans {a b c : BeaconState preset fork}
    (ab : SameWin a b) (bc : SameWin b c) : SameWin a c :=
  laws.trans ab bc

/-- A step that writes only the registry fields keeps both windows. -/
private theorem SameWin.of_writes (step : WritesRegistry state after) :
    SameWin state after :=
  step.keeps fun _ _ => ⟨rfl, rfl⟩

private theorem SameWin.foldlM {α ε : Type}
    {step : BeaconState preset fork → α → Except ε (BeaconState preset fork)}
    (keeps : ∀ s x t, step s x = .ok t → SameWin s t) {items : List α}
    (ok : items.foldlM step state = .ok after) : SameWin state after :=
  laws.foldlM keeps ok

namespace SameWin

private theorem processBuilderDepositRequest {gloas : .glamsterdam ≤ fork}
    {request : BuilderDepositRequest}
    (ok : Consensus.processBuilderDepositRequest config checks state gloas request = .ok after) :
    SameWin state after := by
  obtain ⟨_, _, rfl⟩ := processBuilderDepositRequest_builders ok
  exact ⟨rfl, rfl⟩

private theorem processBuilderExitRequest {gloas : .glamsterdam ≤ fork}
    {request : BuilderExitRequest}
    (ok : Consensus.processBuilderExitRequest config state gloas request = .ok after) :
    SameWin state after := by
  rcases processBuilderExitRequest_cases ok with rfl | ⟨_, _, _, _, _, exited⟩
  · exact .refl _
  · simp only [initiateBuilderExit, bind_ok_iff] at exited
    obtain ⟨_, _, _, _, set⟩ := exited
    obtain ⟨_, rfl⟩ := setBuilder_ok set
    exact ⟨rfl, rfl⟩

private theorem processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (ok : Consensus.processParentExecutionPayload config checks state gloas body = .ok after) :
    SameWin state after := by
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, _, _, exited, validatorRegistrations, builderRegistrations, _, _, settledOk,
      depositsOk, withdrawalsOk, consolidationsOk, buildersOk, exitsOk, -, requestedOk, -, rfl⟩
  · exact .refl _
  · have first : SameWin state settled := by
      rw [settleParentPayment_eq settledOk]
      exact ⟨rfl, rfl⟩
    have kept := first.trans <|
      (of_writes <| (WritesRegistry.laws.foldlM
        (fun _ _ _ ok => writesRegistry_processDepositRequest ok) depositsOk).trans <|
        (WritesRegistry.laws.foldlM
          (fun _ _ _ ok => writesRegistry_processWithdrawalRequest ok) withdrawalsOk).trans <|
        WritesRegistry.laws.foldlM
          (fun _ _ _ ok => writesRegistry_processConsolidationRequest ok) consolidationsOk).trans <|
      (foldlM (fun _ _ _ ok => processBuilderDepositRequest ok) buildersOk).trans <|
      (foldlM (fun _ _ _ ok => processBuilderExitRequest ok) exitsOk).trans <|
      (show SameWin exited { exited with
        validatorPqRegistrations := validatorRegistrations
        builderPqRegistrations := builderRegistrations } from ⟨rfl, rfl⟩).trans <|
      processParentVoluntaryExits_rel SameWin .refl (fun one two => one.trans two)
        (fun ok => of_writes (writesRegistry_processVoluntaryExitRequest ok)) requestedOk
    exact kept

private theorem applyExpectedWithdrawals {capella : .shapella ≤ fork}
    {expected : ExpectedWithdrawals}
    (ok : Consensus.applyExpectedWithdrawals state capella expected = .ok after) :
    SameWin state after := by
  apply applyExpectedWithdrawals_of_setters SameWin .refl
    (fun one two => one.trans two) (fun step => by
      rw [applyWithdrawal_eq step]
      exact ⟨rfl, rfl⟩) (computed := ok)
  all_goals exact fun _ _ => ⟨rfl, rfl⟩

private theorem processWithdrawals {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (ok : Consensus.processWithdrawals state capella payload = .ok after) :
    SameWin state after :=
  processWithdrawals_of SameWin (.refl _) (fun _ => applyExpectedWithdrawals) ok

private theorem processProposerSlashing {slashing : ProposerSlashing _}
    (ok : Consensus.processProposerSlashing config checks state slashing = .ok after) :
    SameWin state after := by
  have slashed := slashValidator_of_processProposerSlashing ok
  exact of_writes (writesRegistry_slashValidator slashed)

private theorem slashIfSlashable {step next : BeaconState preset fork × Bool}
    {index : ValidatorIndex} (ok : Consensus.slashIfSlashable config step index = .ok next) :
    SameWin step.1 next.1 := by
  obtain ⟨state, slashedAny⟩ := step
  obtain ⟨run, rfl⟩ := slashIfSlashable_steps ok
  exact run.result_of slashedAny (.refl _) fun _ _ slashed =>
    of_writes (writesRegistry_slashValidator slashed)

private theorem processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (ok : Consensus.processAttesterSlashing config checks state slashing = .ok after) :
    SameWin state after := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing ok
  exact foldlM_ok_invariant (fun step => SameWin state step.1)
    (fun _ _ _ before ok => before.trans (slashIfSlashable ok))
    (show SameWin state (state, false).1 from .refl state) folded

private theorem processAttestation {attestation : Attestation preset fork} {parentSlot : Slot}
    (ok : Consensus.processAttestation config checks state parentSlot attestation = .ok after) :
    SameWin state after := by
  by_cases altair : Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair] at ok
    obtain ⟨run, rfl⟩ := processAttestationAltair_steps ok
    have last : SameWin run.raised run.result := by
      rw [run.result_writes]
      exact ⟨rfl, rfl⟩
    have flags : ∀ (current : Bool) (participation : EpochParticipation preset fork),
        SameWin state (setEpochParticipation state current participation) := by
      intro current participation
      rw [setEpochParticipation_eq]
      exact ⟨rfl, rfl⟩
    exact (flags _ _).trans ((of_writes (writesRegistry_increaseBalance run.raisedOk)).trans last)
  obtain ⟨_, _, _, _, _, recorded, _⟩ := processAttestation_records (Nat.lt_of_not_le altair) ok
  have kept := recordPendingAttestation_ok recorded
  split at kept <;>
  · obtain ⟨_, rest⟩ := kept
    rw [← rest]
    exact ⟨rfl, rfl⟩

private theorem processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    (ok : Consensus.processBlsToExecutionChange config checks state signed = .ok after) :
    SameWin state after := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
  have set := run.nextOk
  exact of_writes (writesRegistry_setValidator set)

/-- Block operations keep both windows, one fold of the operations at a time. -/
private theorem processOperations {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    (ok : Consensus.processOperations config checks state body parentSlot = .ok after) :
    SameWin state after := by
  obtain ⟨_, _, _, proposersOk, slashingsOk, attestedOk, rest⟩ :=
    processOperations_folds_of SameWin .refl (fun one two => one.trans two)
      (fun ok => of_writes (writesRegistry_processDeposit ok))
      (fun exited => of_writes
        (writesRegistry_initiateValidatorExit (processVoluntaryExit_initiates exited)))
      (fun ok => processBlsToExecutionChange ok)
      (fun ok => of_writes (writesRegistry_processExecutionRequests ok)) ok
  exact (foldlM (fun _ _ _ ok => processProposerSlashing ok) proposersOk).trans <|
    (foldlM (fun _ _ _ ok => processAttesterSlashing ok) slashingsOk).trans <|
    (foldlM (fun _ _ _ ok => processAttestation ok) attestedOk).trans rest

private theorem processBlockExecution {body : BeaconBlockBody preset fork}
    {engine : ExecutionEngine preset fork} {bellatrix : .bellatrix ≤ fork}
    (ok : Consensus.processBlockExecution config checks engine state body bellatrix = .ok after) :
    SameWin state after :=
  processBlockExecution_of_writes SameWin (.refl _) (fun one two => one.trans two)
    processWithdrawals (fun _ _ => ⟨rfl, rfl⟩) ok

private theorem processBlockHeader {block : BeaconBlock preset fork}
    (ok : Consensus.processBlockHeader state block = .ok after) :
    SameWin state after := by
  obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok
  exact ⟨rfl, rfl⟩

private theorem processRandao {body : BeaconBlockBody preset fork}
    (ok : Consensus.processRandao config checks state body = .ok after) :
    SameWin state after := by
  obtain ⟨_, rfl⟩ := processRandao_eq ok
  exact ⟨rfl, rfl⟩

private theorem processEth1Data {before : fork < .hegota} {body : BeaconBlockBody preset fork}
    (ok : Consensus.processEth1Data before state body = .ok after) :
    SameWin state after := by
  obtain ⟨_, _, rest⟩ := processEth1Data_eq ok
  rw [← rest]
  exact ⟨rfl, rfl⟩

/-- The steps of a block before its operations keep both committees.

A block frame does not carry the committees.

So the parent payload and the execution part keep their own short proofs. -/
private theorem operationsInput {block : BeaconBlock preset fork}
    {engine : ExecutionEngine preset fork}
    (started : OperationsInput config checks engine state block after) :
    SameWin state after :=
  OperationsInput.step_of SameWin .refl (fun one two => one.trans two)
    (fun _ paid => processParentExecutionPayload paid) processBlockHeader
    (fun _ executed => processBlockExecution executed) processRandao
    (fun _ voted => processEth1Data voted) started

/-- A block keeps both committees, through each step of the block. -/
private theorem processBlock {block : BeaconBlock preset fork}
    {engine : ExecutionEngine preset fork}
    (ok : Consensus.processBlock config checks engine state block = .ok after) :
    SameWin state after := by
  obtain ⟨run, rfl⟩ := processBlock_ok ok
  have head : SameWin state run.input.result := operationsInput (.of_run run.input)
  have tail : SameWin run.operated run.result :=
    run.syncedStep_of SameWin .refl fun _ synced => by
      obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
      exact .refl _
  exact head.trans ((processOperations run.operatedOk).trans tail)

private theorem applyDeltas {rewards penalties : Array Gwei} {index : Nat}
    (ok : Consensus.applyDeltas rewards penalties state index = .ok after) :
    SameWin state after := by
  simp only [Consensus.applyDeltas, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨_, _, _, _, _, raised, _, _, lowered⟩ := ok
  exact of_writes ((writesRegistry_increaseBalance raised).trans
    (writesRegistry_decreaseBalance lowered))

private theorem applyAllDeltas {deltas : RewardsAndPenalties}
    (ok : Consensus.applyAllDeltas state deltas = .ok after) : SameWin state after :=
  foldlM (fun _ _ _ ok => applyDeltas ok) ok

private theorem processRewardsAndPenalties
    (ok : Consensus.processRewardsAndPenalties config state = .ok after) :
    SameWin state after := by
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
    SameWin state after := by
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
    SameWin state after := by
  simp only [Consensus.activateValidator, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨_, _, _, _, set⟩ := ok
  exact of_writes (writesRegistry_setValidator set)

private theorem updateRegistryEntryElectra {activationEpoch : Epoch} {index : Nat}
    (ok : Consensus.updateRegistryEntryElectra config activationEpoch state index = .ok after) :
    SameWin state after := by
  simp only [Consensus.updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨_, _, ok⟩ := ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, set⟩ := ok
    exact of_writes (writesRegistry_setValidatorAt set)
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, exited⟩ := ok
    exact of_writes (writesRegistry_initiateValidatorExit exited)
  split at ok
  · exact of_writes (writesRegistry_setValidatorAt (liftAccessor_ok.mp ok))
  · cases ok; exact .refl _

private theorem processRegistryUpdates
    (ok : Consensus.processRegistryUpdates config state = .ok after) :
    SameWin state after := by
  by_cases electra : .pectra ≤ fork
  · exact processRegistryUpdates_invariant_of_electra electra (SameWin state)
      (fun _ _ _ _ _ before ok => before.trans (updateRegistryEntryElectra ok)) (.refl state) ok
  obtain ⟨_, _, updated, _, activated⟩ :=
    processRegistryUpdates_ok_of_lt_electra (Nat.lt_of_not_le electra) ok
  exact (foldlM (fun _ _ _ ok => updateRegistryEntry ok) updated).trans
    (foldlM (fun _ _ _ ok => activateValidator ok) activated)

private theorem applySlashingPenalty {total adjusted : Gwei} {index : Nat}
    (ok : Consensus.applySlashingPenalty state total adjusted index = .ok after) :
    SameWin state after := by
  simp only [Consensus.applySlashingPenalty, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨_, _, ok⟩ := ok
  split at ok
  · obtain ⟨_, _, ok⟩ := bind_ok_iff.mp ok
    split at ok
    · simp only [bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨_, _, _, _, _, _, lowered⟩ := ok
      exact of_writes (writesRegistry_decreaseBalance lowered)
    · cases ok; exact .refl _
  · cases ok; exact .refl _

private theorem applySlashingPenaltyElectra {perIncrement : Gwei} {index : Nat}
    (ok : Consensus.applySlashingPenaltyElectra state perIncrement index = .ok after) :
    SameWin state after := by
  simp only [Consensus.applySlashingPenaltyElectra, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨_, _, ok⟩ := ok
  split at ok
  · obtain ⟨_, _, ok⟩ := bind_ok_iff.mp ok
    split at ok
    · simp only [bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨_, _, _, _, lowered⟩ := ok
      exact of_writes (writesRegistry_decreaseBalance lowered)
    · cases ok; exact .refl _
  · cases ok; exact .refl _

private theorem processSlashings (ok : Consensus.processSlashings state = .ok after) :
    SameWin state after := by
  unfold Consensus.processSlashings at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨_, _, _, _, _, _, ok⟩ := ok
  split at ok
  · obtain ⟨_, _, applied⟩ := bind_ok_iff.mp ok
    exact foldlM (fun _ _ _ ok => applySlashingPenaltyElectra ok) applied
  · exact foldlM (fun _ _ _ ok => applySlashingPenalty ok) ok

private theorem processEffectiveBalanceUpdates
    (ok : Consensus.processEffectiveBalanceUpdates state = .ok after) :
    SameWin state after := by
  refine Consensus.processEffectiveBalanceUpdates_induction (SameWin state)
    (fun _ _ _ before ok => before.trans ?_) (.refl state) ok
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨_, _, _, _, _, _, set⟩ := ok
  exact of_writes (writesRegistry_setValidatorAt set)

private theorem passPendingConsolidations {nextEpoch : Epoch} :
    ∀ {consolidations : List PendingConsolidation} {state : BeaconState preset fork}
      {result : BeaconState preset fork × Nat},
      Consensus.passPendingConsolidations nextEpoch state consolidations = .ok result →
      SameWin state result.1
  | [], _, _, ok => by
    cases ok; exact .refl _
  | consolidation :: rest, state, result, ok => by
    simp only [Consensus.passPendingConsolidations, bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨source, _, ok⟩ := ok
    split at ok
    · obtain ⟨⟨passed, read⟩, passedOk, ok⟩ := bind_ok_iff.mp ok
      cases ok
      exact passPendingConsolidations (result := (passed, read)) passedOk
    split at ok
    · cases ok; exact .refl _
    simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, lowered, loweredOk, raised, raisedOk, ⟨passed, read⟩, passedOk, ok⟩ := ok
    cases ok
    exact (of_writes ((writesRegistry_decreaseBalance loweredOk).trans
      (writesRegistry_increaseBalance raisedOk))).trans
      (passPendingConsolidations (result := (passed, read)) passedOk)

private theorem processPendingDeposits {electra : .pectra ≤ fork}
    (ok : Consensus.processPendingDeposits config checks state electra = .ok after) :
    SameWin state after := by
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied ok
  -- Each deposit applied keeps the sync committees, and the writes after them touch neither.
  exact (foldlM_ok_invariant (SameWin state)
    (fun _ _ _ prior step => prior.trans (of_writes (writesRegistry_applyPendingDeposit step)))
    (.refl _) run.applies :)

private theorem processPendingConsolidations {electra : .pectra ≤ fork}
    (ok : Consensus.processPendingConsolidations state electra = .ok after) :
    SameWin state after := by
  obtain ⟨-, _, _, _, passed, -, rfl⟩ := processPendingConsolidations_eq ok
  exact passPendingConsolidations passed

private theorem processInactivityUpdates {altair : .altair ≤ fork}
    (ok : Consensus.processInactivityUpdates config state altair = .ok after) :
    SameWin state after := by
  unfold Consensus.processInactivityUpdates at ok
  split at ok
  · cases ok; exact .refl _
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, _, _, _, rfl⟩ := ok
    exact ⟨rfl, rfl⟩

private theorem processEth1DataReset {before : fork < .hegota}
    (ok : Consensus.processEth1DataReset before state = .ok after) :
    SameWin state after := by
  simp only [Consensus.processEth1DataReset, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨_, _, ok⟩ := ok
  split at ok
  · cases ok
  split at ok <;> cases ok <;> exact ⟨rfl, rfl⟩

private theorem processSlashingsReset (ok : Consensus.processSlashingsReset state = .ok after) :
    SameWin state after := by
  obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq ok
  exact ⟨rfl, rfl⟩

private theorem processRandaoMixesReset (ok : Consensus.processRandaoMixesReset state = .ok after) :
    SameWin state after := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq ok
  exact ⟨rfl, rfl⟩

private theorem processHistoricalRootsUpdate {before : fork < .shapella}
    (ok : Consensus.processHistoricalRootsUpdate state before = .ok after) :
    SameWin state after := by
  unfold Consensus.processHistoricalRootsUpdate at ok
  simp only [bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨_, _, ok⟩ := ok
  split at ok
  · cases ok
  split at ok
  · simp only [bind_ok_iff, liftSsz_ok, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, _, _, _, rfl⟩ := ok
    exact ⟨rfl, rfl⟩
  · cases ok; exact .refl _

private theorem processHistoricalSummariesUpdate {capella : .shapella ≤ fork}
    (ok : Consensus.processHistoricalSummariesUpdate state capella = .ok after) :
    SameWin state after := by
  simp only [Consensus.processHistoricalSummariesUpdate, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨_, _, ok⟩ := ok
  split at ok
  · cases ok
  split at ok
  · simp only [bind_ok_iff] at ok
    obtain ⟨_, _, _, _, ok⟩ := ok
    split at ok
    · cases ok; exact ⟨rfl, rfl⟩
    · cases ok
  · cases ok; exact .refl _

private theorem processJustificationAndFinalization
    (ok : Consensus.processJustificationAndFinalization config state = .ok after) :
    SameWin state after := by
  rcases processJustificationAndFinalization_ok ok with rfl | ⟨_, _, _, weighed⟩
  · exact .refl _
  · -- The weighing writes only the three checkpoints and the bits of justification.
    rw [← weighJustificationAndFinalization_frame weighed]
    exact ⟨rfl, rfl⟩
end SameWin

/-- An epoch stage other than the two window updates keeps both windows. -/
private theorem stage_same (altair : .altair ≤ fork) {k : EpochStage}
    (other : k ≠ .ptcWindow) (look : k ≠ .aggregationWindow) {a b : BeaconState preset fork}
    (edge : EpochStage.Edge config checks k a b) : SameWin a b := by
  cases k <;> simp only [EpochStage.Edge, altair, ↓reduceDIte] at edge
  case justification => exact (SameWin.processJustificationAndFinalization edge)
  case inactivity => exact (SameWin.processInactivityUpdates edge)
  case rewards => exact (SameWin.processRewardsAndPenalties edge)
  case registry => exact (SameWin.processRegistryUpdates edge)
  case slashings => exact (SameWin.processSlashings edge)
  case eth1Reset =>
    split at edge
    · exact (SameWin.processEth1DataReset edge)
    · subst edge
      exact ⟨rfl, rfl⟩
  case pendingDeposits =>
    split at edge
    · exact (SameWin.processPendingDeposits edge)
    · subst edge
      exact ⟨rfl, rfl⟩
  case pendingConsolidations =>
    split at edge
    · exact (SameWin.processPendingConsolidations edge)
    · subst edge
      exact ⟨rfl, rfl⟩
  case payments =>
    split at edge
    · rw [processBuilderPendingPayments_eq edge]
      exact ⟨rfl, rfl⟩
    · subst edge
      exact ⟨rfl, rfl⟩
  case effectiveBalances => exact (SameWin.processEffectiveBalanceUpdates edge)
  case slashingsReset => exact (SameWin.processSlashingsReset edge)
  case randaoReset => exact (SameWin.processRandaoMixesReset edge)
  case history =>
    split at edge
    · exact (SameWin.processHistoricalSummariesUpdate edge)
    · exact (SameWin.processHistoricalRootsUpdate edge)
  case participation =>
    subst edge
    exact ⟨rfl, rfl⟩
  case syncCommittees =>
    split at edge
    · simp only [Consensus.processSyncCommitteeUpdates, bind_ok_iff, liftAccessor_ok] at edge
      obtain ⟨_, _, edge⟩ := edge
      split at edge
      · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
        obtain ⟨_, _, rfl⟩ := edge
        exact ⟨rfl, rfl⟩
      · cases edge; exact ⟨rfl, rfl⟩
    · subst edge
      exact ⟨rfl, rfl⟩
  case proposerLookahead =>
    split at edge
    · simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      exact ⟨rfl, rfl⟩
    · subst edge
      exact ⟨rfl, rfl⟩
  case ptcWindow => exact absurd rfl other
  case aggregationWindow => exact absurd rfl look

/-! ## Stages of an epoch and the two windows -/

/-- An epoch stage other than the move of the payload window keeps that window. -/
private theorem stage_ptc (altair : .altair ≤ fork) {k : EpochStage} (other : k ≠ .ptcWindow)
    {a b : BeaconState preset fork} (edge : EpochStage.Edge config checks k a b) :
    b.ptcWindow = a.ptcWindow := by
  by_cases agg : k = .aggregationWindow
  · subst agg
    simp only [EpochStage.Edge] at edge
    split at edge
    · simp only [processAggregationCommitteeWindow, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at edge
      obtain ⟨_, _, rfl⟩ := edge
      rfl
    · subst edge
      rfl
  · exact (stage_same altair other agg edge).1

/-- An epoch stage other than the move of the aggregation window keeps that window. -/
private theorem stage_agg (altair : .altair ≤ fork) {k : EpochStage}
    (other : k ≠ .aggregationWindow)
    {a b : BeaconState preset fork} (edge : EpochStage.Edge config checks k a b) :
    b.aggregationCommitteeWindow = a.aggregationCommitteeWindow := by
  by_cases ptc : k = .ptcWindow
  · subst ptc
    simp only [EpochStage.Edge] at edge
    split at edge
    · simp only [processPtcWindow, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      rfl
    · subst edge
      rfl
  · exact (stage_same altair ptc other edge).2

/-- From Gloas, an epoch moves the payload window and keeps the result and the registry. -/
private theorem processEpoch_ptcCut (gloas : .glamsterdam ≤ fork)
    (ok : EthLib.Consensus.processEpoch config checks state = .ok after) :
    ∃ looked windowed, looked.slot = state.slot ∧ looked.ptcWindow = state.ptcWindow ∧
      processPtcWindow config looked gloas = .ok windowed ∧
      after.validators = looked.validators ∧ after.ptcWindow = windowed.ptcWindow := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) gloas
  obtain ⟨looked, next, head, step, rest⟩ := processEpoch_cut .ptcWindow ok
  have kept := head.transport
    (fun a b : BeaconState preset fork => b.slot = a.slot ∧ b.ptcWindow = a.ptcWindow)
    (fun _ => ⟨rfl, rfl⟩) (fun ab bc => ⟨bc.1.trans ab.1, bc.2.trans ab.2⟩)
    (fun k member _ _ computed =>
      have edge := EpochStage.action_cases.mp computed
      ⟨edge.slot_eq, stage_ptc altair (fun same => absurd (same ▸ member) (by decide)) edge⟩)
  have last := rest.transport (fun a b : BeaconState preset fork => b.ptcWindow = a.ptcWindow)
    (fun _ => rfl) (fun ab bc => bc.trans ab)
    (fun k member _ _ computed => stage_ptc altair (fun same => absurd (same ▸ member) (by decide))
      (EpochStage.action_cases.mp computed))
  have registry := (EpochTrace.records (by decide) rest).1
  have moved := EpochStage.action_cases.mp step
  simp only [EpochStage.Edge, gloas, ↓reduceDIte] at moved
  refine ⟨looked, next, kept.1, kept.2, moved, ?_, last⟩
  simp only [processPtcWindow, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at moved
  obtain ⟨_, _, _, _, rfl⟩ := moved
  exact registry

/-- From PQ, an epoch moves the aggregation window and keeps the result and the registry. -/
private theorem processEpoch_aggCut (pq : .pq ≤ fork)
    (ok : EthLib.Consensus.processEpoch config checks state = .ok after) :
    ∃ looked windowed, looked.slot = state.slot ∧
      looked.aggregationCommitteeWindow = state.aggregationCommitteeWindow ∧
      processAggregationCommitteeWindow config looked pq = .ok windowed ∧
      after.validators = looked.validators ∧
      after.aggregationCommitteeWindow = windowed.aggregationCommitteeWindow := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨looked, next, head, step, rest⟩ := processEpoch_cut .aggregationWindow ok
  have kept := head.transport
    (fun a b : BeaconState preset fork =>
      b.slot = a.slot ∧ b.aggregationCommitteeWindow = a.aggregationCommitteeWindow)
    (fun _ => ⟨rfl, rfl⟩) (fun ab bc => ⟨bc.1.trans ab.1, bc.2.trans ab.2⟩)
    (fun k member _ _ computed =>
      have edge := EpochStage.action_cases.mp computed
      ⟨edge.slot_eq, stage_agg altair (fun same => absurd (same ▸ member) (by decide)) edge⟩)
  have last := rest.transport
    (fun a b : BeaconState preset fork =>
      b.aggregationCommitteeWindow = a.aggregationCommitteeWindow)
    (fun _ => rfl) (fun ab bc => bc.trans ab)
    (fun k member _ _ computed => stage_agg altair (fun same => absurd (same ▸ member) (by decide))
      (EpochStage.action_cases.mp computed))
  have registry := (EpochTrace.records (by decide) rest).1
  have moved := EpochStage.action_cases.mp step
  simp only [EpochStage.Edge, pq, ↓reduceDIte] at moved
  refine ⟨looked, next, kept.1, kept.2, moved, ?_, last⟩
  simp only [processAggregationCommitteeWindow, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at moved
  obtain ⟨_, _, rfl⟩ := moved
  exact registry

/-! ## Drawn members are active -/

/-- Each member of a beacon committee is active at the epoch of its slot. -/
private theorem active_of_getBeaconCommittee {s : BeaconState preset fork} {slot : Slot}
    {index : CommitteeIndex} {committee : Array ValidatorIndex}
    (computed : getBeaconCommittee config s slot index = .ok committee)
    {member : ValidatorIndex} (mem : member ∈ committee) :
    isActiveAt s (computeEpochAtSlot preset slot) member.toNat = true := by
  obtain ⟨_, _, shuffleOk⟩ :=
    attesterShuffle_ok_of_getBeaconCommittee computed (Array.size_pos_of_mem mem)
  simp only [attesterShuffle, bind_ok_iff] at shuffleOk
  obtain ⟨_, _, indices, indicesOk, _⟩ := shuffleOk
  have listed := mem_getActiveValidatorIndices_of_getBeaconCommittee computed mem
  rw [← getActiveValidatorIndicesChecked_ok indicesOk] at listed
  exact isActiveAt_eq_true_iff.mpr
    ((mem_iff_of_getActiveValidatorIndicesChecked_ok indicesOk).mp listed)

/-- Each member of a computed payload timeliness committee is active at the epoch of its slot. -/
private theorem active_of_computePtc {s : BeaconState preset fork} {slot : Slot}
    {committee : PayloadTimelinessCommittee preset fork}
    (computed : computePtc config s slot = .ok committee) :
    ∀ member ∈ committee.toList,
      isActiveAt s (computeEpochAtSlot preset slot) member.toNat = true := by
  intro member mem
  obtain ⟨members, found, sub⟩ := mem_of_computePtc computed
  obtain ⟨_, _, committee', cut, seated⟩ := (mem_slotCommitteeMembers found).mp (sub member mem)
  exact active_of_getBeaconCommittee cut seated

/-- Each member of a computed aggregation committee is active at the epoch of its slot. -/
private theorem active_of_computeAggregationCommittees {s : BeaconState preset fork} {slot : Slot}
    {committees : AggregationCommittees}
    (computed : computeAggregationCommittees config s slot = .ok committees) :
    ∀ c ∈ committees.data, ∀ member ∈ c.data,
      isActiveAt s (computeEpochAtSlot preset slot) member.toNat = true := by
  intro c mem member seated
  obtain ⟨i, lt, rfl⟩ := Array.mem_iff_getElem.mp mem
  obtain ⟨committee, cut, sub⟩ := mem_getBeaconCommittee_of_computeAggregationCommittees computed lt
  exact active_of_getBeaconCommittee cut (sub member seated)

/-! ## The invariants -/

/-- Payload committee members at current or later slots are active, except in PQ-carried epochs. -/
private def PtcCarried (config : Config) (s : BeaconState preset fork) : Prop :=
  ∀ gloas : Fork.glamsterdam ≤ fork, ∀ (p : Nat)
    (inside : p < (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat),
    preset.SLOTS_PER_EPOCH.toNat ≤ p → ∀ epoch : Epoch,
      epoch.toNat + 1 = (getCurrentEpoch s).toNat + p / preset.SLOTS_PER_EPOCH.toNat →
      ∀ member ∈ ((s.ptcWindow gloas)[p]'inside).toList,
        isActiveAt s epoch member.toNat = true ∨
          (Fork.pq ≤ fork ∧
            epoch.toNat ≤ config.PQ_FORK_EPOCH.toNat + preset.MIN_SEED_LOOKAHEAD.toNat)

/-- From PQ, aggregation committee members at current or later slots are active. -/
private def AggCarried (s : BeaconState preset fork) : Prop :=
  ∀ pq : Fork.pq ≤ fork, ∀ (p : Nat)
    (inside : p < (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat),
    preset.SLOTS_PER_EPOCH.toNat ≤ p → ∀ epoch : Epoch,
      epoch.toNat + 1 = (getCurrentEpoch s).toNat + p / preset.SLOTS_PER_EPOCH.toNat →
      ∀ c ∈ ((s.aggregationCommitteeWindow pq)[p]'inside).data, ∀ member ∈ c.data,
        isActiveAt s epoch member.toNat = true

/-- The epoch of a window position lies within the epochs whose activity a step keeps. -/
private theorem pos_le_fixed
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {s : BeaconState preset fork} {p : Nat}
    (inside : p < (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat)
    {epoch : Epoch} {shift : Nat}
    (he : epoch.toNat + 1 = (getCurrentEpoch s).toNat + shift + p / preset.SLOTS_PER_EPOCH.toNat)
    (small : shift ≤ 1) : epoch ≤ activityFixedEpoch s := by
  rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
  have q : p / preset.SLOTS_PER_EPOCH.toNat < preset.MIN_SEED_LOOKAHEAD.toNat + 2 :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact inside)
  have := epoch.toNat_lt
  generalize p / preset.SLOTS_PER_EPOCH.toNat = d at he q
  omega

private theorem PtcCarried.keep
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {s t : BeaconState preset fork} (h : PtcCarried config s)
    (epoch : getCurrentEpoch t = getCurrentEpoch s) (win : t.ptcWindow = s.ptcWindow)
    (kept : ActiveKept (activityFixedEpoch s) s t) : PtcCarried config t := by
  intro gloas p inside after e he member mem
  rw [epoch] at he
  rw [win] at mem
  rcases h gloas p inside after e he member mem with active | stale
  · left
    rw [kept e (pos_le_fixed covers inside (shift := 0) (by omega) (Nat.zero_le _))]
    exact active
  · exact .inr stale

private theorem AggCarried.keep
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {s t : BeaconState preset fork} (h : AggCarried s)
    (epoch : getCurrentEpoch t = getCurrentEpoch s)
    (win : t.aggregationCommitteeWindow = s.aggregationCommitteeWindow)
    (kept : ActiveKept (activityFixedEpoch s) s t) : AggCarried t := by
  intro pq p inside after e he c mem member seated
  rw [epoch] at he
  rw [win] at mem
  rw [kept e (pos_le_fixed covers inside (shift := 0) (by omega) (Nat.zero_le _))]
  exact h pq p inside after e he c mem member seated

/-- A block keeps both invariants. -/
private theorem carried_processBlock
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {engine : ExecutionEngine preset fork} {s after : BeaconState preset fork}
    {block : BeaconBlock preset fork} (h : PtcCarried config s ∧ AggCarried s)
    (ok : EthLib.Consensus.processBlock config checks engine s block = .ok after) :
    PtcCarried config after ∧ AggCarried after := by
  have epoch : getCurrentEpoch after = getCurrentEpoch s :=
    UInt64.toNat_inj.mp (by rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat,
      (frame_processBlock ok).slot])
  have same := SameWin.processBlock ok
  exact ⟨h.1.keep covers epoch same.1 (activeKept_processBlock ok),
    h.2.keep covers epoch same.2 (activeKept_processBlock ok)⟩

/-- A slot step preserves the payload committee activity invariant across epoch moves. -/
private theorem PtcCarried.advanceSlot
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {s after : BeaconState preset fork} (h : PtcCarried config s)
    (ok : EthLib.Consensus.advanceSlot config checks s = .ok after) : PtcCarried config after := by
  have kept := activeKept_advanceSlot ok
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨w, cachedEq⟩ := processSlot_ok run.cachedOk
  have epochedOk := run.epochedOk
  rw [cachedEq] at epochedOk
  rcases processEpochIfLastSlot_cases epochedOk with ⟨boundary, epochOk⟩ | ⟨inner, same⟩
  · intro gloas p inside after e he member mem
    obtain ⟨looked, windowed, lookedSlot, lookedWin, moved, validators, winEq⟩ :=
      processEpoch_ptcCut gloas epochOk
    obtain ⟨keptEntries, nextEpoch, nextNat, fresh⟩ := processPtcWindow_spec moved
    have epochNext : (getCurrentEpoch run.result).toNat = (getCurrentEpoch s).toNat + 1 := by
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
      exact nextSlot_epoch_of_boundary run.next_toNat boundary
    rw [epochNext] at he
    have mem' : member ∈ ((windowed.ptcWindow gloas)[p]'inside).toList := by
      rw [← winEq]
      exact mem
    have whole : (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat =
        (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat +
          preset.SLOTS_PER_EPOCH.toNat := Nat.succ_mul _ _
    have positive : 0 < preset.SLOTS_PER_EPOCH.toNat :=
      Nat.pos_of_ne_zero fun zero => by simp [zero] at inside
    by_cases shifted : p + preset.SLOTS_PER_EPOCH.toNat <
        (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat
    · -- An entry moved one epoch toward the start was an entry of the state before, same epoch.
      rw [keptEntries p shifted, lookedWin] at mem'
      rcases h gloas (p + preset.SLOTS_PER_EPOCH.toNat) shifted (by omega) e (by
          rw [Nat.add_div_right _ positive]; omega) member mem' with active | stale
      · left
        rw [kept e (pos_le_fixed covers inside (shift := 1) (by omega) (Nat.le_refl _))]
        exact active
      · exact .inr stale
    · -- The last epoch is drawn from the validators active in it.
      obtain ⟨slot, slotOk, computed⟩ := fresh p inside (by omega)
      have top : p / preset.SLOTS_PER_EPOCH.toNat = preset.MIN_SEED_LOOKAHEAD.toNat + 1 :=
        Nat.div_eq_of_lt_le (by omega) inside
      have slotEpoch := computeEpochAtSlot_committeeWindowSlot (by omega) slotOk
      have curLooked : (getCurrentEpoch looked).toNat = (getCurrentEpoch s).toNat := by
        rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, lookedSlot]
      obtain rfl : e = computeEpochAtSlot preset slot := UInt64.toNat_inj.mp (by
        rw [slotEpoch, nextNat, curLooked]
        omega)
      left
      have active := active_of_computePtc computed member mem'
      unfold isActiveAt at active ⊢
      rw [show run.result.validators = looked.validators from validators]
      exact active
  · -- Inside an epoch the slot keeps the epoch, the window and the registry.
    rw [AdvanceSlotRun.result, same]
    refine h.keep covers (UInt64.toNat_inj.mp ?_) rfl (ActiveKept.of_validators rfl _)
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
    exact nextSlot_epoch_of_inside run.next_toNat inner

/-- A slot keeps the aggregation invariant. -/
private theorem AggCarried.advanceSlot
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {s after : BeaconState preset fork} (h : AggCarried s)
    (ok : EthLib.Consensus.advanceSlot config checks s = .ok after) : AggCarried after := by
  have kept := activeKept_advanceSlot ok
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨w, cachedEq⟩ := processSlot_ok run.cachedOk
  have epochedOk := run.epochedOk
  rw [cachedEq] at epochedOk
  rcases processEpochIfLastSlot_cases epochedOk with ⟨boundary, epochOk⟩ | ⟨inner, same⟩
  · intro pq p inside after e he c mem member seated
    obtain ⟨looked, windowed, lookedSlot, lookedWin, moved, validators, winEq⟩ :=
      processEpoch_aggCut pq epochOk
    simp only [processAggregationCommitteeWindow, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at moved
    obtain ⟨window, shifted, rfl⟩ := moved
    obtain ⟨rooted, rootedOk, rfl⟩ := map_ok_iff.mp shifted
    obtain ⟨keptEntries, nextEpoch, nextNat, fresh⟩ :=
      shiftCommitteeWindow_spec (direct := computeAggregationCommittees config looked)
        (fun _ => rfl) rootedOk
    have epochNext : (getCurrentEpoch run.result).toNat = (getCurrentEpoch s).toNat + 1 := by
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
      exact nextSlot_epoch_of_boundary run.next_toNat boundary
    rw [epochNext] at he
    have mem' : c ∈ (rooted[p]'inside).data := by
      have := winEq ▸ mem
      exact this
    have whole : (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat =
        (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat +
          preset.SLOTS_PER_EPOCH.toNat := Nat.succ_mul _ _
    have positive : 0 < preset.SLOTS_PER_EPOCH.toNat :=
      Nat.pos_of_ne_zero fun zero => by simp [zero] at inside
    by_cases shift : p + preset.SLOTS_PER_EPOCH.toNat <
        (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat
    · rw [keptEntries p shift] at mem'
      have mem'' :
          c ∈ ((s.aggregationCommitteeWindow pq)[p + preset.SLOTS_PER_EPOCH.toNat]'shift).data := by
        have := lookedWin ▸ mem'
        exact this
      rw [kept e (pos_le_fixed covers inside (shift := 1) (by omega) (Nat.le_refl _))]
      exact h pq (p + preset.SLOTS_PER_EPOCH.toNat) shift (by omega) e (by
        rw [Nat.add_div_right _ positive]; omega) c mem'' member seated
    · obtain ⟨slot, slotOk, computed⟩ := fresh p inside (by omega)
      have top : p / preset.SLOTS_PER_EPOCH.toNat = preset.MIN_SEED_LOOKAHEAD.toNat + 1 :=
        Nat.div_eq_of_lt_le (by omega) inside
      have slotEpoch := computeEpochAtSlot_committeeWindowSlot (by omega) slotOk
      have curLooked : (getCurrentEpoch looked).toNat = (getCurrentEpoch s).toNat := by
        rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, lookedSlot]
      obtain rfl : e = computeEpochAtSlot preset slot := UInt64.toNat_inj.mp (by
        rw [slotEpoch, nextNat, curLooked]
        omega)
      have active := active_of_computeAggregationCommittees computed c mem' member seated
      unfold isActiveAt at active ⊢
      rw [show run.result.validators = looked.validators from validators]
      exact active
  · rw [AdvanceSlotRun.result, same]
    refine h.keep covers (UInt64.toNat_inj.mp ?_) rfl (ActiveKept.of_validators rfl _)
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
    exact nextSlot_epoch_of_inside run.next_toNat inner

/-- A freshly built window slot lies in that window position's epoch. -/
private theorem init_epoch {s : BeaconState preset fork} {p : Nat} {slot : Slot}
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (after : preset.SLOTS_PER_EPOCH.toNat ≤ p)
    (slotOk : committeeWindowSlot preset (getCurrentEpoch s) (p - preset.SLOTS_PER_EPOCH.toNat) =
      .ok slot) {e : Epoch}
    (he : e.toNat + 1 = (getCurrentEpoch s).toNat + p / preset.SLOTS_PER_EPOCH.toNat) :
    e = computeEpochAtSlot preset slot := by
  rw [computeEpochAtSlot_committeeWindowSlot_eq_add positive slotOk]
  have shifted : (p - preset.SLOTS_PER_EPOCH.toNat) / preset.SLOTS_PER_EPOCH.toNat =
      p / preset.SLOTS_PER_EPOCH.toNat - 1 := by
    have := Nat.sub_mul_div p preset.SLOTS_PER_EPOCH.toNat 1
    rwa [Nat.mul_one] at this
  apply UInt64.toNat_inj.mp
  have := e.toNat_lt
  rw [UInt64.toNat_add, Nat.toUInt64_eq, UInt64.toNat_ofNat', shifted]
  have q : 1 ≤ p / preset.SLOTS_PER_EPOCH.toNat := (Nat.le_div_iff_mul_le positive).mpr (by omega)
  omega

/-- The upgrade to Gloas starts the payload invariant: it computes the window on its own state. -/
private theorem ptc_upgradeToGloas {pre : BeaconState preset .fusaka}
    {post : BeaconState preset .glamsterdam}
    (ok : upgradeToGloas config checks pre = .ok post) : PtcCarried config post := by
  unfold upgradeToGloas at ok
  obtain ⟨root, -, rest⟩ := bind_ok_iff.mp ok
  obtain ⟨window, initialized, onboarded⟩ := bind_ok_iff.mp rest
  obtain ⟨⟨builders, pending, rfl⟩, -⟩ := onboardBuildersFromPendingDeposits_spec onboarded
  rw [liftAccessor_ok, initializePtcWindow_eq] at initialized
  obtain ⟨committees, mapped, rfl⟩ := map_ok_iff.mp initialized
  intro gloas p inside after e he member mem
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat :=
    Nat.pos_of_ne_zero fun zero => by simp [zero] at inside
  have entry := vector_mapM_ok_getElem mapped p inside
  simp only [Vector.getElem_range, Nat.not_lt.mpr after, ↓reduceIte, bind_ok_iff] at entry
  obtain ⟨slot, slotOk, computed⟩ := entry
  obtain rfl := init_epoch positive after slotOk he
  exact .inl (active_of_computePtc computed member mem)

/-- An upgrade to a fork before PQ keeps the payload invariant; the upgrade to Gloas starts it. -/
private theorem PtcCarried.upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (h : PtcCarried config pre.state)
    (ok : EthLib.Consensus.upgradeNext config checks pre = .ok post)
    (beforePq : post.val.fork < .pq) : PtcCarried config post.val.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [EthLib.Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  case glamsterdam =>
    obtain ⟨_, upgraded, rfl⟩ := ok
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    intro gloas p inside after e he member mem
    rcases h (by decide : Fork.glamsterdam ≤ Fork.glamsterdam) p inside after e he member mem with
      active | ⟨bad, -⟩
    · exact .inl active
    · exact absurd bad (by dsimp only; decide)
  case fusaka =>
    obtain ⟨_, upgraded, rfl⟩ := ok
    exact ptc_upgradeToGloas upgraded
  case hegota =>
    obtain ⟨_, -, rfl⟩ := ok
    exact absurd beforePq (Nat.lt_irrefl _)
  all_goals
    obtain ⟨_, -, rfl⟩ := ok
    exact fun gloas => absurd gloas (by dsimp only; decide)

/-- The upgrade to PQ starts the aggregation invariant. -/
private theorem AggCarried.upgradeToPq {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq}
    (ok : EthLib.Consensus.upgradeToPq config pre = .ok post) : AggCarried post := by
  obtain ⟨validators, payments, withdrawals, ptcWindow, window, -, -, -, -, initialized, rfl⟩ :=
    upgradeToPq_ok_iff.mp ok
  unfold initializeAggregationCommitteeWindow at initialized
  obtain ⟨_, -, initialized⟩ := bind_ok_iff.mp initialized
  obtain ⟨rooted, rootedOk, rfl⟩ := map_ok_iff.mp initialized
  rw [initializeCommitteeWindow_eq _ _ _ _ _ (computeAggregationCommittees config
    (upgradePqFields config pre validators payments withdrawals ptcWindow))
    (fun _ => rfl)] at rootedOk
  obtain ⟨entries, mapped, rfl⟩ := map_ok_iff.mp rootedOk
  intro pq p inside after e he c mem member seated
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat :=
    Nat.pos_of_ne_zero fun zero => by simp [zero] at inside
  have entry := vector_mapM_ok_getElem mapped p inside
  simp only [Vector.getElem_range, Nat.not_lt.mpr after, ↓reduceIte, bind_ok_iff] at entry
  obtain ⟨slot, slotOk, computed⟩ := entry
  obtain rfl := init_epoch positive after slotOk he
  exact active_of_computeAggregationCommittees computed c mem member seated

/-- At PQ, in the fork epoch, the payload invariant holds. -/
private theorem ptc_of_epoch {s : BeaconState preset fork} (pq : Fork.pq ≤ fork)
    (atFork : getCurrentEpoch s = config.PQ_FORK_EPOCH) : PtcCarried config s := by
  intro gloas p inside after e he member mem
  refine .inr ⟨pq, ?_⟩
  have q : p / preset.SLOTS_PER_EPOCH.toNat < preset.MIN_SEED_LOOKAHEAD.toNat + 2 :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact inside)
  rw [atFork] at he
  omega

/-- Upgrades that cross into PQ end in the PQ fork epoch, with the aggregation invariant. -/
private theorem crossing {forked after : ForkedBeaconState preset} (early : forked.fork < .pq)
    (late : Fork.pq ≤ after.fork) (ok : processUpgrades config checks forked = .ok after) :
    getCurrentEpoch after.state = config.PQ_FORK_EPOCH ∧ AggCarried after.state := by
  have ends := processUpgrades_induction_due (config := config) (checks := checks)
    (property := fun u => u.fork < .pq ∨
      (getCurrentEpoch u.state = config.PQ_FORK_EPOCH ∧ AggCarried u.state))
    (fun {pre post} due _ stepOk => by
      by_cases reached : Fork.pq ≤ post.val.fork
      · refine .inr ⟨(congrArg (computeEpochAtSlot preset)
          (upgradeFrame_upgradeNext stepOk).slot).trans
            (upgradeNext_epoch_of_pq due stepOk reached), ?_⟩
        obtain ⟨fork, state⟩ := pre
        cases fork <;>
          simp only [EthLib.Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
            throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at stepOk
        case hegota =>
          obtain ⟨_, upgraded, rfl⟩ := stepOk
          exact AggCarried.upgradeToPq upgraded
        all_goals
          obtain ⟨_, -, rfl⟩ := stepOk
          exact absurd reached (by dsimp only; decide)
      · exact .inl (Nat.lt_of_not_le reached))
    (.inl early) ok
  rcases ends with before | done
  · exact absurd late (Nat.not_le_of_lt before)
  · exact done

/-- Along a run from genesis, every state meets both invariants. -/
private theorem carried_of_run
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {g x : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (run : Run config checks g x) : PtcCarried config x.state ∧ AggCarried x.state := by
  induction run with
  | nil =>
    exact ⟨fun gloas => absurd (genesis.phase0 ▸ gloas) (by decide),
      fun pq => absurd (genesis.phase0 ▸ pq) (by decide)⟩
  | @snoc m y pre step ih =>
    cases step with
    | slot ok =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
      have adv : PtcCarried config advanced ∧ AggCarried advanced :=
        ⟨ih.1.advanceSlot covers advancedOk, ih.2.advanceSlot covers advancedOk⟩
      by_cases early : y.fork < .pq
      · -- Before PQ, the upgrades keep the payload invariant, and the other is empty.
        exact ⟨processUpgrades_induction_within (config := config) (checks := checks)
          (forked := ⟨m.fork, advanced⟩) (property := fun u => PtcCarried config u.state)
          (fun held stepOk later => held.upgradeNext stepOk later) adv.1 upgraded (.inl early),
          fun pq => absurd pq (Nat.not_le_of_lt early)⟩
      · have late : Fork.pq ≤ y.fork := Nat.le_of_not_lt early
        by_cases before : m.fork < .pq
        · -- The slot that crosses into PQ ends in the fork epoch.
          obtain ⟨atFork, agg⟩ := crossing (forked := ⟨m.fork, advanced⟩) before late upgraded
          exact ⟨ptc_of_epoch late atFork, agg⟩
        · -- From PQ there is no upgrade.
          have stays := processUpgrades_induction (config := config) (checks := checks)
            (forked := ⟨m.fork, advanced⟩)
            (property := fun u =>
              (PtcCarried config u.state ∧ AggCarried u.state) ∧ Fork.pq ≤ u.fork)
            (fun held stepOk => absurd (fork_lt_pq_of_upgradeNext stepOk) (Nat.not_lt_of_le held.2))
            ⟨adv, Nat.le_of_not_lt before⟩ upgraded
          exact stays.1
    | block engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact carried_processBlock covers ih blockRun.processedOk

/-! ## Reading a window -/

/-- A window position for a current or later slot lies in that position's epoch. -/
private theorem window_position {out : AccessorError} {s : BeaconState preset fork} {slot : Slot}
    {pos : UInt64} (ok : committeeWindowPosition out s slot = .ok pos)
    (current : getCurrentEpoch s ≤ computeEpochAtSlot preset slot)
    (inside : pos.toNat < (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat) :
    preset.SLOTS_PER_EPOCH.toNat ≤ pos.toNat ∧ (computeEpochAtSlot preset slot).toNat + 1 =
      (getCurrentEpoch s).toNat + pos.toNat / preset.SLOTS_PER_EPOCH.toNat := by
  have notBefore : ¬ computeEpochAtSlot preset slot < getCurrentEpoch s := UInt64.not_lt.mpr current
  simp only [committeeWindowPosition, notBefore, ↓reduceIte, bind_ok_iff, liftArith,
    mapError_ok_iff,
    addChecked_ok_iff] at ok
  obtain ⟨_, -, rest⟩ := ok
  split at rest
  · simp only [bind_ok_iff, mapError_ok_iff, addChecked_ok_iff, mulChecked_ok_iff] at rest
    obtain ⟨offset, ⟨plus, ⟨-, plusNat⟩, -, offsetNat⟩, -, posNat⟩ := rest
    have difference := UInt64.toNat_sub_of_le _ _ current
    have currentNat := UInt64.le_iff_toNat_le.mp current
    rw [difference, show (1 : UInt64).toNat = 1 from rfl] at plusNat
    rw [UInt64.toNat_mod] at posNat
    have positive : 0 < preset.SLOTS_PER_EPOCH.toNat :=
      Nat.pos_of_ne_zero fun zero => by simp [zero] at inside
    have rem := Nat.mod_lt slot.toNat positive
    rw [posNat, offsetNat, plusNat, Nat.add_comm _ (slot.toNat % _),
      Nat.add_mul_div_right _ _ positive, Nat.div_eq_of_lt rem]
    constructor
    · rw [Nat.succ_mul]; omega
    · omega
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at rest

/-- A payload committee read for a current or later slot comes from that slot's window position. -/
private theorem getPtc_position {s : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {slot : Slot} {committee : PayloadTimelinessCommittee preset fork}
    -- The payload committee lookup succeeds.
    (ok : getPtc config s gloas slot = .ok committee)
    -- The slot is in the current epoch or a later epoch.
    (current : getCurrentEpoch s ≤ computeEpochAtSlot preset slot) :
    -- Some window position holds that committee at the slot's epoch.
    ∃ (p : Nat)
      (inside : p < (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat),
      preset.SLOTS_PER_EPOCH.toNat ≤ p ∧
        (computeEpochAtSlot preset slot).toNat + 1 =
          (getCurrentEpoch s).toNat + p / preset.SLOTS_PER_EPOCH.toNat ∧
        committee = (s.ptcWindow gloas)[p]'inside := by
  simp only [getPtc, bind_ok_iff] at ok
  obtain ⟨pos, posOk, found⟩ := ok
  by_cases forkLe : config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset slot
  swap
  · simp [ptcWindowPosition, forkLe, throw, throwThe, MonadExceptOf.throw, bind,
      Except.bind] at posOk
  rw [ptcWindowPosition_eq forkLe] at posOk
  generalize hc : (s.ptcWindow gloas).elements[pos.toNat]? = c at found
  rcases c with _ | c
  · simp [throw, throwThe, MonadExceptOf.throw] at found
  · simp only [pure, Except.pure, Except.ok.injEq] at found
    subst found
    obtain ⟨inside, rfl⟩ := Vector.getElem?_eq_some_iff.mp hc
    obtain ⟨after, he⟩ := window_position posOk current inside
    exact ⟨pos.toNat, inside, after, he, rfl⟩

/-- An aggregation committee read for a current or later slot comes from the window. -/
private theorem getAggregationCommittee_position {s : BeaconState preset fork} {pq : .pq ≤ fork}
    {slot : Slot} {index : CommitteeIndex} {aggregators : AggregationCommittee}
    -- The aggregation committee lookup succeeds.
    (ok : getAggregationCommittee s pq slot index = .ok aggregators)
    -- The slot is in the current epoch or a later epoch.
    (current : getCurrentEpoch s ≤ computeEpochAtSlot preset slot) :
    -- Some window position holds that aggregation committee at the slot's epoch.
    ∃ (p : Nat)
      (inside : p < (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat),
      preset.SLOTS_PER_EPOCH.toNat ≤ p ∧
        (computeEpochAtSlot preset slot).toNat + 1 =
          (getCurrentEpoch s).toNat + p / preset.SLOTS_PER_EPOCH.toNat ∧
        aggregators ∈ ((s.aggregationCommitteeWindow pq)[p]'inside).data := by
  simp only [getAggregationCommittee, windowAggregationCommittee, bind_ok_iff] at ok
  obtain ⟨pos, posOk, found⟩ := ok
  generalize hc : (s.aggregationCommitteeWindow pq)[pos.toNat]? = c at found
  rcases c with _ | c
  · simp [throw, throwThe, MonadExceptOf.throw] at found
  · obtain ⟨inside, rfl⟩ := Vector.getElem?_eq_some_iff.mp hc
    obtain ⟨after, he⟩ := window_position posOk current inside
    refine ⟨pos.toNat, inside, after, he, ?_⟩
    simp only [aggregationCommitteeAt] at found
    generalize ha : (s.aggregationCommitteeWindow pq)[pos.toNat].data[index.toNat]? = a at found
    rcases a with _ | a
    · cases found
    · cases found
      exact Array.mem_of_getElem? ha

/-- At the PQ upgrade, an unregistered validator keeps its carried seat and becomes inactive. -/
private theorem carried_seat {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    -- The upgrade to PQ succeeds.
    (ok : upgradeToPq config pre = .ok post)
    -- The window position is within bounds.
    {p : Nat} (inside : p < (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat)
    -- The seat index survives the cut to the PQ committee size.
    {seat : Nat} (seated : seat < (ptcSize preset .pq).toNat)
    -- The validator holds that seat before the upgrade.
    {v : ValidatorIndex} (held : ((pre.ptcWindow (by decide))[p]'inside)[seat]? = some v)
    -- No PQ registration names that validator.
    (unnamed : ∀ registration ∈ getValidatorPqRegistrations pre, registration.validatorIndex ≠ v) :
    -- The validator still holds that seat after the upgrade,
    ((post.ptcWindow (by decide))[p]'inside)[seat]? = some v ∧
      -- and is inactive from the upgrade epoch on.
      ∀ epoch : Epoch, getCurrentEpoch pre ≤ epoch → isActiveAt post epoch v.toNat = false := by
  have cutOk := upgradeToPq_ptcWindow ok
  obtain ⟨within, same⟩ := getElem_cutPtcWindow cutOk inside seated
  obtain ⟨_, hv⟩ := Vector.getElem?_eq_some_iff.mp held
  subst hv
  refine ⟨Vector.getElem?_eq_some_iff.mpr ⟨seated, same⟩, fun e later => ?_⟩
  rw [upgradeToPq_isActiveAt ok]
  have notBefore : decide (e < getCurrentEpoch pre) = false :=
    decide_eq_false (UInt64.not_lt.mpr later)
  have none : (getValidatorPqRegistrations pre).any
      (·.validatorIndex == (((pre.ptcWindow (by decide))[p]'inside)[seat]'within).toNat.toUInt64) =
        false := by
    rw [Array.any_eq_false']
    intro registration member eq
    exact unnamed registration member (by simpa using eq)
  rw [notBefore, none]
  simp

/-- Payload committee members from Gloas are active, except in PQ-carried epochs. -/
theorem Run.getPtc_isActiveAt_or_pq_carried {g x : ForkedBeaconState preset}
    -- The preset lookahead range covers the carried window.
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The run starts at a genesis state.
    (genesis : Genesis config checks g)
    -- The state is reached by a consensus run from that genesis state.
    (run : Run config checks g x)
    -- The reached state is at Gloas or a later fork.
    (gloas : Fork.glamsterdam ≤ x.fork)
    -- The queried slot is in the current epoch or a later epoch.
    {slot : Slot} (current : getCurrentEpoch x.state ≤ computeEpochAtSlot preset slot)
    {committee : PayloadTimelinessCommittee preset x.fork}
    -- The payload timeliness committee is read from the state window.
    (ok : getPtc config x.state gloas slot = .ok committee)
    -- The validator holds a seat in the returned committee.
    {member : ValidatorIndex} (mem : member ∈ committee.toList) :
    -- The validator is active in the slot's epoch,
    isActiveAt x.state (computeEpochAtSlot preset slot) member.toNat = true ∨
      -- or the state is from PQ and the slot's epoch is within the carried upgrade window.
      (Fork.pq ≤ x.fork ∧ (computeEpochAtSlot preset slot).toNat ≤
        config.PQ_FORK_EPOCH.toNat + preset.MIN_SEED_LOOKAHEAD.toNat) := by
  obtain ⟨p, inside, after, he, rfl⟩ := getPtc_position ok current
  exact (carried_of_run covers genesis run).1 gloas p inside after _ he member mem

/-- Past the PQ carried lookahead window, every payload timeliness committee member is active. -/
theorem Run.getPtc_isActiveAt_of_pq_lookahead_lt {g x : ForkedBeaconState preset}
    -- The preset lookahead range covers the carried window.
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The run starts at a genesis state.
    (genesis : Genesis config checks g)
    -- The state is reached by a consensus run from that genesis state.
    (run : Run config checks g x)
    -- The state's current epoch is strictly past the PQ carried lookahead window.
    (past : config.PQ_FORK_EPOCH.toNat + preset.MIN_SEED_LOOKAHEAD.toNat <
      (getCurrentEpoch x.state).toNat)
    -- The reached state is at Gloas or a later fork.
    (gloas : Fork.glamsterdam ≤ x.fork)
    -- The queried slot is in the current epoch or a later epoch.
    {slot : Slot} (current : getCurrentEpoch x.state ≤ computeEpochAtSlot preset slot)
    {committee : PayloadTimelinessCommittee preset x.fork}
    -- The payload timeliness committee is read from the state window.
    (ok : getPtc config x.state gloas slot = .ok committee)
    -- The validator holds a seat in the returned committee.
    {member : ValidatorIndex} (mem : member ∈ committee.toList) :
    -- The validator is active in the slot's epoch.
    isActiveAt x.state (computeEpochAtSlot preset slot) member.toNat = true := by
  rcases Run.getPtc_isActiveAt_or_pq_carried covers genesis run gloas current ok mem with
    active | ⟨-, stale⟩
  · exact active
  · have := UInt64.le_iff_toNat_le.mp current
    omega

/-- From PQ on, every member of an aggregation committee for a current or later slot is active. -/
theorem Run.getAggregationCommittee_isActiveAt {g x : ForkedBeaconState preset}
    -- The preset lookahead range covers the carried window.
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The run starts at a genesis state.
    (genesis : Genesis config checks g)
    -- The state is reached by a consensus run from that genesis state.
    (run : Run config checks g x)
    -- The reached state is at PQ or a later fork.
    (pq : Fork.pq ≤ x.fork)
    -- The queried slot is in the current epoch or a later epoch.
    {slot : Slot} (current : getCurrentEpoch x.state ≤ computeEpochAtSlot preset slot)
    {index : CommitteeIndex} {aggregators : AggregationCommittee}
    -- The aggregation committee is read from the state window.
    (ok : getAggregationCommittee x.state pq slot index = .ok aggregators)
    -- The validator holds a seat in the returned committee.
    {member : ValidatorIndex} (mem : member ∈ aggregators.data) :
    -- The validator is active in the slot's epoch.
    isActiveAt x.state (computeEpochAtSlot preset slot) member.toNat = true := by
  obtain ⟨p, inside, after, he, held⟩ := getAggregationCommittee_position ok current
  exact (carried_of_run covers genesis run).2 pq p inside after _ he aggregators held member mem

/-- At the PQ upgrade, an unregistered validator keeps its carried seat and becomes inactive. -/
theorem upgradeToPq_ptcWindow_carried_inactive {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq}
    -- The state upgrades from Hegota to PQ.
    (ok : upgradeToPq config pre = .ok post)
    -- The window slot index is within the payload timeliness committee window.
    {p : Nat} (inside : p < (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat)
    -- The seat index survives the cut to the PQ committee size.
    {seat : Nat} (seated : seat < (ptcSize preset .pq).toNat)
    -- The validator holds that seat before the upgrade.
    {v : ValidatorIndex} (held : ((pre.ptcWindow (by decide))[p]'inside)[seat]? = some v)
    -- No PQ registration names that validator.
    (unnamed : ∀ registration ∈ getValidatorPqRegistrations pre, registration.validatorIndex ≠ v) :
    -- The validator still holds that seat after the upgrade,
    ((post.ptcWindow (by decide))[p]'inside)[seat]? = some v ∧
      -- and is inactive in every epoch from the upgrade epoch on.
      ∀ epoch : Epoch, getCurrentEpoch pre ≤ epoch → isActiveAt post epoch v.toNat = false :=
  carried_seat ok inside seated held unnamed

end EthLib.Consensus
