module

public import EthLib.Consensus.Proofs.Transition.PqRegistrationsLive
public import EthLib.Consensus.Proofs.Transition.Trace

import EthLib.Consensus.Proofs.Transition.BlockStep
import EthLib.Consensus.Proofs.Transition.BuilderPayments
import EthLib.Consensus.Proofs.Transition.EpochDecomposition
import EthLib.Consensus.Proofs.Transition.EpochJustification
import EthLib.Consensus.Proofs.Transition.EpochRewards
import EthLib.Consensus.Proofs.Transition.EpochUpdates
import EthLib.Consensus.Proofs.Transition.Requests

/-!
# Proofs: along a run, each PQ registration names an owner that has not started to exit

The epoch transition, each block and each upgrade keep the property of the registrations.

A genesis state is at Phase 0, before Heze, so it has no registration.

So each state that a run reaches from genesis has the property.

The step for a block assumes at least two slots in an epoch, as in mainnet and minimal.

A builder deposit of the block then runs at an epoch below the far future.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}

/-! ## Steps that keep the registry, the builders and the registrations -/

/-- One state passes the property on to another. -/
private def Passes (s t : BeaconState preset fork) : Prop :=
  PqRegistrationsLive s → PqRegistrationsLive t

private theorem Passes.refl (s : BeaconState preset fork) : Passes s s := id

private theorem Passes.trans {s t u : BeaconState preset fork} (one : Passes s t)
    (two : Passes t u) : Passes s u :=
  fun live => two (one live)

/-- Outside Heze every step passes the property on. -/
private theorem Passes.of_not_heze {s t : BeaconState preset fork}
    (outside : ¬(.hegota ≤ fork ∧ fork < .pq)) : Passes s t :=
  fun _ => PqRegistrationsLive.of_not_heze outside

/-- A step that keeps the registry, the builders and the registrations keeps the property. -/
private theorem live_of_same (live : PqRegistrationsLive state)
    (validators : after.validators = state.validators := by rfl)
    (builders : after.builders = state.builders := by rfl)
    (validatorRegistrations : after.validatorPqRegistrations = state.validatorPqRegistrations :=
      by rfl)
    (builderRegistrations : after.builderPqRegistrations = state.builderPqRegistrations :=
      by rfl) :
    PqRegistrationsLive after :=
  live.of_kept validatorRegistrations builderRegistrations builders
    fun _ v found far => ⟨v, by rw [validators]; exact found, far⟩

private theorem passes_setBalance {index : ValidatorIndex} {balance : Gwei}
    (set : state.setBalance index balance = .ok after) : Passes state after := by
  obtain ⟨_, rfl⟩ := setBalance_ok set
  exact fun live => live_of_same live

private theorem passes_increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) : Passes state after :=
  let ⟨_, set⟩ := increaseBalance_ok computed
  passes_setBalance set

private theorem passes_decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state index delta = .ok after) : Passes state after :=
  let ⟨_, set⟩ := decreaseBalance_ok computed
  passes_setBalance set

/-! ## The epoch transition -/

private theorem passes_updateRegistryEntryElectra {activationEpoch : Epoch} {index : Nat}
    (computed : updateRegistryEntryElectra config activationEpoch state index = .ok after) :
    Passes state after := by
  intro live
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, found, computed⟩ := computed
  have read := getValidatorAt_eq_ok_iff.mp found
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, set⟩ := computed
    exact pqRegistrationsLive_setValidatorAt live read (by rfl) set
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, exited⟩ := computed
    exact pqRegistrationsLive_initiateValidatorExit live exited
  split at computed
  · rw [liftAccessor_ok] at computed
    exact pqRegistrationsLive_setValidatorAt live read (by rfl) computed
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ live

private theorem passes_processRegistryUpdates
    (computed : processRegistryUpdates config state = .ok after) : Passes state after := by
  by_cases electra : .pectra ≤ fork
  · exact processRegistryUpdates_invariant_of_electra electra (Passes state)
      (fun _ _ _ _ _ before ok => before.trans (passes_updateRegistryEntryElectra ok))
      (Passes.refl state) computed
  · exact Passes.of_not_heze fun heze => electra (Nat.le_trans (by decide) heze.1)

private theorem passes_processEffectiveBalanceUpdates
    (computed : processEffectiveBalanceUpdates state = .ok after) : Passes state after :=
  processEffectiveBalanceUpdates_induction (Passes state)
    (fun _ _ _ before ok => before.trans fun live => by
      simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨validator, found, _, _, _, _, set⟩ := ok
      exact pqRegistrationsLive_setValidatorAt (set := set) live
        (getValidatorAt_eq_ok_iff.mp found) (by rfl))
    (Passes.refl state) computed

private theorem passes_addValidatorToRegistry {pubkey : Cryptography.Bls.BLSPubkey}
    {withdrawalCredentials : Bytes32}
    {amount : Gwei} {extras : DepositExtras}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount extras =
      .ok after) :
    Passes state after := by
  intro live
  -- The new validator goes at the end, so each old one stays at its position.
  have pushed := addValidatorToRegistry_validators_eq_push computed
  have kept : ∀ (position : Nat) (validator : Validator),
      state.validators.data[position]? = some validator →
        validator.exitEpoch = FAR_FUTURE_EPOCH →
        ∃ later, after.validators.data[position]? = some later ∧
          later.exitEpoch = FAR_FUTURE_EPOCH := by
    intro position validator found far
    obtain ⟨inside, rfl⟩ := Array.getElem?_eq_some_iff.mp found
    exact ⟨_, by rw [pushed, Array.getElem?_push_lt inside], far⟩
  obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok computed
  exact live.of_kept rfl rfl rfl kept

private theorem passes_applyPendingDeposit {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    Passes state after := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨-, added⟩
  · exact Passes.refl _
  · exact passes_increaseBalance raised
  · exact passes_addValidatorToRegistry added

/-- Outside three epoch stages, both registries and both registration lists stay unchanged. -/
theorem EpochStage.Edge.registration_fields {stage : EpochStage} {s t : BeaconState preset fork}
    -- An epoch stage takes the state from s to t.
    (edge : EpochStage.Edge config checks stage s t)
    -- It updates neither the registry nor effective balances, and processes no pending deposits.
    (other : stage ≠ .registry ∧ stage ≠ .pendingDeposits ∧ stage ≠ .effectiveBalances) :
    -- The registries of validators and builders stay unchanged.
    t.validators = s.validators ∧ t.builders = s.builders ∧
    -- So do both lists of PQ registrations.
    t.validatorPqRegistrations = s.validatorPqRegistrations ∧
    t.builderPqRegistrations = s.builderPqRegistrations := by
  cases stage <;> simp only [EpochStage.Edge] at edge
  case justification =>
    rw [processJustificationAndFinalization_eq edge]
    exact ⟨rfl, rfl, rfl, rfl⟩
  case inactivity =>
    split at edge
    · rw [processInactivityUpdates_frame edge]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · exact edge ▸ ⟨rfl, rfl, rfl, rfl⟩
  case rewards =>
    rw [processRewardsAndPenalties_frame edge]
    exact ⟨rfl, rfl, rfl, rfl⟩
  case slashings =>
    rw [processSlashings_frame edge]
    exact ⟨rfl, rfl, rfl, rfl⟩
  case eth1Reset =>
    split at edge
    · rw [processEth1DataReset_frame edge]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · exact edge ▸ ⟨rfl, rfl, rfl, rfl⟩
  case payments =>
    split at edge
    · rw [processBuilderPendingPayments_eq edge]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · exact edge ▸ ⟨rfl, rfl, rfl, rfl⟩
  case slashingsReset =>
    obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge
    exact ⟨rfl, rfl, rfl, rfl⟩
  case randaoReset =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge
    exact ⟨rfl, rfl, rfl, rfl⟩
  case history =>
    split at edge
    · unfold processHistoricalSummariesUpdate at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals exact ⟨rfl, rfl, rfl, rfl⟩
    · unfold processHistoricalRootsUpdate at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals exact ⟨rfl, rfl, rfl, rfl⟩
  case participation =>
    split at edge
    · subst edge
      exact ⟨rfl, rfl, rfl, rfl⟩
    · rename_i early
      obtain ⟨u, computed, _, _, restored⟩ :=
        processParticipationRecordUpdates_eq (state := s) (Nat.lt_of_not_le early)
      obtain rfl := Except.ok.inj (computed.symm.trans edge)
      exact ⟨congrArg (·.validators) restored, congrArg (·.builders) restored,
        congrArg (·.validatorPqRegistrations) restored,
        congrArg (·.builderPqRegistrations) restored⟩
  case syncCommittees =>
    split at edge
    · unfold processSyncCommitteeUpdates at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals exact ⟨rfl, rfl, rfl, rfl⟩
    · exact edge ▸ ⟨rfl, rfl, rfl, rfl⟩
  case proposerLookahead =>
    split at edge
    · simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      exact ⟨rfl, rfl, rfl, rfl⟩
    · exact edge ▸ ⟨rfl, rfl, rfl, rfl⟩
  case ptcWindow =>
    split at edge
    · simp only [processPtcWindow, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      exact ⟨rfl, rfl, rfl, rfl⟩
    · exact edge ▸ ⟨rfl, rfl, rfl, rfl⟩
  case aggregationWindow =>
    split at edge
    · simp only [processAggregationCommitteeWindow, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at edge
      obtain ⟨_, _, rfl⟩ := edge
      exact ⟨rfl, rfl, rfl, rfl⟩
    · exact edge ▸ ⟨rfl, rfl, rfl, rfl⟩
  case pendingConsolidations =>
    split at edge
    · obtain ⟨-, _, _, _, passed, -, rfl⟩ := processPendingConsolidations_eq edge
      -- A transfer changes only the two balances.
      let fields := fun u : BeaconState preset fork =>
        (u.validators, u.builders, u.validatorPqRegistrations, u.builderPqRegistrations)
      have moved := (passPendingConsolidations_of (fun a b => fields b = fields a)
        (fun _ => rfl) (fun one two => two.trans one) (fun _ => True)
        (fun _ _ _ lowered raised => by
          obtain ⟨_, one⟩ := decreaseBalance_ok lowered
          obtain ⟨_, two⟩ := increaseBalance_ok raised
          obtain ⟨_, rfl⟩ := setBalance_ok two
          obtain ⟨_, rfl⟩ := setBalance_ok one
          rfl) (fun _ _ => trivial) passed).2
      simp only [fields, Prod.mk.injEq] at moved
      exact moved
    · exact edge ▸ ⟨rfl, rfl, rfl, rfl⟩
  all_goals simp at other

/-- Each stage of an epoch passes the property on. -/
private theorem passes_edge {stage : EpochStage} {s t : BeaconState preset fork}
    (edge : EpochStage.Edge config checks stage s t) : Passes s t := by
  cases stage
  case registry => exact passes_processRegistryUpdates edge
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact processPendingDeposits_of Passes Passes.refl (fun one two => one.trans two)
        passes_applyPendingDeposit (fun _ _ _ live => live_of_same live) edge
    · exact edge ▸ Passes.refl _
  case effectiveBalances => exact passes_processEffectiveBalanceUpdates edge
  all_goals
    obtain ⟨vs, bs, vr, br⟩ := edge.registration_fields ⟨nofun, nofun, nofun⟩
    exact fun live => live_of_same live vs bs vr br

/-! ## Blocks -/

/-- A fork before Heze is outside Heze. -/
private theorem not_heze_of_lt {first : Fork} (early : fork < first) (bound : first ≤ .hegota) :
    ¬(.hegota ≤ fork ∧ fork < .pq) :=
  fun heze => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt heze.1 early) bound)

/-- A fork from PQ is outside Heze. -/
private theorem not_heze_of_pq (pq : .pq ≤ fork) : ¬(.hegota ≤ fork ∧ fork < .pq) :=
  fun heze => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt pq heze.2)

private theorem live_setEpochParticipation {current : Bool}
    {participation : EpochParticipation preset fork} (live : PqRegistrationsLive state) :
    PqRegistrationsLive (setEpochParticipation state current participation) := by
  unfold setEpochParticipation
  split <;> exact live_of_same live

private theorem passes_processAttestation {parentSlot : Slot}
    {attestation : Attestation preset fork}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    Passes state after := by
  by_cases gloas : .glamsterdam ≤ fork
  · have altair : .altair ≤ fork := Nat.le_trans (by decide) gloas
    rw [processAttestation_of_altair altair] at computed
    obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
    intro live
    -- The attestation sets flags, rewards its proposer, then weighs the payment of a builder.
    have raised := passes_increaseBalance run.raisedOk (live_setEpochParticipation live)
    rw [run.result_writes]
    exact live_of_same raised
  · exact Passes.of_not_heze (not_heze_of_lt (Nat.lt_of_not_le gloas) (by decide))

/-- The operations of a block pass the property on. -/
private theorem passesOperationLaws : BlockOperationLaws config checks (@Passes preset fork) where
  refl := Passes.refl
  trans := Passes.trans
  proposerSlashing ok live :=
    pqRegistrationsLive_slashValidator live (slashValidator_of_processProposerSlashing ok)
  attesterSlashing ok :=
    foldlM_slashIfSlashable_rel Passes Passes.refl Passes.trans
      (fun _ _ slashed live => pqRegistrationsLive_slashValidator live slashed)
      (foldlM_slashIfSlashable_of_processAttesterSlashing ok)
  attestation ok := passes_processAttestation ok
  deposit := @fun _ _ before _ _ => Passes.of_not_heze (not_heze_of_lt before (by decide))
  initiateValidatorExit ok live := pqRegistrationsLive_initiateValidatorExit live ok
  -- A change of credentials keeps the exit epoch.
  setValidatorAt found set _ shape live := by
    subst shape
    exact pqRegistrationsLive_setValidatorAt live (getValidatorAt_eq_ok_iff.mp found) (by rfl) set
  executionRequests := @fun _ _ _ electra _ =>
    Passes.of_not_heze (not_heze_of_lt electra.2 (by decide))

private theorem passes_processSyncAggregate {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset}
    (computed : processSyncAggregate config checks state altair aggregate = .ok after) :
    Passes state after := by
  obtain ⟨run, rfl⟩ := processSyncAggregate_ok computed
  have folded := run.nextOk
  rw [← Array.foldlM_toList] at folded
  refine foldlM_ok_rel Passes Passes.refl (fun one two => one.trans two)
    (fun _ member _ ok => ?_) folded
  cases signed : member.2
  · exact passes_decreaseBalance ((applySyncReward_ok_iff_of_unsigned signed).mp ok)
  · obtain ⟨step, rfl⟩ := applySyncReward_ok_of_signed signed ok
    exact (passes_increaseBalance step.raisedOk).trans (passes_increaseBalance step.paidOk)

private theorem passes_processWithdrawals {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals state capella payload = .ok after) : Passes state after :=
  processWithdrawals_of Passes (Passes.refl _) (fun _ applied =>
    applyExpectedWithdrawals_of_setters Passes Passes.refl (fun one two => one.trans two)
      (fun ok live => pqRegistrationsLive_applyWithdrawal live ok)
      (fun _ _ live => live_of_same live) (fun _ _ live => live_of_same live)
      (fun _ _ live => live_of_same live) (fun _ _ live => live_of_same live)
      (fun _ _ live => live_of_same live) (fun _ _ live => live_of_same live) applied) computed

private theorem passes_processDepositRequest {electra : .pectra ≤ fork} {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) : Passes state after := by
  obtain ⟨-, -, -, _, _, rfl⟩ := processDepositRequest_ok computed
  exact fun live => live_of_same live

private theorem passes_requestPartialWithdrawal {electra : .pectra ≤ fork}
    {index : ValidatorIndex}
    {validator : Validator} {amount owed : Gwei}
    (computed : requestPartialWithdrawal config state electra index validator amount owed =
      .ok after) :
    Passes state after := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure]
    at computed
  obtain ⟨_, _, _, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at computed
    obtain ⟨_, churned, _, _, _, _, rfl⟩ := computed
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
    exact fun live => live_of_same live
  · cases computed
    exact Passes.refl _

private theorem passes_processWithdrawalRequest {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    Passes state after := by
  rcases withdrawalRequest_cases computed with
    rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · exact Passes.refl _
  · exact fun live => pqRegistrationsLive_initiateValidatorExit live exited
  · exact passes_requestPartialWithdrawal withdrawn

private theorem passes_processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after) :
    Passes state after := by
  rcases consolidationRequest_cases computed with
    rfl | ⟨_, _, _, switched⟩ | ⟨_, _, _, _, _, queued⟩
  · exact Passes.refl _
  · -- The switch writes the credentials, then may queue the excess balance as a deposit.
    obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switched
    intro live
    have set := run.switchedOk
    rw [setValidator_eq_setValidatorAt] at set
    have written := pqRegistrationsLive_setValidatorAt live
      (getValidator_eq_ok_iff.mp run.validatorOk) (by rfl) set
    obtain ⟨_, queued⟩ := queueExcessActiveBalance_writes run.queuedOk
    rw [SwitchToCompoundingValidatorRun.result, queued]
    exact live_of_same written
  · exact fun live => pqRegistrationsLive_queueConsolidation live queued

/-- The payload of the parent passes the property on.

A builder deposit needs the current epoch below the far future, which two slots in an epoch give.
-/
private theorem passes_processParentExecutionPayload (slots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    Passes state after := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, _, _, exited, validatorRegistrations, builderRegistrations, _, _, settledOk,
      depositsOk, withdrawalsOk, consolidationsOk, buildersOk, exitsOk, registeredOk, requestedOk,
      -, rfl⟩
  · exact Passes.refl _
  intro live
  have trans : ∀ {s t u : BeaconState preset fork}, Passes s t → Passes t u → Passes s u :=
    fun one two => one.trans two
  have paid : PqRegistrationsLive settled := by
    rw [settleParentPayment_eq settledOk]
    exact live_of_same live
  have deposited := foldlM_ok_rel Passes Passes.refl trans
    (fun _ _ _ ok => passes_processDepositRequest ok) depositsOk paid
  have withdrawn := foldlM_ok_rel Passes Passes.refl trans
    (fun _ _ _ ok => passes_processWithdrawalRequest ok) withdrawalsOk deposited
  have consolidated := foldlM_ok_rel Passes Passes.refl trans
    (fun _ _ _ ok => passes_processConsolidationRequest ok) consolidationsOk withdrawn
  have builders := foldlM_ok_rel Passes Passes.refl trans
    (fun _ _ _ ok live => pqRegistrationsLive_processBuilderDepositRequest live
      (getCurrentEpoch_ne_farFuture slots _) ok) buildersOk consolidated
  have builderExits := foldlM_ok_rel Passes Passes.refl trans
    (fun _ _ _ ok live => pqRegistrationsLive_processBuilderExitRequest live ok) exitsOk builders
  have registered := pqRegistrationsLive_processParentPqRegistrations builderExits registeredOk
  -- The voluntary exits run only from PQ.
  have recorded := processParentVoluntaryExits_rel Passes Passes.refl trans
    (@fun _ _ pq _ _ => Passes.of_not_heze (not_heze_of_pq pq)) requestedOk
    (live_of_same registered)
  exact live_of_same recorded

/-- The steps of a block before its operations pass the property on. -/
private theorem passes_operationsInput (slots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {input : BeaconState preset fork}
    (started : OperationsInput config checks engine state block input) : Passes state input :=
  started.step_of Passes Passes.refl (fun one two => one.trans two)
    (fun _ ok => passes_processParentExecutionPayload slots ok)
    (fun ok => by
      obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok
      exact fun live => live_of_same live)
    (fun _ ok => processBlockExecution_of_writes Passes (Passes.refl _)
      (fun one two => one.trans two) (fun ok => passes_processWithdrawals ok)
      (fun _ _ live => live_of_same live) ok)
    (fun ok => by
      obtain ⟨_, rfl⟩ := processRandao_eq ok
      exact fun live => live_of_same live)
    (fun before _ => Passes.of_not_heze (not_heze_of_lt before (by decide)))

/-! ## Slots and upgrades -/

/-- An upgrade keeps the property: only the upgrade to Heze lands in Heze. -/
private theorem live_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) : PqRegistrationsLive post.val.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at computed
  all_goals first
    | (subst computed; exact PqRegistrationsLive.of_not_heze (by dsimp only; decide))
    | (obtain ⟨_, upgraded, rfl⟩ := computed
       first
        | exact pqRegistrationsLive_upgradeToHeze upgraded
        | exact PqRegistrationsLive.of_not_heze (by dsimp only; decide))

/-- The epoch transition keeps the property. -/
theorem pqRegistrationsLive_processEpoch
    (live : PqRegistrationsLive state) (computed : processEpoch config checks state = .ok after) :
    PqRegistrationsLive after := by
  exact (processEpoch_trace computed).transport Passes Passes.refl (fun one two => one.trans two)
    (fun _ _ _ _ ok => passes_edge (EpochStage.action_cases.mp ok)) live

/-- A slot, with its epoch transition when one is due, keeps the property. -/
theorem pqRegistrationsLive_advanceSlot
    (live : PqRegistrationsLive state) (computed : advanceSlot config checks state = .ok after) :
    PqRegistrationsLive after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have cached : PqRegistrationsLive run.cached := by
    rw [cachedEq]
    exact live_of_same live
  have epoched : PqRegistrationsLive run.epoched := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
    · exact pqRegistrationsLive_processEpoch cached epochedOk
    · rw [same]
      exact cached
  rw [AdvanceSlotRun.result]
  exact live_of_same epoched

/-- A block keeps the property.

This assumes at least two slots in an epoch, as in the mainnet and minimal presets. -/
theorem pqRegistrationsLive_processBlock (slots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {block : BeaconBlock preset fork} (live : PqRegistrationsLive state)
    (computed : processBlock config checks engine state block = .ok after) :
    PqRegistrationsLive after :=
  passesOperationLaws.processBlock (passes_operationsInput slots)
    (fun ok => passes_processSyncAggregate ok) computed live

/-- A slot followed by the upgrades due at it keeps the property. -/
theorem pqRegistrationsLive_advanceSlotAcross
    {forked next : ForkedBeaconState preset} (live : PqRegistrationsLive forked.state)
    (computed : advanceSlotAcross config checks forked = .ok next) :
    PqRegistrationsLive next.state := by
  obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp computed
  exact processUpgrades_induction (property := fun z => PqRegistrationsLive z.state)
    (fun _ more => live_upgradeNext more)
    (show PqRegistrationsLive advanced from pqRegistrationsLive_advanceSlot live slotOk)
    upgrades

/-- A run of slots keeps the property. -/
private theorem live_processSlots {slot : Slot} (live : PqRegistrationsLive state)
    (computed : processSlots config checks state slot = .ok after) :
    PqRegistrationsLive after := by
  simp only [processSlots, bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨-, -, advanced⟩ := computed
  generalize slot.toNat - state.slot.toNat = count at advanced
  induction count generalizing state with
  | zero =>
    simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at advanced
    exact advanced ▸ live
  | succ count step =>
    simp only [advanceSlots, bind_ok_iff] at advanced
    obtain ⟨next, nextOk, rest⟩ := advanced
    exact step (pqRegistrationsLive_advanceSlot live nextOk) rest

/-- A signed block, from the slot that precedes it, keeps the property.

This assumes at least two slots in an epoch, as in the mainnet and minimal presets. -/
theorem pqRegistrationsLive_stateTransition (slots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    (live : PqRegistrationsLive state)
    (computed : stateTransition config checks engine state signed validateResult = .ok after) :
    PqRegistrationsLive after := by
  obtain ⟨run, rfl⟩ := stateTransition_steps computed
  have advanced := live_processSlots live run.advancedOk
  exact pqRegistrationsLive_processBlock slots advanced run.block.processedOk

/-- The last state of a run keeps the property of the first.

This assumes at least two slots in an epoch, as in the mainnet and minimal presets. -/
theorem Run.pqRegistrationsLive (slots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {first last : ForkedBeaconState preset} (live : PqRegistrationsLive first.state)
    (run : Run config checks first last) : PqRegistrationsLive last.state := by
  induction run with
  | nil => exact live
  | snoc _ step held =>
    cases step with
    | slot ok => exact pqRegistrationsLive_advanceSlotAcross held ok
    | block _ _ _ ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact pqRegistrationsLive_processBlock slots held blockRun.processedOk

/-- Each state reached from genesis has the property.

This assumes at least two slots in an epoch, as in the mainnet and minimal presets. -/
theorem reachable_pqRegistrationsLive (slots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g x : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (run : Run config checks g x) : PqRegistrationsLive x.state := by
  -- A genesis state is at Phase 0, before Heze.
  have outside : ¬(.hegota ≤ g.fork ∧ g.fork < .pq) := by
    rw [genesis.phase0]
    decide
  exact run.pqRegistrationsLive slots (PqRegistrationsLive.of_not_heze outside)

end EthLib.Consensus
