module

public import EthLib.Consensus.Proofs.HonestVrf
public import EthLib.Consensus.Proofs.Transition.Chain
public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.Committees

/-!
# Proofs: validator keys and VRF roots fixed along PQ chains

No chain step outside the PQ upgrade rewrites a validator's public key, leanXMSS key, or VRF root.

From PQ, every accepted RANDAO reveal opens the VRF root held at the start of the run.
-/

@[expose] public section

namespace EthLib.Consensus

open Base
open Serialization.Ssz (RootedForkList)
open Cryptography.Bls (BLSPubkey BLSSignature)

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}

/-- One validator and a later record of it, with the same three keys. -/
private structure Same (old later : Validator) : Prop where
  pubkey : later.pubkey = old.pubkey
  xmssPubkey : later.xmssPubkey = old.xmssPubkey
  vrfRoot : later.vrfRoot = old.vrfRoot

/-- A validator has the keys and VRF root it has. -/
private theorem Same.refl (validator : Validator) : Same validator validator := ⟨rfl, rfl, rfl⟩

/-- Keeping keys and VRF root composes. -/
private theorem Same.trans {first second third : Validator} (one : Same first second)
    (two : Same second third) : Same first third :=
  ⟨two.pubkey.trans one.pubkey, two.xmssPubkey.trans one.xmssPubkey,
    two.vrfRoot.trans one.vrfRoot⟩

/-- The registry of a later state, which may be of a later fork.

Each validator is still at its index, with the same three keys. -/
private structure Kept {fork' : Fork} (state : BeaconState preset fork)
    (after : BeaconState preset fork') : Prop where
  validators : ∀ (index : Nat) (validator : Validator),
    state.validators.data[index]? = some validator →
      ∃ later, after.validators.data[index]? = some later ∧ Same validator later

namespace Kept

/-- A state keeps its own validators. -/
private theorem refl (state : BeaconState preset fork) : Kept state state :=
  ⟨fun _ validator found => ⟨validator, found, .refl validator⟩⟩

/-- Keeping validators composes along a chain of states, across forks. -/
private theorem trans {fork' fork'' : Fork} {first : BeaconState preset fork}
    {second : BeaconState preset fork'} {third : BeaconState preset fork''}
    (one : Kept first second) (two : Kept second third) : Kept first third where
  validators index validator found := by
    obtain ⟨middle, middleFound, step⟩ := one.validators index validator found
    obtain ⟨later, laterFound, next⟩ := two.validators index middle middleFound
    exact ⟨later, laterFound, step.trans next⟩

/-- A step that keeps the array of validators keeps each of them. -/
private theorem of_data {fork' : Fork} {after : BeaconState preset fork'}
    (same : after.validators.data = state.validators.data) : Kept state after :=
  ⟨fun _ validator found => ⟨validator, by rw [same]; exact found, .refl _⟩⟩

/-- A new validator at the end of the registry leaves the others where they are. -/
private theorem append {validator : Validator}
    (added : after.validators.data = state.validators.data.push validator) :
    Kept state after where
  validators index old found := by
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    refine ⟨old, ?_, .refl _⟩
    simpa [added, Array.getElem?_push, Nat.ne_of_lt inside] using found

/-- A fold whose every step keeps the keys keeps them. -/
private theorem foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (kept : ∀ s x s', step s x = .ok s' → Kept s s') {items : List α}
    (computed : items.foldlM step state = .ok after) : Kept state after :=
  foldlM_ok_invariant (Kept state)
    (fun _ _ _ before ok => before.trans (kept _ _ _ ok)) (.refl state) computed

/-- A write of a record with the three keys of the validator at its position. -/
private theorem putValidator {index : Nat} {validator : Validator}
    (inside : index < state.validators.data.size)
    (step : Same state.validators.data[index] validator) :
    Kept state (state.putValidator index inside validator) where
  validators other old found := by
    simp only [BeaconState.putValidator, RootedForkList.data_set, Array.getElem?_set]
    split
    · rename_i same
      subst same
      have equal : state.validators.data[index] = old := by
        rw [Array.getElem?_eq_getElem inside] at found
        exact Option.some.inj found
      exact ⟨validator, by simp, equal ▸ step⟩
    · exact ⟨old, found, .refl _⟩

/-- A write of a record with the same keys and VRF root keeps every validator. -/
private theorem setValidator {index : ValidatorIndex} {old validator : Validator}
    (found : getValidator state index = .ok old)
    (set : state.setValidator index validator = .ok after)
    (step : Same old validator) : Kept state after := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  refine putValidator inside ?_
  have read : state.validators.data[index.toNat]? = some old := getValidator_eq_ok_iff.mp found
  rw [Array.getElem?_eq_getElem inside] at read
  exact Option.some.inj read ▸ step

/-- The same write, at a position given as a natural number. -/
private theorem setValidatorAt {position : Nat} {old validator : Validator}
    (found : getValidatorAt state position = .ok old)
    (set : state.setValidatorAt position validator = .ok after)
    (step : Same old validator) : Kept state after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have oldEq : state.validators.data[position] = old := by
    simpa [getValidatorAt, inside] using found
  exact putValidator inside (oldEq ▸ step)

/-- A balance increase writes no validator record. -/
private theorem increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) : Kept state after :=
  of_data (by rw [increaseBalance_validators computed])

/-- A balance decrease writes no validator record. -/
private theorem decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state index delta = .ok after) : Kept state after :=
  of_data (by rw [decreaseBalance_validators computed])

end Kept

/-! ## The start of an exit and a slashing -/

/-- The start of an exit writes the exit and withdrawable epochs of one validator. -/

private theorem kept_initiateValidatorExit {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after) :
    Kept state after := by
  obtain ⟨validator, found, ⟨_, rfl⟩ | ⟨far, queued, _, _, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact .refl _
  · have same := (exitQueue_validators_removed queue).1
    -- The write copies the record with its two epochs set.
    exact (Kept.of_data (by rw [same])).trans <|
      .setValidator ((getValidator_of_validators_eq same index).trans found) set
        ⟨rfl, rfl, rfl⟩

/-- A slashing starts the exit of a validator, marks it and moves balances. -/
private theorem kept_slashValidator {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    Kept state after := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  -- The writes after the whistleblower is paid keep the registry.
  have cancelled : after.validators = run.whistleblowerPaid.validators := by
    rw [done, run.validators_result]
  -- Marking the validator slashed does not change its keys or VRF root.
  exact (kept_initiateValidatorExit run.exitedOk).trans <|
    ((Kept.setValidator run.validatorOk run.markedOk ⟨rfl, rfl, rfl⟩).trans
      (by exact .of_data rfl)).trans <|
    (Kept.decreaseBalance run.loweredOk).trans <|
    (Kept.increaseBalance run.raisedOk).trans <|
    (Kept.increaseBalance run.whistleblowerPaidOk).trans (.of_data (by rw [cancelled]))
/-- The block header marks a proposer slashed at most; it leaves keys and VRF root. -/
private theorem kept_processBlockHeader {block : BeaconBlock preset fork}
    (computed : processBlockHeader state block = .ok after) : Kept state after := by
  obtain ⟨_, _, rfl⟩ := processBlockHeader_eq computed
  exact .of_data rfl

/-- The RANDAO step mixes the reveal and writes no validator record. -/
private theorem kept_processRandao {body : BeaconBlockBody preset fork}
    (computed : processRandao config checks state body = .ok after) :
    Kept state after := by
  obtain ⟨_, rfl⟩ := processRandao_eq computed
  exact .of_data rfl

/-- The Eth1 vote, before Hegota, writes no validator record. -/
private theorem kept_processEth1Data {before : fork < .hegota}
    {body : BeaconBlockBody preset fork}
    (computed : processEth1Data before state body = .ok after) : Kept state after := by
  obtain ⟨_, _, rest⟩ := processEth1Data_eq computed
  exact .of_data (by rw [← rest])

/-- A proposer slashing slashes one validator. -/
private theorem kept_processProposerSlashing {slashing : ProposerSlashing _}
    (computed : processProposerSlashing config checks state slashing = .ok after) :
    Kept state after := by
  have slashed := slashValidator_of_processProposerSlashing computed
  exact kept_slashValidator slashed

/-- One step of the attester slashing loop slashes a validator or does nothing. -/
private theorem kept_slashIfSlashable {step next : BeaconState preset fork × Bool}
    {index : ValidatorIndex} (computed : slashIfSlashable config step index = .ok next) :
    Kept step.1 next.1 := by
  obtain ⟨state, slashedAny⟩ := step
  obtain ⟨run, rfl⟩ := slashIfSlashable_steps computed
  exact run.result_of slashedAny (.refl _) fun _ _ slashed =>
    kept_slashValidator slashed

/-- An attester slashing is a fold of slashings over the common indices. -/
private theorem kept_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    Kept state after :=
  foldlM_slashIfSlashable_rel Kept .refl (fun one two => one.trans two)
    (fun _ _ ok => kept_slashValidator ok)
    (foldlM_slashIfSlashable_of_processAttesterSlashing computed)

/-- An attestation writes participation and balances, never a validator record. -/
private theorem kept_processAttestation {attestation : Attestation preset fork} {parentSlot : Slot}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    Kept state after :=
  .of_data (by rw [(processAttestation_registry computed).1])

/-- A new validator joins at the end of the registry. -/
private theorem kept_addValidatorToRegistry {pubkey : BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    {extras : DepositExtras}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount extras =
      .ok after) :
    Kept state after :=
  .append (addValidatorToRegistry_validators_eq_push computed)

/-- A pending deposit adds a new validator at the end or tops up a balance. -/
private theorem kept_applyPendingDeposit {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    Kept state after := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact .refl _
  · exact .increaseBalance raised
  · exact kept_addValidatorToRegistry added

/-- A deposit before Electra adds a new validator at the end or tops up a balance. -/
private theorem kept_applyDeposit {pubkey : BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei} {signature : BLSSignature}
    (computed :
      applyDeposit config checks state pubkey withdrawalCredentials amount signature = .ok after) :
    Kept state after := by
  rcases applyDeposit_cases computed with rfl | ⟨_, _, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨_, computed⟩
  · exact .refl _
  · exact .of_data rfl
  · exact (kept_addValidatorToRegistry added).trans (.of_data rfl)
  · exact kept_applyPendingDeposit computed

/-- A deposit operation advances the deposit index and applies the deposit. -/
private theorem kept_processDeposit {before : fork < .hegota} {deposit : Deposit}
    (computed : processDeposit config checks before state deposit = .ok after) :
    Kept state after := by
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok computed
  exact (Kept.of_data (state := state)
    (after := { state with eth1DepositIndex := fun _ => next }) rfl).trans
    (kept_applyDeposit applied)

/-- A voluntary exit starts the exit of one validator. -/
private theorem kept_processVoluntaryExit {signed : SignedVoluntaryExit}
    (computed : processVoluntaryExit config checks state signed = .ok after) :
    Kept state after :=
  kept_initiateValidatorExit (processVoluntaryExit_initiates computed)

/-! ## Requests of the execution layer -/

/-- A deposit request only queues a pending deposit. -/
private theorem kept_processDepositRequest {electra : .pectra ≤ fork}
    {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) :
    Kept state after := by
  obtain ⟨-, -, -, _, _, _, rfl⟩ := processDepositRequest_ok computed
  exact .of_data rfl

/-- The exit churn bookkeeping writes no validator record. -/
private theorem kept_computeExitEpochAndUpdateChurn {electra : .pectra ≤ fork}
    {exitBalance : Gwei} {epoch : Epoch}
    (computed :
      computeExitEpochAndUpdateChurn config state electra exitBalance = .ok (after, epoch)) :
    Kept state after := by
  -- The result is a pair, so the equation is taken apart by its components.
  obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps computed
  exact .of_data rfl

/-- The consolidation churn bookkeeping writes no validator record. -/
private theorem kept_computeConsolidationEpochAndUpdateChurn {electra : .pectra ≤ fork}
    {balance : Gwei} {epoch : Epoch}
    (computed :
      computeConsolidationEpochAndUpdateChurn config state electra balance = .ok (after, epoch)) :
    Kept state after := by
  obtain ⟨_, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps computed
  exact .of_data rfl

/-- A partial withdrawal request queues a pending withdrawal. -/
private theorem kept_requestPartialWithdrawal {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {validator : Validator} {amount owed : Gwei}
    (computed : requestPartialWithdrawal config state electra index validator amount owed =
      .ok after) :
    Kept state after := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at computed
  obtain ⟨_, _, _, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at computed
    obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := computed
    exact (kept_computeExitEpochAndUpdateChurn churned).trans (.of_data rfl)
  · cases computed
    exact .refl _

/-- A withdrawal request is skipped, starts an exit or queues a partial withdrawal. -/
private theorem kept_processWithdrawalRequest {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    Kept state after := by
  rcases withdrawalRequest_cases computed with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · exact .refl _
  · exact kept_initiateValidatorExit exited
  · exact kept_requestPartialWithdrawal withdrawn

/-- A voluntary exit request from PQ is skipped or starts an exit. -/
private theorem kept_processVoluntaryExitRequest {pq : .pq ≤ fork}
    {request : VoluntaryExitRequest}
    (computed : processVoluntaryExitRequest config state pq request = .ok after) :
    Kept state after := by
  rcases voluntaryExitRequest_cases computed with rfl | ⟨_, _, _, exited⟩
  · exact .refl _
  · exact kept_initiateValidatorExit exited

/-- Queueing the balance above the minimum writes balances and the pending queue. -/
private theorem kept_queueExcessActiveBalance {electra : .pectra ≤ fork}
    {index : ValidatorIndex}
    (computed : queueExcessActiveBalance state electra index = .ok after) :
    Kept state after := by
  obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes computed
  exact .of_data rfl

/-- A switch to compounding writes only the withdrawal credentials of the validator. -/
private theorem kept_switchToCompoundingValidator {electra : .pectra ≤ fork}
    {index : ValidatorIndex}
    (computed : switchToCompoundingValidator state electra index = .ok after) :
    Kept state after := by
  obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps computed
  exact (Kept.setValidator run.validatorOk run.switchedOk
    ⟨rfl, rfl, rfl⟩).trans (kept_queueExcessActiveBalance run.queuedOk)

/-- The source of a consolidation gets its exit and withdrawable epochs. -/
private theorem kept_queueConsolidation {electra : .pectra ≤ fork}
    {sourceIndex : ValidatorIndex}
    {source : Validator} {targetIndex : ValidatorIndex}
    (found : state.validators.data[sourceIndex.toNat]? = some source)
    (computed :
      queueConsolidation config state electra sourceIndex source targetIndex = .ok after) :
    Kept state after := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps computed
  exact (kept_computeConsolidationEpochAndUpdateChurn run.churned).trans <|
    (Kept.setValidator (old := source) (by exact getValidator_eq_ok_iff.mpr found)
      run.writtenOk ⟨rfl, rfl, rfl⟩).trans (.of_data rfl)

/-- A consolidation request is skipped, switches to compounding or queues one. -/
private theorem kept_processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after) :
    Kept state after := by
  rcases consolidationRequest_cases computed with rfl | ⟨_, _, _, switched⟩ |
    ⟨_, _, _, _, accepted, queued⟩
  · exact .refl _
  · exact kept_switchToCompoundingValidator switched
  · exact kept_queueConsolidation accepted.sourceAt queued

/-- From Gloas, the payload of the parent keeps the keys of each validator.

Only its withdrawal, consolidation and voluntary exit requests write validator records. -/
private theorem kept_processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    Kept state after :=
  processParentExecutionPayload_step_of Kept .refl (fun one two => one.trans two)
    (fun _ same => .of_data (congrArg (·.data) same))
    (fun ok => kept_processWithdrawalRequest ok)
    (fun ok => kept_processConsolidationRequest ok)
    (fun ok => kept_processVoluntaryExitRequest ok) computed

/-- The requests of a block, from Electra to Fulu: deposits, withdrawals, consolidations. -/
private theorem kept_processExecutionRequests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (computed : processExecutionRequests config state body electra = .ok after) :
    Kept state after :=
  processExecutionRequests_step_of Kept .refl (fun one two => one.trans two)
    (fun ok => kept_processDepositRequest ok)
    (fun ok => kept_processWithdrawalRequest ok)
    (fun ok => kept_processConsolidationRequest ok) computed

/-! ## Blocks -/

/-- Every block operation keeps the three keys of each validator.

A change of credentials copies the record with new withdrawal credentials. -/
private theorem keptBlockLaws : BlockOperationLaws config checks (@Kept preset fork fork) where
  refl := .refl
  trans := fun one two => one.trans two
  proposerSlashing := kept_processProposerSlashing
  attesterSlashing := kept_processAttesterSlashing
  attestation := kept_processAttestation
  deposit := kept_processDeposit
  initiateValidatorExit := kept_initiateValidatorExit
  setValidatorAt := by
    intro _ _ _ _ _ _ found set _ written
    subst written
    exact .setValidatorAt found set ⟨rfl, rfl, rfl⟩
  executionRequests := kept_processExecutionRequests

/-- The operations of a block keep the three keys of each validator.

They are its slashings, attestations, deposits, exits, credential changes and requests. -/
private theorem kept_processOperations {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    (computed : processOperations config checks state body parentSlot = .ok after) :
    Kept state after :=
  keptBlockLaws.processOperations computed

/-- A block keeps the three keys of each validator.

Its execution part and its sync aggregate leave the registry alone. -/
private theorem kept_processBlock {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    Kept state after :=
  keptBlockLaws.processBlock
    (fun started => BlockInputLaws.walk
      { refl := .refl
        trans := fun one two => one.trans two
        parentPayload := kept_processParentExecutionPayload
        header := kept_processBlockHeader
        execution := fun ok => .of_data (congrArg (·.data) (processBlockExecution_validators ok))
        randao := kept_processRandao
        eth1 := kept_processEth1Data } started)
    (fun ok => by
      obtain ⟨_, rfl⟩ := processSyncAggregate_eq ok
      exact .of_data rfl) computed

/-! ## The stages of an epoch -/

/-- A validator that joins the activation queue gets its eligibility epoch, and nothing else. -/
private theorem same_queueForActivation {validator queued : Validator}
    (computed : queueForActivation state validator = .ok queued) : Same validator queued := by
  unfold queueForActivation at computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, rfl⟩ := computed
    exact ⟨rfl, rfl, rfl⟩
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ .refl _

/-- Before Electra, the first pass of the registry over one validator queues or ejects it. -/
private theorem kept_updateRegistryEntry {index : Nat}
    (computed : updateRegistryEntry config state index = .ok after) : Kept state after := by
  simp only [updateRegistryEntry, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, found, queued, queuedOk, marked, markedOk, computed⟩ := computed
  have set := Kept.setValidatorAt found markedOk (same_queueForActivation queuedOk)
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, exited⟩ := computed
    exact set.trans (kept_initiateValidatorExit exited)
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ set

/-- An activation writes the activation epoch of one validator. -/
private theorem kept_activateValidator {index : ValidatorIndex}
    (computed : activateValidator state index = .ok after) : Kept state after := by
  simp only [activateValidator, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨old, oldFound, _, _, set⟩ := computed
  exact .setValidator oldFound set ⟨rfl, rfl, rfl⟩

/-- The registry updates of an epoch write eligibility, activation and exit epochs only.

From Electra one pass does all three; before it a second pass activates the queue. -/
private theorem kept_processRegistryUpdates
    (computed : processRegistryUpdates config state = .ok after) : Kept state after := by
  by_cases electra : .pectra ≤ fork
  · refine processRegistryUpdates_invariant_of_electra electra (Kept state)
      (fun _ _ state _ _ before ok => before.trans ?_) (.refl state) computed
    simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨validator, found, ok⟩ := ok
    split at ok
    · simp only [bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨_, _, set⟩ := ok
      exact .setValidatorAt found set ⟨rfl, rfl, rfl⟩
    split at ok
    · simp only [bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨_, _, exited⟩ := ok
      exact kept_initiateValidatorExit exited
    split at ok
    · rw [liftAccessor_ok] at ok
      exact .setValidatorAt found ok ⟨rfl, rfl, rfl⟩
    · simp only [pure, Except.pure, Except.ok.injEq] at ok
      exact ok ▸ .refl _
  obtain ⟨updated, _, updatedOk, _, activated⟩ :=
    processRegistryUpdates_ok_of_lt_electra (Nat.lt_of_not_le electra) computed
  exact (Kept.foldlM (fun _ _ _ ok => kept_updateRegistryEntry ok) updatedOk).trans
    (Kept.foldlM (fun _ _ _ ok => kept_activateValidator ok) activated)

/-- The update of the effective balances writes the effective balance of each validator. -/
private theorem kept_processEffectiveBalanceUpdates
    (computed : processEffectiveBalanceUpdates state = .ok after) : Kept state after := by
  refine processEffectiveBalanceUpdates_induction (Kept state)
    (fun _ _ _ before ok => before.trans ?_) (.refl state) computed
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨validator, found, _, _, _, _, set⟩ := ok
  exact .setValidatorAt found set ⟨rfl, rfl, rfl⟩

/-- The pending deposits of an epoch top validators up or add new ones at the end. -/
private theorem kept_processPendingDeposits {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after) :
    Kept state after :=
  processPendingDeposits_of Kept .refl (fun one two => one.trans two)
    (fun ok => kept_applyPendingDeposit ok) (fun _ _ _ => .of_data rfl) computed

/-- Each stage of an epoch keeps the three keys of each validator.

Only the registry updates, the pending deposits and the effective balances write records. -/
private theorem kept_epochStage {stage : EpochStage}
    (edge : EpochStage.Edge config checks stage state after) : Kept state after := by
  cases stage
  case registry => exact kept_processRegistryUpdates edge
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact kept_processPendingDeposits edge
    · exact edge ▸ .refl _
  case effectiveBalances => exact kept_processEffectiveBalanceUpdates edge
  all_goals exact .of_data (congrArg (·.data) (edge.validators_eq ⟨nofun, nofun, nofun⟩))

/-- An epoch keeps the three keys of each validator, stage by stage of its schedule. -/
private theorem kept_processEpoch (computed : processEpoch config checks state = .ok after) :
    Kept state after := by
  apply (processEpoch_trace computed).transport Kept .refl (fun a b => a.trans b)
  intro stage _ a b ok
  exact kept_epochStage (EpochStage.action_cases.mp ok)

/-! ## Slots, upgrades and chains -/

/-- A slot keeps the three keys of each validator, with the epoch at its end if it has one. -/
private theorem kept_advanceSlot (computed : advanceSlot config checks state = .ok after) :
    Kept state after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have cachedKept : Kept state run.cached := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    rw [cachedEq]
    exact .of_data rfl
  have epochedKept : Kept run.cached run.epoched := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
    · exact kept_processEpoch epochedOk
    · rw [same]
      exact .refl _
  exact cachedKept.trans (epochedKept.trans (.of_data rfl))

/-- At the upgrade to Electra, a validator not yet active goes back to the deposit queue.

The write resets its effective balance and its eligibility epoch. -/
private theorem kept_queuePreActivation {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (computed : queuePreActivation state electra index = .ok after) : Kept state after := by
  simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨validator, found, _, -, _, -, _, set₁, _, set₂, rfl⟩ := computed
  obtain ⟨_, rfl⟩ := setBalance_ok set₁
  have reset := Kept.setValidator (old := validator) (by exact found) set₂ ⟨rfl, rfl, rfl⟩
  exact Kept.trans (by exact .of_data rfl) (reset.trans (.of_data rfl))

/-- At the upgrade to Electra, a compounding validator queues its balance above the minimum.

The step writes balances and the queue of pending deposits, and no validator record. -/
private theorem kept_queueCompoundingExcess {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : Nat}
    (computed : queueCompoundingExcess state electra index = .ok after) : Kept state after := by
  unfold queueCompoundingExcess at computed
  cases read : state.validators.data[index]? with
  | none =>
    rw [read] at computed
    cases computed
    exact .refl _
  | some validator =>
    rw [read] at computed
    have chosen : (if hasCompoundingWithdrawalCredential validator = true then
        liftAccessor (queueExcessActiveBalance state electra index.toUInt64)
      else pure state) = .ok after := computed
    by_cases compounding : hasCompoundingWithdrawalCredential validator = true
    · rw [ite_eq_left compounding] at chosen
      exact kept_queueExcessActiveBalance (liftAccessor_ok.mp chosen)
    · rw [ite_eq_right compounding] at chosen
      cases chosen
      exact .refl _

/-- An upgrade to a fork before PQ keeps the three keys of each validator.

The upgrade to PQ does not: it writes all three, from a registration or from the BLS key. -/
private theorem kept_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (early : post.val.fork < .pq) :
    Kept pre.state post.val.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at computed
  · obtain ⟨_, upgraded, rfl⟩ := computed
    exact .of_data (upgradeToAltair_spec upgraded).1
  · subst computed
    exact .of_data rfl
  · subst computed
    exact .of_data rfl
  · subst computed
    exact .of_data rfl
  · obtain ⟨_, upgraded, rfl⟩ := computed
    simp only [upgradeToElectra, bind_ok_iff] at upgraded
    obtain ⟨_, -, _, -, _, -, _, -, _, queued, compounded⟩ := upgraded
    have compoundedKept := Kept.foldlM (fun _ _ _ ok => kept_queueCompoundingExcess ok) compounded
    have queuedKept := Kept.foldlM (fun _ _ _ ok => kept_queuePreActivation ok) queued
    exact Kept.trans (by exact .of_data rfl) (queuedKept.trans compoundedKept)
  · obtain ⟨_, upgraded, rfl⟩ := computed
    exact .of_data (upgradeToFulu_spec upgraded).1
  · obtain ⟨_, upgraded, rfl⟩ := computed
    exact .of_data (upgradeToGloas_spec upgraded).1
  · obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact .of_data (upgradeHezeFields_lists _).1
  · obtain ⟨_, -, rfl⟩ := computed
    exact absurd early (Nat.lt_irrefl _)

/-- A step of a chain that does not cross into PQ keeps the three keys of each validator. -/
private theorem kept_chainStep {first last : ForkedBeaconState preset}
    (step : ChainStep config checks first last) (within : PqUncrossed first.fork last.fork) :
    Kept first.state last.state := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
    have rest := processUpgrades_induction_within (forked := ⟨first.fork, advanced⟩)
      (property := fun post => Kept advanced post.state)
      (fun before ok early => before.trans (kept_upgradeNext ok early))
      (.refl advanced) upgrades within
    exact (kept_advanceSlot slotOk).trans rest
  | block engine signed validate ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact kept_processBlock blockRun.processedOk

/-- A run that does not cross into PQ keeps the three keys of each validator.

It ends before PQ, or it starts at PQ. -/
private theorem kept_run {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (within : PqUncrossed first.fork last.fork) : Kept first.state last.state := by
  induction run with
  | nil => exact .refl _
  | @snoc middle last pre step ih =>
    obtain ⟨before, stepWithin⟩ :=
      within_pq_split (fork_le_of_chainSteps pre.chainSteps) step.chainStep.fork_le within
    exact (ih before).trans (kept_chainStep step.chainStep stepWithin)

/-! ## What the chain keeps, in the words of EthLib -/

/-- A run from PQ does not cross into PQ. -/
private theorem uncrossed_of_pq {first last : Fork} (pq : Fork.pq ≤ first) :
    PqUncrossed first last :=
  .of_pq_le pq

/-- A run that does not cross into PQ keeps every validator's keys and VRF root. -/
theorem Run.validator_keys_fixed {first last : ForkedBeaconState preset}
    {index : Nat} {validator : Validator}
    -- A beacon-chain run from `first` to `last`.
    (run : Run config checks first last)
    -- The run either ends before PQ or starts at PQ.
    (within : PqUncrossed first.fork last.fork)
    -- The validator is present in `first` at `index`.
    (found : first.state.validators.data[index]? = some validator) :
    -- The same index holds a record `later` in `last`
    ∃ later, last.state.validators.data[index]? = some later ∧
      -- with the same BLS public key,
      later.pubkey = validator.pubkey ∧
      -- the same leanXMSS public key,
      later.xmssPubkey = validator.xmssPubkey ∧
      -- and the same VRF root.
      later.vrfRoot = validator.vrfRoot := by
  obtain ⟨later, laterFound, same⟩ := (kept_run run within).validators index validator found
  exact ⟨later, laterFound, same.pubkey, same.xmssPubkey, same.vrfRoot⟩

/-- Two runs from one state that do not cross into PQ agree on every initial validator's keys. -/
theorem Run.validator_keys_agree {first one two : ForkedBeaconState preset}
    {index : Nat} {validator : Validator}
    -- The first run from `first` to `one`.
    (left : Run config checks first one)
    -- The second run from `first` to `two`.
    (right : Run config checks first two)
    -- The first run does not cross into PQ.
    (leftWithin : PqUncrossed first.fork one.fork)
    -- The second run does not cross into PQ.
    (rightWithin : PqUncrossed first.fork two.fork)
    -- The validator is present in `first` at `index`.
    (found : first.state.validators.data[index]? = some validator) :
    -- Both end states hold records at `index`
    ∃ here there, one.state.validators.data[index]? = some here ∧
      two.state.validators.data[index]? = some there ∧
      -- with equal public keys,
      here.pubkey = there.pubkey ∧
      -- equal leanXMSS public keys,
      here.xmssPubkey = there.xmssPubkey ∧
      -- and equal VRF roots.
      here.vrfRoot = there.vrfRoot := by
  obtain ⟨here, hereFound, key, xmss, root⟩ := Run.validator_keys_fixed left leftWithin found
  obtain ⟨there, thereFound, key', xmss', root'⟩ := Run.validator_keys_fixed right rightWithin found
  exact ⟨here, there, hereFound, thereFound, key.trans key'.symm, xmss.trans xmss'.symm,
    root.trans root'.symm⟩

/-- From PQ, the record that the reveal check of a later state reads has the root of the start.

The proposer of the later state is a validator of the first state. -/
private theorem proposer_of_run {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (pq : Fork.pq ≤ first.fork) {index : ValidatorIndex}
    {validator proposer : Validator}
    (found : first.state.validators.data[index.toNat]? = some validator)
    (registered : getValidator last.state index = .ok proposer) :
    proposer.vrfRoot = validator.vrfRoot := by
  obtain ⟨later, laterFound, -, -, root⟩ := Run.validator_keys_fixed run (uncrossed_of_pq pq) found
  have read := getValidator_eq_ok_iff.mp registered
  rw [laterFound, Option.some.injEq] at read
  exact read ▸ root

/-- From PQ, a reveal accepted by the RANDAO step opens the proposer's initial VRF root. -/
theorem Run.randaoReveal_opens_initial_vrfRoot {first last : ForkedBeaconState preset}
    {index : ValidatorIndex} {validator : Validator}
    {body : BeaconBlockBody preset last.fork} {after : BeaconState preset last.fork}
    -- A beacon-chain run from `first` to `last`.
    (run : Run config checks first last)
    -- The run starts at PQ or later.
    (pq : Fork.pq ≤ first.fork)
    -- The end state is at PQ or later.
    (late : Fork.pq ≤ last.fork)
    -- The validator is present in `first` at `index`.
    (found : first.state.validators.data[index.toNat]? = some validator)
    -- That validator is the beacon proposer of `last`.
    (proposes : getBeaconProposerIndex last.state = .ok index)
    -- The RANDAO step of `body` succeeds on `last`.
    (revealed : processRandao config checks last.state body = .ok after) :
    -- The body's VRF reveal is a valid proof against the validator's initial VRF root.
    Cryptography.Vrf.isValidVrfProof validator.vrfRoot last.state.slot (body.vrfReveal late) =
      true := by
  obtain ⟨step, -⟩ := processRandao_eq revealed
  have same : step.index = index := Except.ok.inj (step.indexOk.symm.trans proposes)
  have root := proposer_of_run run pq found (same ▸ step.proposerOk)
  have valid := step.revealOk
  rw [randaoRevealValid_of_pq_le late, root] at valid
  exact Except.ok.inj valid

/-- From PQ, an honest reveal from the initial VRF seed is accepted at every later tree slot. -/
theorem Run.honest_randaoReveal_valid {first last : ForkedBeaconState preset}
    {index : ValidatorIndex} {validator proposer : Validator} {vrfSeed : Bytes32}
    {body : BeaconBlockBody preset last.fork}
    -- A beacon-chain run from `first` to `last`.
    (run : Run config checks first last)
    -- The run starts at PQ or later.
    (pq : Fork.pq ≤ first.fork)
    -- The end state is at PQ or later.
    (late : Fork.pq ≤ last.fork)
    -- The validator is present in `first` at `index`.
    (found : first.state.validators.data[index.toNat]? = some validator)
    -- The initial VRF root was computed from `vrfSeed`.
    (committed : validator.vrfRoot = computeVrfRoot vrfSeed)
    -- The validator is still registered as `proposer` in `last`.
    (registered : getValidator last.state index = .ok proposer)
    -- The slot of `last` lies within the VRF tree depth.
    (inTree : last.state.slot.toNat < 2 ^ Cryptography.Vrf.VRF_TREE_DEPTH.toNat)
    -- The block body carries the honest VRF proof for that slot.
    (revealed : body.vrfReveal late = computeVrfProof vrfSeed last.state.slot) :
    -- The RANDAO reveal check accepts the body.
    randaoRevealValid config checks last.state body proposer = .ok true := by
  rw [randaoRevealValid_of_pq_le late, proposer_of_run run pq found registered, committed,
    revealed, isValidVrfProof_computeVrfProof vrfSeed inTree]

/-- After the upgrade to PQ, every Heze validator keeps the keys written by the upgrade. -/
theorem Run.migrated_validator_keys_fixed {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} {last : ForkedBeaconState preset}
    {position : Nat} {validator : Validator}
    -- Upgrading `pre` to PQ produces `post`.
    (upgraded : upgradeToPq config pre = .ok post)
    -- A PQ beacon-chain run from `post` to `last`.
    (run : Run config checks ⟨.pq, post⟩ last)
    -- The validator is present in `pre` at `position`.
    (found : pre.validators.data[position]? = some validator) :
    -- The migrated record `migrated` and later record `later` exist at `position`
    ∃ migrated later, PqMigrated config pre position.toUInt64 validator migrated ∧
      last.state.validators.data[position]? = some later ∧
      -- with the migrated public key,
      later.pubkey = migrated.pubkey ∧
      -- the migrated leanXMSS public key,
      later.xmssPubkey = migrated.xmssPubkey ∧
      -- and the migrated VRF root.
      later.vrfRoot = migrated.vrfRoot := by
  obtain ⟨migrated, migratedFound, moved⟩ := upgradeToPq_validator upgraded found
  obtain ⟨later, laterFound, keys⟩ :=
    Run.validator_keys_fixed run (uncrossed_of_pq (first := Fork.pq) (Nat.le_refl _)) migratedFound
  exact ⟨migrated, later, moved, laterFound, keys⟩

end EthLib.Consensus
