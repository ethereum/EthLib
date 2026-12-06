module

public import EthLib.Consensus.Proofs.Frames
public import EthLib.Consensus.Proofs.Transition.Requests

/-!
# Proofs: the deposits and the requests write only the registry fields

A deposit and each validator request change at most the fields that the registry mutators write.

Before Gloas, so does the step that runs the execution requests of a block.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

theorem writesRegistry_addValidatorToRegistry {pubkey : BLSPubkey} {credentials : Bytes32}
    {amount : Gwei}
    {extras : DepositExtras}
    (computed : addValidatorToRegistry state pubkey credentials amount extras = .ok after) :
    WritesRegistry state after := by
  unfold addValidatorToRegistry at computed
  split at computed
  · simp only [addValidatorToRegistryAltair, liftAccessor_ok, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at computed
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := computed
    exact .of_eq
  split at computed
  · cases computed
    exact .of_eq
  · cases computed

theorem writesRegistry_applyPendingDeposit {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    WritesRegistry state after := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact .refl _
  · exact writesRegistry_increaseBalance raised
  · exact writesRegistry_addValidatorToRegistry added

theorem writesRegistry_applyDeposit {pubkey : BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    {signature : BLSSignature}
    (computed : applyDeposit config checks state pubkey credentials amount signature = .ok after) :
    WritesRegistry state after := by
  rcases applyDeposit_cases computed with rfl | ⟨_, _, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨_, pending⟩
  · exact .refl _
  · exact .of_eq
  · exact (writesRegistry_addValidatorToRegistry added).trans .of_eq
  · exact writesRegistry_applyPendingDeposit pending

theorem writesRegistry_processDeposit {before : fork < .hegota} {deposit : Deposit}
    (computed : processDeposit config checks before state deposit = .ok after) :
    WritesRegistry state after := by
  obtain ⟨_, _, _, _, applied⟩ := processDeposit_ok computed
  -- The deposit index is written first, then the deposit applies.
  exact (WritesRegistry.of_eq).trans (writesRegistry_applyDeposit applied)

theorem writesRegistry_processDepositRequest {electra : .pectra ≤ fork} {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) :
    WritesRegistry state after := by
  obtain ⟨-, -, -, _, _, _, rfl⟩ := processDepositRequest_ok computed
  exact .of_eq

theorem writesRegistry_requestPartialWithdrawal {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {validator : Validator} {amount owed : Gwei}
    (computed : requestPartialWithdrawal config state electra index validator amount owed =
      .ok after) : WritesRegistry state after := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure]
    at computed
  obtain ⟨_, _, _, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at computed
    obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := computed
    -- The result is a pair, so the equation is taken apart by its components.
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
    exact .of_eq
  · cases computed
    exact .refl _

theorem writesRegistry_processWithdrawalRequest {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    WritesRegistry state after := by
  rcases withdrawalRequest_cases computed with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · exact .refl _
  · exact writesRegistry_initiateValidatorExit exited
  · exact writesRegistry_requestPartialWithdrawal withdrawn

theorem writesRegistry_processVoluntaryExitRequest {pq : .pq ≤ fork}
    {request : VoluntaryExitRequest}
    (computed : processVoluntaryExitRequest config state pq request = .ok after) :
    WritesRegistry state after := by
  rcases voluntaryExitRequest_cases computed with rfl | ⟨_, _, _, exited⟩
  · exact .refl _
  · exact writesRegistry_initiateValidatorExit exited

theorem writesRegistry_queueConsolidation {electra : .pectra ≤ fork}
    {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (computed : queueConsolidation config state electra sourceIndex source targetIndex =
      .ok after) : WritesRegistry state after := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps computed
  -- The churn writes only the consolidation churn, and the source and the queue follow.
  exact (WritesRegistry.of_eq).trans ((writesRegistry_setValidator run.writtenOk).trans .of_eq)

theorem writesRegistry_processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after) :
    WritesRegistry state after := by
  rcases consolidationRequest_cases computed with
    rfl | ⟨_, _, _, switched⟩ | ⟨_, _, _, _, _, queued⟩
  · exact .refl _
  · exact writesRegistry_switchToCompoundingValidator switched
  · exact writesRegistry_queueConsolidation queued

theorem writesRegistry_processExecutionRequests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (computed : processExecutionRequests config state body electra = .ok after) :
    WritesRegistry state after := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at computed
  obtain ⟨_, deposits, _, withdrawals, consolidations⟩ := computed
  have laws := WritesRegistry.laws (preset := preset) (fork := fork)
  exact (laws.foldlM (fun _ _ _ ok => writesRegistry_processDepositRequest ok) deposits).trans
    ((laws.foldlM (fun _ _ _ ok => writesRegistry_processWithdrawalRequest ok) withdrawals).trans
      (laws.foldlM (fun _ _ _ ok => writesRegistry_processConsolidationRequest ok)
        consolidations))

end EthLib.Consensus
