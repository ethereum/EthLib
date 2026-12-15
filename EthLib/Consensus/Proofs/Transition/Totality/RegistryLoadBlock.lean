module

public import EthLib.Consensus.Proofs.Transition.Totality.RegistryLoad
import EthLib.Consensus.Proofs.Transition.EffectiveKept

/-!
# Proofs: a block raises the validators plus the pending deposits by a bounded amount

A block adds validators and pending deposits through three kinds of operations only:

- Before Heze, a block carries deposits of the deposit contract.
- From Electra, a block runs the deposit requests of [EIP-6110].
- From Electra, a block runs consolidation requests.

Before Electra each such deposit adds a validator or tops one up, so it adds at most one.

From Electra a deposit with a new key adds a validator and a pending deposit, so at most two.

A deposit with a known key only adds a pending deposit.

From Fulu a block must carry no such deposit, and from Gloas it applies none.

Each deposit request adds at most one pending deposit.

A consolidation request adds at most one, when it switches a validator to compounding credentials.

In Electra and Fulu the requests come from the payload of the block itself.

From Gloas they come from the payload of its parent.

A withdrawal request and every other operation of a block add no validator and no pending deposit.

So a block raises the count by at most its deposits, twice from Electra, plus those requests.

The registry alone grows by at most one validator for each deposit of the deposit contract.

[EIP-6110]: https://eips.ethereum.org/EIPS/eip-6110#consensus-layer
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}

/-- The number of deposits of the deposit contract that a block applies, before Gloas. -/
def blockDepositCount (body : BeaconBlockBody preset fork) : Nat :=
  -- Before Heze a block carries deposits of the deposit contract.
  --
  -- From Fulu a block must carry no such deposit, and from Gloas it applies none.
  if before : fork < .glamsterdam then
    (body.deposits (Nat.lt_trans before (by decide))).data.size
  else 0

/-- The number of deposit requests plus consolidation requests that a block runs.

In Electra and Fulu they are the requests of its own payload.

From Gloas they are the requests of the payload of its parent. -/
def blockRequestCount (body : BeaconBlockBody preset fork) : Nat :=
  if electra : .pectra ≤ fork ∧ fork < .glamsterdam then
    (body.executionRequests electra).deposits.data.size +
      (body.executionRequests electra).consolidations.data.size
  else if gloas : .glamsterdam ≤ fork then
    (body.parentExecutionRequests gloas).deposits.data.size +
      (body.parentExecutionRequests gloas).consolidations.data.size
  else 0

/-- The most that a block can raise the validators plus the pending deposits.

It counts each deposit once, or twice from Electra.

It also counts each deposit request and each consolidation request. -/
def blockLoadBound (body : BeaconBlockBody preset fork) : Nat :=
  (if .pectra ≤ fork then 2 else 1) * blockDepositCount body + blockRequestCount body

/-- A block applies at most `MAX_DEPOSITS` deposits of the deposit contract.

Before Gloas the type of the body gives the bound, and from Gloas a block applies none. -/
theorem blockDepositCount_le (body : BeaconBlockBody preset fork) :
    blockDepositCount body ≤ preset.MAX_DEPOSITS.toNat := by
  unfold blockDepositCount
  split
  · rename_i before
    exact (body.deposits (Nat.lt_trans before (by decide))).size_le before
  · exact Nat.zero_le _

/-! ## Steps that keep the count -/

/-- A write to a validator keeps the count. -/
private theorem loadKept_setValidator {index : ValidatorIndex} {validator : Validator}
    (set : state.setValidator index validator = .ok after) : LoadKept state after := by
  refine ⟨(sameSizes_setValidator set).1, ?_⟩
  obtain ⟨_, rfl⟩ := setValidator_ok set
  rfl

/-- Slashing a validator keeps the count. -/
private theorem loadKept_slashValidator {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    LoadKept state after := by
  obtain ⟨run, rfl⟩ := slashValidator_ok computed
  refine (loadKeptLaws.initiateValidatorExit run.exitedOk).trans <|
    (loadKept_setValidator run.markedOk).trans <| LoadKept.trans LoadKept.of_validators <|
    (loadKeptLaws.decreaseBalance run.loweredOk).trans <|
    (loadKeptLaws.increaseBalance run.raisedOk).trans <|
    (loadKeptLaws.increaseBalance run.lastOk).trans ?_
  rw [run.result_writes]
  exact LoadKept.of_validators

/-- A proposer slashing keeps the count. -/
theorem loadKept_processProposerSlashing {slashing : ProposerSlashing _}
    (computed : processProposerSlashing config checks state slashing = .ok after) :
    LoadKept state after := by
  have slashed := slashValidator_of_processProposerSlashing computed
  exact loadKept_slashValidator slashed

/-- An attester slashing keeps the count. -/
theorem loadKept_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    LoadKept state after := by
  have sizes := sameSizes_processAttesterSlashing computed
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing computed
  refine ⟨sizes.1, ?_⟩
  exact foldlM_slashIfSlashable_rel (fun a b => b.pendingDeposits = a.pendingDeposits)
    (fun _ => rfl) (fun one two => two.trans one)
    (fun _ _ slashed => (loadKept_slashValidator slashed).2) folded

/-- An attestation keeps the count. -/
theorem loadKept_processAttestation {attestation : Attestation preset fork}
    {parentSlot : Slot}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    LoadKept state after := by
  refine ⟨(sameSizes_processAttestation computed).1, ?_⟩
  by_cases altair : Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair] at computed
    obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
    have last : run.result.pendingDeposits = run.raised.pendingDeposits := by
      rw [run.result_writes]
    refine last.trans ((loadKeptLaws.increaseBalance run.raisedOk).2.trans ?_)
    rw [setEpochParticipation_eq]
  obtain ⟨_, _, _, _, _, recorded, _⟩ :=
    processAttestation_records (Nat.lt_of_not_le altair) computed
  have kept := recordPendingAttestation_ok recorded
  split at kept
  all_goals
    obtain ⟨_, rest⟩ := kept
    rw [← rest]

/-- The churn of exits keeps the count. -/
private theorem loadKept_computeExitEpochAndUpdateChurn {electra : .pectra ≤ fork}
    {exitBalance : Gwei} {epoch : Epoch}
    (computed :
      computeExitEpochAndUpdateChurn config state electra exitBalance = .ok (after, epoch)) :
    LoadKept state after := by
  -- The result is a pair, so the equation is taken apart by its components.
  obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps computed
  exact LoadKept.of_validators

/-- The churn of consolidations keeps the count. -/
private theorem loadKept_computeConsolidationEpochAndUpdateChurn {electra : .pectra ≤ fork}
    {balance : Gwei} {epoch : Epoch}
    (computed :
      computeConsolidationEpochAndUpdateChurn config state electra balance = .ok (after, epoch)) :
    LoadKept state after := by
  obtain ⟨_, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps computed
  exact LoadKept.of_validators

/-- A partial withdrawal that a request queues keeps the count. -/
private theorem loadKept_requestPartialWithdrawal {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {validator : Validator} {amount owed : Gwei}
    (computed : requestPartialWithdrawal config state electra index validator amount owed =
      .ok after) :
    LoadKept state after := by
  refine ⟨(sameSizes_requestPartialWithdrawal computed).1, ?_⟩
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at computed
  obtain ⟨_, _, _, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at computed
    obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := computed
    exact (loadKept_computeExitEpochAndUpdateChurn churned).2
  · cases computed
    rfl

/-- A withdrawal request keeps the count. -/
theorem loadKept_processWithdrawalRequest {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    LoadKept state after := by
  refine ⟨(sameSizes_processWithdrawalRequest computed).1, ?_⟩
  rcases withdrawalRequest_cases computed with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · rfl
  · exact (loadKeptLaws.initiateValidatorExit exited).2
  · exact (loadKept_requestPartialWithdrawal withdrawn).2

/-- A consolidation of two validators keeps the count. -/
theorem loadKept_queueConsolidation {electra : .pectra ≤ fork}
    {sourceIndex : ValidatorIndex} {source : Validator} {targetIndex : ValidatorIndex}
    (computed :
      queueConsolidation config state electra sourceIndex source targetIndex = .ok after) :
    LoadKept state after := by
  refine ⟨(sameSizes_queueConsolidation computed).1, ?_⟩
  obtain ⟨run, rfl⟩ := queueConsolidation_steps computed
  exact (loadKept_setValidator run.writtenOk).2.trans
    (loadKept_computeConsolidationEpochAndUpdateChurn run.churned).2

/-- A withdrawal keeps the count. -/
private theorem loadKept_applyWithdrawal {withdrawal : Withdrawal}
    (computed : applyWithdrawal state withdrawal = .ok after) : LoadKept state after := by
  refine ⟨(sameSizes_applyWithdrawal computed).1, ?_⟩
  obtain ⟨_, ⟨_, _, rfl⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases computed
  · rfl
  · exact (loadKeptLaws.decreaseBalance lowered).2

/-- The expected withdrawals keep the count. -/
private theorem loadKept_applyExpectedWithdrawals {capella : .shapella ≤ fork}
    {expected : ExpectedWithdrawals}
    (computed : applyExpectedWithdrawals state capella expected = .ok after) :
    LoadKept state after := by
  apply applyExpectedWithdrawals_of_setters LoadKept LoadKept.refl LoadKept.trans
    loadKept_applyWithdrawal (computed := computed)
  all_goals exact fun _ _ => LoadKept.of_validators

/-- The withdrawals of a block keep the count. -/
private theorem loadKept_processWithdrawals {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals state capella payload = .ok after) : LoadKept state after :=
  processWithdrawals_of LoadKept (LoadKept.refl _) (fun _ => loadKept_applyExpectedWithdrawals)
    computed

/-- The execution part of a block keeps the count. -/
theorem loadKept_processBlockExecution {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork}
    (computed : processBlockExecution config checks engine state body bellatrix = .ok after) :
    LoadKept state after :=
  processBlockExecution_of_writes LoadKept (LoadKept.refl _) LoadKept.trans
    loadKept_processWithdrawals (fun _ _ => LoadKept.of_validators) computed

/-! ## Steps that raise the count -/

/-- A fold raises the count by at most its length times the bound of each of its steps. -/
private theorem foldlM_registryLoad_le {α ε : Type}
    {step : BeaconState preset fork → α → Except ε (BeaconState preset fork)} {bound : Nat}
    (each : ∀ s x s', step s x = .ok s' → registryLoad s' ≤ registryLoad s + bound) :
    ∀ (items : List α) {state after : BeaconState preset fork},
      items.foldlM step state = .ok after →
        registryLoad after ≤ registryLoad state + bound * items.length := by
  intro items state after computed
  have raised := foldlM_ok_le_add_sum registryLoad (fun _ => bound) each computed
  simpa [Nat.mul_comm] using raised

/-- A pending deposit added to the queue raises the count by one. -/
private theorem registryLoad_addPendingDeposit {electra : .pectra ≤ fork}
    {deposit : PendingDeposit} (computed : addPendingDeposit state electra deposit = .ok after) :
    registryLoad after = registryLoad state + 1 := by
  simp only [addPendingDeposit, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨pending, appended, rfl⟩ := computed
  simp only [registryLoad, electra, ↓reduceDIte, appendWithinLimit_data appended, Array.size_push]
  omega

/-- A new validator raises the count by one. -/
private theorem registryLoad_addValidatorToRegistry {pubkey withdrawalCredentials amount}
    {extras : DepositExtras}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount extras =
      .ok after) :
    registryLoad after = registryLoad state + 1 := by
  have size : after.validators.data.size = state.validators.data.size + 1 := by
    rw [addValidatorToRegistry_validators_eq_push computed, Array.size_push]
  unfold registryLoad
  rw [size, addValidatorToRegistry_pendingDeposits computed]
  omega

/-- From Electra a deposit raises the count by at most two. -/
private theorem applyDepositElectra_registryLoad_le {electra : .pectra ≤ fork}
    {pubkey : Cryptography.Bls.BLSPubkey} {withdrawalCredentials : Bytes32} {amount : Gwei}
    {signature : Cryptography.Bls.BLSSignature}
    (computed : applyDepositElectra config checks state electra pubkey withdrawalCredentials
      amount signature = .ok after) :
    registryLoad after ≤ registryLoad state + 2 := by
  -- A deposit with a new key adds a validator and a pending deposit, so at most two.
  --
  -- A deposit with a known key only adds a pending deposit.
  unfold applyDepositElectra at computed
  split at computed
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, _, computed⟩ := computed
    split at computed
    · simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨_, added, pushed⟩ := computed
      have one := registryLoad_addValidatorToRegistry added
      have two := registryLoad_addPendingDeposit pushed
      omega
    · cases computed
      omega
  · have one := registryLoad_addPendingDeposit (liftAccessor_ok.mp computed)
    omega

/-- Before Electra a deposit raises the count by at most one. -/
private theorem applyPendingDeposit_registryLoad_le (early : ¬ .pectra ≤ fork)
    {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    registryLoad after ≤ registryLoad state + 1 := by
  -- A deposit adds a validator or tops one up.
  have size := (applyPendingDeposit_validators_size_le_and_mem computed).1
  simp only [registryLoad, early, ↓reduceDIte]
  omega

/-- A deposit of a block raises the count by at most one, and from Electra by at most two. -/
private theorem processDeposit_registryLoad_le {before : fork < .hegota} {deposit : Deposit}
    (computed : processDeposit config checks before state deposit = .ok after) :
    registryLoad after ≤ registryLoad state + (if .pectra ≤ fork then 2 else 1) := by
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok computed
  have indexed : LoadKept state { state with eth1DepositIndex := fun _ => next } :=
    LoadKept.of_validators
  rw [← indexed.registryLoad_eq]
  unfold applyDeposit at applied
  split at applied
  · rename_i electra
    simp only [electra, ↓reduceIte]
    exact applyDepositElectra_registryLoad_le applied
  · rename_i early
    simp only [early, ↓reduceIte]
    exact applyPendingDeposit_registryLoad_le early applied

/-- A deposit request of [EIP-6110] adds at most one pending deposit, so at most one to the count.

[EIP-6110]: https://eips.ethereum.org/EIPS/eip-6110#consensus-layer -/
private theorem processDepositRequest_registryLoad_le {electra : .pectra ≤ fork}
    {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) :
    registryLoad after ≤ registryLoad state + 1 := by
  obtain ⟨run, shape⟩ := processDepositRequest_ok computed
  -- The deposit joins the queue, or from PQ a rejected one keeps it.
  have added : (after.pendingDeposits electra).data = (state.pendingDeposits electra).data.push
        ⟨request.pubkey, request.withdrawalCredentials, request.amount, request.signature,
          state.slot⟩ ∨
      .pq ≤ fork ∧ after.pendingDeposits = state.pendingDeposits := by
    subst shape
    exact run.pendingOk.imp id fun ⟨pq, kept⟩ => ⟨pq, funext fun _ => kept⟩
  have validators : after.validators = state.validators := by rw [shape]
  rcases added with pushed | ⟨-, kept⟩
  · simp only [registryLoad, electra, ↓reduceDIte, pushed, validators, Array.size_push]
    omega
  -- From PQ a deposit that its preregistration rejects keeps the queue.
  · simp only [registryLoad, electra, ↓reduceDIte, kept, validators]
    omega

/-- Queueing the excess balance of a validator raises the count by at most one. -/
private theorem queueExcessActiveBalance_registryLoad_le {electra : .pectra ≤ fork}
    {index : ValidatorIndex}
    (computed : queueExcessActiveBalance state electra index = .ok after) :
    registryLoad after ≤ registryLoad state + 1 := by
  obtain ⟨run, rfl⟩ := queueExcessActiveBalance_steps computed
  have validators : run.result.validators = state.validators := by
    rw [run.result_writes]
  simp only [registryLoad, electra, ↓reduceDIte, validators, run.pendingDeposits_result]
  -- With an excess the queue gains one deposit, and without one it stays.
  by_cases above : preset.MIN_ACTIVATION_BALANCE < run.balance
  · simp only [above, ↓reduceIte, appendWithinLimit_data (run.pendingOk above), Array.size_push]
    omega
  · simp only [above, ↓reduceIte]
    omega

/-- A switch to compounding credentials raises the count by at most one. -/
private theorem switchToCompoundingValidator_registryLoad_le {electra : .pectra ≤ fork}
    {index : ValidatorIndex}
    (computed : switchToCompoundingValidator state electra index = .ok after) :
    registryLoad after ≤ registryLoad state + 1 := by
  obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps computed
  have one := (loadKept_setValidator run.switchedOk).registryLoad_eq
  have two : registryLoad run.result ≤ registryLoad run.switched + 1 :=
    queueExcessActiveBalance_registryLoad_le run.queuedOk
  omega

/-- A consolidation request raises the count by at most one. -/
private theorem processConsolidationRequest_registryLoad_le {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after) :
    registryLoad after ≤ registryLoad state + 1 := by
  rcases consolidationRequest_cases computed with
    rfl | ⟨_, _, _, switched⟩ | ⟨_, _, _, _, _, queued⟩
  · omega
  -- It adds at most one when it switches a validator to compounding credentials.
  · exact switchToCompoundingValidator_registryLoad_le switched
  · exact Nat.le_trans (Nat.le_of_eq (loadKept_queueConsolidation queued).registryLoad_eq)
      (Nat.le_add_right _ _)

/-- In Electra and Fulu a payload raises the count by at most its requests.

Only its deposit and consolidation requests count. -/
private theorem processExecutionRequests_registryLoad_le {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (computed : processExecutionRequests config state body electra = .ok after) :
    registryLoad after ≤ registryLoad state +
      ((body.executionRequests electra).deposits.data.size +
        (body.executionRequests electra).consolidations.data.size) := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at computed
  obtain ⟨_, depositsOk, _, withdrawalsOk, consolidationsOk⟩ := computed
  have one := foldlM_registryLoad_le
    (fun _ _ _ ok => processDepositRequest_registryLoad_le ok) _ depositsOk
  have two := (LoadKept.foldlM (fun _ _ _ ok => loadKept_processWithdrawalRequest ok)
    withdrawalsOk).registryLoad_eq
  have three := foldlM_registryLoad_le
    (fun _ _ _ ok => processConsolidationRequest_registryLoad_le ok) _ consolidationsOk
  simp only [Array.length_toList, Nat.one_mul] at one three
  omega

/-- From Gloas the parent payload raises the count by at most its requests.

Only its deposit and consolidation requests count. -/
private theorem processParentExecutionPayload_registryLoad_le {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    registryLoad after ≤ registryLoad state +
      ((body.parentExecutionRequests gloas).deposits.data.size +
        (body.parentExecutionRequests gloas).consolidations.data.size) := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, _, _, exited, validatorRegistrations, builderRegistrations,
      validatorRecords, builderRecords, _, _, settledOk, depositsOk, withdrawalsOk,
      consolidationsOk, buildersOk, exitsOk, -, -, requestedOk, -, final⟩
  · omega
  have zero : LoadKept state settled := by
    rw [settleParentPayment_eq settledOk]
    exact LoadKept.of_validators
  have one := foldlM_registryLoad_le
    (fun _ _ _ ok => processDepositRequest_registryLoad_le ok) _ depositsOk
  have two := (LoadKept.foldlM (fun _ _ _ ok => loadKept_processWithdrawalRequest ok)
    withdrawalsOk).registryLoad_eq
  have three := foldlM_registryLoad_le
    (fun _ _ _ ok => processConsolidationRequest_registryLoad_le ok) _ consolidationsOk
  have four := (LoadKept.foldlM (fun _ _ _ ok => by
    obtain ⟨_, _, rfl⟩ := processBuilderDepositRequest_builders ok
    exact LoadKept.of_validators) buildersOk).registryLoad_eq
  have five := (LoadKept.foldlM (fun _ _ _ ok => by
    obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
    exact LoadKept.of_validators) exitsOk).registryLoad_eq
  -- From PQ the voluntary exits of validators follow the PQ registrations and preregistrations.
  have six : LoadKept exited after := by
    rw [final]
    refine (LoadKept.of_validators (after := { exited with
      validatorPqRegistrations := validatorRegistrations
      builderPqRegistrations := builderRegistrations
      validatorPreregistrations := validatorRecords
      builderPreregistrations := builderRecords })).trans
      ((processParentVoluntaryExits_rel LoadKept LoadKept.refl (fun one two => one.trans two)
        loadKeptLaws.processVoluntaryExitRequest requestedOk).trans ?_)
    exact LoadKept.of_validators
  have seven := zero.registryLoad_eq
  have eight := six.registryLoad_eq
  simp only [Array.length_toList, Nat.one_mul] at one three
  omega

/-- The operations raise the count by at most the deposits, twice from Electra, and the requests.

From Gloas they keep the count. -/
private theorem processOperations_registryLoad_le {body : BeaconBlockBody preset fork}
    {parentSlot : Slot}
    (computed : processOperations config checks state body parentSlot = .ok after) :
    registryLoad after ≤ registryLoad state +
      (if .glamsterdam ≤ fork then 0 else
        (if .pectra ≤ fork then 2 else 1) * blockDepositCount body + blockRequestCount body) := by
  rcases processOperations_cut_of LoadKept LoadKept.refl LoadKept.trans
      loadKept_processProposerSlashing loadKept_processAttesterSlashing loadKept_processAttestation
      loadKeptLaws.processVoluntaryExit loadKeptLaws.processBlsToExecutionChange computed with
    ⟨gloas, same⟩ |
    ⟨early, _, _, changed, before, depositedOk, changes, requestsOk⟩
  · simp only [gloas, ↓reduceIte]
    exact Nat.le_of_eq same.registryLoad_eq
  have deposited := foldlM_registryLoad_le
    (fun _ _ _ ok => processDeposit_registryLoad_le ok) _ depositedOk
  have requested : registryLoad after ≤ registryLoad changed + blockRequestCount body := by
    split at requestsOk
    · rename_i electra
      have range : Fork.pectra ≤ fork ∧ fork < .glamsterdam := ⟨electra, Nat.lt_of_not_le early⟩
      have bound := processExecutionRequests_registryLoad_le requestsOk
      simp only [blockRequestCount, range, and_self, ↓reduceDIte]
      exact bound
    · simp only [pure, Except.pure, Except.ok.injEq] at requestsOk
      subst requestsOk
      omega
  have one := before.registryLoad_eq
  have two := changes.registryLoad_eq
  have preGloas : fork < .glamsterdam := Nat.lt_of_not_le early
  simp only [early, ↓reduceIte, blockDepositCount, preGloas, ↓reduceDIte]
  simp only [Array.length_toList] at deposited
  generalize (if Fork.pectra ≤ fork then 2 else 1) = perDeposit at *
  omega

/-- After the parent payload, the steps before the operations keep the registry size and the queue.
-/
private theorem operationsInput_parented {block : BeaconBlock preset fork}
    {input : BeaconState preset fork}
    (started : OperationsInput config checks engine state block input) :
    ∃ parented, (if gloas : .glamsterdam ≤ fork then
        processParentExecutionPayload config checks state gloas block.body
      else pure state) = .ok parented ∧ LoadKept parented input := by
  obtain ⟨run, rfl⟩ := started.exists_run
  have header : LoadKept run.parented run.headed := by
    obtain ⟨_, _, same⟩ := processBlockHeader_eq run.headedOk
    rw [same]
    exact LoadKept.of_validators
  have execution : LoadKept run.headed run.executed := by
    by_cases bellatrix : .bellatrix ≤ fork
    · exact loadKept_processBlockExecution (run.executedOk bellatrix)
    · rw [run.executedBefore (Nat.lt_of_not_le bellatrix)]
      exact LoadKept.refl _
  have randao : LoadKept run.executed run.revealed := by
    obtain ⟨_, same⟩ := processRandao_eq run.revealedOk
    rw [same]
    exact LoadKept.of_validators
  have eth1 : LoadKept run.revealed run.voted := by
    by_cases early : fork < .hegota
    · obtain ⟨_, _, rest⟩ := processEth1Data_eq (run.votedOk early)
      rw [← rest]
      exact LoadKept.of_validators
    · rw [run.votedSkipped (Nat.le_of_not_lt early)]
      exact LoadKept.refl _
  exact ⟨run.parented, run.parentedStepOk, header.trans (execution.trans (randao.trans eth1))⟩

/-- From Gloas the steps before the operations raise the count by at most the parent requests.

Before Gloas they keep the count. -/
private theorem operationsInput_registryLoad_le {block : BeaconBlock preset fork}
    {input : BeaconState preset fork}
    (started : OperationsInput config checks engine state block input) :
    registryLoad input ≤ registryLoad state +
      (if .glamsterdam ≤ fork then blockRequestCount block.body else 0) := by
  obtain ⟨parented, paidOk, kept⟩ := operationsInput_parented started
  have paid : registryLoad parented ≤ registryLoad state +
      (if .glamsterdam ≤ fork then blockRequestCount block.body else 0) := by
    split at paidOk
    · rename_i gloas
      have notElectra : ¬ (Fork.pectra ≤ fork ∧ fork < .glamsterdam) :=
        fun range => Nat.not_le_of_lt range.2 gloas
      have bound := processParentExecutionPayload_registryLoad_le paidOk
      simp only [gloas, ↓reduceIte, blockRequestCount, notElectra, ↓reduceDIte]
      exact bound
    · cases paidOk
      omega
  have rest := kept.registryLoad_eq
  omega

/-- A block raises the validators plus the pending deposits by at most its bound, at every fork.
-/
theorem processBlock_registryLoad_le {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    registryLoad after ≤ registryLoad state + blockLoadBound block.body := by
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  have one := operationsInput_registryLoad_le (.of_run run.input)
  have two := processOperations_registryLoad_le run.operatedOk
  have three : LoadKept run.operated run.result := run.syncedStep_of LoadKept LoadKept.refl
    fun _ synced => loadKeptLaws.processSyncAggregate synced
  have four := three.registryLoad_eq
  unfold blockLoadBound
  by_cases gloas : .glamsterdam ≤ fork
  · have none : blockDepositCount block.body = 0 := by
      unfold blockDepositCount
      rw [dite_eq_right_iff]
      exact fun below => absurd below (Nat.not_lt.mpr gloas)
    simp only [gloas, ↓reduceIte] at one two
    rw [none, Nat.mul_zero]
    omega
  · simp only [gloas, ↓reduceIte] at one two
    omega

/-- A signed block raises the count by at most the same bound as its block. -/
theorem applySignedBlock_registryLoad_le {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool}
    (computed : applySignedBlock config checks engine state signed validateResult = .ok after) :
    registryLoad after ≤ registryLoad state + blockLoadBound signed.message.body := by
  obtain ⟨run, rfl⟩ := applySignedBlock_steps computed
  exact processBlock_registryLoad_le run.processedOk

/-! ## The registry alone -/

/-- A deposit of a block adds at most one validator. -/
private theorem processDeposit_size_le {before : fork < .hegota} {deposit : Deposit}
    (computed : processDeposit config checks before state deposit = .ok after) :
    after.validators.data.size ≤ state.validators.data.size + 1 := by
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok computed
  rcases applyDeposit_cases applied with rfl | ⟨_, _, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨_, applied⟩
  · exact Nat.le_succ _
  · exact Nat.le_succ _
  · simp [addValidatorToRegistry_validators_eq_push added]
  · exact (applyPendingDeposit_validators_size_le_and_mem applied).1

/-- The operations add at most one validator for each deposit, and none from Gloas. -/
private theorem processOperations_size_le {body : BeaconBlockBody preset fork}
    {parentSlot : Slot}
    (computed : processOperations config checks state body parentSlot = .ok after) :
    after.validators.data.size ≤ state.validators.data.size +
      (if .glamsterdam ≤ fork then 0 else blockDepositCount body) := by
  rcases processOperations_cut_of LoadKept LoadKept.refl LoadKept.trans
      loadKept_processProposerSlashing loadKept_processAttesterSlashing loadKept_processAttestation
      loadKeptLaws.processVoluntaryExit loadKeptLaws.processBlsToExecutionChange computed with
    ⟨gloas, same⟩ |
    ⟨early, _, _, changed, before, depositedOk, changes, requestsOk⟩
  · simp only [gloas, ↓reduceIte]
    exact Nat.le_of_eq same.1
  have deposited :=
    foldlM_validators_size_le (fun _ _ _ ok => processDeposit_size_le ok) depositedOk
  have requested : after.validators.data.size = changed.validators.data.size := by
    split at requestsOk
    · exact (sameSizes_processExecutionRequests requestsOk).1
    · simp only [pure, Except.pure, Except.ok.injEq] at requestsOk
      subst requestsOk
      rfl
  have one := before.1
  have two := changes.1
  have preGloas : fork < .glamsterdam := Nat.lt_of_not_le early
  simp only [early, ↓reduceIte, blockDepositCount, preGloas, ↓reduceDIte]
  simp only [Array.length_toList] at deposited
  omega

/-- A block adds at most one validator for each deposit of the deposit contract that it applies.

From Electra its amount joins the pending deposits.

Deposit requests and consolidation requests add no validator. -/
theorem processBlock_validators_size_le {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    after.validators.data.size ≤ state.validators.data.size + blockDepositCount block.body := by
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  have one := (OperationsInput.of_run run.input).validators_size_eq
  have two := processOperations_size_le run.operatedOk
  have three : LoadKept run.operated run.result := run.syncedStep_of LoadKept LoadKept.refl
    fun _ synced => loadKeptLaws.processSyncAggregate synced
  have four := three.1
  by_cases gloas : .glamsterdam ≤ fork
  · have none : blockDepositCount block.body = 0 := by
      unfold blockDepositCount
      rw [dite_eq_right_iff]
      exact fun below => absurd below (Nat.not_lt.mpr gloas)
    simp only [gloas, ↓reduceIte] at two
    rw [none]
    omega
  · simp only [gloas, ↓reduceIte] at two
    omega

/-- From Gloas, a block adds no validator.

It applies no deposit of the deposit contract, and carries no deposit requests of its own.

It applies those of the payload of its parent, which only queue. -/
theorem processBlock_validators_size_le_of_gloas (gloas : .glamsterdam ≤ fork)
    {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    after.validators.data.size ≤ state.validators.data.size := by
  have grown := processBlock_validators_size_le computed
  have none : blockDepositCount block.body = 0 := by
    unfold blockDepositCount
    exact dite_eq_right_of_eq_false (eq_false (Nat.not_lt_of_le gloas))
  omega

end EthLib.Consensus
