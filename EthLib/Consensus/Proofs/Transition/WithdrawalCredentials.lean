module

public import EthLib.Consensus.Proofs.Transition.Trace
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.Withdrawals
import EthLib.Consensus.Proofs.Transition.WithdrawalAmounts
import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Consensus.Proofs.Transition.ForkVersions
import EthLib.Consensus.Proofs.Transition.UpgradePq

/-!
# Proofs: a validator's withdrawal address is set once

Along slots, epochs, fork upgrades and blocks, a validator's credentials change in two ways only.

A consolidation request turns the `0x01` prefix into the compounding prefix `0x02`.

The Phase 0 beacon chain specification sets `0x01`, §Constants, Withdrawal prefixes.

The Electra beacon chain specification sets `0x02` in the same section.

A signed change in a block turns BLS credentials into an execution address.

So an execution address stays fixed.

Every expected withdrawal of that validator, other than a builder withdrawal, pays it.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib EthLib.Base EthLib.Consensus.Internal EthLib.Cryptography.Bls

section WithdrawalCredentials

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- How the credentials at one position may move, when `P` lists the signed changes. -/
private def CredentialMove (P : Nat → Bytes32 → ExecutionAddress → Prop) (n : Nat)
    (c d : Bytes32) : Prop :=
  d = c ∨ (c[0] = ETH1_ADDRESS_WITHDRAWAL_PREFIX[0] ∧
      d = c.set 0 COMPOUNDING_WITHDRAWAL_PREFIX[0]) ∨
    (c[0] = BLS_WITHDRAWAL_PREFIX[0] ∧ ∃ a, P n c a ∧
      (d = eth1WithdrawalCredentials a ∨
        d = (eth1WithdrawalCredentials a).set 0 COMPOUNDING_WITHDRAWAL_PREFIX[0]))

private theorem eth1_prefix_ne_compounding_prefix :
    ETH1_ADDRESS_WITHDRAWAL_PREFIX[0] ≠ COMPOUNDING_WITHDRAWAL_PREFIX[0] := by decide
private theorem bls_prefix_ne_eth1_prefix :
    BLS_WITHDRAWAL_PREFIX[0] ≠ ETH1_ADDRESS_WITHDRAWAL_PREFIX[0] := by decide
private theorem bls_prefix_ne_compounding_prefix :
    BLS_WITHDRAWAL_PREFIX[0] ≠ COMPOUNDING_WITHDRAWAL_PREFIX[0] := by decide

private theorem CredentialMove.mono {P Q : Nat → Bytes32 → ExecutionAddress → Prop}
    (sub : ∀ n c a, P n c a → Q n c a) {n : Nat} {c d : Bytes32}
    (move : CredentialMove P n c d) : CredentialMove Q n c d := by
  rcases move with move | move | ⟨bls, a, signed, move⟩
  · exact .inl move
  · exact .inr (.inl move)
  · exact .inr (.inr ⟨bls, a, sub _ _ _ signed, move⟩)

private theorem CredentialMove.trans {P : Nat → Bytes32 → ExecutionAddress → Prop} {n : Nat}
    {c d e : Bytes32} (one : CredentialMove P n c d) (two : CredentialMove P n d e) :
    CredentialMove P n c e := by
  rcases one with rfl | ⟨eth1, rfl⟩ | ⟨bls, a, signed, rfl | rfl⟩
  · exact two
  · rcases two with rfl | ⟨again, -⟩ | ⟨again, -⟩
    · exact .inr (.inl ⟨eth1, rfl⟩)
    · exact absurd (by simpa using again.symm) eth1_prefix_ne_compounding_prefix
    · exact absurd (by simpa using again.symm) bls_prefix_ne_compounding_prefix
  · rcases two with rfl | ⟨-, rfl⟩ | ⟨again, -⟩
    · exact .inr (.inr ⟨bls, a, signed, .inl rfl⟩)
    · exact .inr (.inr ⟨bls, a, signed, .inr rfl⟩)
    · exact absurd (again.symm.trans (eth1WithdrawalCredentials_prefix a)) bls_prefix_ne_eth1_prefix
  · rcases two with rfl | ⟨again, -⟩ | ⟨again, -⟩
    · exact .inr (.inr ⟨bls, a, signed, .inr rfl⟩)
    · exact absurd (by simpa using again.symm) eth1_prefix_ne_compounding_prefix
    · exact absurd (by simpa using again.symm) bls_prefix_ne_compounding_prefix

/-- Each validator stays at its position, and its credentials move only as allowed. -/
private def CredentialMoves (P : Nat → Bytes32 → ExecutionAddress → Prop) {f h : Fork}
    (s : BeaconState preset f) (t : BeaconState preset h) : Prop :=
  ∀ (n : Nat) (v : Validator), s.validators.data[n]? = some v →
    ∃ w, t.validators.data[n]? = some w ∧
      CredentialMove P n v.withdrawalCredentials w.withdrawalCredentials

namespace CredentialMoves

variable {P : Nat → Bytes32 → ExecutionAddress → Prop} {s t : BeaconState preset fork}

private theorem of_data {f h : Fork} {s : BeaconState preset f} {t : BeaconState preset h}
    (same : t.validators.data = s.validators.data) : CredentialMoves P s t :=
  fun _ v found => ⟨v, by rw [same]; exact found, .inl rfl⟩

private theorem refl (s : BeaconState preset fork) : CredentialMoves P s s := of_data rfl

private theorem trans {f g h : Fork} {s : BeaconState preset f} {t : BeaconState preset g}
    {u : BeaconState preset h} (one : CredentialMoves P s t) (two : CredentialMoves P t u) :
    CredentialMoves P s u := by
  intro n v found
  obtain ⟨w, read, first⟩ := one n v found
  obtain ⟨x, last, second⟩ := two n w read
  exact ⟨x, last, first.trans second⟩

private theorem mono {Q : Nat → Bytes32 → ExecutionAddress → Prop}
    (sub : ∀ n c a, P n c a → Q n c a) {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (moves : CredentialMoves P s t) : CredentialMoves Q s t :=
  fun n v found =>
    let ⟨w, read, move⟩ := moves n v found
    ⟨w, read, move.mono sub⟩

private theorem of_push {v : Validator}
    (added : t.validators.data = s.validators.data.push v) : CredentialMoves P s t := by
  intro n old found
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  refine ⟨old, ?_, .inl rfl⟩
  simpa [added, Array.getElem?_push, Nat.ne_of_lt inside] using found

private theorem of_setValidatorAt {position : Nat} {old new : Validator}
    (found : getValidatorAt s position = .ok old)
    (set : s.setValidatorAt position new = .ok t)
    (step : CredentialMove P position old.withdrawalCredentials new.withdrawalCredentials) :
    CredentialMoves P s t := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have oldEq : s.validators.data[position] = old := by
    simpa [getValidatorAt, inside] using found
  intro n v read
  by_cases same : position = n
  · subst same
    rw [Array.getElem?_eq_getElem inside, oldEq] at read
    obtain rfl := Option.some.inj read
    exact ⟨new, by
      simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, inside], step⟩
  · refine ⟨v, ?_, .inl rfl⟩
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, same, ↓reduceIte]
    exact read

private theorem of_setValidator {i : ValidatorIndex} {old new : Validator}
    (found : getValidator s i = .ok old) (set : s.setValidator i new = .ok t)
    (step : CredentialMove P i.toNat old.withdrawalCredentials new.withdrawalCredentials) :
    CredentialMoves P s t := by
  rw [setValidator_eq_setValidatorAt] at set
  refine of_setValidatorAt ?_ set step
  obtain ⟨inside, read⟩ := Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)
  simp [getValidatorAt, inside, read]

private theorem of_increaseBalance {i : ValidatorIndex} {d : Gwei}
    (ok : increaseBalance s i d = .ok t) : CredentialMoves P s t :=
  of_data (by rw [increaseBalance_validators ok])

private theorem of_decreaseBalance {i : ValidatorIndex} {d : Gwei}
    (ok : decreaseBalance s i d = .ok t) : CredentialMoves P s t :=
  of_data (by rw [decreaseBalance_validators ok])

private theorem of_initiateValidatorExit {i : ValidatorIndex}
    (ok : initiateValidatorExit config s i = .ok t) : CredentialMoves P s t := by
  obtain ⟨_, found, ⟨_, rfl⟩ | ⟨_, queued, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok ok
  · exact refl _
  · have same := (exitEpochAndUpdateChurnAtFork_validators queue).1
    exact (of_data (t := queued) (by rw [same])).trans
      (of_setValidator ((getValidator_of_validators_eq same i).trans found) set (.inl rfl))

private theorem of_slashValidator {i : ValidatorIndex} {w : Option ValidatorIndex}
    (ok : slashValidator config s i w = .ok t) : CredentialMoves P s t := by
  obtain ⟨run, done⟩ := slashValidator_ok ok
  have cancelled : t.validators = run.whistleblowerPaid.validators := by
    rw [done, run.validators_result]
  exact (of_initiateValidatorExit run.exitedOk).trans <|
    ((of_setValidator run.validatorOk run.markedOk (.inl rfl)).trans
      (by exact of_data rfl)).trans <|
    (of_decreaseBalance run.loweredOk).trans <| (of_increaseBalance run.raisedOk).trans <|
    (of_increaseBalance run.whistleblowerPaidOk).trans (of_data (by rw [cancelled]))

private theorem of_processProposerSlashing {x : ProposerSlashing fork}
    (ok : processProposerSlashing config checks s x = .ok t) : CredentialMoves P s t :=
  of_slashValidator (slashValidator_of_processProposerSlashing ok)

private theorem of_processAttesterSlashing {x : AttesterSlashing preset fork}
    (ok : processAttesterSlashing config checks s x = .ok t) : CredentialMoves P s t :=
  foldlM_slashIfSlashable_rel (CredentialMoves P) refl (fun one two => one.trans two)
    (fun _ _ ok => of_slashValidator ok) (foldlM_slashIfSlashable_of_processAttesterSlashing ok)

private theorem of_processAttestation {x : Attestation preset fork} {p : Slot}
    (ok : processAttestation config checks s p x = .ok t) : CredentialMoves P s t :=
  of_data (by rw [(processAttestation_registry ok).1])

private theorem of_applyPendingDeposit {d : PendingDeposit}
    (ok : applyPendingDeposit config checks s d = .ok t) : CredentialMoves P s t := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact refl _
  · exact of_increaseBalance raised
  · exact of_push (addValidatorToRegistry_validators_eq_push added)

private theorem of_applyDeposit {k : BLSPubkey} {c : Bytes32} {a : Gwei} {g : BLSSignature}
    (ok : applyDeposit config checks s k c a g = .ok t) : CredentialMoves P s t := by
  rcases applyDeposit_cases ok with rfl | ⟨_, _, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨_, ok⟩
  · exact refl _
  · exact of_data rfl
  · exact (of_push (addValidatorToRegistry_validators_eq_push added)).trans (of_data rfl)
  · exact of_applyPendingDeposit ok

private theorem of_processDeposit {before : fork < .hegota} {d : Deposit}
    (ok : processDeposit config checks before s d = .ok t) : CredentialMoves P s t := by
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok ok
  exact (of_data (s := s) (t := { s with eth1DepositIndex := fun _ => next }) rfl).trans
    (of_applyDeposit applied)

private theorem of_requestPartialWithdrawal {electra : .pectra ≤ fork} {i : ValidatorIndex}
    {v : Validator} {a o : Gwei} (ok : requestPartialWithdrawal config s electra i v a o = .ok t) :
    CredentialMoves P s t := by
  rcases requestPartialWithdrawal_steps ok with rfl | ⟨_, _, _, _, _, churned, -, -, rfl⟩
  · exact refl _
  · obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
    exact of_data rfl

private theorem of_processWithdrawalRequest {electra : .pectra ≤ fork} {r : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra r = .ok t) : CredentialMoves P s t := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · exact refl _
  · exact of_initiateValidatorExit exited
  · exact of_requestPartialWithdrawal withdrawn

private theorem of_queueExcessActiveBalance {electra : .pectra ≤ fork} {i : ValidatorIndex}
    (ok : queueExcessActiveBalance s electra i = .ok t) : CredentialMoves P s t := by
  obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes ok
  exact of_data rfl

private theorem of_computeConsolidationEpochAndUpdateChurn {electra : .pectra ≤ fork} {b : Gwei}
    {e : Epoch} (ok : computeConsolidationEpochAndUpdateChurn config s electra b = .ok (t, e)) :
    CredentialMoves P s t := by
  obtain ⟨_, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps ok
  exact of_data rfl

private theorem of_processConsolidationRequest {electra : .pectra ≤ fork}
    {r : ConsolidationRequest} (ok : processConsolidationRequest config s electra r = .ok t) :
    CredentialMoves P s t := by
  rcases consolidationRequest_cases ok with rfl | ⟨i, v, accepted, switched⟩ |
    ⟨_, source, _, _, accepted, queued⟩
  · exact refl _
  · obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switched
    have same : run.validator = v := Option.some.inj
      ((getValidator_eq_ok_iff.mp run.validatorOk).symm.trans accepted.found)
    have eth1 := accepted.valid
    simp only [isValidSwitchToCompoundingRequest, Bool.and_eq_true,
      hasEth1WithdrawalCredential, beq_iff_eq] at eth1
    exact (of_setValidator run.validatorOk run.switchedOk
      (.inr (.inl ⟨by rw [same]; exact eth1.1.1.2, rfl⟩))).trans
      (of_queueExcessActiveBalance run.queuedOk)
  · obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    exact (of_computeConsolidationEpochAndUpdateChurn run.churned).trans <|
      (of_setValidator (old := source) (by exact getValidator_eq_ok_iff.mpr accepted.sourceAt)
        run.writtenOk (.inl rfl)).trans (of_data rfl)

private theorem of_processVoluntaryExitRequest {pq : .pq ≤ fork} {r : VoluntaryExitRequest}
    (ok : processVoluntaryExitRequest config s pq r = .ok t) : CredentialMoves P s t := by
  rcases voluntaryExitRequest_cases ok with rfl | ⟨_, _, -, exited⟩
  · exact refl _
  · exact of_initiateValidatorExit exited

private theorem of_processExecutionRequests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (ok : processExecutionRequests config s body electra = .ok t) : CredentialMoves P s t :=
  processExecutionRequests_step_of (CredentialMoves P) refl (fun one two => one.trans two)
    (fun ok => by
      obtain ⟨_, rfl⟩ := processDepositRequest_ok ok
      exact of_data rfl)
    (fun ok => of_processWithdrawalRequest ok) (fun ok => of_processConsolidationRequest ok) ok

private theorem of_operationsInput {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork}
    (started : OperationsInput config checks engine s block t) : CredentialMoves P s t :=
  BlockInputLaws.walk
    { refl := refl
      trans := fun one two => one.trans two
      parentPayload := fun ok => processParentExecutionPayload_step_of (CredentialMoves P) refl
        (fun one two => one.trans two) (fun _ same => of_data (congrArg (·.data) same))
        (fun ok => of_processWithdrawalRequest ok) (fun ok => of_processConsolidationRequest ok)
        (fun ok => of_processVoluntaryExitRequest ok) ok
      header := fun ok => by
        obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok
        exact of_data rfl
      execution := fun ok => of_data (congrArg (·.data) (processBlockExecution_validators ok))
      randao := fun ok => by
        obtain ⟨_, rfl⟩ := processRandao_eq ok
        exact of_data rfl
      eth1 := fun ok => by
        obtain ⟨_, _, rest⟩ := processEth1Data_eq ok
        exact of_data (by rw [← rest]) } started

/-! ## Epochs -/

private theorem of_updateRegistryEntry {i : Nat}
    (ok : updateRegistryEntry config s i = .ok t) : CredentialMoves P s t := by
  simp only [updateRegistryEntry, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨validator, found, queued, queuedOk, marked, markedOk, ok⟩ := ok
  have set : CredentialMoves P s marked := of_setValidatorAt found markedOk (by
    obtain ⟨_, rfl, -⟩ := queueForActivation_ok queuedOk
    exact .inl rfl)
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, exited⟩ := ok
    exact set.trans (of_initiateValidatorExit exited)
  · simp only [pure, Except.pure, Except.ok.injEq] at ok
    exact ok ▸ set

private theorem of_processRegistryUpdates (ok : processRegistryUpdates config s = .ok t) :
    CredentialMoves P s t := by
  by_cases electra : .pectra ≤ fork
  · refine processRegistryUpdates_invariant_of_electra electra (CredentialMoves P s)
      (fun _ _ state _ _ before ok => before.trans ?_) (refl s) ok
    obtain ⟨_, found, ⟨-, _, -, set⟩ | ⟨-, -, _, -, exited⟩ | ⟨-, -, -, set⟩ | ⟨-, -, -, rfl⟩⟩ :=
      updateRegistryEntryElectra_steps ok
    · exact of_setValidatorAt found set (.inl rfl)
    · exact of_initiateValidatorExit exited
    · exact of_setValidatorAt found set (.inl rfl)
    · exact refl _
  obtain ⟨updated, _, updatedOk, _, activated⟩ :=
    processRegistryUpdates_ok_of_lt_electra (Nat.lt_of_not_le electra) ok
  refine (foldlM_ok_rel (CredentialMoves P) refl (fun one two => one.trans two)
    (fun _ _ _ ok => of_updateRegistryEntry ok) updatedOk).trans
    (foldlM_ok_rel (CredentialMoves P) refl (fun one two => one.trans two)
      (fun _ _ _ ok => ?_) activated)
  simp only [activateValidator, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨_, found, _, _, set⟩ := ok
  exact of_setValidator found set (.inl rfl)

private theorem of_processEffectiveBalanceUpdates
    (ok : processEffectiveBalanceUpdates s = .ok t) : CredentialMoves P s t := by
  refine processEffectiveBalanceUpdates_induction (CredentialMoves P s)
    (fun _ _ _ before ok => before.trans ?_) (refl s) ok
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨_, found, _, _, _, _, set⟩ := ok
  exact of_setValidatorAt found set (.inl rfl)

private theorem of_epochStageEdge {stage : EpochStage}
    (ok : EpochStage.Edge config checks stage s t) : CredentialMoves P s t := by
  cases stage
  case registry => exact of_processRegistryUpdates ok
  case pendingDeposits =>
    simp only [EpochStage.Edge] at ok
    split at ok
    · exact processPendingDeposits_of (CredentialMoves P) refl (fun one two => one.trans two)
        (fun ok => of_applyPendingDeposit ok) (fun _ _ _ => of_data rfl) ok
    · exact ok ▸ refl _
  case effectiveBalances => exact of_processEffectiveBalanceUpdates ok
  all_goals exact of_data (congrArg (·.data) (ok.validators_eq ⟨nofun, nofun, nofun⟩))

private theorem of_processEpoch (ok : processEpoch config checks s = .ok t) :
    CredentialMoves P s t := by
  apply (processEpoch_trace ok).transport (CredentialMoves P) refl (fun a b => a.trans b)
  intro stage _ a b ok
  exact of_epochStageEdge (EpochStage.action_cases.mp ok)

private theorem of_advanceSlot (ok : advanceSlot config checks s = .ok t) :
    CredentialMoves P s t := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  have cached : CredentialMoves P s run.cached := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    rw [cachedEq]
    exact of_data rfl
  have epoched : CredentialMoves P run.cached run.epoched := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
    · exact of_processEpoch epochedOk
    · rw [same]
      exact refl _
  exact cached.trans (epoched.trans (of_data rfl))

/-! ## Upgrades -/

private theorem of_queuePreActivation {electra : .pectra ≤ fork} {i : ValidatorIndex}
    (ok : queuePreActivation s electra i = .ok t) : CredentialMoves P s t := by
  obtain ⟨validator, _, _, _, _, found, -, -, setValidatorOk, rfl⟩ := queuePreActivation_steps ok
  have reset := of_setValidator (P := P) (old := validator) (by exact found) setValidatorOk
    (.inl rfl)
  exact CredentialMoves.trans (by exact of_data rfl) (reset.trans (of_data rfl))

private theorem of_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (ok : upgradeNext config checks pre = .ok post) :
    CredentialMoves P pre.state post.val.state := by
  by_cases early : post.val.fork < .pq
  · exact upgradeNext_rel (CredentialMoves P) (fun one two => one.trans two)
      (fun same => of_data same) of_queuePreActivation of_queueExcessActiveBalance ok early
  -- The upgrade to PQ keeps the credentials of each validator at its position.
  obtain ⟨fork, state⟩ := pre
  cases fork
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨after, upgraded, rfl⟩ := ok
    intro n v found
    obtain ⟨migrated, read, holds⟩ := upgradeToPq_validator upgraded found
    exact ⟨migrated, read, .inl holds.kept.2.2⟩
  all_goals simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
    throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  all_goals obtain ⟨_, -, rfl⟩ := ok
  all_goals exact (early (by dsimp only; decide)).elim

private theorem of_advanceSlotAcross {x y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks x = .ok y) : CredentialMoves P x.state y.state := by
  obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
  exact (of_advanceSlot slotOk).trans (processUpgrades_induction (forked := ⟨x.fork, advanced⟩)
    (property := fun post => CredentialMoves P advanced post.state)
    (fun before ok => before.trans (of_upgradeNext ok)) (refl advanced) upgrades)

end CredentialMoves

/-- A signed change of a body for a validator, under the key that its credentials commit to. -/
private def SignedCredentialChange (config : Config) (checks : SignatureChecks) (root : Root)
    (body : BeaconBlockBody preset fork) (n : Nat) (c : Bytes32) (a : ExecutionAddress) : Prop :=
  ∃ (capella : .shapella ≤ fork ∧ fork < .pq),
    ∃ change ∈ (body.blsToExecutionChanges capella).data.toList,
      change.message.validatorIndex.toNat = n ∧
    change.message.toExecutionAddress = a ∧
    (∀ i : Nat, 1 ≤ i → c[i]? = (Cryptography.Hash.Sha256.hash32
      ⟨change.message.fromBlsPubkey.bytes.toArray⟩)[i]?) ∧
    ∃ domain signingRoot, computeDomain config DOMAIN_BLS_TO_EXECUTION_CHANGE
        (genesisValidatorsRoot := root) = .ok domain ∧
      computeSigningRoot change.message domain = .ok signingRoot ∧
      checks.verify change.message.fromBlsPubkey (bytesOfVector signingRoot)
        change.signature = true

private theorem moves_of_changes {root : Root} {body : BeaconBlockBody preset fork}
    (capella : .shapella ≤ fork ∧ fork < .pq) :
    ∀ {items : List SignedBLSToExecutionChange} {s t : BeaconState preset fork},
      (∀ x ∈ items, x ∈ (body.blsToExecutionChanges capella).data.toList) →
      s.genesisValidatorsRoot = root →
      items.foldlM (processBlsToExecutionChange config checks) s = .ok t →
      CredentialMoves (SignedCredentialChange config checks root body) s t
  | [], s, t, _, _, ok => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok
    exact ok ▸ CredentialMoves.refl s
  | x :: rest, s, t, inside, same, ok => by
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨middle, first, more⟩ := ok
    have frame := (frame_processBlsToExecutionChange first).genesisValidatorsRoot
    refine CredentialMoves.trans ?_ (moves_of_changes capella
      (fun y mem => inside y (List.mem_cons_of_mem _ mem)) (frame.trans same) more)
    obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok first
    refine CredentialMoves.of_setValidator run.validatorOk run.nextOk
      (.inr (.inr ⟨run.blsPrefix, _,
        ⟨capella, x, inside x List.mem_cons_self, rfl, rfl, fun i pos => ?_, run.domain,
          run.signingRoot, same ▸ run.domainOk, run.signingRootOk, run.verified⟩, .inl rfl⟩))
    by_cases small : i < 32
    · have key := run.keyCommitted ⟨i - 1, by omega⟩
      simp only [Nat.sub_add_cancel pos] at key
      rw [Vector.getElem?_eq_getElem small, Vector.getElem?_eq_getElem small, key]
    · rw [Vector.getElem?_eq_none (by omega), Vector.getElem?_eq_none (by omega)]

private theorem moves_of_credentialChanges {root : Root} {body : BeaconBlockBody preset fork}
    {s t : BeaconState preset fork} (same : s.genesisValidatorsRoot = root)
    (ok : body.credentialChanges.toList.foldlM (processBlsToExecutionChange config checks) s =
      .ok t) :
    CredentialMoves (SignedCredentialChange config checks root body) s t := by
  unfold BeaconBlockBody.credentialChanges at ok
  split at ok
  · rename_i capella
    exact moves_of_changes capella (fun _ mem => mem) same ok
  · simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok
    exact ok ▸ CredentialMoves.refl s

/-- What the operations before the changes keep. -/
private def KeptBeforeChanges (P : Nat → Bytes32 → ExecutionAddress → Prop)
    (s t : BeaconState preset fork) : Prop :=
  CredentialMoves P s t ∧ t.genesisValidatorsRoot = s.genesisValidatorsRoot

private theorem keptBeforeChanges_foldlM {P : Nat → Bytes32 → ExecutionAddress → Prop}
    {α ε : Type} {f : BeaconState preset fork → α → Except ε _}
    (each : ∀ s x t, f s x = .ok t → KeptBeforeChanges P s t)
    {items : List α} {s t : BeaconState preset fork} (ok : items.foldlM f s = .ok t) :
    KeptBeforeChanges P s t :=
  foldlM_ok_rel (KeptBeforeChanges P) (fun s => ⟨.refl s, rfl⟩)
    (fun one two => ⟨one.1.trans two.1, two.2.trans one.2⟩) each ok

private theorem moves_of_processBlock {engine : ExecutionEngine preset fork}
    {s t : BeaconState preset fork} {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine s block = .ok t) :
    CredentialMoves (SignedCredentialChange config checks s.genesisValidatorsRoot block.body)
      s t := by
  obtain ⟨blockRun, rfl⟩ := processBlock_ok ok
  have started := OperationsInput.of_run blockRun.input
  have begun := (frame_operationsInput started).genesisValidatorsRoot
  have operated := blockRun.operatedOk
  have tail : CredentialMoves
      (SignedCredentialChange config checks s.genesisValidatorsRoot block.body)
      blockRun.operated blockRun.result := by
    by_cases altair : .altair ≤ fork ∧ fork < .pq
    · obtain ⟨_, synced⟩ := processSyncAggregate_eq (blockRun.syncedOk altair)
      exact .of_data (by rw [BlockRun.result, synced])
    · exact (blockRun.syncedBefore altair) ▸ .refl _
  refine (CredentialMoves.of_operationsInput started).trans (CredentialMoves.trans ?_ tail)
  have front {a b c d : BeaconState preset fork} {p : Slot}
      (proposers : block.body.proposerSlashings.data.toList.foldlM
        (processProposerSlashing config checks) a = .ok b)
      (attesters : block.body.attesterSlashings.data.toList.foldlM
        (processAttesterSlashing config checks) b = .ok c)
      (attestations : block.body.attestations.data.toList.foldlM
        (processAttestation config checks · p ·) c = .ok d) :
      KeptBeforeChanges
        (SignedCredentialChange config checks s.genesisValidatorsRoot block.body) a d := by
    have one := keptBeforeChanges_foldlM
      (P := SignedCredentialChange config checks s.genesisValidatorsRoot block.body)
      (fun _ _ _ ok => ⟨.of_processProposerSlashing ok,
        (frame_processProposerSlashing ok).toFrame.genesisValidatorsRoot⟩) proposers
    have two := keptBeforeChanges_foldlM
      (P := SignedCredentialChange config checks s.genesisValidatorsRoot block.body)
      (fun _ _ _ ok => ⟨.of_processAttesterSlashing ok,
        (frame_processAttesterSlashing ok).toFrame.genesisValidatorsRoot⟩) attesters
    have three := keptBeforeChanges_foldlM
      (P := SignedCredentialChange config checks s.genesisValidatorsRoot block.body)
      (fun _ _ _ ok => ⟨.of_processAttestation ok,
        (frame_processAttestation ok).genesisValidatorsRoot⟩) attestations
    exact ⟨one.1.trans (two.1.trans three.1), three.2.trans (two.2.trans one.2)⟩
  have exits {a b : BeaconState preset fork} (ok : block.body.exits.toList.foldlM
      (processVoluntaryExit config checks) a = .ok b) :
      KeptBeforeChanges
        (SignedCredentialChange config checks s.genesisValidatorsRoot block.body) a b :=
    keptBeforeChanges_foldlM (fun _ _ _ ok =>
      ⟨.of_initiateValidatorExit (processVoluntaryExit_initiates ok),
        (frame_processVoluntaryExit ok).genesisValidatorsRoot⟩) ok
  by_cases gloas : .glamsterdam ≤ fork
  · obtain ⟨run, steps⟩ := processOperations_steps_of_gloas gloas operated
    rw [steps]
    have one := front run.proposerSlashedOk run.attesterSlashedOk run.attestedOk
    have two := exits run.exitedOk
    have three := moves_of_credentialChanges (root := s.genesisValidatorsRoot) (body := block.body)
      (two.2.trans (one.2.trans begun)) run.changedOk
    have four : CredentialMoves
        (SignedCredentialChange config checks s.genesisValidatorsRoot block.body) run.changed
        run.payloadAttested :=
      foldlM_ok_rel (CredentialMoves _) CredentialMoves.refl (fun one two => one.trans two)
        (fun _ _ _ ok => processPayloadAttestation_eq ok ▸ .refl _)
        run.payloadAttestedOk
    exact one.1.trans (two.1.trans (three.trans four))
  · obtain ⟨_, _, _, _, _, exited, changed, -, -, proposers, attesters, attestations, deposits,
      exitsOk, changesOk, requestsOk⟩ :=
      processOperations_preGloas_folds (Nat.lt_of_not_le gloas) operated
    have one := front proposers attesters attestations
    have deposited := keptBeforeChanges_foldlM
      (P := SignedCredentialChange config checks s.genesisValidatorsRoot block.body)
      (fun _ _ _ ok => ⟨.of_processDeposit ok,
        (frame_processDeposit ok).toFrame.genesisValidatorsRoot⟩) deposits
    have two := exits exitsOk
    have three : CredentialMoves
        (SignedCredentialChange config checks s.genesisValidatorsRoot block.body)
        exited changed := by
      unfold processBlsToExecutionChanges at changesOk
      rw [← Array.foldlM_toList] at changesOk
      exact moves_of_credentialChanges (root := s.genesisValidatorsRoot) (body := block.body)
        (two.2.trans (deposited.2.trans (one.2.trans begun))) changesOk
    refine one.1.trans (deposited.1.trans (two.1.trans (three.trans ?_)))
    split at requestsOk
    · exact .of_processExecutionRequests requestsOk
    · cases requestsOk
      exact .refl _

/-- The signed changes that the blocks of a run carry. -/
private def RunCarriesChange {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (n : Nat) (c : Bytes32) (a : ExecutionAddress) : Prop :=
  ∃ (blockFork : Fork) (before after : BeaconState preset blockFork)
    (engine : ExecutionEngine preset blockFork) (block : SignedBeaconBlock preset blockFork)
    (due : upgradeDue config ⟨blockFork, before⟩ = false)
    (ok : applySignedBlock config checks engine before block true = .ok after),
    run.Contains (.block engine block due ok) ∧
      SignedCredentialChange config checks first.state.genesisValidatorsRoot block.message.body
        n c a

private theorem moves_of_run {first last : ForkedBeaconState preset}
    (run : Run config checks first last) :
    CredentialMoves (RunCarriesChange run) first.state last.state := by
  induction run with
  | nil => exact .refl _
  | snoc pre step ih =>
    have before := ih.mono (Q := RunCarriesChange (pre.snoc step)) (by
      rintro n c a ⟨f, b, t, e, k, due, ok, mem, signed⟩
      exact ⟨f, b, t, e, k, due, ok, .earlier mem _, signed⟩)
    refine before.trans ?_
    cases step with
    | slot ok => exact .of_advanceSlotAcross ok
    | block engine signed due ok =>
      obtain ⟨blockRun, same⟩ := applySignedBlock_steps ok
      have held := moves_of_processBlock blockRun.processedOk
      change CredentialMoves _ _ blockRun.result at held
      rw [← same] at held
      refine CredentialMoves.mono (fun n c a change => ?_) held
      exact ⟨_, _, _, engine, signed, due, ok, .last pre _,
        genesisValidatorsRoot_chainSteps pre.chainSteps ▸ change⟩

private theorem moves_of_chainSteps {first last : ForkedBeaconState preset}
    (chain : Relation.ReflTransGen (ChainStep config checks) first last) :
    CredentialMoves (fun _ _ _ => True) first.state last.state := by
  induction chain with
  | refl => exact .refl _
  | tail _ step ih =>
    refine ih.trans ?_
    cases step with
    | slot ok => exact .of_advanceSlotAcross ok
    | block engine signed validateResult ok =>
      obtain ⟨blockRun, same⟩ := applySignedBlock_steps ok
      have held := moves_of_processBlock blockRun.processedOk
      change CredentialMoves _ _ blockRun.result at held
      rw [← same] at held
      exact held.mono (fun _ _ _ _ => trivial)

/-! ## Payments -/

/-- The withdrawal names a builder, or it pays the address of the validator that it names.

That validator has not begun to exit, or its credentials name an address. -/
private def PaysCredentialAddress (s : BeaconState preset fork) (x : Withdrawal) : Prop :=
  (.glamsterdam ≤ fork ∧ isBuilderIndex x.validatorIndex = true) ∨
    ∃ v, getValidator s x.validatorIndex = .ok v ∧
      x.address = credentialAddress v.withdrawalCredentials ∧
      (v.exitEpoch = FAR_FUTURE_EPOCH ∨ hasWithdrawalAddress fork v = true)

private theorem paysCredentialAddress_appendWithdrawal {s : BeaconState preset fork}
    {xs ys : Array Withdrawal} {k m : WithdrawalIndex} {i : ValidatorIndex} {v : Validator}
    {a : Gwei} (found : getValidator s i = .ok v)
    (named : v.exitEpoch = FAR_FUTURE_EPOCH ∨ hasWithdrawalAddress fork v = true)
    (held : ∀ x ∈ xs, PaysCredentialAddress s x)
    (ok : appendWithdrawal xs k i (credentialAddress v.withdrawalCredentials) a = .ok (ys, m)) :
    ∀ x ∈ ys, PaysCredentialAddress s x := by
  simp only [appendWithdrawal, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at ok
  obtain ⟨_, _, rfl, rfl⟩ := ok
  intro x member
  rcases Array.mem_push.mp member with member | rfl
  · exact held x member
  · exact .inr ⟨v, found, rfl, named⟩

private theorem paysCredentialAddress_partials {s : BeaconState preset fork}
    {prior : Array Withdrawal} {epoch : Epoch} {limit : Nat} :
    -- The remaining queue, accumulated withdrawals, next index and processed count.
    ∀ (queue : List PendingPartialWithdrawal) (xs : Array Withdrawal) (next : WithdrawalIndex)
      (processed : Nat) {result : WithdrawalsPart},
    -- Every withdrawal collected so far pays a builder or the validator that it names.
    (∀ x ∈ xs, PaysCredentialAddress s x) →
    -- The loop over the queue succeeds with `result`.
    getPendingPartialWithdrawals.loop s prior epoch limit queue xs next processed = .ok result →
    -- So does every withdrawal of the result.
    ∀ x ∈ result.withdrawals, PaysCredentialAddress s x
  | [], _, _, _, _, held, ok => by
    simp only [getPendingPartialWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact held
  | pending :: rest, _, _, _, _, held, ok => by
    simp only [getPendingPartialWithdrawals.loop] at ok
    split at ok
    · simp only [pure, Except.pure, Except.ok.injEq] at ok
      subst ok
      exact held
    · simp only [bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨_, found, _, _, ok⟩ := ok
      split at ok
      · rename_i eligible
        simp only [bind_ok_iff, liftAccessor_ok] at ok
        obtain ⟨⟨_, _⟩, appended, more⟩ := ok
        -- A partial withdrawal pays only a validator that has not begun to exit.
        simp only [isEligibleForPartialWithdrawals, Bool.and_eq_true, beq_iff_eq] at eligible
        exact paysCredentialAddress_partials rest _ _ _
          (paysCredentialAddress_appendWithdrawal found (.inl eligible.1.1) held appended) more
      · exact paysCredentialAddress_partials rest _ _ _ held ok

private theorem paysCredentialAddress_sweep {s : BeaconState preset fork}
    {prior : Array Withdrawal} {epoch : Epoch} {count limit : Nat} :
    -- The remaining visits, accumulated withdrawals, next index, target and processed count.
    ∀ (visits : Nat) (xs : Array Withdrawal) (next : WithdrawalIndex) (target : ValidatorIndex)
      (processed : Nat) {result : WithdrawalsPart},
    -- Every withdrawal collected so far pays a builder or the validator that it names.
    (∀ x ∈ xs, PaysCredentialAddress s x) →
    -- The sweep loop succeeds with `result`.
    getValidatorsSweepWithdrawals.loop s prior epoch count limit visits xs next target
      processed = .ok result →
    -- So does every withdrawal of the finished sweep.
    ∀ x ∈ result.withdrawals, PaysCredentialAddress s x
  | 0, _, _, _, _, _, held, ok => by
    simp only [getValidatorsSweepWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact held
  | visits + 1, _, _, _, _, _, held, ok => by
    simp only [getValidatorsSweepWithdrawals.loop] at ok
    split at ok
    · simp only [pure, Except.pure, Except.ok.injEq] at ok
      subst ok
      exact held
    · simp only [bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨_, found, _, _, ok⟩ := ok
      split at ok
      · rename_i full
        simp only [bind_ok_iff, liftAccessor_ok] at ok
        obtain ⟨⟨_, _⟩, appended, _, _, more⟩ := ok
        -- The sweep withdraws only from credentials that name an address.
        simp only [isFullyWithdrawableValidator, Bool.and_eq_true] at full
        exact paysCredentialAddress_sweep visits _ _ _ _
          (paysCredentialAddress_appendWithdrawal found (.inr full.1.1) held appended) more
      · split at ok
        · rename_i part
          simp only [bind_ok_iff, liftAccessor_ok] at ok
          obtain ⟨⟨_, _⟩, appended, _, _, more⟩ := ok
          simp only [isPartiallyWithdrawableValidator, Bool.and_eq_true] at part
          exact paysCredentialAddress_sweep visits _ _ _ _
            (paysCredentialAddress_appendWithdrawal found (.inr part.1.1) held appended) more
        · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, exists_eq_left'] at ok
          obtain ⟨_, _, more⟩ := ok
          exact paysCredentialAddress_sweep visits _ _ _ _ held more

/-- Every expected withdrawal names a builder, or pays the credential address of its validator.

That validator has not begun to exit, or its credentials name an address. -/
theorem getExpectedWithdrawals_address
    -- A state at or after Capella.
    {s : BeaconState preset fork} {capella : .shapella ≤ fork}
    -- The state computes its expected withdrawals.
    {expected : ExpectedWithdrawals} (ok : getExpectedWithdrawals s capella = .ok expected) :
    -- Each expected withdrawal is of one of two kinds.
    ∀ x ∈ expected.withdrawals,
      -- Either, from Gloas, the withdrawal names a builder.
      (.glamsterdam ≤ fork ∧ isBuilderIndex x.validatorIndex = true) ∨
      -- Or it pays the address in the credentials of the validator that it names.
      ∃ v, getValidator s x.validatorIndex = .ok v ∧
        x.address = credentialAddress v.withdrawalCredentials ∧
        -- The validator has not begun to exit, or its credentials name an address.
        (v.exitEpoch = FAR_FUTURE_EPOCH ∨ hasWithdrawalAddress fork v = true) := by
  obtain ⟨builders, partials, buildersSweep, sweep, _, _, _, _, _, _, _, _, parts, -, -,
    buildersOk, buildersEmpty, partialsOk, partialsEmpty, buildersSweepOk, buildersSweepEmpty,
    sweepOk⟩ := getExpectedWithdrawals_parts ok
  have fromBuilders : ∀ x ∈ builders, PaysCredentialAddress s x := by
    by_cases gloas : .glamsterdam ≤ fork
    · intro x member
      obtain ⟨_, -, named, -⟩ :=
        getBuilderWithdrawals_pays (buildersOk gloas) x (Array.mem_toList_iff.mpr member)
      exact .inl ⟨gloas, by rw [named]; exact isBuilderIndex_convertBuilderIndexToValidatorIndex _⟩
    · rw [(buildersEmpty (Nat.lt_of_not_le gloas)).1]
      simp
  have fromPartials : ∀ x ∈ partials, PaysCredentialAddress s x := by
    by_cases electra : .pectra ≤ fork
    · have loop := partialsOk electra
      unfold getPendingPartialWithdrawals at loop
      simp only [bind_ok_iff, ensure_ok_iff] at loop
      obtain ⟨_, _, _, _, loopOk⟩ := loop
      exact paysCredentialAddress_partials _ _ _ _ (by simp) loopOk
    · rw [(partialsEmpty (Nat.lt_of_not_le electra)).1]
      simp
  have fromBuildersSweep : ∀ x ∈ buildersSweep, PaysCredentialAddress s x := by
    by_cases gloas : .glamsterdam ≤ fork
    · intro x member
      obtain ⟨k, inside, rfl⟩ := Array.getElem_of_mem member
      obtain ⟨_, _, _, named, -⟩ :=
        getBuildersSweepWithdrawals_pays (buildersSweepOk gloas) k inside
      exact .inl ⟨gloas, by rw [named]; exact isBuilderIndex_convertBuilderIndexToValidatorIndex _⟩
    · rw [(buildersSweepEmpty (Nat.lt_of_not_le gloas)).1]
      simp
  have fromSweep : ∀ x ∈ sweep, PaysCredentialAddress s x := by
    have loop := sweepOk
    unfold getValidatorsSweepWithdrawals at loop
    simp only [bind_ok_iff, ensure_ok_iff] at loop
    obtain ⟨_, _, loopOk⟩ := loop
    exact paysCredentialAddress_sweep _ _ _ _ _ (by simp) loopOk
  intro x member
  rw [parts] at member
  simp only [Array.mem_append] at member
  rcases member with ((member | member) | member) | member
  · exact fromBuilders x member
  · exact fromPartials x member
  · exact fromBuildersSweep x member
  · exact fromSweep x member

/-! ## The result -/

/-- Setting the prefix byte of credentials keeps the address that they hold. -/
theorem credentialAddress_set_zero (credentials : Bytes32) (prefixByte : UInt8) :
    credentialAddress (credentials.set 0 prefixByte) = credentialAddress credentials := by
  ext i hi
  simp [credentialAddress]

private theorem compounding_set (v : Validator) (c : Bytes32)
    (same : v.withdrawalCredentials = c.set 0 COMPOUNDING_WITHDRAWAL_PREFIX[0]) :
    hasCompoundingWithdrawalCredential v = true := by
  simp [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential, same]

/-- A validator with an execution withdrawal credential does not have the BLS prefix. -/
private theorem prefix_ne_bls_of_execution {u : Validator}
    (executes : hasExecutionWithdrawalCredential u = true) :
    u.withdrawalCredentials[0] ≠ BLS_WITHDRAWAL_PREFIX[0] := by
  intro bls
  simp only [hasExecutionWithdrawalCredential, hasEth1WithdrawalCredential,
    hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential, Bool.or_eq_true,
    beq_iff_eq, bls] at executes
  exact executes.elim bls_prefix_ne_eth1_prefix bls_prefix_ne_compounding_prefix

/-- A change of BLS credentials fails for a validator with an execution credential. -/
theorem processBlsToExecutionChange_eq_error_of_execution
    {s : BeaconState preset fork} {signed : SignedBLSToExecutionChange} {w : Validator}
    -- The change names a validator `w` of the state.
    (found : getValidator s signed.message.validatorIndex = .ok w)
    -- That validator has an execution withdrawal credential.
    (executes : hasExecutionWithdrawalCredential w = true) :
    -- The change fails because the credentials are not BLS.
    processBlsToExecutionChange config checks s signed =
      .error (.notBlsCredentials signed.message.validatorIndex) := by
  simp [processBlsToExecutionChange, liftAccessor, found, ensure,
    prefix_ne_bls_of_execution executes, bind, Except.bind, Except.mapError]

/-- Along a run, a validator's credentials change only by compounding or by a signed change. -/
theorem withdrawalCredentials_of_run
    -- The first and last forked states of the run.
    {first last : ForkedBeaconState preset}
    -- A run of slots, epochs, fork upgrades and blocks from `first` to `last`.
    (run : Run config checks first last)
    -- The validator at registry position `n` in the first state.
    {n : Nat} {v : Validator} (found : first.state.validators.data[n]? = some v) :
    -- The validator stays at `n` and its credentials change only in one of three ways.
    ∃ w, last.state.validators.data[n]? = some w ∧
      -- Either the credentials are unchanged.
      (w.withdrawalCredentials = v.withdrawalCredentials ∨
        -- Or the `0x01` prefix became the compounding prefix, and the other bytes stay.
        --
        -- `0x01`: Phase 0 beacon chain specification, §Constants, Withdrawal prefixes.
        --
        -- `0x02`: Electra beacon chain specification, §Constants, Withdrawal prefixes.
        (hasEth1WithdrawalCredential v = true ∧
          w.withdrawalCredentials =
            v.withdrawalCredentials.set 0 COMPOUNDING_WITHDRAWAL_PREFIX[0]) ∨
        -- Or the credentials were BLS, and a block of the run carries a signed change.
        (v.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0] ∧
          ∃ (blockFork : Fork) (before after : BeaconState preset blockFork)
            (engine : ExecutionEngine preset blockFork)
            (block : SignedBeaconBlock preset blockFork)
            (due : upgradeDue config ⟨blockFork, before⟩ = false)
            (ok : applySignedBlock config checks engine before block true = .ok after),
            run.Contains (.block engine block due ok) ∧
            ∃ (capella : .shapella ≤ blockFork ∧ blockFork < .pq),
              ∃ change ∈ (block.message.body.blsToExecutionChanges capella).data.toList,
                -- The change names the validator.
                change.message.validatorIndex.toNat = n ∧
              -- The credentials hold its address, perhaps made compounding later.
              (w.withdrawalCredentials =
                  eth1WithdrawalCredentials change.message.toExecutionAddress ∨
                w.withdrawalCredentials =
                  (eth1WithdrawalCredentials change.message.toExecutionAddress).set 0
                    COMPOUNDING_WITHDRAWAL_PREFIX[0]) ∧
              -- The old credentials commit to the key of the change.
              (∀ i : Nat, 1 ≤ i → v.withdrawalCredentials[i]? =
                (Cryptography.Hash.Sha256.hash32
                  ⟨change.message.fromBlsPubkey.bytes.toArray⟩)[i]?) ∧
              -- The signature of the change verifies under that key, by the checks of the run.
              ∃ domain signingRoot,
                computeDomain config DOMAIN_BLS_TO_EXECUTION_CHANGE
                  (genesisValidatorsRoot := first.state.genesisValidatorsRoot) = .ok domain ∧
                computeSigningRoot change.message domain = .ok signingRoot ∧
                checks.verify change.message.fromBlsPubkey (bytesOfVector signingRoot)
                  change.signature = true)) := by
  obtain ⟨w, read, move⟩ := moves_of_run run n v found
  refine ⟨w, read, ?_⟩
  rcases move with same | ⟨eth1, same⟩ | ⟨bls, a, carried, set⟩
  · exact .inl same
  · exact .inr (.inl ⟨by simp [hasEth1WithdrawalCredential, eth1], same⟩)
  · obtain ⟨f, b, t, e, k, due, ok, member, capella, change, inside, named, target, key,
      signed⟩ := carried
    refine .inr (.inr ⟨bls, f, b, t, e, k, due, ok, member, capella, change, inside,
      named, ?_, key, signed⟩)
    rw [target]
    exact set

/-- Along any chain, an execution withdrawal credential keeps its address. -/
theorem executionWithdrawalAddress_of_chainSteps
    -- The first and last forked states.
    {first last : ForkedBeaconState preset}
    -- Steps of a chain from `first` to `last`.
    (chain : Relation.ReflTransGen (ChainStep config checks) first last)
    -- The validator at registry position `n` in the first state.
    {n : Nat} {v : Validator} (found : first.state.validators.data[n]? = some v)
    -- The validator already has an execution withdrawal credential.
    (executes : hasExecutionWithdrawalCredential v = true) :
    -- The validator still has an execution credential with the same address.
    ∃ w, last.state.validators.data[n]? = some w ∧
      hasExecutionWithdrawalCredential w = true ∧
      credentialAddress w.withdrawalCredentials = credentialAddress v.withdrawalCredentials := by
  obtain ⟨w, read, move⟩ := moves_of_chainSteps chain n v found
  rcases move with same | ⟨-, same⟩ | ⟨bls, -⟩
  · refine ⟨w, read, ?_, by rw [same]⟩
    simpa only [hasExecutionWithdrawalCredential, hasEth1WithdrawalCredential,
      hasCompoundingWithdrawalCredential, same] using executes
  · exact ⟨w, read, by simp [hasExecutionWithdrawalCredential, compounding_set w _ same],
      by rw [same, credentialAddress_set_zero]⟩
  · exact absurd bls (prefix_ne_bls_of_execution executes)

/-- From an execution credential, a later change of BLS credentials for the validator fails. -/
theorem processBlsToExecutionChange_eq_error_of_chainSteps
    -- The first and last forked states.
    {first last : ForkedBeaconState preset}
    -- Steps of a chain from `first` to `last`.
    (chain : Relation.ReflTransGen (ChainStep config checks) first last)
    -- The validator at registry position `n` in the first state.
    {n : Nat} {v : Validator} (found : first.state.validators.data[n]? = some v)
    -- The validator already has an execution withdrawal credential.
    (executes : hasExecutionWithdrawalCredential v = true)
    -- Any signed change of BLS credentials that names validator `n`.
    (signed : SignedBLSToExecutionChange) (named : signed.message.validatorIndex.toNat = n) :
    -- The change fails in the last state because the credentials are not BLS.
    processBlsToExecutionChange config checks last.state signed =
      .error (.notBlsCredentials signed.message.validatorIndex) := by
  obtain ⟨w, read, kept, -⟩ := executionWithdrawalAddress_of_chainSteps chain found executes
  exact processBlsToExecutionChange_eq_error_of_execution
    (getValidator_eq_ok_iff.mpr (named ▸ read)) kept

/-- From an execution credential, later validator withdrawals pay the address of the first state. -/
theorem getExpectedWithdrawals_address_of_chainSteps
    -- The first and last forked states.
    {first last : ForkedBeaconState preset}
    -- Steps of a chain from `first` to `last`.
    (chain : Relation.ReflTransGen (ChainStep config checks) first last)
    -- The validator at registry position `n` in the first state.
    {n : Nat} {v : Validator} (found : first.state.validators.data[n]? = some v)
    -- The validator already has an execution withdrawal credential.
    (executes : hasExecutionWithdrawalCredential v = true)
    -- The last state is at or after Capella.
    (capella : .shapella ≤ last.fork) {expected : ExpectedWithdrawals}
    -- The last state computes its expected withdrawals.
    (ok : getExpectedWithdrawals last.state capella = .ok expected)
    -- The withdrawal belongs to the expected list and names `n`.
    {x : Withdrawal} (member : x ∈ expected.withdrawals) (named : x.validatorIndex.toNat = n)
    -- The withdrawal is not a Gloas builder withdrawal.
    (apart : last.fork < .glamsterdam ∨ isBuilderIndex x.validatorIndex = false) :
    -- The withdrawal pays the validator's execution address of the first state.
    x.address = credentialAddress v.withdrawalCredentials := by
  obtain ⟨w, read, -, sameAddress⟩ :=
    executionWithdrawalAddress_of_chainSteps chain found executes
  rcases getExpectedWithdrawals_address ok x member with ⟨gloas, builder⟩ | ⟨u, located, pays, -⟩
  · rcases apart with early | plain
    · exact absurd gloas (Nat.not_le_of_lt early)
    · rw [plain] at builder
      cases builder
  · have atN := getValidator_eq_ok_iff.mp located
    rw [named, read] at atN
    rw [pays, ← Option.some.inj atN, sameAddress]

/-! ## BLS withdrawal credentials at Heze

[EIP-8365][eip] closes the registry to new validators with BLS withdrawal credentials.

[eip]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8365.md#deposit-processing
-/

/-- The registry positions whose withdrawal credentials start with the BLS prefix. -/
def blsValidatorIndices (s : BeaconState preset fork) : Finset Nat :=
  (Finset.range s.validators.data.size).filter fun i =>
    s.validators.data[i]?.any (fun v => v.withdrawalCredentials[0] == BLS_WITHDRAWAL_PREFIX[0])

/-- A BLS index holds a validator with the prefix `0x00`. -/
theorem mem_blsValidatorIndices {s : BeaconState preset fork} {i : Nat} :
    i ∈ blsValidatorIndices s ↔
      ∃ v, s.validators.data[i]? = some v ∧
        v.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0] := by
  simp only [blsValidatorIndices, Finset.mem_filter, Finset.mem_range, Option.any_eq_true,
    beq_iff_eq]
  exact and_iff_right_of_imp fun ⟨_, found, _⟩ => (Array.getElem?_eq_some_iff.mp found).1

/-- The indices of the BLS-to-execution changes in an accepted block, in order. -/
def Step.blsChangeIndices {x y : ForkedBeaconState preset} : Step config checks x y → List Nat
  | .slot _ => []
  | .block _ signed _ _ =>
    signed.message.body.credentialChanges.toList.map (·.message.validatorIndex.toNat)

variable {s t : BeaconState preset fork}

/-- Without signed changes, only an append could add a BLS index. -/
private theorem CredentialMoves.bls_eq
    (moves : CredentialMoves (fun _ _ _ => False) s t)
    (inside : ∀ i ∈ blsValidatorIndices t, i < s.validators.data.size) :
    blsValidatorIndices s = blsValidatorIndices t := by
  ext i
  by_cases bound : i < s.validators.data.size
  · obtain ⟨w, read, move⟩ := moves i s.validators.data[i] (Array.getElem?_eq_getElem bound)
    simp only [mem_blsValidatorIndices, Array.getElem?_eq_getElem bound, read, Option.some.injEq,
      exists_eq_left']
    rcases move with same | ⟨eth1, compound⟩ | ⟨-, _, impossible, -⟩
    · rw [same]
    · simp [eth1, compound, Ne.symm bls_prefix_ne_eth1_prefix,
        Ne.symm bls_prefix_ne_compounding_prefix]
    · exact impossible.elim
  · exact iff_of_false (fun h => bound (Finset.mem_range.mp (Finset.mem_filter.mp h).1))
      (fun h => bound (inside i h))

private theorem CredentialMoves.bls_eq_of_size
    (moves : CredentialMoves (fun _ _ _ => False) s t)
    (size : t.validators.data.size = s.validators.data.size) :
    blsValidatorIndices s = blsValidatorIndices t :=
  moves.bls_eq fun _ h => size ▸ Finset.mem_range.mp (Finset.mem_filter.mp h).1

/-- From Heze a pending deposit keeps the BLS indices, even when it adds a validator. -/
private theorem blsValidatorIndices_applyPendingDeposit (heze : .hegota ≤ fork)
    {deposit : PendingDeposit} (ok : applyPendingDeposit config checks s deposit = .ok t) :
    blsValidatorIndices s = blsValidatorIndices t := by
  apply CredentialMoves.bls_eq (.of_applyPendingDeposit ok)
  intro i member
  obtain ⟨_, read, bls⟩ := mem_blsValidatorIndices.mp member
  exact (Array.getElem?_eq_some_iff.mp (applyPendingDeposit_blsValidator heze ok read bls)).1

private theorem blsValidatorIndices_of_data (same : t.validators.data = s.validators.data) :
    blsValidatorIndices s = blsValidatorIndices t := by
  unfold blsValidatorIndices
  rw [same]

/-- From Heze an epoch keeps exactly the indices with BLS withdrawal credentials. -/
theorem blsValidatorIndices_processEpoch (heze : .hegota ≤ fork)
    (ok : processEpoch config checks s = .ok t) :
    blsValidatorIndices s = blsValidatorIndices t := by
  apply (processEpoch_trace ok).transport (fun a b => blsValidatorIndices a = blsValidatorIndices b)
    (fun _ => rfl) (fun a b => a.trans b)
  intro stage _ a b action
  have edge := EpochStage.action_cases.mp action
  cases stage
  case registry =>
    exact CredentialMoves.bls_eq_of_size (.of_processRegistryUpdates edge)
      (sameSizes_processRegistryUpdates edge).1
  case effectiveBalances =>
    exact CredentialMoves.bls_eq_of_size (.of_processEffectiveBalanceUpdates edge)
      (sameSizes_processEffectiveBalanceUpdates edge).1
  case pendingDeposits =>
    -- Only this stage can extend the registry.
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact processPendingDeposits_of (fun x y => blsValidatorIndices x = blsValidatorIndices y)
        (fun _ => rfl) (fun x y => x.trans y)
        (fun h => blsValidatorIndices_applyPendingDeposit heze h) (fun _ _ _ => rfl) edge
    · rw [edge]
  all_goals exact blsValidatorIndices_of_data (congrArg (·.data)
    (edge.validators_eq ⟨nofun, nofun, nofun⟩))

private theorem blsValidatorIndices_advanceSlot (heze : .hegota ≤ fork)
    (ok : advanceSlot config checks s = .ok t) :
    blsValidatorIndices s = blsValidatorIndices t := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  have cached : blsValidatorIndices s = blsValidatorIndices run.cached := by
    obtain ⟨_, same⟩ := processSlot_ok run.cachedOk
    rw [same]
    rfl
  refine cached.trans ?_
  change blsValidatorIndices run.cached = blsValidatorIndices run.epoched
  obtain ⟨_, epoch⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · exact blsValidatorIndices_processEpoch heze epoch
  · rw [same]

private theorem blsValidatorIndices_change {signed : SignedBLSToExecutionChange}
    (ok : processBlsToExecutionChange config checks s signed = .ok t) :
    (blsValidatorIndices s).val =
      signed.message.validatorIndex.toNat ::ₘ (blsValidatorIndices t).val := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
  have member : signed.message.validatorIndex.toNat ∈ blsValidatorIndices s :=
    mem_blsValidatorIndices.mpr ⟨_, getValidator_eq_ok_iff.mp run.validatorOk, run.blsPrefix⟩
  -- The write changes the prefix at the named index and leaves every other position alone.
  have erased : blsValidatorIndices run.result =
      (blsValidatorIndices s).erase signed.message.validatorIndex.toNat := by
    obtain ⟨inside, same⟩ := setValidator_ok run.nextOk
    ext i
    rw [Finset.mem_erase, mem_blsValidatorIndices, mem_blsValidatorIndices]
    by_cases eq : signed.message.validatorIndex.toNat = i
    · subst i
      simp [BlsToExecutionChangeRun.result, same, BeaconState.putValidator,
        Serialization.Ssz.RootedForkList.data_set, inside, eth1WithdrawalCredentials_prefix,
        Ne.symm bls_prefix_ne_eth1_prefix]
    · simp [BlsToExecutionChangeRun.result, same, BeaconState.putValidator,
        Serialization.Ssz.RootedForkList.data_set, eq, Ne.symm eq]
  rw [erased, Finset.erase_val, Multiset.cons_erase (show _ ∈ (blsValidatorIndices s).val
    from member)]

private theorem blsValidatorIndices_changes {items : List SignedBLSToExecutionChange}
    (ok : items.foldlM (processBlsToExecutionChange config checks) s = .ok t) :
    (blsValidatorIndices s).val =
      ↑(items.map (·.message.validatorIndex.toNat)) + (blsValidatorIndices t).val := by
  induction items generalizing s with
  | nil =>
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok
    simp [ok]
  | cons item items ih =>
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨_, first, rest⟩ := ok
    rw [blsValidatorIndices_change first, ih rest, List.map_cons, ← Multiset.cons_coe,
      Multiset.cons_add]

private theorem blsValidatorIndices_processBlock {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} (heze : .hegota ≤ fork) (early : fork < .pq)
    (ok : processBlock config checks engine s block = .ok t) :
    (blsValidatorIndices s).val =
      ↑(block.body.credentialChanges.toList.map (·.message.validatorIndex.toNat)) +
        (blsValidatorIndices t).val := by
  obtain ⟨blockRun, rfl⟩ := processBlock_ok ok
  have started := OperationsInput.of_run blockRun.input
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide : Fork.glamsterdam ≤ .hegota) heze
  obtain ⟨ops, operated⟩ := processOperations_steps_of_gloas gloas blockRun.operatedOk
  -- A parent payload can switch execution credentials to compounding, preserving BLS membership.
  have input := CredentialMoves.bls_eq_of_size (.of_operationsInput started)
    started.validators_size_eq
  have keep {α : Type} {f : BeaconState preset fork → α → Except TransitionError _}
      {a b : BeaconState preset fork} {items : List α}
      (each : ∀ x item y, f x item = .ok y → blsValidatorIndices x = blsValidatorIndices y)
      (folded : items.foldlM f a = .ok b) : blsValidatorIndices a = blsValidatorIndices b :=
    foldlM_ok_rel (fun x y => blsValidatorIndices x = blsValidatorIndices y)
      (fun _ => rfl) (fun x y => x.trans y) each folded
  have proposers := keep (fun _ _ _ h => CredentialMoves.bls_eq_of_size
    (.of_processProposerSlashing h) (sameSizes_processProposerSlashing h).1) ops.proposerSlashedOk
  have attesters := keep (fun _ _ _ h => CredentialMoves.bls_eq_of_size
    (.of_processAttesterSlashing h) (sameSizes_processAttesterSlashing h).1) ops.attesterSlashedOk
  have votes := keep (fun _ _ _ h => blsValidatorIndices_of_data
    (congrArg (·.data) (processAttestation_registry h).1)) ops.attestedOk
  have exits := keep (fun _ _ _ h => CredentialMoves.bls_eq_of_size
    (.of_initiateValidatorExit (processVoluntaryExit_initiates h))
    (sameSizes_processVoluntaryExit h).1) ops.exitedOk
  -- The payload votes and sync aggregate leave the registry unchanged.
  have altair : .altair ≤ fork := Nat.le_trans (by decide : Fork.altair ≤ .hegota) heze
  obtain ⟨_, synced⟩ := processSyncAggregate_eq (blockRun.syncedOk ⟨altair, early⟩)
  have tail : blsValidatorIndices blockRun.result = blsValidatorIndices ops.changed := by
    apply blsValidatorIndices_of_data
    rw [BlockRun.result, synced, operated, ops.result_eq_changed]
  rw [input, proposers, attesters, votes, exits, tail]
  exact blsValidatorIndices_changes ops.changedOk

variable {first last : ForkedBeaconState preset}

/-- At Heze the initial BLS indices are the changed ones, each once, plus the final ones. -/
theorem Run.blsValidatorIndices_partition (run : Run config checks first last)
    (heze : .hegota ≤ first.fork) (early : last.fork < .pq) :
    (blsValidatorIndices first.state).val =
      ↑(run.stepList Step.blsChangeIndices) + (blsValidatorIndices last.state).val := by
  induction run with
  | nil => simp [Run.stepList]
  | @snoc middle last pre step ih =>
    have reached : .hegota ≤ middle.fork :=
      Nat.le_trans heze (fork_le_of_chainSteps pre.chainSteps)
    rw [ih (Nat.lt_of_le_of_lt step.chainStep.fork_le early), Run.stepList,
      ← Multiset.coe_add, Multiset.add_assoc]
    cases step with
    | slot ok =>
      -- Heze is the last fork before PQ, so no upgrade can run here.
      obtain ⟨advanced, slot, upgrades⟩ := bind_ok_iff.mp ok
      have stays : last.fork ≤ middle.fork :=
        Nat.le_trans (show last.fork ≤ .hegota from Nat.le_of_lt_succ early) reached
      obtain rfl := processUpgrades_eq_of_fork_le (forked := ⟨middle.fork, advanced⟩) upgrades stays
      simp only [Step.blsChangeIndices, Multiset.coe_nil, Multiset.zero_add,
        blsValidatorIndices_advanceSlot reached slot]
    | block engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact congrArg (_ + ·) (blsValidatorIndices_processBlock reached early blockRun.processedOk)

/-- At Heze the final BLS indices are the initial ones that no BLS-to-execution change names. -/
theorem Run.mem_blsValidatorIndices_last_iff
    -- A run of slots and accepted blocks.
    (run : Run config checks first last)
    -- The deposit guard applies from the start.
    (heze : .hegota ≤ first.fork)
    -- The run ends before the upgrade to PQ.
    (early : last.fork < .pq) (i : Nat) :
    -- The index keeps BLS credentials exactly when it had them and no block changed it.
    i ∈ blsValidatorIndices last.state ↔
      i ∈ blsValidatorIndices first.state ∧ i ∉ run.stepList Step.blsChangeIndices := by
  have partition := run.blsValidatorIndices_partition heze early
  have covers : i ∈ blsValidatorIndices first.state ↔
      i ∈ run.stepList Step.blsChangeIndices ∨ i ∈ blsValidatorIndices last.state := by
    rw [← Finset.mem_val, partition, Multiset.mem_add, Multiset.mem_coe, Finset.mem_val]
  -- The initial set has no repetitions, so a converted index cannot also be final.
  have unique := (blsValidatorIndices first.state).nodup
  rw [partition] at unique
  have apart : i ∈ run.stepList Step.blsChangeIndices → i ∉ blsValidatorIndices last.state :=
    Multiset.disjoint_left.mp (Multiset.disjoint_of_nodup_add unique)
  exact ⟨fun h => ⟨covers.mpr (.inr h), fun changed => apart changed h⟩,
    fun ⟨h, kept⟩ => (covers.mp h).resolve_left kept⟩

/-- At Heze the BLS-to-execution changes name exactly the BLS indices that the run loses. -/
theorem Run.mem_blsChangeIndices_iff
    -- A run of slots and accepted blocks.
    (run : Run config checks first last)
    -- The deposit guard applies from the start.
    (heze : .hegota ≤ first.fork)
    -- The run ends before the upgrade to PQ.
    (early : last.fork < .pq) (i : Nat) :
    -- A block changed the index exactly when it had BLS credentials and lost them.
    i ∈ run.stepList Step.blsChangeIndices ↔
      i ∈ blsValidatorIndices first.state ∧ i ∉ blsValidatorIndices last.state := by
  have covers : i ∈ blsValidatorIndices first.state ↔
      i ∈ run.stepList Step.blsChangeIndices ∨ i ∈ blsValidatorIndices last.state := by
    rw [← Finset.mem_val, run.blsValidatorIndices_partition heze early, Multiset.mem_add,
      Multiset.mem_coe, Finset.mem_val]
  rw [run.mem_blsValidatorIndices_last_iff heze early, not_and_or, not_not]
  exact ⟨fun h => ⟨covers.mpr (.inl h), .inr h⟩,
    fun ⟨h, gone⟩ => gone.resolve_left (not_not.mpr h)⟩

/-- No two accepted BLS-to-execution changes within Heze name the same validator. -/
theorem Run.blsChangeIndices_nodup (run : Run config checks first last)
    (heze : .hegota ≤ first.fork) (early : last.fork < .pq) :
    (run.stepList Step.blsChangeIndices).Nodup := by
  have unique := (blsValidatorIndices first.state).nodup
  rw [run.blsValidatorIndices_partition heze early] at unique
  exact Multiset.coe_nodup.mp (Multiset.nodup_add.mp unique).1

/-- Within Heze the BLS population falls by the number of accepted changes. -/
theorem Run.card_blsValidatorIndices_add_changes (run : Run config checks first last)
    (heze : .hegota ≤ first.fork) (early : last.fork < .pq) :
    (blsValidatorIndices last.state).card + (run.stepList Step.blsChangeIndices).length =
      (blsValidatorIndices first.state).card := by
  rw [Finset.card_def, Finset.card_def, run.blsValidatorIndices_partition heze early,
    Multiset.card_add, Multiset.coe_card, Nat.add_comm]

end WithdrawalCredentials

end EthLib.Consensus
