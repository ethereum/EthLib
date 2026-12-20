module

public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.Withdrawals
import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Consensus.Proofs.Transition.BlockStep
import EthLib.Consensus.Proofs.Transition.EpochParticipation
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.EffectiveFall
import EthLib.Consensus.Proofs.Transition.PendingConsolidations
import EthLib.Consensus.Proofs.Transition.ForkVersions

/-!
# Proofs: a validator's withdrawal address is set once

A run of slots, epochs, fork upgrades and blocks moves a validator's credentials in two ways.

A consolidation request upgrades an execution prefix to the compounding prefix.

A signed change in a block turns BLS credentials into an execution address.

Nothing else writes them, so an execution address stays fixed and receives every later withdrawal.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib EthLib.Base EthLib.Consensus.Internal EthLib.Cryptography.Bls

section WithdrawalCredentials

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- How the credentials at one position may move, when `P` lists the signed changes. -/
private def Move (P : Nat → Bytes32 → ExecutionAddress → Prop) (n : Nat) (c d : Bytes32) : Prop :=
  d = c ∨ (c[0] = ETH1_ADDRESS_WITHDRAWAL_PREFIX[0] ∧
      d = c.set 0 COMPOUNDING_WITHDRAWAL_PREFIX[0]) ∨
    (c[0] = BLS_WITHDRAWAL_PREFIX[0] ∧ ∃ a, P n c a ∧
      (d = eth1WithdrawalCredentials a ∨
        d = (eth1WithdrawalCredentials a).set 0 COMPOUNDING_WITHDRAWAL_PREFIX[0]))

private theorem one_ne_two :
    ETH1_ADDRESS_WITHDRAWAL_PREFIX[0] ≠ COMPOUNDING_WITHDRAWAL_PREFIX[0] := by decide
private theorem zero_ne_one :
    BLS_WITHDRAWAL_PREFIX[0] ≠ ETH1_ADDRESS_WITHDRAWAL_PREFIX[0] := by decide
private theorem zero_ne_two :
    BLS_WITHDRAWAL_PREFIX[0] ≠ COMPOUNDING_WITHDRAWAL_PREFIX[0] := by decide

private theorem Move.mono {P Q : Nat → Bytes32 → ExecutionAddress → Prop}
    (sub : ∀ n c a, P n c a → Q n c a) {n : Nat} {c d : Bytes32} (m : Move P n c d) :
    Move Q n c d := by
  rcases m with m | m | ⟨z, a, p, m⟩
  · exact .inl m
  · exact .inr (.inl m)
  · exact .inr (.inr ⟨z, a, sub _ _ _ p, m⟩)

private theorem Move.trans {P : Nat → Bytes32 → ExecutionAddress → Prop} {n : Nat}
    {c d e : Bytes32} (one : Move P n c d) (two : Move P n d e) : Move P n c e := by
  rcases one with rfl | ⟨p, rfl⟩ | ⟨z, a, signed, rfl | rfl⟩
  · exact two
  · rcases two with rfl | ⟨q, -⟩ | ⟨q, -⟩
    · exact .inr (.inl ⟨p, rfl⟩)
    · exact absurd (by simpa using q.symm) one_ne_two
    · exact absurd (by simpa using q.symm) zero_ne_two
  · rcases two with rfl | ⟨-, rfl⟩ | ⟨q, -⟩
    · exact .inr (.inr ⟨z, a, signed, .inl rfl⟩)
    · exact .inr (.inr ⟨z, a, signed, .inr rfl⟩)
    · exact absurd (q.symm.trans (eth1WithdrawalCredentials_prefix a)) zero_ne_one
  · rcases two with rfl | ⟨q, -⟩ | ⟨q, -⟩
    · exact .inr (.inr ⟨z, a, signed, .inr rfl⟩)
    · exact absurd (by simpa using q.symm) one_ne_two
    · exact absurd (by simpa using q.symm) zero_ne_two

/-- Each validator stays at its position, and its credentials move only as allowed. -/
private def Fix (P : Nat → Bytes32 → ExecutionAddress → Prop) {f h : Fork}
    (s : BeaconState preset f) (t : BeaconState preset h) : Prop :=
  ∀ (n : Nat) (v : Validator), s.validators.data[n]? = some v →
    ∃ w, t.validators.data[n]? = some w ∧
      Move P n v.withdrawalCredentials w.withdrawalCredentials

namespace Fix

variable {P : Nat → Bytes32 → ExecutionAddress → Prop} {s t u : BeaconState preset fork}

private theorem of_data {f h : Fork} {s : BeaconState preset f} {t : BeaconState preset h}
    (same : t.validators.data = s.validators.data) : Fix P s t :=
  fun _ v found => ⟨v, by rw [same]; exact found, .inl rfl⟩

private theorem refl (s : BeaconState preset fork) : Fix P s s := of_data rfl

private theorem trans {f g h : Fork} {s : BeaconState preset f} {t : BeaconState preset g}
    {u : BeaconState preset h} (one : Fix P s t) (two : Fix P t u) : Fix P s u := by
  intro n v found
  obtain ⟨w, read, m⟩ := one n v found
  obtain ⟨x, last, k⟩ := two n w read
  exact ⟨x, last, m.trans k⟩

private theorem mono {Q : Nat → Bytes32 → ExecutionAddress → Prop}
    (sub : ∀ n c a, P n c a → Q n c a) {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (m : Fix P s t) : Fix Q s t := fun n v found =>
  let ⟨w, read, k⟩ := m n v found
  ⟨w, read, k.mono sub⟩

private theorem append {v : Validator}
    (added : t.validators.data = s.validators.data.push v) : Fix P s t := by
  intro n old found
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  refine ⟨old, ?_, .inl rfl⟩
  simpa [added, Array.getElem?_push, Nat.ne_of_lt inside] using found

private theorem setValidatorAt {position : Nat} {old new : Validator}
    (found : getValidatorAt s position = .ok old)
    (set : s.setValidatorAt position new = .ok t)
    (step : Move P position old.withdrawalCredentials new.withdrawalCredentials) : Fix P s t := by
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

private theorem setValidator {i : ValidatorIndex} {old new : Validator}
    (found : getValidator s i = .ok old) (set : s.setValidator i new = .ok t)
    (step : Move P i.toNat old.withdrawalCredentials new.withdrawalCredentials) : Fix P s t := by
  rw [setValidator_eq_setValidatorAt] at set
  refine setValidatorAt ?_ set step
  obtain ⟨inside, read⟩ := Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)
  simp [getValidatorAt, inside, read]

private theorem increase {i : ValidatorIndex} {d : Gwei}
    (ok : increaseBalance s i d = .ok t) : Fix P s t :=
  of_data (by rw [increaseBalance_validators ok])

private theorem decrease {i : ValidatorIndex} {d : Gwei}
    (ok : decreaseBalance s i d = .ok t) : Fix P s t :=
  of_data (by rw [decreaseBalance_validators ok])

private theorem exit {i : ValidatorIndex}
    (ok : initiateValidatorExit config s i = .ok t) : Fix P s t := by
  obtain ⟨_, found, ⟨_, rfl⟩ | ⟨_, queued, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok ok
  · exact refl _
  · have same := (exitEpochAndUpdateChurnAtFork_validators queue).1
    exact (of_data (t := queued) (by rw [same])).trans
      (setValidator ((getValidator_of_validators_eq same i).trans found) set (.inl rfl))

private theorem slash {i : ValidatorIndex} {w : Option ValidatorIndex}
    (ok : slashValidator config s i w = .ok t) : Fix P s t := by
  obtain ⟨run, done⟩ := slashValidator_ok ok
  have cancelled : t.validators = run.whistleblowerPaid.validators := by
    rw [done, run.validators_result]
  exact (exit run.exitedOk).trans <|
    ((setValidator run.validatorOk run.markedOk (.inl rfl)).trans (by exact of_data rfl)).trans <|
    (decrease run.loweredOk).trans <| (increase run.raisedOk).trans <|
    (increase run.whistleblowerPaidOk).trans (of_data (by rw [cancelled]))

private theorem proposer {x : ProposerSlashing}
    (ok : processProposerSlashing config checks s x = .ok t) : Fix P s t :=
  slash (slashValidator_of_processProposerSlashing ok)

private theorem attester {x : AttesterSlashing preset fork}
    (ok : processAttesterSlashing config checks s x = .ok t) : Fix P s t :=
  foldlM_slashIfSlashable_rel (Fix P) refl (fun one two => one.trans two)
    (fun _ _ ok => slash ok) (foldlM_slashIfSlashable_of_processAttesterSlashing ok)

private theorem attestation {x : Attestation preset fork} {p : Slot}
    (ok : processAttestation config checks s p x = .ok t) : Fix P s t :=
  of_data (by rw [(processAttestation_registry ok).1])

private theorem pendingDeposit {d : PendingDeposit}
    (ok : applyPendingDeposit config checks s d = .ok t) : Fix P s t := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact refl _
  · exact increase raised
  · exact append (addValidatorToRegistry_validators_eq_push added)

private theorem applyDeposit {k : BLSPubkey} {c : Bytes32} {a : Gwei} {g : BLSSignature}
    (ok : applyDeposit config checks s k c a g = .ok t) : Fix P s t := by
  rcases applyDeposit_cases ok with rfl | ⟨_, _, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨_, ok⟩
  · exact refl _
  · exact of_data rfl
  · exact (append (addValidatorToRegistry_validators_eq_push added)).trans (of_data rfl)
  · exact pendingDeposit ok

private theorem deposit {d : Deposit}
    (ok : processDeposit config checks s d = .ok t) : Fix P s t := by
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok ok
  exact (of_data (s := s) (t := { s with eth1DepositIndex := next }) rfl).trans
    (applyDeposit applied)

private theorem partialWithdrawal {electra : .pectra ≤ fork} {i : ValidatorIndex} {v : Validator}
    {a o : Gwei} (ok : requestPartialWithdrawal config s electra i v a o = .ok t) : Fix P s t := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at ok
  obtain ⟨_, _, _, _, ok⟩ := ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at ok
    obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := ok
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
    exact of_data rfl
  · cases ok
    exact refl _

private theorem withdrawalRequest {electra : .pectra ≤ fork} {r : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra r = .ok t) : Fix P s t := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · exact refl _
  · exact exit exited
  · exact partialWithdrawal withdrawn

private theorem excess {electra : .pectra ≤ fork} {i : ValidatorIndex}
    (ok : queueExcessActiveBalance s electra i = .ok t) : Fix P s t := by
  obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes ok
  exact of_data rfl

private theorem churn {electra : .pectra ≤ fork} {b : Gwei} {e : Epoch}
    (ok : computeConsolidationEpochAndUpdateChurn config s electra b = .ok (t, e)) :
    Fix P s t := by
  obtain ⟨_, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps ok
  exact of_data rfl

private theorem consolidationRequest {electra : .pectra ≤ fork} {r : ConsolidationRequest}
    (ok : processConsolidationRequest config s electra r = .ok t) : Fix P s t := by
  rcases consolidationRequest_cases ok with rfl | ⟨i, v, accepted, switched⟩ |
    ⟨_, _, _, _, accepted, queued⟩
  · exact refl _
  · obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switched
    have same : run.validator = v := Option.some.inj
      ((getValidator_eq_ok_iff.mp run.validatorOk).symm.trans accepted.found)
    have eth1 := accepted.valid
    simp only [isValidSwitchToCompoundingRequest, Bool.and_eq_true,
      hasEth1WithdrawalCredential, beq_iff_eq] at eth1
    exact (setValidator run.validatorOk run.switchedOk
      (.inr (.inl ⟨by rw [same]; exact eth1.1.1.2, rfl⟩))).trans (excess run.queuedOk)
  · rename_i source _ _
    obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    exact (churn run.churned).trans <| (setValidator (old := source)
      (by exact getValidator_eq_ok_iff.mpr accepted.sourceAt) run.writtenOk (.inl rfl)).trans
      (of_data rfl)

private theorem requests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (ok : processExecutionRequests config s body electra = .ok t) : Fix P s t :=
  processExecutionRequests_step_of (Fix P) refl (fun one two => one.trans two)
    (fun ok => by
      obtain ⟨_, rfl⟩ := processDepositRequest_ok ok
      exact of_data rfl)
    (fun ok => withdrawalRequest ok) (fun ok => consolidationRequest ok) ok

private theorem input {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (started : OperationsInput config checks engine s block t) : Fix P s t :=
  BlockInputLaws.walk
    { refl := refl
      trans := fun one two => one.trans two
      parentPayload := fun ok => processParentExecutionPayload_step_of (Fix P) refl
        (fun one two => one.trans two) (fun _ same => of_data (congrArg (·.data) same))
        (fun ok => withdrawalRequest ok) (fun ok => consolidationRequest ok) ok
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

private theorem entry {i : Nat}
    (ok : updateRegistryEntry config s i = .ok t) : Fix P s t := by
  simp only [updateRegistryEntry, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨validator, found, queued, queuedOk, marked, markedOk, ok⟩ := ok
  have set : Fix P s marked := setValidatorAt found markedOk (by
    obtain ⟨_, rfl, -⟩ := queueForActivation_ok queuedOk
    exact .inl rfl)
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, exited⟩ := ok
    exact set.trans (exit exited)
  · simp only [pure, Except.pure, Except.ok.injEq] at ok
    exact ok ▸ set

private theorem registry (ok : processRegistryUpdates config s = .ok t) : Fix P s t := by
  by_cases electra : .pectra ≤ fork
  · refine processRegistryUpdates_invariant_of_electra electra (Fix P s)
      (fun _ _ state _ _ before ok => before.trans ?_) (refl s) ok
    simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨validator, found, ok⟩ := ok
    split at ok
    · simp only [bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨_, _, set⟩ := ok
      exact setValidatorAt found set (.inl rfl)
    split at ok
    · simp only [bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨_, _, exited⟩ := ok
      exact exit exited
    split at ok
    · rw [liftAccessor_ok] at ok
      exact setValidatorAt found ok (.inl rfl)
    · simp only [pure, Except.pure, Except.ok.injEq] at ok
      exact ok ▸ refl _
  obtain ⟨updated, _, updatedOk, _, activated⟩ :=
    processRegistryUpdates_ok_of_lt_electra (Nat.lt_of_not_le electra) ok
  refine (foldlM_ok_rel (Fix P) refl (fun one two => one.trans two)
    (fun _ _ _ ok => entry ok) updatedOk).trans
    (foldlM_ok_rel (Fix P) refl (fun one two => one.trans two) (fun _ _ _ ok => ?_) activated)
  simp only [activateValidator, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨_, found, _, _, set⟩ := ok
  exact setValidator found set (.inl rfl)

private theorem effective (ok : processEffectiveBalanceUpdates s = .ok t) : Fix P s t := by
  refine processEffectiveBalanceUpdates_induction (Fix P s)
    (fun _ _ _ before ok => before.trans ?_) (refl s) ok
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨_, found, _, _, _, _, set⟩ := ok
  exact setValidatorAt found set (.inl rfl)

private theorem edge {k : EpochStage} (ok : EpochStage.Edge config checks k s t) : Fix P s t := by
  cases k
  case registry => exact registry ok
  case pendingDeposits =>
    simp only [EpochStage.Edge] at ok
    split at ok
    · exact processPendingDeposits_of (Fix P) refl (fun one two => one.trans two)
        (fun ok => pendingDeposit ok) (fun _ _ _ => of_data rfl) ok
    · exact ok ▸ refl _
  case effectiveBalances => exact effective ok
  all_goals exact of_data (congrArg (·.data) (ok.validators_eq ⟨nofun, nofun, nofun⟩))

private theorem epoch (ok : processEpoch config checks s = .ok t) : Fix P s t := by
  apply (processEpoch_trace ok).transport (Fix P) refl (fun a b => a.trans b)
  intro k _ a b ok
  exact edge (EpochStage.action_cases.mp ok)

private theorem slot (ok : advanceSlot config checks s = .ok t) : Fix P s t := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  have one : Fix P s run.cached := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    rw [cachedEq]
    exact of_data rfl
  have two : Fix P run.cached run.epoched := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
    · exact epoch epochedOk
    · rw [same]
      exact refl _
  exact one.trans (two.trans (of_data rfl))

/-! ## Upgrades -/

private theorem preActivation {electra : .pectra ≤ fork} {i : ValidatorIndex}
    (ok : queuePreActivation s electra i = .ok t) : Fix P s t := by
  simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨validator, found, _, -, _, -, _, set₁, _, set₂, rfl⟩ := ok
  obtain ⟨_, rfl⟩ := setBalance_ok set₁
  have reset := setValidator (P := P) (old := validator) (by exact found) set₂ (.inl rfl)
  exact Fix.trans (by exact of_data rfl) (reset.trans (of_data rfl))

private theorem upgrade {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (ok : upgradeNext config checks pre = .ok post) : Fix P pre.state post.val.state :=
  upgradeNext_rel (Fix P) (fun one two => one.trans two) (fun same => of_data same)
    preActivation excess ok

private theorem slotAcross {x y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks x = .ok y) : Fix P x.state y.state := by
  obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
  exact (slot slotOk).trans (processUpgrades_induction (forked := ⟨x.fork, advanced⟩)
    (property := fun post => Fix P advanced post.state)
    (fun before ok => before.trans (upgrade ok)) (refl advanced) upgrades)

end Fix

/-- A signed change of a body for a validator, under the key that its credentials commit to. -/
private def Signed (config : Config) (checks : SignatureChecks) (root : Root)
    (body : BeaconBlockBody preset fork) (n : Nat) (c : Bytes32) (a : ExecutionAddress) : Prop :=
  ∃ (capella : .shapella ≤ fork),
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

private theorem fix_changes {root : Root} {body : BeaconBlockBody preset fork}
    (capella : .shapella ≤ fork) :
    ∀ {items : List SignedBLSToExecutionChange} {s t : BeaconState preset fork},
      (∀ x ∈ items, x ∈ (body.blsToExecutionChanges capella).data.toList) →
      s.genesisValidatorsRoot = root →
      items.foldlM (processBlsToExecutionChange config checks) s = .ok t →
      Fix (Signed config checks root body) s t
  | [], s, t, _, _, ok => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok
    exact ok ▸ Fix.refl s
  | x :: rest, s, t, inside, same, ok => by
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨m, first, more⟩ := ok
    have frame := (frame_processBlsToExecutionChange first).genesisValidatorsRoot
    refine Fix.trans ?_ (fix_changes capella (fun y mem => inside y (List.mem_cons_of_mem _ mem))
      (frame.trans same) more)
    obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok first
    refine Fix.setValidator run.validatorOk run.nextOk (.inr (.inr ⟨run.blsPrefix, _,
      ⟨capella, x, inside x List.mem_cons_self, rfl, rfl, fun i pos => ?_, run.domain,
        run.signingRoot, same ▸ run.domainOk, run.signingRootOk, run.verified⟩, .inl rfl⟩))
    by_cases small : i < 32
    · have key := run.keyCommitted ⟨i - 1, by omega⟩
      simp only [Nat.sub_add_cancel pos] at key
      rw [Vector.getElem?_eq_getElem small, Vector.getElem?_eq_getElem small, key]
    · rw [Vector.getElem?_eq_none (by omega), Vector.getElem?_eq_none (by omega)]

/-- What the operations before the changes keep. -/
private def Pre (P : Nat → Bytes32 → ExecutionAddress → Prop)
    (s t : BeaconState preset fork) : Prop :=
  Fix P s t ∧ t.genesisValidatorsRoot = s.genesisValidatorsRoot

private theorem pre_fold {P : Nat → Bytes32 → ExecutionAddress → Prop} {α ε : Type}
    {f : BeaconState preset fork → α → Except ε _} (each : ∀ s x t, f s x = .ok t → Pre P s t)
    {items : List α} {s t : BeaconState preset fork} (ok : items.foldlM f s = .ok t) : Pre P s t :=
  foldlM_ok_rel (Pre P) (fun s => ⟨.refl s, rfl⟩)
    (fun one two => ⟨one.1.trans two.1, two.2.trans one.2⟩) each ok

private theorem fix_block {engine : ExecutionEngine preset fork} {s t : BeaconState preset fork}
    {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine s block = .ok t) :
    Fix (Signed config checks s.genesisValidatorsRoot block.body) s t := by
  obtain ⟨blockRun, rfl⟩ := processBlock_ok ok
  have started := OperationsInput.of_run blockRun.input
  have begun := (frame_operationsInput started).genesisValidatorsRoot
  have operated := blockRun.operatedOk
  have tail : Fix (Signed config checks s.genesisValidatorsRoot block.body) blockRun.operated
      blockRun.result := by
    by_cases altair : .altair ≤ fork
    · obtain ⟨_, h⟩ := processSyncAggregate_eq (blockRun.syncedOk altair)
      exact .of_data (by rw [BlockRun.result, h])
    · exact (blockRun.result_of_lt_altair (Nat.lt_of_not_le altair)) ▸ .refl _
  refine (Fix.input started).trans (Fix.trans ?_ tail)
  have front {a b c d : BeaconState preset fork} {p : Slot}
      (one : block.body.proposerSlashings.data.toList.foldlM
        (processProposerSlashing config checks) a = .ok b)
      (two : block.body.attesterSlashings.data.toList.foldlM
        (processAttesterSlashing config checks) b = .ok c)
      (three : block.body.attestations.data.toList.foldlM
        (processAttestation config checks · p ·) c = .ok d) :
      Pre (Signed config checks s.genesisValidatorsRoot block.body) a d := by
    have one := pre_fold (P := Signed config checks s.genesisValidatorsRoot block.body)
      (fun _ _ _ ok => ⟨.proposer ok,
        (frame_processProposerSlashing ok).toFrame.genesisValidatorsRoot⟩) one
    have two := pre_fold (P := Signed config checks s.genesisValidatorsRoot block.body)
      (fun _ _ _ ok => ⟨.attester ok,
        (frame_processAttesterSlashing ok).toFrame.genesisValidatorsRoot⟩) two
    have three := pre_fold (P := Signed config checks s.genesisValidatorsRoot block.body)
      (fun _ _ _ ok => ⟨.attestation ok, (frame_processAttestation ok).genesisValidatorsRoot⟩) three
    exact ⟨one.1.trans (two.1.trans three.1), three.2.trans (two.2.trans one.2)⟩
  have exits {a b : BeaconState preset fork} (ok : block.body.voluntaryExits.data.toList.foldlM
      (processVoluntaryExit config checks) a = .ok b) :
      Pre (Signed config checks s.genesisValidatorsRoot block.body) a b :=
    pre_fold (fun _ _ _ ok => ⟨.exit (processVoluntaryExit_initiates ok),
      (frame_processVoluntaryExit ok).genesisValidatorsRoot⟩) ok
  by_cases gloas : .glamsterdam ≤ fork
  · obtain ⟨run, hrun⟩ := processOperations_steps_of_gloas gloas operated
    rw [hrun]
    have one := front run.proposerSlashedOk run.attesterSlashedOk run.attestedOk
    have two := exits run.exitedOk
    have three := fix_changes (root := s.genesisValidatorsRoot) (body := block.body)
      (Nat.le_trans (by decide) gloas) (fun _ mem => mem)
      (two.2.trans (one.2.trans begun)) run.changedOk
    have four : Fix (Signed config checks s.genesisValidatorsRoot block.body) run.changed
        run.payloadAttested :=
      foldlM_ok_rel (Fix _) Fix.refl (fun one two => one.trans two)
        (fun _ _ _ ok => processPayloadAttestation_eq ok ▸ .refl _)
        run.payloadAttestedOk
    exact one.1.trans (two.1.trans (three.trans four))
  · obtain ⟨_, _, _, _, _, exited, changed, -, -, p, a, v, d, e, c, r⟩ :=
      processOperations_preGloas_folds (Nat.lt_of_not_le gloas) operated
    have one := front p a v
    have dep := pre_fold (P := Signed config checks s.genesisValidatorsRoot block.body)
      (fun _ _ _ ok => ⟨.deposit ok, (frame_processDeposit ok).toFrame.genesisValidatorsRoot⟩) d
    have two := exits e
    have three : Fix (Signed config checks s.genesisValidatorsRoot block.body) exited changed := by
      unfold processBlsToExecutionChanges at c
      split at c
      · rename_i capella
        rw [← Array.foldlM_toList] at c
        exact fix_changes (root := s.genesisValidatorsRoot) (body := block.body) capella
          (fun _ mem => mem) (two.2.trans (dep.2.trans (one.2.trans begun))) c
      · simp only [pure, Except.pure, Except.ok.injEq] at c
        exact c ▸ .refl _
    refine one.1.trans (dep.1.trans (two.1.trans (three.trans ?_)))
    split at r
    · exact .requests r
    · cases r
      exact .refl _

/-- The signed changes that the blocks of a run carry. -/
private def Carried {first last : ForkedBeaconState preset} (run : Run config checks first last)
    (n : Nat) (c : Bytes32) (a : ExecutionAddress) : Prop :=
  ∃ (fork : Fork) (before after : BeaconState preset fork) (engine : ExecutionEngine preset fork)
    (block : SignedBeaconBlock preset fork) (due : upgradeDue config ⟨fork, before⟩ = false)
    (ok : applySignedBlock config checks engine before block true = .ok after),
    run.Contains (.block engine block due ok) ∧
      Signed config checks first.state.genesisValidatorsRoot block.message.body n c a

private theorem run_root {first last : ForkedBeaconState preset}
    (run : Run config checks first last) :
    last.state.genesisValidatorsRoot = first.state.genesisValidatorsRoot := by
  induction run with
  | nil => rfl
  | snoc pre step ih => exact (genesisValidatorsRoot_chainStep step.chainStep).trans ih

private theorem fix_run {first last : ForkedBeaconState preset}
    (run : Run config checks first last) : Fix (Carried run) first.state last.state := by
  induction run with
  | nil => exact .refl _
  | snoc pre step ih =>
    have before := ih.mono (Q := Carried (pre.snoc step)) (by
      rintro n c a ⟨f, b, t, e, k, due, ok, mem, signed⟩
      exact ⟨f, b, t, e, k, due, ok, .earlier mem _, signed⟩)
    refine before.trans ?_
    cases step with
    | slot ok => exact .slotAcross ok
    | block engine signed due ok =>
      obtain ⟨blockRun, same⟩ := applySignedBlock_steps ok
      have held := fix_block blockRun.processedOk
      change Fix _ _ blockRun.result at held
      rw [← same] at held
      refine Fix.mono (fun n c a s => ?_) held
      exact ⟨_, _, _, engine, signed, due, ok, .last pre _, run_root pre ▸ s⟩

/-! ## Payments -/

/-- The withdrawal names a builder, or it pays the address of the validator that it names. -/
private def Paid (s : BeaconState preset fork) (x : Withdrawal) : Prop :=
  (.glamsterdam ≤ fork ∧ isBuilderIndex x.validatorIndex = true) ∨
    ∃ v, getValidator s x.validatorIndex = .ok v ∧
      x.address = credentialAddress v.withdrawalCredentials

private theorem paid_append {s : BeaconState preset fork} {xs ys : Array Withdrawal}
    {k m : WithdrawalIndex} {i : ValidatorIndex} {v : Validator} {a : Gwei}
    (found : getValidator s i = .ok v) (held : ∀ x ∈ xs, Paid s x)
    (ok : appendWithdrawal xs k i (credentialAddress v.withdrawalCredentials) a = .ok (ys, m)) :
    ∀ x ∈ ys, Paid s x := by
  simp only [appendWithdrawal, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at ok
  obtain ⟨_, _, rfl, rfl⟩ := ok
  intro x member
  rcases Array.mem_push.mp member with member | rfl
  · exact held x member
  · exact .inr ⟨v, found, rfl⟩

private theorem paid_partials {s : BeaconState preset fork} {prior : Array Withdrawal}
    {epoch : Epoch} {limit : Nat} :
    ∀ (queue : List PendingPartialWithdrawal) (xs : Array Withdrawal) (next : WithdrawalIndex)
      (processed : Nat) {result : WithdrawalsPart},
    (∀ x ∈ xs, Paid s x) →
    getPendingPartialWithdrawals.loop s prior epoch limit queue xs next processed = .ok result →
    ∀ x ∈ result.withdrawals, Paid s x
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
      · simp only [bind_ok_iff, liftAccessor_ok] at ok
        obtain ⟨⟨_, _⟩, appended, more⟩ := ok
        exact paid_partials rest _ _ _ (paid_append found held appended) more
      · exact paid_partials rest _ _ _ held ok

private theorem paid_sweep {s : BeaconState preset fork} {prior : Array Withdrawal}
    {epoch : Epoch} {count limit : Nat} :
    -- The remaining visits, accumulated withdrawals, next index, target and processed count.
    ∀ (visits : Nat) (xs : Array Withdrawal) (next : WithdrawalIndex) (target : ValidatorIndex)
      (processed : Nat) {result : WithdrawalsPart},
    -- Every withdrawal collected before this step already satisfies `Paid`.
    (∀ x ∈ xs, Paid s x) →
    -- The sweep loop succeeds with `result`.
    getValidatorsSweepWithdrawals.loop s prior epoch count limit visits xs next target
      processed = .ok result →
    -- Every withdrawal in the finished sweep satisfies `Paid`.
    ∀ x ∈ result.withdrawals, Paid s x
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
      · simp only [bind_ok_iff, liftAccessor_ok] at ok
        obtain ⟨⟨_, _⟩, appended, _, _, more⟩ := ok
        exact paid_sweep visits _ _ _ _ (paid_append found held appended) more
      · split at ok
        · simp only [bind_ok_iff, liftAccessor_ok] at ok
          obtain ⟨⟨_, _⟩, appended, _, _, more⟩ := ok
          exact paid_sweep visits _ _ _ _ (paid_append found held appended) more
        · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, exists_eq_left'] at ok
          obtain ⟨_, _, more⟩ := ok
          exact paid_sweep visits _ _ _ _ held more

private theorem paid_expected {s : BeaconState preset fork} {capella : .shapella ≤ fork}
    {expected : ExpectedWithdrawals} (ok : getExpectedWithdrawals s capella = .ok expected) :
    ∀ x ∈ expected.withdrawals, Paid s x := by
  unfold getExpectedWithdrawals at ok
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨⟨builders, _, _⟩, buildersOk, ⟨partials, _, _⟩, partialsOk,
    ⟨swept, _, _⟩, sweptOk, ⟨sweep, _, _⟩, sweepOk, _, _, _, _, _, _, _, _, rfl⟩ := ok
  have one : ∀ x ∈ builders, Paid s x := by
    split at buildersOk
    · rename_i gloas
      intro x member
      obtain ⟨_, -, named, -⟩ :=
        getBuilderWithdrawals_pays buildersOk x (Array.mem_toList_iff.mpr member)
      exact .inl ⟨gloas, by rw [named]; exact isBuilderIndex_convertBuilderIndexToValidatorIndex _⟩
    · simp only [Except.ok.injEq, WithdrawalsPart.mk.injEq] at buildersOk
      obtain ⟨rfl, -, -⟩ := buildersOk
      simp
  have two : ∀ x ∈ partials, Paid s x := by
    split at partialsOk
    · unfold getPendingPartialWithdrawals at partialsOk
      simp only [bind_ok_iff, ensure_ok_iff] at partialsOk
      obtain ⟨_, _, _, _, loopOk⟩ := partialsOk
      exact paid_partials _ _ _ _ (by simp) loopOk
    · simp only [Except.ok.injEq, WithdrawalsPart.mk.injEq] at partialsOk
      obtain ⟨rfl, -, -⟩ := partialsOk
      simp
  have three : ∀ x ∈ swept, Paid s x := by
    split at sweptOk
    · rename_i gloas
      intro x member
      obtain ⟨k, inside, rfl⟩ := Array.getElem_of_mem member
      obtain ⟨_, _, _, named, -⟩ := getBuildersSweepWithdrawals_pays sweptOk k inside
      exact .inl ⟨gloas, by rw [named]; exact isBuilderIndex_convertBuilderIndexToValidatorIndex _⟩
    · simp only [Except.ok.injEq, WithdrawalsPart.mk.injEq] at sweptOk
      obtain ⟨rfl, -, -⟩ := sweptOk
      simp
  have four : ∀ x ∈ sweep, Paid s x := by
    unfold getValidatorsSweepWithdrawals at sweepOk
    simp only [bind_ok_iff, ensure_ok_iff] at sweepOk
    obtain ⟨_, _, loopOk⟩ := sweepOk
    exact paid_sweep _ _ _ _ _ (by simp) loopOk
  intro x member
  simp only [Array.mem_append] at member
  rcases member with ((member | member) | member) | member
  · exact one x member
  · exact two x member
  · exact three x member
  · exact four x member

/-! ## The result -/

private theorem set_rest (c : Bytes32) (b : UInt8) (i : Nat) (pos : 1 ≤ i) :
    (c.set 0 b)[i]? = c[i]? := by
  rw [Vector.getElem?_set]
  simp [show ¬ 0 = i by omega]

private theorem set_address (c : Bytes32) (b : UInt8) :
    credentialAddress (c.set 0 b) = credentialAddress c := by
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
  exact executes.elim zero_ne_one zero_ne_two

/-- A validator's withdrawal credentials move along a run only via compounding or a signed change.

The validator stays at its registry position in the final state. -/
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
        -- Or an execution prefix became compounding with bytes 1 to 31 preserved.
        (hasEth1WithdrawalCredential v = true ∧ hasCompoundingWithdrawalCredential w = true ∧
          ∀ i : Nat, 1 ≤ i → w.withdrawalCredentials[i]? = v.withdrawalCredentials[i]?) ∨
        -- Or BLS credentials were set by a valid signed change in a block of the run.
        (v.withdrawalCredentials[0]? = BLS_WITHDRAWAL_PREFIX[0]? ∧
          hasExecutionWithdrawalCredential w = true ∧
          ∃ (fork : Fork) (before after : BeaconState preset fork)
            (engine : ExecutionEngine preset fork) (block : SignedBeaconBlock preset fork)
            (due : upgradeDue config ⟨fork, before⟩ = false)
            (ok : applySignedBlock config checks engine before block true = .ok after),
            run.Contains (.block engine block due ok) ∧
            ∃ (capella : .shapella ≤ fork),
              ∃ change ∈ (block.message.body.blsToExecutionChanges capella).data.toList,
                change.message.validatorIndex.toNat = n ∧
              credentialAddress w.withdrawalCredentials = change.message.toExecutionAddress ∧
              (∀ i : Nat, 1 ≤ i → v.withdrawalCredentials[i]? =
                (Cryptography.Hash.Sha256.hash32
                  ⟨change.message.fromBlsPubkey.bytes.toArray⟩)[i]?) ∧
              ∃ domain signingRoot,
                computeDomain config DOMAIN_BLS_TO_EXECUTION_CHANGE
                  (genesisValidatorsRoot := first.state.genesisValidatorsRoot) = .ok domain ∧
                computeSigningRoot change.message domain = .ok signingRoot ∧
                checks.verify change.message.fromBlsPubkey (bytesOfVector signingRoot)
                  change.signature = true)) := by
  obtain ⟨w, read, move⟩ := fix_run run n v found
  refine ⟨w, read, ?_⟩
  rcases move with same | ⟨eth1, same⟩ | ⟨bls, a, carried, set⟩
  · exact .inl same
  · refine .inr (.inl ⟨by simp [hasEth1WithdrawalCredential, eth1],
      compounding_set w _ same, fun i pos => ?_⟩)
    rw [same, set_rest _ _ _ pos]
  · obtain ⟨f, b, t, e, k, due, ok, member, capella, change, inside, named, target, key,
      signed⟩ := carried
    have facts : hasExecutionWithdrawalCredential w = true ∧
        credentialAddress w.withdrawalCredentials = a := by
      rcases set with set | set
      · refine ⟨?_, by rw [set, credentialAddress_eth1WithdrawalCredentials]⟩
        simp [hasExecutionWithdrawalCredential, hasEth1WithdrawalCredential, set,
          eth1WithdrawalCredentials_prefix]
      · refine ⟨?_, by rw [set, set_address, credentialAddress_eth1WithdrawalCredentials]⟩
        simp [hasExecutionWithdrawalCredential, compounding_set w _ set]
    refine .inr (.inr ⟨?_, facts.1, f, b, t, e, k, due, ok, member, capella, change, inside,
      named, facts.2.trans target.symm, key, signed⟩)
    rw [Vector.getElem?_eq_getElem (by decide), Vector.getElem?_eq_getElem (by decide), bls]

/-- Once a validator has an execution withdrawal credential, any run preserves its address. -/
theorem executionWithdrawalAddress_of_run
    -- The first and last forked states of the run.
    {first last : ForkedBeaconState preset}
    -- A run of slots, epochs, fork upgrades and blocks from `first` to `last`.
    (run : Run config checks first last)
    -- The validator at registry position `n` in the first state.
    {n : Nat} {v : Validator} (found : first.state.validators.data[n]? = some v)
    -- The validator already has an execution withdrawal credential.
    (executes : hasExecutionWithdrawalCredential v = true) :
    -- The validator still has an execution credential with the same address.
    ∃ w, last.state.validators.data[n]? = some w ∧
      hasExecutionWithdrawalCredential w = true ∧
      credentialAddress w.withdrawalCredentials = credentialAddress v.withdrawalCredentials := by
  obtain ⟨w, read, move⟩ := fix_run run n v found
  rcases move with same | ⟨-, same⟩ | ⟨bls, -⟩
  · refine ⟨w, read, ?_, by rw [same]⟩
    simpa only [hasExecutionWithdrawalCredential, hasEth1WithdrawalCredential,
      hasCompoundingWithdrawalCredential, same] using executes
  · exact ⟨w, read, by simp [hasExecutionWithdrawalCredential, compounding_set w _ same],
      by rw [same, set_address]⟩
  · exact absurd bls (prefix_ne_bls_of_execution executes)

/-- After any run from an execution credential, every BLS credential change fails. -/
theorem processBlsToExecutionChange_of_run_execution
    -- The first and last forked states of the run.
    {first last : ForkedBeaconState preset}
    -- A run of slots, epochs, fork upgrades and blocks from `first` to `last`.
    (run : Run config checks first last)
    -- The validator at registry position `n` in the first state.
    {n : Nat} {v : Validator} (found : first.state.validators.data[n]? = some v)
    -- The validator already has an execution withdrawal credential.
    (executes : hasExecutionWithdrawalCredential v = true)
    -- Any signed BLS-to-execution change naming validator `n`.
    (signed : SignedBLSToExecutionChange) (named : signed.message.validatorIndex.toNat = n) :
    -- Processing the change in the last state fails with `notBlsCredentials`.
    processBlsToExecutionChange config checks last.state signed =
      .error (.notBlsCredentials signed.message.validatorIndex) := by
  obtain ⟨w, read, kept, -⟩ := executionWithdrawalAddress_of_run run found executes
  have located : getValidator last.state signed.message.validatorIndex = .ok w :=
    getValidator_eq_ok_iff.mpr (named ▸ read)
  simp [processBlsToExecutionChange, liftAccessor, located, ensure,
    prefix_ne_bls_of_execution kept, bind, Except.bind, Except.mapError]

/-- Every expected validator withdrawal after a run pays the validator's set execution address. -/
theorem expectedWithdrawals_address_of_run
    -- The first and last forked states of the run.
    {first last : ForkedBeaconState preset}
    -- A run of slots, epochs, fork upgrades and blocks from `first` to `last`.
    (run : Run config checks first last)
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
    -- The withdrawal pays the validator's original execution address.
    x.address = credentialAddress v.withdrawalCredentials := by
  obtain ⟨w, read, -, sameAddr⟩ := executionWithdrawalAddress_of_run run found executes
  rcases paid_expected ok x member with ⟨gloas, builder⟩ | ⟨u, located, pays⟩
  · rcases apart with early | plain
    · exact absurd gloas (Nat.not_le_of_lt early)
    · rw [plain] at builder
      cases builder
  · have atN := getValidator_eq_ok_iff.mp located
    rw [named, read] at atN
    rw [pays, ← Option.some.inj atN, sameAddr]

end WithdrawalCredentials

end EthLib.Consensus
