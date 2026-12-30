module

public import EthLib.Consensus.Proofs.Transition.Chain
public import EthLib.Consensus.Proofs.Transition.Committees
public import EthLib.Consensus.Proofs.Transition.PayloadInputs

/-!
# Proofs: activity up to the current epoch plus `MAX_SEED_LOOKAHEAD` stays fixed along a chain

The state transition sets an activation or an exit epoch only after a bound.

That bound is the current epoch plus `MAX_SEED_LOOKAHEAD`.

So each step of a chain keeps which validators are active in each epoch up to that bound.

That holds at every fork except the upgrade to PQ, where each unregistered validator exits.

So along a run that does not cross into PQ, the active sets stay fixed up to the bound of its start.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}

/-! ## Steps that keep activity

A validator is active in an epoch from its activation epoch, up to its exit epoch. -/

/-- A step that never shrinks the registry.

It keeps the slot and activity. -/
def StepKeeps (state after : BeaconState preset fork) : Prop :=
  state.validators.data.size ≤ after.validators.data.size ∧
    ActiveStep state after

theorem StepKeeps.refl (state : BeaconState preset fork) : StepKeeps state state :=
  ⟨Nat.le_refl _, ActiveStep.refl state⟩

theorem StepKeeps.trans {first second third : BeaconState preset fork}
    (one : StepKeeps first second) (two : StepKeeps second third) : StepKeeps first third :=
  ⟨Nat.le_trans one.1 two.1, one.2.trans two.2⟩

private theorem StepKeeps.foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (keeps : ∀ s x s', step s x = .ok s' → StepKeeps s s') {items : List α}
    (computed : items.foldlM step state = .ok after) : StepKeeps state after :=
  foldlM_ok_invariant (StepKeeps state) (fun _ _ _ before ok => before.trans (keeps _ _ _ ok))
    (StepKeeps.refl state) computed

private theorem StepKeeps.of_step (grows : state.validators.data.size ≤ after.validators.data.size)
    (step : ActiveStep state after) : StepKeeps state after :=
  ⟨grows, step⟩

theorem StepKeeps.of_validators
    (validators : after.validators.data = state.validators.data := by rfl)
    (slot : after.slot = state.slot := by rfl) : StepKeeps state after :=
  ⟨Nat.le_of_eq (congrArg Array.size validators).symm,
    ActiveStep.of_validators validators slot⟩

/-! ## Exits start from activity

From Altair, a step also assigns an exit only to a validator that is already activated. -/

/-- Each exit that a step assigns is of a validator whose activation epoch has come at its start. -/
private def ExitsStart {f g : Fork} (state : BeaconState preset f) (after : BeaconState preset g) :
    Prop :=
  ∀ (i : Nat) (v w : Validator), state.validators.data[i]? = some v →
    after.validators.data[i]? = some w → v.exitEpoch = FAR_FUTURE_EPOCH →
      w.exitEpoch ≠ FAR_FUTURE_EPOCH → v.activationEpoch ≤ getCurrentEpoch state

private theorem ExitsStart.of_data {f g : Fork} {state : BeaconState preset f}
    {after : BeaconState preset g}
    (same : after.validators.data = state.validators.data := by rfl) : ExitsStart state after := by
  intro i v w found read far assigned
  rw [same] at read
  obtain rfl := Option.some.inj (found.symm.trans read)
  exact absurd far assigned

/-- A step that keeps the slot, and activity up to the fixed epoch.

From Altair it also starts exits only of activated validators. -/
private def BlockKeeps (state after : BeaconState preset fork) : Prop :=
  StepKeeps state after ∧ (Fork.altair ≤ fork → ExitsStart state after)

private theorem BlockKeeps.refl (state : BeaconState preset fork) : BlockKeeps state state :=
  ⟨StepKeeps.refl state, fun _ => ExitsStart.of_data⟩

private theorem BlockKeeps.trans {first second third : BeaconState preset fork}
    (one : BlockKeeps first second) (two : BlockKeeps second third) : BlockKeeps first third := by
  refine ⟨one.1.trans two.1, fun altair i v w found read far assigned => ?_⟩
  have inside : i < second.validators.data.size :=
    Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp found).1 one.1.1
  obtain ⟨z, middle⟩ : ∃ z, second.validators.data[i]? = some z :=
    ⟨_, Array.getElem?_eq_some_iff.mpr ⟨inside, rfl⟩⟩
  by_cases still : z.exitEpoch = FAR_FUTURE_EPOCH
  · have activated := two.2 altair i z w middle read still assigned
    have epoch : getCurrentEpoch second = getCurrentEpoch first := by
      simp only [getCurrentEpoch, one.1.2.1]
    rw [epoch] at activated
    by_cases late : getCurrentEpoch first = FAR_FUTURE_EPOCH
    · rw [late]
      exact UInt64.le_iff_toNat_le.mpr (by
        have := v.activationEpoch.toNat_lt
        change _ ≤ 18446744073709551615
        omega)
    · have bound := one.1.2.2 (getCurrentEpoch first) (getCurrentEpoch_le_activityFixedEpoch first)
        i
      have secondActive : isActiveAt second (getCurrentEpoch first) i = true := by
        refine isActiveAt_eq_true_iff.mpr ⟨z, middle, ?_⟩
        simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨activated, ?_⟩
        rw [still, UInt64.lt_iff_toNat_lt]
        have := UInt64.toNat_lt (getCurrentEpoch first)
        have ne : (getCurrentEpoch first).toNat ≠ FAR_FUTURE_EPOCH.toNat := fun eq =>
          late (UInt64.toNat_inj.mp eq)
        change _ < 18446744073709551615
        change _ ≠ 18446744073709551615 at ne
        omega
      rw [bound] at secondActive
      obtain ⟨u, found', active⟩ := isActiveAt_eq_true_iff.mp secondActive
      obtain rfl := Option.some.inj (found.symm.trans found')
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
      exact active.1
  · exact one.2 altair i v z found middle far still

/-- An active validator was activated at or before the epoch. -/
theorem activationLe_of_active {v : Validator} {e : Epoch}
    (active : isActiveValidator v e = true) : v.activationEpoch ≤ e := by
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
  exact active.1

namespace Internal

/-- An active validator's activation is before the far-future epoch. -/
theorem assigned_of_active {v : Validator} {epoch : Epoch}
    (active : isActiveValidator v epoch = true) : v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
  intro far
  have less := UInt64.lt_iff_toNat_lt.mp (UInt64.lt_of_le_of_lt active.1 active.2)
  rw [far] at less
  have bound := v.exitEpoch.toNat_lt
  change (2 ^ 64 - 1 : Nat) < v.exitEpoch.toNat at less
  omega

/-- A slashable validator's activation is before the far-future epoch. -/
theorem assigned_of_slashable {v : Validator} {epoch : Epoch}
    (slashable : isSlashableValidator v epoch = true) : v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
  simp only [isSlashableValidator, Bool.and_eq_true, decide_eq_true_eq] at slashable
  intro far
  have less := UInt64.lt_iff_toNat_lt.mp (UInt64.lt_of_le_of_lt slashable.1.2 slashable.2)
  rw [far] at less
  have bound := v.withdrawableEpoch.toNat_lt
  change (2 ^ 64 - 1 : Nat) < v.withdrawableEpoch.toNat at less
  omega

end Internal

/-- A slashable validator was activated at or before the epoch. -/
theorem activationLe_of_slashable {v : Validator} {e : Epoch}
    (slashable : isSlashableValidator v e = true) : v.activationEpoch ≤ e := by
  simp only [isSlashableValidator, Bool.and_eq_true, decide_eq_true_eq] at slashable
  exact slashable.1.2

private theorem BlockKeeps.foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (keeps : ∀ s x s', step s x = .ok s' → BlockKeeps s s') {items : List α}
    (computed : items.foldlM step state = .ok after) : BlockKeeps state after :=
  foldlM_ok_invariant (BlockKeeps state) (fun _ _ _ before ok => before.trans (keeps _ _ _ ok))
    (BlockKeeps.refl state) computed

private theorem BlockKeeps.of_step (grows : state.validators.data.size ≤ after.validators.data.size)
    (step : ActiveStep state after) (validators : after.validators.data = state.validators.data) :
    BlockKeeps state after :=
  ⟨StepKeeps.of_step grows step, fun _ => ExitsStart.of_data validators⟩

private theorem BlockKeeps.of_validators
    (validators : after.validators.data = state.validators.data := by rfl)
    (slot : after.slot = state.slot := by rfl) : BlockKeeps state after :=
  ⟨StepKeeps.of_validators validators slot, fun _ => ExitsStart.of_data validators⟩

/-! ## Mutators -/

private theorem stepKeeps_setValidatorAt {index : Nat} {validator old : Validator}
    (found : getValidatorAt state index = .ok old)
    (same : ∀ epoch ≤ activityFixedEpoch state,
      isActiveValidator validator epoch = isActiveValidator old epoch)
    (set : state.setValidatorAt index validator = .ok after) : StepKeeps state after :=
  StepKeeps.of_step (Nat.le_of_eq (sameSizes_setValidatorAt set).1.symm)
    (activeStep_setValidatorAt found same set)

theorem stepKeeps_setValidator {index : ValidatorIndex} {validator old : Validator}
    (found : getValidator state index = .ok old)
    (same : ∀ epoch ≤ activityFixedEpoch state,
      isActiveValidator validator epoch = isActiveValidator old epoch)
    (set : state.setValidator index validator = .ok after) : StepKeeps state after :=
  stepKeeps_setValidatorAt (by rwa [← getValidator_eq_getValidatorAt]) same
    (by rwa [← setValidator_eq_setValidatorAt])

private theorem stepKeeps_increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) : StepKeeps state after :=
  StepKeeps.of_step (frame_increaseBalance computed).registryGrows
    (activeStep_increaseBalance computed)

theorem stepKeeps_decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state index delta = .ok after) : StepKeeps state after :=
  StepKeeps.of_step (frame_decreaseBalance computed).registryGrows
    (activeStep_decreaseBalance computed)

theorem stepKeeps_initiateValidatorExit {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after) : StepKeeps state after :=
  -- An exit lands at the first epoch an activation may take or later, by the exit queue.
  --
  -- From Electra, the exit queue of [EIP-7251] gives no epoch before that one.
  --
  -- [EIP-7251]: https://eips.ethereum.org/EIPS/eip-7251#specification
  StepKeeps.of_step (frame_initiateValidatorExit computed).registryGrows
    (activeStep_initiateValidatorExit computed)

theorem stepKeeps_slashValidator {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    StepKeeps state after :=
  StepKeeps.of_step (frame_slashValidator computed).registryGrows
    (activeStep_slashValidator computed)

private theorem stepKeeps_addValidatorToRegistry {pubkey : Cryptography.Bls.BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    {extras : DepositExtras}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount extras =
      .ok after) :
    StepKeeps state after :=
  -- A new validator has no activation epoch yet, so it is active in no epoch.
  StepKeeps.of_step (by rw [addValidatorToRegistry_validators_eq_push computed]; simp)
    (activeStep_addValidatorToRegistry computed)

private theorem ExitsStart.setValidatorAt {index : Nat} {validator old : Validator}
    (found : getValidatorAt state index = .ok old)
    (starts : old.exitEpoch = FAR_FUTURE_EPOCH → validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      old.activationEpoch ≤ getCurrentEpoch state)
    (set : state.setValidatorAt index validator = .ok after) : ExitsStart state after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have oldEq : state.validators.data[index] = old := by simpa [getValidatorAt, inside] using found
  intro j v w read later far assigned
  by_cases same : j = index
  · subst same
    obtain rfl : v = old := by simpa [Array.getElem?_eq_getElem inside, oldEq] using read.symm
    obtain rfl : w = validator := by
      simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, inside] using
        later.symm
    exact starts far assigned
  · simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, Ne.symm same, ↓reduceIte] at later
    obtain rfl := Option.some.inj (read.symm.trans later)
    exact absurd far assigned

private theorem blockKeeps_setValidatorAt {index : Nat} {validator old : Validator}
    (found : getValidatorAt state index = .ok old)
    (set : state.setValidatorAt index validator = .ok after)
    (same : ∀ epoch ≤ activityFixedEpoch state,
      isActiveValidator validator epoch = isActiveValidator old epoch)
    (starts : old.exitEpoch = FAR_FUTURE_EPOCH → validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      old.activationEpoch ≤ getCurrentEpoch state) : BlockKeeps state after :=
  ⟨stepKeeps_setValidatorAt found same set, fun _ => ExitsStart.setValidatorAt found starts set⟩

private theorem blockKeeps_setValidator {index : ValidatorIndex} {validator old : Validator}
    (found : getValidator state index = .ok old)
    (set : state.setValidator index validator = .ok after)
    (same : ∀ epoch ≤ activityFixedEpoch state,
      isActiveValidator validator epoch = isActiveValidator old epoch)
    (starts : old.exitEpoch = FAR_FUTURE_EPOCH → validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      old.activationEpoch ≤ getCurrentEpoch state) : BlockKeeps state after :=
  blockKeeps_setValidatorAt (by rwa [← getValidator_eq_getValidatorAt])
    (by rwa [← setValidator_eq_setValidatorAt]) same starts

private theorem blockKeeps_increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) : BlockKeeps state after :=
  ⟨stepKeeps_increaseBalance computed,
    fun _ => ExitsStart.of_data (congrArg (·.data) (increaseBalance_validators computed))⟩

private theorem blockKeeps_decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state index delta = .ok after) : BlockKeeps state after :=
  ⟨stepKeeps_decreaseBalance computed,
    fun _ => ExitsStart.of_data (congrArg (·.data) (decreaseBalance_validators computed))⟩

/-- The exit of a validator that has not started to exit starts at an activated validator. -/
private theorem blockKeeps_initiateValidatorExit {index : ValidatorIndex}
    (active : ∀ v, getValidator state index = .ok v → v.exitEpoch = FAR_FUTURE_EPOCH →
      v.activationEpoch ≤ getCurrentEpoch state)
    (computed : initiateValidatorExit config state index = .ok after) : BlockKeeps state after := by
  refine ⟨stepKeeps_initiateValidatorExit computed, fun _ => ?_⟩
  obtain ⟨old, read, unchanged | ⟨far, queued, exitEpoch, withdrawable, queue, summed, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · rw [unchanged.2]
    exact ExitsStart.of_data
  · have same := (exitQueue_validators_removed queue).1
    have found : getValidatorAt queued index.toNat = .ok old := by
      rw [← getValidator_eq_getValidatorAt]
      exact (getValidator_of_validators_eq same index).trans read
    rw [setValidator_eq_setValidatorAt] at set
    have epoch : getCurrentEpoch queued = getCurrentEpoch state := by
      simp only [getCurrentEpoch, (frame_exitEpochAndUpdateChurnAtFork queue).slot]
    have starts := ExitsStart.setValidatorAt (state := queued) found
      (fun _ _ => epoch ▸ active old read far) set
    intro j v w before after far' assigned
    have moved : queued.validators.data[j]? = some v := by rw [same]; exact before
    rw [← epoch]
    exact starts j v w moved after far' assigned

private theorem ExitsStart.append {validator : Validator}
    (added : after.validators.data = state.validators.data.push validator) :
    ExitsStart state after := by
  intro j a b before later far assigned
  rw [added] at later
  have inside := (Array.getElem?_eq_some_iff.mp before).1
  rw [Array.getElem?_push_lt inside, ← Array.getElem?_eq_getElem inside] at later
  obtain rfl := Option.some.inj (before.symm.trans later)
  exact absurd far assigned

private theorem blockKeeps_addValidatorToRegistry {pubkey : Cryptography.Bls.BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    {extras : DepositExtras}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount extras =
      .ok after) :
    BlockKeeps state after :=
  ⟨stepKeeps_addValidatorToRegistry computed,
    fun _ => ExitsStart.append (addValidatorToRegistry_validators_eq_push computed)⟩

/-- Slashing a validator that has not started to exit starts its exit at an activated validator. -/
private theorem blockKeeps_slashValidator {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (active : ∀ v, getValidator state slashedIndex = .ok v → v.exitEpoch = FAR_FUTURE_EPOCH →
      v.activationEpoch ≤ getCurrentEpoch state)
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    BlockKeeps state after := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  -- Marking the validator slashed keeps its activation and exit epochs.
  refine (blockKeeps_initiateValidatorExit active run.exitedOk).trans <|
    (blockKeeps_setValidator
      (validator := { run.validator with slashed := true, withdrawableEpoch := _ })
      run.validatorOk run.markedOk (fun _ _ => rfl)
      (fun far assigned => absurd far assigned)).trans <|
    (BlockKeeps.of_validators :
      BlockKeeps run.marked { run.marked with slashings := run.slashings }).trans <|
    (blockKeeps_decreaseBalance run.loweredOk).trans <|
    (blockKeeps_increaseBalance run.raisedOk).trans <|
    (blockKeeps_increaseBalance run.whistleblowerPaidOk).trans ?_
  rw [done, run.result_writes]
  exact BlockKeeps.refl _

/-! ## Deposits -/

private theorem blockKeeps_applyPendingDeposit {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    BlockKeeps state after := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact BlockKeeps.refl _
  · exact blockKeeps_increaseBalance raised
  · exact blockKeeps_addValidatorToRegistry added

private theorem blockKeeps_applyDepositElectra {electra : .pectra ≤ fork}
    {pubkey : Cryptography.Bls.BLSPubkey} {withdrawalCredentials : Bytes32} {amount : Gwei}
    {signature : Cryptography.Bls.BLSSignature}
    (computed : applyDepositElectra config checks state electra pubkey withdrawalCredentials
      amount signature = .ok after) :
    BlockKeeps state after := by
  unfold applyDepositElectra at computed
  split at computed
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, _, computed⟩ := computed
    split at computed
    · simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨_, added, pushed⟩ := computed
      obtain ⟨_, rfl⟩ := addPendingDeposit_eq pushed
      exact (blockKeeps_addValidatorToRegistry added).trans BlockKeeps.of_validators
    · cases computed
      exact BlockKeeps.refl _
  · obtain ⟨_, rfl⟩ := addPendingDeposit_eq (liftAccessor_ok.mp computed)
    exact BlockKeeps.of_validators

private theorem blockKeeps_processDeposit {before : fork < .hegota} {deposit : Deposit}
    (computed : processDeposit config checks before state deposit = .ok after) :
    BlockKeeps state after := by
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok computed
  refine (BlockKeeps.of_validators (state := state)
    (after := { state with eth1DepositIndex := fun _ => next })).trans ?_
  unfold applyDeposit at applied
  split at applied
  · exact blockKeeps_applyDepositElectra applied
  · exact blockKeeps_applyPendingDeposit applied

theorem stepKeeps_processDeposit {before : fork < .hegota} {deposit : Deposit}
    (computed : processDeposit config checks before state deposit = .ok after) :
    StepKeeps state after :=
  (blockKeeps_processDeposit computed).1

/-! ## Requests of the execution layer -/

private theorem blockKeeps_processDepositRequest {electra : .pectra ≤ fork}
    {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) :
    BlockKeeps state after := by
  obtain ⟨_, rfl⟩ := processDepositRequest_ok computed
  exact BlockKeeps.of_validators

private theorem blockKeeps_requestPartialWithdrawal {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {validator : Validator} {amount owed : Gwei}
    (computed : requestPartialWithdrawal config state electra index validator amount owed =
      .ok after) :
    BlockKeeps state after := by
  rcases requestPartialWithdrawal_steps computed with rfl | ⟨_, _, _, _, _, churned, -, -, rfl⟩
  · exact BlockKeeps.refl _
  · obtain ⟨-, validators, -⟩ := computeExitEpochAndUpdateChurn_earliest churned
    exact BlockKeeps.of_validators (by rw [validators])
      (frame_computeExitEpochAndUpdateChurn churned).slot

private theorem blockKeeps_processWithdrawalRequest {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    BlockKeeps state after := by
  rcases withdrawalRequest_cases computed with rfl | ⟨_, _, accepted, exited⟩ |
    ⟨_, _, _, _, withdrawn⟩
  · exact BlockKeeps.refl _
  · refine blockKeeps_initiateValidatorExit (fun v read _ => ?_) exited
    rw [getValidator_eq_ok_iff.mpr accepted.found] at read
    obtain rfl := Except.ok.inj read
    -- The request is accepted only for a validator that is active.
    exact activationLe_of_active (isActiveValidator_of_canRequestWithdrawal accepted.allowed)
  · exact blockKeeps_requestPartialWithdrawal withdrawn

private theorem blockKeeps_processVoluntaryExitRequest {pq : .pq ≤ fork}
    {request : VoluntaryExitRequest}
    (computed : processVoluntaryExitRequest config state pq request = .ok after) :
    BlockKeeps state after := by
  rcases voluntaryExitRequest_cases computed with rfl | ⟨_, _, accepted, exited⟩
  · exact BlockKeeps.refl _
  · refine blockKeeps_initiateValidatorExit (fun v read _ => ?_) exited
    rw [getValidator_eq_ok_iff.mpr accepted.found] at read
    obtain rfl := Except.ok.inj read
    -- The request is accepted only for a validator that is active.
    exact activationLe_of_active (isActiveValidator_of_canRequestWithdrawal accepted.allowed)

private theorem blockKeeps_queueExcessActiveBalance {electra : .pectra ≤ fork}
    {index : ValidatorIndex}
    (computed : queueExcessActiveBalance state electra index = .ok after) :
    BlockKeeps state after := by
  obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes computed
  exact BlockKeeps.of_validators

/-- Compounding credentials keep the activation and the exit epoch. -/
private theorem blockKeeps_switchToCompoundingValidator {electra : .pectra ≤ fork}
    {index : ValidatorIndex}
    (computed : switchToCompoundingValidator state electra index = .ok after) :
    BlockKeeps state after := by
  obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps computed
  exact (blockKeeps_setValidator run.validatorOk run.switchedOk (fun _ _ => by rfl)
    (fun far assigned => absurd far assigned)).trans
    (blockKeeps_queueExcessActiveBalance run.queuedOk)

/-- A consolidation from Electra takes effect after the current epoch plus `MAX_SEED_LOOKAHEAD`. -/
private theorem consolidationEpoch_lt {electra : .pectra ≤ fork} {balance : Gwei}
    {churned : BeaconState preset fork} {epoch : Epoch}
    (computed :
      computeConsolidationEpochAndUpdateChurn config state electra balance = .ok (churned, epoch)) :
    (getCurrentEpoch state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < epoch.toNat := by
  -- The consolidation queue of [EIP-7251] gives no epoch before the first one of an activation.
  --
  -- [EIP-7251]: https://eips.ethereum.org/EIPS/eip-7251#specification
  have early := (computeConsolidationEpochAndUpdateChurn_first computed).1
  omega

/-- The source of a consolidation had not started to exit, and exits after the fixed epoch. -/
private theorem blockKeeps_queueConsolidation
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    {sourceIndex : ValidatorIndex} {source : Validator} {targetIndex : ValidatorIndex}
    -- The source is the validator at its index.
    (found : state.validators.data[sourceIndex.toNat]? = some source)
    -- The source has no assigned exit.
    (far : source.exitEpoch = FAR_FUTURE_EPOCH)
    -- The source is active in the current epoch.
    (active : isActiveValidator source (getCurrentEpoch state) = true)
    -- Queueing the consolidation takes `state` to `after`.
    (computed :
      queueConsolidation config state electra sourceIndex source targetIndex = .ok after) :
    -- The step keeps the slot and activity, and from Altair starts exits of activated ones only.
    BlockKeeps state after := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps computed
  have later := consolidationEpoch_lt run.churned
  refine BlockKeeps.trans BlockKeeps.of_validators ((blockKeeps_setValidator
    (by exact getValidator_eq_ok_iff.mpr found) run.writtenOk (fun _ le => ?_)
    (fun _ _ => activationLe_of_active active)).trans BlockKeeps.of_validators)
  exact isActiveValidator_eq_of_exit rfl far (activityFixedEpoch_lt_of_toNat_lt later) le

private theorem blockKeeps_processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after) :
    BlockKeeps state after := by
  rcases consolidationRequest_cases computed with
    rfl | ⟨_, _, _, switched⟩ | ⟨_, _, _, _, accepted, queued⟩
  · exact BlockKeeps.refl _
  · exact blockKeeps_switchToCompoundingValidator switched
  -- The source had not started to exit.
  · exact blockKeeps_queueConsolidation accepted.sourceAt accepted.sourceStays
      accepted.sourceActive queued

private theorem blockKeeps_processExecutionRequests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (computed : processExecutionRequests config state body electra = .ok after) :
    BlockKeeps state after := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at computed
  obtain ⟨_, depositsOk, _, withdrawalsOk, consolidationsOk⟩ := computed
  exact (BlockKeeps.foldlM (fun _ _ _ ok => blockKeeps_processDepositRequest ok)
    depositsOk).trans <|
    (BlockKeeps.foldlM (fun _ _ _ ok => blockKeeps_processWithdrawalRequest ok)
      withdrawalsOk).trans <|
    BlockKeeps.foldlM (fun _ _ _ ok => blockKeeps_processConsolidationRequest ok) consolidationsOk

theorem stepKeeps_processExecutionRequests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (computed : processExecutionRequests config state body electra = .ok after) :
    StepKeeps state after :=
  (blockKeeps_processExecutionRequests computed).1

/-! ## Withdrawals and the execution part of a block -/

private theorem blockKeeps_applyWithdrawal {withdrawal : Withdrawal}
    (computed : applyWithdrawal state withdrawal = .ok after) : BlockKeeps state after := by
  obtain ⟨_, ⟨_, _, rfl⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases computed
  · exact BlockKeeps.of_validators
  · exact blockKeeps_decreaseBalance lowered

private theorem blockKeeps_applyExpectedWithdrawals {capella : .shapella ≤ fork}
    {expected : ExpectedWithdrawals}
    (computed : applyExpectedWithdrawals state capella expected = .ok after) :
    BlockKeeps state after := by
  exact applyExpectedWithdrawals_of BlockKeeps BlockKeeps.refl (fun one two => one.trans two)
    (fun ok => blockKeeps_applyWithdrawal ok)
    (fun frame validators => BlockKeeps.of_validators (congrArg (·.data) validators) frame.slot)
    computed

private theorem blockKeeps_processWithdrawals {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals state capella payload = .ok after) : BlockKeeps state after :=
  processWithdrawals_of BlockKeeps (BlockKeeps.refl _)
    (fun _ => blockKeeps_applyExpectedWithdrawals) computed

private theorem blockKeeps_processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    (computed : processBlsToExecutionChange config checks state signed = .ok after) :
    BlockKeeps state after := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok computed
  have found := run.validatorOk
  have set := run.nextOk
  exact blockKeeps_setValidator found set (fun _ _ => by simp only [isActiveValidator])
    (fun far assigned => absurd far assigned)

theorem stepKeeps_processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    (computed : processBlsToExecutionChange config checks state signed = .ok after) :
    StepKeeps state after :=
  (blockKeeps_processBlsToExecutionChange computed).1

private theorem blockKeeps_processBuilderDepositRequest {gloas : .glamsterdam ≤ fork}
    {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    BlockKeeps state after := by
  obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders computed
  exact BlockKeeps.of_validators

private theorem blockKeeps_processBuilderExitRequest {gloas : .glamsterdam ≤ fork}
    {request : BuilderExitRequest}
    (computed : processBuilderExitRequest config state gloas request = .ok after) :
    BlockKeeps state after := by
  rcases processBuilderExitRequest_cases computed with rfl | ⟨_, _, _, _, _, exited⟩
  · exact BlockKeeps.refl _
  · simp only [initiateBuilderExit, bind_ok_iff] at exited
    obtain ⟨_, _, _, _, set⟩ := exited
    obtain ⟨_, rfl⟩ := setBuilder_ok set
    exact BlockKeeps.of_validators

private theorem blockKeeps_processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    BlockKeeps state after := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, _, _, _, _, _, _, _, settledOk, depositsOk, withdrawalsOk,
      consolidationsOk, buildersOk, exitsOk, -, requestedOk, -, rfl⟩
  · exact BlockKeeps.refl _
  · have settledStep : BlockKeeps state settled := by
      rw [settleParentPayment_eq settledOk]
      exact BlockKeeps.of_validators
    exact settledStep.trans <| (BlockKeeps.of_validators).trans <|
      (BlockKeeps.foldlM (fun _ _ _ ok => blockKeeps_processDepositRequest ok) depositsOk).trans <|
      (BlockKeeps.foldlM (fun _ _ _ ok => blockKeeps_processWithdrawalRequest ok)
        withdrawalsOk).trans <|
      (BlockKeeps.foldlM (fun _ _ _ ok => blockKeeps_processConsolidationRequest ok)
        consolidationsOk).trans <|
      (BlockKeeps.foldlM (fun _ _ _ ok => blockKeeps_processBuilderDepositRequest ok)
        buildersOk).trans <|
      (BlockKeeps.foldlM (fun _ _ _ ok => blockKeeps_processBuilderExitRequest ok) exitsOk).trans <|
      (BlockKeeps.of_validators).trans <|
      (processParentVoluntaryExits_rel BlockKeeps BlockKeeps.refl (fun one two => one.trans two)
        blockKeeps_processVoluntaryExitRequest requestedOk).trans
        BlockKeeps.of_validators

/-- From Gloas the parent payload keeps the activity up to the fixed epoch, whatever its requests.

The registry does not shrink. -/
theorem stepKeeps_processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    StepKeeps state after :=
  (blockKeeps_processParentExecutionPayload computed).1

private theorem blockKeeps_processBlockExecution {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork}
    (computed : processBlockExecution config checks engine state body bellatrix = .ok after) :
    BlockKeeps state after :=
  processBlockExecution_of_writes BlockKeeps (BlockKeeps.refl _) (fun one two => one.trans two)
    blockKeeps_processWithdrawals (fun _ _ => BlockKeeps.of_validators) computed

theorem stepKeeps_processBlockExecution {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork}
    (computed : processBlockExecution config checks engine state body bellatrix = .ok after) :
    StepKeeps state after :=
  (blockKeeps_processBlockExecution computed).1

private theorem blockKeeps_processSyncAggregate {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset}
    (computed : processSyncAggregate config checks state altair aggregate = .ok after) :
    BlockKeeps state after := by
  obtain ⟨_, rfl⟩ := processSyncAggregate_eq computed
  exact BlockKeeps.of_validators

theorem stepKeeps_processSyncAggregate {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset}
    (computed : processSyncAggregate config checks state altair aggregate = .ok after) :
    StepKeeps state after :=
  (blockKeeps_processSyncAggregate computed).1

/-! ## The other steps of a block -/

private theorem blockKeeps_processBlockHeader {block : BeaconBlock preset fork}
    (computed : processBlockHeader state block = .ok after) : BlockKeeps state after := by
  obtain ⟨_, _, rfl⟩ := processBlockHeader_eq computed
  exact BlockKeeps.of_validators

private theorem blockKeeps_processRandao {body : BeaconBlockBody preset fork}
    (computed : processRandao config checks state body = .ok after) : BlockKeeps state after := by
  obtain ⟨_, rfl⟩ := processRandao_eq computed
  exact BlockKeeps.of_validators

private theorem blockKeeps_processEth1Data {before : fork < .hegota}
    {body : BeaconBlockBody preset fork}
    (computed : processEth1Data before state body = .ok after) : BlockKeeps state after := by
  obtain ⟨_, _, rest⟩ := processEth1Data_eq computed
  rw [← rest]
  exact BlockKeeps.of_validators

theorem stepKeeps_processEth1Data {before : fork < .hegota}
    {body : BeaconBlockBody preset fork}
    (computed : processEth1Data before state body = .ok after) : StepKeeps state after :=
  (blockKeeps_processEth1Data computed).1

private theorem blockKeeps_processProposerSlashing {slashing : ProposerSlashing _}
    (computed : processProposerSlashing config checks state slashing = .ok after) :
    BlockKeeps state after := by
  obtain ⟨run, -⟩ := processProposerSlashing_steps computed
  have slashed := slashValidator_of_processProposerSlashing computed
  exact blockKeeps_slashValidator (fun _ read _ => by
    obtain rfl := Except.ok.inj (run.proposerOk.symm.trans read)
    exact activationLe_of_slashable run.slashable) slashed

theorem stepKeeps_processProposerSlashing {slashing : ProposerSlashing _}
    (computed : processProposerSlashing config checks state slashing = .ok after) :
    StepKeeps state after :=
  (blockKeeps_processProposerSlashing computed).1

private theorem blockKeeps_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    BlockKeeps state after := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing computed
  exact foldlM_slashIfSlashable_rel BlockKeeps BlockKeeps.refl .trans
    (fun found slashable slashed => blockKeeps_slashValidator (fun _ read _ => by
      obtain rfl := Except.ok.inj (found.symm.trans read)
      exact activationLe_of_slashable slashable) slashed) folded

theorem stepKeeps_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    StepKeeps state after :=
  (blockKeeps_processAttesterSlashing computed).1

private theorem blockKeeps_processAttestation {attestation : Attestation preset fork}
    {parentSlot : Slot}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    BlockKeeps state after :=
  BlockKeeps.of_validators (by rw [(processAttestation_registry computed).1])
    (frame_processAttestation computed).slot

theorem stepKeeps_processAttestation {attestation : Attestation preset fork}
    {parentSlot : Slot}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    StepKeeps state after :=
  (blockKeeps_processAttestation computed).1

private theorem blockKeeps_processVoluntaryExit {signed : SignedVoluntaryExit}
    (computed : processVoluntaryExit config checks state signed = .ok after) :
    BlockKeeps state after := by
  obtain ⟨v, found, active, _⟩ := processVoluntaryExit_checks computed
  exact blockKeeps_initiateValidatorExit (fun _ read _ => by
    obtain rfl := Except.ok.inj (found.symm.trans read)
    exact activationLe_of_active active) (processVoluntaryExit_initiates computed)

theorem stepKeeps_processVoluntaryExit {signed : SignedVoluntaryExit}
    (computed : processVoluntaryExit config checks state signed = .ok after) :
    StepKeeps state after :=
  (blockKeeps_processVoluntaryExit computed).1

/-! ## Blocks -/

private theorem blockKeeps_processOperations {body : BeaconBlockBody preset fork}
    {parentSlot : Slot}
    (computed : processOperations config checks state body parentSlot = .ok after) :
    BlockKeeps state after := by
  unfold processOperations at computed
  split at computed
  · obtain ⟨run, rfl⟩ := processOperationsGloas_steps computed
    rw [run.result_eq_changed]
    exact (BlockKeeps.foldlM (fun _ _ _ ok => blockKeeps_processProposerSlashing ok)
      run.proposerSlashedOk).trans <|
      (BlockKeeps.foldlM (fun _ _ _ ok => blockKeeps_processAttesterSlashing ok)
        run.attesterSlashedOk).trans <|
      (BlockKeeps.foldlM (fun _ _ _ ok => blockKeeps_processAttestation ok)
        run.attestedOk).trans <|
      (BlockKeeps.foldlM (fun _ _ _ ok => blockKeeps_processVoluntaryExit ok)
        run.exitedOk).trans <|
      BlockKeeps.foldlM (fun _ _ _ ok => blockKeeps_processBlsToExecutionChange ok) run.changedOk
  simp only [bind_ok_iff, ensure_ok_iff, ← Array.foldlM_toList] at computed
  obtain ⟨_, _, _, _, _, proposersOk, _, attestersOk, _, attestedOk, _, depositedOk, exited,
    exitsOk, changed, changesOk, requestsOk⟩ := computed
  have changes : BlockKeeps exited changed :=
    processBlsToExecutionChanges_step_of BlockKeeps BlockKeeps.refl BlockKeeps.trans
      blockKeeps_processBlsToExecutionChange changesOk
  have requests : BlockKeeps changed after := by
    split at requestsOk
    · exact blockKeeps_processExecutionRequests requestsOk
    · simp only [pure, Except.pure, Except.ok.injEq] at requestsOk
      exact requestsOk ▸ BlockKeeps.refl _
  exact (BlockKeeps.foldlM (fun _ _ _ ok => blockKeeps_processProposerSlashing ok)
    proposersOk).trans <|
    (BlockKeeps.foldlM (fun _ _ _ ok => blockKeeps_processAttesterSlashing ok) attestersOk).trans <|
    (BlockKeeps.foldlM (fun _ _ _ ok => blockKeeps_processAttestation ok) attestedOk).trans <|
    (BlockKeeps.foldlM (fun _ _ _ ok => blockKeeps_processDeposit ok) depositedOk).trans <|
    (BlockKeeps.foldlM (fun _ _ _ ok => blockKeeps_processVoluntaryExit ok) exitsOk).trans <|
    changes.trans requests

private theorem blockKeeps_processBlock {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    BlockKeeps state after := by
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  -- The steps before the operations, each of which keeps the relation.
  have head := (OperationsInput.of_run run.input).step_of BlockKeeps BlockKeeps.refl
    (fun one two => one.trans two)
    (fun _ ok => blockKeeps_processParentExecutionPayload ok)
    (fun ok => blockKeeps_processBlockHeader ok) (fun _ ok => blockKeeps_processBlockExecution ok)
    (fun ok => blockKeeps_processRandao ok) (fun _ ok => blockKeeps_processEth1Data ok)
  -- From Altair the sync aggregate comes last.
  have tail : BlockKeeps run.operated run.result := run.syncedStep_of BlockKeeps BlockKeeps.refl
    fun _ synced => blockKeeps_processSyncAggregate synced
  exact head.trans <| (blockKeeps_processOperations run.operatedOk).trans tail



theorem stepKeeps_processBlock {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    StepKeeps state after :=
  (blockKeeps_processBlock computed).1

/-! ## The steps of an epoch -/

private theorem blockKeeps_processJustificationAndFinalization
    (computed : processJustificationAndFinalization config state = .ok after) :
    BlockKeeps state after :=
  BlockKeeps.of_step
    (by rw [(processJustificationAndFinalization_keeps computed).2.2.2.2.2.1])
    (activeStep_processJustificationAndFinalization computed)
    (congrArg (·.data) (processJustificationAndFinalization_keeps computed).2.2.2.2.2.1)

private theorem blockKeeps_processInactivityUpdates {altair : .altair ≤ fork}
    (computed : processInactivityUpdates config state altair = .ok after) :
    BlockKeeps state after := by
  unfold processInactivityUpdates at computed
  split at computed
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ BlockKeeps.refl _
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, _, _, rfl⟩ := computed
    exact BlockKeeps.of_validators

/-- From Electra, the registry updates of one validator keep activity up to the fixed epoch.

An activation goes to an epoch after the fixed epoch, and only from the far future. -/
private theorem blockKeeps_updateRegistryEntryElectra {activationEpoch : Epoch} {index : Nat}
    (later :
      (getCurrentEpoch state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < activationEpoch.toNat)
    (computed : updateRegistryEntryElectra config activationEpoch state index = .ok after) :
    BlockKeeps state after := by
  obtain ⟨validator, found, ⟨-, _, -, set⟩ | ⟨-, active, i, converted, exited⟩ |
      ⟨-, -, eligible, set⟩ | ⟨-, -, -, rfl⟩⟩ := updateRegistryEntryElectra_steps computed
  · exact blockKeeps_setValidatorAt found set (fun _ _ => by simp only [isActiveValidator])
      (fun far assigned => absurd far assigned)
  · have indexEq : i.toNat = index := (ofNatChecked_ok_iff.mp converted).2
    refine blockKeeps_initiateValidatorExit (fun v read _ => ?_) exited
    have same : getValidator state i = .ok validator := by
      simpa [getValidator_eq_getValidatorAt, indexEq] using found
    obtain rfl := Except.ok.inj (read.symm.trans same)
    simp only [Bool.and_eq_true] at active
    exact activationLe_of_active active.1
  · simp only [isEligibleForActivation, Bool.and_eq_true, beq_iff_eq] at eligible
    -- Neither the far-future epoch nor the new one is at or before the fixed epoch.
    exact blockKeeps_setValidatorAt found set
      (fun _ le => isActiveValidator_eq_of_activation
        (.inl eligible.2) (activityFixedEpoch_lt_of_toNat_lt later) le)
      (fun far assigned => absurd far assigned)
  · exact BlockKeeps.refl _

/-- Before Electra, the registry updates of one validator keep activity up to the fixed epoch.

Joining the queue changes only the eligibility epoch, and an ejected validator is active. -/
private theorem blockKeeps_updateRegistryEntry {index : Nat}
    (computed : updateRegistryEntry config state index = .ok after) : BlockKeeps state after := by
  simp only [updateRegistryEntry, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, found, queued, queuedOk, marked, markedOk, computed⟩ := computed
  -- Joining the queue changes only the eligibility epoch.
  have same : queued.activationEpoch = validator.activationEpoch ∧
      queued.exitEpoch = validator.exitEpoch := by
    obtain ⟨_, rfl, -⟩ := queueForActivation_ok queuedOk
    exact ⟨rfl, rfl⟩
  have first : BlockKeeps state marked := blockKeeps_setValidatorAt found markedOk
    (fun _ _ => by simp only [isActiveValidator, same.1, same.2])
    (fun far assigned => absurd (same.2.trans far) assigned)
  split at computed
  · rename_i active
    simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨i, converted, exited⟩ := computed
    have indexEq : i.toNat = index := (ofNatChecked_ok_iff.mp (mapError_ok_iff.mp converted)).2
    have set : state.setValidator i queued = .ok marked := by
      simpa [setValidator_eq_setValidatorAt, indexEq] using markedOk
    refine first.trans (blockKeeps_initiateValidatorExit (fun v read _ => ?_) exited)
    obtain rfl := Except.ok.inj (read.symm.trans (getValidator_setValidator_self set))
    simp only [Bool.and_eq_true] at active
    exact activationLe_of_active active.1
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ first

/-- Activating validators that are not yet active keeps activity up to the fixed epoch.

Each must have the far-future activation epoch, or one after the fixed epoch.

An activation writes no exit. -/
private theorem blockKeeps_foldlM_activateValidator :
    ∀ {indices : List ValidatorIndex} {state after : BeaconState preset fork},
      (∀ index ∈ indices, ∀ validator, getValidator state index = .ok validator →
        validator.activationEpoch = FAR_FUTURE_EPOCH ∨
          activityFixedEpoch state < validator.activationEpoch) →
      indices.foldlM activateValidator state = .ok after → BlockKeeps state after
  | [], state, after, _, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ BlockKeeps.refl _
  | index :: rest, state, after, pending, computed => by
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, step, computed⟩ := computed
    simp only [activateValidator, bind_ok_iff, liftAccessor_ok, liftArith,
      mapError_ok_iff] at step
    obtain ⟨validator, found, activation, activationOk, set⟩ := step
    have activationEq := (computeActivationExitEpoch_ok_iff.mp activationOk).2
    -- Neither the old nor the new activation epoch is at or before the fixed epoch.
    have first : BlockKeeps state middle := blockKeeps_setValidator found set (fun _ le =>
      isActiveValidator_eq_of_activation (pending index List.mem_cons_self validator found)
        (activityFixedEpoch_lt_of_toNat_lt (by simp only [activationEq]; omega)) le)
      (fun far assigned => absurd far assigned)
    refine first.trans (blockKeeps_foldlM_activateValidator (fun other member written ok => ?_)
      computed)
    rw [activityFixedEpoch_eq_of_slot first.1.2.1]
    by_cases same : other = index
    · subst same
      rw [getValidator_setValidator_self set] at ok
      cases ok
      refine .inr (activityFixedEpoch_lt_of_toNat_lt ?_)
      simp only [activationEq]
      omega
    · rw [getValidator_setValidator_of_ne set same] at ok
      exact pending other (List.mem_cons_of_mem index member) written ok

private theorem blockKeeps_processRegistryUpdates
    (computed : processRegistryUpdates config state = .ok after) : BlockKeeps state after := by
  by_cases electra : Fork.pectra ≤ fork
  · -- Each step keeps the slot, so the activation epoch stays after the fixed epoch.
    refine (processRegistryUpdates_invariant_of_electra electra
      (fun middle => BlockKeeps state middle ∧ middle.slot = state.slot)
      (fun _ activationOk middle _ next before ok => ⟨before.1.trans
        (blockKeeps_updateRegistryEntryElectra ?_ ok),
        (frame_updateRegistryEntryElectra ok).slot.trans before.2⟩)
      ⟨BlockKeeps.refl state, rfl⟩ computed).1
    -- An activation lands at the first epoch it may take, `MAX_SEED_LOOKAHEAD + 1` epochs on.
    have activationEq := (computeActivationExitEpoch_ok_iff.mp activationOk).2
    have epoch : getCurrentEpoch middle = getCurrentEpoch state := by
      simp only [getCurrentEpoch, before.2]
    rw [epoch, activationEq]
    omega
  · -- Each validator in turn may join the queue and be ejected, then the queue is activated.
    obtain ⟨updated, _, updatedOk, _, activated⟩ :=
      processRegistryUpdates_ok_of_lt_electra (Nat.lt_of_not_le electra) computed
    have first := foldlM_ok_rel BlockKeeps BlockKeeps.refl BlockKeeps.trans
      (fun _ _ _ ok => blockKeeps_updateRegistryEntry ok) updatedOk
    refine first.trans (blockKeeps_foldlM_activateValidator (fun index member validator found => ?_)
      activated)
    -- The queue holds only validators whose activation epoch is still the far future.
    have queued := activationEpochAt_of_mem_activationQueue
      (updated.validators.size_le (Nat.lt_trans (Nat.lt_of_not_le electra) (by decide)))
      (List.mem_of_mem_take member)
    simp only [activationEpochAt, found, Except.map] at queued
    exact .inl (Except.ok.inj queued)

/-- Registry updates keep the slot and activity through the fixed epoch.

They do not shrink the registry. -/
theorem stepKeeps_processRegistryUpdates
    (computed : processRegistryUpdates config state = .ok after) : StepKeeps state after :=
  (blockKeeps_processRegistryUpdates computed).1

/-- Each validator of the later state has the exit epoch of the one at its index before. -/
private def ExitsSame {f g : Fork} (state : BeaconState preset f) (after : BeaconState preset g) :
    Prop :=
  ∀ (j : Nat) (w : Validator), after.validators.data[j]? = some w →
    ∃ v, state.validators.data[j]? = some v ∧ w.exitEpoch = v.exitEpoch

private theorem ExitsStart.of_same {f g : Fork} {state : BeaconState preset f}
    {after : BeaconState preset g} (same : ExitsSame state after) : ExitsStart state after := by
  intro i v w found read far assigned
  obtain ⟨v', found', equal⟩ := same i w read
  obtain rfl := Option.some.inj (found.symm.trans found')
  exact absurd (equal.trans far) assigned

private theorem ExitsSame.setValidatorAt {f : Fork} {state : BeaconState preset f}
    {current after : BeaconState preset fork}
    {i : Nat} {old v : Validator} (kept : ExitsSame state current)
    (found : getValidatorAt current i = .ok old) (set : current.setValidatorAt i v = .ok after)
    (same : v.exitEpoch = old.exitEpoch) : ExitsSame state after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have oldEq : current.validators.data[i] = old := by simpa [getValidatorAt, inside] using found
  intro j w read
  by_cases here : j = i
  · subst here
    obtain rfl : w = v := by
      simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, inside] using
        read.symm
    obtain ⟨v₀, found₀, equal⟩ := kept j old (by simp [Array.getElem?_eq_getElem inside, oldEq])
    exact ⟨v₀, found₀, same.trans equal⟩
  · refine kept j w ?_
    simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, here, Ne.symm here] using read

/-- The update of the effective balances writes validators that keep their exit epochs. -/
private theorem exitsSame_processEffectiveBalanceUpdates
    (computed : processEffectiveBalanceUpdates state = .ok after) : ExitsSame state after := by
  refine processEffectiveBalanceUpdates_induction (ExitsSame state)
    (fun current _ next kept step => ?_)
    (fun _ w read => ⟨w, read, rfl⟩) computed
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨_, found, _, _, _, _, set⟩ := step
  exact kept.setValidatorAt found set rfl

private theorem blockKeeps_processEffectiveBalanceUpdates
    (computed : processEffectiveBalanceUpdates state = .ok after) : BlockKeeps state after :=
  ⟨StepKeeps.of_step (frame_processEffectiveBalanceUpdates computed).registryGrows
    (activeStep_processEffectiveBalanceUpdates computed),
    fun _ => ExitsStart.of_same (exitsSame_processEffectiveBalanceUpdates computed)⟩

/-- Each stage before the payments keeps the slot and activity up to the fixed epoch.

From Altair it also assigns exits only to validators already activated.

That holds at every fork, because the stages that an earlier fork lacks keep the state. -/
private theorem blockKeeps_prefixStage {k : EpochStage} (member : k ∈ EpochStage.prefixStages)
    {a b : BeaconState preset fork} (edge : EpochStage.Edge config checks k a b) :
    BlockKeeps a b := by
  cases k <;> simp only [EpochStage.Edge] at edge
  · exact blockKeeps_processJustificationAndFinalization edge
  · split at edge
    · exact blockKeeps_processInactivityUpdates edge
    · exact edge ▸ BlockKeeps.refl _
  · exact BlockKeeps.of_step (frame_processRewardsAndPenalties edge).registryGrows
      (activeStep_processRewardsAndPenalties edge)
      (congrArg (·.validators.data) (processRewardsAndPenalties_frame edge))
  · exact blockKeeps_processRegistryUpdates edge
  · exact BlockKeeps.of_step (frame_processSlashings edge).registryGrows
      (activeStep_processSlashings edge)
      (congrArg (·.validators.data) (processSlashings_frame edge))
  · split at edge
    · exact BlockKeeps.of_step (frame_processEth1DataReset edge).registryGrows
        (activeStep_processEth1DataReset edge)
        (congrArg (·.validators.data) (processEth1DataReset_frame edge))
    · exact edge ▸ BlockKeeps.refl _
  · split at edge
    · exact processPendingDeposits_of BlockKeeps BlockKeeps.refl (fun one two => one.trans two)
        (fun applied => blockKeeps_applyPendingDeposit applied)
        (fun _ _ _ => BlockKeeps.of_validators) edge
    · exact edge ▸ BlockKeeps.refl _
  · split at edge
    · exact BlockKeeps.of_validators
        (by rw [(processPendingConsolidations_kept edge).1])
        (frame_processPendingConsolidations edge).slot
    · exact edge ▸ BlockKeeps.refl _
  all_goals exact absurd member (by decide)

private theorem blockKeeps_processEpochAltair {altair : .altair ≤ fork}
    (computed : processEpochAltair config checks state altair = .ok after) :
    BlockKeeps state after := by
  rw [processEpochAltair_eq_run] at computed
  apply (EpochTrace.run_ok_iff.mp computed).transport BlockKeeps BlockKeeps.refl
    (fun a b => a.trans b)
  intro k member a b ok
  have edge := EpochStage.action_cases.mp ok
  by_cases prefixed : k ∈ EpochStage.prefixStages
  · exact blockKeeps_prefixStage prefixed edge
  cases k
  case justification | inactivity | rewards | registry | slashings | eth1Reset
    | pendingDeposits | pendingConsolidations => exact absurd (by decide) prefixed
  all_goals simp only [EpochStage.Edge, altair, ↓reduceDIte] at edge
  · split at edge
    · rw [processBuilderPendingPayments_eq edge]
      exact BlockKeeps.of_validators
    · exact edge ▸ BlockKeeps.refl _
  · exact blockKeeps_processEffectiveBalanceUpdates edge
  · obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge
    exact BlockKeeps.of_validators
  · obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge
    exact BlockKeeps.of_validators
  · split at edge
    · unfold processHistoricalSummariesUpdate at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals exact BlockKeeps.refl _
    · rename_i early
      -- The historical roots change no validator.
      refine ⟨StepKeeps.of_step (frame_processHistoricalRootsUpdate edge).registryGrows
        (activeStep_processHistoricalRootsUpdate edge), fun _ => ExitsStart.of_data ?_⟩
      obtain ⟨-, -, written⟩ := processHistoricalRootsUpdate_eq (Nat.lt_of_not_le early) edge
      split at written
      · obtain ⟨_, _, _, same⟩ := written
        exact congrArg (fun s => s.validators.data) same
      · rw [written]
  · subst b
    exact BlockKeeps.of_validators
  · split at edge
    · unfold processSyncCommitteeUpdates at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals exact BlockKeeps.refl _
    · exact edge ▸ BlockKeeps.refl _
  · split at edge
    · simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      exact BlockKeeps.of_validators
    · exact edge ▸ BlockKeeps.refl _
  · split at edge
    · simp only [processPtcWindow, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      exact BlockKeeps.of_validators
    · exact edge ▸ BlockKeeps.refl _
  · split at edge
    · simp only [processAggregationCommitteeWindow, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at edge
      obtain ⟨_, _, rfl⟩ := edge
      exact BlockKeeps.of_validators
    · exact edge ▸ BlockKeeps.refl _

/-- The epoch step keeps activity up to the current epoch plus `MAX_SEED_LOOKAHEAD`.

That holds at every fork. -/
theorem activeKept_processEpoch
    (computed : processEpoch config checks state = .ok after) :
    ActiveKept (activityFixedEpoch state) state after := by
  by_cases altair : Fork.altair ≤ fork
  · rw [processEpoch_of_altair altair] at computed
    exact (blockKeeps_processEpochAltair computed).1.2.2
  · exact activeKept_processEpoch_of_lt_altair (Nat.lt_of_not_le altair) computed

/-- The epoch stages before the payments keep the slot, and activity up to the fixed epoch.

That holds at every fork. -/
theorem activeStep_epochBeforePayments
    (computed : epochBeforePayments config checks state = .ok after) : ActiveStep state after := by
  rw [epochBeforePayments_eq_run] at computed
  exact ((EpochTrace.run_ok_iff.mp computed).transport BlockKeeps BlockKeeps.refl
    (fun a b => a.trans b) fun _ member _ _ ok =>
      blockKeeps_prefixStage member (EpochStage.action_cases.mp ok)).1.2

/-- The epoch step never shrinks the registry. -/
private theorem processEpoch_registryGrows
    (computed : processEpoch config checks state = .ok after) :
    state.validators.data.size ≤ after.validators.data.size := by
  obtain ⟨_, justifiedOk, frame⟩ := processEpoch_frame computed
  rw [← (processJustificationAndFinalization_keeps justifiedOk).2.2.2.2.2.1]
  exact frame.registryGrows

/-! ## Slots and upgrades -/

/-- One slot never shrinks the registry.

It keeps activity. -/
private theorem advanceSlot_kept (computed : advanceSlot config checks state = .ok after) :
    state.validators.data.size ≤ after.validators.data.size ∧
      ActiveKept (activityFixedEpoch state) state after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  -- The slot step writes neither the registry nor the slot.
  have validators : run.cached.validators = state.validators := by rw [cachedEq]
  have epoch : activityFixedEpoch run.cached = activityFixedEpoch state :=
    activityFixedEpoch_eq_of_slot (by rw [cachedEq])
  have first : ActiveKept (activityFixedEpoch state) state run.cached :=
    ActiveKept.of_validators (by rw [validators]) _
  suffices kept : run.cached.validators.data.size ≤ run.epoched.validators.data.size ∧
      ActiveKept (activityFixedEpoch run.cached) run.cached run.epoched by
    refine ⟨validators ▸ kept.1, first.trans ?_⟩
    exact (epoch ▸ kept.2).trans (ActiveKept.of_validators rfl _)
  obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · exact ⟨processEpoch_registryGrows epochedOk, activeKept_processEpoch epochedOk⟩
  · rw [same]
    exact ⟨Nat.le_refl _, ActiveKept.refl _ _⟩

/-- One slot never shrinks the registry. -/
theorem advanceSlot_registryGrows (computed : advanceSlot config checks state = .ok after) :
    state.validators.data.size ≤ after.validators.data.size :=
  (advanceSlot_kept computed).1

/-- Queueing a validator that is not yet active keeps its activation and exit epochs. -/
private theorem stepKeeps_queuePreActivation {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (computed : queuePreActivation state electra index = .ok after) : StepKeeps state after := by
  obtain ⟨validator, _, _, _, _, found, -, -, set₂, rfl⟩ := queuePreActivation_steps computed
  exact ((StepKeeps.of_validators : StepKeeps state _).trans
    (stepKeeps_setValidator (by exact found) (fun _ _ => by simp only [isActiveValidator])
      set₂)).trans StepKeeps.of_validators

private theorem stepKeeps_queueCompoundingExcess {electra : .pectra ≤ fork} {index : Nat}
    (computed : queueCompoundingExcess state electra index = .ok after) :
    StepKeeps state after := by
  rcases queueCompoundingExcess_cases computed with rfl | ⟨_, -, -, queueOk⟩
  · exact StepKeeps.refl _
  · exact (blockKeeps_queueExcessActiveBalance queueOk).1

/-- The upgrade to Electra keeps activity up to the current epoch plus `MAX_SEED_LOOKAHEAD`. -/
private theorem activeKept_upgradeToElectra {pre : BeaconState preset .dencun}
    {post : BeaconState preset .pectra} (computed : upgradeToElectra config pre = .ok post) :
    ActiveKept (activityFixedEpoch pre) pre post := by
  simp only [upgradeToElectra, bind_ok_iff] at computed
  obtain ⟨_, -, _, -, _, -, _, -, middle, queued, compounded⟩ := computed
  have step := (StepKeeps.foldlM (fun _ _ _ ok => stepKeeps_queuePreActivation ok) queued).trans
    (StepKeeps.foldlM (fun _ _ _ ok => stepKeeps_queueCompoundingExcess ok) compounded)
  exact (ActiveKept.of_validators rfl _).trans
    step.2.2

/-- A block keeps activity up to the current epoch plus `MAX_SEED_LOOKAHEAD`, at every fork. -/
theorem activeKept_processBlock {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    ActiveKept (activityFixedEpoch state) state after :=
  (stepKeeps_processBlock computed).2.2

/-! ## The attestations of a block -/

/-- A step of a block before its attestations.

It is a block frame, and it never shrinks the registry.

It keeps the slot and activity.

Of the RANDAO mixes, it writes at most the one of the current epoch. -/
private structure BeforeVotes (state after : BeaconState preset fork) : Prop where
  frame : BlockFrame state after
  step : StepKeeps state after
  mixes : MixesKeptBut (getCurrentEpoch state) state after

/-- Every state is a step before votes to itself. -/
private theorem BeforeVotes.refl (state : BeaconState preset fork) : BeforeVotes state state :=
  ⟨BlockFrame.refl state, StepKeeps.refl state, fun _ _ => rfl⟩

/-- Two steps before votes in a row are one. -/
private theorem BeforeVotes.trans {first second third : BeaconState preset fork}
    (one : BeforeVotes first second) (two : BeforeVotes second third) :
    BeforeVotes first third := by
  have epoch : getCurrentEpoch second = getCurrentEpoch first := one.frame.epochs.1
  exact ⟨one.frame.trans two.frame, one.step.trans two.step,
    fun other apart => (two.mixes other (epoch ▸ apart)).trans (one.mixes other apart)⟩

/-- A block frame that never shrinks the registry and keeps the mixes is a step before votes. -/
private theorem BeforeVotes.of_mixes (frame : BlockFrame state after)
    (step : StepKeeps state after) (mixes : after.randaoMixes = state.randaoMixes) :
    BeforeVotes state after :=
  ⟨frame, step, fun _ _ => by rw [mixes]⟩

/-- A proposer slashing is a step before votes. -/
private theorem beforeVotes_processProposerSlashing {slashing : ProposerSlashing _}
    (computed : processProposerSlashing config checks state slashing = .ok after) :
    BeforeVotes state after :=
  BeforeVotes.of_mixes (frame_processProposerSlashing computed)
    (stepKeeps_processProposerSlashing computed)
    (payloadInputs_processProposerSlashing computed).randaoMixes

/-- An attester slashing is a step before votes. -/
private theorem beforeVotes_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    BeforeVotes state after :=
  BeforeVotes.of_mixes (frame_processAttesterSlashing computed)
    (stepKeeps_processAttesterSlashing computed)
    (payloadInputs_processAttesterSlashing computed).randaoMixes

/-- The header step is a step before votes. -/
private theorem beforeVotes_processBlockHeader {block : BeaconBlock preset fork}
    (computed : processBlockHeader state block = .ok after) : BeforeVotes state after :=
  BeforeVotes.of_mixes (frame_processBlockHeader computed)
    (blockKeeps_processBlockHeader computed).1
    (payloadInputs_processBlockHeader computed).randaoMixes

/-- The RANDAO step is a step before votes. -/
private theorem beforeVotes_processRandao {body : BeaconBlockBody preset fork}
    (computed : processRandao config checks state body = .ok after) : BeforeVotes state after :=
  ⟨frame_processRandao computed, (blockKeeps_processRandao computed).1,
    mixesKeptBut_processRandao computed⟩

/-- The vote on the deposit contract is a step before votes. -/
private theorem beforeVotes_processEth1Data {before : fork < .hegota}
    {body : BeaconBlockBody preset fork}
    (computed : processEth1Data before state body = .ok after) : BeforeVotes state after :=
  BeforeVotes.of_mixes (frame_processEth1Data computed) (stepKeeps_processEth1Data computed)
    (payloadInputs_processEth1Data computed).randaoMixes

/-- Where a list of attestations starts, each has the attesters of an earlier state. -/
theorem getAttestingIndices_eq_of_foldlM {first last : BeaconState preset fork}
    -- There are more than `MIN_SEED_LOOKAHEAD + 2` epochs of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The start `first` has the slot of `state`.
    (slotEq : first.slot = state.slot)
    -- The start `first` keeps the activity of `state` up to the current epoch of `state`.
    (active : ActiveKept (getCurrentEpoch state) state first)
    -- Of the RANDAO mixes, `first` differs from `state` at most at the one of its current epoch.
    (mixes : MixesKeptBut (getCurrentEpoch state) state first)
    {parentSlot : Slot} {attestations : List (Attestation preset fork)}
    -- The attestations, processed in order from `first`, give `last`.
    (attested :
      attestations.foldlM (processAttestation config checks · parentSlot ·) first = .ok last) :
    -- At `first`, the attesters of each attestation are those of `state`.
    ∀ attestation ∈ attestations,
      getAttestingIndices config first attestation =
        getAttestingIndices config state attestation := by
  intro attestation member
  -- The fold runs the attestation at a state with the slot of the earlier state.
  obtain ⟨index, bound, found⟩ := List.getElem_of_mem member
  obtain ⟨mid, _, prefixOk, ok, -⟩ := (foldlM_ok_steps (fun _ _ => True) (fun _ => trivial)
    (fun _ _ => trivial) (fun _ _ _ _ => trivial) attested).2 index bound
  rw [found] at ok
  have slot : mid.slot = state.slot :=
    foldlM_ok_invariant (fun next : BeaconState preset fork => next.slot = state.slot)
      (fun _ _ _ holds ok => (frame_processAttestation ok).slot.trans holds) slotEq prefixOk
  have current : getCurrentEpoch mid = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slot]
  have previous : getPreviousEpoch mid = getPreviousEpoch state := by
    simp only [getPreviousEpoch, current]
  have previousNat := getPreviousEpoch_toNat state
  have recent := processAttestation_slotEpoch ok
  rw [previous, current] at recent
  have low : computeEpochAtSlot preset attestation.data.slot ≤ getCurrentEpoch state := by
    rcases recent with same | same <;> rw [same]
    · exact getPreviousEpoch_le state
    · exact UInt64.le_refl _
  have high : (getCurrentEpoch state).toNat ≤
      (computeEpochAtSlot preset attestation.data.slot).toNat + 1 := by
    rcases recent with same | same <;> rw [same] <;> omega
  exact getAttestingIndices_eq_of_activeKept apart (active.mono low) mixes low high

/-- The steps of a block before its attestations are a step before votes. -/
private theorem beforeVotes_attestationsStart {engine : ExecutionEngine preset fork}
    {state input proposersDone first : BeaconState preset fork}
    {block : BeaconBlock preset fork}
    -- The block starts its operations at `input`, from `state`.
    (started : OperationsInput config checks engine state block input)
    -- The proposer slashings of the block take `input` to `proposersDone`.
    (proposers : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposersDone)
    -- The attester slashings of the block take `proposersDone` to `first`.
    (slashings : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposersDone = .ok first) :
    -- The step from `state` to `first` is a step before votes.
    BeforeVotes state first :=
  (started.step_of BeforeVotes BeforeVotes.refl BeforeVotes.trans
    (fun _ ok => BeforeVotes.of_mixes (frame_processParentExecutionPayload ok)
      ((blockKeeps_processParentExecutionPayload ok).1)
      (payloadInputs_processParentExecutionPayload ok).randaoMixes)
    beforeVotes_processBlockHeader
    (fun _ ok => BeforeVotes.of_mixes (frame_processBlockExecution ok)
      (stepKeeps_processBlockExecution ok) (randaoMixes_processBlockExecution ok))
    beforeVotes_processRandao (fun _ ok => beforeVotes_processEth1Data ok)).trans <|
    (foldlM_ok_steps BeforeVotes BeforeVotes.refl BeforeVotes.trans
      (fun _ _ _ ok => beforeVotes_processProposerSlashing ok) proposers).1.trans <|
    (foldlM_ok_steps BeforeVotes BeforeVotes.refl BeforeVotes.trans
      (fun _ _ _ ok => beforeVotes_processAttesterSlashing ok) slashings).1

/-- Where the attestations of a block start, each has the attesters of the state before it. -/
theorem getAttestingIndices_attestationsStart
    -- There are more than `MIN_SEED_LOOKAHEAD + 2` epochs of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {engine : ExecutionEngine preset fork} {state : BeaconState preset fork}
    {block : BeaconBlock preset fork}
    {input proposersDone first last : BeaconState preset fork}
    -- The block starts its operations at `input`, from `state`.
    (started : OperationsInput config checks engine state block input)
    -- The proposer slashings of the block take `input` to `proposersDone`.
    (proposers : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposersDone)
    -- The attester slashings of the block take `proposersDone` to `first`.
    (slashings : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposersDone = .ok first)
    -- The attestations of the block, processed in order from `first`, give `last`.
    (attested : block.body.attestations.data.toList.foldlM
      (processAttestation config checks · state.latestBlockHeader.slot ·) first = .ok last)
    {attestation : Attestation preset fork}
    -- The attestation is one of the block.
    (member : attestation ∈ block.body.attestations.data.toList) :
    -- At `first`, its attesters are those of `state`.
    getAttestingIndices config first attestation = getAttestingIndices config state attestation :=
  let head := beforeVotes_attestationsStart started proposers slashings
  getAttestingIndices_eq_of_foldlM apart head.frame.slot
    (head.step.2.2.mono (getCurrentEpoch_le_activityFixedEpoch _)) head.mixes attested
    attestation member

/-- A block runs its attestations in order, between two block frames. -/
theorem processBlock_attestationSplit
    -- There are more than `MIN_SEED_LOOKAHEAD + 2` epochs of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {block : BeaconBlock preset fork}
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after) :
    -- From `state` to some `first` is a block frame.
    ∃ first last, BlockFrame state first ∧
      -- At `first`, the attesters of each attestation are those of `state`.
      (∀ attestation ∈ block.body.attestations.data,
        getAttestingIndices config first attestation =
          getAttestingIndices config state attestation) ∧
      -- The attestations, processed in order from `first`, give `last`.
      block.body.attestations.data.toList.foldlM
        (processAttestation config checks · state.latestBlockHeader.slot ·) first = .ok last ∧
      -- From `last` to `after` is a block frame.
      BlockFrame last after := by
  obtain ⟨input, proposersDone, first, last, started, proposers, slashings, attested, tail⟩ :=
    processBlock_folds computed
  exact ⟨first, last, (beforeVotes_attestationsStart started proposers slashings).frame,
    fun _ member => getAttestingIndices_attestationsStart apart started proposers slashings
      attested (Array.mem_toList_iff.mpr member), attested, tail⟩

/-- A state at which a block runs an attestation is a frame of the state before the block. -/
theorem kept_attestationsPrefix {engine : ExecutionEngine preset fork}
    {state : BeaconState preset fork} {block : BeaconBlock preset fork}
    {input proposersDone first mid : BeaconState preset fork}
    -- The block starts its operations at `input`, from `state`.
    (started : OperationsInput config checks engine state block input)
    -- The proposer slashings of the block take `input` to `proposersDone`.
    (proposers : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposersDone)
    -- The attester slashings of the block take `proposersDone` to `first`.
    (slashings : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposersDone = .ok first)
    {parentSlot : Slot} {earlier : List (Attestation preset fork)}
    -- Any attestations, such as those of the block that run before it.
    (attested : earlier.foldlM (processAttestation config checks · parentSlot ·) first = .ok mid) :
    -- From `state` to `mid` is a frame.
    Frame state mid ∧
      -- It keeps activity up to the fixed epoch.
      ActiveKept (activityFixedEpoch state) state mid ∧
      -- It writes at most the RANDAO mix of the current epoch.
      MixesKeptBut (getCurrentEpoch state) state mid := by
  let Votes := fun (s t : BeaconState preset fork) =>
    Frame s t ∧ StepKeeps s t ∧ MixesKeptBut (getCurrentEpoch s) s t
  have votesTrans : ∀ {s m t}, Votes s m → Votes m t → Votes s t := fun {s m _} one two => by
    have epoch : getCurrentEpoch m = getCurrentEpoch s := one.1.epochs.1
    exact ⟨one.1.trans two.1, one.2.1.trans two.2.1,
      fun other apart => (two.2.2 other (epoch ▸ apart)).trans (one.2.2 other apart)⟩
  have head := beforeVotes_attestationsStart started proposers slashings
  -- An attestation writes only flags and balances, so it keeps the mixes.
  have votes := foldlM_ok_rel Votes (fun s => ⟨Frame.refl s, StepKeeps.refl s, fun _ _ => rfl⟩)
    votesTrans (fun _ _ _ ok => ⟨frame_processAttestation ok, stepKeeps_processAttestation ok,
      fun _ _ => by rw [(payloadInputs_processAttestation ok).randaoMixes]⟩) attested
  have all := votesTrans ⟨head.frame.toFrame, head.step, head.mixes⟩ votes
  exact ⟨all.1, all.2.1.2.2, all.2.2⟩

/-- One slot keeps activity up to the current epoch plus `MAX_SEED_LOOKAHEAD`, at every fork. -/
theorem activeKept_advanceSlot
    (computed : advanceSlot config checks state = .ok after) :
    ActiveKept (activityFixedEpoch state) state after :=
  (advanceSlot_kept computed).2

/-- An upgrade keeps activity in each epoch up to the current epoch plus `MAX_SEED_LOOKAHEAD`.

The fork after it must be before PQ, whose upgrade exits each unregistered validator. -/
theorem activeKept_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (early : post.val.fork < .pq) :
    ActiveKept (activityFixedEpoch pre.state) pre.state post.val.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  case phase0 =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact ActiveKept.of_validators (upgradeToAltair_spec upgraded).1 _
  case altair | bellatrix | shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ActiveKept.of_validators rfl _
  case dencun =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact activeKept_upgradeToElectra upgraded
  case pectra =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact ActiveKept.of_validators (upgradeToFulu_spec upgraded).1 _
  case fusaka =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact ActiveKept.of_validators (upgradeToGloas_spec upgraded).1 _
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact ActiveKept.of_validators (upgradeHezeFields_lists _).1 _
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, -, rfl⟩ := computed
    exact absurd early (Nat.lt_irrefl _)
  all_goals
    simp only [upgradeNext] at computed
    cases computed

/-- An upgrade keeps activity in each epoch before the current one, at every fork.

The upgrade to PQ exits each unregistered validator at the current epoch, so not before it.

The current epoch must be positive, so that the epoch before it exists. -/
theorem activeKept_upgradeNext_before {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post)
    (started : 0 < (getCurrentEpoch pre.state).toNat) :
    ActiveKept (getCurrentEpoch pre.state - 1) pre.state post.val.state := by
  have pred : (getCurrentEpoch pre.state - 1).toNat = (getCurrentEpoch pre.state).toNat - 1 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.toNat_one]; omega))
  by_cases early : post.val.fork < .pq
  · refine (activeKept_upgradeNext computed early).mono (UInt64.le_iff_toNat_le.mpr ?_)
    have := UInt64.le_iff_toNat_le.mp (getCurrentEpoch_le_activityFixedEpoch pre.state)
    omega
  · obtain ⟨fork, state⟩ := pre
    cases fork
    case hegota =>
      simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
      obtain ⟨after, upgraded, rfl⟩ := computed
      intro epoch le position
      rw [upgradeToPq_isActiveAt upgraded]
      -- The epoch is before the fork epoch, so the registrations do not matter.
      have before : epoch < getCurrentEpoch state := by
        rw [UInt64.lt_iff_toNat_lt]
        have := UInt64.le_iff_toNat_le.mp le
        dsimp only at pred this started
        omega
      simp [before]
    case altair | bellatrix | shapella =>
      simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact (early (by dsimp only; decide)).elim
    case phase0 | dencun | pectra | fusaka | glamsterdam =>
      simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
      obtain ⟨_, -, rfl⟩ := computed
      exact (early (by dsimp only; decide)).elim
    all_goals simp only [upgradeNext] at computed; cases computed

/-- One step of a chain never shrinks the registry, nor moves the current epoch back.

It keeps activity when it does not cross into PQ. -/
private theorem chainStep_kept {forked after : ForkedBeaconState preset}
    (step : ChainStep config checks forked after) :
    forked.state.validators.data.size ≤ after.state.validators.data.size ∧
      (PqUncrossed forked.fork after.fork →
        ActiveKept (activityFixedEpoch forked.state) forked.state after.state) ∧
      getCurrentEpoch forked.state ≤ getCurrentEpoch after.state := by
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    -- The upgrades keep the slot and the registry.
    obtain ⟨grows, slot⟩ := processUpgrades_induction (forked := ⟨forked.fork, advanced⟩)
      (property := fun upgraded =>
        advanced.validators.data.size ≤ upgraded.state.validators.data.size ∧
          upgraded.state.slot = advanced.slot)
      (fun ⟨grows, slot⟩ stepOk =>
        have frame := upgradeFrame_upgradeNext stepOk
        ⟨Nat.le_trans grows frame.registryGrows, frame.slot.trans slot⟩)
      ⟨Nat.le_refl _, rfl⟩ upgraded
    -- Before PQ they keep activity too.
    have active within := processUpgrades_induction_within (forked := ⟨forked.fork, advanced⟩)
      (property := fun upgraded =>
        upgraded.state.slot = advanced.slot ∧
          ActiveKept (activityFixedEpoch advanced) advanced upgraded.state)
      (fun {pre post} ⟨slot, active⟩ stepOk early => by
        have epoch : activityFixedEpoch pre.state = activityFixedEpoch advanced :=
          activityFixedEpoch_eq_of_slot slot
        exact ⟨(upgradeFrame_upgradeNext stepOk).slot.trans slot,
          active.trans (epoch ▸ activeKept_upgradeNext stepOk early)⟩)
      ⟨rfl, ActiveKept.refl _ _⟩ upgraded within |>.2
    obtain ⟨advancedGrows, advancedActive⟩ := advanceSlot_kept advancedOk
    -- The slot moves on by one, so the current epoch does not move back.
    have later : getCurrentEpoch forked.state ≤ getCurrentEpoch advanced := by
      have sum := advanceSlot_slot advancedOk
      apply UInt64.le_iff_toNat_le.mpr
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, sum]
      exact Nat.div_le_div_right (Nat.le_succ _)
    have epoch : getCurrentEpoch after.state = getCurrentEpoch advanced := by
      simp only [getCurrentEpoch, slot]
    exact ⟨Nat.le_trans advancedGrows grows,
      fun within => advancedActive.trans ((active within).mono (activityFixedEpoch_mono later)),
      epoch ▸ later⟩
  | @block _ blockState _ engine signed validateResult computed =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps computed
    have blockOk := blockRun.processedOk
    have kept := stepKeeps_processBlock blockOk
    have epoch : getCurrentEpoch blockRun.result = getCurrentEpoch blockState := by
      simp only [getCurrentEpoch, (frame_processBlock blockOk).slot]
    exact ⟨kept.1, fun _ => kept.2.2, UInt64.le_of_eq epoch.symm⟩

/-- A run of steps of a chain never shrinks the registry.

It keeps activity when it does not cross into PQ. -/
private theorem chainSteps_kept {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last) :
    first.state.validators.data.size ≤ last.state.validators.data.size ∧
      (PqUncrossed first.fork last.fork →
        ActiveKept (activityFixedEpoch first.state) first.state last.state) := by
  induction steps using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨Nat.le_refl _, fun _ => ActiveKept.refl _ _⟩
  | @head first middle step steps more =>
    obtain ⟨grows, active, later⟩ := chainStep_kept step
    -- The fork never goes back along the run, so each part stays on one side of PQ.
    refine ⟨Nat.le_trans grows more.1, fun within => ?_⟩
    obtain ⟨stepWithin, restWithin⟩ :=
      within_pq_split step.fork_le (fork_le_of_chainSteps steps) within
    -- The current epoch never decreases along a chain.
    --
    -- So the bound never decreases either.
    exact (active stepWithin).trans ((more.2 restWithin).mono (activityFixedEpoch_mono later))

/-- One step of a chain keeps activity up to the current epoch plus `MAX_SEED_LOOKAHEAD`.

The step must not cross into PQ, whose upgrade exits each unregistered validator. -/
theorem ChainStep.activeKept {forked after : ForkedBeaconState preset}
    (step : ChainStep config checks forked after)
    (within : PqUncrossed forked.fork after.fork) :
    ActiveKept (activityFixedEpoch forked.state) forked.state after.state :=
  (chainStep_kept step).2.1 within

/-- A run of steps of a chain keeps activity up to the fixed epoch of its start.

That is the current epoch of its start plus `MAX_SEED_LOOKAHEAD`.

The run must not cross into PQ: it ends before PQ or starts at PQ. -/
theorem activeKept_of_chainSteps {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    (within : PqUncrossed first.fork last.fork) :
    ActiveKept (activityFixedEpoch first.state) first.state last.state :=
  (chainSteps_kept steps).2 within

/-- Two runs of steps of a chain from one shared state list the same active validators.

That holds in each epoch up to the fixed epoch of the shared state.

That epoch is its current epoch plus `MAX_SEED_LOOKAHEAD`, capped at `2^64 - 1`.

Neither run may cross into PQ, whose upgrade changes the registry. -/
theorem getActiveValidatorIndices_eq_of_chainSteps {shared left right : ForkedBeaconState preset}
    (toLeft : Relation.ReflTransGen (ChainStep config checks) shared left)
    (toRight : Relation.ReflTransGen (ChainStep config checks) shared right) {epoch : Epoch}
    (fixed : epoch ≤ activityFixedEpoch shared.state)
    (leftWithin : PqUncrossed shared.fork left.fork)
    (rightWithin : PqUncrossed shared.fork right.fork) :
    getActiveValidatorIndices left.state epoch = getActiveValidatorIndices right.state epoch := by
  -- Each run keeps the activity of the shared state up to its fixed epoch.
  rw [(activeKept_of_chainSteps toLeft leftWithin).getActiveValidatorIndices_eq fixed,
    (activeKept_of_chainSteps toRight rightWithin).getActiveValidatorIndices_eq fixed]

/-- One step of a chain does not move the current epoch back. -/
theorem ChainStep.currentEpoch_le {forked after : ForkedBeaconState preset}
    (step : ChainStep config checks forked after) :
    getCurrentEpoch forked.state ≤ getCurrentEpoch after.state :=
  (chainStep_kept step).2.2

/-- A run of steps of a chain does not move the current epoch back. -/
theorem currentEpoch_le_of_chainSteps {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last) :
    getCurrentEpoch first.state ≤ getCurrentEpoch last.state := by
  induction steps with
  | refl => exact UInt64.le_refl _
  | tail _ step more => exact UInt64.le_trans more step.currentEpoch_le

/-- One step of a chain never shrinks the registry. -/
theorem ChainStep.registryGrows {forked after : ForkedBeaconState preset}
    (step : ChainStep config checks forked after) :
    forked.state.validators.data.size ≤ after.state.validators.data.size :=
  (chainStep_kept step).1

/-- A run of steps of a chain never shrinks the registry. -/
theorem registryGrows_of_chainSteps {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last) :
    first.state.validators.data.size ≤ last.state.validators.data.size :=
  (chainSteps_kept steps).1

/-! ## Exits start from activity at every chain step -/

private theorem ExitsStart.of_data_right {f g h : Fork} {state : BeaconState preset f}
    {middle : BeaconState preset g} {after : BeaconState preset h}
    (starts : ExitsStart state middle)
    (same : after.validators.data = middle.validators.data := by rfl) : ExitsStart state after := by
  intro i v w found read far assigned
  rw [same] at read
  exact starts i v w found read far assigned

/-- One slot starts exits only of activated validators, from Altair. -/
private theorem exitsStart_advanceSlot (altair : .altair ≤ fork)
    (computed : advanceSlot config checks state = .ok after) : ExitsStart state after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have first : BlockKeeps state run.cached :=
    BlockKeeps.of_validators (by rw [cachedEq]) (by rw [cachedEq])
  obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · rw [processEpoch_of_altair altair] at epochedOk
    exact ExitsStart.of_data_right
      ((first.trans (blockKeeps_processEpochAltair epochedOk)).2 altair)
  · rw [AdvanceSlotRun.result, same]
    exact ExitsStart.of_data_right (first.2 altair)

/-- From Electra and before PQ, an upgrade keeps the validators as the same sequence. -/
theorem upgradeNext_validators_of_electra {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (electra : .pectra ≤ pre.fork) (computed : upgradeNext config checks pre = .ok post)
    (early : post.val.fork < .pq) :
    post.val.state.validators.data = pre.state.validators.data := by
  obtain ⟨fork, state⟩ := pre
  change .pectra ≤ fork at electra
  cases fork
  case phase0 | altair | bellatrix | shapella | dencun => exact absurd electra (by decide)
  case pectra =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact (upgradeToFulu_spec upgraded).1
  case fusaka =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact (upgradeToGloas_spec upgraded).1
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact (upgradeHezeFields_lists _).1
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, -, rfl⟩ := computed
    exact absurd early (Nat.lt_irrefl _)
  all_goals
    simp only [upgradeNext] at computed
    cases computed

/-- From Electra and before PQ, an upgrade keeps the balances as the same sequence. -/
theorem upgradeNext_balances_of_electra {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (electra : .pectra ≤ pre.fork) (computed : upgradeNext config checks pre = .ok post)
    (early : post.val.fork < .pq) :
    post.val.state.balances.data = pre.state.balances.data := by
  obtain ⟨fork, state⟩ := pre
  change .pectra ≤ fork at electra
  cases fork
  case pectra =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact (upgradeToFulu_spec upgraded).2.1
  case fusaka =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact (upgradeToGloas_spec upgraded).2.1
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    cases upgraded
    rfl
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, -, rfl⟩ := computed
    exact absurd early (Nat.lt_irrefl _)
  case pq => exact absurd (Nat.lt_trans post.2 early) (Nat.lt_irrefl _)
  all_goals first | exact absurd electra (by decide) | cases computed

/-- Keeping every exit across two steps keeps every exit across both. -/
private theorem ExitsSame.trans {f g h : Fork} {a : BeaconState preset f}
    {b : BeaconState preset g} {c : BeaconState preset h} (one : ExitsSame a b)
    (two : ExitsSame b c) : ExitsSame a c := by
  intro j w read
  obtain ⟨v, found, equal⟩ := two j w read
  obtain ⟨u, found', equal'⟩ := one j v found
  exact ⟨u, found', equal.trans equal'⟩

/-- A step that starts exits only of activated validators, then keeps every exit, does too. -/
private theorem ExitsStart.of_same_right {f g h : Fork} {s : BeaconState preset f}
    {m : BeaconState preset g} {a : BeaconState preset h} (starts : ExitsStart s m)
    (same : ExitsSame m a) : ExitsStart s a := by
  intro i v w found read far assigned
  obtain ⟨z, middle, equal⟩ := same i w read
  exact starts i v z found middle far fun unset => assigned (equal.trans unset)

/-- Queueing a validator that is not yet active, at the Electra upgrade, keeps every exit. -/
private theorem ExitsSame.queuePreActivation {f : Fork} {first : BeaconState preset f}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (kept : ExitsSame first state) (computed : queuePreActivation state electra index = .ok after) :
    ExitsSame first after := by
  obtain ⟨validator, _, _, _, _, found, -, -, set₂, rfl⟩ :=
    Consensus.queuePreActivation_steps computed
  rw [getValidator_eq_getValidatorAt] at found
  rw [setValidator_eq_setValidatorAt] at set₂
  -- The validator write keeps its exit epoch; the last write changes only the pending deposits.
  have written := ExitsSame.setValidatorAt (old := validator) (set := set₂)
    (kept := by exact kept) (found := by exact found) (same := by rfl)
  exact written

/-- Queueing the excess balance of a validator, at the Electra upgrade, keeps every exit. -/
private theorem ExitsSame.queueCompoundingExcess {f : Fork} {first : BeaconState preset f}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork} {index : Nat}
    (kept : ExitsSame first state)
    (computed : queueCompoundingExcess state electra index = .ok after) :
    ExitsSame first after := by
  rcases queueCompoundingExcess_cases computed with rfl | ⟨_, -, -, queued⟩
  · exact kept
  · obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes queued
    exact kept

/-- The upgrade to Electra keeps every exit. -/
private theorem upgradeToElectra_exitsSame {pre : BeaconState preset .dencun}
    {after : BeaconState preset .pectra} (computed : upgradeToElectra config pre = .ok after) :
    ExitsSame pre after := by
  simp only [upgradeToElectra, bind_ok_iff] at computed
  obtain ⟨_, -, _, -, _, -, _, -, middle, queued, compounded⟩ := computed
  refine foldlM_ok_invariant (ExitsSame pre)
    (fun _ _ _ before step => before.queueCompoundingExcess step)
    (foldlM_ok_invariant (ExitsSame pre)
      (fun _ _ _ before step => before.queuePreActivation step) ?_ queued) compounded
  -- The fields carry over, so each validator is the one at its position before.
  intro j w read
  exact ⟨w, by simpa [carryFields, carryRooted] using read, rfl⟩

/-- From Altair and before PQ, an upgrade keeps every exit. -/
private theorem upgradeNext_exitsSame {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (altair : .altair ≤ pre.fork) (computed : upgradeNext config checks pre = .ok post)
    (early : post.val.fork < .pq) :
    ExitsSame pre.state post.val.state := by
  by_cases electra : .pectra ≤ pre.fork
  · have same := upgradeNext_validators_of_electra electra computed early
    exact fun _ w read => ⟨w, by rw [← same]; exact read, rfl⟩
  obtain ⟨fork, state⟩ := pre
  change .altair ≤ fork at altair
  change ¬ .pectra ≤ fork at electra
  cases fork
  case phase0 => exact absurd altair (by decide)
  case pectra | fusaka | glamsterdam | hegota | pq => exact absurd (by decide) electra
  case dencun =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact upgradeToElectra_exitsSame upgraded
  case altair | bellatrix | shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    intro j w read
    exact ⟨w, by simpa [carryFields, carryRooted] using read, rfl⟩
  -- Every other fork either comes before Altair or has no upgrade.
  all_goals
    first
    | exact absurd altair (by decide)
    | simp [upgradeNext, throw, throwThe, MonadExceptOf.throw] at computed

/-- From Altair, a chain step assigns an exit only to a validator activated by its start epoch.

Altair is where the proof starts: the epoch step before it has a proof of its own.

The step must not cross into PQ, whose upgrade exits each unregistered validator. -/
theorem ChainStep.exit_assigned_activated {forked after : ForkedBeaconState preset}
    (altair : .altair ≤ forked.fork) (step : ChainStep config checks forked after)
    (within : PqUncrossed forked.fork after.fork)
    {i : Nat} {v w : Validator} (before : forked.state.validators.data[i]? = some v)
    (later : after.state.validators.data[i]? = some w) (unset : v.exitEpoch = FAR_FUTURE_EPOCH)
    (set : w.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    v.activationEpoch ≤ getCurrentEpoch forked.state := by
  have starts : ExitsStart forked.state after.state := by
    cases step with
    | slot computed =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
      -- Before PQ the upgrades keep every exit, so they start none.
      have same := processUpgrades_induction_within
        (property := fun upgraded => .altair ≤ upgraded.fork ∧
          ExitsSame advanced upgraded.state)
        (fun {pre post} ⟨kept, exits⟩ stepOk early => ⟨Nat.le_trans kept (Nat.le_of_lt post.2),
          exits.trans (upgradeNext_exitsSame kept stepOk early)⟩)
        (forked := (⟨_, advanced⟩ : ForkedBeaconState preset))
        ⟨altair, fun _ w read => ⟨w, read, rfl⟩⟩ upgraded within
      exact (exitsStart_advanceSlot altair advancedOk).of_same_right same.2
    | block engine signed validateResult computed =>
      obtain ⟨run, rfl⟩ := applySignedBlock_steps computed
      have blockOk := run.processedOk
      exact (blockKeeps_processBlock blockOk).2 altair
  exact starts i v w before later unset set

/-! ## Activity through block operations -/

/-- The block header keeps the slot and activity. -/
theorem activeStep_processBlockHeader {block : BeaconBlock preset fork}
    (computed : processBlockHeader state block = .ok after) : ActiveStep state after :=
  ((blockKeeps_processBlockHeader computed).1).2

/-- The execution part of a block keeps the slot and activity. -/
theorem activeStep_processBlockExecution {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork}
    (computed : processBlockExecution config checks engine state body bellatrix = .ok after) :
    ActiveStep state after :=
  (stepKeeps_processBlockExecution computed).2

/-- The RANDAO reveal keeps the slot and activity. -/
theorem activeStep_processRandao {body : BeaconBlockBody preset fork}
    (computed : processRandao config checks state body = .ok after) : ActiveStep state after :=
  (blockKeeps_processRandao computed).1.2

/-- The vote on the deposit contract keeps the slot and activity. -/
theorem activeStep_processEth1Data {before : fork < .hegota}
    {body : BeaconBlockBody preset fork}
    (computed : processEth1Data before state body = .ok after) : ActiveStep state after :=
  (stepKeeps_processEth1Data computed).2

/-- A proposer slashing keeps the slot and activity. -/
theorem activeStep_processProposerSlashing {slashing : ProposerSlashing _}
    (computed : processProposerSlashing config checks state slashing = .ok after) :
    ActiveStep state after :=
  (stepKeeps_processProposerSlashing computed).2

/-- An attester slashing keeps the slot and activity. -/
theorem activeStep_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    ActiveStep state after :=
  (stepKeeps_processAttesterSlashing computed).2

/-- An attestation keeps the slot and activity. -/
theorem activeStep_processAttestation {attestation : Attestation preset fork}
    {parentSlot : Slot}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    ActiveStep state after :=
  (stepKeeps_processAttestation computed).2

/-- A deposit keeps the slot and activity. -/
theorem activeStep_processDeposit {before : fork < .hegota} {deposit : Deposit}
    (computed : processDeposit config checks before state deposit = .ok after) :
    ActiveStep state after :=
  (stepKeeps_processDeposit computed).2

/-- A voluntary exit keeps the slot and activity. -/
theorem activeStep_processVoluntaryExit {signed : SignedVoluntaryExit}
    (computed : processVoluntaryExit config checks state signed = .ok after) :
    ActiveStep state after :=
  (stepKeeps_processVoluntaryExit computed).2

/-- A change to an execution address keeps the slot and activity. -/
theorem activeStep_processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    (computed : processBlsToExecutionChange config checks state signed = .ok after) :
    ActiveStep state after :=
  (stepKeeps_processBlsToExecutionChange computed).2

/-- A deposit request keeps the slot and activity. -/
theorem activeStep_processDepositRequest {electra : .pectra ≤ fork}
    {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) :
    ActiveStep state after :=
  (blockKeeps_processDepositRequest computed).1.2

/-- A withdrawal request keeps the slot and activity. -/
theorem activeStep_processWithdrawalRequest {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    ActiveStep state after :=
  (blockKeeps_processWithdrawalRequest computed).1.2

/-- From PQ, a voluntary exit request keeps the slot and activity. -/
theorem activeStep_processVoluntaryExitRequest {pq : .pq ≤ fork}
    {request : VoluntaryExitRequest}
    (computed : processVoluntaryExitRequest config state pq request = .ok after) :
    ActiveStep state after :=
  (blockKeeps_processVoluntaryExitRequest computed).1.2

/-- A consolidation request keeps the slot and activity. -/
theorem activeStep_processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after) :
    ActiveStep state after :=
  (blockKeeps_processConsolidationRequest computed).1.2

/-- Two states that chain steps reach from one state have the same count of committees per slot.

The epoch must be at most the current epoch of the common state plus `MAX_SEED_LOOKAHEAD`.

That bound is capped at `2^64 - 1`.

Neither run may cross into PQ, whose upgrade changes the registry and the rule of the count.
-/
theorem getCommitteeCountPerSlot_eq_of_chainSteps {config : Config} {checks : SignatureChecks}
    {base duty last : ForkedBeaconState preset} {epoch : Epoch}
    -- The epoch is at most the current epoch of the common state plus `MAX_SEED_LOOKAHEAD`.
    (fixed : epoch ≤ activityFixedEpoch base.state)
    -- Chain steps reach the duty state from the common state.
    (toDuty : Relation.ReflTransGen (ChainStep config checks) base duty)
    -- Chain steps reach the later state from the common state.
    (toLast : Relation.ReflTransGen (ChainStep config checks) base last)
    -- The run to the duty state does not cross into PQ.
    (dutyWithin : PqUncrossed base.fork duty.fork)
    -- The run to the later state does not cross into PQ.
    (lastWithin : PqUncrossed base.fork last.fork) :
    getCommitteeCountPerSlot config last.state epoch =
      getCommitteeCountPerSlot config duty.state epoch := by
  -- Both states are before PQ, or both are from PQ, so the two forks give one rule of the count.
  have rules : getCommitteeCountPerSlot config last.state epoch =
      getCommitteeCountPerSlot config last.state epoch duty.fork := by
    by_cases late : Fork.pq ≤ duty.fork
    · have lastLate : Fork.pq ≤ last.fork := Nat.le_trans
        (dutyWithin.resolve_left (Nat.not_lt.mpr late)) (fork_le_of_chainSteps toLast)
      simp only [getCommitteeCountPerSlot, committeeCountOf, late, lastLate, ↓reduceIte]
    · have lastEarly : ¬Fork.pq ≤ last.fork := fun lastLate => late (Nat.le_trans
        (lastWithin.resolve_left (Nat.not_lt.mpr lastLate)) (fork_le_of_chainSteps toDuty))
      simp only [getCommitteeCountPerSlot, committeeCountOf, late, lastEarly, ↓reduceIte]
  rw [rules]
  have keptLast := activeKept_of_chainSteps toLast lastWithin
  have keptDuty := activeKept_of_chainSteps toDuty dutyWithin
  exact (keptLast.getCommitteeCountPerSlot_eq fixed duty.fork).trans
    (keptDuty.getCommitteeCountPerSlot_eq fixed duty.fork).symm

end EthLib.Consensus
