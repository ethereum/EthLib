module

public import EthLib.Consensus.Proofs.Mutators

/-!
# Proofs: frames of the beacon state

A frame is a relation between two states that each state has with itself and that chains.

The named frames of the transition proofs are such relations, with more fields.

A proof carries a frame through the steps of a transition.

A fold keeps a frame when each of its steps does.

The mutators of the registry write only a few fields of the state.

So each relation that these writes keep is kept by each of these mutators.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

/-! ## Frames -/

/-- The laws of a frame: each value has the relation with itself, and the relation chains. -/
structure KeptLaws {σ : Type} (R : σ → σ → Prop) : Prop where
  refl : ∀ s, R s s
  trans : ∀ {s t u}, R s t → R t u → R s u

namespace KeptLaws

variable {σ : Type} {R S : σ → σ → Prop}

/-- One reading of the two values is the same. -/
theorem eq {α : Type} (read : σ → α) : KeptLaws fun s t => read t = read s :=
  ⟨fun _ => rfl, fun one two => two.trans one⟩

/-- Two frames hold together. -/
theorem and (one : KeptLaws R) (two : KeptLaws S) : KeptLaws fun s t => R s t ∧ S s t :=
  ⟨fun s => ⟨one.refl s, two.refl s⟩, fun first second =>
    ⟨one.trans first.1 second.1, two.trans first.2 second.2⟩⟩

/-- A successful fold keeps a frame when each successful step does. -/
theorem foldlM (laws : KeptLaws R) {α ε : Type} {step : σ → α → Except ε σ}
    (keeps : ∀ s x t, step s x = .ok t → R s t) {items : List α} {first last : σ}
    (computed : items.foldlM step first = .ok last) : R first last :=
  foldlM_ok_rel R laws.refl laws.trans keeps computed

end KeptLaws

/-! ## The writes of the registry mutators -/

variable {preset : Preset} {fork : Base.Fork} {config : Config}
  {state after : BeaconState preset fork}

/-- The fields that the registry mutators, the deposits and the validator requests write. -/
structure RegistryWrites (preset : Preset) (fork : Base.Fork) where
  eth1DepositIndex : Until .hegota fork UInt64
  validators : Validators preset fork
  balances : Balances preset fork
  slashings : RootedVector Gwei preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat
  previousEpochParticipation : Since .altair fork (EpochParticipation preset fork)
  currentEpochParticipation : Since .altair fork (EpochParticipation preset fork)
  inactivityScores : Since .altair fork (InactivityScores preset fork)
  depositRequestsStartIndex : During .pectra .hegota fork UInt64
  exitBalanceToConsume : Since .pectra fork Gwei
  earliestExitEpoch : Since .pectra fork Epoch
  consolidationBalanceToConsume : Since .pectra fork Gwei
  earliestConsolidationEpoch : Since .pectra fork Epoch
  pendingDeposits : Since .pectra fork (PendingDeposits preset fork)
  pendingPartialWithdrawals : Since .pectra fork (PendingPartialWithdrawals preset fork)
  pendingConsolidations : Since .pectra fork (PendingConsolidations preset fork)
  builderPendingPayments : Since .glamsterdam fork (BuilderPendingPayments preset)
  validatorPqRegistrations : During .hegota .pq fork ValidatorPQRegistrations
  validatorPreregistrations : Since .pq fork ValidatorPreregistrations

/-- The written fields of a state. -/
def RegistryWrites.of (state : BeaconState preset fork) : RegistryWrites preset fork :=
  ⟨state.eth1DepositIndex, state.validators, state.balances, state.slashings,
    state.previousEpochParticipation, state.currentEpochParticipation, state.inactivityScores,
    state.depositRequestsStartIndex, state.exitBalanceToConsume, state.earliestExitEpoch,
    state.consolidationBalanceToConsume, state.earliestConsolidationEpoch, state.pendingDeposits,
    state.pendingPartialWithdrawals, state.pendingConsolidations, state.builderPendingPayments,
    state.validatorPqRegistrations, state.validatorPreregistrations⟩

/-- The state with each written field replaced by its value in the writes. -/
abbrev RegistryWrites.apply (writes : RegistryWrites preset fork)
    (state : BeaconState preset fork) : BeaconState preset fork :=
  { state with
    eth1DepositIndex := writes.eth1DepositIndex
    validators := writes.validators
    balances := writes.balances
    slashings := writes.slashings
    previousEpochParticipation := writes.previousEpochParticipation
    currentEpochParticipation := writes.currentEpochParticipation
    inactivityScores := writes.inactivityScores
    depositRequestsStartIndex := writes.depositRequestsStartIndex
    exitBalanceToConsume := writes.exitBalanceToConsume
    earliestExitEpoch := writes.earliestExitEpoch
    consolidationBalanceToConsume := writes.consolidationBalanceToConsume
    earliestConsolidationEpoch := writes.earliestConsolidationEpoch
    pendingDeposits := writes.pendingDeposits
    pendingPartialWithdrawals := writes.pendingPartialWithdrawals
    pendingConsolidations := writes.pendingConsolidations
    builderPendingPayments := writes.builderPendingPayments
    validatorPqRegistrations := writes.validatorPqRegistrations
    validatorPreregistrations := writes.validatorPreregistrations }

/-- A step that changes at most the fields that the mutators of the registry write. -/
def WritesRegistry (state after : BeaconState preset fork) : Prop :=
  ∃ writes : RegistryWrites preset fork, after = writes.apply state

namespace WritesRegistry

/-- A state that differs from another only in the written fields is a step from it.

Lean checks the equation by unfolding both states, field by field. -/
theorem of_eq (same : after = (RegistryWrites.of after).apply state := by rfl) :
    WritesRegistry state after :=
  ⟨_, same⟩

theorem laws : KeptLaws (@WritesRegistry preset fork) :=
  ⟨fun _ => of_eq, fun ⟨_, one⟩ ⟨writes, two⟩ => ⟨writes, by rw [two, one]⟩⟩

theorem refl (state : BeaconState preset fork) : WritesRegistry state state :=
  laws.refl state

theorem trans {middle : BeaconState preset fork} (one : WritesRegistry state middle)
    (two : WritesRegistry middle after) : WritesRegistry state after :=
  laws.trans one two

/-- A relation that each write of the registry keeps is kept by each such step. -/
theorem keeps {R : BeaconState preset fork → BeaconState preset fork → Prop}
    (kept : ∀ (state : BeaconState preset fork) (writes : RegistryWrites preset fork),
      R state (writes.apply state))
    (step : WritesRegistry state after) : R state after := by
  obtain ⟨writes, rfl⟩ := step
  exact kept state writes

end WritesRegistry

/-! ## The mutators -/

theorem writesRegistry_setValidatorAt {position : Nat} {validator : Validator}
    (set : state.setValidatorAt position validator = .ok after) : WritesRegistry state after := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok set
  exact .of_eq

theorem writesRegistry_setValidator {index : ValidatorIndex} {validator : Validator}
    (set : state.setValidator index validator = .ok after) : WritesRegistry state after :=
  writesRegistry_setValidatorAt (by rwa [← setValidator_eq_setValidatorAt])

theorem writesRegistry_setBalance {index : ValidatorIndex} {balance : Gwei}
    (set : state.setBalance index balance = .ok after) : WritesRegistry state after := by
  obtain ⟨_, rfl⟩ := setBalance_ok set
  exact .of_eq

theorem writesRegistry_increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) : WritesRegistry state after := by
  obtain ⟨_, set⟩ := increaseBalance_ok computed
  exact writesRegistry_setBalance set

theorem writesRegistry_decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state index delta = .ok after) : WritesRegistry state after := by
  obtain ⟨_, set⟩ := decreaseBalance_ok computed
  exact writesRegistry_setBalance set

theorem writesRegistry_exitEpochAndUpdateChurnAtFork {exitBalance : Gwei} {exitEpoch : Epoch}
    (computed : exitEpochAndUpdateChurnAtFork config state exitBalance = .ok (after, exitEpoch)) :
    WritesRegistry state after := by
  obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq computed
  exact .of_eq

theorem writesRegistry_initiateValidatorExit {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after) :
    WritesRegistry state after := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok computed
  · exact .refl _
  · have removed : WritesRegistry state (removeValidatorPqRegistration state index) := .of_eq
    exact removed.trans ((writesRegistry_exitEpochAndUpdateChurnAtFork queue).trans
      (writesRegistry_setValidator set))

theorem writesRegistry_slashValidator {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    WritesRegistry state after := by
  obtain ⟨run, rfl⟩ := slashValidator_ok computed
  -- The slashed balances are written between the mark and the lowered balance.
  have marked : WritesRegistry run.marked { run.marked with slashings := run.slashings } :=
    .of_eq
  rw [run.result_writes]
  exact (writesRegistry_initiateValidatorExit run.exitedOk).trans <|
    (writesRegistry_setValidator run.markedOk).trans <| marked.trans <|
    (writesRegistry_decreaseBalance run.loweredOk).trans <|
    (writesRegistry_increaseBalance run.raisedOk).trans <|
    (writesRegistry_increaseBalance run.lastOk).trans .of_eq

theorem writesRegistry_addPendingDeposit {electra : .pectra ≤ fork} {deposit : PendingDeposit}
    (computed : addPendingDeposit state electra deposit = .ok after) :
    WritesRegistry state after := by
  obtain ⟨_, rfl⟩ := addPendingDeposit_eq computed
  exact .of_eq

theorem writesRegistry_queueExcessActiveBalance {electra : .pectra ≤ fork}
    {index : ValidatorIndex} (computed : queueExcessActiveBalance state electra index = .ok after) :
    WritesRegistry state after := by
  obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes computed
  exact .of_eq

theorem writesRegistry_switchToCompoundingValidator {electra : .pectra ≤ fork}
    {index : ValidatorIndex}
    (computed : switchToCompoundingValidator state electra index = .ok after) :
    WritesRegistry state after := by
  obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps computed
  exact (writesRegistry_setValidator run.switchedOk).trans
    (writesRegistry_queueExcessActiveBalance run.queuedOk)

end EthLib.Consensus
