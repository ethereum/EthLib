module

public import EthLib.Consensus.Proofs.Transition.BalanceNotRaisedBlock
public import EthLib.Consensus.Proofs.Transition.InactivityLeakBetween
import EthLib.Consensus.Proofs.Transition.BalanceCappedWithdrawals
import EthLib.Consensus.Proofs.Transition.EffectiveKept
import EthLib.Consensus.Proofs.Transition.BuilderRequests
import EthLib.Consensus.Proofs.Transition.ValidatorKeys
import EthLib.Consensus.Proofs.Transition.Withdrawals
import Batteries.Data.UInt

/-!
# Proofs: a block keeps the capped balance of a validator that does not act against it

The capped balance of a validator is the lesser of its balance and its largest effective balance.

A block lowers a balance in a few ways:

- A proposer or attester slashing charges the validator it slashes.
- From Altair to Heze, the sync aggregate charges each member of the committee whose bit is not set.
- From Capella, a withdrawal lowers the balance that it names.
- From Electra, a withdrawal request queues a partial withdrawal.
- From Electra, a request to switch to compounding moves the balance above the activation balance.

Every other step of a block raises a balance or keeps it.

The withdrawal sweep takes only the part of a balance above the largest effective balance.

So it keeps the capped balance, unless the validator may withdraw all of it.

A queued partial withdrawal can take more.

The conditions exclude it and the other ways, each an act of the validator or a fault of it.

A slot that ends no epoch keeps every balance and the registry.

The module follows a validator through any sequence of such slots and blocks.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}

/-- The lesser of the balance at a position and a cap does not fall from one state to another.

A position with no balance in the first state counts as not lowered. -/
def CappedNotLowered (index : Nat) (cap : Gwei) (state after : BeaconState preset fork) :
    Prop :=
  ∀ earlier, state.balances.data[index]? = some earlier →
    ∃ later, after.balances.data[index]? = some later ∧ min earlier cap ≤ min later cap

/-- A state lowers no capped balance under itself. -/
theorem CappedNotLowered.refl (index : Nat) (cap : Gwei) (state : BeaconState preset fork) :
    CappedNotLowered index cap state state :=
  fun earlier found => ⟨earlier, found, UInt64.le_refl _⟩

/-- Two steps that lower no capped balance at a position lower none there. -/
theorem CappedNotLowered.trans {index : Nat} {cap : Gwei}
    {first second third : BeaconState preset fork}
    (one : CappedNotLowered index cap first second)
    (two : CappedNotLowered index cap second third) :
    CappedNotLowered index cap first third := by
  intro earlier found
  obtain ⟨middle, atMiddle, low⟩ := one earlier found
  obtain ⟨later, atThird, lower⟩ := two middle atMiddle
  exact ⟨later, atThird, UInt64.le_trans low lower⟩

/-- A step that keeps the balances lowers no capped balance. -/
theorem CappedNotLowered.of_balances (same : after.balances = state.balances) (index : Nat)
    (cap : Gwei) : CappedNotLowered index cap state after := by
  intro earlier found
  exact ⟨earlier, by rw [same]; exact found, UInt64.le_refl _⟩

/-- No withdrawal, consolidation or voluntary exit request comes from a key.

Here the requests are those among the execution requests.

A consolidation request comes from the key of its source.

From PQ a voluntary exit request names the request form of a leanXMSS key.

This excludes more than a block needs: only a switch to compounding lowers a balance at once.

A withdrawal request only queues a partial withdrawal or starts an exit.

From PQ a voluntary exit request only starts an exit. -/
def ExecutionRequests.NoneFrom (key : Cryptography.Bls.BLSPubkey)
    (requests : ExecutionRequests preset fork) : Prop :=
  (∀ request ∈ requests.withdrawals.data, request.validatorPubkey ≠ key) ∧
    (∀ request ∈ requests.consolidations.data, request.sourcePubkey ≠ key) ∧
    ∀ pq : .pq ≤ fork, ∀ request ∈ (requests.voluntaryExits pq).data,
      requestPubkey request.pubkey ≠ key

/-! ## Balances that do not fall -/

/-- A step keeps the balance at a position from falling.

The validator there keeps its key and its largest effective balance. -/
private def Rise (index : Nat) (state after : BeaconState preset fork) : Prop :=
  (∀ earlier, state.balances.data[index]? = some earlier →
    ∃ later, after.balances.data[index]? = some later ∧ earlier ≤ later) ∧
  ∀ validator, state.validators.data[index]? = some validator →
    ∃ now, after.validators.data[index]? = some now ∧ now.pubkey = validator.pubkey ∧
      maxEffectiveBalanceAtFork preset fork now =
        maxEffectiveBalanceAtFork preset fork validator

/-- A state keeps its own balances and validators. -/
private theorem Rise.refl (index : Nat) (state : BeaconState preset fork) :
    Rise index state state :=
  ⟨fun earlier found => ⟨earlier, found, UInt64.le_refl _⟩,
    fun validator found => ⟨validator, found, rfl, rfl⟩⟩

/-- Two steps that keep a balance from falling keep it from falling. -/
private theorem Rise.trans {index : Nat} {first second third : BeaconState preset fork}
    (one : Rise index first second) (two : Rise index second third) : Rise index first third := by
  refine ⟨fun earlier found => ?_, fun validator found => ?_⟩
  · obtain ⟨middle, atMiddle, low⟩ := one.1 earlier found
    obtain ⟨later, atLater, lower⟩ := two.1 middle atMiddle
    exact ⟨later, atLater, UInt64.le_trans low lower⟩
  · obtain ⟨middle, atMiddle, key, cap⟩ := one.2 validator found
    obtain ⟨now, atNow, key', cap'⟩ := two.2 middle atMiddle
    exact ⟨now, atNow, key'.trans key, cap'.trans cap⟩

/-- A step that keeps the balance and the validator at a position keeps them. -/
private theorem Rise.of_get {index : Nat}
    (balance : after.balances.data[index]? = state.balances.data[index]?)
    (validator : after.validators.data[index]? = state.validators.data[index]?) :
    Rise index state after :=
  ⟨fun earlier found => ⟨earlier, balance.trans found, UInt64.le_refl _⟩,
    fun old found => ⟨old, validator.trans found, rfl, rfl⟩⟩

/-- A step that keeps the balances and the registry keeps them at each position. -/
private theorem Rise.of_eq (balances : after.balances = state.balances)
    (validators : after.validators = state.validators) (index : Nat) : Rise index state after :=
  Rise.of_get (by rw [balances]) (by rw [validators])

/-- A fold keeps a balance from falling when each step does, given the steps so far. -/
private theorem Rise.foldlM {index : Nat} {α ε : Type}
    {step : BeaconState preset fork → α → Except ε (BeaconState preset fork)}
    {start : BeaconState preset fork} {items : List α}
    (each : ∀ u x v, x ∈ items → Rise index start u → step u x = .ok v → Rise index u v)
    {first last : BeaconState preset fork} (held : Rise index start first)
    (computed : items.foldlM step first = .ok last) : Rise index start last :=
  foldlM_ok_invariant_of_mem (Rise index start)
    (fun u x v member held ok => held.trans (each u x v member held ok)) held computed

/-- A balance that does not fall keeps its lesser value with any cap. -/
private theorem Rise.capped {index : Nat} (rise : Rise index state after) (cap : Gwei) :
    CappedNotLowered index cap state after := by
  intro earlier found
  obtain ⟨later, atLater, low⟩ := rise.1 earlier found
  refine ⟨later, atLater, ?_⟩
  rw [UInt64.le_iff_toNat_le] at low ⊢
  rw [UInt64.toNat_min, UInt64.toNat_min]
  omega

/-- The validator at a position has the key it had, when the registry grows. -/
private theorem Rise.keyed {index : Nat} (rise : Rise index state after) {validator : Validator}
    (found : state.validators.data[index]? = some validator) :
    ∃ now, after.validators.data[index]? = some now ∧ now.pubkey = validator.pubkey := by
  obtain ⟨now, atNow, key, -⟩ := rise.2 validator found
  exact ⟨now, atNow, key⟩

/-- Raising a balance keeps every balance from falling. -/
private theorem rise_increaseBalance {position : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state position delta = .ok after) (index : Nat) :
    Rise index state after := by
  obtain ⟨inside, fits, rfl⟩ := increaseBalance_eq_ok_iff.mp computed
  refine ⟨fun earlier found => ?_, fun validator found => ⟨validator, found, rfl, rfl⟩⟩
  simp only [BeaconState.putBalance, Array.getElem?_set]
  split
  · rename_i same
    subst same
    rw [Array.getElem?_eq_getElem inside, Option.some.injEq] at found
    subst found
    refine ⟨_, rfl, ?_⟩
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt fits]
    omega
  · exact ⟨earlier, found, UInt64.le_refl _⟩

/-- Writing a balance at another position keeps the balance at this one. -/
private theorem rise_setBalance {position : ValidatorIndex} {balance : Gwei}
    (set : state.setBalance position balance = .ok after) {index : Nat}
    (other : position.toNat ≠ index) : Rise index state after := by
  obtain ⟨inside, rfl⟩ := setBalance_ok set
  exact Rise.of_get (by simp only [BeaconState.putBalance, Array.getElem?_set, other,
    ↓reduceIte]) rfl

/-- Lowering the balance at another position keeps the balance at this one. -/
private theorem rise_decreaseBalance {position : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state position delta = .ok after) {index : Nat}
    (other : position.toNat ≠ index) : Rise index state after := by
  obtain ⟨_, set⟩ := decreaseBalance_ok computed
  exact rise_setBalance set other

/-- A write of a validator keeps the balances.

At the position it must keep the key and the largest effective balance. -/
private theorem rise_setValidator {position : ValidatorIndex} {validator : Validator}
    (set : state.setValidator position validator = .ok after) {index : Nat}
    (same : position.toNat = index → ∀ old, state.validators.data[index]? = some old →
      validator.pubkey = old.pubkey ∧ maxEffectiveBalanceAtFork preset fork validator =
        maxEffectiveBalanceAtFork preset fork old) :
    Rise index state after := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  refine ⟨fun earlier found => ⟨earlier, found, UInt64.le_refl _⟩, fun old found => ?_⟩
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set]
  split
  · rename_i here
    exact ⟨validator, rfl, same here old found⟩
  · exact ⟨old, found, rfl, rfl⟩

/-- A write of a validator that keeps its credentials and key keeps a balance from falling. -/
private theorem rise_setValidator_of_get {position : ValidatorIndex} {validator old : Validator}
    (found : getValidator state position = .ok old)
    (set : state.setValidator position validator = .ok after)
    (key : validator.pubkey = old.pubkey)
    (credentials : validator.withdrawalCredentials = old.withdrawalCredentials) (index : Nat) :
    Rise index state after := by
  refine rise_setValidator set fun here current atCurrent => ?_
  have read := getValidator_eq_ok_iff.mp found
  rw [here, atCurrent, Option.some.injEq] at read
  subst read
  refine ⟨key, ?_⟩
  unfold maxEffectiveBalanceAtFork getMaxEffectiveBalance hasCompoundingWithdrawalCredential
  rw [credentials]

/-- An exit keeps a balance from falling.

It keeps the key and the largest effective balance of each validator. -/
private theorem rise_initiateValidatorExit {position : ValidatorIndex}
    (computed : initiateValidatorExit config state position = .ok after) (index : Nat) :
    Rise index state after := by
  obtain ⟨validator, found, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact Rise.refl _ _
  · obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
    exact rise_setValidator_of_get (old := validator) (by exact found) set rfl rfl index

/-- A slashing of another validator keeps the balance of this one from falling. -/
private theorem rise_slashValidator {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after)
    {index : Nat} (other : slashedIndex.toNat ≠ index) : Rise index state after := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  have cancelled : Rise index run.whistleblowerPaid after := by
    rw [done, run.result_writes]
    exact Rise.of_eq rfl rfl index
  exact (rise_initiateValidatorExit run.exitedOk index).trans <|
    ((rise_setValidator_of_get run.validatorOk run.markedOk rfl rfl index).trans
      (Rise.of_eq rfl rfl index)).trans <|
    (rise_decreaseBalance run.loweredOk other).trans <|
    (rise_increaseBalance run.raisedOk index).trans <|
    (rise_increaseBalance run.whistleblowerPaidOk index).trans cancelled

/-- A proposer slashing of another validator keeps the balance of this one from falling. -/
private theorem rise_processProposerSlashing {slashing : ProposerSlashing _}
    (computed : processProposerSlashing config checks state slashing = .ok after) {index : Nat}
    (other : slashing.signedHeader1.message.proposerIndex.toNat ≠ index) :
    Rise index state after := by
  have slashed := slashValidator_of_processProposerSlashing computed
  exact rise_slashValidator slashed other

/-- An attester slashing of other validators keeps the balance of this one from falling. -/
private theorem rise_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) {index : Nat}
    (other : ∀ slashed ∈ slashingIndices slashing, slashed.toNat ≠ index) :
    Rise index state after := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing computed
  refine foldlM_ok_invariant_of_mem (fun step => Rise index state step.1)
    (fun step slashed next member held ok => ?_)
    (show Rise index state (state, false).1 from Rise.refl index state) folded
  obtain ⟨middle, slashedAny⟩ := step
  obtain ⟨run, rfl⟩ := slashIfSlashable_steps ok
  exact run.result_of slashedAny held fun _ _ slashedOk =>
    held.trans (rise_slashValidator slashedOk (other slashed member))

/-- An attestation keeps every balance from falling, and the registry. -/
private theorem rise_processAttestation {attestation : Attestation preset fork}
    {parentSlot : Slot}
    (computed : processAttestation config checks state parentSlot attestation = .ok after)
    (index : Nat) : Rise index state after := by
  have registry := processAttestation_registry computed
  refine ⟨?_, fun validator found => ⟨validator, by rw [registry.1]; exact found, rfl, rfl⟩⟩
  by_cases altair : Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair] at computed
    obtain ⟨_, _, _, _, -, -, -, -, _, -, -, balances⟩ :=
      processAttestationAltair_balance computed
    intro earlier found
    obtain ⟨final, atFinal, value⟩ := balances index earlier found
    exact ⟨final, atFinal, UInt64.le_iff_toNat_le.mpr (by omega)⟩
  · obtain ⟨_, _, _, _, _, recorded, _⟩ :=
      processAttestation_records (Nat.lt_of_not_le altair) computed
    have kept := recordPendingAttestation_ok recorded
    intro earlier found
    refine ⟨earlier, ?_, UInt64.le_refl _⟩
    split at kept <;>
    · obtain ⟨_, rest⟩ := kept
      rw [← rest] at found
      exact found

/-- A new validator lands after the registry, so it keeps a position of it. -/
private theorem rise_addValidatorToRegistry {pubkey : Cryptography.Bls.BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    {extras : DepositExtras}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount extras = .ok after)
    {index : Nat} (inside : index < state.validators.data.size) : Rise index state after := by
  have pushed := addValidatorToRegistry_validators_eq_push computed
  refine ⟨fun earlier found =>
    ⟨earlier, addValidatorToRegistry_balance computed inside found, UInt64.le_refl _⟩,
    fun validator found => ⟨validator, ?_, rfl, rfl⟩⟩
  rw [pushed, Array.getElem?_push, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  exact found

/-- A deposit keeps a balance of the registry from falling. -/
private theorem rise_applyDeposit {pubkey : Cryptography.Bls.BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei} {signature : Cryptography.Bls.BLSSignature}
    (computed : applyDeposit config checks state pubkey withdrawalCredentials amount signature =
      .ok after)
    {index : Nat} (inside : index < state.validators.data.size) : Rise index state after := by
  rcases applyDeposit_cases computed with rfl | ⟨_, _, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨_, computed⟩
  · exact Rise.refl _ _
  · exact Rise.of_eq rfl rfl index
  · exact (rise_addValidatorToRegistry added inside).trans (Rise.of_eq rfl rfl index)
  · rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨_, added⟩
    · exact Rise.refl _ _
    · exact rise_increaseBalance raised index
    · exact rise_addValidatorToRegistry added inside

/-- A deposit of a block keeps a balance of the registry from falling. -/
private theorem rise_processDeposit {before : fork < .hegota} {deposit : Deposit}
    (computed : processDeposit config checks before state deposit = .ok after) {index : Nat}
    (inside : index < state.validators.data.size) : Rise index state after := by
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok computed
  exact (Rise.of_eq (after := { state with eth1DepositIndex := fun _ => next }) rfl rfl
    index).trans (rise_applyDeposit applied inside)

/-- The BLS prefix is not the compounding prefix. -/
private theorem bls_ne_compounding :
    (BLS_WITHDRAWAL_PREFIX[0] == COMPOUNDING_WITHDRAWAL_PREFIX[0]) = false := by
  decide

/-- The execution address prefix is not the compounding prefix. -/
private theorem eth1_ne_compounding :
    (ETH1_ADDRESS_WITHDRAWAL_PREFIX[0] == COMPOUNDING_WITHDRAWAL_PREFIX[0]) = false := by
  decide

/-- A change of BLS credentials keeps every balance and each largest effective balance.

Neither BLS credentials nor credentials with an address are compounding. -/
private theorem rise_processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    (computed : processBlsToExecutionChange config checks state signed = .ok after)
    (index : Nat) : Rise index state after := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok computed
  have found := run.validatorOk
  have bls := run.blsPrefix
  have set := run.nextOk
  refine rise_setValidator set fun here current atCurrent => ?_
  have read := getValidator_eq_ok_iff.mp found
  rw [here, atCurrent, Option.some.injEq] at read
  subst read
  refine ⟨rfl, ?_⟩
  simp only [maxEffectiveBalanceAtFork, getMaxEffectiveBalance,
    hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential,
    eth1WithdrawalCredentials_prefix, bls, bls_ne_compounding, eth1_ne_compounding]

/-! ## Steps that keep the validator and its balance -/

/-- A step keeps the balance and the validator at a position.

When no queued partial withdrawal names the position before it, none names it after it. -/
private def Still (index : Nat) (state after : BeaconState preset fork) : Prop :=
  after.balances.data[index]? = state.balances.data[index]? ∧
    after.validators.data[index]? = state.validators.data[index]? ∧
    ((∀ electra : .pectra ≤ fork, ∀ pending ∈ (state.pendingPartialWithdrawals electra).data,
        pending.validatorIndex.toNat ≠ index) →
      ∀ electra : .pectra ≤ fork, ∀ pending ∈ (after.pendingPartialWithdrawals electra).data,
        pending.validatorIndex.toNat ≠ index)

/-- A state keeps its own balance and validator. -/
private theorem Still.refl (index : Nat) (state : BeaconState preset fork) :
    Still index state state :=
  ⟨rfl, rfl, id⟩

/-- Two steps that keep the balance and the validator keep them. -/
private theorem Still.trans {index : Nat} {first second third : BeaconState preset fork}
    (one : Still index first second) (two : Still index second third) :
    Still index first third :=
  ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2 ∘ one.2.2⟩

/-- A step that keeps the balances, the registry and the queued partial withdrawals keeps them. -/
private theorem Still.of_eq (balances : after.balances = state.balances)
    (validators : after.validators = state.validators)
    (pending : after.pendingPartialWithdrawals = state.pendingPartialWithdrawals) (index : Nat) :
    Still index state after :=
  ⟨by rw [balances], by rw [validators], by rw [pending]; exact id⟩

/-- A step that keeps the balance and the validator at a position keeps a balance from falling. -/
private theorem Still.rise {index : Nat} (still : Still index state after) :
    Rise index state after :=
  Rise.of_get still.1 still.2.1

/-- A fold keeps the balance and the validator when each step does, given the steps so far. -/
private theorem Still.foldlM {index : Nat} {α ε : Type}
    {step : BeaconState preset fork → α → Except ε (BeaconState preset fork)}
    {start : BeaconState preset fork} {items : List α}
    (each : ∀ u x v, x ∈ items → Still index start u → step u x = .ok v → Still index u v)
    {first last : BeaconState preset fork} (held : Still index start first)
    (computed : items.foldlM step first = .ok last) : Still index start last :=
  foldlM_ok_invariant_of_mem (Still index start)
    (fun u x v member held ok => held.trans (each u x v member held ok)) held computed

/-- The first position with a key is not that of a validator with another key. -/
private theorem findValidatorByPubkey_ne {key : Cryptography.Bls.BLSPubkey}
    {position : Fin state.validators.data.size}
    (located : findValidatorByPubkey state key = some position)
    {index : Nat} {validator : Validator} (found : state.validators.data[index]? = some validator)
    (other : key ≠ validator.pubkey) : position.val ≠ index := by
  intro same
  unfold findValidatorByPubkey at located
  have keyed := (Array.findFinIdx?_eq_some_iff.mp located).1
  rw [Array.getElem?_eq_some_iff] at found
  obtain ⟨inside, atIndex⟩ := found
  subst same
  rw [show state.validators.data[position] = validator from atIndex] at keyed
  exact other (beq_iff_eq.mp keyed).symm

/-- The index of the first validator with a key is not that of a validator with another key. -/
private theorem first_ne {key : Cryptography.Bls.BLSPubkey} {position : ValidatorIndex}
    (located : (findValidatorByPubkey state key).map (·.val) = some position.toNat)
    {index : Nat} {validator : Validator} (found : state.validators.data[index]? = some validator)
    (other : key ≠ validator.pubkey) : position.toNat ≠ index := by
  obtain ⟨first, located, value⟩ := Option.map_eq_some_iff.mp located
  rw [← value]
  exact findValidatorByPubkey_ne located found other

/-- A write of a validator at another position keeps the balance and validator at this one. -/
private theorem still_setValidator {position : ValidatorIndex} {validator : Validator}
    (set : state.setValidator position validator = .ok after) {index : Nat}
    (other : position.toNat ≠ index) : Still index state after := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  refine ⟨rfl, ?_, id⟩
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set, other, ↓reduceIte]

/-- An exit of another validator keeps the balance and validator at this position. -/
private theorem still_initiateValidatorExit {position : ValidatorIndex}
    (computed : initiateValidatorExit config state position = .ok after) {index : Nat}
    (other : position.toNat ≠ index) : Still index state after := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok computed
  · exact Still.refl _ _
  · obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
    exact (Still.of_eq rfl rfl rfl index).trans (still_setValidator set other)

/-- A partial withdrawal request of another validator keeps the balance at this position.

It queues no partial withdrawal that names this position. -/
private theorem still_requestPartialWithdrawal {electra : .pectra ≤ fork}
    {position : ValidatorIndex} {validator : Validator} {amount owed : Gwei}
    (computed : requestPartialWithdrawal config state electra position validator amount owed =
      .ok after) {index : Nat} (other : position.toNat ≠ index) : Still index state after := by
  rcases requestPartialWithdrawal_steps computed with
      rfl | ⟨_, churnedState, _, _, pending, churned, -, pendingOk, rfl⟩
  · exact Still.refl _ _
  · have kept := computeExitEpochAndUpdateChurn_earliest churned
    refine ⟨by rw [kept.2.2], by rw [kept.2.1], fun quiet electra' member inside => ?_⟩
    have pushed := appendWithinLimit_data pendingOk
    simp only at inside
    rw [pushed, Array.mem_push] at inside
    rcases inside with old | rfl
    · -- The churn keeps the queue of partial withdrawals.
      have queue : churnedState.pendingPartialWithdrawals = state.pendingPartialWithdrawals := by
        -- The result is a pair, so the equation is taken apart by its components.
        obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
        rfl
      rw [queue] at old
      exact quiet electra member old
    · exact other

/-- A withdrawal request from another key keeps the balance and the validator of this one.

No queued partial withdrawal that it adds names this position. -/
private theorem still_processWithdrawalRequest {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) {index : Nat}
    {validator : Validator} (found : state.validators.data[index]? = some validator)
    (other : request.validatorPubkey ≠ validator.pubkey) : Still index state after := by
  rcases withdrawalRequest_cases computed with rfl | ⟨_, _, accepted, exited⟩ |
    ⟨_, _, _, accepted, withdrawn⟩
  · exact Still.refl _ _
  · exact still_initiateValidatorExit exited (first_ne accepted.first found other)
  · exact still_requestPartialWithdrawal withdrawn (first_ne accepted.first found other)

/-- From PQ, a voluntary exit request for another key keeps the balance and validator at this one.
-/
private theorem still_processVoluntaryExitRequest {pq : .pq ≤ fork}
    {request : VoluntaryExitRequest}
    (computed : processVoluntaryExitRequest config state pq request = .ok after) {index : Nat}
    {validator : Validator} (found : state.validators.data[index]? = some validator)
    (other : requestPubkey request.pubkey ≠ validator.pubkey) : Still index state after := by
  rcases voluntaryExitRequest_cases computed with rfl | ⟨_, _, accepted, exited⟩
  · exact Still.refl _ _
  · exact still_initiateValidatorExit exited (first_ne accepted.first found other)

/-- A switch of another validator to compounding keeps the balance and validator at this one. -/
private theorem still_switchToCompoundingValidator {electra : .pectra ≤ fork}
    {position : ValidatorIndex}
    (computed : switchToCompoundingValidator state electra position = .ok after) {index : Nat}
    (other : position.toNat ≠ index) : Still index state after := by
  obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps computed
  refine (still_setValidator run.switchedOk other).trans ?_
  obtain ⟨queue, queued⟩ := queueExcessActiveBalance_steps run.queuedOk
  rw [SwitchToCompoundingValidatorRun.result, queued]
  -- The queueing keeps every balance but the one at its index.
  refine ⟨?_, by rw [queue.result_writes], by rw [queue.result_writes]; exact id⟩
  simp only [queue.getElem?_balances_result, Ne.symm other, ↓reduceIte]

/-- A queued consolidation from another validator keeps the balance and validator at this one. -/
private theorem still_queueConsolidation {electra : .pectra ≤ fork}
    {sourceIndex : ValidatorIndex} {source : Validator} {targetIndex : ValidatorIndex}
    (computed :
      queueConsolidation config state electra sourceIndex source targetIndex = .ok after)
    {index : Nat} (other : sourceIndex.toNat ≠ index) : Still index state after := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps computed
  exact ((Still.of_eq rfl rfl rfl index).trans (still_setValidator run.writtenOk other)).trans
    (Still.of_eq rfl rfl rfl index)

/-- A consolidation request from another key keeps the balance and validator of this one. -/
private theorem still_processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after)
    {index : Nat} {validator : Validator} (found : state.validators.data[index]? = some validator)
    (other : request.sourcePubkey ≠ validator.pubkey) : Still index state after := by
  rcases consolidationRequest_cases computed with rfl | ⟨_, _, switch, switched⟩ |
    ⟨_, _, _, _, accepted, queued⟩
  · exact Still.refl _ _
  · exact still_switchToCompoundingValidator switched (first_ne switch.first found other)
  · exact still_queueConsolidation queued (first_ne accepted.sourceFirst found other)

/-- A deposit request keeps the balances, the registry and the queued partial withdrawals. -/
private theorem still_processDepositRequest {electra : .pectra ≤ fork} {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) (index : Nat) :
    Still index state after := by
  obtain ⟨_, rfl⟩ := processDepositRequest_ok computed
  exact Still.of_eq rfl rfl rfl index

/-! ## The balance alone -/

/-- A proposer slashing of another validator keeps the balance of this one from falling. -/
theorem balanceRises_processProposerSlashing {slashing : ProposerSlashing _}
    (computed : processProposerSlashing config checks state slashing = .ok after) {index : Nat}
    (other : slashing.signedHeader1.message.proposerIndex.toNat ≠ index) :
    BalanceRises index state after :=
  (rise_processProposerSlashing computed other).1

/-- An attester slashing of other validators keeps the balance of this one from falling. -/
theorem balanceRises_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) {index : Nat}
    (other : ∀ slashed ∈ slashingIndices slashing, slashed.toNat ≠ index) :
    BalanceRises index state after :=
  (rise_processAttesterSlashing computed other).1

/-- An attestation keeps every balance from falling. -/
theorem balanceRises_processAttestation {attestation : Attestation preset fork}
    {parentSlot : Slot}
    (computed : processAttestation config checks state parentSlot attestation = .ok after)
    (index : Nat) : BalanceRises index state after :=
  (rise_processAttestation computed index).1

/-- A deposit of a block keeps a balance of the registry from falling. -/
theorem balanceRises_processDeposit {before : fork < .hegota} {deposit : Deposit}
    (computed : processDeposit config checks before state deposit = .ok after) {index : Nat}
    (inside : index < state.validators.data.size) : BalanceRises index state after :=
  (rise_processDeposit computed inside).1

/-- A consolidation request from another key keeps the balance of this validator. -/
theorem balanceStays_processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after)
    {index : Nat} {validator : Validator} (found : state.validators.data[index]? = some validator)
    (other : request.sourcePubkey ≠ validator.pubkey) : BalanceStays index state after := by
  intro earlier atIndex
  rw [(still_processConsolidationRequest computed found other).1]
  exact atIndex

/-! ## The steps of a block -/

/-- From Gloas, the payload of the parent keeps the balance and validator of a voter.

No withdrawal, consolidation or voluntary exit request of it comes from the key of the voter. -/
private theorem still_processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after)
    {index : Nat} {validator : Validator} (found : state.validators.data[index]? = some validator)
    (unrequested : (body.parentExecutionRequests gloas).NoneFrom validator.pubkey) :
    Still index state after := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, settledState, _, _, _, _, exited, validatorRegistrations, builderRegistrations, _, _,
      settledOk, depositsOk, withdrawalsOk, consolidationsOk, buildersOk, exitsOk, -, requestedOk,
      -, rfl⟩
  · exact Still.refl _ _
  have settled := settleParentPayment_eq settledOk
  have one : Still index state settledState := by
    rw [settled]
    exact Still.of_eq rfl rfl rfl index
  have two := Still.foldlM (fun _ _ _ _ _ ok => still_processDepositRequest ok index) one depositsOk
  -- Each request names another key, so it lands at another position.
  have three := Still.foldlM (fun _ request _ member held ok =>
    still_processWithdrawalRequest ok (held.2.1.trans found)
      (unrequested.1 request (Array.mem_toList_iff.mp member))) two withdrawalsOk
  have four := Still.foldlM (fun _ request _ member held ok =>
    still_processConsolidationRequest ok (held.2.1.trans found)
      (unrequested.2.1 request (Array.mem_toList_iff.mp member))) three consolidationsOk
  have five := Still.foldlM (fun _ _ _ _ _ ok => by
    obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
    exact Still.of_eq rfl rfl rfl index) four buildersOk
  have six := Still.foldlM (fun _ _ _ _ _ ok => by
    obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
    exact Still.of_eq rfl rfl rfl index) five exitsOk
  -- From PQ the voluntary exits follow the PQ registrations.
  --
  -- Each exit is for another key.
  have seven : Still index state { exited with
      validatorPqRegistrations := validatorRegistrations
      builderPqRegistrations := builderRegistrations } := six.trans (Still.of_eq rfl rfl rfl index)
  unfold processParentVoluntaryExits at requestedOk
  split at requestedOk
  · rename_i pq
    rw [← Array.foldlM_toList] at requestedOk
    have eight := Still.foldlM (fun _ request _ member held ok =>
      still_processVoluntaryExitRequest ok (held.2.1.trans found)
        (unrequested.2.2 pq request (Array.mem_toList_iff.mp member))) seven requestedOk
    exact eight.trans (Still.of_eq rfl rfl rfl index)
  · cases requestedOk
    exact seven.trans (Still.of_eq rfl rfl rfl index)

/-- The execution part of a block keeps the capped balance of a validator not yet withdrawable. -/
private theorem capped_processBlockExecution {body : BeaconBlockBody preset fork}
    -- The fork is Bellatrix or later.
    {bellatrix : .bellatrix ≤ fork}
    -- The execution part of the block takes `state` to `after`.
    (computed : processBlockExecution config checks engine state body bellatrix = .ok after)
    -- The validator at `index` is `validator`.
    {index : Nat} {validator : Validator} (found : state.validators.data[index]? = some validator)
    -- It may not yet withdraw.
    (unwithdrawable : getCurrentEpoch state < validator.withdrawableEpoch)
    -- From Electra, no queued partial withdrawal names it.
    (unqueued : ∀ electra : .pectra ≤ fork,
      ∀ pending ∈ (state.pendingPartialWithdrawals electra).data,
        pending.validatorIndex.toNat ≠ index) :
    -- The lesser of its balance and its largest effective balance does not fall.
    CappedNotLowered index (maxEffectiveBalanceAtFork preset fork validator) state after := by
  have withdrawals {t : BeaconState preset fork} {capella : .shapella ≤ fork}
      {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
      (ok : processWithdrawals state capella payload = .ok t) :
      CappedNotLowered index (maxEffectiveBalanceAtFork preset fork validator) state t :=
    -- The sweep takes only the part of a balance above the largest effective balance.
    processWithdrawals_capped ok found unwithdrawable unqueued
  exact processBlockExecution_of_writes
    (CappedNotLowered index (maxEffectiveBalanceAtFork preset fork validator))
    (CappedNotLowered.refl _ _ _) (fun one two => one.trans two) withdrawals
    (fun _ _ => CappedNotLowered.of_balances rfl _ _) computed

/-- The operations keep the balance of a validator from falling, and its key and cap. -/
private theorem rise_processOperations {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    -- The operations take `state` to `after`.
    (computed : processOperations config checks state body parentSlot = .ok after) {index : Nat}
    -- The validator at `index` is `validator`.
    {validator : Validator} (found : state.validators.data[index]? = some validator)
    -- No proposer slashing has it as the proposer of its first header.
    (unproposed : ∀ slashing ∈ body.proposerSlashings.data,
      slashing.signedHeader1.message.proposerIndex.toNat ≠ index)
    -- No attester slashing names it.
    (unattested : ∀ slashing ∈ body.attesterSlashings.data,
      ∀ slashed ∈ slashingIndices slashing, slashed.toNat ≠ index)
    -- From Electra and before Gloas, no request that they apply comes from its key.
    (unrequested : ∀ electra : .pectra ≤ fork ∧ fork < .glamsterdam,
      (body.executionRequests electra).NoneFrom validator.pubkey) :
    -- The balance at `index` does not fall, and the validator keeps its key and cap.
    Rise index state after := by
  have proposers {u v : BeaconState preset fork} (held : Rise index state u)
      (ok : body.proposerSlashings.data.toList.foldlM (processProposerSlashing config checks) u =
        .ok v) : Rise index state v :=
    Rise.foldlM (fun _ slashing _ member _ ok => rise_processProposerSlashing ok
      (unproposed slashing (Array.mem_toList_iff.mp member))) held ok
  have attesters {u v : BeaconState preset fork} (held : Rise index state u)
      (ok : body.attesterSlashings.data.toList.foldlM (processAttesterSlashing config checks) u =
        .ok v) : Rise index state v :=
    Rise.foldlM (fun _ slashing _ member _ ok => rise_processAttesterSlashing ok
      (unattested slashing (Array.mem_toList_iff.mp member))) held ok
  have attestations {u v : BeaconState preset fork} {votes : List (Attestation preset fork)}
      (held : Rise index state u)
      (ok : votes.foldlM (processAttestation config checks · parentSlot ·) u = .ok v) :
      Rise index state v :=
    Rise.foldlM (fun _ _ _ _ _ ok => rise_processAttestation ok index) held ok
  have exits {u v : BeaconState preset fork} {signed : List SignedVoluntaryExit}
      (held : Rise index state u)
      (ok : signed.foldlM (processVoluntaryExit config checks) u = .ok v) :
      Rise index state v :=
    Rise.foldlM (fun _ _ _ _ _ ok =>
      rise_initiateValidatorExit (processVoluntaryExit_initiates ok) index) held ok
  have changes {u v : BeaconState preset fork} {signed : List SignedBLSToExecutionChange}
      (held : Rise index state u)
      (ok : signed.foldlM (processBlsToExecutionChange config checks) u = .ok v) :
      Rise index state v :=
    Rise.foldlM (fun _ _ _ _ _ ok => rise_processBlsToExecutionChange ok index) held ok
  unfold processOperations at computed
  split at computed
  · obtain ⟨run, rfl⟩ := processOperationsGloas_steps computed
    rw [run.result_eq_changed]
    exact changes (exits (attestations (attesters (proposers (Rise.refl index state)
      run.proposerSlashedOk) run.attesterSlashedOk) run.attestedOk) run.exitedOk) run.changedOk
  rename_i notGloas
  simp only [bind_ok_iff, ensure_ok_iff, ← Array.foldlM_toList] at computed
  obtain ⟨_, _, _, _, _, proposersOk, _, attestersOk, _, attestedOk, _, depositedOk, exited,
    exitsOk, changed, changesOk, requestsOk⟩ := computed
  have attested := attestations (attesters (proposers (Rise.refl index state) proposersOk)
    attestersOk) attestedOk
  -- A deposit keeps each position of the registry, which keeps the validator.
  have deposited := Rise.foldlM (fun _ _ _ _ held ok => by
    obtain ⟨_, atNow, -⟩ := held.keyed found
    exact rise_processDeposit ok (Array.getElem?_eq_some_iff.mp atNow).1) attested depositedOk
  have changed : Rise index state changed := by
    unfold processBlsToExecutionChanges at changesOk
    rw [← Array.foldlM_toList] at changesOk
    exact changes (exits deposited exitsOk) changesOk
  split at requestsOk
  · rename_i electra
    simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at requestsOk
    obtain ⟨_, depositsOk, _, withdrawalsOk, consolidationsOk⟩ := requestsOk
    -- Each request names another key, so it lands at another position.
    have requests := unrequested ⟨electra, Nat.lt_of_not_le notGloas⟩
    have one := Rise.foldlM (fun _ _ _ _ _ ok => (still_processDepositRequest ok index).rise)
      changed depositsOk
    have two := Rise.foldlM (fun _ request _ member held ok => by
      obtain ⟨now, atNow, key⟩ := held.keyed found
      refine (still_processWithdrawalRequest ok atNow ?_).rise
      rw [key]
      exact requests.1 request (Array.mem_toList_iff.mp member)) one withdrawalsOk
    exact Rise.foldlM (fun _ request _ member held ok => by
      obtain ⟨now, atNow, key⟩ := held.keyed found
      refine (still_processConsolidationRequest ok atNow ?_).rise
      rw [key]
      exact requests.2.1 request (Array.mem_toList_iff.mp member)) two consolidationsOk
  · simp only [pure, Except.pure, Except.ok.injEq] at requestsOk
    exact requestsOk ▸ changed

/-- The sync rewards do not lower a balance when every member at it has its bit set. -/
private theorem syncRewards_ge {reward proposerReward index : Nat} {chosen : ValidatorIndex} :
    ∀ (members : List (ValidatorIndex × Bool)) (balance : Nat),
      (∀ member ∈ members, member.2 = false → member.1.toNat ≠ index) →
      balance ≤ members.foldl (fun balance member =>
        if member.2 then balance + (if member.1.toNat = index then reward else 0) +
          (if chosen.toNat = index then proposerReward else 0)
        else if member.1.toNat = index then balance - reward else balance) balance :=
  fun members balance => (syncRewards_bounds (reward := reward)
    (proposerReward := proposerReward) (index := index) (chosen := chosen) members balance).2

/-- From Altair to Heze, a sync aggregate lowers no balance of a validator whose seats signed. -/
theorem balanceRises_processSyncAggregate_of_signed
    -- The fork is Altair or later, and before PQ.
    {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset}
    -- The sync aggregate takes `state` to `after`.
    (computed : processSyncAggregate config checks state altair aggregate = .ok after)
    -- The validator at `index` is `validator`.
    {index : Nat} {validator : Validator} (found : state.validators.data[index]? = some validator)
    -- Each member with the key of the validator has its bit set.
    (signed : ∀ member ∈ ((state.currentSyncCommittee altair).value.pubkeys.toArray.zip
      aggregate.syncCommitteeBits.bits.toArray).toList,
      member.1 = validator.pubkey → member.2 = true) :
    -- The balance at `index` does not fall.
    BalanceRises index state after := by
  obtain ⟨_, _, members, chosen, -, -, membersOk, -, balances⟩ :=
    processSyncAggregate_balance computed
  have elsewhere := signers_elsewhere (bit := false) membersOk found
    fun member inside unset same => by
      rw [signed member inside same] at unset
      cases unset
  intro earlier atIndex
  obtain ⟨final, atFinal, value⟩ := balances index earlier atIndex
  refine ⟨final, atFinal, UInt64.le_iff_toNat_le.mpr ?_⟩
  rw [value]
  exact syncRewards_ge _ _ elsewhere

/-- The sync aggregate keeps a balance from falling. -/
private theorem rise_processSyncAggregate
    -- The fork is Altair or later, and before PQ.
    {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset}
    -- The sync aggregate takes `state` to `after`.
    (computed : processSyncAggregate config checks state altair aggregate = .ok after)
    -- The validator at `index` is `validator`.
    {index : Nat} {validator : Validator} (found : state.validators.data[index]? = some validator)
    -- Each member with the key of the validator has its bit set.
    (signed : ∀ member ∈ ((state.currentSyncCommittee altair).value.pubkeys.toArray.zip
      aggregate.syncCommitteeBits.bits.toArray).toList,
      member.1 = validator.pubkey → member.2 = true) :
    -- The balance at `index` does not fall, and the validator keeps its key and cap.
    Rise index state after := by
  refine ⟨balanceRises_processSyncAggregate_of_signed computed found signed, fun old atOld => ?_⟩
  obtain ⟨_, rfl⟩ := processSyncAggregate_eq computed
  exact ⟨old, atOld, rfl, rfl⟩

/-- A successful block keeps the capped balance of a validator that does not act against it. -/
theorem cappedNotLowered_processBlock {block : BeaconBlock preset fork}
    -- The block, at any fork, takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after)
    -- The validator at `index` is `validator`.
    {index : Nat}
    {validator : Validator} (found : state.validators.data[index]? = some validator)
    -- A proposer slashing charges the validator it slashes, so none names it.
    (unproposed : ∀ slashing ∈ block.body.proposerSlashings.data,
      slashing.signedHeader1.message.proposerIndex.toNat ≠ index)
    -- An attester slashing charges the validators it slashes, so none names it.
    (unattested : ∀ slashing ∈ block.body.attesterSlashings.data,
      ∀ slashed ∈ slashingIndices slashing, slashed.toNat ≠ index)
    -- From Altair to Heze the sync aggregate charges each committee member whose bit is not set.
    --
    -- So each member of the sync committee with its key has its bit set.
    (signed : ∀ altair : .altair ≤ fork ∧ fork < .pq,
      ∀ member ∈ ((state.currentSyncCommittee altair).value.pubkeys.toArray.zip
        (block.body.syncAggregate altair).syncCommitteeBits.bits.toArray).toList,
        member.1 = validator.pubkey → member.2 = true)
    -- From Electra and before Gloas, no withdrawal or consolidation request comes from its key.
    (unrequested : ∀ electra : .pectra ≤ fork ∧ fork < .glamsterdam,
      -- No such request comes from its key, as each would queue a withdrawal or move the excess.
      (block.body.executionRequests electra).NoneFrom validator.pubkey)
    -- From Gloas the block applies the requests of the parent payload, and none comes from its key.
    (unrequestedParent : ∀ gloas : .glamsterdam ≤ fork,
      (block.body.parentExecutionRequests gloas).NoneFrom validator.pubkey)
    -- The validator is not yet withdrawable, so from Capella the sweep keeps its capped balance.
    (unwithdrawable : getCurrentEpoch state < validator.withdrawableEpoch)
    -- A queued partial withdrawal can take more, so from Electra none names the validator.
    (unqueued : ∀ electra : .pectra ≤ fork,
      ∀ pending ∈ (state.pendingPartialWithdrawals electra).data,
        pending.validatorIndex.toNat ≠ index) :
    -- The lesser of its balance and its largest effective balance before the block does not fall.
    CappedNotLowered index (maxEffectiveBalanceAtFork preset fork validator) state after ∧
      -- After the block, the validator at `index` is `now`.
      ∃ now, after.validators.data[index]? = some now ∧ now.pubkey = validator.pubkey ∧
        -- It keeps its effective balance.
        now.effectiveBalance = validator.effectiveBalance ∧
        -- It keeps its largest effective balance.
        maxEffectiveBalanceAtFork preset fork now =
          maxEffectiveBalanceAtFork preset fork validator := by
  obtain ⟨run, processed⟩ := processBlock_ok computed
  -- From Gloas the payload of the parent runs first, and keeps the validator and its balance.
  have paid : Still index state run.input.parented ∧ BlockFixed state run.input.parented := by
    by_cases gloas : .glamsterdam ≤ fork
    · have paidOk := run.input.parentedOk gloas
      exact ⟨still_processParentExecutionPayload paidOk found (unrequestedParent gloas),
        (down_processParentExecutionPayload (index := index) paidOk).2⟩
    · rw [run.input.parentedBefore (Nat.lt_of_not_le gloas)]
      exact ⟨Still.refl _ _, BlockFixed.refl _⟩
  -- The header keeps everything that the withdrawals read of the validator.
  have header : Still index run.input.parented run.input.headed ∧
      run.input.headed.slot = run.input.parented.slot ∧
      run.input.headed.currentSyncCommittee = run.input.parented.currentSyncCommittee := by
    obtain ⟨_, _, same⟩ := processBlockHeader_eq run.input.headedOk
    rw [same]
    exact ⟨Still.of_eq rfl rfl rfl index, rfl, rfl⟩
  have early := paid.1.trans header.1
  have atHeaded : run.input.headed.validators.data[index]? = some validator := early.2.1.trans found
  have epoch : getCurrentEpoch run.input.headed = getCurrentEpoch state := by
    simp only [getCurrentEpoch, header.2.1, paid.2.1]
  -- From Bellatrix the execution part runs, with the withdrawals from Capella.
  have execution : CappedNotLowered index (maxEffectiveBalanceAtFork preset fork validator)
      run.input.headed run.input.executed ∧
      run.input.executed.validators = run.input.headed.validators ∧
      run.input.executed.currentSyncCommittee = run.input.headed.currentSyncCommittee := by
    by_cases bellatrix : .bellatrix ≤ fork
    · have executionOk := run.input.executedOk bellatrix
      exact ⟨capped_processBlockExecution executionOk atHeaded
        (by rw [epoch]; exact unwithdrawable) (early.2.2 unqueued),
        processBlockExecution_validators executionOk,
        (down_processBlockExecution (index := index) executionOk).2.2.2.1⟩
    · rw [run.input.executedBefore (Nat.lt_of_not_le bellatrix)]
      exact ⟨CappedNotLowered.refl _ _ _, rfl, rfl⟩
  -- The RANDAO reveal and the vote on the deposit contract keep the balances and the registry.
  have late : run.input.result.balances = run.input.executed.balances ∧
      run.input.result.validators = run.input.executed.validators ∧
      run.input.result.currentSyncCommittee = run.input.executed.currentSyncCommittee := by
    obtain ⟨_, revealedEq⟩ := processRandao_eq run.input.revealedOk
    by_cases voting : fork < .hegota
    · obtain ⟨_, _, rest⟩ := processEth1Data_eq (run.input.votedOk voting)
      rw [revealedEq] at rest
      exact ⟨congrArg (·.balances) rest, congrArg (·.validators) rest,
        congrArg (·.currentSyncCommittee) rest⟩
    · rw [StateBeforeOperationsRun.result, run.input.votedSkipped (Nat.le_of_not_lt voting),
        revealedEq]
      exact ⟨rfl, rfl, rfl⟩
  have atExecuted : run.input.executed.validators.data[index]? = some validator := by
    rw [execution.2.1]
    exact atHeaded
  have atInput : run.input.result.validators.data[index]? = some validator := by
    rw [late.2.1]
    exact atExecuted
  have operations :=
    rise_processOperations run.operatedOk atInput unproposed unattested unrequested
  -- From Altair to Heze the sync aggregate reads the committee of the state before the block.
  have sync : Rise index run.operated after := by
    rw [processed]
    by_cases altair : .altair ≤ fork ∧ fork < .pq
    · obtain ⟨now, atNow, key⟩ := operations.keyed atInput
      have committee : run.operated.currentSyncCommittee = state.currentSyncCommittee :=
        (fixed_processOperations run.operatedOk).2.2.1.trans <| late.2.2.trans <|
          execution.2.2.trans <| header.2.2.trans paid.2.2.2.1
      refine rise_processSyncAggregate (run.syncedOk altair) atNow ?_
      rw [committee, key]
      exact signed altair
    -- Before Altair and from PQ no sync aggregate runs, so the result is the operated state.
    · rw [show run.result = run.operated from run.syncedBefore altair]
      exact Rise.refl _ _
  -- Every other step of a block raises a balance or keeps it.
  have whole : Rise index run.input.executed after :=
    (Rise.of_eq late.1 late.2.1 index).trans (operations.trans sync)
  refine ⟨(early.rise.capped _).trans (execution.1.trans (whole.capped _)), ?_⟩
  obtain ⟨now, atNow, key, cap⟩ := whole.2 validator atExecuted
  have effective := effectiveKept_processBlock computed index
    (Array.getElem?_eq_some_iff.mp found).1
  simp only [effectiveAt, found, atNow, Option.map_some, Option.getD_some] at effective
  exact ⟨now, atNow, key, UInt64.toNat_inj.mp effective, cap⟩

/-- One step between two epoch transitions, under which a validator keeps its capped balance.

The validator is named by its position and by its key, given separately.

- A slot step is one slot that does not end an epoch, so it runs no epoch transition.
- A block step is a successful block that meets these conditions:
  - Its slashings name another validator.
  - From Altair to Heze, each member of the current sync committee with the key has its bit set.
  - From Electra, no withdrawal or consolidation request that it applies comes from the key.
  - The validator at the position may not yet withdraw in the epoch of the state before.
  - From Electra, no queued partial withdrawal of that state names the position. -/
inductive VoterStep (config : Config) (checks : SignatureChecks) (index : Nat)
    (key : Cryptography.Bls.BLSPubkey) :
    BeaconState preset fork → BeaconState preset fork → Prop where
  -- One slot that does not end an epoch, so it runs no epoch transition.
  --
  -- Such a slot keeps every balance and the registry.
  | slot {state after : BeaconState preset fork}
      (ok : advanceSlot config checks state = .ok after)
      (inside : (state.slot + 1) % preset.SLOTS_PER_EPOCH ≠ 0) :
      VoterStep config checks index key state after
  -- A successful block whose slashings name another validator.
  | block {state after : BeaconState preset fork} (engine : ExecutionEngine preset fork)
      (block : BeaconBlock preset fork)
      (ok : processBlock config checks engine state block = .ok after)
      (unproposed : ∀ slashing ∈ block.body.proposerSlashings.data,
        slashing.signedHeader1.message.proposerIndex.toNat ≠ index)
      (unattested : ∀ slashing ∈ block.body.attesterSlashings.data,
        ∀ slashed ∈ slashingIndices slashing, slashed.toNat ≠ index)
      -- From Altair to Heze each member of the current sync committee with the key has its bit set.
      (signed : ∀ altair : .altair ≤ fork ∧ fork < .pq,
        ∀ member ∈ ((state.currentSyncCommittee altair).value.pubkeys.toArray.zip
          (block.body.syncAggregate altair).syncCommitteeBits.bits.toArray).toList,
          member.1 = key → member.2 = true)
      -- From Electra until Gloas, no withdrawal or consolidation request of it comes from the key.
      (unrequested : ∀ electra : .pectra ≤ fork ∧ fork < .glamsterdam,
        (block.body.executionRequests electra).NoneFrom key)
      -- From Gloas, no request of the parent payload that it applies comes from the key.
      (unrequestedParent : ∀ gloas : .glamsterdam ≤ fork,
        (block.body.parentExecutionRequests gloas).NoneFrom key)
      -- The validator at the position may not yet withdraw in the epoch of the state before.
      (unwithdrawable : ∀ validator, state.validators.data[index]? = some validator →
        getCurrentEpoch state < validator.withdrawableEpoch)
      -- From Electra no queued partial withdrawal of that state names the position.
      (unqueued : ∀ electra : .pectra ≤ fork,
        ∀ pending ∈ (state.pendingPartialWithdrawals electra).data,
          pending.validatorIndex.toNat ≠ index) :
      VoterStep config checks index key state after

/-- A block with no slashing, withdrawal or consolidation request, all sync bits set, is a step. -/
theorem VoterStep.of_plain {block : BeaconBlock preset fork}
    -- The block takes `state` to `after`.
    (ok : processBlock config checks engine state block = .ok after) {index : Nat}
    {key : Cryptography.Bls.BLSPubkey}
    -- The block has no proposer slashing.
    (noProposerSlashing : block.body.proposerSlashings.data = #[])
    -- The block has no attester slashing.
    (noAttesterSlashing : block.body.attesterSlashings.data = #[])
    -- From Altair, every sync bit is set.
    (full : ∀ altair : .altair ≤ fork ∧ fork < .pq,
      ∀ bit ∈ (block.body.syncAggregate altair).syncCommitteeBits.bits.toArray, bit = true)
    -- From Electra and before Gloas, it has no withdrawal or consolidation request.
    (noRequest : ∀ electra : .pectra ≤ fork ∧ fork < .glamsterdam,
      (block.body.executionRequests electra).withdrawals.data = #[] ∧
        (block.body.executionRequests electra).consolidations.data = #[])
    -- From Gloas, its parent requests hold no withdrawal or consolidation request.
    (noParentRequest : ∀ gloas : .glamsterdam ≤ fork,
      (block.body.parentExecutionRequests gloas).withdrawals.data = #[] ∧
        (block.body.parentExecutionRequests gloas).consolidations.data = #[] ∧
        ∀ pq : .pq ≤ fork,
          ((block.body.parentExecutionRequests gloas).voluntaryExits pq).data = #[])
    -- The validator at `index` may not yet withdraw.
    (unwithdrawable : ∀ validator, state.validators.data[index]? = some validator →
      getCurrentEpoch state < validator.withdrawableEpoch)
    -- From Electra, no queued partial withdrawal names `index`.
    (unqueued : ∀ electra : .pectra ≤ fork,
      ∀ pending ∈ (state.pendingPartialWithdrawals electra).data,
        pending.validatorIndex.toNat ≠ index) :
    -- The block is a step of the validator at `index` with `key`.
    VoterStep config checks index key state after := by
  refine .block engine block ok (fun slashing member => ?_) (fun slashing member => ?_)
    (fun altair member inside _ => ?_) (fun electra => ?_) (fun gloas => ?_) unwithdrawable unqueued
  · rw [noProposerSlashing] at member
    simp at member
  · rw [noAttesterSlashing] at member
    simp at member
  · obtain ⟨_, bit⟩ := member
    rw [Array.toList_zip] at inside
    exact full altair bit (Array.mem_toList_iff.mp (List.of_mem_zip inside).2)
  · obtain ⟨withdrawals, consolidations⟩ := noRequest electra
    exact ⟨fun _ member => by simp [withdrawals] at member,
      fun _ member => by simp [consolidations] at member,
      fun pq => absurd (Nat.le_trans (by decide) pq) (Nat.not_le_of_lt electra.2)⟩
  · obtain ⟨withdrawals, consolidations, exits⟩ := noParentRequest gloas
    exact ⟨fun _ member => by simp [withdrawals] at member,
      fun _ member => by simp [consolidations] at member,
      fun pq _ member => by simp [exits pq] at member⟩

/-- A run of such steps keeps what the inactivity leak reads of the validator. -/
theorem voterSteps_kept {index : Nat} {key : Cryptography.Bls.BLSPubkey}
    -- Zero or more steps of the validator at `index` with `key` take `state` to `after`.
    (steps : Relation.ReflTransGen (VoterStep config checks index key) state after)
    -- The validator at `index` before the steps is `validator`.
    {validator : Validator} (found : state.validators.data[index]? = some validator)
    -- Its key is `key`.
    (keyed : validator.pubkey = key) :
    -- After them the validator `now` keeps its position and its key.
    ∃ now, after.validators.data[index]? = some now ∧ now.pubkey = key ∧
      -- It keeps its effective balance.
      now.effectiveBalance = validator.effectiveBalance ∧
      -- It keeps its largest effective balance.
      maxEffectiveBalanceAtFork preset fork now =
        maxEffectiveBalanceAtFork preset fork validator ∧
      -- The lesser of its balance and that largest effective balance does not fall.
      CappedNotLowered index (maxEffectiveBalanceAtFork preset fork validator) state after := by
  induction steps with
  | refl => exact ⟨validator, found, keyed, rfl, rfl, .refl _ _ _⟩
  | tail _ step kept => ?_
  obtain ⟨now, atNow, nowKey, nowBalance, nowCap, capped⟩ := kept
  cases step with
  | slot ok inside =>
    obtain ⟨validators, balances, -⟩ := advanceSlot_quiet ok inside
    exact ⟨now, by rw [validators]; exact atNow, nowKey, nowBalance, nowCap,
      capped.trans (.of_balances balances _ _)⟩
  | block engine block ok unproposed unattested signed unrequested unrequestedParent
      unwithdrawable unqueued =>
    rw [← nowKey] at signed unrequested unrequestedParent
    obtain ⟨blocked, later, atLater, laterKey, laterBalance, laterCap⟩ :=
      cappedNotLowered_processBlock ok atNow unproposed unattested signed unrequested
        unrequestedParent (unwithdrawable now atNow) unqueued
    rw [nowCap] at blocked
    exact ⟨later, atLater, laterKey.trans nowKey, laterBalance.trans nowBalance,
      laterCap.trans nowCap, capped.trans blocked⟩

end EthLib.Consensus
