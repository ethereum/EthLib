module

public import EthLib.Base.Proofs.MapM
public import EthLib.Base.Proofs.Uint64
public import EthLib.Consensus.Mutators
public import EthLib.Consensus.Proofs.Churn
public import EthLib.Consensus.Credentials
public import EthLib.Serialization.Proofs.Ssz.Typed.RootedList

/-!
# Proofs: state mutators

It proves what the mutators of the beacon state change and what they keep.

Every mutator keeps the number of validators and the number of balances.

So a state whose registry and balances have one length keeps that property.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork}

/-- Two states with registries of one size and balances of one size. -/
def SameSizes (before after : BeaconState preset fork) : Prop :=
  after.validators.data.size = before.validators.data.size ∧
    after.balances.data.size = before.balances.data.size

theorem SameSizes.refl (state : BeaconState preset fork) : SameSizes state state :=
  ⟨rfl, rfl⟩

theorem SameSizes.trans {first second third : BeaconState preset fork}
    (one : SameSizes first second) (two : SameSizes second third) : SameSizes first third :=
  ⟨two.1.trans one.1, two.2.trans one.2⟩

/-- Setting a balance in the balances keeps the sizes. -/
theorem sameSizes_putBalance (state : BeaconState preset fork) {index : Nat}
    (inside : index < state.balances.data.size) (balance : Gwei) :
    SameSizes state (state.putBalance index inside balance) := by
  simp [SameSizes, BeaconState.putBalance]

/-- Setting a validator in the registry keeps the sizes. -/
theorem sameSizes_putValidator (state : BeaconState preset fork) {index : Nat}
    (inside : index < state.validators.data.size) (validator : Validator) :
    SameSizes state (state.putValidator index inside validator) := by
  simp [SameSizes, BeaconState.putValidator]

/-- A balance that is set is set in the balances. -/
theorem setBalance_ok {state after : BeaconState preset fork} {index : ValidatorIndex}
    {balance : Gwei} (set : state.setBalance index balance = .ok after) :
    ∃ inside, after = state.putBalance index.toNat inside balance := by
  unfold BeaconState.setBalance at set
  split at set
  · rename_i inside
    cases set
    exact ⟨inside, rfl⟩
  · cases set

/-- A successful write at a plain position uses that position, without reduction modulo `2^64`. -/
theorem setValidatorAt_ok {state after : BeaconState preset fork} {position : Nat}
    {validator : Validator} (set : state.setValidatorAt position validator = .ok after) :
    ∃ inside : position < state.validators.data.size,
      after = state.putValidator position inside validator := by
  unfold BeaconState.setValidatorAt at set
  split at set
  · cases set
    exact ⟨_, rfl⟩
  · simp [bind_ok_iff, throw, throwThe, MonadExceptOf.throw] at set

/-- A write at a validator index is the write at the position that the index names. -/
theorem setValidator_eq_setValidatorAt (state : BeaconState preset fork) (index : ValidatorIndex)
    (validator : Validator) :
    state.setValidator index validator = state.setValidatorAt index.toNat validator := by
  unfold BeaconState.setValidator BeaconState.setValidatorAt
  split
  · rfl
  · simp [liftArith, ofNatChecked_toNat, bind, Except.bind, Except.mapError, throw, throwThe,
      MonadExceptOf.throw]

/-- A validator that is set is set in the registry. -/
theorem setValidator_ok {state after : BeaconState preset fork} {index : ValidatorIndex}
    {validator : Validator} (set : state.setValidator index validator = .ok after) :
    ∃ inside, after = state.putValidator index.toNat inside validator :=
  setValidatorAt_ok (by rwa [← setValidator_eq_setValidatorAt])

/-- Setting a balance keeps the slot. -/
theorem setBalance_slot {state after : BeaconState preset fork} {index : ValidatorIndex}
    {balance : Gwei} (set : state.setBalance index balance = .ok after) :
    after.slot = state.slot := by
  obtain ⟨_, rfl⟩ := setBalance_ok set
  rfl

/-- Setting a validator keeps the slot. -/
theorem setValidator_slot {state after : BeaconState preset fork} {index : ValidatorIndex}
    {validator : Validator} (set : state.setValidator index validator = .ok after) :
    after.slot = state.slot := by
  obtain ⟨_, rfl⟩ := setValidator_ok set
  rfl

/-- Setting a balance keeps the sizes. -/
theorem sameSizes_setBalance {state after : BeaconState preset fork} {index : ValidatorIndex}
    {balance : Gwei} (set : state.setBalance index balance = .ok after) :
    SameSizes state after := by
  obtain ⟨inside, rfl⟩ := setBalance_ok set
  exact sameSizes_putBalance state inside balance

/-- A write at a plain position keeps the registry and balance lengths. -/
theorem sameSizes_setValidatorAt {state after : BeaconState preset fork} {position : Nat}
    {validator : Validator} (set : state.setValidatorAt position validator = .ok after) :
    SameSizes state after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  exact sameSizes_putValidator state inside validator

/-- Setting a validator keeps the sizes. -/
theorem sameSizes_setValidator {state after : BeaconState preset fork} {index : ValidatorIndex}
    {validator : Validator} (set : state.setValidator index validator = .ok after) :
    SameSizes state after :=
  sameSizes_setValidatorAt (by rwa [← setValidator_eq_setValidatorAt])


/-- A read at a plain position succeeds exactly when that position holds the validator. -/
theorem getValidatorAt_eq_ok_iff {state : BeaconState preset fork} {position : Nat}
    {validator : Validator} :
    getValidatorAt state position = .ok validator ↔
      state.validators.data[position]? = some validator := by
  unfold getValidatorAt
  split <;> simp_all [bind_ok_iff, throw, throwThe, MonadExceptOf.throw]

/-- A validator read at a plain position belongs to the registry. -/
theorem mem_of_getValidatorAt {state : BeaconState preset fork} {position : Nat}
    {validator : Validator} (computed : getValidatorAt state position = .ok validator) :
    validator ∈ state.validators.data :=
  Array.mem_of_getElem? (getValidatorAt_eq_ok_iff.mp computed)

/-- A read at a plain position succeeds exactly when that position holds the balance. -/
theorem getBalanceAt_eq_ok_iff {state : BeaconState preset fork} {position : Nat}
    {balance : Gwei} :
    getBalanceAt state position = .ok balance ↔ state.balances.data[position]? = some balance := by
  unfold getBalanceAt
  split <;> simp_all [bind_ok_iff, throw, throwThe, MonadExceptOf.throw]

/-- A read at a validator index is the read at the position that the index names. -/
theorem getValidator_eq_getValidatorAt (state : BeaconState preset fork) (index : ValidatorIndex) :
    getValidator state index = getValidatorAt state index.toNat := by
  unfold getValidator getValidatorAt
  split
  · rfl
  · simp [liftArith, ofNatChecked_toNat, bind, Except.bind, Except.mapError, throw, throwThe,
      MonadExceptOf.throw]

/-- A balance read at a validator index is the read at the position that the index names. -/
theorem getBalance_eq_getBalanceAt (state : BeaconState preset fork) (index : ValidatorIndex) :
    getBalance state index = getBalanceAt state index.toNat := by
  unfold getBalance getBalanceAt
  split
  · rfl
  · simp [liftArith, ofNatChecked_toNat, bind, Except.bind, Except.mapError, throw, throwThe,
      MonadExceptOf.throw]

/-- Raising a balance sets a balance. -/
theorem increaseBalance_ok {state after : BeaconState preset fork} {index : ValidatorIndex}
    {delta : Gwei} (computed : increaseBalance state index delta = .ok after) :
    ∃ balance, state.setBalance index balance = .ok after := by
  simp only [increaseBalance, bind_ok_iff, liftArith, mapError_ok_iff] at computed
  obtain ⟨_, _, balance, _, set⟩ := computed
  exact ⟨balance, set⟩

/-- Lowering a balance sets a balance. -/
theorem decreaseBalance_ok {state after : BeaconState preset fork} {index : ValidatorIndex}
    {delta : Gwei} (computed : decreaseBalance state index delta = .ok after) :
    ∃ balance, state.setBalance index balance = .ok after := by
  simp only [decreaseBalance, bind_ok_iff] at computed
  obtain ⟨_, _, set⟩ := computed
  exact ⟨_, set⟩

/-- Raising a balance succeeds exactly when the index names a balance and the sum is below `2^64`.

The state then holds the sum in place of that balance. -/
theorem increaseBalance_eq_ok_iff {state after : BeaconState preset fork}
    {index : ValidatorIndex} {delta : Gwei} :
    increaseBalance state index delta = .ok after ↔
      ∃ inside : index.toNat < state.balances.data.size,
        state.balances.data[index.toNat].toNat + delta.toNat < 2 ^ 64 ∧
          after = state.putBalance index.toNat inside
            (state.balances.data[index.toNat] + delta) := by
  unfold increaseBalance getBalance BeaconState.setBalance
  by_cases inside : index.toNat < state.balances.data.size
  · simp only [inside, Array.getElem?_eq_getElem, bind_ok_iff, liftArith, mapError_ok_iff,
      addChecked, exists_true_left]
    by_cases fits : state.balances.data[index.toNat].toNat + delta.toNat < 2 ^ 64
    · simp [fits, eq_comm]
    · simp [fits]
  · simp [inside, bind, Except.bind]

/-- Lowering a balance succeeds exactly when the index names a balance.

The state then holds the balance minus the amount, or zero if the amount is larger. -/
theorem decreaseBalance_eq_ok_iff {state after : BeaconState preset fork}
    {index : ValidatorIndex} {delta : Gwei} :
    decreaseBalance state index delta = .ok after ↔
      ∃ inside : index.toNat < state.balances.data.size,
        after = state.putBalance index.toNat inside
          (saturatingSub state.balances.data[index.toNat] delta) := by
  unfold decreaseBalance getBalance BeaconState.setBalance
  by_cases inside : index.toNat < state.balances.data.size
  · simp [inside, bind, Except.bind, eq_comm]
  · simp [inside, bind, Except.bind]

/-- Raising a balance at an index past the balances fails with that index. -/
theorem increaseBalance_eq_error_of_le {state : BeaconState preset fork}
    {index : ValidatorIndex} (delta : Gwei) (outside : state.balances.data.size ≤ index.toNat) :
    increaseBalance state index delta = .error (.indexOutOfRange index) := by
  simp [increaseBalance, getBalance, Array.getElem?_eq_none outside, bind, Except.bind]

/-- Raising a balance to `2^64` or more fails with an overflow. -/
theorem increaseBalance_eq_error_of_overflow {state : BeaconState preset fork}
    {index : ValidatorIndex} {delta : Gwei} (inside : index.toNat < state.balances.data.size)
    (overflows : 2 ^ 64 ≤ state.balances.data[index.toNat].toNat + delta.toNat) :
    increaseBalance state index delta = .error (.arith .overflow) := by
  simp [increaseBalance, getBalance, inside, addChecked, Nat.not_lt.mpr overflows, liftArith,
    bind, Except.bind, Except.mapError]

/-- Raising a balance never divides by zero. -/
theorem increaseBalance_ne_divisionByZero {state : BeaconState preset fork}
    {index : ValidatorIndex} {delta : Gwei} :
    increaseBalance state index delta ≠ .error (.arith .divisionByZero) := by
  by_cases inside : index.toNat < state.balances.data.size
  · by_cases fits : state.balances.data[index.toNat].toNat + delta.toNat < 2 ^ 64
    · rw [increaseBalance_eq_ok_iff.mpr ⟨inside, fits, rfl⟩]
      simp
    · simp [increaseBalance_eq_error_of_overflow inside (Nat.not_lt.mp fits)]
  · simp [increaseBalance_eq_error_of_le delta (Nat.not_lt.mp inside)]

/-- Lowering a balance at an index past the balances fails with that index. -/
theorem decreaseBalance_eq_error_of_le {state : BeaconState preset fork}
    {index : ValidatorIndex} (delta : Gwei) (outside : state.balances.data.size ≤ index.toNat) :
    decreaseBalance state index delta = .error (.indexOutOfRange index) := by
  simp [decreaseBalance, getBalance, Array.getElem?_eq_none outside, bind, Except.bind]

/-- Raising a balance keeps the sizes. -/
theorem sameSizes_increaseBalance {state after : BeaconState preset fork}
    {index : ValidatorIndex} {delta : Gwei} (computed : increaseBalance state index delta = .ok after) :
    SameSizes state after := by
  obtain ⟨_, set⟩ := increaseBalance_ok computed
  exact sameSizes_setBalance set

/-- Lowering a balance keeps the sizes. -/
theorem sameSizes_decreaseBalance {state after : BeaconState preset fork}
    {index : ValidatorIndex} {delta : Gwei} (computed : decreaseBalance state index delta = .ok after) :
    SameSizes state after := by
  obtain ⟨_, set⟩ := decreaseBalance_ok computed
  exact sameSizes_setBalance set

/-- The exit queue changes neither the registry nor the balances. -/
theorem exitEpochAndUpdateChurnAtFork_validators {config : Config}
    {state after : BeaconState preset fork}
    {exitBalance : Gwei} {exitEpoch : Epoch}
    (computed : exitEpochAndUpdateChurnAtFork config state exitBalance = .ok (after, exitEpoch)) :
    after.validators = state.validators ∧ after.balances = state.balances := by
  unfold exitEpochAndUpdateChurnAtFork at computed
  split at computed
  · exact (computeExitEpochAndUpdateChurn_earliest computed).2
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨_, _, rfl, _⟩ := computed
    exact ⟨rfl, rfl⟩

/-- The exit queue changes the state only in its exit churn, which exists from Electra.

Before Electra it keeps the state. -/
theorem exitEpochAndUpdateChurnAtFork_eq {config : Config} {state after : BeaconState preset fork}
    {exitBalance : Gwei} {exitEpoch : Epoch}
    (computed : exitEpochAndUpdateChurnAtFork config state exitBalance = .ok (after, exitEpoch)) :
    ∃ left earliest,
      after = { state with exitBalanceToConsume := left, earliestExitEpoch := earliest } := by
  unfold exitEpochAndUpdateChurnAtFork at computed
  split at computed
  · -- The result is a pair, so the equation is taken apart by its components.
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps computed
    exact ⟨_, _, rfl⟩
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨_, _, rfl, _⟩ := computed
    exact ⟨_, _, rfl⟩

/-- Removing the first element that passes permutes the list that drops only that element. -/
theorem swapRemoveFirst_perm {α : Type} (xs : Array α) (test : α → Bool) :
    (swapRemoveFirst xs test).toList.Perm (xs.toList.eraseP test) := by
  unfold swapRemoveFirst
  split
  · rename_i found hfound
    obtain ⟨hit, before⟩ := Array.findFinIdx?_eq_some_iff.mp hfound
    have inside : found.val < xs.toList.length := by simp
    have key : ∀ k (hk : k < xs.size), xs[k] = xs.toList[k]'(by simpa using hk) :=
      fun k hk => (Array.getElem_toList hk).symm
    -- Split the list at the found place.
    obtain ⟨l1, a, l2, split, hl1⟩ :
        ∃ l1 a l2, xs.toList = l1 ++ a :: l2 ∧ l1.length = found.val := by
      refine ⟨xs.toList.take found, xs.toList[found.val], xs.toList.drop (found + 1), ?_, ?_⟩
      · rw [← List.drop_eq_getElem_cons inside, List.take_append_drop]
      · simp [Nat.min_eq_left (Nat.le_of_lt found.isLt)]
    have hl1' : ∀ x ∈ l1, test x = false := by
      intro x mem
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
      have := before ⟨j, by omega⟩ (by show j < found.val; omega)
      simp only [Fin.getElem_fin] at this
      rw [key] at this
      simp only [split, List.getElem_append_left hj] at this
      simpa using this
    have ha : test a = true := by
      simp only [Fin.getElem_fin] at hit
      rw [key] at hit
      simpa [split, ← hl1] using hit
    have erased : xs.toList.eraseP test = l1 ++ l2 := by
      rw [split, List.eraseP_append_right _ (fun x mem => by simp [hl1' x mem]),
        List.eraseP_cons_of_pos ha]
    rw [erased]
    simp only [Array.toList_pop, Array.toList_set]
    rcases List.eq_nil_or_concat l2 with rfl | ⟨l2', z, rfl⟩
    · simp [split, ← hl1, List.set_append_right]
    · have last : xs[xs.size - 1]'(by have := found.isLt; omega) = z := by
        have sz : xs.size - 1 = (l1 ++ a :: l2').length := by
          rw [← Array.length_toList, split]; simp
        rw [key]
        simp only [split, List.concat_eq_append, ← List.cons_append, ← List.append_assoc]
        rw [List.getElem_append_right (by omega)]
        simp [sz]
      rw [last, split, ← hl1]
      simp [List.set_append_right]
      rw [← List.cons_append, List.dropLast_concat]
      simpa using List.Perm.append_left l1 (List.perm_append_singleton z l2').symm
  · rename_i hnone
    have : ∀ x ∈ xs.toList, test x = false := by
      intro x mem
      have := Array.findFinIdx?_eq_none_iff.mp hnone x (by simpa using mem)
      simpa using this
    rw [List.eraseP_of_forall_not (fun x mem => by simp [this x mem])]

/-- A list in which no element passes stays the same. -/
theorem swapRemoveFirst_of_forall {α : Type} {xs : Array α} {test : α → Bool}
    (none : ∀ x ∈ xs, test x = false) : swapRemoveFirst xs test = xs := by
  unfold swapRemoveFirst
  split
  · rename_i found hfound
    have hit := (Array.findFinIdx?_eq_some_iff.mp hfound).1
    simp only [Fin.getElem_fin] at hit
    rw [none _ (Array.getElem_mem found.isLt)] at hit
    cases hit
  · rfl

/-- Removing the only element that passes, at the end of a list, gives back the list before it. -/
theorem swapRemoveFirst_push {α : Type} {xs : Array α} {test : α → Bool} {last : α}
    (none : ∀ x ∈ xs, test x = false) (hit : test last = true) :
    swapRemoveFirst (xs.push last) test = xs := by
  apply Array.ext'
  -- The found place is the last one.
  unfold swapRemoveFirst
  split
  · rename_i found hfound
    have at_end : found.val = xs.size := by
      apply Classical.byContradiction
      intro other
      have inside : found.val < xs.size := by have := found.isLt; simp at this; omega
      have := (Array.findFinIdx?_eq_some_iff.mp hfound).1
      simp only [Fin.getElem_fin, Array.getElem_push_lt inside] at this
      rw [none _ (Array.getElem_mem inside)] at this
      cases this
    simp only [Array.toList_pop, Array.toList_set, at_end]
    simp
  · rename_i hnone
    have := Array.findFinIdx?_eq_none_iff.mp hnone last (by simp)
    exact absurd hit this

/-- Under distinct keys, removing the first element of a key drops every element of that key. -/
private theorem eraseP_eq_filter_of_nodup {α β : Type} [BEq β] [LawfulBEq β] {key : α → β} {k : β} :
    ∀ {l : List α}, (l.map key).Nodup →
      l.eraseP (fun x => key x == k) = l.filter (fun x => key x != k)
  | [], _ => rfl
  | x :: l, distinct => by
    rw [List.map_cons, List.nodup_cons] at distinct
    by_cases same : key x = k
    · -- No later element has the key of `x`.
      have rest : l.filter (fun y => key y != k) = l := by
        rw [List.filter_eq_self]
        intro y mem
        have := distinct.1
        simp only [bne_iff_ne, ne_eq]
        intro eq
        exact this (same ▸ eq ▸ List.mem_map_of_mem mem)
      simp [same, rest]
    · simp [same, eraseP_eq_filter_of_nodup distinct.2]

/-- Under distinct keys, removing the first element of a key permutes the list without the key. -/
theorem swapRemoveFirst_perm_filter {α β : Type} [BEq β] [LawfulBEq β] {xs : Array α}
    {key : α → β} {k : β} (distinct : (xs.toList.map key).Nodup) :
    (swapRemoveFirst xs (key · == k)).toList.Perm (xs.toList.filter (key · != k)) :=
  eraseP_eq_filter_of_nodup distinct ▸ swapRemoveFirst_perm xs (key · == k)

/-- Under distinct keys, no element of the key is left. -/
theorem ne_of_mem_swapRemoveFirst {α β : Type} [BEq β] [LawfulBEq β] {xs : Array α}
    {key : α → β} {k : β} (distinct : (xs.toList.map key).Nodup) {x : α}
    (member : x ∈ swapRemoveFirst xs (key · == k)) : key x ≠ k := by
  have := (swapRemoveFirst_perm_filter distinct).mem_iff.mp (Array.mem_def.mp member)
  exact bne_iff_ne.mp (List.mem_filter.mp this).2

/-- Removing an element keeps distinct values distinct. -/
theorem nodup_map_swapRemoveFirst {α β : Type} {xs : Array α} {test : α → Bool}
    {keys : α → β} (distinct : (xs.toList.map keys).Nodup) :
    ((swapRemoveFirst xs test).toList.map keys).Nodup :=
  ((swapRemoveFirst_perm xs test).map keys).nodup_iff.mpr
    (distinct.sublist ((List.eraseP_sublist).map keys))

/-- Removing a PQ registration of a validator keeps the registry. -/
@[simp] theorem validators_removeValidatorPqRegistration (state : BeaconState preset fork)
    (index : ValidatorIndex) :
    (removeValidatorPqRegistration state index).validators = state.validators := rfl

/-- Removing a PQ registration of a validator keeps the balances. -/
@[simp] theorem balances_removeValidatorPqRegistration (state : BeaconState preset fork)
    (index : ValidatorIndex) :
    (removeValidatorPqRegistration state index).balances = state.balances := rfl

/-- Removing a PQ registration of a validator keeps the slot. -/
@[simp] theorem slot_removeValidatorPqRegistration (state : BeaconState preset fork)
    (index : ValidatorIndex) : (removeValidatorPqRegistration state index).slot = state.slot :=
  rfl

/-- Removing a PQ registration of a validator keeps the current epoch. -/
@[simp] theorem getCurrentEpoch_removeValidatorPqRegistration (state : BeaconState preset fork)
    (index : ValidatorIndex) :
    getCurrentEpoch (removeValidatorPqRegistration state index) = getCurrentEpoch state := rfl

/-- Removing a PQ registration of a validator keeps the exit queue epoch. -/
@[simp] theorem exitQueueEpoch_removeValidatorPqRegistration {config : Config}
    (state : BeaconState preset fork) (index : ValidatorIndex) :
    exitQueueEpoch config (removeValidatorPqRegistration state index) =
      exitQueueEpoch config state := rfl

/-- The exit queue neither reads nor writes the PQ registrations of validators.

So removing a registration before the queue gives the state of the queue with it removed. -/
theorem exitQueue_removeValidatorPqRegistration {config : Config}
    (state : BeaconState preset fork) (index : ValidatorIndex) (exitBalance : Gwei) :
    exitEpochAndUpdateChurnAtFork config (removeValidatorPqRegistration state index) exitBalance =
      (exitEpochAndUpdateChurnAtFork config state exitBalance).map
        fun queued => (removeValidatorPqRegistration queued.1 index, queued.2) := by
  have epoch : getCurrentEpoch (removeValidatorPqRegistration state index) =
      getCurrentEpoch state := rfl
  unfold exitEpochAndUpdateChurnAtFork
  split
  · rename_i electra
    have churn : exitChurnLimitAtFork config (removeValidatorPqRegistration state index) =
        exitChurnLimitAtFork config state := rfl
    unfold computeExitEpochAndUpdateChurn
    simp only [epoch, churn]
    cases liftArith (computeActivationExitEpoch preset (getCurrentEpoch state)) <;> try rfl
    cases exitChurnLimitAtFork config state <;> try rfl
    simp only [bind, Except.bind, pure, Except.pure, Except.map]
    split <;> rfl
  · have queue : exitQueueEpoch config (removeValidatorPqRegistration state index) =
        exitQueueEpoch config state := rfl
    rw [queue]
    cases exitQueueEpoch config state <;> rfl

/-- The exit queue after the removal of a PQ registration keeps the registry and the balances. -/
theorem exitQueue_validators_removed {config : Config} {state after : BeaconState preset fork}
    {index : ValidatorIndex} {exitBalance : Gwei} {exitEpoch : Epoch}
    (computed : exitEpochAndUpdateChurnAtFork config (removeValidatorPqRegistration state index)
      exitBalance = .ok (after, exitEpoch)) :
    after.validators = state.validators ∧ after.balances = state.balances :=
  exitEpochAndUpdateChurnAtFork_validators (state := removeValidatorPqRegistration state index)
    computed

/-- The steps of an exit. -/
theorem initiateValidatorExit_ok {config : Config} {state after : BeaconState preset fork}
    -- The exit of the validator at `index` takes `state` to `after`.
    {index : ValidatorIndex} (computed : initiateValidatorExit config state index = .ok after) :
    -- The registry holds a validator at the index.
    ∃ validator, getValidator state index = .ok validator ∧
      -- Either the validator has started to exit.
      ((validator.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ after = state) ∨
        -- Or the validator has not started to exit.
        (validator.exitEpoch = FAR_FUTURE_EPOCH ∧ ∃ queued exitEpoch withdrawableEpoch,
          -- The exit queue gives the exit epoch, with the churn updated in `queued`.
          exitEpochAndUpdateChurnAtFork config (removeValidatorPqRegistration state index)
            validator.effectiveBalance = .ok (queued, exitEpoch) ∧
          -- The withdrawable epoch is the exit epoch plus the delay, with no overflow.
          addChecked exitEpoch config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY = .ok withdrawableEpoch ∧
          -- The validator gets both epochs in `queued`, which gives `after`.
          queued.setValidator index { validator with exitEpoch, withdrawableEpoch } =
            .ok after)) := by
  simp only [initiateValidatorExit, bind_ok_iff] at computed
  obtain ⟨validator, found, rest⟩ := computed
  refine ⟨validator, found, ?_⟩
  split at rest
  · rename_i started
    simp only [pure, Except.pure, Except.ok.injEq] at rest
    exact .inl ⟨by simpa using started, rest.symm⟩
  · rename_i notStarted
    simp only [bind_ok_iff, liftArith, mapError_ok_iff] at rest
    -- The exit then gives a state `queued` and two epochs.
    obtain ⟨⟨queued, exitEpoch⟩, queue, withdrawableEpoch, summed, final⟩ := rest
    exact .inr ⟨by simpa using notStarted, queued, exitEpoch, withdrawableEpoch, queue, summed,
      final⟩

/-- Starting an exit keeps the sizes. -/
theorem sameSizes_initiateValidatorExit {config : Config} {state after : BeaconState preset fork}
    {index : ValidatorIndex} (computed : initiateValidatorExit config state index = .ok after) :
    SameSizes state after := by
  obtain ⟨validator, _, ⟨_, rfl⟩ | ⟨_, queued, _, _, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact SameSizes.refl _
  · obtain ⟨validators, balances⟩ := exitQueue_validators_removed queue
    refine (?_ : SameSizes state queued).trans (sameSizes_setValidator set)
    exact ⟨by rw [validators], by rw [balances]⟩

/-- The values that a successful slashing computes, each with the step that gives it, in order. -/
structure SlashValidatorRun (config : Config) (state : BeaconState preset fork)
    (slashedIndex : ValidatorIndex) (whistleblowerIndex : Option ValidatorIndex) where
  /-- The state after the validator starts to exit. -/
  exited : BeaconState preset fork
  /-- The record of the validator in that state. -/
  validator : Validator
  /-- The current epoch plus `EPOCHS_PER_SLASHINGS_VECTOR`. -/
  withdrawable : Epoch
  /-- The state with the validator marked slashed. -/
  marked : BeaconState preset fork
  /-- The slashed balance of the current epoch before the slashing. -/
  slashed : Gwei
  /-- That balance plus the effective balance of the validator. -/
  total : Gwei
  /-- The slashings vector with that sum written. -/
  slashings : RootedVector Gwei preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat
  /-- The state after the first penalty. -/
  lowered : BeaconState preset fork
  /-- The proposer of the slot. -/
  proposer : ValidatorIndex
  /-- The share of the whistleblower reward that the proposer earns. -/
  reward : Gwei
  /-- The state after the proposer is paid. -/
  raised : BeaconState preset fork
  /-- The state after the whistleblower is paid. -/
  whistleblowerPaid : BeaconState preset fork
  /-- The validator exits. -/
  exitedOk : initiateValidatorExit config state slashedIndex = .ok exited
  /-- Its record in the exited state is read. -/
  validatorOk : getValidator exited slashedIndex = .ok validator
  /-- Its withdrawal is delayed. -/
  withdrawableOk :
    addChecked (getCurrentEpoch state) preset.EPOCHS_PER_SLASHINGS_VECTOR = .ok withdrawable
  /-- It is marked slashed, with that delay. -/
  markedOk : exited.setValidator slashedIndex
    { validator with
      slashed := true
      withdrawableEpoch := max validator.withdrawableEpoch withdrawable } = .ok marked
  /-- The slashed balance of the current epoch is read. -/
  slashedOk : readCircular marked.slashings.elements (getCurrentEpoch state) = .ok slashed
  /-- The effective balance of the validator is added to it. -/
  totalOk : addChecked slashed validator.effectiveBalance = .ok total
  /-- The sum is written back. -/
  slashingsOk : writeCircularRooted marked.slashings (getCurrentEpoch state) total = .ok slashings
  /-- The balance of the validator pays the first penalty. -/
  loweredOk : decreaseBalance { marked with slashings } slashedIndex
    (validator.effectiveBalance / (parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT) =
      .ok lowered
  /-- The proposer of the slot is read. -/
  proposerOk : getBeaconProposerIndex lowered = .ok proposer
  /-- The share of the proposer is computed. -/
  rewardOk : proposerShare preset fork
    (validator.effectiveBalance / (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT) =
      .ok reward
  /-- The proposer is paid. -/
  raisedOk : increaseBalance lowered proposer reward = .ok raised
  /-- The whistleblower, the proposer unless one is given, is paid the rest. -/
  whistleblowerPaidOk : increaseBalance raised (whistleblowerIndex.getD proposer)
    (validator.effectiveBalance / (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT -
      reward) = .ok whistleblowerPaid
  /-- The quotient of the first penalty is not zero. -/
  penaltyQuotient : (parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT ≠ 0
  /-- The quotient of the whistleblower reward is not zero. -/
  rewardQuotient : (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT ≠ 0

/-- The result of a successful slashing.

From Gloas the pending builder payments of the blocks of the validator are cancelled. -/
abbrev SlashValidatorRun.result {config : Config} {state : BeaconState preset fork}
    {slashedIndex : ValidatorIndex} {whistleblowerIndex : Option ValidatorIndex}
    (run : SlashValidatorRun config state slashedIndex whistleblowerIndex) :
    BeaconState preset fork :=
  if gloas : .glamsterdam ≤ fork then
    cancelProposerPayments run.whistleblowerPaid gloas slashedIndex
  else run.whistleblowerPaid

/-- The whistleblower reward is the effective balance over the reward quotient of the fork.

It fails exactly when that quotient is zero. -/
theorem whistleblowerReward_eq_ok_iff {validator : Validator} {reward : Gwei} :
    whistleblowerReward preset fork validator = .ok reward ↔
      (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT ≠ 0 ∧
        validator.effectiveBalance / (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT =
          reward := by
  unfold whistleblowerReward divChecked
  split <;> simp_all [liftArith, Except.mapError]

/-- The steps of a successful slashing, in order. -/
theorem slashValidator_ok {config : Config} {state after : BeaconState preset fork}
    {slashedIndex : ValidatorIndex} {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    ∃ run : SlashValidatorRun config state slashedIndex whistleblowerIndex, after = run.result := by
  simp only [slashValidator, whistleblowerReward_eq_ok_iff, bind_ok_iff, liftArith, mapError_ok_iff]
    at computed
  obtain ⟨exited, exitedOk, validator, found, withdrawable, delay, marked, markedOk, slashed,
    slashedOk, total, totalOk, slashings, slashingsOk, penalty, penaltyOk, lowered, loweredOk,
    proposer, proposerOk, _, ⟨rewardQuotient, rfl⟩, reward, rewardOk, raised, raisedOk,
    whistleblowerPaid, whistleblowerPaidOk, done⟩ := computed
  -- A quotient that is not zero gives the penalty that the run states.
  obtain ⟨penaltyQuotient, penaltyValue⟩ := divChecked_ok_iff.mp penaltyOk
  obtain rfl : penalty = _ := UInt64.toNat_inj.mp (penaltyValue.trans (UInt64.toNat_div _ _).symm)
  simp only [pure, Except.pure, Except.ok.injEq] at done
  exact ⟨⟨exited, validator, withdrawable, marked, slashed, total, slashings, lowered, proposer,
    reward, raised, whistleblowerPaid, exitedOk, found, delay, markedOk, slashedOk, totalOk,
    slashingsOk, loweredOk, proposerOk, rewardOk, raisedOk, whistleblowerPaidOk, penaltyQuotient,
    rewardQuotient⟩, done.symm⟩

/-- The fields that a slashing writes after the whistleblower is paid. -/
structure SlashValidatorWrites (preset : Preset) (fork : Base.Fork) where
  /-- From Gloas, the pending builder payments. -/
  builderPendingPayments : Since .glamsterdam fork (BuilderPendingPayments preset)

/-- The state with each field of the write-set replaced by its value in the writes. -/
abbrev SlashValidatorWrites.apply (writes : SlashValidatorWrites preset fork)
    (state : BeaconState preset fork) : BeaconState preset fork :=
  { state with builderPendingPayments := writes.builderPendingPayments }

/-- The values that a successful slashing writes after the whistleblower is paid.

Each field of the write-set takes its value in the result. -/
def SlashValidatorRun.writes {config : Config} {state : BeaconState preset fork}
    {slashedIndex : ValidatorIndex} {whistleblowerIndex : Option ValidatorIndex}
    (run : SlashValidatorRun config state slashedIndex whistleblowerIndex) :
    SlashValidatorWrites preset fork where
  builderPendingPayments := run.result.builderPendingPayments

/-- After the whistleblower is paid, a slashing changes only the fields of its write-set.

Every other field of the result is that of the last state of the run. -/
theorem SlashValidatorRun.result_writes {config : Config} {state : BeaconState preset fork}
    {slashedIndex : ValidatorIndex} {whistleblowerIndex : Option ValidatorIndex}
    (run : SlashValidatorRun config state slashedIndex whistleblowerIndex) :
    run.result = run.writes.apply run.whistleblowerPaid := by
  unfold SlashValidatorRun.writes SlashValidatorRun.result
  split
  -- From Gloas the result is the last state with the payments of the slashed validator cancelled.
  · rfl
  -- Before Gloas the result is the last state itself.
  · rfl

/-- Before Gloas, the result of a successful slashing is the last state of its run. -/
theorem SlashValidatorRun.result_eq_whistleblowerPaid_of_lt_gloas {config : Config}
    {state : BeaconState preset fork} {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (run : SlashValidatorRun config state slashedIndex whistleblowerIndex)
    (early : fork < .glamsterdam) : run.result = run.whistleblowerPaid := by
  unfold SlashValidatorRun.result
  exact dite_eq_right (Nat.not_le_of_lt early)

/-- From Gloas, the write-set of a successful slashing holds the payments of its last state.

Each payment for a block of the slashed validator is cancelled. -/
theorem SlashValidatorRun.writes_of_gloas {config : Config} {state : BeaconState preset fork}
    {slashedIndex : ValidatorIndex} {whistleblowerIndex : Option ValidatorIndex}
    (run : SlashValidatorRun config state slashedIndex whistleblowerIndex)
    (gloas : .glamsterdam ≤ fork) :
    run.writes = ⟨(cancelProposerPayments run.whistleblowerPaid gloas
      slashedIndex).builderPendingPayments⟩ := by
  unfold SlashValidatorRun.writes SlashValidatorRun.result
  simp only [gloas, ↓reduceDIte]

/-- The result of a successful slashing has the registry of the last state of its run. -/
theorem SlashValidatorRun.validators_result {config : Config} {state : BeaconState preset fork}
    {slashedIndex : ValidatorIndex} {whistleblowerIndex : Option ValidatorIndex}
    (run : SlashValidatorRun config state slashedIndex whistleblowerIndex) :
    run.result.validators = run.whistleblowerPaid.validators := by
  rw [run.result_writes]

/-- The result of a successful slashing has the balances of the last state of its run. -/
theorem SlashValidatorRun.balances_result {config : Config} {state : BeaconState preset fork}
    {slashedIndex : ValidatorIndex} {whistleblowerIndex : Option ValidatorIndex}
    (run : SlashValidatorRun config state slashedIndex whistleblowerIndex) :
    run.result.balances = run.whistleblowerPaid.balances := by
  rw [run.result_writes]

/-- Slashing a validator keeps the sizes. -/
theorem sameSizes_slashValidator {config : Config} {state after : BeaconState preset fork}
    {slashedIndex : ValidatorIndex} {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    SameSizes state after := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  -- The writes after the whistleblower is paid keep the registry and the balances.
  have cancelled : after.validators = run.whistleblowerPaid.validators ∧
      after.balances = run.whistleblowerPaid.balances := by
    rw [done]
    exact ⟨run.validators_result, run.balances_result⟩
  refine (sameSizes_initiateValidatorExit run.exitedOk).trans (SameSizes.trans ?_
    ((sameSizes_decreaseBalance run.loweredOk).trans ((sameSizes_increaseBalance run.raisedOk).trans
      ((sameSizes_increaseBalance run.whistleblowerPaidOk).trans
        ⟨by rw [cancelled.1], by rw [cancelled.2]⟩))))
  exact (sameSizes_setValidator run.markedOk).trans ⟨rfl, rfl⟩

/-- The running maximum of the exit epochs is at least its start and each exit epoch it reads. -/
theorem le_foldl_maxExitEpoch (validators : List Validator) (start : Epoch) :
    start ≤ validators.foldl (fun latest validator => max latest validator.exitEpoch) start ∧
      ∀ validator ∈ validators,
        validator.exitEpoch ≤
          validators.foldl (fun latest validator => max latest validator.exitEpoch) start := by
  induction validators generalizing start with
  | nil => exact ⟨UInt64.le_refl _, by simp⟩
  | cons first rest ih =>
    obtain ⟨startLe, restLe⟩ := ih (max start first.exitEpoch)
    have leMax : start ≤ max start first.exitEpoch ∧ first.exitEpoch ≤ max start first.exitEpoch := by
      simp only [max]
      split <;> simp_all [UInt64.le_iff_toNat_le]
      omega
    have trans : ∀ a b c : UInt64, a ≤ b → b ≤ c → a ≤ c := fun a b c ab bc => by
      rw [UInt64.le_iff_toNat_le] at *; omega
    refine ⟨trans _ _ _ leMax.1 startLe, fun validator mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | inRest
    · exact trans _ _ _ leMax.2 startLe
    · exact restLe validator inRest

/-- Before Electra, an exit queue that succeeds reads a churn limit that succeeds. -/
theorem getValidatorChurnLimit_of_exitQueueEpoch {config : Config}
    {state : BeaconState preset fork} {epoch : Epoch}
    (computed : exitQueueEpoch config state = .ok epoch) :
    ∃ limit, getValidatorChurnLimit config state = .ok limit := by
  cases limitOk : getValidatorChurnLimit config state with
  | ok limit => exact ⟨limit, rfl⟩
  | error error =>
    simp only [exitQueueEpoch, limitOk, bind, Except.bind] at computed
    split at computed <;> cases computed

/-- Before Electra, take an exit epoch of the queue other than the far future.

It held fewer exits than the churn limit, or none if the limit is zero.

So after the exit that takes it, it holds at most the churn limit, or one. -/
theorem exitQueueEpoch_churn {config : Config} {state : BeaconState preset fork} {epoch : Epoch}
    {limit : UInt64} (computed : exitQueueEpoch config state = .ok epoch)
    (limitOk : getValidatorChurnLimit config state = .ok limit)
    (finite : epoch ≠ FAR_FUTURE_EPOCH) :
    (state.validators.data.toList.filter (·.exitEpoch == epoch)).length <
      max 1 limit.toNat := by
  simp only [exitQueueEpoch, limitOk, bind, Except.bind, pure, Except.pure] at computed
  split at computed
  · cases computed
  rename_i earliest _
  split at computed
  · rename_i _ full
    have sum := (addChecked_ok_iff.mp (mapError_ok_iff.mp computed)).2
    -- No validator exits at the epoch after the latest exit epoch.
    have none : state.validators.data.toList.filter (·.exitEpoch == epoch) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro validator mem same
      have sameEpoch : validator.exitEpoch = epoch := by simpa using same
      by_cases far : validator.exitEpoch = FAR_FUTURE_EPOCH
      · exact finite (sameEpoch ▸ far)
      have le := (le_foldl_maxExitEpoch
        (state.validators.data.toList.filter (·.exitEpoch != FAR_FUTURE_EPOCH)) earliest).2
        validator (List.mem_filter.mpr ⟨mem, by simp [far]⟩)
      rw [sameEpoch, UInt64.le_iff_toNat_le] at le
      have one : (1 : UInt64).toNat = 1 := rfl
      omega
    rw [none, List.length_nil]
    omega
  · rename_i _ notFull
    cases computed
    omega

/-- A state with the same registry reads the same validators. -/
theorem getValidator_of_validators_eq {state after : BeaconState preset fork}
    (same : after.validators = state.validators) (index : ValidatorIndex) :
    getValidator after index = getValidator state index := by
  simp [getValidator, same]

/-- A read of a balance returns the balance at its position of the list. -/
theorem getBalance_eq_ok_iff {state : BeaconState preset fork} {index : ValidatorIndex}
    {balance : Gwei} :
    getBalance state index = .ok balance ↔ state.balances.data[index.toNat]? = some balance := by
  rw [getBalance_eq_getBalanceAt]
  exact getBalanceAt_eq_ok_iff

/-- The lookup returns a validator exactly when it is the one at its index of the registry. -/
theorem getValidator_eq_ok_iff {state : BeaconState preset fork} {index : ValidatorIndex}
    {validator : Validator} :
    getValidator state index = .ok validator ↔
      state.validators.data[index.toNat]? = some validator := by
  rw [getValidator_eq_getValidatorAt]
  exact getValidatorAt_eq_ok_iff

/-- The slashed flag of a validator, or the error of an index outside the registry. -/
def slashedFlag (state : BeaconState preset fork) (index : ValidatorIndex) :
    Except AccessorError Bool :=
  (getValidator state index).map (·.slashed)

/-- The slashed flag at a position of the registry, or nothing outside it.

From Gloas the registry has no limit in its type, so a position may lie beyond every index.

So results that hold at each position of the registry read the flag here. -/
def slashedFlagAt (state : BeaconState preset fork) (position : Nat) : Option Bool :=
  (state.validators.data[position]?).map (·.slashed)

/-- A fold changes no slashed flag at a position that none of its inputs names. -/
theorem slashedFlagAt_foldlM {β α ε : Type}
    -- Each value that the fold threads holds a state, which this map reads.
    (toState : β → BeaconState preset fork)
    -- The step of the fold, and the indices that each input names.
    {step : β → α → Except ε β} (named : α → List ValidatorIndex)
    -- Each step may change slashed flags only at the positions of the indices its input names.
    (kept : ∀ b x b', step b x = .ok b' → ∀ position,
      (∀ index ∈ named x, index.toNat ≠ position) →
        slashedFlagAt (toState b') position = slashedFlagAt (toState b) position)
    -- The fold over `items` takes `start` to `done`.
    {items : List α} {start done : β} (computed : items.foldlM step start = .ok done)
    -- No input names the position.
    (position : Nat) (outside : ∀ x ∈ items, ∀ index ∈ named x, index.toNat ≠ position) :
    -- The slashed flag at the position stays.
    slashedFlagAt (toState done) position = slashedFlagAt (toState start) position :=
  foldlM_ok_invariant_of_mem
    (fun b => slashedFlagAt (toState b) position = slashedFlagAt (toState start) position)
    (fun _ x _ member same ok => (kept _ x _ ok position (outside x member)).trans same)
    rfl computed

/-- A replaced validator is read back at its index. -/
theorem getValidator_putValidator_self {state : BeaconState preset fork}
    {index : ValidatorIndex} (inside : index.toNat < state.validators.data.size)
    (validator : Validator) :
    getValidator (state.putValidator index.toNat inside validator) index = .ok validator := by
  simp [getValidator, BeaconState.putValidator, inside]

/-- Replacing a validator leaves the validators at other indices. -/
theorem getValidator_putValidator_of_ne {state : BeaconState preset fork}
    {index other : ValidatorIndex} (inside : index.toNat < state.validators.data.size)
    (distinct : other ≠ index) (validator : Validator) :
    getValidator (state.putValidator index.toNat inside validator) other =
      getValidator state other := by
  have : index.toNat ≠ other.toNat := fun same => distinct (UInt64.toNat_inj.mp same).symm
  simp [getValidator, BeaconState.putValidator, this]

/-- A replaced validator is read back at its index. -/
theorem getValidator_setValidator_self {state after : BeaconState preset fork}
    {index : ValidatorIndex} {validator : Validator}
    (set : state.setValidator index validator = .ok after) :
    getValidator after index = .ok validator := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  exact getValidator_putValidator_self inside validator

/-- Replacing a validator leaves the validators at other indices. -/
theorem getValidator_setValidator_of_ne {state after : BeaconState preset fork}
    {index other : ValidatorIndex} {validator : Validator}
    (set : state.setValidator index validator = .ok after) (distinct : other ≠ index) :
    getValidator after other = getValidator state other := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  exact getValidator_putValidator_of_ne inside distinct validator

/-- A validator that starts to exit may withdraw a fixed delay after its exit epoch. -/
theorem initiateValidatorExit_withdrawableEpoch {config : Config}
    {state after : BeaconState preset fork} {index : ValidatorIndex} {validator : Validator}
    -- The registry holds `validator` at the index.
    (found : getValidator state index = .ok validator)
    -- The validator has not started to exit.
    (notExiting : validator.exitEpoch = FAR_FUTURE_EPOCH)
    -- The exit of the validator takes `state` to `after`.
    (computed : initiateValidatorExit config state index = .ok after) :
    -- The registry of `after` holds a validator `exited` at the index.
    ∃ exited, getValidator after index = .ok exited ∧
      -- Its withdrawable epoch is its exit epoch plus the delay, with no wrap at `2^64`.
      exited.withdrawableEpoch.toNat =
        exited.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
  obtain ⟨read, readOk, ⟨started, _⟩ | ⟨_, queued, exitEpoch, withdrawableEpoch, queue, summed,
    set⟩⟩ := initiateValidatorExit_ok computed
  · rw [found] at readOk
    cases readOk
    exact absurd notExiting started
  · rw [found] at readOk
    cases readOk
    have sum := (addChecked_ok_iff.mp summed).2
    refine ⟨{ validator with exitEpoch, withdrawableEpoch }, ?_, sum⟩
    rw [← getValidator_of_validators_eq (exitQueue_validators_removed queue).1] at found
    exact getValidator_setValidator_self set

/-- Raising a balance changes only the balances. -/
theorem increaseBalance_frame {state after : BeaconState preset fork}
    {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) :
    after = { state with balances := after.balances } := by
  obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp computed
  rfl

/-- Raising a balance leaves the registry. -/
theorem increaseBalance_validators {state after : BeaconState preset fork}
    {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) :
    after.validators = state.validators := by
  obtain ⟨_, set⟩ := increaseBalance_ok computed
  obtain ⟨_, rfl⟩ := setBalance_ok set
  rfl

/-- Lowering a balance leaves the registry. -/
theorem decreaseBalance_validators {state after : BeaconState preset fork}
    {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state index delta = .ok after) :
    after.validators = state.validators := by
  obtain ⟨_, set⟩ := decreaseBalance_ok computed
  obtain ⟨_, rfl⟩ := setBalance_ok set
  rfl

/-- Raising a balance adds the amount at its own index, without overflow, and keeps the others. -/
theorem balance_increaseBalance {state after : BeaconState preset fork}
    {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) {j : Nat} {balance : Gwei}
    (found : state.balances.data[j]? = some balance) :
    ∃ raised, after.balances.data[j]? = some raised ∧
      raised.toNat = balance.toNat + if index.toNat = j then delta.toNat else 0 := by
  obtain ⟨inside, fits, rfl⟩ := increaseBalance_eq_ok_iff.mp computed
  by_cases same : index.toNat = j
  · subst same
    rw [Array.getElem?_eq_getElem inside, Option.some.injEq] at found
    subst found
    exact ⟨state.balances.data[index.toNat] + delta, by simp [BeaconState.putBalance],
      by simp [toNat_add_of_lt fits]⟩
  · exact ⟨balance, by simp [BeaconState.putBalance, same, found], by simp [same]⟩

/-- Lowering a balance subtracts the amount at its own index, stopping at zero.

It keeps the other balances. -/
theorem balance_decreaseBalance {state after : BeaconState preset fork}
    {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state index delta = .ok after) {j : Nat} {balance : Gwei}
    (found : state.balances.data[j]? = some balance) :
    ∃ lowered, after.balances.data[j]? = some lowered ∧
      lowered.toNat = if index.toNat = j then balance.toNat - delta.toNat else balance.toNat := by
  obtain ⟨inside, rfl⟩ := decreaseBalance_eq_ok_iff.mp computed
  by_cases same : index.toNat = j
  · subst same
    rw [Array.getElem?_eq_getElem inside, Option.some.injEq] at found
    subst found
    exact ⟨saturatingSub state.balances.data[index.toNat] delta, by simp [BeaconState.putBalance],
      by simp [toNat_saturatingSub]⟩
  · exact ⟨balance, by simp [BeaconState.putBalance, same, found], by simp [same]⟩

/-- A successful raise of a balance, then a lowering by the same amount, restores the state. -/
theorem decreaseBalance_of_increaseBalance {state after : BeaconState preset fork}
    {index : ValidatorIndex} {delta : Gwei}
    (increased : increaseBalance state index delta = .ok after) :
    decreaseBalance after index delta = .ok state := by
  obtain ⟨inside, fits, rfl⟩ := increaseBalance_eq_ok_iff.mp increased
  refine decreaseBalance_eq_ok_iff.mpr ⟨by simpa [BeaconState.putBalance] using inside, ?_⟩
  have restored : saturatingSub (state.balances.data[index.toNat] + delta) delta =
      state.balances.data[index.toNat] :=
    UInt64.toNat_inj.mp (by rw [toNat_saturatingSub, toNat_add_of_lt fits]; omega)
  simp [BeaconState.putBalance, restored]

/-- After a lowering of a balance, a raise by the same amount always succeeds.

The balance becomes the larger of the original balance and the amount. -/
theorem increaseBalance_of_decreaseBalance {state after : BeaconState preset fork}
    {index : ValidatorIndex} {delta : Gwei}
    (decreased : decreaseBalance state index delta = .ok after) :
    ∃ inside : index.toNat < state.balances.data.size,
      increaseBalance after index delta =
        .ok (state.putBalance index.toNat inside (max state.balances.data[index.toNat] delta)) := by
  obtain ⟨inside, rfl⟩ := decreaseBalance_eq_ok_iff.mp decreased
  have := state.balances.data[index.toNat].toNat_lt_size
  have := delta.toNat_lt_size
  have sum :
      (saturatingSub state.balances.data[index.toNat] delta).toNat + delta.toNat < 2 ^ 64 := by
    rw [toNat_saturatingSub]
    simp only [UInt64.size] at *
    omega
  refine ⟨inside, increaseBalance_eq_ok_iff.mpr ⟨by simpa [BeaconState.putBalance] using inside,
    by simpa [BeaconState.putBalance] using sum, ?_⟩⟩
  have value : saturatingSub state.balances.data[index.toNat] delta + delta =
      max state.balances.data[index.toNat] delta := by
    apply UInt64.toNat_inj.mp
    rw [toNat_add_of_lt sum, toNat_saturatingSub, UInt64.max_def]
    split <;> rename_i order <;> rw [UInt64.le_iff_toNat_le] at order <;> omega
  simp [BeaconState.putBalance, value]

/-- A raise by the same amount undoes a lowering exactly when the amount is at most the balance. -/
theorem increaseBalance_eq_ok_self_iff_of_decreaseBalance {state after : BeaconState preset fork}
    {index : ValidatorIndex} {delta : Gwei}
    (decreased : decreaseBalance state index delta = .ok after)
    (inside : index.toNat < state.balances.data.size) :
    increaseBalance after index delta = .ok state ↔ delta ≤ state.balances.data[index.toNat] := by
  obtain ⟨_, restored⟩ := increaseBalance_of_decreaseBalance decreased
  rw [restored, Except.ok.injEq]
  have value : max state.balances.data[index.toNat] delta = state.balances.data[index.toNat] ↔
      delta ≤ state.balances.data[index.toNat] := by
    rw [UInt64.max_def]
    split <;> rename_i order <;> rw [UInt64.le_iff_toNat_le] at order
    · rw [← UInt64.toNat_inj, UInt64.le_iff_toNat_le]
      omega
    · rw [UInt64.le_iff_toNat_le]
      simp only [true_iff]
      omega
  constructor
  · intro same
    have := congrArg (fun s : BeaconState preset fork => s.balances.data[index.toNat]?) same
    simp [BeaconState.putBalance, inside] at this
    exact value.mp this
  · intro le
    simp [BeaconState.putBalance, value.mpr le]

/-- Two successful raises also succeed in the other order, with the same state.

The two indices may be equal. -/
theorem increaseBalance_comm {state first second : BeaconState preset fork}
    {index other : ValidatorIndex} {delta otherDelta : Gwei}
    (firstOk : increaseBalance state index delta = .ok first)
    (secondOk : increaseBalance first other otherDelta = .ok second) :
    ∃ swapped, increaseBalance state other otherDelta = .ok swapped ∧
      increaseBalance swapped index delta = .ok second := by
  obtain ⟨inside, fits, rfl⟩ := increaseBalance_eq_ok_iff.mp firstOk
  obtain ⟨otherInside, otherFits, rfl⟩ := increaseBalance_eq_ok_iff.mp secondOk
  by_cases distinct : other.toNat ≠ index.toNat
  · simp only [BeaconState.putBalance, Array.size_set, Array.getElem_set, Ne.symm distinct,
      ite_false] at otherInside otherFits ⊢
    refine ⟨_, increaseBalance_eq_ok_iff.mpr ⟨otherInside, otherFits, rfl⟩,
      increaseBalance_eq_ok_iff.mpr ⟨by simpa [BeaconState.putBalance] using inside, ?_, ?_⟩⟩
    · simpa [BeaconState.putBalance, Array.getElem_set, distinct, Ne.symm distinct] using fits
    · simp [BeaconState.putBalance, Array.getElem_set, distinct, Array.set_comm _ _ distinct]
  · obtain rfl : other = index := UInt64.toNat_inj.mp (Classical.not_not.mp distinct)
    simp only [BeaconState.putBalance, Array.getElem_set_self, toNat_add_of_lt fits]
      at otherFits ⊢
    have swappedFits :
        state.balances.data[other.toNat].toNat + otherDelta.toNat < 2 ^ 64 := by
      omega
    refine ⟨_, increaseBalance_eq_ok_iff.mpr ⟨inside, swappedFits, rfl⟩,
      increaseBalance_eq_ok_iff.mpr ⟨by simpa [BeaconState.putBalance] using inside, ?_, ?_⟩⟩
    · simp only [BeaconState.putBalance, Array.getElem_set_self, toNat_add_of_lt swappedFits]
      omega
    · simp [BeaconState.putBalance, UInt64.add_assoc, UInt64.add_comm delta]

/-- Two lowerings of balances give the same state in either order.

The two indices may be equal. -/
theorem decreaseBalance_comm {state first second : BeaconState preset fork}
    {index other : ValidatorIndex} {delta otherDelta : Gwei}
    (firstOk : decreaseBalance state index delta = .ok first)
    (secondOk : decreaseBalance first other otherDelta = .ok second) :
    ∃ swapped, decreaseBalance state other otherDelta = .ok swapped ∧
      decreaseBalance swapped index delta = .ok second := by
  obtain ⟨inside, rfl⟩ := decreaseBalance_eq_ok_iff.mp firstOk
  obtain ⟨otherInside, rfl⟩ := decreaseBalance_eq_ok_iff.mp secondOk
  simp only [BeaconState.putBalance, Array.size_set] at otherInside
  refine ⟨_, decreaseBalance_eq_ok_iff.mpr ⟨otherInside, rfl⟩,
    decreaseBalance_eq_ok_iff.mpr ⟨by simpa [BeaconState.putBalance] using inside, ?_⟩⟩
  by_cases distinct : other.toNat ≠ index.toNat
  · simp [BeaconState.putBalance, Array.getElem_set, distinct, Ne.symm distinct,
      Array.set_comm _ _ distinct]
  · obtain rfl : other = index := UInt64.toNat_inj.mp (Classical.not_not.mp distinct)
    have swapped : saturatingSub (saturatingSub state.balances.data[other.toNat] delta)
          otherDelta =
        saturatingSub (saturatingSub state.balances.data[other.toNat] otherDelta) delta :=
      UInt64.toNat_inj.mp (by simp only [toNat_saturatingSub]; omega)
    simp [BeaconState.putBalance, swapped]

/-- Equal slashed flags at the position of an index give equal reads of the flag at that index. -/
theorem slashedFlag_eq_of_slashed {state after : BeaconState preset fork} {index : ValidatorIndex}
    (same : slashedFlagAt after index.toNat = slashedFlagAt state index.toNat) :
    slashedFlag after index = slashedFlag state index := by
  unfold slashedFlag getValidator
  unfold slashedFlagAt at same
  revert same
  cases after.validators.data[index.toNat]? <;> cases state.validators.data[index.toNat]? <;>
    simp [Except.map]

/-- A write that keeps the slashed flag of its validator keeps every slashed flag. -/
theorem slashedFlagAt_setValidatorAt {state after : BeaconState preset fork} {index : Nat}
    {old validator : Validator} (found : getValidatorAt state index = .ok old)
    (set : state.setValidatorAt index validator = .ok after)
    (flag : validator.slashed = old.slashed) (position : Nat) :
    slashedFlagAt after position = slashedFlagAt state position := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok set
  rw [getValidatorAt_eq_ok_iff] at found
  simp only [slashedFlagAt, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set]
  split
  · rename_i equal
    rw [← equal, found, Option.map_some, Option.map_some, flag]
  · rfl

/-- Starting an exit changes no slashed flag, at any position of the registry. -/
theorem slashedFlagAt_initiateValidatorExit {config : Config}
    {state after : BeaconState preset fork} {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after) (position : Nat) :
    slashedFlagAt after position = slashedFlagAt state position := by
  obtain ⟨validator, found, ⟨_, rfl⟩ | ⟨_, queued, _, _, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · rfl
  have same := (exitQueue_validators_removed queue).1
  rw [← getValidator_of_validators_eq same, getValidator_eq_getValidatorAt] at found
  rw [setValidator_eq_setValidatorAt] at set
  rw [slashedFlagAt_setValidatorAt found set rfl, slashedFlagAt, same]
  rfl

/-- Slashing a validator sets its slashed flag, and changes no slashed flag at another position. -/
theorem slashValidator_slashedFlag {config : Config} {state after : BeaconState preset fork}
    {slashedIndex : ValidatorIndex} {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    slashedFlag after slashedIndex = .ok true ∧
      ∀ position, position ≠ slashedIndex.toNat →
        slashedFlagAt after position = slashedFlagAt state position := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  -- The writes after the whistleblower is paid keep the registry.
  have cancelled : after.validators = run.whistleblowerPaid.validators := by
    rw [done, run.validators_result]
  -- The balance steps keep the registry in which the validator is marked slashed.
  have same := cancelled.trans ((increaseBalance_validators run.whistleblowerPaidOk).trans
    ((increaseBalance_validators run.raisedOk).trans (decreaseBalance_validators run.loweredOk)))
  replace same : after.validators = run.marked.validators := same
  refine ⟨?_, fun position distinct => ?_⟩
  · simp [slashedFlag, getValidator_of_validators_eq same,
      getValidator_setValidator_self run.markedOk, Except.map]
  · obtain ⟨_, marked⟩ := setValidator_ok run.markedOk
    rw [slashedFlagAt, same, marked, BeaconState.putValidator,
      Serialization.Ssz.RootedForkList.data_set, Array.getElem?_set_ne _ (Ne.symm distinct)]
    exact slashedFlagAt_initiateValidatorExit run.exitedOk position

/-- Slashing a validator keeps the record of every other validator. -/
theorem getValidator_slashValidator_of_ne {config : Config} {state after : BeaconState preset fork}
    {index other : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    (computed : slashValidator config state index whistleblower = .ok after)
    (distinct : other ≠ index) :
    getValidator after other = getValidator state other := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  -- The balance steps and the last step keep the registry in which the validator is marked.
  have same : after.validators = run.marked.validators := by
    rw [done, run.validators_result, increaseBalance_validators run.whistleblowerPaidOk,
      increaseBalance_validators run.raisedOk, decreaseBalance_validators run.loweredOk]
  rw [getValidator_of_validators_eq same, getValidator_setValidator_of_ne run.markedOk distinct]
  obtain ⟨_, _, ⟨_, exited⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok run.exitedOk
  · rw [exited]
  · rw [getValidator_setValidator_of_ne set distinct,
      getValidator_of_validators_eq (exitQueue_validators_removed queue).1]

/-! ## The builder payments of a slashing -/

/-- Raising a balance leaves the builder payments. -/
theorem increaseBalance_payments {state after : BeaconState preset fork}
    {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) :
    after.builderPendingPayments = state.builderPendingPayments := by
  obtain ⟨_, set⟩ := increaseBalance_ok computed
  obtain ⟨_, rfl⟩ := setBalance_ok set
  rfl

/-- Lowering a balance leaves the builder payments. -/
theorem decreaseBalance_payments {state after : BeaconState preset fork}
    {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state index delta = .ok after) :
    after.builderPendingPayments = state.builderPendingPayments := by
  obtain ⟨_, set⟩ := decreaseBalance_ok computed
  obtain ⟨_, rfl⟩ := setBalance_ok set
  rfl

/-- The exit queue leaves the builder payments. -/
theorem exitEpochAndUpdateChurnAtFork_payments {config : Config}
    {state after : BeaconState preset fork}
    {exitBalance : Gwei} {exitEpoch : Epoch}
    (computed : exitEpochAndUpdateChurnAtFork config state exitBalance = .ok (after, exitEpoch)) :
    after.builderPendingPayments = state.builderPendingPayments := by
  unfold exitEpochAndUpdateChurnAtFork at computed
  split at computed
  · obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps computed
    rfl
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨_, _, rfl, _⟩ := computed
    rfl

/-- Starting an exit leaves the builder payments. -/
theorem initiateValidatorExit_payments {config : Config} {state after : BeaconState preset fork}
    {index : ValidatorIndex} (computed : initiateValidatorExit config state index = .ok after) :
    after.builderPendingPayments = state.builderPendingPayments := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok computed
  · rfl
  · have kept := exitEpochAndUpdateChurnAtFork_payments queue
    obtain ⟨_, rfl⟩ := setValidator_ok set
    exact kept

/-- From Gloas, a slashing cancels exactly the pending builder payments of the slashed proposer.

Each payment whose proposer is the slashed validator becomes the payment of no bid.

Every other payment stays. -/
theorem slashValidator_payments {config : Config} {state after : BeaconState preset fork}
    {slashedIndex : ValidatorIndex} {whistleblowerIndex : Option ValidatorIndex}
    (gloas : .glamsterdam ≤ fork)
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    after.builderPendingPayments gloas =
      .ofVector ((state.builderPendingPayments gloas).elements.map fun payment =>
        if payment.proposerIndex = slashedIndex then .empty else payment) := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  rw [done, run.result_writes, run.writes_of_gloas gloas]
  simp only [cancelProposerPayments]
  rw [increaseBalance_payments run.whistleblowerPaidOk, increaseBalance_payments run.raisedOk,
    decreaseBalance_payments run.loweredOk]
  have kept := initiateValidatorExit_payments run.exitedOk
  obtain ⟨inside, marked⟩ := setValidator_ok run.markedOk
  show RootedVector.ofVector ((run.marked.builderPendingPayments gloas).elements.map _) = _
  rw [marked]
  show RootedVector.ofVector ((run.exited.builderPendingPayments gloas).elements.map _) = _
  rw [kept]

/-- A read of a replaced balance returns the new balance. -/
theorem getBalance_setBalance_self {state after : BeaconState preset fork}
    {index : ValidatorIndex} {balance : Gwei}
    (set : state.setBalance index balance = .ok after) :
    getBalance after index = .ok balance := by
  obtain ⟨inside, rfl⟩ := setBalance_ok set
  simp [getBalance, BeaconState.putBalance, inside]

/-- An append within the limit adds the element at the end. -/
theorem appendWithinLimit_data {switch : Base.Fork} {α : Type} {limit : Nat}
    {progressive : Option Nat} {list after : ForkList switch fork α limit progressive} {item : α}
    (computed : appendWithinLimit list item = .ok after) : after.data = list.data.push item := by
  unfold appendWithinLimit at computed
  split at computed
  · cases computed
    rfl
  · cases computed

/-- An append to a list with room gives the list with the item at its end. -/
theorem appendWithinLimit_of_fits {switch : Base.Fork} {α : Type} {limit : Nat}
    {progressive : Option Nat} {list : ForkList switch fork α limit progressive}
    (fits : withinBound (forkLimit switch fork limit progressive) (list.data.size + 1))
    (item : α) :
    appendWithinLimit list item = .ok ⟨list.data.push item, by simpa using fits⟩ :=
  dite_eq_left_of_eq_true (eq_true fits)

/-- A pending deposit added to the queue changes no other field of the state. -/
theorem addPendingDeposit_eq {state after : BeaconState preset fork} {electra : .pectra ≤ fork}
    {deposit : PendingDeposit} (computed : addPendingDeposit state electra deposit = .ok after) :
    ∃ pending, after = { state with pendingDeposits := fun _ => pending } := by
  simp only [addPendingDeposit, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨pending, _, rfl⟩ := computed
  exact ⟨pending, rfl⟩

/-- From Electra: the values of a successful queueing of the excess balance of a validator.

The excess is the balance above `MIN_ACTIVATION_BALANCE`. -/
structure QueueExcessActiveBalanceRun (state : BeaconState preset fork)
    (electra : .pectra ≤ fork) (index : ValidatorIndex) where
  /-- The balance of the validator, which decides whether it has an excess. -/
  balance : Gwei
  /-- The balance is read. -/
  balanceOk : getBalance state index = .ok balance
  /-- The record of the validator.

  Nothing constrains it without an excess. -/
  validator : Validator
  /-- With an excess, the record is read. -/
  validatorOk :
    preset.MIN_ACTIVATION_BALANCE < balance → getValidator state index = .ok validator
  /-- The pending deposits that the result takes with an excess.

  Nothing constrains them without an excess. -/
  pending : PendingDeposits preset fork
  /-- With an excess `b - MIN_ACTIVATION_BALANCE`, for the balance `b`, a deposit of it is appended.

  It carries the signature of the point at infinity and the slot `GENESIS_SLOT`. -/
  pendingOk : preset.MIN_ACTIVATION_BALANCE < balance →
    appendWithinLimit (state.pendingDeposits electra) ⟨validator.pubkey,
      validator.withdrawalCredentials, balance - preset.MIN_ACTIVATION_BALANCE,
      internalDepositSignature fork, GENESIS_SLOT⟩ = .ok pending
  /-- The state with the lowered balance, whose other fields the result takes with an excess.

  Nothing constrains it without an excess. -/
  lowered : BeaconState preset fork
  /-- With an excess, the balance becomes `MIN_ACTIVATION_BALANCE`. -/
  loweredOk : preset.MIN_ACTIVATION_BALANCE < balance →
    state.setBalance index preset.MIN_ACTIVATION_BALANCE = .ok lowered

/-- From Electra: the state after a successful queueing of the excess balance of a validator.

With an excess it is the lowered state with the new pending deposits.

Without an excess it is the state before. -/
abbrev QueueExcessActiveBalanceRun.result {state : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (run : QueueExcessActiveBalanceRun state electra index) : BeaconState preset fork :=
  if preset.MIN_ACTIVATION_BALANCE < run.balance then
    { run.lowered with pendingDeposits := fun _ => run.pending }
  else state

/-- From Electra: a successful queueing of the excess balance of a validator has a run.

With an excess it reads the record, appends the deposit and lowers the balance.

Without an excess it keeps the state. -/
theorem queueExcessActiveBalance_steps {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (computed : queueExcessActiveBalance state electra index = .ok after) :
    ∃ run : QueueExcessActiveBalanceRun state electra index, after = run.result := by
  simp only [queueExcessActiveBalance, bind_ok_iff] at computed
  obtain ⟨balance, balanceOk, computed⟩ := computed
  split at computed
  · rename_i above
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨validator, validatorOk, pending, pendingOk, lowered, loweredOk, rfl⟩ := computed
    exact ⟨⟨balance, balanceOk, validator, fun _ => validatorOk, pending, fun _ => pendingOk,
      lowered, fun _ => loweredOk⟩, by simp only [QueueExcessActiveBalanceRun.result, above,
      ↓reduceIte]⟩
  · rename_i notAbove
    simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    -- Without an excess nothing else is read, so any record, queue and state stand for them.
    exact ⟨⟨balance, balanceOk, ⟨default, default, 0, false, 0, 0, 0, 0, default, default⟩,
      fun above => absurd above notAbove, state.pendingDeposits electra,
      fun above => absurd above notAbove, state, fun above => absurd above notAbove⟩,
      by simp only [QueueExcessActiveBalanceRun.result, notAbove, ↓reduceIte]⟩

/-- From Electra: given a run, a queueing of the excess balance succeeds and returns its result. -/
theorem queueExcessActiveBalance_eq_result {state : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (run : QueueExcessActiveBalanceRun state electra index) :
    queueExcessActiveBalance state electra index = .ok run.result := by
  by_cases above : preset.MIN_ACTIVATION_BALANCE < run.balance
  · simp only [queueExcessActiveBalance, QueueExcessActiveBalanceRun.result, run.balanceOk,
      run.validatorOk above, run.pendingOk above, run.loweredOk above, above, ↓reduceIte, bind,
      Except.bind, pure, Except.pure]
  · simp only [queueExcessActiveBalance, QueueExcessActiveBalanceRun.result, run.balanceOk,
      above, ↓reduceIte, bind, Except.bind, pure, Except.pure]

/-- The fields that a queueing of the excess balance of a validator writes. -/
structure QueueExcessActiveBalanceWrites (preset : Preset) (fork : Base.Fork) where
  /-- The balances, in which the queueing may lower one. -/
  balances : Balances preset fork
  /-- From Electra, the pending deposits, to which the queueing may append one. -/
  pendingDeposits : Since .pectra fork (PendingDeposits preset fork)

/-- The state with each field of the write-set replaced by its value in the writes. -/
abbrev QueueExcessActiveBalanceWrites.apply (writes : QueueExcessActiveBalanceWrites preset fork)
    (state : BeaconState preset fork) : BeaconState preset fork :=
  { state with balances := writes.balances, pendingDeposits := writes.pendingDeposits }

/-- The values that a queueing of the excess balance of a validator writes.

Each field of the write-set takes its value in the result. -/
def QueueExcessActiveBalanceRun.writes {state : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (run : QueueExcessActiveBalanceRun state electra index) :
    QueueExcessActiveBalanceWrites preset fork where
  balances := run.result.balances
  pendingDeposits := run.result.pendingDeposits

/-- A queueing of the excess balance of a validator changes only the fields of its write-set.

Every other field of the result is that of the state before. -/
theorem QueueExcessActiveBalanceRun.result_writes {state : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (run : QueueExcessActiveBalanceRun state electra index) :
    run.result = run.writes.apply state := by
  unfold QueueExcessActiveBalanceRun.writes QueueExcessActiveBalanceRun.result
  by_cases above : preset.MIN_ACTIVATION_BALANCE < run.balance
  -- With an excess the lowered state differs from the state before only in its balances.
  · obtain ⟨_, lowered⟩ := setBalance_ok (run.loweredOk above)
    simp only [above, ↓reduceIte, lowered]
    rfl
  -- Without an excess the result is the state before.
  · simp only [above, ↓reduceIte]

/-- From Electra: a queueing of the excess balance of a validator changes only its write-set. -/
theorem queueExcessActiveBalance_writes {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (computed : queueExcessActiveBalance state electra index = .ok after) :
    ∃ writes : QueueExcessActiveBalanceWrites preset fork, after = writes.apply state := by
  obtain ⟨run, rfl⟩ := queueExcessActiveBalance_steps computed
  exact ⟨run.writes, run.result_writes⟩

/-- With an excess, the result has the balances of the lowered state.

Without an excess it has the balances of the state before. -/
theorem QueueExcessActiveBalanceRun.balances_result {state : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (run : QueueExcessActiveBalanceRun state electra index) :
    run.result.balances = if preset.MIN_ACTIVATION_BALANCE < run.balance then
      run.lowered.balances else state.balances := by
  by_cases above : preset.MIN_ACTIVATION_BALANCE < run.balance <;>
    simp only [QueueExcessActiveBalanceRun.result, above, ↓reduceIte]

/-- With an excess, the result has the new pending deposits of the run.

Without an excess it has the pending deposits of the state before. -/
theorem QueueExcessActiveBalanceRun.pendingDeposits_result {state : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (run : QueueExcessActiveBalanceRun state electra index) :
    run.result.pendingDeposits electra = if preset.MIN_ACTIVATION_BALANCE < run.balance then
      run.pending else state.pendingDeposits electra := by
  by_cases above : preset.MIN_ACTIVATION_BALANCE < run.balance <;>
    simp only [QueueExcessActiveBalanceRun.result, above, ↓reduceIte]

/-- Without a balance above the activation balance, the result is the state before. -/
theorem QueueExcessActiveBalanceRun.result_of_not_lt {state : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (run : QueueExcessActiveBalanceRun state electra index)
    (notAbove : ¬ preset.MIN_ACTIVATION_BALANCE < run.balance) :
    run.result = state := by
  simp only [QueueExcessActiveBalanceRun.result, notAbove, ↓reduceIte]

/-- The result has the balance `min b MIN_ACTIVATION_BALANCE` at the index, for the balance `b`.

Every other balance stays the same. -/
theorem QueueExcessActiveBalanceRun.getElem?_balances_result {state : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (run : QueueExcessActiveBalanceRun state electra index) (position : Nat) :
    run.result.balances.data[position]? =
      if position = index.toNat then some (min run.balance preset.MIN_ACTIVATION_BALANCE)
      else state.balances.data[position]? := by
  have read := getBalance_eq_ok_iff.mp run.balanceOk
  rw [run.balances_result]
  by_cases above : preset.MIN_ACTIVATION_BALANCE < run.balance
  -- With an excess the balance at the index is replaced by `MIN_ACTIVATION_BALANCE`.
  · obtain ⟨_, lowered⟩ := setBalance_ok (run.loweredOk above)
    have minimum : min run.balance preset.MIN_ACTIVATION_BALANCE =
        preset.MIN_ACTIVATION_BALANCE :=
      by rw [UInt64.min_def, ite_eq_right_iff.mpr fun le => absurd above (UInt64.not_lt.mpr le)]
    simp only [above, ↓reduceIte, lowered, BeaconState.putBalance, Array.getElem?_set, minimum]
    by_cases same : position = index.toNat
    · simp [same]
    · simp [same, Ne.symm same]
  -- Without an excess the balance at the index is already at most `MIN_ACTIVATION_BALANCE`.
  · have minimum : min run.balance preset.MIN_ACTIVATION_BALANCE = run.balance :=
      by rw [UInt64.min_def, ite_eq_left_iff.mpr fun no => absurd (UInt64.not_lt.mp above) no]
    simp only [above, ↓reduceIte, minimum]
    by_cases same : position = index.toNat
    · simp [same, read]
    · simp [same]

/-- The balance above the activation balance moves to the end of the pending deposits. -/
theorem queueExcessActiveBalance_balance {state after : BeaconState preset fork}
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {balance : Gwei}
    -- The balance at the index is `balance`.
    (found : getBalance state index = .ok balance)
    -- Queueing the excess balance of the index takes `state` to `after`.
    (computed : queueExcessActiveBalance state electra index = .ok after) :
    -- The balance keeps at most the activation balance.
    getBalance after index = .ok (min balance preset.MIN_ACTIVATION_BALANCE) ∧
      -- Some deposits `added` go to the end of the pending deposits.
      ∃ added : List PendingDeposit,
        (after.pendingDeposits electra).data.toList =
          (state.pendingDeposits electra).data.toList ++ added ∧
        -- The amounts added and the new balance add up to the old balance.
        (added.map (·.amount.toNat)).sum + (min balance preset.MIN_ACTIVATION_BALANCE).toNat =
          balance.toNat := by
  obtain ⟨run, rfl⟩ := queueExcessActiveBalance_steps computed
  -- The balance that the run reads is the balance given.
  obtain rfl : run.balance = balance := Except.ok.inj (run.balanceOk.symm.trans found)
  have read : getBalance run.result index = .ok (min run.balance preset.MIN_ACTIVATION_BALANCE) :=
    getBalance_eq_ok_iff.mpr (by simp [run.getElem?_balances_result])
  refine ⟨read, ?_⟩
  rw [run.pendingDeposits_result]
  by_cases above : preset.MIN_ACTIVATION_BALANCE < run.balance
  -- With an excess the queue gains one deposit of the excess.
  · have minimum : min run.balance preset.MIN_ACTIVATION_BALANCE =
        preset.MIN_ACTIVATION_BALANCE :=
      by rw [UInt64.min_def, ite_eq_right_iff.mpr fun le => absurd above (UInt64.not_lt.mpr le)]
    simp only [above, ↓reduceIte, appendWithinLimit_data (run.pendingOk above), Array.toList_push,
      minimum]
    refine ⟨_, rfl, ?_⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have := UInt64.lt_iff_toNat_lt.mp above
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt above)]
    omega
  -- Without an excess the queue stays and the balance is already at most the activation balance.
  · have minimum : min run.balance preset.MIN_ACTIVATION_BALANCE = run.balance :=
      by rw [UInt64.min_def, ite_eq_left_iff.mpr fun no => absurd (UInt64.not_lt.mp above) no]
    simp only [above, ↓reduceIte, minimum]
    exact ⟨[], by simp, by simp⟩

/-- Moving the balance above the activation balance to the queue keeps the sizes. -/
theorem sameSizes_queueExcessActiveBalance {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (computed : queueExcessActiveBalance state electra index = .ok after) :
    SameSizes state after := by
  obtain ⟨run, rfl⟩ := queueExcessActiveBalance_steps computed
  refine ⟨congrArg (·.validators.data.size) run.result_writes, ?_⟩
  rw [run.balances_result]
  split
  · exact (sameSizes_setBalance (run.loweredOk ‹_›)).2
  · rfl

/-- Moving excess balance to the pending queue leaves the registry unchanged. -/
theorem queueExcessActiveBalance_validators {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (computed : queueExcessActiveBalance state electra index = .ok after) :
    after.validators = state.validators := by
  obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes computed
  rfl

/-- From Electra: the values of a successful switch of a validator to compounding credentials. -/
structure SwitchToCompoundingValidatorRun (state : BeaconState preset fork)
    (electra : .pectra ≤ fork) (index : ValidatorIndex) where
  /-- The record of the validator before the switch. -/
  validator : Validator
  /-- The record is read. -/
  validatorOk : getValidator state index = .ok validator
  /-- The state with the new credentials, from which the excess balance is queued. -/
  switched : BeaconState preset fork
  /-- Byte 0 of the credentials becomes the compounding prefix `0x02`, and the rest stays.

  The Electra beacon chain specification gives this step, §Beacon state mutators. -/
  switchedOk : state.setValidator index
    { validator with
      withdrawalCredentials :=
        validator.withdrawalCredentials.set 0 COMPOUNDING_WITHDRAWAL_PREFIX[0] } = .ok switched
  /-- The state after the excess balance is queued, which is the result. -/
  queued : BeaconState preset fork
  /-- The queueing of the excess balance, from the state with the new credentials, succeeds. -/
  queuedOk : queueExcessActiveBalance switched electra index = .ok queued

/-- From Electra: the state after a successful switch to compounding credentials. -/
abbrev SwitchToCompoundingValidatorRun.result {state : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (run : SwitchToCompoundingValidatorRun state electra index) : BeaconState preset fork :=
  run.queued

/-- From Electra: a successful switch to compounding credentials has a run.

It reads the record, writes the new credentials and queues the excess balance. -/
theorem switchToCompoundingValidator_steps {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (computed : switchToCompoundingValidator state electra index = .ok after) :
    ∃ run : SwitchToCompoundingValidatorRun state electra index, after = run.result := by
  simp only [switchToCompoundingValidator, bind_ok_iff] at computed
  obtain ⟨validator, validatorOk, switched, switchedOk, queuedOk⟩ := computed
  exact ⟨⟨validator, validatorOk, switched, switchedOk, after, queuedOk⟩, rfl⟩

/-- From Electra: given a run, a switch to compounding credentials succeeds with its result. -/
theorem switchToCompoundingValidator_eq_result {state : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (run : SwitchToCompoundingValidatorRun state electra index) :
    switchToCompoundingValidator state electra index = .ok run.result := by
  simp only [switchToCompoundingValidator, run.validatorOk, run.switchedOk, run.queuedOk, bind,
    Except.bind]

/-- A validator that switches to compounding credentials has compounding credentials.

The sizes stay the same. -/
theorem switchToCompoundingValidator_compounding {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (computed : switchToCompoundingValidator state electra index = .ok after) :
    SameSizes state after ∧ ∃ validator, getValidator after index = .ok validator ∧
      hasCompoundingWithdrawalCredential validator = true := by
  obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps computed
  refine ⟨(sameSizes_setValidator run.switchedOk).trans
    (sameSizes_queueExcessActiveBalance run.queuedOk),
    { run.validator with withdrawalCredentials :=
      run.validator.withdrawalCredentials.set 0 COMPOUNDING_WITHDRAWAL_PREFIX[0] }, ?_, ?_⟩
  · rw [getValidator_of_validators_eq (queueExcessActiveBalance_validators run.queuedOk)]
    exact getValidator_setValidator_self run.switchedOk
  · simp [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential]

/-! ## The balances of a slashing -/

/-- The share of a whistleblower reward that goes to the proposer.

From Altair it is one eighth of the reward.

From Altair it fails exactly when eight times the reward reaches `2^64`.

Before Altair it is the reward over the proposer reward quotient, and fails if that is zero. -/
theorem proposerShare_eq_ok_iff {reward share : Gwei} :
    proposerShare preset fork reward = .ok share ↔
      if .altair ≤ fork then reward.toNat * 8 < 2 ^ 64 ∧ share.toNat = reward.toNat / 8
      else preset.PROPOSER_REWARD_QUOTIENT ≠ 0 ∧
        share.toNat = reward.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat := by
  unfold proposerShare
  split
  · have weight : PROPOSER_WEIGHT.toNat = 8 := rfl
    have denominator : WEIGHT_DENOMINATOR.toNat = 64 := rfl
    simp only [bind_ok_iff, liftArith, mapError_ok_iff, mulChecked_ok_iff, pure, Except.pure,
      Except.ok.injEq, weight]
    constructor
    · rintro ⟨product, ⟨fits, value⟩, rfl⟩
      refine ⟨fits, ?_⟩
      rw [UInt64.toNat_div, value, denominator]
      omega
    · rintro ⟨fits, value⟩
      refine ⟨reward * PROPOSER_WEIGHT, ⟨fits, ?_⟩, ?_⟩
      · rw [UInt64.toNat_mul, weight, Nat.mod_eq_of_lt fits]
      · rw [← UInt64.toNat_inj, UInt64.toNat_div, UInt64.toNat_mul, weight, Nat.mod_eq_of_lt fits,
          denominator, value]
        omega
  · rw [liftArith, mapError_ok_iff, divChecked_ok_iff]

/-- The proposer share divides by zero exactly when the proposer reward quotient is zero.

That holds only before Altair, since from Altair the share does not read that quotient. -/
theorem proposerShare_eq_divisionByZero_iff {reward : Gwei} :
    proposerShare preset fork reward = .error (.arith .divisionByZero) ↔
      fork < .altair ∧ preset.PROPOSER_REWARD_QUOTIENT = 0 := by
  unfold proposerShare
  split
  · rename_i altair
    refine ⟨fun failed => ?_, fun ⟨before, _⟩ => absurd altair (Nat.not_le_of_lt before)⟩
    -- From Altair the denominator is a constant, so only the product can fail, by an overflow.
    simp only [liftArith, bind_eq_error_iff, mapError_eq_error_iff, mulChecked_error_iff, pure,
      Except.pure, reduceCtorEq, and_false, exists_false, or_false] at failed
    obtain ⟨_, ⟨rfl, -⟩, other⟩ := failed
    cases other
  · rename_i before
    simp only [liftArith, mapError_eq_error_iff, divChecked_error_iff, AccessorError.arith.injEq]
    exact ⟨fun ⟨_, ⟨_, zero⟩, _⟩ => ⟨Nat.lt_of_not_le before, zero⟩,
      fun ⟨_, zero⟩ => ⟨_, ⟨rfl, zero⟩, rfl⟩⟩

/-- The share of a whistleblower reward that goes to the proposer is at most the reward. -/
theorem proposerShare_le {reward share : Gwei}
    (computed : proposerShare preset fork reward = .ok share) : share.toNat ≤ reward.toNat := by
  have value := proposerShare_eq_ok_iff.mp computed
  split at value
  all_goals
    rw [value.2]
    exact Nat.div_le_self _ _

/-- Starting an exit keeps the balances. -/
theorem balances_initiateValidatorExit {config : Config} {state after : BeaconState preset fork}
    {position : ValidatorIndex}
    (computed : initiateValidatorExit config state position = .ok after) :
    after.balances = state.balances := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok computed
  · rfl
  · obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
    obtain ⟨_, rfl⟩ := setValidator_ok set
    rfl

/-- Starting an exit keeps the slashed balances. -/
theorem slashings_initiateValidatorExit {config : Config} {state after : BeaconState preset fork}
    {index : ValidatorIndex} (computed : initiateValidatorExit config state index = .ok after) :
    after.slashings = state.slashings := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok computed
  · rfl
  · obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
    obtain ⟨_, rfl⟩ := setValidator_ok set
    rfl

/-- Starting an exit keeps the balances, the slot and the proposer lookahead. -/
theorem effectiveBalance_initiateValidatorExit {config : Config}
    {state after : BeaconState preset fork} {index : ValidatorIndex} {validator : Validator}
    -- The registry holds `validator` at the index.
    (found : getValidator state index = .ok validator)
    -- The exit of the validator takes `state` to `after`.
    (computed : initiateValidatorExit config state index = .ok after) :
    -- The balances stay.
    after.balances = state.balances ∧
      -- The slot stays.
      after.slot = state.slot ∧
      -- The proposer lookahead stays.
      after.proposerLookahead = state.proposerLookahead ∧
      -- The validator that exits keeps its effective balance.
      ∃ exited, getValidator after index = .ok exited ∧
        exited.effectiveBalance = validator.effectiveBalance := by
  obtain ⟨read, readOk, ⟨_, rfl⟩ | ⟨_, queued, exitEpoch, withdrawableEpoch, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact ⟨rfl, rfl, rfl, validator, found, rfl⟩
  · rw [found] at readOk
    cases readOk
    have self := getValidator_setValidator_self set
    obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
    obtain ⟨_, rfl⟩ := setValidator_ok set
    exact ⟨rfl, rfl, rfl, _, self, rfl⟩

/-- The share that the proposer of a slashing earns, of the reward for the slashed validator.

That reward is the effective balance, read in the state before the slashing, over its quotient. -/
theorem SlashValidatorRun.proposerShare_ok {config : Config} {state : BeaconState preset fork}
    {slashedIndex : ValidatorIndex} {whistleblowerIndex : Option ValidatorIndex}
    {validator : Validator} (run : SlashValidatorRun config state slashedIndex whistleblowerIndex)
    (found : getValidator state slashedIndex = .ok validator) :
    proposerShare preset fork
      (validator.effectiveBalance / (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT) =
        .ok run.reward := by
  -- The exit keeps the effective balance of the validator.
  obtain ⟨-, -, -, exitedValidator, exitedFound, effective⟩ :=
    effectiveBalance_initiateValidatorExit found run.exitedOk
  rw [run.validatorOk, Except.ok.injEq] at exitedFound
  subst exitedFound
  exact effective ▸ run.rewardOk

/-- The balances after a slashing, read from the values of its run. -/
theorem SlashValidatorRun.balance_result {config : Config} {state : BeaconState preset fork}
    {slashedIndex : ValidatorIndex} {whistleblowerIndex : Option ValidatorIndex}
    {validator : Validator} {j : Nat} {balance : Gwei}
    (run : SlashValidatorRun config state slashedIndex whistleblowerIndex)
    -- The slashed validator is `validator`, read in the state before the slashing.
    (found : getValidator state slashedIndex = .ok validator)
    -- The balance at position `j` before the slashing is `balance`.
    (held : state.balances.data[j]? = some balance) :
    -- The balance at position `j` after the run is some `paid`.
    ∃ paid, run.result.balances.data[j]? = some paid ∧
      -- The amount `paid` is the sum of the three terms below.
      paid.toNat =
        -- The slashed validator first loses a penalty, and its balance stops at zero.
        (if slashedIndex.toNat = j then balance.toNat -
          -- The penalty is its effective balance over the slashing penalty quotient.
          (validator.effectiveBalance /
            (parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT).toNat
        -- Every other balance stays.
        else balance.toNat) +
        -- The proposer of the run then gains its share of the reward.
        (if run.proposer.toNat = j then run.reward.toNat else 0) +
        -- The whistleblower gains the rest.
        (if (whistleblowerIndex.getD run.proposer).toNat = j then
          -- The reward is the effective balance of the slashed validator over its quotient.
          (validator.effectiveBalance /
            (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT).toNat - run.reward.toNat
        else 0) := by
  -- The exit keeps the balances and the effective balance of the validator.
  obtain ⟨balances, -, -, exitedValidator, exitedFound, effective⟩ :=
    effectiveBalance_initiateValidatorExit found run.exitedOk
  rw [run.validatorOk, Except.ok.injEq] at exitedFound
  subst exitedFound
  have paidOk := run.whistleblowerPaidOk
  have loweredOk := run.loweredOk
  have bound := UInt64.le_iff_toNat_le.mpr (proposerShare_le run.rewardOk)
  rw [effective] at paidOk loweredOk bound
  obtain ⟨_, markedEq⟩ := setValidator_ok run.markedOk
  have start : ({ run.marked with slashings := run.slashings } :
      BeaconState preset fork).balances.data[j]? = some balance := by
    show run.marked.balances.data[j]? = _
    rw [markedEq]
    show run.exited.balances.data[j]? = _
    rw [balances]
    exact held
  obtain ⟨penalized, penalizedAt, penalizedValue⟩ := balance_decreaseBalance loweredOk start
  obtain ⟨rewarded, rewardedAt, rewardedValue⟩ := balance_increaseBalance run.raisedOk penalizedAt
  obtain ⟨paid, paidAt, paidValue⟩ := balance_increaseBalance paidOk rewardedAt
  -- The writes after the whistleblower is paid keep the balances.
  refine ⟨paid, by rw [run.balances_result]; exact paidAt, ?_⟩
  rw [paidValue, rewardedValue, penalizedValue, UInt64.toNat_sub_of_le _ _ bound]

/-- The balances after a slashing, with a whistleblower that is by default the proposer. -/
theorem balance_slashValidator {config : Config} {state after : BeaconState preset fork}
    {slashedIndex : ValidatorIndex} {whistleblowerIndex : Option ValidatorIndex}
    -- The slashed validator is `validator`, read in the state before the slashing.
    {validator : Validator} (found : getValidator state slashedIndex = .ok validator)
    -- Slashing that validator, with the given whistleblower, takes `state` to `after`.
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    -- An index `proposer` gains a share `share`; before Fulu, nothing here says which index.
    ∃ proposer share,
      -- From Fulu, `proposer` is the proposer of the slot, read in the state before the slashing.
      (.fusaka ≤ fork → getBeaconProposerIndex state = .ok proposer) ∧
      -- The proposer's share of the reward is `share`.
      proposerShare preset fork
        -- The reward is the validator's effective balance over the whistleblower reward quotient.
        (validator.effectiveBalance / (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT) =
          .ok share ∧
      -- The rest holds at each position `j` that has a balance `balance` before the slashing.
      ∀ j balance, state.balances.data[j]? = some balance →
        -- The balance at position `j` after the slashing is some `paid`.
        ∃ paid, after.balances.data[j]? = some paid ∧
          -- The amount `paid` is the sum of the three terms below.
          paid.toNat =
            -- The slashed validator first loses a penalty, and its balance stops at zero.
            (if slashedIndex.toNat = j then balance.toNat -
              -- The penalty is its effective balance over the slashing penalty quotient.
              (validator.effectiveBalance /
                (parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT).toNat
            -- Every other balance stays.
            else balance.toNat) +
            -- One index then gains the proposer's share of the reward.
            (if proposer.toNat = j then share.toNat else 0) +
            -- The whistleblower gains the rest.
            (if (whistleblowerIndex.getD proposer).toNat = j then
              (validator.effectiveBalance /
                (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT).toNat - share.toNat
            else 0) := by
  obtain ⟨run, rfl⟩ := slashValidator_ok computed
  obtain ⟨-, slot, lookahead, -⟩ := effectiveBalance_initiateValidatorExit found run.exitedOk
  obtain ⟨_, markedEq⟩ := setValidator_ok run.markedOk
  refine ⟨run.proposer, run.reward, fun fulu => ?_, run.proposerShare_ok found,
    fun _ _ held => run.balance_result found held⟩
  obtain ⟨_, set⟩ := decreaseBalance_ok run.loweredOk
  obtain ⟨_, lowered⟩ := setBalance_ok set
  rw [← run.proposerOk, lowered]
  simp only [getBeaconProposerIndex, fulu, ↓reduceDIte]
  simp only [BeaconState.putBalance, markedEq, BeaconState.putValidator, slot, lookahead]

end EthLib.Consensus
