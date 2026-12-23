module

public import EthLib.Consensus.Proofs.Transition.EpochUpdates

/-!
# Proofs: the update of the effective balances succeeds

The update succeeds when each balance and each effective balance is below 2^63 Gwei.

The two bands of the preset must also be below 2^63 Gwei, as they are on mainnet and minimal.

The increment and the hysteresis quotient of the preset must be positive.

The update leaves the balances unchanged.

Each validator keeps every field except its effective balance.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {state after : BeaconState preset fork}

/-- The two bands of hysteresis of a preset are each below 2^63 Gwei.

A zero quotient or a zero increment also passes, since this property then reads both bands as zero.

The update can fail on either, so the theorem that it succeeds asks that both be positive. -/
abbrev Preset.HysteresisBandsBelow (preset : Preset) : Prop :=
  (preset.EFFECTIVE_BALANCE_INCREMENT / preset.HYSTERESIS_QUOTIENT).toNat *
      preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat < 2 ^ 63 ∧
    (preset.EFFECTIVE_BALANCE_INCREMENT / preset.HYSTERESIS_QUOTIENT).toNat *
      preset.HYSTERESIS_UPWARD_MULTIPLIER.toNat < 2 ^ 63

/-- The bands of hysteresis of the mainnet preset are below 2^63 Gwei. -/
theorem Preset.hysteresisBandsBelow_mainnet : Preset.mainnet.HysteresisBandsBelow := by
  decide

/-- The bands of hysteresis of the minimal preset are below 2^63 Gwei. -/
theorem Preset.hysteresisBandsBelow_minimal : Preset.minimal.HysteresisBandsBelow := by
  decide

/-- An updated effective balance succeeds with positive divisors and each amount below 2^63 Gwei. -/
private theorem updatedEffectiveBalance_exists_ok
    -- The largest effective balance, the balance and the old effective balance.
    {largest balance effectiveBalance : Gwei}
    -- The rounding of a balance that leaves its band takes a remainder by the increment.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The hysteresis step divides the increment by the quotient.
    (quotient : preset.HYSTERESIS_QUOTIENT ≠ 0)
    -- The two bands of hysteresis of the preset are below 2^63 Gwei.
    (bands : preset.HysteresisBandsBelow)
    -- The balance is below 2^63 Gwei.
    (low : balance.toNat < 2 ^ 63)
    -- The old effective balance is below 2^63 Gwei.
    (old : effectiveBalance.toNat < 2 ^ 63) :
    -- The update of the effective balance succeeds.
    ∃ result, updatedEffectiveBalance preset largest balance effectiveBalance = .ok result := by
  -- The update adds a band of hysteresis to each balance and to each effective balance.
  --
  -- Each sum is checked, so an amount near 2^64 Gwei can make the update fail.
  obtain ⟨down, up⟩ := bands
  have stepOk := divChecked_ok_iff.mpr
    ⟨quotient, UInt64.toNat_div preset.EFFECTIVE_BALANCE_INCREMENT _⟩
  have rounded := (roundToIncrement_ok_iff (amount := balance)).mpr ⟨increment, rfl⟩
  have downOk := mulChecked_of_lt (Nat.lt_trans down (by decide))
  have upOk := mulChecked_of_lt (Nat.lt_trans up (by decide))
  have downNat := (mulChecked_ok_iff.mp downOk).2
  have upNat := (mulChecked_ok_iff.mp upOk).2
  have sumDown := addChecked_of_lt (a := balance)
    (b := preset.EFFECTIVE_BALANCE_INCREMENT / preset.HYSTERESIS_QUOTIENT *
      preset.HYSTERESIS_DOWNWARD_MULTIPLIER) (by omega)
  have sumUp := addChecked_of_lt (a := effectiveBalance)
    (b := preset.EFFECTIVE_BALANCE_INCREMENT / preset.HYSTERESIS_QUOTIENT *
      preset.HYSTERESIS_UPWARD_MULTIPLIER) (by omega)
  simp only [updatedEffectiveBalance, leavesBand, liftAccessor, liftArith, stepOk, downOk, upOk,
    sumDown, sumUp, rounded, Except.mapError, bind, Except.bind, pure, Except.pure]
  split
  -- The test of the band succeeds, since both of its sums fit.
  · rename_i heq
    split at heq <;> simp_all
  -- The balance either leaves the band or not, and the update succeeds in both cases.
  · split <;> exact ⟨_, rfl⟩

/-- An updated effective balance stays below 2^63 Gwei when the old one and the balance are. -/
private theorem updatedEffectiveBalance_lt {largest balance effectiveBalance result : Gwei}
    (low : balance.toNat < 2 ^ 63) (old : effectiveBalance.toNat < 2 ^ 63)
    (computed : updatedEffectiveBalance preset largest balance effectiveBalance = .ok result) :
    result.toNat < 2 ^ 63 :=
  Nat.lt_of_le_of_lt (updatedEffectiveBalance_le_max computed) (Nat.max_lt.mpr ⟨old, low⟩)

/-- The update of one effective balance keeps the balances, and the bound on effective balances.

The balances and the effective balances must be below 2^63 Gwei before. -/
private theorem updateEffectiveBalance_keeps {index : Nat}
    (balances : ∀ balance ∈ state.balances.data, balance.toNat < 2 ^ 63)
    (effective : ∀ validator ∈ state.validators.data, validator.effectiveBalance.toNat < 2 ^ 63)
    (computed : updateEffectiveBalance state index = .ok after) :
    after.balances = state.balances ∧
      ∀ validator ∈ after.validators.data, validator.effectiveBalance.toNat < 2 ^ 63 := by
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, found, balance, read, effectiveBalance, updated, set⟩ := computed
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  refine ⟨rfl, fun other member => ?_⟩
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at member
  rcases Array.mem_or_eq_of_mem_set (w := inside) member with old | rfl
  · exact effective other old
  · exact updatedEffectiveBalance_lt
      (balances _ (Array.mem_of_getElem? (getBalanceAt_eq_ok_iff.mp read)))
      (effective _ (Array.mem_of_getElem? (getValidatorAt_eq_ok_iff.mp found))) updated

/-- The update of one effective balance keeps the balances, and replaces one validator. -/
private theorem updateEffectiveBalance_ok
    -- A position of the registry.
    {index : Nat}
    -- The update of the effective balance at that position takes `state` to `after`.
    (computed : updateEffectiveBalance state index = .ok after) :
    -- The balances stay.
    after.balances = state.balances ∧
      -- There are a validator, its balance and its new effective balance.
      ∃ validator balance effectiveBalance,
      -- The position holds that validator in the registry.
      state.validators.data[index]? = some validator ∧
        -- The position holds that balance in the balances.
        state.balances.data[index]? = some balance ∧
        -- The new effective balance is the update of the old one, with that balance.
        updatedEffectiveBalance preset (maxEffectiveBalanceAtFork preset fork validator)
          balance validator.effectiveBalance = .ok effectiveBalance ∧
        -- The position holds the old validator with the new effective balance; others stay.
        ∀ j, after.validators.data[j]? = if index = j
          then some { validator with effectiveBalance } else state.validators.data[j]? := by
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, found, balance, read, effectiveBalance, updated, set⟩ := computed
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  refine ⟨rfl, validator, balance, effectiveBalance, getValidatorAt_eq_ok_iff.mp found,
    getBalanceAt_eq_ok_iff.mp read, updated, fun j => ?_⟩
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set]

/-- The update of one effective balance succeeds at a position of the registry. -/
private theorem updateEffectiveBalance_exists_ok
    -- A position.
    {index : Nat}
    -- The rounding of a balance that leaves its band takes a remainder by the increment.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The hysteresis step divides the increment by the quotient.
    (quotient : preset.HYSTERESIS_QUOTIENT ≠ 0)
    -- The two bands of hysteresis of the preset are below 2^63 Gwei.
    (bands : preset.HysteresisBandsBelow)
    -- The registry holds one balance per validator.
    (matched : BalancesMatch state)
    -- The position is in the registry.
    (lt : index < state.validators.data.size)
    -- Each balance is below 2^63 Gwei.
    (balances : ∀ balance ∈ state.balances.data, balance.toNat < 2 ^ 63)
    -- Each effective balance is below 2^63 Gwei.
    (effective : ∀ validator ∈ state.validators.data, validator.effectiveBalance.toNat < 2 ^ 63) :
    -- The update of the effective balance at that position succeeds.
    ∃ after, updateEffectiveBalance state index = .ok after := by
  have balanceLt : index < state.balances.data.size := by
    unfold BalancesMatch at matched
    omega
  have found : getValidatorAt state index = .ok state.validators.data[index] := by
    rw [getValidatorAt_eq_ok_iff, Array.getElem?_eq_getElem lt]
  have read : getBalanceAt state index = .ok state.balances.data[index] := by
    rw [getBalanceAt_eq_ok_iff, Array.getElem?_eq_getElem balanceLt]
  obtain ⟨effectiveBalance, updated⟩ := updatedEffectiveBalance_exists_ok
    (largest := maxEffectiveBalanceAtFork preset fork state.validators.data[index]) increment
    quotient bands
    (balances _ (Array.getElem_mem balanceLt)) (effective _ (Array.getElem_mem lt))
  have set : state.setValidatorAt index
      { state.validators.data[index] with effectiveBalance } =
        .ok (state.putValidator index lt
          { state.validators.data[index] with effectiveBalance }) := by
    unfold BeaconState.setValidatorAt
    rw [dite_eq_left_of_eq_true (eq_true lt)]
  refine ⟨state.putValidator index lt
    { state.validators.data[index] with effectiveBalance }, ?_⟩
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok]
  exact ⟨_, found, _, read, _, updated, set⟩

/-- The update of the effective balances succeeds when every amount is below 2^63 Gwei.

The amounts are the balances, the effective balances and the two bands of the preset.

The registry must hold one balance for each validator.

The increment and the hysteresis quotient must be positive. -/
theorem processEffectiveBalanceUpdates_total (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (quotient : preset.HYSTERESIS_QUOTIENT ≠ 0) (bands : preset.HysteresisBandsBelow)
    (matched : BalancesMatch state)
    (balances : ∀ balance ∈ state.balances.data, balance.toNat < 2 ^ 63)
    (effective : ∀ validator ∈ state.validators.data, validator.effectiveBalance.toNat < 2 ^ 63) :
    ∃ after, processEffectiveBalanceUpdates state = .ok after := by
  unfold processEffectiveBalanceUpdates
  refine foldlM_exists_ok_of_invariant (fun current : BeaconState preset fork =>
      SameSizes state current ∧ current.balances = state.balances ∧
        ∀ validator ∈ current.validators.data, validator.effectiveBalance.toNat < 2 ^ 63)
    ?_ state ⟨SameSizes.refl state, rfl, effective⟩
  rintro current index member ⟨sizes, kept, bounded⟩
  have currentBalances : ∀ balance ∈ current.balances.data, balance.toNat < 2 ^ 63 :=
    kept ▸ balances
  obtain ⟨next, computed⟩ := updateEffectiveBalance_exists_ok increment quotient bands
    (balancesMatch_of_sameSizes sizes matched)
    (by rw [sizes.1]; exact List.mem_range.mp member) currentBalances bounded
  obtain ⟨same, below⟩ := updateEffectiveBalance_keeps currentBalances bounded computed
  exact ⟨next, computed, sizes.trans (sameSizes_updateEffectiveBalance computed),
    same.trans kept, below⟩

/-- The update of the effective balances leaves the balances unchanged. -/
theorem processEffectiveBalanceUpdates_balances
    (computed : processEffectiveBalanceUpdates state = .ok after) :
    after.balances = state.balances := by
  unfold processEffectiveBalanceUpdates at computed
  exact foldlM_ok_rel (fun a b : BeaconState preset fork => b.balances = a.balances)
    (fun _ => rfl) (fun one two => two.trans one)
    (fun _ _ _ step => (updateEffectiveBalance_ok step).1) computed

/-- A successful pass finds a balance at each position of the registry. -/
theorem processEffectiveBalanceUpdates_owned
    (computed : processEffectiveBalanceUpdates state = .ok after) {index : Nat}
    {validator : Validator} (found : state.validators.data[index]? = some validator) :
    ∃ balance : Gwei, state.balances.data[index]? = some balance := by
  unfold processEffectiveBalanceUpdates at computed
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  obtain ⟨middle, next, prefixOk, atIndex, -⟩ :=
    (foldlM_ok_steps (fun _ _ => True) (fun _ => trivial) (fun _ _ => trivial)
      (fun _ _ _ _ => trivial) computed).2 index (by simpa using inside)
  simp only [List.getElem_range] at atIndex
  have balances : middle.balances = state.balances :=
    foldlM_ok_rel (fun a b : BeaconState preset fork => b.balances = a.balances)
      (fun _ => rfl) (fun one two => two.trans one)
      (fun _ _ _ step => (updateEffectiveBalance_ok step).1) prefixOk
  obtain ⟨-, -, amount, -, -, amountAt, -, -⟩ := updateEffectiveBalance_ok atIndex
  rw [balances] at amountAt
  exact ⟨amount, amountAt⟩

/-- A successful pass applies the scalar effective-balance update at each validator's index. -/
theorem processEffectiveBalanceUpdates_effectiveBalance_eq
    -- The update of the effective balances takes `state` to `after`.
    (computed : processEffectiveBalanceUpdates state = .ok after)
    {index : Nat}
    -- The position `index` holds `validator` in the registry of `state`.
    {validator : Validator} (found : state.validators.data[index]? = some validator)
    -- The position holds `balance` in the balances of `state`.
    {balance : Gwei} (owned : state.balances.data[index]? = some balance) :
    -- The position holds the original validator with a new effective balance, all else kept.
    ∃ effectiveBalance : Gwei,
      after.validators.data[index]? = some { validator with effectiveBalance } ∧
        -- That effective balance is the update from the original validator and balance.
        updatedEffectiveBalance preset (maxEffectiveBalanceAtFork preset fork validator)
          balance validator.effectiveBalance = .ok effectiveBalance := by
  unfold processEffectiveBalanceUpdates at computed
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  -- The pass reaches this index after steps at different indices only.
  obtain ⟨middle, next, prefixOk, atIndex, -⟩ :=
    (foldlM_ok_steps (fun _ _ => True) (fun _ => trivial) (fun _ _ => trivial)
      (fun _ _ _ _ => trivial) computed).2 index (by simpa using inside)
  simp only [List.getElem_range] at atIndex
  have balances : middle.balances = state.balances :=
    foldlM_ok_rel (fun a b : BeaconState preset fork => b.balances = a.balances)
      (fun _ => rfl) (fun one two => two.trans one)
      (fun _ _ _ step => (updateEffectiveBalance_ok step).1) prefixOk
  have notEarlier : ∀ j ∈ (List.range state.validators.data.size).take index, j ≠ index := by
    intro j member
    simp only [List.take_range, List.mem_range] at member
    omega
  have distinct : (((List.range state.validators.data.size).take index).map id).Nodup := by
    simpa only [List.map_id, List.take_range] using
      (List.nodup_range (n := min index state.validators.data.size))
  obtain ⟨-, untouched, -⟩ := foldlM_ok_pointwise (fun _ : BeaconState preset fork => True)
    (fun current => current.validators.data[index]?) id index (fun _ old => old) distinct
    (fun _ _ _ _ _ _ => trivial)
    (fun j _ current later _ step different => by
      obtain ⟨-, _, _, _, _, _, _, view⟩ := updateEffectiveBalance_ok step
      change j ≠ index at different
      simp only [view, different, ite_false])
    (fun j member _ _ _ _ same => absurd same (notEarlier j member)) trivial prefixOk
  obtain ⟨-, original, amount, effectiveBalance, originalAt, amountAt, scalar, -⟩ :=
    updateEffectiveBalance_ok atIndex
  rw [untouched notEarlier, found, Option.some.injEq] at originalAt
  subst original
  rw [balances, owned, Option.some.injEq] at amountAt
  subst amount
  -- Distinct indices keep this result from being overwritten by a later step.
  let H : Nat → Option Validator → Option Validator := fun _ current => current.map fun old =>
    match updatedEffectiveBalance preset (maxEffectiveBalanceAtFork preset fork old) balance
        old.effectiveBalance with
    | .ok effectiveBalance => { old with effectiveBalance }
    | .error _ => old
  obtain ⟨-, -, changed⟩ := foldlM_ok_pointwise
    (fun current => SameSizes state current ∧ current.balances = state.balances)
    (fun current => current.validators.data[index]?) id index H
    (by simpa using List.nodup_range)
    (fun _ _ _ _ ⟨sizes, kept⟩ step =>
      ⟨sizes.trans (sameSizes_updateEffectiveBalance step),
        (updateEffectiveBalance_ok step).1.trans kept⟩)
    (fun j member current _ ⟨sizes, _⟩ step other => by
      obtain ⟨-, _, _, _, _, _, _, view⟩ := updateEffectiveBalance_ok step
      simp only [view, show j ≠ index from other, ite_false])
    (fun j member current _ ⟨sizes, kept⟩ step same => by
      obtain ⟨-, old, read, _, located, owner, updated, view⟩ := updateEffectiveBalance_ok step
      rw [id] at same
      subst same
      rw [kept, owned, Option.some.injEq] at owner
      subst owner
      simp only [view, ite_true, located, H, Option.map_some, updated])
    ⟨SameSizes.refl state, rfl⟩ computed
  rw [changed index (List.mem_range.mpr inside) rfl, found]
  exact ⟨effectiveBalance, by simp only [H, Option.map_some, scalar], scalar⟩

/-- After the update, each validator keeps every field except its effective balance. -/
theorem processEffectiveBalanceUpdates_effectiveBalance
    -- The update of the effective balances takes `state` to `after`.
    (computed : processEffectiveBalanceUpdates state = .ok after)
    {index : Nat}
    -- The position `index` holds `validator` in the registry of `state`.
    {validator : Validator} (found : state.validators.data[index]? = some validator)
    -- The position holds `balance` in the balances of `state`.
    {balance : Gwei} (owned : state.balances.data[index]? = some balance) :
    -- The position holds the validator with a new effective balance, all else kept.
    ∃ effectiveBalance : Gwei,
      after.validators.data[index]? = some { validator with effectiveBalance } ∧
        -- The new effective balance is the old one, or the two bounds below hold.
        (effectiveBalance = validator.effectiveBalance ∨
          -- It is at most the balance.
          effectiveBalance ≤ balance ∧
            -- It is at most the largest effective balance of the fork, read from the credentials.
            effectiveBalance ≤ maxEffectiveBalanceAtFork preset fork validator) := by
  obtain ⟨effectiveBalance, updated, computed⟩ :=
    processEffectiveBalanceUpdates_effectiveBalance_eq computed found owned
  exact ⟨effectiveBalance, updated, updatedEffectiveBalance_eq_or_le computed⟩

/-! ## The update reads only the registry and the balances -/

/-- The update of one effective balance reads the registry and the balances.

It writes only the registry.

So it runs the same on any state that carries the same registry and balances. -/
theorem updateEffectiveBalance_transplant {index : Nat} (other : BeaconState preset fork)
    (computed : updateEffectiveBalance state index = .ok after) :
    updateEffectiveBalance
        { other with validators := state.validators, balances := state.balances } index =
      .ok { other with validators := after.validators, balances := after.balances } := by
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at computed ⊢
  obtain ⟨validator, found, balance, read, effectiveBalance, updated, set⟩ := computed
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  refine ⟨validator, getValidatorAt_eq_ok_iff.mpr (getValidatorAt_eq_ok_iff.mp found), balance,
    getBalanceAt_eq_ok_iff.mpr (getBalanceAt_eq_ok_iff.mp read), effectiveBalance, updated, ?_⟩
  simp only [BeaconState.setValidatorAt, inside, ↓reduceDIte, BeaconState.putValidator]

private theorem foldlM_updateEffectiveBalance_transplant (other : BeaconState preset fork) :
    ∀ {indices : List Nat} {state after : BeaconState preset fork},
      indices.foldlM updateEffectiveBalance state = .ok after →
      indices.foldlM updateEffectiveBalance
          { other with validators := state.validators, balances := state.balances } =
        .ok { other with validators := after.validators, balances := after.balances } := by
  intro indices
  induction indices with
  | nil =>
    intro state after computed
    cases computed
    rfl
  | cons index rest ih =>
    intro state after computed
    rw [List.foldlM_cons] at computed ⊢
    obtain ⟨middle, step, folded⟩ := bind_ok_iff.mp computed
    rw [updateEffectiveBalance_transplant other step]
    exact ih folded

/-- The update of the effective balances runs alike on states with equal registries and balances.

On the second state it changes only the registry, to the registry of the first result. -/
theorem processEffectiveBalanceUpdates_congr {other : BeaconState preset fork}
    (validators : other.validators = state.validators) (balances : other.balances = state.balances)
    (computed : processEffectiveBalanceUpdates state = .ok after) :
    processEffectiveBalanceUpdates other = .ok { other with validators := after.validators } := by
  have same : other =
      { other with validators := state.validators, balances := state.balances } := by
    rw [← validators, ← balances]
  have kept : { other with validators := after.validators } =
      { other with validators := after.validators, balances := after.balances } := by
    rw [processEffectiveBalanceUpdates_balances computed, ← balances]
  unfold processEffectiveBalanceUpdates at computed ⊢
  rw [kept, same]
  exact foldlM_updateEffectiveBalance_transplant other computed

end EthLib.Consensus
