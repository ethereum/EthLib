module

public import EthLib.Consensus.Proofs.Containers.Misc
public import EthLib.Consensus.Proofs.Transition.EpochRewards
public import EthLib.Consensus.Proposers
public import EthLib.Consensus.Transition.EpochParticipation
public import EthLib.Consensus.Transition.EpochUpdates
import Batteries.Data.UInt

/-!
# Proofs: the other steps of the epoch transition

An updated effective balance is the old one, or the balance rounded down to an increment and capped.

Each other step changes one part of the state:

- The slashings change only the balances, by the penalty of each validator when it is due.
- The update of the effective balances changes only the registry.
- The slashings reset clears the slashed balance of the next epoch.
- The RANDAO reset copies the mix of the current epoch to the next.
- The reset of the deposit votes changes only those votes.
- From Altair, the update of the inactivity scores changes only those scores.
- Before Altair, the rotation moves the pending attestations of the current epoch to the previous.
- At the start of a span, a successful update adds a historical root, or from Capella a summary.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork} {state after : BeaconState preset fork}

/-! ## Effective balances

The effective balances are aligned when each is a whole number of increments.
-/

/-- The downward band of hysteresis, in Gwei: a quarter of an increment on mainnet.

The Phase 0 beacon chain specification sets the quotient 4 and multiplier 1, §Presets, Misc. -/
abbrev Preset.downwardBand (preset : Preset) : Nat :=
  (preset.EFFECTIVE_BALANCE_INCREMENT / preset.HYSTERESIS_QUOTIENT).toNat *
    preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat

/-- The upward band of hysteresis, in Gwei: five quarters of an increment on mainnet.

The Phase 0 beacon chain specification sets the quotient 4 and multiplier 5, §Presets, Misc. -/
abbrev Preset.upwardBand (preset : Preset) : Nat :=
  (preset.EFFECTIVE_BALANCE_INCREMENT / preset.HYSTERESIS_QUOTIENT).toNat *
    preset.HYSTERESIS_UPWARD_MULTIPLIER.toNat

/-- A successful update either keeps the old value inside the band, or leaves the band. -/
theorem updatedEffectiveBalance_split {largest balance effectiveBalance result : Gwei}
    -- The update from `balance`, the cap `largest` and the old value gives `result`.
    (computed : updatedEffectiveBalance preset largest balance effectiveBalance = .ok result) :
    -- Inside the band, the result is the old value.
    (result = effectiveBalance ∧
      -- The balance is at most the old value plus the upward band.
      balance.toNat ≤ effectiveBalance.toNat + preset.upwardBand ∧
      -- The old value is at most the balance plus the downward band.
      effectiveBalance.toNat ≤ balance.toNat + preset.downwardBand) ∨
    -- Outside the band, the result is the balance rounded down to an increment, at most `largest`.
    (result = min (balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT) largest ∧
      -- The balance is more than the downward band below the old value.
      (balance.toNat + preset.downwardBand < effectiveBalance.toNat ∨
        -- Or the balance is more than the upward band above the old value.
        effectiveBalance.toNat + preset.upwardBand < balance.toNat)) := by
  simp only [updatedEffectiveBalance, leavesBand, liftAccessor, liftArith, Except.mapError, bind,
    Except.bind, pure, Except.pure] at computed
  rcases hq : divChecked preset.EFFECTIVE_BALANCE_INCREMENT preset.HYSTERESIS_QUOTIENT with
    _ | hysteresis
  · simp [hq] at computed
  -- A quotient that is not zero gives the step that the bands read.
  obtain rfl : hysteresis = preset.EFFECTIVE_BALANCE_INCREMENT / preset.HYSTERESIS_QUOTIENT :=
    UInt64.toNat_inj.mp (by rw [(divChecked_ok_iff.mp hq).2, UInt64.toNat_div])
  simp only [hq] at computed
  rcases hd : mulChecked (preset.EFFECTIVE_BALANCE_INCREMENT / preset.HYSTERESIS_QUOTIENT)
    preset.HYSTERESIS_DOWNWARD_MULTIPLIER with _ | down
  · simp [hd] at computed
  rcases hu : mulChecked (preset.EFFECTIVE_BALANCE_INCREMENT / preset.HYSTERESIS_QUOTIENT)
    preset.HYSTERESIS_UPWARD_MULTIPLIER with _ | up
  · simp [hd, hu] at computed
  have downNat := (mulChecked_ok_iff.mp hd).2
  have upNat := (mulChecked_ok_iff.mp hu).2
  simp [hd, hu] at computed
  have dBand : down.toNat = preset.downwardBand := downNat
  have uBand : up.toNat = preset.upwardBand := upNat
  rcases hs : addChecked balance down with _ | sum
  · simp [hs] at computed
  have sumNat := (addChecked_ok_iff.mp hs).2
  simp only [hs] at computed
  by_cases lt : sum < effectiveBalance
  · rcases rounded : roundToIncrement preset balance with _ | value
    · simp [lt, rounded] at computed
    obtain ⟨-, rfl⟩ := roundToIncrement_ok_iff.mp rounded
    simp only [lt, rounded, ↓reduceIte] at computed
    have := UInt64.lt_iff_toNat_lt.mp lt
    exact .inr ⟨(Except.ok.inj computed).symm, .inl (by omega)⟩
  · simp [lt] at computed
    rcases hs2 : addChecked effectiveBalance up with _ | sum2
    · simp [hs2] at computed
    have sum2Nat := (addChecked_ok_iff.mp hs2).2
    simp only [hs2] at computed
    have := Nat.not_lt.mp (fun h => lt (UInt64.lt_iff_toNat_lt.mpr h))
    by_cases lt2 : sum2 < balance
    · rcases rounded : roundToIncrement preset balance with _ | value
      · simp [lt2, rounded] at computed
      obtain ⟨-, rfl⟩ := roundToIncrement_ok_iff.mp rounded
      simp only [lt2, rounded, decide_true, ↓reduceIte] at computed
      have := UInt64.lt_iff_toNat_lt.mp lt2
      exact .inr ⟨(Except.ok.inj computed).symm, .inr (by omega)⟩
    · simp [lt2] at computed
      have := Nat.not_lt.mp (fun h => lt2 (UInt64.lt_iff_toNat_lt.mpr h))
      exact .inl ⟨computed.symm, by omega, by omega⟩

/-- An updated effective balance is the old one, or the balance rounded down and capped. -/
theorem updatedEffectiveBalance_cases {largest balance effectiveBalance result : Gwei}
    (computed : updatedEffectiveBalance preset largest balance effectiveBalance = .ok result) :
    result = effectiveBalance ∨
      result = min (balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT) largest :=
  (updatedEffectiveBalance_split computed).imp And.left And.left

/-- The balance rounded down to an increment is that balance less the remainder. -/
theorem toNat_rounded {balance : Gwei} :
    (balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT).toNat =
      balance.toNat - balance.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
  Base.Uint64.toNat_sub_mod _ _

/-- Two largest values give the same update when the balance is at most both. -/
theorem updatedEffectiveBalance_of_le {first second balance effectiveBalance : Gwei}
    (belowFirst : balance ≤ first) (belowSecond : balance ≤ second) :
    updatedEffectiveBalance preset first balance effectiveBalance =
      updatedEffectiveBalance preset second balance effectiveBalance := by
  -- The balance rounded down to an increment is at most the balance, so neither value caps it.
  have floor {largest : Gwei} (below : balance ≤ largest) :
      min (balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT) largest =
        balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT := by
    have low : balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT ≤ largest := by
      refine UInt64.le_trans (UInt64.le_iff_toNat_le.mpr ?_) below
      rw [toNat_rounded]
      exact Nat.sub_le _ _
    rw [UInt64.min_def, ite_eq_left low]
  rcases rounded : roundToIncrement preset balance with _ | value
  -- An increment of zero fails before either cap.
  · simp only [updatedEffectiveBalance, rounded, liftArith, liftAccessor, Except.mapError,
      error_bind]
  · obtain ⟨-, rfl⟩ := roundToIncrement_ok_iff.mp rounded
    simp only [updatedEffectiveBalance, rounded, liftArith, liftAccessor, Except.mapError, ok_bind,
      floor belowFirst, floor belowSecond]

/-- The rounded balance capped at the largest is either the rounded balance or the largest. -/
private theorem toNat_min_rounded {balance largest : Gwei} :
    (min (balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT) largest).toNat =
      min (balance.toNat - balance.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
        largest.toNat := by
  rw [UInt64.min_def, ← toNat_rounded (preset := preset)]
  split
  · rename_i h
    rw [Nat.min_eq_left (UInt64.le_iff_toNat_le.mp h)]
  · rename_i h
    rw [Nat.min_eq_right (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp h)))]

/-- An updated effective balance is the old one, or at most both the balance and the largest. -/
theorem updatedEffectiveBalance_eq_or_le {largest balance effectiveBalance result : Gwei}
    (computed : updatedEffectiveBalance preset largest balance effectiveBalance = .ok result) :
    result = effectiveBalance ∨ result ≤ balance ∧ result ≤ largest := by
  rcases updatedEffectiveBalance_cases computed with rfl | rfl
  · exact .inl rfl
  · right
    rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, toNat_min_rounded (preset := preset)]
    exact ⟨Nat.le_trans (Nat.min_le_left _ _) (Nat.sub_le _ _), Nat.min_le_right _ _⟩

/-- An updated effective balance is at most the largest when the old one is. -/
theorem updatedEffectiveBalance_le_largest {largest balance effectiveBalance result : Gwei}
    (old : effectiveBalance ≤ largest)
    (computed : updatedEffectiveBalance preset largest balance effectiveBalance = .ok result) :
    result ≤ largest := by
  rcases updatedEffectiveBalance_eq_or_le computed with rfl | ⟨_, capped⟩
  · exact old
  · exact capped

/-- An updated effective balance is at most the greater of the old one and the balance.

A kept old effective balance can exceed the balance, so the bound needs both values. -/
theorem updatedEffectiveBalance_le_max {largest balance effectiveBalance result : Gwei}
    (computed : updatedEffectiveBalance preset largest balance effectiveBalance = .ok result) :
    result.toNat ≤ max effectiveBalance.toNat balance.toNat := by
  rcases updatedEffectiveBalance_eq_or_le computed with rfl | ⟨below, _⟩
  · exact Nat.le_max_left _ _
  · exact Nat.le_trans (UInt64.le_iff_toNat_le.mp below) (Nat.le_max_right _ _)

/-- The increment of a preset is positive and at most its upward band, as the hysteresis needs. -/
abbrev Preset.IncrementWithinUpwardBand (preset : Preset) : Prop :=
  0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat ∧
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.upwardBand

/-- An updated effective balance is at most the balance plus the downward band. -/
theorem updatedEffectiveBalance_le_add {largest balance effectiveBalance result : Gwei}
    (computed : updatedEffectiveBalance preset largest balance effectiveBalance = .ok result) :
    result.toNat ≤ balance.toNat + preset.downwardBand := by
  rcases updatedEffectiveBalance_split computed with ⟨rfl, _, below⟩ | ⟨rfl, _⟩
  · exact below
  · rw [toNat_min_rounded (preset := preset)]
    have := Nat.mod_le balance.toNat preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    have := Nat.min_le_left
      (balance.toNat - balance.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat) largest.toNat
    omega

/-- An updated effective balance is at most the old one in two cases.

The balance may be at most the old one plus the upward band.

Or the old one may already be at least the largest. -/
theorem updatedEffectiveBalance_le_of_band {largest balance effectiveBalance result : Gwei}
    (band : balance.toNat ≤ effectiveBalance.toNat + preset.upwardBand ∨
      largest ≤ effectiveBalance)
    (computed : updatedEffectiveBalance preset largest balance effectiveBalance = .ok result) :
    result ≤ effectiveBalance := by
  rcases updatedEffectiveBalance_split computed with ⟨rfl, _⟩ | ⟨rfl, out⟩
  · exact UInt64.le_refl _
  · rw [UInt64.le_iff_toNat_le, toNat_min_rounded (preset := preset)]
    have := Nat.mod_le balance.toNat preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    have := Nat.min_le_left
      (balance.toNat - balance.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat) largest.toNat
    have := Nat.min_le_right
      (balance.toNat - balance.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat) largest.toNat
    rcases band with band | big
    · omega
    · have := UInt64.le_iff_toNat_le.mp big
      omega

/-- After an update, the balance is at most the new effective balance plus the upward band.

Otherwise the new effective balance is at least the largest.

The increment must be positive and at most the upward band. -/
theorem updatedEffectiveBalance_band {largest balance effectiveBalance result : Gwei}
    (bands : preset.IncrementWithinUpwardBand)
    (computed : updatedEffectiveBalance preset largest balance effectiveBalance = .ok result) :
    balance.toNat ≤ result.toNat + preset.upwardBand ∨ largest ≤ result := by
  obtain ⟨positive, narrow⟩ := bands
  rcases updatedEffectiveBalance_split computed with ⟨rfl, inside, _⟩ | ⟨rfl, _⟩
  · exact .inl inside
  · rw [UInt64.le_iff_toNat_le, toNat_min_rounded (preset := preset)]
    have := Nat.mod_lt balance.toNat positive
    have := Nat.min_le_left
      (balance.toNat - balance.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat) largest.toNat
    rcases Nat.le_total largest.toNat
      (balance.toNat - balance.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat) with le | le
    · right
      have := Nat.min_eq_right le
      omega
    · left
      have := Nat.min_eq_left le
      omega

/-- With a zero increment and a positive hysteresis quotient, the update keeps the value or fails.

It fails with a division by zero exactly when the balance differs from the effective balance. -/
private theorem updatedEffectiveBalance_of_increment_eq_zero
    (zero : preset.EFFECTIVE_BALANCE_INCREMENT = 0) (quotient : preset.HYSTERESIS_QUOTIENT ≠ 0)
    {largest balance effectiveBalance : Gwei} :
    updatedEffectiveBalance preset largest balance effectiveBalance =
      if balance = effectiveBalance then .ok effectiveBalance
      else .error (.accessor (.arith .divisionByZero)) := by
  -- The hysteresis step is zero over a positive quotient, so both bands are zero.
  have step : divChecked preset.EFFECTIVE_BALANCE_INCREMENT preset.HYSTERESIS_QUOTIENT = .ok 0 :=
    divChecked_ok_iff.mpr ⟨quotient, by simp [zero]⟩
  have band (multiplier : Gwei) : mulChecked 0 multiplier = .ok 0 :=
    mulChecked_ok_iff.mpr ⟨by simp, by simp⟩
  have sum (amount : Gwei) : addChecked amount 0 = .ok amount :=
    addChecked_ok_iff.mpr ⟨by simpa using amount.toNat_lt, by simp⟩
  -- Rounding a balance down to an increment of zero is a division by zero.
  have rounded : roundToIncrement preset balance = .error .divisionByZero :=
    roundToIncrement_error_iff.mpr ⟨rfl, zero⟩
  simp only [updatedEffectiveBalance, leavesBand, step, band, sum, rounded, liftArith, liftAccessor,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  -- With bands of zero, a balance leaves them exactly when it is not the effective balance.
  rcases Nat.lt_trichotomy balance.toNat effectiveBalance.toNat with lt | eq | gt
  · have lt := UInt64.lt_iff_toNat_lt.mpr lt
    simp only [lt, ↓reduceIte, UInt64.ne_of_lt lt]
  · obtain rfl := UInt64.toNat_inj.mp eq
    simp
  · have gt := UInt64.lt_iff_toNat_lt.mpr gt
    simp only [UInt64.not_lt.mpr (UInt64.le_of_lt gt), gt, ↓reduceIte, decide_true,
      (UInt64.ne_of_lt gt).symm]

/-- The update of an effective balance divides by zero exactly on a zero divisor that it uses.

A zero hysteresis quotient gives that error at once.

A zero increment makes both bands zero, so each balance other than the effective one gives it. -/
theorem updatedEffectiveBalance_eq_divisionByZero_iff {largest balance effectiveBalance : Gwei} :
    updatedEffectiveBalance preset largest balance effectiveBalance =
        .error (.accessor (.arith .divisionByZero)) ↔
      -- The hysteresis step divides the increment by the quotient.
      preset.HYSTERESIS_QUOTIENT = 0 ∨
        -- The rounding of a balance that leaves the band then takes a remainder by the increment.
        (preset.EFFECTIVE_BALANCE_INCREMENT = 0 ∧ balance ≠ effectiveBalance) := by
  by_cases quotient : preset.HYSTERESIS_QUOTIENT = 0
  · simp [quotient, updatedEffectiveBalance, divChecked, liftArith, liftAccessor, Except.mapError,
      bind, Except.bind]
  by_cases zero : preset.EFFECTIVE_BALANCE_INCREMENT = 0
  · rw [updatedEffectiveBalance_of_increment_eq_zero zero quotient]
    by_cases same : balance = effectiveBalance <;> simp [same, quotient, zero]
  -- With both divisors positive, the update fails only with an overflow of a band or of a sum.
  have rounded := (roundToIncrement_ok_iff (amount := balance)).mpr ⟨zero, rfl⟩
  simp only [quotient, zero, false_and, or_self, iff_false]
  rw [updatedEffectiveBalance, divChecked_ok_iff.mpr ⟨quotient, UInt64.toNat_div _ _⟩]
  simp only [leavesBand, liftArith, liftAccessor, Except.mapError, bind, Except.bind, pure,
    Except.pure]
  cases down : mulChecked (preset.EFFECTIVE_BALANCE_INCREMENT / preset.HYSTERESIS_QUOTIENT)
      preset.HYSTERESIS_DOWNWARD_MULTIPLIER with
  | error fault => rw [(mulChecked_error_iff.mp down).1]; simp
  | ok downward =>
    cases up : mulChecked (preset.EFFECTIVE_BALANCE_INCREMENT / preset.HYSTERESIS_QUOTIENT)
        preset.HYSTERESIS_UPWARD_MULTIPLIER with
    | error fault => rw [(mulChecked_error_iff.mp up).1]; simp
    | ok upward =>
      simp only
      cases low : addChecked balance downward with
      | error fault => rw [(addChecked_error_iff.mp low).1]; simp
      | ok lowered =>
        simp only
        by_cases below : lowered < effectiveBalance
        · simp [below, rounded]
        · simp only [below, ↓reduceIte]
          cases high : addChecked effectiveBalance upward with
          | error fault => rw [(addChecked_error_iff.mp high).1]; simp
          | ok raised => by_cases above : raised < balance <;> simp [above, rounded]

/-- The increment of the mainnet preset is positive and at most its upward band. -/
theorem Preset.incrementWithinUpwardBand_mainnet : Preset.mainnet.IncrementWithinUpwardBand := by
  decide

/-- The increment of the minimal preset is positive and at most its upward band. -/
theorem Preset.incrementWithinUpwardBand_minimal : Preset.minimal.IncrementWithinUpwardBand := by
  decide

/-- An updated effective balance is aligned when the old one and the largest are. -/
theorem updatedEffectiveBalance_aligned {largest balance effectiveBalance result : Gwei}
    (maxAligned : largest % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (old : effectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (computed : updatedEffectiveBalance preset largest balance effectiveBalance = .ok result) :
    result % preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  rcases updatedEffectiveBalance_cases computed with rfl | rfl
  · exact old
  · exact min_sub_mod_mod_self _ maxAligned

/-- An aligned validator written at a plain position keeps the effective balances aligned. -/
theorem effectiveBalancesAligned_setValidatorAt {index : Nat} {validator : Validator}
    (holds : EffectiveBalancesAligned state)
    (good : validator.effectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (set : state.setValidatorAt index validator = .ok after) :
    EffectiveBalancesAligned after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  intro other member
  simp only [BeaconState.putValidator, RootedForkList.data_set] at member
  rcases Array.mem_or_eq_of_mem_set (w := inside) member with old | rfl
  · exact holds other old
  · exact good

/-- Replacing a validator by an aligned one keeps the effective balances aligned. -/
theorem effectiveBalancesAligned_setValidator {index : ValidatorIndex} {validator : Validator}
    (holds : EffectiveBalancesAligned state)
    (good : validator.effectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (set : state.setValidator index validator = .ok after) :
    EffectiveBalancesAligned after :=
  effectiveBalancesAligned_setValidatorAt holds good (by rwa [← setValidator_eq_setValidatorAt])

/-- The update of one effective balance keeps them aligned.

The largest effective balances of the preset must be whole numbers of increments. -/
theorem updateEffectiveBalance_aligned {index : Nat}
    (maxAligned : MaxEffectiveBalancesAligned preset)
    (holds : EffectiveBalancesAligned state)
    (computed : updateEffectiveBalance state index = .ok after) :
    EffectiveBalancesAligned after := by
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, found, _, _, effectiveBalance, updated, set⟩ := computed
  refine effectiveBalancesAligned_setValidatorAt holds ?_ set
  apply updatedEffectiveBalance_aligned (maxEffectiveBalanceAtFork_aligned maxAligned validator)
    _ updated
  exact holds _ (mem_of_getValidatorAt found)

/-- The update of the effective balances keeps them aligned.

The largest effective balances of the preset must be whole numbers of increments. -/
theorem processEffectiveBalanceUpdates_aligned
    (maxAligned : MaxEffectiveBalancesAligned preset)
    (holds : EffectiveBalancesAligned state)
    (computed : processEffectiveBalanceUpdates state = .ok after) :
    EffectiveBalancesAligned after := by
  unfold processEffectiveBalanceUpdates at computed
  exact foldlM_ok_invariant EffectiveBalancesAligned
    (fun _ _ _ before step => updateEffectiveBalance_aligned maxAligned before step) holds
    computed

/-- The update of one effective balance keeps the sizes. -/
theorem sameSizes_updateEffectiveBalance {index : Nat}
    (computed : updateEffectiveBalance state index = .ok after) : SameSizes state after := by
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, _, _, _, _, _, set⟩ := computed
  exact sameSizes_setValidatorAt set

theorem sameSizes_processEffectiveBalanceUpdates
    (computed : processEffectiveBalanceUpdates state = .ok after) : SameSizes state after := by
  unfold processEffectiveBalanceUpdates at computed
  exact foldlM_ok_rel SameSizes SameSizes.refl SameSizes.trans
    (fun _ _ _ step => sameSizes_updateEffectiveBalance step) computed

/-- A property holds after the pass when it holds before and each update of one balance keeps it.

Each update must keep it from every state and at every index, not only at those of the pass. -/
theorem processEffectiveBalanceUpdates_induction (P : BeaconState preset fork → Prop)
    (step : ∀ current index next, P current →
      updateEffectiveBalance current index = .ok next → P next)
    (holds : P state) (computed : processEffectiveBalanceUpdates state = .ok after) : P after := by
  unfold processEffectiveBalanceUpdates at computed
  exact foldlM_ok_invariant P step holds computed

/-- With a zero quotient and a balance for each validator, the update keeps the state or fails.

It keeps the state on an empty registry, and fails with a division by zero on any other. -/
theorem processEffectiveBalanceUpdates_eq_of_hysteresisQuotient_eq_zero
    (zero : preset.HYSTERESIS_QUOTIENT = 0)
    -- The registry and the balances have one entry for each validator.
    (matched : BalancesMatch state) :
    processEffectiveBalanceUpdates state =
      if state.validators.data.size = 0 then .ok state
      else .error (.accessor (.arith .divisionByZero)) := by
  unfold processEffectiveBalanceUpdates
  split
  · rename_i empty
    rw [empty]
    rfl
  · -- The first validator and its balance are read before the division by the quotient.
    rename_i nonempty
    obtain ⟨count, size⟩ := Nat.exists_eq_succ_of_ne_zero nonempty
    have first : 0 < state.validators.data.size := by omega
    have owned : 0 < state.balances.data.size := by
      unfold BalancesMatch at matched
      omega
    rw [size, List.range_succ_eq_map, List.foldlM_cons, updateEffectiveBalance,
      getValidatorAt_eq_ok_iff.mpr (Array.getElem?_eq_getElem first),
      getBalanceAt_eq_ok_iff.mpr (Array.getElem?_eq_getElem owned)]
    simp only [liftAccessor, Except.mapError, bind, Except.bind,
      updatedEffectiveBalance_eq_divisionByZero_iff.mpr (.inl zero)]

/-- With a zero increment and a nonzero hysteresis quotient, one update keeps the state or fails. -/
private theorem updateEffectiveBalance_of_increment_eq_zero
    -- The increment is zero.
    (zero : preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    -- The hysteresis quotient is not zero.
    (quotient : preset.HYSTERESIS_QUOTIENT ≠ 0)
    {index : Nat} {validator : Validator} {balance : Gwei}
    -- The registry holds `validator` at `index`.
    (found : state.validators.data[index]? = some validator)
    -- The balance at `index` is `balance`.
    (owned : state.balances.data[index]? = some balance) :
    -- The update at `index` keeps the state when the balance equals the effective balance.
    updateEffectiveBalance state index =
      if balance = validator.effectiveBalance then .ok state
      -- Otherwise it fails with a division by zero.
      else .error (.accessor (.arith .divisionByZero)) := by
  rw [updateEffectiveBalance, getValidatorAt_eq_ok_iff.mpr found,
    getBalanceAt_eq_ok_iff.mpr owned]
  simp only [liftAccessor, Except.mapError, bind, Except.bind,
    updatedEffectiveBalance_of_increment_eq_zero zero quotient]
  by_cases kept : balance = validator.effectiveBalance
  · -- The validator written back is the one read, so the registry stays.
    simp only [kept, ↓reduceIte]
    obtain ⟨inside, rfl⟩ := Array.getElem?_eq_some_iff.mp found
    have same : state.validators.set index state.validators.data[index] inside =
        state.validators :=
      RootedForkList.ext (by rw [RootedForkList.data_set, Array.set_getElem_self])
    simp only [BeaconState.setValidatorAt, inside, ↓reduceDIte, BeaconState.putValidator, same]
  · simp only [kept, ↓reduceIte]

open Classical in
/-- With a zero increment and a nonzero hysteresis quotient, updates keep the state or fail. -/
private theorem foldlM_updateEffectiveBalance_of_increment_eq_zero
    -- The increment is zero.
    (zero : preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    -- The hysteresis quotient is not zero.
    (quotient : preset.HYSTERESIS_QUOTIENT ≠ 0)
    -- The registry and the balances have one entry for each validator, and `l` lists positions.
    (matched : BalancesMatch state) (l : List Nat)
    -- Every position of `l` is in the registry.
    (inside : ∀ j ∈ l, j < state.validators.data.size) :
    -- The result of the updates at the positions of `l` depends on one test.
    l.foldlM updateEffectiveBalance state =
      -- The test asks for a position of `l` whose validator and balance form `pair`.
      if ∃ j ∈ l, ∃ pair, (state.validators.data.zip state.balances.data)[j]? = some pair ∧
          -- The test also asks that the balance of `pair` differ from its effective balance.
          pair.2 ≠ pair.1.effectiveBalance then
        -- When the test holds, the updates fail with a division by zero.
        .error (.accessor (.arith .divisionByZero))
      -- Otherwise the updates keep the state.
      else .ok state := by
  -- Each update keeps the state or fails, as its validator and balance say.
  refine foldlM_eq_ite_of_step (fun j mem kept => ?_) (fun j mem differs => ?_)
  all_goals
    have lt := inside j mem
    have owned : j < state.balances.data.size := by
      unfold BalancesMatch at matched
      omega
    have entry : (state.validators.data.zip state.balances.data)[j]? =
        some (state.validators.data[j], state.balances.data[j]) :=
      Array.getElem?_zip_eq_some.mpr
        ⟨Array.getElem?_eq_getElem lt, Array.getElem?_eq_getElem owned⟩
    rw [updateEffectiveBalance_of_increment_eq_zero zero quotient
      (Array.getElem?_eq_getElem lt) (Array.getElem?_eq_getElem owned)]
  -- A validator that matches its balance keeps the state.
  · exact ite_eq_left (Classical.not_not.mp fun other => kept ⟨_, entry, other⟩)
  -- Any other fails with a division by zero.
  · obtain ⟨pair, found, other⟩ := differs
    rw [entry, Option.some.injEq] at found
    subst found
    exact ite_eq_right other

/-- With a zero increment and a positive quotient, the whole update keeps the state or fails. -/
theorem processEffectiveBalanceUpdates_eq_of_increment_eq_zero
    -- The increment is zero.
    (zero : preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    -- The hysteresis quotient is not zero.
    (quotient : preset.HYSTERESIS_QUOTIENT ≠ 0)
    -- The registry and the balances have one entry for each validator.
    (matched : BalancesMatch state) :
    -- The result of the update depends on one test.
    processEffectiveBalanceUpdates state =
      -- A pair is a validator of the registry and its balance.
      if ∃ pair ∈ state.validators.data.zip state.balances.data,
          -- The test asks for a pair whose balance differs from its effective balance.
          pair.2 ≠ pair.1.effectiveBalance then
        -- When the test holds, the update fails with a division by zero.
        .error (.accessor (.arith .divisionByZero))
      -- Otherwise the update keeps the state.
      else .ok state := by
  unfold processEffectiveBalanceUpdates
  rw [foldlM_updateEffectiveBalance_of_increment_eq_zero zero quotient matched _
    (fun j mem => List.mem_range.mp mem)]
  -- A pair of the two lists is one at a position of the registry, and conversely.
  by_cases differs : ∃ pair ∈ state.validators.data.zip state.balances.data,
      pair.2 ≠ pair.1.effectiveBalance
  · obtain ⟨pair, mem, other⟩ := differs
    obtain ⟨j, entry⟩ := Array.mem_iff_getElem?.mp mem
    have lt := (Array.getElem?_eq_some_iff.mp (Array.getElem?_zip_eq_some.mp entry).1).1
    rw [ite_eq_left ⟨j, List.mem_range.mpr lt, pair, entry, other⟩,
      ite_eq_left ⟨pair, mem, other⟩]
  · rw [ite_eq_right differs, ite_eq_right]
    rintro ⟨j, -, pair, entry, other⟩
    exact differs ⟨pair, Array.mem_of_getElem? entry, other⟩


/-! ## Identifying surviving effective balances across a balance history -/

private def hysteresisFit (cap balance x : Gwei) : Prop :=
  x.toNat ≤ cap.toNat ∧
    x.toNat % Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 ∧
    min balance.toNat cap.toNat ≤ x.toNat + Preset.mainnet.upwardBand ∧
    x.toNat ≤ min balance.toNat cap.toNat + Preset.mainnet.downwardBand

private def onIncrementGrid (cap x : Gwei) : Prop :=
  x ≤ cap ∧ x % Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT = 0

private theorem hysteresisFit_of_updatedEffectiveBalance {cap balance x u : Gwei}
    (capAligned : cap % Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT = 0)
    (onGrid : onIncrementGrid cap x)
    (ok : updatedEffectiveBalance .mainnet cap balance x = .ok u) :
    hysteresisFit cap balance u := by
  have le := UInt64.le_iff_toNat_le.mp (updatedEffectiveBalance_le_largest onGrid.1 ok)
  have aligned := updatedEffectiveBalance_aligned capAligned onGrid.2 ok
  have modEq := congrArg UInt64.toNat aligned
  rw [UInt64.toNat_mod] at modEq
  have above := updatedEffectiveBalance_band Preset.incrementWithinUpwardBand_mainnet ok
  rw [UInt64.le_iff_toNat_le] at above
  have upVal : Preset.mainnet.upwardBand = 1250000000 := by decide
  have downVal : Preset.mainnet.downwardBand = 250000000 := by decide
  have incVal : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 1000000000 := by decide
  refine ⟨le, modEq, by omega, ?_⟩
  rcases updatedEffectiveBalance_split ok with ⟨rfl, _, kept⟩ | ⟨rfl, _⟩
  · omega
  · have low :
        (min (balance - balance % Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT) cap).toNat ≤
          balance.toNat := by
      have sub :
          (balance - balance % Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT).toNat ≤
            balance.toNat := by
        rw [toNat_rounded]
        exact Nat.sub_le _ _
      rw [UInt64.min_def]
      split
      · exact sub
      · rename_i h
        rw [UInt64.le_iff_toNat_le] at h
        omega
    omega

private theorem onIncrementGrid_of_hysteresisFit {cap balance u : Gwei}
    (fit : hysteresisFit cap balance u) : onIncrementGrid cap u := by
  refine ⟨UInt64.le_iff_toNat_le.mpr fit.1, UInt64.toNat_inj.mp ?_⟩
  rw [UInt64.toNat_mod]
  exact fit.2.1

private def adjacentIncrement (x y : Gwei) : Prop :=
  x.toNat + Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = y.toNat ∨
    y.toNat + Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = x.toNat

private theorem adjacentIncrement_of_hysteresisFit {cap balance x y : Gwei}
    (hx : hysteresisFit cap balance x) (hy : hysteresisFit cap balance y) (ne : x ≠ y) :
    adjacentIncrement x y := by
  obtain ⟨_, mx, lx, rx⟩ := hx
  obtain ⟨_, my, ly, ry⟩ := hy
  have diff : x.toNat ≠ y.toNat := fun h => ne (UInt64.toNat_inj.mp h)
  have upVal : Preset.mainnet.upwardBand = 1250000000 := by decide
  have downVal : Preset.mainnet.downwardBand = 250000000 := by decide
  have incVal : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 1000000000 := by decide
  unfold adjacentIncrement
  simp only [upVal, downVal, incVal] at mx lx rx my ly ry ⊢
  omega

private theorem mod_two_increment_of_adjacent {x y u : Gwei}
    (hxy : adjacentIncrement x y) (huy : adjacentIncrement u y) :
    x.toNat % (2 * Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat) =
      u.toNat % (2 * Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat) := by
  have incVal : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 1000000000 := by decide
  unfold adjacentIncrement at hxy huy
  simp only [incVal] at hxy huy ⊢
  omega

private theorem hysteresisFit_and_residue_of_foldlM {cap prev x y u v : Gwei}
    -- The effective balance cap is a multiple of one increment.
    (capAligned : cap % Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT = 0)
    -- Remaining balances in the history.
    (xs : List Gwei)
    -- Both starting values fit the previous capped hysteresis band.
    (hx : hysteresisFit cap prev x) (hy : hysteresisFit cap prev y)
    -- The first trajectory succeeds and ends at `u`.
    (left : xs.foldlM (fun e b => updatedEffectiveBalance .mainnet cap b e) x = .ok u)
    -- The second trajectory succeeds and ends at `v`.
    (right : xs.foldlM (fun e b => updatedEffectiveBalance .mainnet cap b e) y = .ok v)
    -- The two trajectories end at distinct values.
    (ne : u ≠ v) :
    -- The final value fits the last band and keeps the residue mod two increments.
    hysteresisFit cap (xs.getLast?.getD prev) u ∧
      x.toNat % (2 * Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat) =
        u.toNat % (2 * Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat) := by
  induction xs generalizing x y prev with
  | nil =>
    cases left
    exact ⟨hx, rfl⟩
  | cons b xs ih =>
    have oldNe : x ≠ y := by
      rintro rfl
      rw [left] at right
      exact ne (Except.ok.inj right)
    rw [List.foldlM_cons, bind_ok_iff] at left right
    obtain ⟨p, hp, later⟩ := left
    obtain ⟨q, hq, other⟩ := right
    have nextNe : p ≠ q := by
      rintro rfl
      rw [later] at other
      exact ne (Except.ok.inj other)
    have fp := hysteresisFit_of_updatedEffectiveBalance capAligned
      (onIncrementGrid_of_hysteresisFit hx) hp
    have fq := hysteresisFit_of_updatedEffectiveBalance capAligned
      (onIncrementGrid_of_hysteresisFit hy) hq
    obtain ⟨last, parity⟩ := ih fp fq later other
    refine ⟨?_, Eq.trans ?_ parity⟩
    · cases xs <;> exact last
    · rcases updatedEffectiveBalance_cases hp with eq | reset
      · rw [eq]
      · rcases updatedEffectiveBalance_cases hq with eq | reset'
        · subst q
          exact mod_two_increment_of_adjacent
            (adjacentIncrement_of_hysteresisFit hx hy oldNe)
            (adjacentIncrement_of_hysteresisFit fp fq nextNe)
        · exact False.elim (nextNe (reset.trans reset'.symm))

/-- When two aligned effective balances stay distinct, the final value is fixed by its residue.

It is the unique Gwei in the final capped band with the first updated residue mod two increments.
-/
theorem updatedEffectiveBalance_foldlM_eq_iff {cap first x y u v : Gwei} (xs : List Gwei)
    -- The effective balance cap is a multiple of one increment.
    (capAligned : cap % Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT = 0)
    -- The first initial effective balance is within the cap and aligned to one increment.
    (firstGrid : x ≤ cap ∧ x % Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT = 0)
    -- The second initial effective balance is within the cap and aligned to one increment.
    (secondGrid : y ≤ cap ∧ y % Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT = 0)
    -- Updating the first balance along the nonempty history ends at `u`.
    (left : (first :: xs).foldlM (fun e b => updatedEffectiveBalance .mainnet cap b e) x = .ok u)
    -- Updating the second balance along the same history ends at `v`.
    (right : (first :: xs).foldlM (fun e b => updatedEffectiveBalance .mainnet cap b e) y = .ok v)
    -- The two trajectories have not coalesced by the end of the history.
    (ne : u ≠ v) (z : Gwei) :
    -- `z` equals `u` iff it sits in the final capped hysteresis band with the first residue.
    z = u ↔
      z.toNat ≤ cap.toNat ∧
        min (xs.getLast?.getD first).toNat cap.toNat ≤
          z.toNat + Preset.mainnet.upwardBand ∧
        z.toNat ≤
          min (xs.getLast?.getD first).toNat cap.toNat + Preset.mainnet.downwardBand ∧
        ∃ w, updatedEffectiveBalance .mainnet cap first x = .ok w ∧
          w.toNat % (2 * Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat) =
            z.toNat % (2 * Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat) := by
  rw [List.foldlM_cons, bind_ok_iff] at left right
  obtain ⟨p, hp, later⟩ := left
  obtain ⟨q, hq, other⟩ := right
  have fp := hysteresisFit_of_updatedEffectiveBalance capAligned firstGrid hp
  have fq := hysteresisFit_of_updatedEffectiveBalance capAligned secondGrid hq
  obtain ⟨⟨top, _, low, high⟩, res⟩ :=
    hysteresisFit_and_residue_of_foldlM capAligned xs fp fq later other ne
  have upVal : Preset.mainnet.upwardBand = 1250000000 := by decide
  have downVal : Preset.mainnet.downwardBand = 250000000 := by decide
  have incVal : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 1000000000 := by decide
  constructor
  · rintro rfl
    exact ⟨top, low, high, p, hp, res⟩
  · rintro ⟨_, l, h, t, ht, m⟩
    rw [hp] at ht
    cases ht
    apply UInt64.toNat_inj.mp
    simp only [upVal, downVal, incVal] at low high res l h m
    omega

/-! ## Registry updates and slashings -/

/-- Joining the activation queue changes at most the activation eligibility epoch. -/
theorem queueForActivation_ok {validator queued : Validator}
    -- Joining the activation queue turns `validator` into `queued`.
    (computed : queueForActivation state validator = .ok queued) :
    -- The validator `queued` is `validator` with some activation eligibility epoch `epoch`.
    ∃ epoch, queued = { validator with activationEligibilityEpoch := epoch } ∧
      -- An eligible validator gets the epoch after the current one.
      (isEligibleForActivationQueue preset fork validator = true →
        epoch.toNat = (getCurrentEpoch state).toNat + 1) ∧
      -- Any other validator keeps its own epoch.
      (isEligibleForActivationQueue preset fork validator = false →
        epoch = validator.activationEligibilityEpoch) := by
  unfold queueForActivation at computed
  split at computed
  · rename_i eligible
    simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff, pure, Except.pure,
      Except.ok.injEq] at computed
    obtain ⟨epoch, epochOk, rfl⟩ := computed
    exact ⟨epoch, rfl, fun _ => (addChecked_ok_iff.mp epochOk).2,
      fun ineligible => absurd eligible (by simp [ineligible])⟩
  · rename_i ineligible
    simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact ⟨validator.activationEligibilityEpoch, computed ▸ rfl,
      fun eligible => absurd eligible (by simpa using ineligible), fun _ => rfl⟩

theorem sameSizes_updateRegistryEntry {config : Config} {index : Nat}
    (computed : updateRegistryEntry config state index = .ok after) : SameSizes state after := by
  simp only [updateRegistryEntry, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, _, _, _, _, set, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, exited⟩ := computed
    exact (sameSizes_setValidatorAt set).trans (sameSizes_initiateValidatorExit exited)
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ sameSizes_setValidatorAt set

theorem sameSizes_activateValidator {index : ValidatorIndex}
    (computed : activateValidator state index = .ok after) : SameSizes state after := by
  simp only [activateValidator, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, _, _, _, set⟩ := computed
  exact sameSizes_setValidator set

/-- The activation churn limit is at most the configured maximum and the validator churn limit. -/
theorem getValidatorActivationChurnLimit_le {config : Config} {limit : UInt64}
    (limitOk : getValidatorActivationChurnLimit config state = .ok limit) :
    limit ≤ config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT ∧
      ∃ churn, getValidatorChurnLimit config state = .ok churn ∧ limit ≤ churn := by
  simp only [getValidatorActivationChurnLimit, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at limitOk
  obtain ⟨churn, churnOk, rfl⟩ := limitOk
  exact ⟨Std.min_le_left, churn, churnOk, Std.min_le_right⟩

/-- The activation epoch at an index, or the accessor error outside the registry. -/
def activationEpochAt (state : BeaconState preset fork) (index : ValidatorIndex) :
    Except AccessorError Epoch :=
  (getValidator state index).map (·.activationEpoch)

/-- A write of one validator leaves every other activation epoch unchanged. -/
theorem activationEpochAt_setValidator {index : ValidatorIndex} {validator : Validator}
    (set : state.setValidator index validator = .ok after) (other : ValidatorIndex) :
    activationEpochAt after other =
      if other = index then .ok validator.activationEpoch else activationEpochAt state other := by
  by_cases equal : other = index
  · subst other
    simp [activationEpochAt, getValidator_setValidator_self set, Except.map]
  · simp [activationEpochAt, getValidator_setValidator_of_ne set equal, equal]

/-- A write at a plain position leaves every other activation epoch unchanged. -/
theorem activationEpochAt_setValidatorAt {index : Nat} {validator : Validator}
    (set : state.setValidatorAt index validator = .ok after) (other : ValidatorIndex) :
    activationEpochAt after other =
      if other.toNat = index then .ok validator.activationEpoch
      else activationEpochAt state other := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  by_cases equal : other.toNat = index
  · simp [activationEpochAt, getValidator, BeaconState.putValidator, equal, inside, Except.map]
  · simp [activationEpochAt, getValidator, BeaconState.putValidator, equal, Ne.symm equal,
      Except.map]

/-- In a registry within its limit, a queued index has the far-future activation epoch. -/
theorem activationEpochAt_of_mem_activationQueue (within : state.RegistryWithinLimit)
    {index : ValidatorIndex} (member : index ∈ activationQueue state) :
    activationEpochAt state index = .ok FAR_FUTURE_EPOCH := by
  simp only [activationQueue, List.mem_map] at member
  obtain ⟨⟨eligibility, found⟩, sorted, rfl⟩ := member
  have inEligible := (List.mergeSort_perm _ _).mem_iff.mp sorted
  simp only [List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq,
    List.mem_zipIdx_iff_getElem?, Prod.exists, Prod.mk.injEq] at inEligible
  obtain ⟨validator, i, atI, eligible, -, rfl⟩ := inEligible
  have lt : i < state.validators.data.size := by
    have := (List.getElem?_eq_some_iff.mp atI).1
    simpa using this
  -- The queue holds only validators whose activation epoch is still the far future.
  simp only [isEligibleForActivation, Bool.and_eq_true, beq_iff_eq] at eligible
  simp only [activationEpochAt, getValidator, toNat_toUInt64_of_lt within lt]
  simp only [Array.getElem?_toList] at atI
  simp only [atI]
  exact congrArg Except.ok eligible.2

/-- Starting an exit keeps the slot and all activation epochs, at every fork. -/
theorem initiateValidatorExit_activationEpochs {config : Config} {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after) :
    after.slot = state.slot ∧
      ∀ other, activationEpochAt after other = activationEpochAt state other := by
  obtain ⟨validator, found, ⟨_, rfl⟩ | ⟨_, queued, _, _, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact ⟨rfl, fun _ => rfl⟩
  -- The exit queue changes neither the registry nor the slot, before Electra or from it.
  have same : queued.validators = state.validators ∧ queued.slot = state.slot := by
    unfold exitEpochAndUpdateChurnAtFork at queue
    split at queue
    · -- The result is a pair, so the equation is taken apart by its components.
      obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps queue
      exact ⟨rfl, rfl⟩
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at queue
      obtain ⟨_, _, rfl, _⟩ := queue
      exact ⟨rfl, rfl⟩
  refine ⟨(setValidator_slot set).trans same.2, fun other => ?_⟩
  rw [activationEpochAt_setValidator set]
  split
  · rename_i equal
    subst other
    simp [activationEpochAt, Except.map, getValidator] at found ⊢
    simp [found]
  · simp [activationEpochAt, getValidator, same.1]

/-- The registry step of one validator used before Electra keeps the slot and activation epochs.

This holds for any fork value. -/
theorem updateRegistryEntry_activationEpochs {config : Config} {index : Nat}
    (computed : updateRegistryEntry config state index = .ok after) :
    after.slot = state.slot ∧
      ∀ other, activationEpochAt after other = activationEpochAt state other := by
  simp only [updateRegistryEntry, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, found, queued, joined, middle, set, rest⟩ := computed
  -- Joining the queue changes eligibility, not the activation epoch.
  have kept : queued.activationEpoch = validator.activationEpoch := by
    obtain ⟨_, rfl, -⟩ := queueForActivation_ok joined
    rfl
  have first : ∀ other, activationEpochAt middle other = activationEpochAt state other := by
    intro other
    rw [activationEpochAt_setValidatorAt set]
    split
    · rename_i equal
      simp [activationEpochAt, getValidator, equal, getValidatorAt_eq_ok_iff.mp found,
        kept, Except.map]
    · rfl
  have markedSlot : middle.slot = state.slot := by
    obtain ⟨_, rfl⟩ := setValidatorAt_ok set
    rfl
  split at rest
  · simp only [bind_ok_iff, liftAccessor_ok] at rest
    obtain ⟨_, _, exited⟩ := rest
    obtain ⟨slot, epochs⟩ := initiateValidatorExit_activationEpochs exited
    exact ⟨slot.trans markedSlot, fun other => (epochs other).trans (first other)⟩
  · simp only [pure, Except.pure, Except.ok.injEq] at rest
    subst after
    exact ⟨markedSlot, first⟩

/-- Activating one validator writes the computed epoch, and keeps the slot and the other epochs. -/
theorem activateValidator_activationEpochs {index : ValidatorIndex}
    (computed : activateValidator state index = .ok after) :
    ∃ epoch, computeActivationExitEpoch preset (getCurrentEpoch state) = .ok epoch ∧
      after.slot = state.slot ∧
      ∀ other, activationEpochAt after other =
        if other = index then .ok epoch else activationEpochAt state other := by
  simp only [activateValidator, bind_ok_iff, liftAccessor_ok, liftArith,
    mapError_ok_iff] at computed
  obtain ⟨_, _, epoch, calculated, set⟩ := computed
  exact ⟨epoch, calculated, setValidator_slot set, activationEpochAt_setValidator set⟩

/-- A successful activation pass writes the computed epoch at its selected indices.

With no selected index the computation need not succeed, since the pass never calls it. -/
theorem foldlM_activateValidator_activationEpochs {indices : List ValidatorIndex}
    (computed : indices.foldlM activateValidator state = .ok after) :
    after.slot = state.slot ∧
      (∀ other, other ∉ indices → activationEpochAt after other = activationEpochAt state other) ∧
      (∀ other, other ∈ indices → ∃ epoch,
        computeActivationExitEpoch preset (getCurrentEpoch state) = .ok epoch ∧
          activationEpochAt after other = .ok epoch) := by
  induction indices generalizing state with
  | nil =>
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst after
    exact ⟨rfl, fun _ _ => rfl, by simp⟩
  | cons index indices ih =>
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, step, rest⟩ := computed
    obtain ⟨epoch, calculated, slot, epochs⟩ := activateValidator_activationEpochs step
    obtain ⟨lastSlot, unchanged, selected⟩ := ih rest
    have current : getCurrentEpoch middle = getCurrentEpoch state := by
      simp [getCurrentEpoch, slot]
    refine ⟨lastSlot.trans slot, ?_, ?_⟩
    · intro other outside
      have ne : other ≠ index := fun equal => outside (by simp [equal])
      rw [unchanged other (fun member => outside (by simp [member])), epochs other,
        ite_eq_right ne]
    · intro other member
      -- A later write wins, and the unchanged slot makes its computed epoch the same.
      by_cases tail : other ∈ indices
      · obtain ⟨value, valueOk, written⟩ := selected other tail
        exact ⟨value, current ▸ valueOk, written⟩
      · have equal : other = index := (List.mem_cons.mp member).resolve_right tail
        subst other
        exact ⟨epoch, calculated, by rw [unchanged index tail, epochs index, ite_eq_left rfl]⟩

/-- Before Electra, the registry updates are a pass over the validators, then activations.

From Deneb the limit of activations is capped, as [EIP-7514] specifies.

[EIP-7514]: https://eips.ethereum.org/EIPS/eip-7514#specification
-/
theorem processRegistryUpdates_ok_of_lt_electra {config : Config}
    -- The fork is before Electra.
    (before : fork < .pectra)
    -- The registry updates take `state` to `after`.
    (computed : processRegistryUpdates config state = .ok after) :
    -- Some state `updated` and some limit `limit` witness the updates.
    ∃ (updated : BeaconState preset fork) (limit : UInt64),
      -- The pass over the validators takes `state` to `updated`.
      (List.range state.validators.data.size).foldlM (updateRegistryEntry config) state =
        .ok updated ∧
      -- The limit of activations, read from `updated`, is `limit`, capped from Deneb.
      (if .dencun ≤ fork then getValidatorActivationChurnLimit config updated
        else getValidatorChurnLimit config updated) = .ok limit ∧
      -- The activations of the first `limit` of the queue of `updated` give `after`.
      ((activationQueue updated).take limit.toNat).foldlM activateValidator updated =
        .ok after := by
  have notElectra : ¬Fork.pectra ≤ fork := Nat.not_le_of_lt before
  simp only [processRegistryUpdates, notElectra, ↓reduceIte, bind_ok_iff, liftAccessor_ok]
    at computed
  obtain ⟨updated, first, limit, limitOk, last⟩ := computed
  exact ⟨updated, limit, first, limitOk, last⟩

/-- Before Electra, the registry writes activation epochs only in a bounded queue prefix. -/
theorem processRegistryUpdates_activationEpochs {config : Config}
    -- The fork is before Electra.
    (before : fork < .pectra)
    -- The registry updates take `state` to `after`.
    (computed : processRegistryUpdates config state = .ok after) :
    -- Some state `updated` and some limits `churn` and `limit` witness the updates.
    ∃ (updated : BeaconState preset fork) (churn limit : UInt64),
      -- The pass over the validators takes `state` to `updated`.
      (List.range state.validators.data.size).foldlM (updateRegistryEntry config) state =
        .ok updated ∧
      -- The validator churn limit, read from `updated` after the first pass, is `churn`.
      getValidatorChurnLimit config updated = .ok churn ∧
      -- From Deneb, https://eips.ethereum.org/EIPS/eip-7514#specification caps the limit `limit`.
      (if .dencun ≤ fork then getValidatorActivationChurnLimit config updated
        -- Before Deneb, the limit `limit` is the validator churn limit, read from `updated`.
        else getValidatorChurnLimit config updated) = .ok limit ∧
      -- The selection is the first `limit` of the queue, sorted by eligibility epoch, then index.
      let selected := (activationQueue updated).take limit.toNat
      -- At most `limit` validators are selected.
      selected.length ≤ limit.toNat ∧
      -- The limit is at most the churn limit.
      limit ≤ churn ∧
      -- From Deneb the limit is at most `MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT`.
      (.dencun ≤ fork → limit ≤ config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT) ∧
      -- A validator index outside the selection keeps its activation epoch.
      (∀ index, index ∉ selected →
        activationEpochAt after index = activationEpochAt state index) ∧
      -- Each selected validator gets one activation epoch `epoch`.
      (∀ index, index ∈ selected → ∃ epoch,
        -- That epoch is computed from the current epoch, only when some validator is selected.
        computeActivationExitEpoch preset (getCurrentEpoch state) = .ok epoch ∧
          -- The activation epoch of the selected validator in `after` is `epoch`.
          activationEpochAt after index = .ok epoch) ∧
      -- Each selected validator had the far-future activation epoch, 2^64 - 1, before the step.
      --
      -- The Phase 0 beacon chain specification sets that epoch, §Constants, Misc.
      (∀ index, index ∈ selected → activationEpochAt state index = .ok FAR_FUTURE_EPOCH) := by
  obtain ⟨updated, limit, first, limitOk, last⟩ :=
    processRegistryUpdates_ok_of_lt_electra before computed
  -- The activation limit reads the validator churn limit, so that limit succeeds too.
  obtain ⟨churn, churnOk, below⟩ : ∃ churn, getValidatorChurnLimit config updated = .ok churn ∧
      limit ≤ churn := by
    split at limitOk
    · exact (getValidatorActivationChurnLimit_le limitOk).2
    · exact ⟨limit, limitOk, UInt64.le_refl _⟩
  -- The first pass leaves every input activation epoch and the current epoch unchanged.
  have kept := foldlM_ok_rel (fun a b : BeaconState preset fork => b.slot = a.slot ∧
      ∀ i, activationEpochAt b i = activationEpochAt a i) (fun _ => ⟨rfl, fun _ => rfl⟩)
    (fun one two => ⟨two.1.trans one.1, fun i => (two.2 i).trans (one.2 i)⟩)
    (fun _ _ _ ok => updateRegistryEntry_activationEpochs ok) first
  obtain ⟨_, unchanged, written⟩ := foldlM_activateValidator_activationEpochs last
  refine ⟨updated, churn, limit, first, churnOk, limitOk, List.length_take_le .., ?_, ?_, ?_, ?_,
    ?_⟩
  · exact below
  · intro deneb
    simp only [deneb, ↓reduceIte] at limitOk
    exact (getValidatorActivationChurnLimit_le limitOk).1
  · intro index outside
    exact (unchanged index outside).trans (kept.2 index)
  · intro index member
    obtain ⟨epoch, calculated, value⟩ := written index member
    refine ⟨epoch, ?_, value⟩
    simpa only [getCurrentEpoch, kept.1] using calculated
  · intro index member
    rw [← kept.2 index]
    exact activationEpochAt_of_mem_activationQueue
      (updated.validators.size_le (Nat.lt_trans before (by decide))) (List.mem_of_mem_take member)

/-- Before Electra, the limit of activations bounds each list of distinct changed indices. -/
theorem processRegistryUpdates_changedActivationCount {config : Config}
    -- The fork is before Electra.
    (before : fork < .pectra)
    -- The registry updates take `state` to `after`.
    (computed : processRegistryUpdates config state = .ok after) :
    -- Some state `updated` and some limit `limit` witness the updates.
    ∃ (updated : BeaconState preset fork) (limit : UInt64),
      -- The pass over the validators takes `state` to `updated`.
      (List.range state.validators.data.size).foldlM (updateRegistryEntry config) state =
        .ok updated ∧
      -- The limit of activations, read from `updated`, is `limit`, capped from Deneb.
      (if .dencun ≤ fork then getValidatorActivationChurnLimit config updated
        else getValidatorChurnLimit config updated) = .ok limit ∧
      -- Take a list `changed` of distinct validator indices.
      ∀ changed : List ValidatorIndex, changed.Nodup →
        -- Each index of `changed` has another activation epoch after the updates.
        (∀ index ∈ changed, activationEpochAt after index ≠ activationEpochAt state index) →
        -- The list is at most `limit` long.
        changed.length ≤ limit.toNat := by
  obtain ⟨updated, _, limit, first, _, limitOk, bounded, _, _, unchanged, _, _⟩ :=
    processRegistryUpdates_activationEpochs before computed
  refine ⟨updated, limit, first, limitOk, fun changed distinct differ => ?_⟩
  -- An index outside the prefix keeps its activation epoch, so each changed index is in it.
  refine Nat.le_trans (distinct.length_le_of_subset fun index member => ?_) bounded
  exact Classical.byContradiction fun outside => differ index member (unchanged index outside)

/-- Before Electra, unless the computed epoch is the far future, exactly the prefix changes. -/
theorem processRegistryUpdates_changedActivationEpochs_exact {config : Config}
    -- The fork is before Electra.
    (before : fork < .pectra)
    -- The registry updates take `state` to `after`.
    (computed : processRegistryUpdates config state = .ok after) :
    -- Some state `updated` and some limit `limit` witness the updates.
    ∃ (updated : BeaconState preset fork) (limit : UInt64),
      -- The pass over the validators takes `state` to `updated`.
      (List.range state.validators.data.size).foldlM (updateRegistryEntry config) state =
        .ok updated ∧
      -- The limit of activations, read from `updated`, is `limit`, capped from Deneb.
      (if .dencun ≤ fork then getValidatorActivationChurnLimit config updated
        else getValidatorChurnLimit config updated) = .ok limit ∧
      -- The selected indices are the first `limit` of the queue of `updated`.
      let selected := (activationQueue updated).take limit.toNat
      -- The activation epoch computed from the epoch of `state` is `epoch`.
      ∀ epoch, computeActivationExitEpoch preset (getCurrentEpoch state) = .ok epoch →
        -- That epoch is not the far future.
        epoch ≠ FAR_FUTURE_EPOCH →
        -- An index has another activation epoch after the updates exactly when it is selected.
        ∀ index, activationEpochAt after index ≠ activationEpochAt state index ↔
          index ∈ selected := by
  obtain ⟨updated, _, limit, first, _, limitOk, _, _, _, unchanged, written, unactivated⟩ :=
    processRegistryUpdates_activationEpochs before computed
  refine ⟨updated, limit, first, limitOk, ?_⟩
  dsimp only
  intro epoch calculated finite index
  constructor
  · intro changed
    by_cases member : index ∈ (activationQueue updated).take limit.toNat
    · exact member
    · exact False.elim (changed (unchanged index member))
  · intro member
    obtain ⟨value, valueOk, atIndex⟩ := written index member
    have equal : value = epoch := Except.ok.inj (valueOk.symm.trans calculated)
    rw [atIndex, equal, unactivated index member]
    exact fun same => finite (Except.ok.inj same)

/-- From Electra: the update of one registry entry takes one of four paths.

Each path carries the checks that failed before it. -/
theorem updateRegistryEntryElectra_steps {config : Config} {activationEpoch : Epoch}
    {index : Nat}
    -- The update of the entry at `index` takes `state` to `after`.
    (computed : updateRegistryEntryElectra config activationEpoch state index = .ok after) :
    -- The entry at `index` reads `validator`.
    ∃ validator, getValidatorAt state index = .ok validator ∧
      -- Either it is eligible for the activation queue, and joins it at the next epoch.
      ((isEligibleForActivationQueue preset fork validator = true ∧
          ∃ epoch, addChecked (getCurrentEpoch state) 1 = .ok epoch ∧
            state.setValidatorAt index { validator with activationEligibilityEpoch := epoch } =
              .ok after) ∨
        -- Or it is active with an effective balance at most `EJECTION_BALANCE`, and starts to exit.
        (¬ isEligibleForActivationQueue preset fork validator = true ∧
          (isActiveValidator validator (getCurrentEpoch state) &&
            validator.effectiveBalance ≤ config.EJECTION_BALANCE) = true ∧
          ∃ validatorIndex, ofNatChecked index = .ok validatorIndex ∧
            initiateValidatorExit config state validatorIndex = .ok after) ∨
        -- Or it is eligible for activation, and is activated at `activationEpoch`.
        (¬ isEligibleForActivationQueue preset fork validator = true ∧
          ¬ (isActiveValidator validator (getCurrentEpoch state) &&
            validator.effectiveBalance ≤ config.EJECTION_BALANCE) = true ∧
          isEligibleForActivation state validator = true ∧
          state.setValidatorAt index { validator with activationEpoch } = .ok after) ∨
        -- Or the state stays.
        (¬ isEligibleForActivationQueue preset fork validator = true ∧
          ¬ (isActiveValidator validator (getCurrentEpoch state) &&
            validator.effectiveBalance ≤ config.EJECTION_BALANCE) = true ∧
          ¬ isEligibleForActivation state validator = true ∧ after = state)) := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, found, computed⟩ := computed
  refine ⟨validator, found, ?_⟩
  split at computed
  · rename_i queue
    simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨epoch, summed, set⟩ := computed
    exact .inl ⟨queue, epoch, mapError_ok_iff.mp summed, set⟩
  rename_i queue
  split at computed
  · rename_i eject
    simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨validatorIndex, converted, exited⟩ := computed
    exact .inr (.inl ⟨queue, eject, validatorIndex, mapError_ok_iff.mp converted, exited⟩)
  rename_i eject
  split at computed
  · exact .inr (.inr (.inl ⟨queue, eject, ‹_›, liftAccessor_ok.mp computed⟩))
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact .inr (.inr (.inr ⟨queue, eject, ‹_›, computed.symm⟩))

theorem sameSizes_updateRegistryEntryElectra {config : Config} {activationEpoch : Epoch}
    {index : Nat}
    (computed : updateRegistryEntryElectra config activationEpoch state index = .ok after) :
    SameSizes state after := by
  obtain ⟨_, -, ⟨-, _, -, set⟩ | ⟨-, -, _, -, exited⟩ | ⟨-, -, -, set⟩ | ⟨-, -, -, rfl⟩⟩ :=
    updateRegistryEntryElectra_steps computed
  · exact sameSizes_setValidatorAt set
  · exact sameSizes_initiateValidatorExit exited
  · exact sameSizes_setValidatorAt set
  · exact SameSizes.refl _

/-- From Electra, the registry updates are a pass over the validators.

The pass activates at the first epoch an activation may take, as [EIP-7251] specifies.

[EIP-7251]: https://eips.ethereum.org/EIPS/eip-7251#consensus-layer-1
-/
theorem processRegistryUpdates_ok_of_electra {config : Config} (electra : .pectra ≤ fork)
    (computed : processRegistryUpdates config state = .ok after) :
    ∃ activationEpoch,
      computeActivationExitEpoch preset (getCurrentEpoch state) = .ok activationEpoch ∧
      (List.range state.validators.data.size).foldlM
        (updateRegistryEntryElectra config activationEpoch) state = .ok after := by
  simp only [processRegistryUpdates, electra, ↓reduceIte, bind_ok_iff, liftAccessor_ok,
    liftArith, mapError_ok_iff] at computed
  exact computed

/-- From Electra, the registry updates keep each property that every update of one entry keeps.

The step must keep it for every index, at the first epoch an activation may take. -/
theorem processRegistryUpdates_invariant_of_electra {config : Config} (electra : .pectra ≤ fork)
    (P : BeaconState preset fork → Prop)
    (step : ∀ activationEpoch,
      computeActivationExitEpoch preset (getCurrentEpoch state) = .ok activationEpoch →
      ∀ current index next, P current →
        updateRegistryEntryElectra config activationEpoch current index = .ok next → P next)
    (holds : P state) (computed : processRegistryUpdates config state = .ok after) : P after := by
  obtain ⟨activationEpoch, epochOk, folded⟩ := processRegistryUpdates_ok_of_electra electra computed
  exact foldlM_ok_invariant P (step activationEpoch epochOk) holds folded

/-- The registry updates keep the sizes. -/
theorem sameSizes_processRegistryUpdates {config : Config}
    (computed : processRegistryUpdates config state = .ok after) : SameSizes state after := by
  by_cases electra : .pectra ≤ fork
  · exact processRegistryUpdates_invariant_of_electra electra (SameSizes state)
      (fun _ _ _ _ _ sizes step => sizes.trans (sameSizes_updateRegistryEntryElectra step))
      (SameSizes.refl state) computed
  obtain ⟨updated, _, updatedOk, _, activated⟩ :=
    processRegistryUpdates_ok_of_lt_electra (Nat.lt_of_not_le electra) computed
  have first := foldlM_ok_rel SameSizes SameSizes.refl SameSizes.trans
    (fun _ _ _ step => sameSizes_updateRegistryEntry step) updatedOk
  exact foldlM_ok_invariant (SameSizes state)
    (fun _ _ _ sizes step => sizes.trans (sameSizes_activateValidator step)) first activated

/-- Before Electra, a penalty step keeps any reflexive relation that a balance decrease keeps. -/
theorem applySlashingPenalty_rel
    -- The binder `R` is a relation between two states.
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation `R` is reflexive.
    (refl : ∀ s, R s s)
    -- Each successful decrease of a balance keeps the relation.
    (decrease : ∀ {s t : BeaconState preset fork} {position : ValidatorIndex} {delta : Gwei},
      decreaseBalance s position delta = .ok t → R s t)
    {total adjusted : Gwei} {index : Nat}
    -- The penalty step at position `index` takes `state` to `after`.
    (computed : applySlashingPenalty state total adjusted index = .ok after) :
    -- The relation holds from `state` to `after`.
    R state after := by
  simp only [applySlashingPenalty, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, _, computed⟩ := computed
  -- The step lowers one balance, or it returns the state unchanged.
  split at computed
  · obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
    split at computed
    -- The penalty is due, so the step lowers the balance of the validator.
    · simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨_, _, _, _, _, _, lowered⟩ := computed
      exact decrease lowered
    -- The validator is slashed, but its penalty is not due in this epoch.
    · cases computed
      exact refl _
  -- The validator is not slashed.
  · cases computed
    exact refl _

/-- From Electra, a penalty step keeps any reflexive relation that a balance decrease keeps. -/
theorem applySlashingPenaltyElectra_rel
    -- The binder `R` is a relation between two states.
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation `R` is reflexive.
    (refl : ∀ s, R s s)
    -- Each successful decrease of a balance keeps the relation.
    (decrease : ∀ {s t : BeaconState preset fork} {position : ValidatorIndex} {delta : Gwei},
      decreaseBalance s position delta = .ok t → R s t)
    {perIncrement : Gwei} {index : Nat}
    -- The penalty step at position `index` takes `state` to `after`.
    (computed : applySlashingPenaltyElectra state perIncrement index = .ok after) :
    -- The relation holds from `state` to `after`.
    R state after := by
  simp only [applySlashingPenaltyElectra, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, _, computed⟩ := computed
  -- The step lowers one balance, or it returns the state unchanged.
  split at computed
  · obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
    split at computed
    -- The penalty is due, so the step lowers the balance of the validator.
    · simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨_, _, _, _, lowered⟩ := computed
      exact decrease lowered
    -- The validator is slashed, but its penalty is not due in this epoch.
    · cases computed
      exact refl _
  -- The validator is not slashed.
  · cases computed
    exact refl _

/-- The slashings keep any reflexive and transitive relation that a balance decrease keeps. -/
theorem processSlashings_rel
    -- The binder `R` is a relation between two states.
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation `R` is reflexive.
    (refl : ∀ s, R s s)
    -- The relation `R` is transitive.
    (trans : ∀ {s t u}, R s t → R t u → R s u)
    -- Each successful decrease of a balance keeps the relation.
    (decrease : ∀ {s t : BeaconState preset fork} {position : ValidatorIndex} {delta : Gwei},
      decreaseBalance s position delta = .ok t → R s t)
    -- The slashings take `state` to `after`.
    (computed : processSlashings state = .ok after) :
    -- The relation holds from `state` to `after`.
    R state after := by
  unfold processSlashings at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨_, _, _, _, _, _, computed⟩ := computed
  split at computed
  -- From Electra, each step charges the penalty per increment.
  · obtain ⟨_, _, applied⟩ := bind_ok_iff.mp computed
    exact foldlM_ok_rel R refl trans
      (fun _ _ _ step => applySlashingPenaltyElectra_rel R refl decrease step) applied
  -- Before Electra, each step charges the share of the adjusted slashed balance.
  · exact foldlM_ok_rel R refl trans
      (fun _ _ _ step => applySlashingPenalty_rel R refl decrease step) computed

theorem sameSizes_applySlashingPenalty {total adjusted : Gwei} {index : Nat}
    (computed : applySlashingPenalty state total adjusted index = .ok after) :
    SameSizes state after :=
  applySlashingPenalty_rel SameSizes SameSizes.refl sameSizes_decreaseBalance computed

theorem sameSizes_applySlashingPenaltyElectra {perIncrement : Gwei} {index : Nat}
    (computed : applySlashingPenaltyElectra state perIncrement index = .ok after) :
    SameSizes state after :=
  applySlashingPenaltyElectra_rel SameSizes SameSizes.refl sameSizes_decreaseBalance computed

/-- The slashings keep the sizes. -/
theorem sameSizes_processSlashings (computed : processSlashings state = .ok after) :
    SameSizes state after :=
  processSlashings_rel SameSizes SameSizes.refl SameSizes.trans sameSizes_decreaseBalance computed

/-! ## Balances after the slashings -/

/-- Whether the slashing penalty of a validator is due at an epoch.

It is due for a slashed validator halfway through its time before it may withdraw. -/
def SlashingPenaltyDue (preset : Preset) (epoch : Epoch) (validator : Validator) : Prop :=
  validator.slashed ∧ epoch + preset.EPOCHS_PER_SLASHINGS_VECTOR / 2 = validator.withdrawableEpoch

instance (preset : Preset) (epoch : Epoch) (validator : Validator) :
    Decidable (SlashingPenaltyDue preset epoch validator) := by
  unfold SlashingPenaltyDue
  infer_instance

/-- A step that either lowers one balance by a due penalty, or keeps the state when none is due. -/
private theorem slashingStep_balances {last next : BeaconState preset fork} {j : Nat}
    -- The position `j` is below `2^64`.
    (small : j < 2 ^ 64) {validator : Validator} {penalty : Gwei}
    -- The registry of `last` holds `validator` at `j`.
    (found : getValidatorAt last j = .ok validator)
    -- Either the penalty of `validator` is due.
    (cases : (SlashingPenaltyDue preset (getCurrentEpoch last) validator ∧
        -- In that case, decreasing the balance at `j` by `penalty` gives `next`.
        decreaseBalance last j.toUInt64 penalty = .ok next) ∨
      -- Or the penalty is not due.
      (¬ SlashingPenaltyDue preset (getCurrentEpoch last) validator ∧
        -- In that case, `next` is `last`.
        next = last)) :
    -- The registry stays.
    next.validators = last.validators ∧
      -- The slot stays.
      next.slot = last.slot ∧
      -- The registry holds `validator` at `j`.
      (last.validators.data[j]? = some validator ∧
        -- The balance at `j` loses the penalty if it is due, stopping at zero.
        next.balances.data[j]? = last.balances.data[j]?.map fun balance =>
          if SlashingPenaltyDue preset (getCurrentEpoch last) validator then
            saturatingSub balance penalty
          else balance) ∧
      -- The other balances stay.
      ∀ k, k ≠ j → next.balances.data[k]? = last.balances.data[k]? := by
  have same : j.toUInt64.toNat = j := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
  have registered : last.validators.data[j]? = some validator := getValidatorAt_eq_ok_iff.mp found
  rcases cases with ⟨due, lowered⟩ | ⟨notDue, kept⟩
  · obtain ⟨inside, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
    have inside' : j < last.balances.data.size := same ▸ inside
    refine ⟨rfl, rfl, ⟨registered, ?_⟩, fun k ne => ?_⟩
    · simp [BeaconState.putBalance, same, inside', due]
    · simp [BeaconState.putBalance, same, Ne.symm ne]
  · rw [kept]
    refine ⟨rfl, rfl, ⟨registered, ?_⟩, fun _ _ => rfl⟩
    cases last.balances.data[j]? <;> simp [notDue]

/-- The due test of a step is the test of a due penalty, once the validator is slashed. -/
private theorem slashingPenaltyDue_iff {state : BeaconState preset fork} {validator : Validator}
    {due : Epoch} (slashed : validator.slashed = true)
    (computed : liftAccessor (liftArith (addChecked (getCurrentEpoch state)
      (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2))) = .ok due) :
    SlashingPenaltyDue preset (getCurrentEpoch state) validator ↔
      due = validator.withdrawableEpoch := by
  rw [liftAccessor_ok, liftArith, mapError_ok_iff] at computed
  have sum := Except.ok.inj ((addChecked_of_lt (addChecked_ok_iff.mp computed).1).symm.trans
    computed)
  simp [SlashingPenaltyDue, slashed, sum]

/-- A successful penalty step used before Electra finds the validator at its position. -/
private theorem applySlashingPenalty_cases {total adjusted : Gwei}
    {last next : BeaconState preset fork} {j : Nat}
    -- The penalty step used before Electra at position `j` takes `last` to `next`.
    (computed : applySlashingPenalty last total adjusted j = .ok next) :
    -- The validator at position `j` of `last` is `validator`.
    ∃ validator, getValidatorAt last j = .ok validator ∧
      -- In the first case the penalty is due, and both checked products are below `2^64`.
      ((SlashingPenaltyDue preset (getCurrentEpoch last) validator ∧
          -- The first is the effective balance in increments times the adjusted slashed balance.
          validator.effectiveBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
            adjusted.toNat < 2 ^ 64 ∧
          -- The second divides it by the given active balance, then multiplies by the increment.
          validator.effectiveBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
            adjusted.toNat / total.toNat * preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 64 ∧
          -- The step then lowers the balance at a position below `2^64` by that penalty.
          (j < 2 ^ 64 → decreaseBalance last j.toUInt64
            (validator.effectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT * adjusted / total *
              preset.EFFECTIVE_BALANCE_INCREMENT) = .ok next)) ∨
        -- In the other case the penalty is not due, and the step keeps the state.
        (¬ SlashingPenaltyDue preset (getCurrentEpoch last) validator ∧ next = last)) := by
  simp only [applySlashingPenalty, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, found, computed⟩ := computed
  refine ⟨validator, found, ?_⟩
  split at computed
  · rename_i slashed
    simp only [bind_ok_iff] at computed
    obtain ⟨due, dueOk, computed⟩ := computed
    have dueIff := slashingPenaltyDue_iff slashed dueOk
    split at computed
    · rename_i isDue
      simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at computed
      obtain ⟨numerator, ⟨quotient, divided, product⟩, penalty, ⟨share, shared, scaled⟩,
        validatorIndex, converted, lowered⟩ := computed
      -- Both checked quotients succeed, so each is the quotient of the 64-bit values.
      obtain rfl : quotient = validator.effectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT :=
        UInt64.toNat_inj.mp (by rw [(divChecked_ok_iff.mp divided).2, UInt64.toNat_div])
      obtain rfl : share = numerator / total :=
        UInt64.toNat_inj.mp (by rw [(divChecked_ok_iff.mp shared).2, UInt64.toNat_div])
      obtain ⟨fits, value⟩ := mulChecked_ok_iff.mp product
      have scaledFits := (mulChecked_ok_iff.mp scaled).1
      rw [UInt64.toNat_div] at fits value
      rw [UInt64.toNat_div, value] at scaledFits
      have product := Except.ok.inj
        ((mulChecked_of_lt (mulChecked_ok_iff.mp product).1).symm.trans product)
      have scaled := Except.ok.inj
        ((mulChecked_of_lt (mulChecked_ok_iff.mp scaled).1).symm.trans scaled)
      subst product scaled
      refine .inl ⟨dueIff.mpr isDue, fits, scaledFits, fun small => ?_⟩
      rwa [Except.ok.inj (converted.symm.trans (ofNatChecked_of_lt small))] at lowered
    · rename_i notDue
      simp only [pure, Except.pure, Except.ok.injEq] at computed
      exact .inr ⟨fun due => notDue (dueIff.mp due), computed.symm⟩
  · rename_i notSlashed
    simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact .inr ⟨fun due => notSlashed due.1, computed.symm⟩

/-- A successful penalty step used from Electra finds the validator at its position. -/
private theorem applySlashingPenaltyElectra_cases {perIncrement : Gwei}
    {last next : BeaconState preset fork} {j : Nat}
    -- The penalty step used from Electra at position `j` takes `last` to `next`.
    (computed : applySlashingPenaltyElectra last perIncrement j = .ok next) :
    -- The validator at position `j` of `last` is `validator`.
    ∃ validator, getValidatorAt last j = .ok validator ∧
      -- In the first case the penalty is due.
      ((SlashingPenaltyDue preset (getCurrentEpoch last) validator ∧
          -- The penalty per increment times the effective balance in increments fits 64 bits.
          perIncrement.toNat *
            (validator.effectiveBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) <
              2 ^ 64 ∧
          -- The step then lowers the balance at a position below `2^64` by that product.
          (j < 2 ^ 64 → decreaseBalance last j.toUInt64
            (perIncrement * (validator.effectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT)) =
              .ok next)) ∨
        -- In the other case the penalty is not due, and the step keeps the state.
        (¬ SlashingPenaltyDue preset (getCurrentEpoch last) validator ∧ next = last)) := by
  simp only [applySlashingPenaltyElectra, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, found, computed⟩ := computed
  refine ⟨validator, found, ?_⟩
  split at computed
  · rename_i slashed
    simp only [bind_ok_iff] at computed
    obtain ⟨due, dueOk, computed⟩ := computed
    have dueIff := slashingPenaltyDue_iff slashed dueOk
    split at computed
    · rename_i isDue
      simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at computed
      obtain ⟨penalty, ⟨quotient, divided, product⟩, validatorIndex, converted, lowered⟩ :=
        computed
      -- The checked quotient succeeds, so it is the quotient of the 64-bit values.
      obtain rfl : quotient = validator.effectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT :=
        UInt64.toNat_inj.mp (by rw [(divChecked_ok_iff.mp divided).2, UInt64.toNat_div])
      have fits := (mulChecked_ok_iff.mp product).1
      rw [UInt64.toNat_div] at fits
      have product := Except.ok.inj
        ((mulChecked_of_lt (mulChecked_ok_iff.mp product).1).symm.trans product)
      subst product
      refine .inl ⟨dueIff.mpr isDue, fits, fun small => ?_⟩
      rwa [Except.ok.inj (converted.symm.trans (ofNatChecked_of_lt small))] at lowered
    · rename_i notDue
      simp only [pure, Except.pure, Except.ok.injEq] at computed
      exact .inr ⟨fun due => notDue (dueIff.mp due), computed.symm⟩
  · rename_i notSlashed
    simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact .inr ⟨fun due => notSlashed due.1, computed.symm⟩

/-- For the penalty step used before Electra, a successful due penalty has both products fit. -/
theorem applySlashingPenalty_no_overflow {total adjusted : Gwei} {j : Nat}
    -- The registry holds `validator` at `j`.
    {validator : Validator} (found : getValidatorAt state j = .ok validator)
    -- The slashing penalty of `validator` is due.
    (due : SlashingPenaltyDue preset (getCurrentEpoch state) validator)
    -- The penalty step at `j`, with the active balance `total` and `adjusted`, gives `after`.
    (computed : applySlashingPenalty state total adjusted j = .ok after) :
    -- The effective balance in increments, times `adjusted`, is below `2^64`.
    validator.effectiveBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        adjusted.toNat < 2 ^ 64 ∧
      -- That product over `total`, times the increment, is below `2^64`.
      (validator.effectiveBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        adjusted.toNat / total.toNat) * preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 64 := by
  obtain ⟨other, foundOther, cases⟩ := applySlashingPenalty_cases computed
  obtain rfl : other = validator := Except.ok.inj (foundOther.symm.trans found)
  rcases cases with ⟨_, fits, scaledFits, _⟩ | ⟨notDue, _⟩
  · exact ⟨fits, scaledFits⟩
  · exact absurd due notDue

/-- For the penalty step used from Electra, a successful due penalty has its product fit.

The given penalty per increment, times the effective balance in increments, is below `2^64`. -/
theorem applySlashingPenaltyElectra_no_overflow {perIncrement : Gwei} {j : Nat}
    {validator : Validator} (found : getValidatorAt state j = .ok validator)
    (due : SlashingPenaltyDue preset (getCurrentEpoch state) validator)
    (computed : applySlashingPenaltyElectra state perIncrement j = .ok after) :
    perIncrement.toNat *
      (validator.effectiveBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) < 2 ^ 64 := by
  obtain ⟨other, foundOther, cases⟩ := applySlashingPenaltyElectra_cases computed
  obtain rfl : other = validator := Except.ok.inj (foundOther.symm.trans found)
  rcases cases with ⟨_, fits, _⟩ | ⟨notDue, _⟩
  · exact fits
  · exact absurd due notDue

/-- The due epoch of a penalty step, when its sum is below `2^64`. -/
private theorem dueEpoch_ok
    (halfway : (getCurrentEpoch state).toNat +
      (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat < 2 ^ 64) :
    liftAccessor (liftArith (addChecked (getCurrentEpoch state)
      (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2))) =
      .ok (getCurrentEpoch state + preset.EPOCHS_PER_SLASHINGS_VECTOR / 2) := by
  rw [addChecked_of_lt halfway]
  rfl

/-- Index conversion and balance reduction cannot return the division-by-zero error. -/
private theorem lowered_ne_divisionByZero (j : Nat) (penalty : Gwei) :
    (do
      let validatorIndex ← liftAccessor (liftArith (ofNatChecked j))
      liftAccessor (decreaseBalance state validatorIndex penalty)) ≠
      (.error (.accessor (.arith .divisionByZero)) :
        Except TransitionError (BeaconState preset fork)) := by
  intro failed
  -- The index converts below `2^64`, and overflows from there on.
  by_cases small : j < 2 ^ 64
  · rw [ofNatChecked_of_lt small] at failed
    simp only [liftArith, liftAccessor, Except.mapError, bind, Except.bind] at failed
    -- The reduction succeeds at an index of the balances, and is out of range past them.
    by_cases inside : j.toUInt64.toNat < state.balances.data.size
    · rw [decreaseBalance_eq_ok_iff.mpr ⟨inside, rfl⟩] at failed
      cases failed
    · rw [decreaseBalance_eq_error_of_le _ (Nat.le_of_not_lt inside)] at failed
      cases failed
  · rw [(ofNatChecked_error_iff (fault := .overflow)).mpr ⟨rfl, Nat.le_of_not_lt small⟩] at failed
    cases failed

/-- A due penalty step used before Electra divides by zero exactly on a zero divisor it reaches. -/
theorem applySlashingPenalty_eq_divisionByZero_iff_of_due {total adjusted : Gwei} {j : Nat}
    -- The validator lookup at position `j` succeeds with `validator`.
    {validator : Validator} (found : getValidatorAt state j = .ok validator)
    -- The current epoch plus half the length of the slashings vector is below `2^64`.
    (halfway : (getCurrentEpoch state).toNat +
      (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat < 2 ^ 64)
    -- The slashing penalty of `validator` is due at the current epoch.
    (due : SlashingPenaltyDue preset (getCurrentEpoch state) validator) :
    -- The step divides by zero exactly when one of the two cases below holds.
    applySlashingPenalty state total adjusted j = .error (.accessor (.arith .divisionByZero)) ↔
      -- The increment is zero, and the step first divides the effective balance by it.
      preset.EFFECTIVE_BALANCE_INCREMENT = 0 ∨
        -- Or the given active balance is zero, and the step divides the numerator by it.
        (total = 0 ∧
          -- The numerator, the effective balance in increments times `adjusted`, fits 64 bits.
          validator.effectiveBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
            adjusted.toNat < 2 ^ 64) := by
  unfold applySlashingPenalty
  rw [liftAccessor_ok.mpr found]
  simp only [bind, Except.bind, due.1, ↓reduceIte, dueEpoch_ok halfway, due.2]
  -- A zero increment fails at the first quotient.
  by_cases zero : preset.EFFECTIVE_BALANCE_INCREMENT = 0
  · simp [zero, divChecked, liftArith, liftAccessor, Except.mapError]
  rw [divChecked_ok_iff.mpr ⟨zero, UInt64.toNat_div _ _⟩]
  simp only [zero, false_or]
  -- A numerator that does not fit fails with an overflow, before the second quotient.
  by_cases fits : validator.effectiveBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
      adjusted.toNat < 2 ^ 64
  · rw [mulChecked_of_lt (by rw [UInt64.toNat_div]; exact fits)]
    simp only [fits, and_true, liftArith, liftAccessor, Except.mapError]
    -- A zero active balance then fails at the second quotient.
    by_cases totalZero : total = 0
    · simp [totalZero, divChecked]
    rw [divChecked_ok_iff.mpr ⟨totalZero, UInt64.toNat_div _ _⟩]
    simp only [totalZero, iff_false]
    -- Past both quotients, the step fails only with an overflow or an index out of range.
    cases scaled : mulChecked (validator.effectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT *
        adjusted / total) preset.EFFECTIVE_BALANCE_INCREMENT with
    | error fault =>
      rw [(mulChecked_error_iff.mp scaled).1]
      simp
    | ok penalty =>
      simpa [liftArith, liftAccessor, Except.mapError, bind, Except.bind] using
        lowered_ne_divisionByZero (state := state) j penalty
  · rw [(mulChecked_error_iff (fault := .overflow)).mpr
      ⟨rfl, by rw [UInt64.toNat_div]; exact Nat.le_of_not_lt fits⟩]
    simp only [fits, and_false]
    simp [liftArith, liftAccessor, Except.mapError]

/-- A due penalty step used from Electra divides by zero exactly when the increment is zero. -/
theorem applySlashingPenaltyElectra_eq_divisionByZero_iff_of_due {perIncrement : Gwei} {j : Nat}
    -- The registry holds `validator` at `j`.
    {validator : Validator} (found : getValidatorAt state j = .ok validator)
    -- The current epoch plus half the length of the slashings vector is below `2^64`.
    (halfway : (getCurrentEpoch state).toNat +
      (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat < 2 ^ 64)
    -- The slashing penalty of `validator` is due.
    (due : SlashingPenaltyDue preset (getCurrentEpoch state) validator) :
    -- The penalty step at `j` fails with a division by zero.
    applySlashingPenaltyElectra state perIncrement j =
        .error (.accessor (.arith .divisionByZero)) ↔
      -- That happens exactly when the increment is zero.
      preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  unfold applySlashingPenaltyElectra
  rw [liftAccessor_ok.mpr found]
  simp only [bind, Except.bind, due.1, ↓reduceIte, dueEpoch_ok halfway, due.2]
  -- A zero increment fails at the quotient.
  by_cases zero : preset.EFFECTIVE_BALANCE_INCREMENT = 0
  · simp [zero, divChecked, liftArith, liftAccessor, Except.mapError]
  rw [divChecked_ok_iff.mpr ⟨zero, UInt64.toNat_div _ _⟩]
  simp only [zero, iff_false, liftArith, liftAccessor, Except.mapError]
  -- Past the quotient, the step fails only with an overflow or an index out of range.
  cases product : mulChecked perIncrement
      (validator.effectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT) with
  | error fault =>
    rw [(mulChecked_error_iff.mp product).1]
    simp
  | ok penalty =>
    simpa [liftArith, liftAccessor, Except.mapError, bind, Except.bind] using
      lowered_ne_divisionByZero (state := state) j penalty

/-- The penalty step used before Electra lowers the balance of one validator when it is due. -/
theorem applySlashingPenalty_balances {total adjusted : Gwei} {last next : BeaconState preset fork}
    -- The position `j` is below `2^64`.
    {j : Nat} (small : j < 2 ^ 64)
    -- The penalty step used before Electra at position `j` takes `last` to `next`.
    (computed : applySlashingPenalty last total adjusted j = .ok next) :
    -- The registry and the slot stay.
    next.validators = last.validators ∧ next.slot = last.slot ∧
      -- The validator at that position exists.
      (∃ validator, last.validators.data[j]? = some validator ∧
        -- Its balance loses the penalty if it is due, stopping at zero.
        next.balances.data[j]? = last.balances.data[j]?.map fun balance =>
          if SlashingPenaltyDue preset (getCurrentEpoch last) validator then
            -- The penalty is its effective balance in increments, times `adjusted`.
            saturatingSub balance (validator.effectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT *
              -- That product is divided by `total`, then counted back in increments.
              adjusted / total * preset.EFFECTIVE_BALANCE_INCREMENT)
          else balance) ∧
      -- The other balances stay.
      ∀ k, k ≠ j → next.balances.data[k]? = last.balances.data[k]? := by
  obtain ⟨validator, found, cases⟩ := applySlashingPenalty_cases computed
  obtain ⟨kept, slot, ⟨registered, entry⟩, others⟩ := slashingStep_balances small found
    (cases.imp (fun ⟨due, _, _, lowered⟩ => ⟨due, lowered small⟩) id)
  exact ⟨kept, slot, ⟨validator, registered, entry⟩, others⟩

/-- The penalty step used from Electra lowers the balance of one validator when it is due. -/
theorem applySlashingPenaltyElectra_balances {perIncrement : Gwei}
    -- The position `j` is below `2^64`.
    {last next : BeaconState preset fork} {j : Nat} (small : j < 2 ^ 64)
    -- The penalty step used from Electra at position `j` takes `last` to `next`.
    (computed : applySlashingPenaltyElectra last perIncrement j = .ok next) :
    -- The registry and the slot stay.
    next.validators = last.validators ∧ next.slot = last.slot ∧
      -- The validator at that position exists.
      (∃ validator, last.validators.data[j]? = some validator ∧
        -- Its balance loses the penalty if it is due, stopping at zero.
        next.balances.data[j]? = last.balances.data[j]?.map fun balance =>
          if SlashingPenaltyDue preset (getCurrentEpoch last) validator then
            saturatingSub balance
              -- The penalty is `perIncrement` times its effective balance in increments.
              (perIncrement * (validator.effectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT))
          else balance) ∧
      -- The other balances stay.
      ∀ k, k ≠ j → next.balances.data[k]? = last.balances.data[k]? := by
  obtain ⟨validator, found, cases⟩ := applySlashingPenaltyElectra_cases computed
  obtain ⟨kept, slot, ⟨registered, entry⟩, others⟩ := slashingStep_balances small found
    (cases.imp (fun ⟨due, _, lowered⟩ => ⟨due, lowered small⟩) id)
  exact ⟨kept, slot, ⟨validator, registered, entry⟩, others⟩

/-- The penalty step used before Electra lowers one balance by its penalty in natural numbers. -/
theorem applySlashingPenalty_balances_toNat {total adjusted : Gwei}
    -- The position `j` is below `2^64`.
    {last next : BeaconState preset fork} {j : Nat} (small : j < 2 ^ 64)
    -- The penalty step used before Electra at position `j` takes `last` to `next`.
    (computed : applySlashingPenalty last total adjusted j = .ok next) :
    -- The registry and the slot stay.
    next.validators = last.validators ∧ next.slot = last.slot ∧
      -- The validator at that position exists.
      (∃ validator, last.validators.data[j]? = some validator ∧
        -- Its balance loses the penalty if it is due, stopping at zero.
        next.balances.data[j]?.map UInt64.toNat = last.balances.data[j]?.map fun balance =>
          balance.toNat - if SlashingPenaltyDue preset (getCurrentEpoch last) validator then
            -- The penalty is its effective balance in increments, times `adjusted`.
            validator.effectiveBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
              -- That product is divided by `total`, then multiplied by the increment.
              adjusted.toNat / total.toNat * preset.EFFECTIVE_BALANCE_INCREMENT.toNat
          else 0) ∧
      -- The other balances stay.
      ∀ k, k ≠ j → next.balances.data[k]? = last.balances.data[k]? := by
  obtain ⟨kept, slot, ⟨validator, registered, entry⟩, others⟩ :=
    applySlashingPenalty_balances small computed
  refine ⟨kept, slot, ⟨validator, registered, ?_⟩, others⟩
  rw [entry, Option.map_map]
  congr 1
  funext balance
  by_cases due : SlashingPenaltyDue preset (getCurrentEpoch last) validator
  · obtain ⟨numeratorFits, penaltyFits⟩ :=
      applySlashingPenalty_no_overflow (getValidatorAt_eq_ok_iff.mpr registered) due computed
    -- Both checked products fit, so neither is reduced modulo `2^64`.
    simp only [Function.comp_apply, due, ↓reduceIte, toNat_saturatingSub, UInt64.toNat_mul,
      UInt64.toNat_div, Nat.mod_eq_of_lt numeratorFits, Nat.mod_eq_of_lt penaltyFits]
  · simp only [Function.comp_apply, due, ↓reduceIte, Nat.sub_zero]

/-- The penalty step used from Electra lowers one balance by its penalty in natural numbers. -/
theorem applySlashingPenaltyElectra_balances_toNat {perIncrement : Gwei}
    -- The position `j` is below `2^64`.
    {last next : BeaconState preset fork} {j : Nat} (small : j < 2 ^ 64)
    -- The penalty step used from Electra at position `j` takes `last` to `next`.
    (computed : applySlashingPenaltyElectra last perIncrement j = .ok next) :
    -- The registry and the slot stay.
    next.validators = last.validators ∧ next.slot = last.slot ∧
      -- The validator at that position exists.
      (∃ validator, last.validators.data[j]? = some validator ∧
        -- Its balance loses the penalty if it is due, stopping at zero.
        next.balances.data[j]?.map UInt64.toNat = last.balances.data[j]?.map fun balance =>
          balance.toNat - if SlashingPenaltyDue preset (getCurrentEpoch last) validator then
            -- The penalty is `perIncrement` times its effective balance in increments.
            perIncrement.toNat *
              (validator.effectiveBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
          else 0) ∧
      -- The other balances stay.
      ∀ k, k ≠ j → next.balances.data[k]? = last.balances.data[k]? := by
  obtain ⟨kept, slot, ⟨validator, registered, entry⟩, others⟩ :=
    applySlashingPenaltyElectra_balances small computed
  refine ⟨kept, slot, ⟨validator, registered, ?_⟩, others⟩
  rw [entry, Option.map_map]
  congr 1
  funext balance
  by_cases due : SlashingPenaltyDue preset (getCurrentEpoch last) validator
  · have fits :=
      applySlashingPenaltyElectra_no_overflow (getValidatorAt_eq_ok_iff.mpr registered) due computed
    -- The checked product fits, so it is not reduced modulo `2^64`.
    simp only [Function.comp_apply, due, ↓reduceIte, toNat_saturatingSub, UInt64.toNat_mul,
      UInt64.toNat_div, Nat.mod_eq_of_lt fits]
  · simp only [Function.comp_apply, due, ↓reduceIte, Nat.sub_zero]

/-- The balance loses the penalty of its validator when it is due, stopping at zero. -/
private abbrev LosesPenalty (preset : Preset) (penalty : Validator → Gwei) (epoch : Epoch)
    (validator : Validator) (old new : Option Gwei) : Prop :=
  new = old.map fun balance =>
    if SlashingPenaltyDue preset epoch validator then saturatingSub balance (penalty validator)
    else balance

/-- The balance loses the penalty of its validator in natural numbers when it is due. -/
private abbrev LosesPenaltyToNat (preset : Preset) (penalty : Validator → Nat) (epoch : Epoch)
    (validator : Validator) (old new : Option Gwei) : Prop :=
  new.map UInt64.toNat = old.map fun balance =>
    balance.toNat - if SlashingPenaltyDue preset epoch validator then penalty validator else 0

/-- A fold of slashing steps over the registry relates each balance to its old value. -/
private theorem foldlM_slashingSteps_balances {ε : Type}
    {step : BeaconState preset fork → Nat → Except ε (BeaconState preset fork)}
    (Entry : Epoch → Validator → Option Gwei → Option Gwei → Prop)
    -- Each position of the registry fits 64 bits.
    (indexable : state.RegistryIndexable)
    -- Each step at a position below `2^64` keeps the registry and the slot.
    (stepped : ∀ {last next : BeaconState preset fork} {j : Nat}, j < 2 ^ 64 →
      step last j = .ok next → next.validators = last.validators ∧ next.slot = last.slot ∧
        -- Such a step relates the old and new balance at its position, by its epoch and validator.
        (∃ validator, last.validators.data[j]? = some validator ∧
          Entry (getCurrentEpoch last) validator last.balances.data[j]? next.balances.data[j]?) ∧
        -- Such a step keeps the other balances.
        ∀ k, k ≠ j → next.balances.data[k]? = last.balances.data[k]?)
    -- The fold over the positions of the registry gives `after`.
    (computed : (List.range state.validators.data.size).foldlM step state = .ok after) (i : Nat) :
    -- At a position `i` of the registry, the first state holds some validator `validator`.
    (i < state.validators.data.size → ∃ validator, state.validators.data[i]? = some validator ∧
      -- The relation, at the epoch of the first state, holds between the old and new balances.
      Entry (getCurrentEpoch state) validator state.balances.data[i]? after.balances.data[i]?) ∧
    -- The balances past the registry stay.
    (state.validators.data.size ≤ i → after.balances.data[i]? = state.balances.data[i]?) := by
  have bound : state.validators.data.size ≤ 2 ^ 64 := indexable
  refine (foldlM_range_balances
    (fun last => last.validators = state.validators ∧ last.slot = state.slot)
    (fun j old new => ∃ validator, state.validators.data[j]? = some validator ∧
      Entry (getCurrentEpoch state) validator old new)
    (fun {last next j} lt ⟨sameRegistry, sameSlot⟩ step => ?_) ⟨rfl, rfl⟩ computed).2 i
  obtain ⟨kept, slot, ⟨validator, registered, entry⟩, others⟩ := stepped (by omega) step
  have sameEpoch : getCurrentEpoch last = getCurrentEpoch state := by
    unfold getCurrentEpoch
    rw [sameSlot]
  rw [sameEpoch] at entry
  exact ⟨⟨kept.trans sameRegistry, slot.trans sameSlot⟩,
    ⟨validator, sameRegistry ▸ registered, entry⟩, others⟩

/-- Before Electra, the slashings lower the balance of each validator by its due penalty. -/
theorem processSlashings_balances_of_lt_electra
    -- The fork is before Electra.
    (before : fork < .pectra)
    -- The slashings take `state` to `after`.
    (computed : processSlashings state = .ok after) :
    -- The total active balance is `total`.
    ∃ total sum, getTotalActiveBalance state = .ok total ∧
      -- The sum of the recent slashed balances is `sum`.
      slashingsSum state = .ok sum ∧
      -- At each position `i` of the registry, the state holds some validator `validator`.
      ∀ i, (i < state.validators.data.size → ∃ validator,
        state.validators.data[i]? = some validator ∧
        -- Its balance loses the penalty if it is due, stopping at zero.
        after.balances.data[i]? = state.balances.data[i]?.map fun balance =>
          if SlashingPenaltyDue preset (getCurrentEpoch state) validator then
            -- The penalty is the effective balance in increments, times the adjusted balance.
            saturatingSub balance (validator.effectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT *
              -- The adjusted balance is `sum` times the multiplier of the fork, capped by `total`.
              min (sum * (parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER) total / total *
              -- The quotient by `total` is counted back in increments.
              preset.EFFECTIVE_BALANCE_INCREMENT)
          else balance) ∧
      -- The balances past the registry stay.
      (state.validators.data.size ≤ i → after.balances.data[i]? = state.balances.data[i]?) := by
  have notElectra : ¬ .pectra ≤ fork := Nat.not_le_of_lt before
  simp only [processSlashings, notElectra, ↓reduceIte, bind_ok_iff, liftAccessor_ok, liftArith,
    mapError_ok_iff] at computed
  obtain ⟨total, totalOk, sum, sumOk, slashed, product, applied⟩ := computed
  have product := Except.ok.inj
    ((mulChecked_of_lt (mulChecked_ok_iff.mp product).1).symm.trans product)
  subst product
  -- Before Gloas the type of the registry keeps it within its limit.
  have within : state.RegistryWithinLimit :=
    state.validators.size_le (Nat.lt_trans before (by decide))
  exact ⟨total, sum, totalOk, sumOk,
    foldlM_slashingSteps_balances (LosesPenalty preset _) within.indexable
      applySlashingPenalty_balances applied⟩

/-- From Electra, the slashings lower the balance of each validator by its due penalty. -/
theorem processSlashings_balances_of_electra
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- Each position of the registry fits 64 bits.
    (indexable : state.RegistryIndexable)
    -- The slashings take `state` to `after`.
    (computed : processSlashings state = .ok after) :
    -- The total active balance is `total`.
    ∃ total sum, getTotalActiveBalance state = .ok total ∧
      -- The sum of the recent slashed balances is `sum`.
      slashingsSum state = .ok sum ∧
      -- At each position `i` of the registry, the state holds some validator `validator`.
      ∀ i, (i < state.validators.data.size → ∃ validator,
        state.validators.data[i]? = some validator ∧
        -- Its balance loses the penalty if it is due, stopping at zero.
        after.balances.data[i]? = state.balances.data[i]?.map fun balance =>
          if SlashingPenaltyDue preset (getCurrentEpoch state) validator then
            saturatingSub balance
              -- The adjusted balance is `sum` times the multiplier of the fork, capped by `total`.
              (min (sum * (parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER) total /
                -- The adjusted balance over the active increments is the penalty per increment.
                (total / preset.EFFECTIVE_BALANCE_INCREMENT) *
                -- The penalty is that amount times the effective balance in increments.
                (validator.effectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT))
          else balance) ∧
      -- The balances past the registry stay.
      (state.validators.data.size ≤ i → after.balances.data[i]? = state.balances.data[i]?) := by
  simp only [processSlashings, electra, ↓reduceIte, bind_ok_iff, liftAccessor_ok, liftArith,
    mapError_ok_iff] at computed
  obtain ⟨total, totalOk, sum, sumOk, slashed, product, perIncrement, ⟨increments, counted,
    divided⟩, applied⟩ := computed
  have product := Except.ok.inj
    ((mulChecked_of_lt (mulChecked_ok_iff.mp product).1).symm.trans product)
  have counted : increments = total / preset.EFFECTIVE_BALANCE_INCREMENT := by
    rw [← UInt64.toNat_inj, UInt64.toNat_div]
    exact (divChecked_ok_iff.mp counted).2
  have divided : perIncrement = min slashed total / increments := by
    rw [← UInt64.toNat_inj, UInt64.toNat_div]
    exact (divChecked_ok_iff.mp divided).2
  subst product counted divided
  exact ⟨total, sum, totalOk, sumOk,
    foldlM_slashingSteps_balances (LosesPenalty preset _) indexable
      applySlashingPenaltyElectra_balances applied⟩

/-- Before Electra, the slashings lower each balance by its penalty in natural numbers. -/
theorem processSlashings_balances_toNat_of_lt_electra
    -- The fork is before Electra.
    (before : fork < .pectra)
    -- The slashings take `state` to `after`.
    (computed : processSlashings state = .ok after) :
    -- The total active balance is `total`.
    ∃ total sum, getTotalActiveBalance state = .ok total ∧
      -- The sum of the recent slashed balances is `sum`.
      slashingsSum state = .ok sum ∧
      -- The sum times the multiplier of the fork is below `2^64`, even when no penalty is due.
      sum.toNat * (parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER.toNat < 2 ^ 64 ∧
      -- At each position `i` of the registry, the state holds some validator `validator`.
      ∀ i, (i < state.validators.data.size → ∃ validator,
        state.validators.data[i]? = some validator ∧
        -- Its balance loses the penalty, stopping at zero.
        after.balances.data[i]?.map UInt64.toNat = state.balances.data[i]?.map fun balance =>
          balance.toNat - if SlashingPenaltyDue preset (getCurrentEpoch state) validator then
            -- The penalty is the effective balance in increments, times the adjusted balance.
            validator.effectiveBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
              -- The adjusted balance is that scaled sum, capped by the active balance.
              min (sum.toNat * (parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER.toNat)
                -- That product is divided by the active balance, then multiplied by the increment.
                total.toNat / total.toNat * preset.EFFECTIVE_BALANCE_INCREMENT.toNat
          -- A penalty that is not due is zero.
          else 0) ∧
      -- The balances past the registry stay.
      (state.validators.data.size ≤ i → after.balances.data[i]? = state.balances.data[i]?) := by
  have notElectra : ¬ .pectra ≤ fork := Nat.not_le_of_lt before
  simp only [processSlashings, notElectra, ↓reduceIte, bind_ok_iff, liftAccessor_ok, liftArith,
    mapError_ok_iff] at computed
  obtain ⟨total, totalOk, sum, sumOk, slashed, product, applied⟩ := computed
  obtain ⟨fits, value⟩ := mulChecked_ok_iff.mp product
  -- Before Gloas the type of the registry keeps it within its limit.
  have within : state.RegistryWithinLimit :=
    state.validators.size_le (Nat.lt_trans before (by decide))
  have balances := foldlM_slashingSteps_balances (LosesPenaltyToNat preset _) within.indexable
    applySlashingPenalty_balances_toNat applied
  -- The cap applies to the checked product, which fits, so it is not reduced modulo `2^64`.
  simp only [UInt64.toNat_min, value] at balances
  exact ⟨total, sum, totalOk, sumOk, fits, balances⟩

/-- From Electra, the slashings lower each balance by its penalty in natural numbers. -/
theorem processSlashings_balances_toNat_of_electra
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- Each position of the registry fits 64 bits.
    (indexable : state.RegistryIndexable)
    -- The slashings take `state` to `after`.
    (computed : processSlashings state = .ok after) :
    -- The total active balance is `total`.
    ∃ total sum, getTotalActiveBalance state = .ok total ∧
      -- The sum of the recent slashed balances is `sum`.
      slashingsSum state = .ok sum ∧
      -- The sum times the multiplier of the fork is below `2^64`, even when no penalty is due.
      sum.toNat * (parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER.toNat < 2 ^ 64 ∧
      -- At each position `i` of the registry, the state holds some validator `validator`.
      ∀ i, (i < state.validators.data.size → ∃ validator,
        state.validators.data[i]? = some validator ∧
        -- Its balance loses the penalty, stopping at zero.
        after.balances.data[i]?.map UInt64.toNat = state.balances.data[i]?.map fun balance =>
          balance.toNat - if SlashingPenaltyDue preset (getCurrentEpoch state) validator then
            -- The adjusted balance is that scaled sum, capped by the active balance.
            min (sum.toNat * (parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER.toNat)
                -- The adjusted balance over the active increments is the penalty per increment.
                total.toNat / (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) *
              -- The penalty is that amount times the effective balance in increments.
              (validator.effectiveBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
          -- A penalty that is not due is zero.
          else 0) ∧
      -- The balances past the registry stay.
      (state.validators.data.size ≤ i → after.balances.data[i]? = state.balances.data[i]?) := by
  simp only [processSlashings, electra, ↓reduceIte, bind_ok_iff, liftAccessor_ok, liftArith,
    mapError_ok_iff] at computed
  obtain ⟨total, totalOk, sum, sumOk, slashed, product, perIncrement, ⟨increments, counted,
    divided⟩, applied⟩ := computed
  obtain ⟨fits, value⟩ := mulChecked_ok_iff.mp product
  have balances := foldlM_slashingSteps_balances (LosesPenaltyToNat preset _) indexable
    applySlashingPenaltyElectra_balances_toNat applied
  -- The cap applies to the checked product, which fits, so it is not reduced modulo `2^64`.
  simp only [(divChecked_ok_iff.mp divided).2, (divChecked_ok_iff.mp counted).2, UInt64.toNat_min,
    value] at balances
  exact ⟨total, sum, totalOk, sumOk, fits, balances⟩

/-- With a zero increment, a penalty step used before Electra keeps the state or fails. -/
private theorem applySlashingPenalty_of_increment_eq_zero
    -- The increment is zero.
    (zero : preset.EFFECTIVE_BALANCE_INCREMENT = 0) {total adjusted : Gwei} {j : Nat}
    -- The registry holds `validator` at `j`.
    {validator : Validator} (found : getValidatorAt state j = .ok validator)
    -- The current epoch plus half the length of the slashings vector is below `2^64`.
    (halfway : (getCurrentEpoch state).toNat +
      (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat < 2 ^ 64) :
    -- The penalty step at `j` fails with a division by zero when the penalty is due.
    applySlashingPenalty state total adjusted j =
      if SlashingPenaltyDue preset (getCurrentEpoch state) validator then
        .error (.accessor (.arith .divisionByZero))
      -- Otherwise it keeps the state.
      else .ok state := by
  by_cases due : SlashingPenaltyDue preset (getCurrentEpoch state) validator
  · rw [ite_eq_left due]
    exact (applySlashingPenalty_eq_divisionByZero_iff_of_due found halfway due).2 (.inl zero)
  · rw [ite_eq_right due]
    unfold applySlashingPenalty
    rw [liftAccessor_ok.mpr found]
    simp only [bind, Except.bind]
    -- A validator with no due penalty is not slashed, or has another withdrawable epoch.
    by_cases slashed : validator.slashed = true
    · have notDue : getCurrentEpoch state + preset.EPOCHS_PER_SLASHINGS_VECTOR / 2 ≠
          validator.withdrawableEpoch := fun reached => due ⟨slashed, reached⟩
      simp [slashed, dueEpoch_ok halfway, notDue, pure, Except.pure]
    · simp [slashed, pure, Except.pure]

open Classical in
/-- With a zero increment, penalty steps used before Electra keep the state or fail. -/
private theorem foldlM_applySlashingPenalty_of_increment_eq_zero
    -- The increment is zero.
    (zero : preset.EFFECTIVE_BALANCE_INCREMENT = 0) {total adjusted : Gwei}
    -- The current epoch plus half the length of the slashings vector is below `2^64`.
    (halfway : (getCurrentEpoch state).toNat +
      (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat < 2 ^ 64)
    -- Every position of the list `l` is in the registry.
    (l : List Nat) (inside : ∀ j ∈ l, j < state.validators.data.size) :
    -- The result of the penalty steps at the positions of `l` depends on one test.
    l.foldlM (applySlashingPenalty · total adjusted ·) state =
      -- The test asks for a position of `l` whose validator in the registry is `validator`.
      if ∃ j ∈ l, ∃ validator, state.validators.data[j]? = some validator ∧
          -- The test also asks that the slashing penalty of `validator` be due.
          SlashingPenaltyDue preset (getCurrentEpoch state) validator then
        -- When the test holds, the penalty steps fail with a division by zero.
        .error (.accessor (.arith .divisionByZero))
      -- Otherwise the penalty steps keep the state.
      else .ok state := by
  -- Each penalty keeps the state or fails, as its validator says.
  refine foldlM_eq_ite_of_step (fun j mem calm => ?_) (fun j mem due => ?_)
  all_goals
    have lt := inside j mem
    rw [applySlashingPenalty_of_increment_eq_zero zero
      (getValidatorAt_eq_ok_iff.mpr (Array.getElem?_eq_getElem lt)) halfway]
  · exact ite_eq_right fun due => calm ⟨_, Array.getElem?_eq_getElem lt, due⟩
  · obtain ⟨validator, found, due⟩ := due
    rw [Array.getElem?_eq_getElem lt, Option.some.injEq] at found
    subst found
    exact ite_eq_left due

/-- Before Electra, with a zero increment, the slashings fail exactly when a penalty is due. -/
theorem processSlashings_eq_of_increment_eq_zero_of_lt_electra
    -- The fork is before Electra.
    (before : fork < .pectra)
    -- The increment is zero.
    (zero : preset.EFFECTIVE_BALANCE_INCREMENT = 0) {total sum : Gwei}
    -- The total active balance is `total`.
    (totalOk : getTotalActiveBalance state = .ok total)
    -- The sum of the recent slashed balances is `sum`.
    (sumOk : slashingsSum state = .ok sum)
    -- The sum times the multiplier of the fork is below `2^64`.
    (scaled : sum.toNat * (parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER.toNat < 2 ^ 64)
    -- The current epoch plus half the length of the slashings vector is below `2^64`.
    (halfway : (getCurrentEpoch state).toNat +
      (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat < 2 ^ 64) :
    -- The result of the slashings depends on one test.
    processSlashings state =
      -- The test asks for a validator `validator` of the registry.
      if ∃ validator ∈ state.validators.data,
          -- The test also asks that the slashing penalty of `validator` be due.
          SlashingPenaltyDue preset (getCurrentEpoch state) validator then
        -- When the test holds, the slashings fail with a division by zero.
        .error (.accessor (.arith .divisionByZero))
      -- Otherwise the slashings keep the state.
      else .ok state := by
  have notElectra : ¬ .pectra ≤ fork := Nat.not_le_of_lt before
  unfold processSlashings
  rw [show liftAccessor (getTotalActiveBalance state) = .ok total by rw [totalOk]; rfl, sumOk]
  simp only [bind, Except.bind, mulChecked_of_lt scaled, notElectra, ↓reduceIte, liftArith,
    liftAccessor, Except.mapError]
  rw [foldlM_applySlashingPenalty_of_increment_eq_zero zero halfway _
    (fun j mem => List.mem_range.mp mem)]
  -- A due validator of the registry is one at a position of the registry, and conversely.
  by_cases anyDue : ∃ validator ∈ state.validators.data,
      SlashingPenaltyDue preset (getCurrentEpoch state) validator
  · obtain ⟨validator, mem, due⟩ := anyDue
    obtain ⟨j, registered⟩ := Array.mem_iff_getElem?.mp mem
    rw [ite_eq_left ⟨j, List.mem_range.mpr (Array.getElem?_eq_some_iff.mp registered).1,
      validator, registered, due⟩, ite_eq_left ⟨validator, mem, due⟩]
  · rw [ite_eq_right anyDue, ite_eq_right]
    rintro ⟨j, -, validator, registered, due⟩
    exact anyDue ⟨validator, Array.mem_of_getElem? registered, due⟩

/-- From Electra, with a zero increment, the slashings fail with a division by zero. -/
theorem processSlashings_eq_error_of_increment_eq_zero_of_electra
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The increment is zero.
    (zero : preset.EFFECTIVE_BALANCE_INCREMENT = 0) {total sum : Gwei}
    -- The total active balance is `total`.
    (totalOk : getTotalActiveBalance state = .ok total)
    -- The sum of the recent slashed balances is `sum`.
    (sumOk : slashingsSum state = .ok sum)
    -- The sum times the multiplier of the fork is below `2^64`.
    (scaled :
      sum.toNat * (parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER.toNat < 2 ^ 64) :
    -- The slashings fail with a division by zero, even when no penalty is due.
    processSlashings state = .error (.accessor (.arith .divisionByZero)) := by
  unfold processSlashings
  rw [show liftAccessor (getTotalActiveBalance state) = .ok total by rw [totalOk]; rfl, sumOk]
  simp [bind, Except.bind, mulChecked_of_lt scaled, electra, zero, divChecked, liftArith,
    liftAccessor, Except.mapError]

/-! ## Resets and rotations -/

/-- The slashings reset clears the slashed balance of the next epoch, and nothing else. -/
theorem processSlashingsReset_eq (computed : processSlashingsReset state = .ok after) :
    ∃ (nextEpoch : Epoch) (slashings : RootedVector Gwei preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat),
      nextEpoch.toNat = (getCurrentEpoch state).toNat + 1 ∧
      writeCircularRooted state.slashings nextEpoch 0 = .ok slashings ∧
      after = { state with slashings } := by
  simp only [processSlashingsReset, bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff,
    addChecked_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨nextEpoch, ⟨_, sum⟩, slashings, written, rfl⟩ := computed
  exact ⟨nextEpoch, slashings, by simpa using sum, written, rfl⟩

/-- The RANDAO reset copies the mix of the current epoch to the next epoch, and nothing else. -/
theorem processRandaoMixesReset_eq (computed : processRandaoMixesReset state = .ok after) :
    ∃ (nextEpoch : Epoch) (mix : Bytes32)
      (randaoMixes : RootedVector Bytes32 preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat),
      nextEpoch.toNat = (getCurrentEpoch state).toNat + 1 ∧
      getRandaoMix state (getCurrentEpoch state) = .ok mix ∧
      writeCircularRooted state.randaoMixes nextEpoch mix = .ok randaoMixes ∧
      after = { state with randaoMixes } := by
  simp only [processRandaoMixesReset, bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff,
    addChecked_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨nextEpoch, ⟨_, sum⟩, mix, mixOk, randaoMixes, written, rfl⟩ := computed
  exact ⟨nextEpoch, mix, randaoMixes, by simpa using sum, mixOk, written, rfl⟩

/-- Before Altair, the rotation moves the pending attestations of the current epoch to the previous.

The current ones then start empty. -/
theorem processParticipationRecordUpdates_eq (before : fork < .altair) :
    ∃ after, processParticipationRecordUpdates state before = .ok after ∧
      after.previousEpochAttestations before = state.currentEpochAttestations before ∧
      (after.currentEpochAttestations before).data = #[] ∧
      { after with
        previousEpochAttestations := state.previousEpochAttestations,
        currentEpochAttestations := state.currentEpochAttestations } = state := by
  exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- The reset of the deposit votes fails exactly on epoch overflow or a period of 0. -/
theorem processEth1DataReset_eq_error_iff {error : TransitionError} :
    processEth1DataReset state = .error error ↔
      (error = .accessor (.arith .overflow) ∧ (getCurrentEpoch state).toNat + 1 = 2 ^ 64) ∨
      (error = .accessor (.arith .divisionByZero) ∧
        (getCurrentEpoch state).toNat + 1 < 2 ^ 64 ∧
        preset.EPOCHS_PER_ETH1_VOTING_PERIOD = 0) := by
  by_cases fits : (getCurrentEpoch state).toNat + 1 < 2 ^ 64
  · have noOverflow : ¬ (getCurrentEpoch state).toNat + 1 = 2 ^ 64 := by omega
    unfold processEth1DataReset
    rw [liftAccessor_liftArith_addChecked_one_ok fits]
    by_cases zero : preset.EPOCHS_PER_ETH1_VOTING_PERIOD = 0
    · simp [bind, Except.bind, zero, noOverflow, fits, eq_comm, throw, throwThe,
        MonadExceptOf.throw]
    · simp only [bind, Except.bind, zero, ite_false]
      split <;> simp [pure, Except.pure, noOverflow]
  · have overflow : (getCurrentEpoch state).toNat + 1 = 2 ^ 64 := by
      have := (getCurrentEpoch state).toNat_lt
      omega
    unfold processEth1DataReset
    rw [liftAccessor_liftArith_addChecked_one_error overflow]
    simp [bind, Except.bind, overflow, eq_comm]

/-- When the next epoch fits and the slashings buffer is nonempty, the reset zeroes its entry. -/
private theorem processSlashingsReset_of_fits
    -- The next epoch is below `2^64`.
    (fits : (getCurrentEpoch state).toNat + 1 < 2 ^ 64)
    -- The slashings vector is not empty.
    (nonzero : preset.EPOCHS_PER_SLASHINGS_VECTOR ≠ 0) :
    -- The reset succeeds and changes only the slashings.
    processSlashingsReset state = .ok
      { state with
        -- The entry of the next epoch becomes zero.
        slashings := state.slashings.set
          ((getCurrentEpoch state + 1) % preset.EPOCHS_PER_SLASHINGS_VECTOR).toNat
          0 (toNat_mod_lt nonzero) } := by
  unfold processSlashingsReset
  rw [liftAccessor_liftArith_addChecked_one_ok fits]
  simp only [bind, Except.bind]
  rw [writeCircularRooted_of_ne_zero _ _ _ nonzero]
  rfl

/-- When the next epoch fits, the slashings reset of an empty buffer divides by zero. -/
private theorem processSlashingsReset_of_zero
    (fits : (getCurrentEpoch state).toNat + 1 < 2 ^ 64)
    (zero : preset.EPOCHS_PER_SLASHINGS_VECTOR = 0) :
    processSlashingsReset state = .error (.accessor (.arith .divisionByZero)) := by
  unfold processSlashingsReset
  rw [liftAccessor_liftArith_addChecked_one_ok fits]
  simp only [bind, Except.bind]
  rw [writeCircularRooted_of_eq_zero _ _ _ zero]
  rfl

/-- The slashings reset overflows at the largest 64-bit epoch. -/
private theorem processSlashingsReset_of_overflow
    (overflow : (getCurrentEpoch state).toNat + 1 = 2 ^ 64) :
    processSlashingsReset state = .error (.accessor (.arith .overflow)) := by
  unfold processSlashingsReset
  rw [liftAccessor_liftArith_addChecked_one_error overflow]
  rfl

/-- The slashings reset fails exactly on 64-bit epoch overflow or an empty slashings buffer. -/
theorem processSlashingsReset_eq_error_iff {error : TransitionError} :
    processSlashingsReset state = .error error ↔
      (error = .accessor (.arith .overflow) ∧ (getCurrentEpoch state).toNat + 1 = 2 ^ 64) ∨
      (error = .accessor (.arith .divisionByZero) ∧
        (getCurrentEpoch state).toNat + 1 < 2 ^ 64 ∧
        preset.EPOCHS_PER_SLASHINGS_VECTOR = 0) := by
  by_cases fits : (getCurrentEpoch state).toNat + 1 < 2 ^ 64
  · have noOverflow : ¬ (getCurrentEpoch state).toNat + 1 = 2 ^ 64 := by omega
    by_cases zero : preset.EPOCHS_PER_SLASHINGS_VECTOR = 0
    · rw [processSlashingsReset_of_zero fits zero]
      simp [noOverflow, fits, zero, eq_comm]
    · rw [processSlashingsReset_of_fits fits zero]
      simp [noOverflow, zero]
  · have overflow : (getCurrentEpoch state).toNat + 1 = 2 ^ 64 := by
      have := (getCurrentEpoch state).toNat_lt
      omega
    rw [processSlashingsReset_of_overflow overflow]
    simp [overflow, eq_comm]

/-- When the next epoch fits and the buffer of mixes is nonempty, the reset copies the mix. -/
private theorem processRandaoMixesReset_of_fits
    -- The next epoch is below `2^64`.
    (fits : (getCurrentEpoch state).toNat + 1 < 2 ^ 64)
    -- The vector of mixes is not empty.
    (nonzero : preset.EPOCHS_PER_HISTORICAL_VECTOR ≠ 0) :
    -- The reset succeeds and changes only the mixes.
    processRandaoMixesReset state = .ok
      { state with
        -- The entry of the next epoch becomes the mix of the current epoch.
        randaoMixes := state.randaoMixes.set
          ((getCurrentEpoch state + 1) % preset.EPOCHS_PER_HISTORICAL_VECTOR).toNat
          (state.randaoMixes.elements[
            (getCurrentEpoch state % preset.EPOCHS_PER_HISTORICAL_VECTOR).toNat]'
            (toNat_mod_lt nonzero))
          (toNat_mod_lt nonzero) } := by
  unfold processRandaoMixesReset getRandaoMix readCircular
  dsimp only
  rw [liftAccessor_liftArith_addChecked_one_ok fits]
  simp only [bind, Except.bind]
  simp only [liftAccessor, Except.mapError]
  rw [dite_eq_right nonzero]
  dsimp only
  rw [writeCircularRooted_of_ne_zero state.randaoMixes (getCurrentEpoch state + 1) _ nonzero]
  rfl

/-- When the next epoch fits, the RANDAO reset of an empty buffer of mixes divides by zero. -/
private theorem processRandaoMixesReset_of_zero
    (fits : (getCurrentEpoch state).toNat + 1 < 2 ^ 64)
    (zero : preset.EPOCHS_PER_HISTORICAL_VECTOR = 0) :
    processRandaoMixesReset state = .error (.accessor (.arith .divisionByZero)) := by
  unfold processRandaoMixesReset getRandaoMix readCircular
  dsimp only
  rw [liftAccessor_liftArith_addChecked_one_ok fits]
  simp only [bind, Except.bind]
  rw [dite_eq_left zero]
  rfl

/-- The RANDAO mixes reset overflows at the largest 64-bit epoch. -/
private theorem processRandaoMixesReset_of_overflow
    (overflow : (getCurrentEpoch state).toNat + 1 = 2 ^ 64) :
    processRandaoMixesReset state = .error (.accessor (.arith .overflow)) := by
  unfold processRandaoMixesReset
  dsimp only
  rw [liftAccessor_liftArith_addChecked_one_error overflow]
  rfl

/-- The RANDAO reset fails exactly on 64-bit epoch overflow or an empty buffer of mixes. -/
theorem processRandaoMixesReset_eq_error_iff {error : TransitionError} :
    processRandaoMixesReset state = .error error ↔
      (error = .accessor (.arith .overflow) ∧ (getCurrentEpoch state).toNat + 1 = 2 ^ 64) ∨
      (error = .accessor (.arith .divisionByZero) ∧
        (getCurrentEpoch state).toNat + 1 < 2 ^ 64 ∧
        preset.EPOCHS_PER_HISTORICAL_VECTOR = 0) := by
  by_cases fits : (getCurrentEpoch state).toNat + 1 < 2 ^ 64
  · have noOverflow : ¬ (getCurrentEpoch state).toNat + 1 = 2 ^ 64 := by omega
    by_cases zero : preset.EPOCHS_PER_HISTORICAL_VECTOR = 0
    · rw [processRandaoMixesReset_of_zero fits zero]
      simp [noOverflow, fits, zero, eq_comm]
    · rw [processRandaoMixesReset_of_fits fits zero]
      simp [noOverflow, zero]
  · have overflow : (getCurrentEpoch state).toNat + 1 = 2 ^ 64 := by
      have := (getCurrentEpoch state).toNat_lt
      omega
    rw [processRandaoMixesReset_of_overflow overflow]
    simp [overflow, eq_comm]

/-! ## Fields kept by seven steps -/

/-- The slashing penalties change only the balances. -/
theorem processSlashings_frame {after : BeaconState preset fork}
    (computed : processSlashings state = .ok after) :
    after = { state with balances := after.balances } := by
  -- Each penalty writes one balance, or leaves the state as it is.
  refine processSlashings_rel (fun first last => last = { first with balances := last.balances })
    (fun _ => rfl) (fun {first middle _} kept step => ?_) (fun lowered => ?_) computed
  · have swap : ∀ balances, { middle with balances } = { first with balances } :=
      fun balances => by rw [kept]
    exact step.trans (swap _)
  · obtain ⟨_, set⟩ := decreaseBalance_ok lowered
    obtain ⟨_, rfl⟩ := setBalance_ok set
    rfl

/-- The update of the effective balances changes only the registry. -/
theorem processEffectiveBalanceUpdates_frame {after : BeaconState preset fork}
    (computed : processEffectiveBalanceUpdates state = .ok after) :
    after = { state with validators := after.validators } := by
  unfold processEffectiveBalanceUpdates at computed
  refine foldlM_ok_invariant
    (fun current : BeaconState preset fork =>
      current = { state with validators := current.validators })
    (fun current _ next kept step => ?_) rfl computed
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨_, _, _, _, _, _, set⟩ := step
  obtain ⟨_, rfl⟩ := setValidatorAt_ok set
  have swap : ∀ validators, { current with validators } = { state with validators } :=
    fun validators => by rw [kept]
  exact swap _

/-- The reset of the deposit votes changes only those votes. -/
theorem processEth1DataReset_frame
    {after : BeaconState preset fork} (computed : processEth1DataReset state = .ok after) :
    after = { state with eth1DataVotes := after.eth1DataVotes } := by
  simp only [processEth1DataReset, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, _, computed⟩ := computed
  -- A period of no epoch fails, so the step succeeds only with a period of some epoch.
  split at computed
  · cases computed
  split at computed
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    rfl
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    rfl

/-- From Altair, the update of the inactivity scores changes only those scores. -/
theorem processInactivityUpdates_frame {config : Config} {altair : .altair ≤ fork}
    (computed : processInactivityUpdates config state altair = .ok after) :
    after = { state with inactivityScores := after.inactivityScores } := by
  unfold processInactivityUpdates at computed
  split at computed
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    rfl
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, scores, folded, same⟩ := computed
    subst same
    rfl

/-- From Altair, the update of the sync committees changes only the two committees. -/
theorem processSyncCommitteeUpdates_frame {altair : .altair ≤ fork}
    (computed : processSyncCommitteeUpdates state altair = .ok after) :
    after = { state with
      currentSyncCommittee := after.currentSyncCommittee
      nextSyncCommittee := after.nextSyncCommittee } := by
  simp only [processSyncCommitteeUpdates, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, same⟩ := computed
    subst same
    rfl
  · cases computed
    rfl

/-- From Fulu, the update of the proposer lookahead changes only the lookahead. -/
theorem processProposerLookahead_frame {fulu : .fusaka ≤ fork}
    (computed : processProposerLookahead state fulu = .ok after) :
    after = { state with proposerLookahead := after.proposerLookahead } := by
  simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨_, _, _, _, same⟩ := computed
  subst same
  rfl

/-- From Gloas, the update of the window of payload committees changes only the window. -/
theorem processPtcWindow_frame {gloas : .glamsterdam ≤ fork}
    (computed : processPtcWindow state gloas = .ok after) :
    after = { state with ptcWindow := after.ptcWindow } := by
  simp only [processPtcWindow, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨_, _, _, _, same⟩ := computed
  subst same
  rfl

/-! ## Historical roots and summaries -/

/-- A root joins the historical roots exactly when the list has room.

The result is the list with that root pushed at its end. -/
theorem appendHistoricalRoot_ok_iff
    {roots result : SszList Root preset.HISTORICAL_ROOTS_LIMIT.toNat} {root : Root} :
    appendHistoricalRoot roots root = .ok result ↔
      roots.data.size < preset.HISTORICAL_ROOTS_LIMIT.toNat ∧
        result.data = roots.data.push root := by
  unfold appendHistoricalRoot
  split
  · rename_i fits
    simp only [Except.ok.injEq, fits, true_and]
    constructor
    · rintro rfl
      rfl
    · intro pushed
      cases result
      simp_all
  · rename_i full
    simp [full]

/-- A root fails to join the historical roots exactly when the list is full.

It then fails with the error of a full list. -/
theorem appendHistoricalRoot_eq_error_iff
    {roots : SszList Root preset.HISTORICAL_ROOTS_LIMIT.toNat} {root : Root}
    {error : TransitionError} :
    appendHistoricalRoot roots root = .error error ↔
      preset.HISTORICAL_ROOTS_LIMIT.toNat ≤ roots.data.size ∧
        error = .historicalRootsFull preset.HISTORICAL_ROOTS_LIMIT.toNat := by
  unfold appendHistoricalRoot
  split
  · rename_i fits
    simp only [reduceCtorEq, false_iff, not_and]
    omega
  · rename_i full
    simp only [Except.error.injEq]
    constructor
    · rintro rfl
      exact ⟨by omega, rfl⟩
    · rintro ⟨-, rfl⟩
      rfl

/-- The next epoch starts a span of slots exactly when the current epoch plus one does. -/
private theorem nextEpoch_span_iff {current next : Epoch}
    (sum : next.toNat = current.toNat + 1) :
    next % (preset.SLOTS_PER_HISTORICAL_ROOT / preset.SLOTS_PER_EPOCH) = 0 ↔
      (current.toNat + 1) % (preset.SLOTS_PER_HISTORICAL_ROOT / preset.SLOTS_PER_EPOCH).toNat =
        0 := by
  rw [← UInt64.toNat_inj, UInt64.toNat_mod, sum]
  simp

/-- The next epoch exists when its number fits in 64 bits. -/
private theorem addChecked_getCurrentEpoch_one_ok
    (fits : (getCurrentEpoch state).toNat + 1 < 2 ^ 64) :
    ∃ next : Epoch, addChecked (getCurrentEpoch state) 1 = .ok next ∧
      next.toNat = (getCurrentEpoch state).toNat + 1 :=
  ⟨getCurrentEpoch state + 1, addChecked_ok_iff.mpr ⟨by simpa using fits, by simp; omega⟩,
    by simp; omega⟩

/-- When a next epoch starts a span of slots, a span holds at least one slot. -/
private theorem spanLength_pos {current next : Epoch} (sum : next.toNat = current.toNat + 1)
    (span : next % (preset.SLOTS_PER_HISTORICAL_ROOT / preset.SLOTS_PER_EPOCH) = 0) :
    NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
  refine ⟨fun zero => ?_⟩
  have empty : preset.SLOTS_PER_HISTORICAL_ROOT = 0 := UInt64.toNat_inj.mp (by simpa using zero)
  rw [(nextEpoch_span_iff sum), empty] at span
  simp at span

/-- Before Capella, a successful update of the historical roots changes only them. -/
theorem processHistoricalRootsUpdate_eq
    -- The fork is before Capella.
    (before : fork < .shapella)
    -- The update of the historical roots takes `state` to `after`.
    (computed : processHistoricalRootsUpdate state before = .ok after) :
    -- The next epoch is below `2^64`.
    (getCurrentEpoch state).toNat + 1 < 2 ^ 64 ∧
      -- A span of historical roots holds at least one epoch.
      preset.SLOTS_PER_HISTORICAL_ROOT / preset.SLOTS_PER_EPOCH ≠ 0 ∧
      -- When the next epoch starts a span, a root is added.
      if ((getCurrentEpoch state).toNat + 1) %
          (preset.SLOTS_PER_HISTORICAL_ROOT / preset.SLOTS_PER_EPOCH).toNat = 0 then
        -- The root of the block roots and the state roots is `root`.
        ∃ root, SszType.hashTreeRoot (HistoricalBatch.mk state.blockRoots state.stateRoots) =
            .ok root ∧
          -- The list of historical roots gains `root` at its end.
          after.historicalRoots.data = state.historicalRoots.data.push root ∧
          -- The rest of the state stays.
          { after with historicalRoots := state.historicalRoots } = state
      -- Otherwise the state is unchanged.
      else after = state := by
  cases next : addChecked (getCurrentEpoch state) 1 with
  | error fault =>
    simp [processHistoricalRootsUpdate, next, liftAccessor, liftArith,
      Except.mapError, bind, Except.bind] at computed
  | ok nextEpoch =>
    obtain ⟨fits, sum⟩ := addChecked_ok_iff.mp next
    have boundary := nextEpoch_span_iff (preset := preset) (by simpa using sum)
    simp only [processHistoricalRootsUpdate, next, liftAccessor, liftArith, Except.mapError, bind,
      Except.bind] at computed
    -- A span of no epoch fails, so the step succeeds only with a span of some epoch.
    split at computed
    · cases computed
    rename_i span
    refine ⟨by simpa using fits, span, ?_⟩
    split at computed
    · rename_i span
      simp only [boundary.mp span, ↓reduceIte]
      cases rooted :
          SszType.hashTreeRoot (HistoricalBatch.mk state.blockRoots state.stateRoots) with
      | error fault => simp [liftSsz, rooted, Except.mapError] at computed
      | ok root =>
        cases appended : appendHistoricalRoot state.historicalRoots root with
        | error fault => simp [liftSsz, rooted, appended, Except.mapError] at computed
        | ok roots =>
          simp only [liftSsz, rooted, appended, Except.mapError, pure, Except.pure,
            Except.ok.injEq] at computed
          subst computed
          exact ⟨root, rfl, (appendHistoricalRoot_ok_iff.mp appended).2, rfl⟩
    · rename_i span
      simp only [mt boundary.mpr span, ↓reduceIte]
      simpa [pure, Except.pure] using computed.symm

/-- Before Capella, the update of the historical roots changes only those roots. -/
theorem processHistoricalRootsUpdate_frame {before : fork < .shapella}
    (computed : processHistoricalRootsUpdate state before = .ok after) :
    after = { state with historicalRoots := after.historicalRoots } := by
  obtain ⟨-, -, written⟩ := processHistoricalRootsUpdate_eq before computed
  split at written
  · obtain ⟨_, -, -, kept⟩ := written
    exact congrArg ({ · with historicalRoots := after.historicalRoots }) kept
  · subst written
    rfl

/-- Before Capella, the update of the historical roots fails exactly in three cases. -/
theorem processHistoricalRootsUpdate_eq_error_iff
    -- The fork is before Capella.
    (before : fork < .shapella)
    {error : TransitionError} :
    -- The update fails with `error` exactly in one of three cases.
    processHistoricalRootsUpdate state before = .error error ↔
      -- The error is an overflow.
      (error = .accessor (.arith .overflow) ∧
        -- In that case the next epoch is `2^64`.
        (getCurrentEpoch state).toNat + 1 = 2 ^ 64) ∨
      -- Or the error is a division by zero.
      (error = .accessor (.arith .divisionByZero) ∧
        -- In that case the next epoch is below `2^64`.
        (getCurrentEpoch state).toNat + 1 < 2 ^ 64 ∧
        -- A span of historical roots holds no epoch.
        preset.SLOTS_PER_HISTORICAL_ROOT / preset.SLOTS_PER_EPOCH = 0) ∨
      -- Or the error says that the list is full.
      (error = .historicalRootsFull preset.HISTORICAL_ROOTS_LIMIT.toNat ∧
        -- In that case the next epoch is below `2^64`.
        (getCurrentEpoch state).toNat + 1 < 2 ^ 64 ∧
        -- The next epoch starts a span.
        ((getCurrentEpoch state).toNat + 1) %
          (preset.SLOTS_PER_HISTORICAL_ROOT / preset.SLOTS_PER_EPOCH).toNat = 0 ∧
        -- The list holds at least the limit of historical roots.
        preset.HISTORICAL_ROOTS_LIMIT.toNat ≤ state.historicalRoots.data.size) := by
  by_cases fits : (getCurrentEpoch state).toNat + 1 < 2 ^ 64
  · have noOverflow : ¬ (getCurrentEpoch state).toNat + 1 = 2 ^ 64 := by omega
    obtain ⟨nextEpoch, next, sum⟩ := addChecked_getCurrentEpoch_one_ok fits
    have boundary := nextEpoch_span_iff (preset := preset) sum
    simp only [processHistoricalRootsUpdate, next, liftAccessor, liftArith, Except.mapError, bind,
      Except.bind]
    by_cases zero : preset.SLOTS_PER_HISTORICAL_ROOT / preset.SLOTS_PER_EPOCH = 0
    · simp [zero, noOverflow, fits, eq_comm, throw, throwThe, MonadExceptOf.throw]
    by_cases span : nextEpoch % (preset.SLOTS_PER_HISTORICAL_ROOT / preset.SLOTS_PER_EPOCH) = 0
    · haveI := spanLength_pos sum span
      obtain ⟨root, rooted⟩ :=
        SszType.hashTreeRoot_total
          (SszType.sized_of_countsBounded rfl
            (HistoricalBatch.mk state.blockRoots state.stateRoots))
      simp only [zero, span, ↓reduceIte, boundary.mp span, liftSsz, rooted, Except.mapError,
        noOverflow, fits, and_false, true_and, false_or]
      cases appended : appendHistoricalRoot state.historicalRoots root with
      | error fault =>
        obtain ⟨full, rfl⟩ := appendHistoricalRoot_eq_error_iff.mp appended
        simp [full, eq_comm]
      | ok roots =>
        have room := (appendHistoricalRoot_ok_iff.mp appended).1
        simp [pure, Except.pure]
        omega
    · simp only [zero, span, ↓reduceIte, pure, Except.pure, reduceCtorEq, false_iff, not_or,
        not_and]
      exact ⟨fun _ => noOverflow, fun _ _ none => none,
        fun _ _ inSpan => absurd (boundary.mpr inSpan) span⟩
  · have overflow : (getCurrentEpoch state).toNat + 1 = 2 ^ 64 := by
      have := (getCurrentEpoch state).toNat_lt
      omega
    unfold processHistoricalRootsUpdate
    rw [liftAccessor_liftArith_addChecked_one_error overflow]
    simp [bind, Except.bind, overflow, eq_comm]

/-- From Capella, a successful update of the historical summaries changes only them. -/
theorem processHistoricalSummariesUpdate_eq
    -- The fork is Capella or later.
    {capella : .shapella ≤ fork}
    -- The update of the historical summaries takes `state` to `after`.
    (computed : processHistoricalSummariesUpdate state capella = .ok after) :
    -- The next epoch fits in 64 bits.
    (getCurrentEpoch state).toNat + 1 < 2 ^ 64 ∧
      -- A span of slots has at least one epoch.
      preset.SLOTS_PER_HISTORICAL_ROOT / preset.SLOTS_PER_EPOCH ≠ 0 ∧
      -- The rest depends on whether the next epoch starts a span of slots.
      if ((getCurrentEpoch state).toNat + 1) %
          (preset.SLOTS_PER_HISTORICAL_ROOT / preset.SLOTS_PER_EPOCH).toNat = 0 then
        -- The hash tree root of the block roots is `blocks`.
        ∃ blocks states, SszType.hashTreeRoot state.blockRoots = .ok blocks ∧
          -- The hash tree root of the state roots is `states`.
          SszType.hashTreeRoot state.stateRoots = .ok states ∧
          -- One summary joins the list, with the root of the block roots, then of the state roots.
          (after.historicalSummaries capella).data =
            (state.historicalSummaries capella).data.push
              { blockSummaryRoot := blocks, stateSummaryRoot := states } ∧
          -- Apart from the summaries, the state is unchanged.
          { after with historicalSummaries := state.historicalSummaries } = state
      -- Otherwise the state is unchanged.
      else after = state := by
  cases next : addChecked (getCurrentEpoch state) 1 with
  | error fault =>
    simp [processHistoricalSummariesUpdate, next, liftAccessor, liftArith, Except.mapError, bind,
      Except.bind] at computed
  | ok nextEpoch =>
    obtain ⟨fits, sum⟩ := addChecked_ok_iff.mp next
    have boundary := nextEpoch_span_iff (preset := preset) (by simpa using sum)
    simp only [processHistoricalSummariesUpdate, next, liftAccessor, liftArith, Except.mapError,
      bind, Except.bind] at computed
    -- A span of no epoch fails, so the step succeeds only with a span of some epoch.
    split at computed
    · cases computed
    rename_i span
    refine ⟨by simpa using fits, span, ?_⟩
    split at computed
    · rename_i span
      simp only [boundary.mp span, ↓reduceIte]
      cases blocksRooted : SszType.hashTreeRoot state.blockRoots with
      | error fault => simp [liftSsz, blocksRooted, Except.mapError] at computed
      | ok blocks =>
        cases statesRooted : SszType.hashTreeRoot state.stateRoots with
        | error fault => simp [liftSsz, blocksRooted, statesRooted, Except.mapError] at computed
        | ok states =>
          simp only [liftSsz, blocksRooted, statesRooted, Except.mapError] at computed
          split at computed
          · simp only [pure, Except.pure, Except.ok.injEq] at computed
            subst computed
            exact ⟨blocks, states, rfl, rfl, rfl, rfl⟩
          · simp [throw, throwThe, MonadExceptOf.throw] at computed
    · rename_i span
      simp only [mt boundary.mpr span, ↓reduceIte]
      simpa [pure, Except.pure] using computed.symm

/-- From Capella, the update of the historical summaries changes only those summaries. -/
theorem processHistoricalSummariesUpdate_frame {capella : .shapella ≤ fork}
    (computed : processHistoricalSummariesUpdate state capella = .ok after) :
    after = { state with historicalSummaries := after.historicalSummaries } := by
  obtain ⟨-, -, written⟩ := processHistoricalSummariesUpdate_eq computed
  split at written
  · obtain ⟨_, _, -, -, -, kept⟩ := written
    exact congrArg ({ · with historicalSummaries := after.historicalSummaries }) kept
  · subst written
    rfl

/-- From Capella, the update of the historical summaries fails exactly in three cases. -/
theorem processHistoricalSummariesUpdate_eq_error_iff
    -- The fork is Capella or later.
    {capella : .shapella ≤ fork}
    {error : TransitionError} :
    -- The update fails with `error` exactly in one of three cases.
    processHistoricalSummariesUpdate state capella = .error error ↔
      -- The error is an overflow.
      (error = .accessor (.arith .overflow) ∧
        -- In that case the next epoch is `2^64`.
        (getCurrentEpoch state).toNat + 1 = 2 ^ 64) ∨
      -- Or the error is a division by zero.
      (error = .accessor (.arith .divisionByZero) ∧
        -- In that case the next epoch is below `2^64`.
        (getCurrentEpoch state).toNat + 1 < 2 ^ 64 ∧
        -- A span of historical roots holds no epoch.
        preset.SLOTS_PER_HISTORICAL_ROOT / preset.SLOTS_PER_EPOCH = 0) ∨
      -- Or the error says that the list is full.
      (error = .historicalSummariesFull preset.HISTORICAL_ROOTS_LIMIT.toNat ∧
        -- In that case the next epoch is below `2^64`.
        (getCurrentEpoch state).toNat + 1 < 2 ^ 64 ∧
        -- The next epoch starts a span.
        ((getCurrentEpoch state).toNat + 1) %
          (preset.SLOTS_PER_HISTORICAL_ROOT / preset.SLOTS_PER_EPOCH).toNat = 0 ∧
        -- The list holds at least the limit of historical roots.
        preset.HISTORICAL_ROOTS_LIMIT.toNat ≤ (state.historicalSummaries capella).data.size) := by
  by_cases fits : (getCurrentEpoch state).toNat + 1 < 2 ^ 64
  · have noOverflow : ¬ (getCurrentEpoch state).toNat + 1 = 2 ^ 64 := by omega
    obtain ⟨nextEpoch, next, sum⟩ := addChecked_getCurrentEpoch_one_ok fits
    have boundary := nextEpoch_span_iff (preset := preset) sum
    simp only [processHistoricalSummariesUpdate, next, liftAccessor, liftArith, Except.mapError,
      bind, Except.bind]
    by_cases zero : preset.SLOTS_PER_HISTORICAL_ROOT / preset.SLOTS_PER_EPOCH = 0
    · simp [zero, noOverflow, fits, eq_comm, throw, throwThe, MonadExceptOf.throw]
    by_cases span : nextEpoch % (preset.SLOTS_PER_HISTORICAL_ROOT / preset.SLOTS_PER_EPOCH) = 0
    · haveI := spanLength_pos sum span
      obtain ⟨blocks, blocksRooted⟩ :=
        SszType.hashTreeRoot_total (SszType.sized_of_countsBounded rfl state.blockRoots)
      obtain ⟨states, statesRooted⟩ :=
        SszType.hashTreeRoot_total (SszType.sized_of_countsBounded rfl state.stateRoots)
      simp only [zero, span, ↓reduceIte, boundary.mp span, liftSsz, blocksRooted, statesRooted,
        Except.mapError, noOverflow, fits, and_false, true_and, false_or]
      split
      · rename_i room
        simp [pure, Except.pure]
        omega
      · rename_i full
        simp [throw, throwThe, MonadExceptOf.throw, eq_comm]
        omega
    · simp only [zero, span, ↓reduceIte, pure, Except.pure, reduceCtorEq, false_iff, not_or,
        not_and]
      exact ⟨fun _ => noOverflow, fun _ _ none => none,
        fun _ _ inSpan => absurd (boundary.mpr inSpan) span⟩
  · have overflow : (getCurrentEpoch state).toNat + 1 = 2 ^ 64 := by
      have := (getCurrentEpoch state).toNat_lt
      omega
    unfold processHistoricalSummariesUpdate
    rw [liftAccessor_liftArith_addChecked_one_error overflow]
    simp [bind, Except.bind, overflow, eq_comm]

/-! ## Hysteresis after the update of the effective balances -/

/-- The effective balances lie within the bands of hysteresis around the balances.

Below its largest value, an effective balance has a balance at most the upward band above it.

Every effective balance is at most the downward band above its balance.

Both hold right after an epoch transition, before any block. -/
structure Hysteresis (state : BeaconState preset fork) : Prop where
  up : ∀ (position : Nat) (validator : Validator) (balance : Gwei),
    state.validators.data[position]? = some validator →
    state.balances.data[position]? = some balance →
    validator.effectiveBalance < maxEffectiveBalanceAtFork preset fork validator →
    balance.toNat ≤ validator.effectiveBalance.toNat + preset.upwardBand
  down : ∀ (position : Nat) (validator : Validator) (balance : Gwei),
    state.validators.data[position]? = some validator →
    state.balances.data[position]? = some balance →
    validator.effectiveBalance.toNat ≤ balance.toNat + preset.downwardBand

/-- The hysteresis carries over to a state with the same validators and the same balances.

The largest effective balance of each validator must be the same at both forks. -/
theorem Hysteresis.of_data {other : Fork} {next : BeaconState preset other}
    (holds : Hysteresis state) (validators : next.validators.data = state.validators.data)
    (balances : next.balances.data = state.balances.data)
    (largest : ∀ validator, maxEffectiveBalanceAtFork preset other validator =
      maxEffectiveBalanceAtFork preset fork validator) :
    Hysteresis next where
  up position validator balance found read below := by
    rw [validators] at found
    rw [balances] at read
    rw [largest] at below
    exact holds.up position validator balance found read below
  down position validator balance found read := by
    rw [validators] at found
    rw [balances] at read
    exact holds.down position validator balance found read

/-- Both bands of hysteresis at one position. -/
private def HysteresisAt (state : BeaconState preset fork) (position : Nat) : Prop :=
  ∀ (validator : Validator) (balance : Gwei),
    state.validators.data[position]? = some validator →
    state.balances.data[position]? = some balance →
    (validator.effectiveBalance < maxEffectiveBalanceAtFork preset fork validator →
      balance.toNat ≤ validator.effectiveBalance.toNat + preset.upwardBand) ∧
    validator.effectiveBalance.toNat ≤ balance.toNat + preset.downwardBand

/-- The update of one effective balance puts it within the bands of its balance.

It keeps the bands at every other position, since it changes no balance and no other validator.
-/
private theorem updateEffectiveBalance_hysteresisAt (bands : preset.IncrementWithinUpwardBand)
    {index : Nat} (computed : updateEffectiveBalance state index = .ok after) :
    HysteresisAt after index ∧
      ∀ position, HysteresisAt state position → HysteresisAt after position := by
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, found, balance, read, effectiveBalance, updated, set⟩ := computed
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have read := getBalanceAt_eq_ok_iff.mp read
  -- The updated position holds the new effective balance and the balance it was computed from.
  have fresh : HysteresisAt (state.putValidator index inside
      { validator with effectiveBalance := effectiveBalance }) index := by
    intro written current seen kept
    simp only [BeaconState.putValidator, RootedForkList.data_set, Array.getElem?_set_self,
      Option.some.injEq] at seen kept
    rw [read, Option.some.injEq] at kept
    subst seen kept
    refine ⟨fun below => ?_, updatedEffectiveBalance_le_add updated⟩
    rcases updatedEffectiveBalance_band bands updated with within | capped
    · exact within
    · exact absurd capped (UInt64.not_le.mpr below)
  refine ⟨fresh, fun position holds => ?_⟩
  by_cases same : index = position
  · subst same
    exact fresh
  · intro written current seen kept
    simp only [BeaconState.putValidator, RootedForkList.data_set, Array.getElem?_set, same,
      ↓reduceIte] at seen kept
    exact holds written current seen kept

/-- After the update of the effective balances, each lies within the bands of its balance. -/
theorem processEffectiveBalanceUpdates_hysteresis (bands : preset.IncrementWithinUpwardBand)
    (computed : processEffectiveBalanceUpdates state = .ok after) : Hysteresis after := by
  have sizes := sameSizes_processEffectiveBalanceUpdates computed
  unfold processEffectiveBalanceUpdates at computed
  obtain ⟨-, steps⟩ := foldlM_ok_steps
    (fun first second => ∀ position, HysteresisAt first position → HysteresisAt second position)
    (fun _ _ => id) (fun one two position holds => two position (one position holds))
    (fun _ _ _ step => (updateEffectiveBalance_hysteresisAt bands step).2) computed
  have within (position : Nat) : HysteresisAt after position := by
    intro validator balance found read
    have inside : position < state.validators.data.size := by
      rw [← sizes.1]
      exact (Array.getElem?_eq_some_iff.mp found).1
    obtain ⟨_, next, _, step, kept⟩ := steps position (by simpa using inside)
    rw [List.getElem_range] at step
    exact kept position (updateEffectiveBalance_hysteresisAt bands step).1 validator balance
      found read
  exact ⟨fun position validator balance found read =>
      (within position validator balance found read).1,
    fun position validator balance found read => (within position validator balance found read).2⟩

end EthLib.Consensus
