module

public import EthLib.Consensus.Proofs.Transition.EpochUpdates
public import EthLib.Consensus.Proofs.Transition.Totality.Bound

/-!
# Proofs: the slashing penalties of an epoch succeed

The step sums the slashed balances of the recent epochs, and scales the sum by a multiplier.

Each sum and each product is checked, so large amounts can make the step fail.

The step succeeds when the sums and the effective balances are small enough.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {state : BeaconState preset fork}

/-- A state has the registry, the slot and the sizes of another.

The fold needs this invariant forward, from the start, before any step is known to succeed. -/
private def Kept (state current : BeaconState preset fork) : Prop :=
  current.validators = state.validators ∧ current.slot = state.slot ∧ SameSizes state current

/-- Lowering a balance at a position of the registry succeeds and keeps the state. -/
private theorem decreaseBalance_kept {current : BeaconState preset fork}
    (matched : BalancesMatch state) (kept : Kept state current) {index : Nat}
    (lt : index < state.validators.data.size) (penalty : Gwei) :
    ∃ after, decreaseBalance current index.toUInt64 penalty = .ok after ∧ Kept state after := by
  have inside : index.toUInt64.toNat < current.balances.data.size := by
    rw [kept.2.2.2, matched]
    exact Nat.lt_of_le_of_lt UInt64.toNat_ofNat_le lt
  refine ⟨_, decreaseBalance_eq_ok_iff.mpr ⟨inside, rfl⟩, ?_⟩
  exact ⟨kept.1, kept.2.1, by simp [SameSizes, BeaconState.putBalance, kept.2.2.1, kept.2.2.2]⟩

/-- Both penalty steps read the index, the validator and its due epoch, and each read succeeds. -/
private theorem penalty_reads
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The current epoch plus half the length of the slashings vector is below `2^64`.
    (halfway : (getCurrentEpoch state).toNat +
      (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat < 2 ^ 64)
    -- The current state has the registry of `state`.
    {current : BeaconState preset fork} (validators : current.validators = state.validators)
    -- The current state has the slot of `state`.
    (slot : current.slot = state.slot)
    -- The index is a position of the registry.
    {index : Nat} (lt : index < state.validators.data.size) :
    -- The index reads as a 64-bit validator index.
    liftAccessor (liftArith (ofNatChecked index)) = .ok index.toUInt64 ∧
      -- The validator at the index reads as that of `state`.
      liftAccessor (getValidatorAt current index) = .ok state.validators.data[index] ∧
      -- The due epoch is the current epoch plus half the length of the slashings vector.
      liftAccessor (liftArith (addChecked (getCurrentEpoch current)
        (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2))) =
        .ok (getCurrentEpoch state + preset.EPOCHS_PER_SLASHINGS_VECTOR / 2) := by
  have indexOk : liftAccessor (liftArith (ofNatChecked index)) = .ok index.toUInt64 := by
    rw [ofNatChecked_of_lt (Nat.lt_of_lt_of_le lt
      (Nat.le_trans within (Nat.le_of_lt preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt)))]
    rfl
  have epoch : getCurrentEpoch current = getCurrentEpoch state := by
    unfold getCurrentEpoch
    rw [slot]
  have read : liftAccessor (getValidatorAt current index) =
      .ok state.validators.data[index] := by
    rw [getValidatorAt_eq_ok_iff.mpr (by rw [validators, Array.getElem?_eq_getElem lt])]
    rfl
  have due : liftAccessor (liftArith (addChecked (getCurrentEpoch current)
      (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2))) =
      .ok (getCurrentEpoch state + preset.EPOCHS_PER_SLASHINGS_VECTOR / 2) := by
    rw [epoch, addChecked_of_lt halfway]; rfl
  exact ⟨indexOk, read, due⟩

/-- The penalty step from Electra succeeds at an index when its divisors and products fit. -/
private theorem applySlashingPenaltyElectra_exists_ok
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The registry holds one balance for each validator.
    (matched : BalancesMatch state)
    -- The increment of the effective balance is not zero.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The penalty per increment.
    (perIncrement : Gwei)
    -- The current epoch plus half the length of the slashings vector is below `2^64`.
    (halfway : (getCurrentEpoch state).toNat +
      (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat < 2 ^ 64)
    -- The penalty per increment, times each effective balance in increments, is below `2^64`.
    (fits : ∀ validator ∈ state.validators.data, perIncrement.toNat *
      (validator.effectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT).toNat < 2 ^ 64)
    -- The current state has the starting registry, slot and sizes.
    {current : BeaconState preset fork} (kept : Kept state current) {index : Nat}
    -- The index is a position of the registry.
    (lt : index < state.validators.data.size) :
    -- The penalty step succeeds.
    ∃ after, applySlashingPenaltyElectra current perIncrement index = .ok after ∧
      -- The result has the starting registry, slot and sizes.
      Kept state after := by
  obtain ⟨indexOk, read, due⟩ := penalty_reads within halfway kept.1 kept.2.1 lt
  unfold applySlashingPenaltyElectra
  rw [read]
  simp only [bind, Except.bind]
  by_cases isSlashed : state.validators.data[index].slashed = true
  · simp only [isSlashed, ↓reduceIte]
    rw [due]
    simp only
    by_cases isDue : getCurrentEpoch state + preset.EPOCHS_PER_SLASHINGS_VECTOR / 2 =
        state.validators.data[index].withdrawableEpoch
    · simp only [isDue, ↓reduceIte]
      rw [divChecked_ok_iff.mpr ⟨increment, UInt64.toNat_div _ _⟩]
      simp only
      have product := fits _ (Array.getElem_mem lt)
      have penalty : liftAccessor (liftArith (mulChecked perIncrement
          (state.validators.data[index].effectiveBalance /
            preset.EFFECTIVE_BALANCE_INCREMENT))) = .ok (perIncrement *
          (state.validators.data[index].effectiveBalance /
            preset.EFFECTIVE_BALANCE_INCREMENT)) := by
        rw [mulChecked_of_lt product]; rfl
      rw [penalty, indexOk]
      obtain ⟨after, lowered, kept'⟩ := decreaseBalance_kept matched kept lt
        (perIncrement * (state.validators.data[index].effectiveBalance /
          preset.EFFECTIVE_BALANCE_INCREMENT))
      exact ⟨after, liftAccessor_ok.mpr lowered, kept'⟩
    · simp only [isDue, ↓reduceIte]
      exact ⟨current, rfl, kept⟩
  · simp only [isSlashed]
    exact ⟨current, rfl, kept⟩

/-- The penalty step before Electra succeeds at an index when its divisors and products fit. -/
private theorem applySlashingPenalty_exists_ok
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The registry holds one balance for each validator.
    (matched : BalancesMatch state)
    -- The increment of the effective balance is not zero.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The total active balance, which is not zero, and the adjusted slashed sum.
    (total adjusted : Gwei) (positive : total ≠ 0)
    -- The current epoch plus half the length of the slashings vector is below `2^64`.
    (halfway : (getCurrentEpoch state).toNat +
      (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat < 2 ^ 64)
    -- The numerator of each validator is below `2^64`.
    (numeratorFits : ∀ validator ∈ state.validators.data,
      (validator.effectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT).toNat * adjusted.toNat <
        2 ^ 64)
    -- So is the penalty: that numerator over the active balance, times the increment.
    (penaltyFits : ∀ validator ∈ state.validators.data,
      ((validator.effectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT).toNat * adjusted.toNat /
        total.toNat) * preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 64)
    -- The current state has the starting registry, slot and sizes.
    {current : BeaconState preset fork} (kept : Kept state current) {index : Nat}
    -- The index is a position of the registry.
    (lt : index < state.validators.data.size) :
    -- The penalty step succeeds.
    ∃ after, applySlashingPenalty current total adjusted index = .ok after ∧
      -- The result has the starting registry, slot and sizes.
      Kept state after := by
  obtain ⟨indexOk, read, due⟩ := penalty_reads within halfway kept.1 kept.2.1 lt
  unfold applySlashingPenalty
  rw [read]
  simp only [bind, Except.bind]
  by_cases isSlashed : state.validators.data[index].slashed = true
  · simp only [isSlashed, ↓reduceIte]
    rw [due]
    simp only
    by_cases isDue : getCurrentEpoch state + preset.EPOCHS_PER_SLASHINGS_VECTOR / 2 =
        state.validators.data[index].withdrawableEpoch
    · simp only [isDue, ↓reduceIte]
      have first := numeratorFits _ (Array.getElem_mem lt)
      have second := penaltyFits _ (Array.getElem_mem lt)
      rw [divChecked_ok_iff.mpr ⟨increment, UInt64.toNat_div _ _⟩]
      simp only
      have numerator : liftAccessor (liftArith (mulChecked
          (state.validators.data[index].effectiveBalance /
            preset.EFFECTIVE_BALANCE_INCREMENT) adjusted)) = .ok
          ((state.validators.data[index].effectiveBalance /
            preset.EFFECTIVE_BALANCE_INCREMENT) * adjusted) := by
        rw [mulChecked_of_lt first]; rfl
      rw [numerator]
      simp only
      rw [divChecked_ok_iff.mpr ⟨positive, UInt64.toNat_div _ _⟩]
      simp only
      have penalty : liftAccessor (liftArith (mulChecked
          (((state.validators.data[index].effectiveBalance /
            preset.EFFECTIVE_BALANCE_INCREMENT) * adjusted) / total)
          preset.EFFECTIVE_BALANCE_INCREMENT)) = .ok
          ((((state.validators.data[index].effectiveBalance /
            preset.EFFECTIVE_BALANCE_INCREMENT) * adjusted) / total) *
            preset.EFFECTIVE_BALANCE_INCREMENT) := by
        rw [mulChecked_of_lt (by
          rw [UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt first]
          exact second)]
        rfl
      rw [penalty, indexOk]
      obtain ⟨after, lowered, kept'⟩ := decreaseBalance_kept matched kept lt
        ((((state.validators.data[index].effectiveBalance /
            preset.EFFECTIVE_BALANCE_INCREMENT) * adjusted) / total) *
            preset.EFFECTIVE_BALANCE_INCREMENT)
      exact ⟨after, liftAccessor_ok.mpr lowered, kept'⟩
    · simp only [isDue]
      exact ⟨current, rfl, kept⟩
  · simp only [isSlashed]
    exact ⟨current, rfl, kept⟩

/-- The slashing penalties of an epoch succeed when every sum and product fits in 64 bits. -/
theorem processSlashings_total
    -- The divisors of the preset are positive, as each step divides by the increment.
    (divisors : preset.DivisorsPositive)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The registry holds one balance for each validator.
    (matched : BalancesMatch state)
    -- The sum of the effective balances is below 2^64 Gwei.
    (summed : effectiveBalanceSum state < 2 ^ 64)
    -- Each effective balance is below 2^63 Gwei, at every fork.
    (effective : ∀ validator ∈ state.validators.data, validator.effectiveBalance.toNat < 2 ^ 63)
    -- The sum of the slashed balances of the recent epochs fits.
    (fits : slashedBalanceSum state < 2 ^ 64)
    -- So does its value scaled by the multiplier.
    (slashed : slashedBalanceSum state *
      (parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER.toNat < 2 ^ 64)
    -- The current epoch plus half the length of the slashings vector is below 2^64.
    (halfway : (getCurrentEpoch state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      2 ^ 64)
    -- Before Electra, each effective balance in increments times the effective sum fits.
    (product : fork < .pectra → ∀ validator ∈ state.validators.data,
      (validator.effectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT).toNat *
        effectiveBalanceSum state < 2 ^ 64) :
    -- The slashing penalties succeed.
    ∃ after, processSlashings state = .ok after := by
  -- Each slashed validator halfway to its withdrawal loses a share of the scaled sum.
  --
  -- Before Electra the step multiplies the effective balance in increments by the capped sum.
  --
  -- That sum is at most the total active balance: one increment, or at most the effective sum.
  --
  -- The step also sums the active effective balances.
  obtain ⟨total, totalOk, incLe, totalCases⟩ := getTotalActiveBalance_exists_ok within summed
  obtain ⟨sum, sumOk, sumVal⟩ := foldlM_addChecked_exists_ok state.slashings.elements.toList 0
    (by simpa [slashedBalanceSum] using fits)
  have sumOk' : slashingsSum state = .ok sum := by
    unfold slashingsSum
    rw [sumOk]
    rfl
  have product' : (sum * (parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER).toNat =
      sum.toNat * (parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt]
    rw [sumVal]
    simpa [slashedBalanceSum] using slashed
  have mulOk : liftAccessor (liftArith (mulChecked sum
      (parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER)) =
      .ok (sum * (parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER) := by
    rw [mulChecked_of_lt (by rw [sumVal]; simpa [slashedBalanceSum] using slashed)]
    rfl
  have totalOk' : liftAccessor (getTotalActiveBalance state) = .ok total := by
    rw [totalOk]
    rfl
  unfold processSlashings
  simp only [bind, Except.bind, totalOk', sumOk', mulOk]
  generalize sum * (parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER = scaled
  have minLe : (min scaled total).toNat ≤ total.toNat :=
    UInt64.le_iff_toNat_le.mp (by
      rw [UInt64.min_def]
      split
      · assumption
      · exact UInt64.le_refl _)
  -- Before Electra, the step divides by the increment only for a due validator.
  --
  -- From Electra, it also divides the active balance by the increment, before any penalty.
  --
  -- The theorem asks for positive divisors to cover both.
  have incPos : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.pos_of_ne_zero fun zero => divisors.increment (UInt64.toNat_inj.mp zero)
  have incLe' : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ total.toNat :=
    UInt64.le_iff_toNat_le.mp incLe
  -- The active balance is at least one increment, so it is positive too.
  have totalPos : total ≠ 0 := fun zero => by
    rw [zero, UInt64.toNat_zero] at incLe'
    omega
  have quotient : ∀ validator : Validator,
      (validator.effectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT).toNat *
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ validator.effectiveBalance.toNat := by
    intro validator
    rw [UInt64.toNat_div]
    exact Nat.div_mul_le_self _ _
  by_cases electra : Fork.pectra ≤ fork
  · simp only [electra, ↓reduceIte]
    obtain ⟨quotientValue, quotientOk⟩ : ∃ r, divChecked total
        preset.EFFECTIVE_BALANCE_INCREMENT = .ok r :=
      ⟨_, divChecked_ok_iff.mpr ⟨divisors.increment, UInt64.toNat_div _ _⟩⟩
    have rValue := (divChecked_ok_iff.mp quotientOk).2
    have rPos : 0 < quotientValue.toNat := by
      rw [rValue]
      exact Nat.div_pos incLe' incPos
    obtain ⟨perIncrement, perOk⟩ : ∃ c, divChecked (min scaled total) quotientValue = .ok c :=
      ⟨_, divChecked_ok_iff.mpr ⟨fun zero => by simp [zero] at rPos, UInt64.toNat_div _ _⟩⟩
    have cValue := (divChecked_ok_iff.mp perOk).2
    simp only [quotientOk, perOk, liftArith, Except.mapError, liftAccessor]
    have small : perIncrement.toNat < 2 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
      have above : total.toNat < preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
          (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1) :=
        Nat.lt_mul_div_succ _ incPos
      have times : perIncrement.toNat * quotientValue.toNat ≤ (min scaled total).toNat := by
        rw [cValue]
        exact Nat.div_mul_le_self _ _
      rw [← rValue] at above
      have grow : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * (quotientValue.toNat + 1) =
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat * quotientValue.toNat +
            preset.EFFECTIVE_BALANCE_INCREMENT.toNat := Nat.mul_succ _ _
      have atLeast : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat * quotientValue.toNat :=
        Nat.le_mul_of_pos_right _ rPos
      have double : 2 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat * quotientValue.toNat =
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat * quotientValue.toNat +
            preset.EFFECTIVE_BALANCE_INCREMENT.toNat * quotientValue.toNat := by
        rw [Nat.mul_assoc, Nat.two_mul]
      refine Nat.lt_of_mul_lt_mul_right (a := quotientValue.toNat) ?_
      omega
    refine foldlM_exists_ok_of_invariant (Kept state) (fun current index member kept => ?_)
      state ⟨rfl, rfl, SameSizes.refl state⟩
    refine applySlashingPenaltyElectra_exists_ok within matched divisors.increment perIncrement
      halfway (fun validator member => ?_) kept (List.mem_range.mp member)
    have := quotient validator
    have := effective validator member
    have : perIncrement.toNat * (validator.effectiveBalance /
        preset.EFFECTIVE_BALANCE_INCREMENT).toNat ≤
        (2 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat) * (validator.effectiveBalance /
          preset.EFFECTIVE_BALANCE_INCREMENT).toNat :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt small)
    have double : 2 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat * (validator.effectiveBalance /
        preset.EFFECTIVE_BALANCE_INCREMENT).toNat = 2 * ((validator.effectiveBalance /
          preset.EFFECTIVE_BALANCE_INCREMENT).toNat *
            preset.EFFECTIVE_BALANCE_INCREMENT.toNat) := by
      rw [Nat.mul_assoc, Nat.mul_comm preset.EFFECTIVE_BALANCE_INCREMENT.toNat]
    omega
  · have before : fork < Fork.pectra := Nat.lt_of_not_le electra
    simp only [electra, ↓reduceIte]
    refine foldlM_exists_ok_of_invariant (Kept state) (fun current index member kept => ?_)
      state ⟨rfl, rfl, SameSizes.refl state⟩
    refine applySlashingPenalty_exists_ok within matched divisors.increment total
      (min scaled total) totalPos halfway (fun validator member => ?_) (fun validator member => ?_)
      kept (List.mem_range.mp member)
    · have times : (validator.effectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT).toNat *
          (min scaled total).toNat ≤ (validator.effectiveBalance /
            preset.EFFECTIVE_BALANCE_INCREMENT).toNat * total.toNat :=
        Nat.mul_le_mul_left _ minLe
      have := quotient validator
      have := effective validator member
      rcases totalCases with same | bounded
      · have same' : (validator.effectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT).toNat *
            total.toNat = (validator.effectiveBalance /
              preset.EFFECTIVE_BALANCE_INCREMENT).toNat *
              preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by rw [same]
        omega
      · have := product before validator member
        have : (validator.effectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT).toNat *
            total.toNat ≤ (validator.effectiveBalance /
              preset.EFFECTIVE_BALANCE_INCREMENT).toNat * effectiveBalanceSum state :=
          Nat.mul_le_mul_left _ bounded
        omega
    · have times : (validator.effectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT).toNat *
          (min scaled total).toNat ≤ total.toNat * (validator.effectiveBalance /
            preset.EFFECTIVE_BALANCE_INCREMENT).toNat := by
        rw [Nat.mul_comm total.toNat]
        exact Nat.mul_le_mul_left _ minLe
      have share := Nat.div_le_of_le_mul times
      have := quotient validator
      have := effective validator member
      have := Nat.mul_le_mul_right preset.EFFECTIVE_BALANCE_INCREMENT.toNat share
      omega

end EthLib.Consensus
