module

public import EthLib.Consensus.Proofs.DirectSafety.IntervalFunding
import Batteries.Data.UInt

/-!
# Churn envelopes that hold at Gloas

From Gloas, the churns of exits, consolidations and deposits follow [EIP-8061].

The exit churn has no cap, and the consolidation churn is its own share of the total.

Each envelope here takes a flag: without it, it is the Electra envelope of [EIP-7251].

With it, it is the larger of the Electra envelope and the envelope of EIP-8061.

So an envelope with the flag bounds the churn of every fork from Electra on.

[EIP-7251]: https://eips.ethereum.org/EIPS/eip-7251#consensus-layer-1
[EIP-8061]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8061.md#churn-computations
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Uint64

variable {preset : Preset} {config : Config}

namespace Apriori

/-- The consolidation part `C T` of the balance churn.

It is the consolidation churn of EIP-7251, with `delta T` in place of the balance churn.

Both parts grow with `delta`, so each is an upper envelope of its churn in the specification. -/
def consolidationChurn (preset : Preset) (config : Config) (total : Nat) : Nat :=
  balanceChurn preset config total - activationExitChurn preset config total

/-- An upper envelope of the Gloas exit churn, in Gwei, at an active stake `T`.

It rounds the share of the stake down to an increment, then takes the minimum if larger.

The exit churn of EIP-8061 takes the larger value first and rounds after, so it is at most this. -/
def gloasExitChurn (preset : Preset) (config : Config) (total : Nat) : Nat :=
  max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
    (total / config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat)

/-- The Gloas consolidation churn at an active stake `T`, in Gwei.

It is the share of the stake of EIP-8061, rounded down to an increment. -/
def gloasConsolidationChurn (preset : Preset) (config : Config) (total : Nat) : Nat :=
  total / config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat /
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.EFFECTIVE_BALANCE_INCREMENT.toNat

/-- The exit churn envelope at an active stake `T`, with or without Gloas. -/
def exitChurnFor (preset : Preset) (config : Config) (gloas : Bool) (total : Nat) : Nat :=
  -- With Gloas, the larger of the activation and exit churn and the Gloas exit churn.
  if gloas then max (activationExitChurn preset config total) (gloasExitChurn preset config total)
  -- Without it, the activation and exit churn of Electra.
  else activationExitChurn preset config total

/-- The consolidation churn envelope at an active stake `T`, with or without Gloas. -/
def consolidationChurnFor (preset : Preset) (config : Config) (gloas : Bool) (total : Nat) :
    Nat :=
  if gloas then
    max (consolidationChurn preset config total) (gloasConsolidationChurn preset config total)
  else consolidationChurn preset config total

/-- The activation churn envelope at an active stake `T`, with or without Gloas.

From Gloas the pending deposits take the exit churn, up to the activation cap of EIP-8061. -/
def activationChurnFor (preset : Preset) (config : Config) (gloas : Bool) (total : Nat) : Nat :=
  -- With Gloas, the larger of the activation and exit churn and the capped Gloas exit churn.
  if gloas then
    max (activationExitChurn preset config total)
      (min config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat
        (gloasExitChurn preset config total))
  -- Without it, the activation and exit churn of Electra.
  else activationExitChurn preset config total

/-- A cap on the exit churn at active stakes up to `T`, with or without Gloas.

Without Gloas it is the cap of the activation and exit churn, whatever the stake.

The Gloas exit churn has no cap, so with Gloas it also reads the Gloas envelope at `T`. -/
def exitCapFor (preset : Preset) (config : Config) (gloas : Bool) (total : Nat) : Nat :=
  if gloas then
    max config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat (gloasExitChurn preset config total)
  else config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat

/-- Without Gloas, the exit churn envelope is the activation and exit churn. -/
@[simp] theorem exitChurnFor_false (total : Nat) :
    exitChurnFor preset config false total = activationExitChurn preset config total := rfl

/-- Without Gloas, the consolidation churn envelope is the consolidation part of the churn. -/
@[simp] theorem consolidationChurnFor_false (total : Nat) :
    consolidationChurnFor preset config false total = consolidationChurn preset config total :=
  rfl

/-- Without Gloas, the activation churn envelope is the activation and exit churn. -/
@[simp] theorem activationChurnFor_false (total : Nat) :
    activationChurnFor preset config false total = activationExitChurn preset config total :=
  rfl

/-- Without Gloas, the exit cap is the cap of the activation and exit churn. -/
@[simp] theorem exitCapFor_false (total : Nat) :
    exitCapFor preset config false total = config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat :=
  rfl

/-! ## Monotonicity -/

/-- The Gloas exit churn envelope grows with the active stake. -/
theorem gloasExitChurn_mono {low high : Nat} (le : low ≤ high) :
    gloasExitChurn preset config low ≤ gloasExitChurn preset config high :=
  max_le_max_left _ (Nat.mul_le_mul_right _ (Nat.div_le_div_right (Nat.div_le_div_right le)))

/-- The Gloas consolidation churn grows with the active stake. -/
theorem gloasConsolidationChurn_mono {low high : Nat} (le : low ≤ high) :
    gloasConsolidationChurn preset config low ≤ gloasConsolidationChurn preset config high :=
  Nat.mul_le_mul_right _ (Nat.div_le_div_right (Nat.div_le_div_right le))

namespace Internal

/-- `C` does not decrease when the total active stake grows. -/
theorem consolidationChurn_mono {low high : Nat} (le : low ≤ high) :
    consolidationChurn preset config low ≤ consolidationChurn preset config high := by
  have churns : balanceChurn preset config low ≤ balanceChurn preset config high :=
    max_le_max_left _ (Nat.mul_le_mul_right _ (Nat.div_le_div_right (Nat.div_le_div_right le)))
  unfold consolidationChurn activationExitChurn
  omega

end Internal

/-- The exit churn envelope grows with the active stake. -/
theorem exitChurnFor_mono (gloas : Bool) {low high : Nat} (le : low ≤ high) :
    exitChurnFor preset config gloas low ≤ exitChurnFor preset config gloas high := by
  cases gloas
  · exact Internal.exit_churn_mono le
  · exact max_le_max (Internal.exit_churn_mono le) (gloasExitChurn_mono le)

/-- The consolidation churn envelope grows with the active stake. -/
theorem consolidationChurnFor_mono (gloas : Bool) {low high : Nat} (le : low ≤ high) :
    consolidationChurnFor preset config gloas low ≤
      consolidationChurnFor preset config gloas high := by
  cases gloas
  · exact Internal.consolidationChurn_mono le
  · exact max_le_max (Internal.consolidationChurn_mono le) (gloasConsolidationChurn_mono le)

/-- The activation churn envelope grows with the active stake. -/
theorem activationChurnFor_mono (gloas : Bool) {low high : Nat} (le : low ≤ high) :
    activationChurnFor preset config gloas low ≤ activationChurnFor preset config gloas high := by
  cases gloas
  · exact Internal.exit_churn_mono le
  · exact max_le_max (Internal.exit_churn_mono le) (min_le_min_left _ (gloasExitChurn_mono le))

/-- The exit cap grows with the active stake. -/
theorem exitCapFor_mono (gloas : Bool) {low high : Nat} (le : low ≤ high) :
    exitCapFor preset config gloas low ≤ exitCapFor preset config gloas high := by
  cases gloas
  · exact Nat.le_refl _
  · exact max_le_max_left _ (gloasExitChurn_mono le)

/-- The exit churn envelope is at most the exit cap at the same stake. -/
theorem exitChurnFor_le_exitCapFor (gloas : Bool) (total : Nat) :
    exitChurnFor preset config gloas total ≤ exitCapFor preset config gloas total := by
  cases gloas
  · exact min_le_left _ _
  · exact max_le_max_right _ (min_le_left _ _)

/-- The exit churn envelope with Gloas is at least the one without. -/
theorem exitChurnFor_false_le (gloas : Bool) (total : Nat) :
    exitChurnFor preset config false total ≤ exitChurnFor preset config gloas total := by
  cases gloas
  · exact Nat.le_refl _
  · exact le_max_left _ _

/-- The activation churn envelope is at most the exit churn envelope at the same stake. -/
theorem activationChurnFor_le_exitChurnFor (gloas : Bool) (total : Nat) :
    activationChurnFor preset config gloas total ≤ exitChurnFor preset config gloas total := by
  cases gloas
  · exact Nat.le_refl _
  · exact max_le_max_left _ (min_le_right _ _)

/-- The activation churn envelope with Gloas is at least the one without. -/
theorem activationChurnFor_false_le (gloas : Bool) (total : Nat) :
    activationChurnFor preset config false total ≤
      activationChurnFor preset config gloas total := by
  cases gloas
  · exact Nat.le_refl _
  · exact le_max_left _ _

/-- The consolidation envelope with Gloas is at least the one without. -/
theorem consolidationChurnFor_false_le (gloas : Bool) (total : Nat) :
    consolidationChurnFor preset config false total ≤
      consolidationChurnFor preset config gloas total := by
  cases gloas
  · exact Nat.le_refl _
  · exact le_max_left _ _

/-! ## The churns of a state -/

/-- A share raised to a least churn and rounded down is at most the share rounded, then raised. -/
private theorem round_max_le (least share increment : Nat) :
    max least share - max least share % increment ≤ max least (share / increment * increment) := by
  have split := Nat.div_add_mod share increment
  rcases Nat.le_total least share with low | high
  · rw [Nat.max_eq_right low, Nat.mul_comm]
    omega
  · rw [Nat.max_eq_left high]
    omega

/-- From Gloas, a state's exit churn is at most the Gloas envelope of its total active balance. -/
theorem exitChurnLimitAtFork_le_gloasExitChurn {fork : Fork} {s : BeaconState preset fork}
    (gloas : .glamsterdam ≤ fork) {total rate : Gwei}
    (read : getTotalActiveBalance s = .ok total)
    (computed : exitChurnLimitAtFork config s = .ok rate) :
    rate.toNat ≤ gloasExitChurn preset config total.toNat := by
  simp only [exitChurnLimitAtFork, gloas, ↓reduceIte] at computed
  obtain ⟨_, again, -, rfl⟩ := getExitChurnLimit_ok_iff.mp computed
  cases read.symm.trans again
  rw [toNat_roundToIncrement, UInt64.toNat_max, UInt64.toNat_div]
  exact round_max_le _ _ _

/-- A state's exit churn is at most the exit churn envelope of its total active balance.

The flag must be set from Gloas on. -/
theorem exitChurnLimitAtFork_le_exitChurnFor {fork : Fork} {s : BeaconState preset fork}
    {gloas : Bool} (flag : gloas = false → fork < .glamsterdam) {total rate : Gwei}
    (read : getTotalActiveBalance s = .ok total)
    (computed : exitChurnLimitAtFork config s = .ok rate) :
    rate.toNat ≤ exitChurnFor preset config gloas total.toNat := by
  by_cases late : .glamsterdam ≤ fork
  · -- From Gloas the flag is set, and the Gloas envelope is one side of the maximum.
    cases gloas
    · exact absurd (flag rfl) (Nat.not_lt_of_le late)
    · exact (exitChurnLimitAtFork_le_gloasExitChurn late read computed).trans (le_max_right _ _)
  · -- Before Gloas the churn is that of Electra, at most the envelope without the flag.
    exact (Internal.exit_rate_le_churn (Nat.lt_of_not_ge late) read computed).trans
      (exitChurnFor_false_le gloas _)

/-- From Gloas, a state's consolidation churn is the rounded share of its total active balance. -/
theorem consolidationChurnLimit_eq_gloasConsolidationChurn {fork : Fork}
    {s : BeaconState preset fork} (gloas : .glamsterdam ≤ fork) {total rate : Gwei}
    (read : getTotalActiveBalance s = .ok total)
    (computed : getConsolidationChurnLimit config s = .ok rate) :
    rate.toNat = gloasConsolidationChurn preset config total.toNat := by
  simp only [getConsolidationChurnLimit, gloas, ↓reduceIte, liftArith, bind_ok_iff,
    mapError_ok_iff, divChecked_ok_iff, read, pure, Except.pure, Except.ok.injEq,
    exists_eq_left'] at computed
  obtain ⟨share, ⟨-, value⟩, rfl⟩ := computed
  rw [toNat_roundToIncrement, value]
  unfold gloasConsolidationChurn
  have split := Nat.div_add_mod (total.toNat / config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat)
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  rw [Nat.mul_comm] at split
  omega

namespace Internal

/-- The consolidation churn of a state before Gloas is at most `C` of its total active balance.

It rounds the balance churn down to an increment, then takes off the activation and exit part.

`C` takes off the same part, but its balance churn rounds only the share. -/
theorem consolidationChurnLimit_le {f : Fork} {s : BeaconState preset f}
    (early : f < .glamsterdam) {total rate : Gwei} (read : getTotalActiveBalance s = .ok total)
    (computed : getConsolidationChurnLimit config s = .ok rate) :
    rate.toNat ≤ consolidationChurn preset config total.toNat := by
  -- The churn is computed, so its quotient is not 0.
  have quotient : config.CHURN_LIMIT_QUOTIENT ≠ 0 := by
    simp only [getConsolidationChurnLimit, show ¬ .glamsterdam ≤ f from Nat.not_le_of_lt early,
      ↓reduceIte, bind_ok_iff] at computed
    obtain ⟨_, balanceOk, -⟩ := computed
    obtain ⟨_, -, quotient, -⟩ := getBalanceChurnLimit_ok_iff.mp balanceOk
    exact quotient
  have wholeOk : getBalanceChurnLimit config s = .ok (roundToIncrement preset
      (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA (total / config.CHURN_LIMIT_QUOTIENT))) :=
    getBalanceChurnLimit_ok_iff.mpr ⟨total, read, quotient, rfl⟩
  have exitOk : getActivationExitChurnLimit config s = .ok
      (min config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT (roundToIncrement preset
        (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA (total / config.CHURN_LIMIT_QUOTIENT)))) := by
    simp [getActivationExitChurnLimit, wholeOk, bind, Except.bind, pure, Except.pure]
  have sum := getConsolidationChurnLimit_add early computed exitOk wholeOk
  rw [UInt64.toNat_min] at sum
  generalize hAmount : max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
    (total / config.CHURN_LIMIT_QUOTIENT) = amount at sum
  have value := congrArg UInt64.toNat hAmount
  rw [UInt64.toNat_max, UInt64.toNat_div] at value
  rw [toNat_roundToIncrement] at sum
  -- The rounded churn is at most the churn of the formula, which rounds only the share.
  have share := Nat.div_add_mod (total.toNat / config.CHURN_LIMIT_QUOTIENT.toNat)
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  have rounded : amount.toNat - amount.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
      balanceChurn preset config total.toNat := by
    unfold balanceChurn
    rw [← value, Nat.mul_comm (total.toNat / config.CHURN_LIMIT_QUOTIENT.toNat /
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat)]
    rcases Nat.le_total config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
      (total.toNat / config.CHURN_LIMIT_QUOTIENT.toNat) with low | high
    · rw [Nat.max_eq_right low]
      omega
    · rw [Nat.max_eq_left high]
      omega
  unfold consolidationChurn activationExitChurn
  omega

end Internal

/-- A state's consolidation churn is at most the consolidation envelope of its total stake.

The flag must be set from Gloas on. -/
theorem consolidationChurnLimit_le_consolidationChurnFor {fork : Fork}
    {s : BeaconState preset fork} {gloas : Bool} (flag : gloas = false → fork < .glamsterdam)
    {total rate : Gwei} (read : getTotalActiveBalance s = .ok total)
    (computed : getConsolidationChurnLimit config s = .ok rate) :
    rate.toNat ≤ consolidationChurnFor preset config gloas total.toNat := by
  by_cases late : .glamsterdam ≤ fork
  · -- From Gloas the flag is set, and the Gloas share is one side of the maximum.
    cases gloas
    · exact absurd (flag rfl) (Nat.not_lt_of_le late)
    · exact (consolidationChurnLimit_eq_gloasConsolidationChurn late read computed).le.trans
        (le_max_right _ _)
  · -- Before Gloas the churn is that of Electra, at most the envelope without the flag.
    exact (Internal.consolidationChurnLimit_le (Nat.lt_of_not_ge late) read computed).trans
      (consolidationChurnFor_false_le gloas _)

/-- A state's deposit churn is at most the activation churn envelope of its total active balance.

The flag must be set from Gloas on. -/
theorem depositChurnLimitAtFork_le_activationChurnFor {fork : Fork} {s : BeaconState preset fork}
    {gloas : Bool} (flag : gloas = false → fork < .glamsterdam) {total rate : Gwei}
    (read : getTotalActiveBalance s = .ok total)
    (computed : depositChurnLimitAtFork config s = .ok rate) :
    rate.toNat ≤ activationChurnFor preset config gloas total.toNat := by
  by_cases late : .glamsterdam ≤ fork
  · -- From Gloas the flag is set.
    cases gloas
    · exact absurd (flag rfl) (Nat.not_lt_of_le late)
    -- The deposit churn is the exit churn up to the cap of the activation churn.
    rw [depositChurnLimitAtFork_of_gloas late] at computed
    simp only [getActivationChurnLimit, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
      at computed
    obtain ⟨exit, exitOk, rfl⟩ := computed
    have exitLe := exitChurnLimitAtFork_le_gloasExitChurn late read
      (show exitChurnLimitAtFork config s = .ok exit by simpa only
        [exitChurnLimitAtFork, late, ↓reduceIte])
    rw [UInt64.toNat_min]
    exact (min_le_min_left _ exitLe).trans (le_max_right _ _)
  · -- Before Gloas the deposit churn is the exit churn of Electra.
    have notGloas : ¬ .glamsterdam ≤ fork := late
    rw [depositChurnLimitAtFork_of_lt (Nat.lt_of_not_ge late)] at computed
    exact (Internal.exit_rate_le_churn (Nat.lt_of_not_ge late) read
      (by simpa only [exitChurnLimitAtFork, notGloas, ↓reduceIte] using computed)).trans
      (activationChurnFor_false_le gloas _)

/-- A state's deposit churn is at most the exit churn envelope of its total active balance.

The flag must be set from Gloas on. -/
theorem depositChurnLimitAtFork_le_exitChurnFor {fork : Fork} {s : BeaconState preset fork}
    {gloas : Bool} (flag : gloas = false → fork < .glamsterdam) {total rate : Gwei}
    (read : getTotalActiveBalance s = .ok total)
    (computed : depositChurnLimitAtFork config s = .ok rate) :
    rate.toNat ≤ exitChurnFor preset config gloas total.toNat :=
  (depositChurnLimitAtFork_le_activationChurnFor flag read computed).trans
    (activationChurnFor_le_exitChurnFor gloas _)

/-- The deposit churn of an epoch is at most the activation churn envelope of the total at `a`. -/
theorem depositChurn_le_activationChurnFor_of_stages {checks : SignatureChecks}
    {a : ForkedBeaconState preset} {gloas : Bool}
    -- The flag must be set from Gloas on.
    (flag : gloas = false → a.fork < .glamsterdam)
    -- The states where the six stages start and end.
    (cached reset : BeaconState preset a.fork)
    {churn : Gwei}
    -- The cached state has the validators of `a`.
    (validators : cached.validators = a.state.validators)
    -- The cached state has the slot of `a`.
    (slot : cached.slot = a.state.slot)
    -- Six stages of the epoch lead from the cached state to `reset`.
    (trace : EpochTrace (EpochStage.action config checks)
      [.justification, .inactivity, .rewards, .registry, .slashings, .eth1Reset] cached reset)
    -- The pending deposits read the deposit churn `churn` at `reset`.
    (churnOk : depositChurnLimitAtFork config reset = .ok churn) :
    -- The total active balance of `a` is some `total`.
    ∃ total, getTotalActiveBalance a.state = .ok total ∧
      -- The churn is at most the activation churn envelope of `total`.
      churn.toNat ≤ activationChurnFor preset config gloas total.toNat := by
  -- The deposit churn reads the exit churn, and the exit churn reads a total active balance.
  have exitRead : ∃ exit, exitChurnLimitAtFork config reset = .ok exit := by
    by_cases late : .glamsterdam ≤ a.fork
    · have computed := churnOk
      rw [depositChurnLimitAtFork_of_gloas late] at computed
      simp only [getActivationChurnLimit, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
        at computed
      obtain ⟨exit, exitOk, -⟩ := computed
      exact ⟨exit, by simpa only [exitChurnLimitAtFork, late, ↓reduceIte] using exitOk⟩
    · have computed := churnOk
      rw [depositChurnLimitAtFork_of_lt (Nat.lt_of_not_ge late)] at computed
      exact ⟨churn, by simpa only [exitChurnLimitAtFork, late, ↓reduceIte] using computed⟩
  obtain ⟨_, exitOk⟩ := exitRead
  obtain ⟨total, read⟩ := exitChurnLimitAtFork_total_any_fork exitOk
  refine ⟨total, ?_, depositChurnLimitAtFork_le_activationChurnFor flag read churnOk⟩
  -- The six stages keep the total active balance of `a`.
  rw [← depositStages_total_eq cached reset validators slot trace]
  exact read

/-- The deposit churn of an epoch is at most the exit churn envelope of the total at `a`. -/
theorem depositChurn_le_exitChurnFor_of_stages {checks : SignatureChecks}
    {a : ForkedBeaconState preset} {gloas : Bool}
    -- The flag must be set from Gloas on.
    (flag : gloas = false → a.fork < .glamsterdam)
    -- The states where the six stages start and end.
    (cached reset : BeaconState preset a.fork)
    {churn : Gwei}
    -- The cached state has the validators of `a`.
    (validators : cached.validators = a.state.validators)
    -- The cached state has the slot of `a`.
    (slot : cached.slot = a.state.slot)
    -- Six stages of the epoch lead from the cached state to `reset`.
    (trace : EpochTrace (EpochStage.action config checks)
      [.justification, .inactivity, .rewards, .registry, .slashings, .eth1Reset] cached reset)
    -- The pending deposits read the deposit churn `churn` at `reset`.
    (churnOk : depositChurnLimitAtFork config reset = .ok churn) :
    -- The total active balance of `a` is some `total`.
    ∃ total, getTotalActiveBalance a.state = .ok total ∧
      -- The churn is at most the exit churn envelope of `total`.
      churn.toNat ≤ exitChurnFor preset config gloas total.toNat :=
  let ⟨total, read, bound⟩ :=
    depositChurn_le_activationChurnFor_of_stages flag cached reset validators slot trace churnOk
  ⟨total, read, bound.trans (activationChurnFor_le_exitChurnFor gloas _)⟩

end Apriori

end EthLib.Consensus.DirectSafety
