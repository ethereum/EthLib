module

public import EthLib.Consensus.Proofs.DirectSafety.Apriori.BlockFold
public import EthLib.Consensus.Proofs.Accessors.DrawBounds
import EthLib.Consensus.Proofs.Transition.ValidatorCaps

/-!
# The rise of the slashed stake within the seed lookahead

The effective balances active and slashed at `y` rise over `x` by at most a budget read at `x`.

The budget is the room below the fork's largest effective balance, per validator that can be active.

It is crude: from Electra that balance is the compounding cap, far above the active stake.

The window must end within the seed lookahead of `x`, where the active set is already fixed.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Apriori Apriori.Internal

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The rise of the effective balance from `x` to `y` of each index active and slashed at `y`.

An index absent from the registry of `x` rises from zero.

A fall counts zero, so a fall at one index does not offset a rise at another. -/
def slashedRiseCorrection (x y : ForkedBeaconState preset) : Nat :=
  ∑ i ∈ Finset.range y.state.validators.data.size,
    if isActiveAt y.state (getCurrentEpoch y.state) i &&
        (y.state.validators.data[i]?).any (·.slashed) then
      effectiveAt y i - effectiveAt x i
    else 0

/-- The room below the fork's largest effective balance, per validator of `x` active by `high + 1`.

Such a validator activates by epoch `high + 1` and has not exited at the epoch of `x`. -/
def slashedRiseBudget (x : ForkedBeaconState preset) (high : Nat) : Nat :=
  ∑ i ∈ Finset.range x.state.validators.data.size,
    if (x.state.validators.data[i]?).any fun v =>
        decide (v.activationEpoch.toNat ≤ high + 1) &&
          decide ((getCurrentEpoch x.state).toNat < v.exitEpoch.toNat) then
      drawCap preset x.fork - effectiveAt x i
    else 0

/-- An effective balance at `y` is at most the cap of the fork of `x`, in the same regime. -/
private theorem effectiveAt_le_drawCap {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    (regime : .pectra ≤ x.fork ∨ y.fork < .pectra) (i : Nat) :
    effectiveAt y i ≤ drawCap preset x.fork := by
  cases found : y.state.validators.data[i]? with
  | none => simp [effectiveAt, found]
  | some w =>
    have bounded := (shared.append tail).effectiveBalance_capped genesis caps w
      (Array.mem_of_getElem? found)
    have forkLe := fork_le_of_chainSteps tail.chainSteps
    have largest : maxEffectiveBalanceAtFork preset y.fork w ≤
        (if .pectra ≤ x.fork then preset.MAX_EFFECTIVE_BALANCE_ELECTRA
          else preset.MAX_EFFECTIVE_BALANCE) := by
      unfold maxEffectiveBalanceAtFork getMaxEffectiveBalance
      by_cases electra : .pectra ≤ x.fork
      · have yElectra : .pectra ≤ y.fork := Nat.le_trans electra forkLe
        simp only [yElectra, electra, ↓reduceIte]
        split
        · exact UInt64.le_refl _
        · exact caps.compounding
      · have before : ¬ .pectra ≤ y.fork := Nat.not_le_of_lt (regime.resolve_left electra)
        simp [electra, before]
    have capped := UInt64.le_iff_toNat_le.mp (UInt64.le_trans bounded largest)
    unfold drawCap
    split <;> simp_all [effectiveAt]

/-- Within the seed lookahead of `x`, the rise of the stake active and slashed at `y` fits the room.
-/
theorem slashedRiseCorrection_le_budget {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a run leads from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Either `x` is from Electra, or `y` is before Electra.
    (regime : .pectra ≤ x.fork ∨ y.fork < .pectra) {high : Nat}
    -- The epoch of `y` is at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The epoch of `y` is at most the epoch of `x` plus the seed lookahead.
    (fixed : (getCurrentEpoch y.state).toNat ≤
      (getCurrentEpoch x.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat) :
    -- The rise of the stake active and slashed at `y` is at most the room at `x` up to `high + 1`.
    slashedRiseCorrection x y ≤ slashedRiseBudget x high := by
  classical
  have later := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  -- Up to the fixed epoch of `x`, every position keeps its activity of `x`.
  have kept := activeKept_of_chainSteps tail.chainSteps (getCurrentEpoch y.state) (by
    rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
    have := (getCurrentEpoch y.state).toNat_lt
    omega)
  let room (i : Nat) : Nat :=
    if (x.state.validators.data[i]?).any fun v =>
        decide (v.activationEpoch.toNat ≤ high + 1) &&
          decide ((getCurrentEpoch x.state).toNat < v.exitEpoch.toNat) then
      drawCap preset x.fork - effectiveAt x i
    else 0
  -- Each counted index is active at `x` in the epoch of `y`, so it has room at `x`.
  have pointwise (i : Nat) :
      (if isActiveAt y.state (getCurrentEpoch y.state) i &&
          (y.state.validators.data[i]?).any (·.slashed) then
        effectiveAt y i - effectiveAt x i else 0) ≤ room i := by
    split
    · rename_i counted
      simp only [Bool.and_eq_true] at counted
      have activeX := (kept i).symm.trans counted.1
      obtain ⟨v, found, active⟩ := isActiveAt_eq_true_iff.mp activeX
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
        UInt64.lt_iff_toNat_lt] at active
      have inside : (x.state.validators.data[i]?).any (fun v =>
          decide (v.activationEpoch.toNat ≤ high + 1) &&
            decide ((getCurrentEpoch x.state).toNat < v.exitEpoch.toNat)) = true := by
        simp only [found, Option.any_some, Bool.and_eq_true, decide_eq_true_eq]
        omega
      have cap := effectiveAt_le_drawCap shared tail genesis caps regime i
      simp only [room, inside, ↓reduceIte]
      omega
    · exact Nat.zero_le _
  -- The room vanishes past the registry of `x`, which the registry of `y` extends.
  calc slashedRiseCorrection x y
      ≤ ∑ i ∈ Finset.range y.state.validators.data.size, room i :=
        Finset.sum_le_sum fun i _ => pointwise i
    _ ≤ ∑ i ∈ Finset.range x.state.validators.data.size, room i := by
        refine Finset.sum_le_sum_of_ne_zero fun i _ nonzero => Finset.mem_range.mpr ?_
        by_contra outside
        have absent : x.state.validators.data[i]? = none :=
          Array.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt outside)
        exact nonzero (by simp [room, absent])
    _ = slashedRiseBudget x high := rfl

/-- Under the guard, within the seed lookahead, the rise of the slashed stake fits the room.

The premises are those of the unslashed rise without the slot count, plus the lookahead bound.

The guard serves only to put `x` and `y` in the same regime of Electra. -/
theorem slashedRiseCorrection_le_budget_of_guard {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a run leads from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The state `y` is before Gloas.
    (early : y.fork < .glamsterdam)
    -- The epoch of `y` is at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The epoch of `y` is at most the epoch of `x` plus the seed lookahead.
    (fixed : (getCurrentEpoch y.state).toNat ≤
      (getCurrentEpoch x.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The guard of the window through `high + 1` holds at `x`.
    (guard : aprioriGuardAt config x high) :
    -- The rise of the stake active and slashed at `y` is at most the room at `x` up to `high + 1`.
    slashedRiseCorrection x y ≤ slashedRiseBudget x high :=
  slashedRiseCorrection_le_budget shared tail genesis caps
    (regime_of_supported shared tail ⟨genesis, parameters, caps, aligned, early, endEpoch, guard⟩)
    endEpoch fixed

end EthLib.Consensus.DirectSafety
