module

public import EthLib.Consensus.Proofs.Transition.ValidatorStep
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The balance reserved for an activation

A validator not yet activated and without an exit keeps a balance for its effective balance.

Before Electra, a scheduled validator keeps the largest effective balance until it activates.

Along a run from genesis, every step keeps both facts.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Internal

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Assignment charges and remaining unassigned resources share one deposit-capacity ledger.

The pending-deposit and block-carry laws are discharged by the funding layer.

The terms at `u` count only the validators that do not exit before they activate, or are slashed.

A validator that exits first is charged until it can withdraw, and a slashed one stays charged.

From Electra, it holds at every later fork, PQ included.
-/
theorem Run.unassigned_assignment_resources_of_pending_law {g x u : ForkedBeaconState preset}
    (shared : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g)
    (head : Run config checks x u)
    (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset)
    (electra : .pectra ≤ x.fork) (cap : Nat)
    (pendingLaw : ∀ {f : Fork} (a b : BeaconState preset f) (e : .pectra ≤ f),
      f ≤ u.fork → processPendingDeposits config checks a e = .ok b → BalancesMatch a →
      (∑ i ∈ Finset.range b.validators.data.size,
        if (a.validators.data[i]?.map (fun v =>
          decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch a).toNat))).getD false then 0
        else ((b.balances.data[i]?.map UInt64.toNat).getD 0) -
          ((a.balances.data[i]?.map UInt64.toNat).getD 0)) +
        (b.depositBalanceToConsume e).toNat ≤ (a.depositBalanceToConsume e).toNat + cap)
    (blockLaw : ∀ {f : Fork} (a b : BeaconState preset f)
      (engine : ExecutionEngine preset f) (block : BeaconBlock preset f),
      f ≤ u.fork → processBlock config checks engine a block = .ok b →
      b.depositBalanceToConsume = a.depositBalanceToConsume) :
    let candidate := fun i : Nat =>
      (x.state.validators.data[i]?.map (·.activationEpoch)).getD FAR_FUTURE_EPOCH =
        FAR_FUTURE_EPOCH
    let assigned := fun i : Nat =>
      (u.state.validators.data[i]?.map (·.activationEpoch)).getD FAR_FUTURE_EPOCH ≠
        FAR_FUTURE_EPOCH
    let ordered := fun i : Nat =>
      (u.state.validators.data[i]?).all fun v =>
        decide (v.activationEpoch ≤ v.exitEpoch) || v.slashed
    let value := fun (s : ForkedBeaconState preset) (i : Nat) =>
      ((s.state.validators.data[i]?).map fun v =>
        max v.effectiveBalance.toNat
          (min ((s.state.balances.data[i]?.map UInt64.toNat).getD 0)
            (withdrawalMaxEffectiveBalance preset s.fork v).toNat)).getD 0
    preset.MAX_EFFECTIVE_BALANCE.toNat *
        ((Finset.range u.state.validators.data.size).filter fun i =>
          candidate i ∧ assigned i ∧ ordered i).card +
      (∑ i ∈ Finset.range u.state.validators.data.size,
        if candidate i ∧ ¬ assigned i ∧ ordered i then value u i else 0) +
      ((if h : .pectra ≤ u.fork then
        (u.state.depositBalanceToConsume h).toNat else 0) : Nat) ≤
      (∑ i ∈ Finset.range x.state.validators.data.size,
        if candidate i then value x i else 0) +
      (x.state.depositBalanceToConsume electra).toNat +
      cap * ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat + 1) := by
  classical
  dsimp only
  let candidate := fun i : Nat => decide
    ((x.state.validators.data[i]?.map (·.activationEpoch)).getD FAR_FUTURE_EPOCH =
      FAR_FUTURE_EPOCH)
  have bound := preKeyCharge_run shared genesis head caps aligned electra false
    (fun no => absurd no Bool.false_ne_true) candidate cap pendingLaw blockLaw
  have initial : (∑ i ∈ Finset.range x.state.validators.data.size,
      preKeyCharge candidate x.state i) ≤
      ∑ i ∈ Finset.range x.state.validators.data.size,
        if (x.state.validators.data[i]?.map (·.activationEpoch)).getD FAR_FUTURE_EPOCH =
            FAR_FUTURE_EPOCH then
          ((x.state.validators.data[i]?).map fun v => max v.effectiveBalance.toNat
            (min ((x.state.balances.data[i]?.map UInt64.toNat).getD 0)
              (withdrawalMaxEffectiveBalance preset x.fork v).toNat)).getD 0
        else 0 := by
    apply Finset.sum_le_sum
    intro i _
    cases found : x.state.validators.data[i]? with
    | none => simp [preKeyCharge, candidate, found]
    | some v =>
      simp only [preKeyCharge, candidate, found, Option.map_some, Option.getD_some,
        decide_eq_true_eq]
      split_ifs <;> simp_all
  -- An ordered or slashed validator owes its full charge at `u`, and the others at least zero.
  have final : preset.MAX_EFFECTIVE_BALANCE.toNat *
        ((Finset.range u.state.validators.data.size).filter fun i =>
          candidate i = true ∧
            (u.state.validators.data[i]?.map (·.activationEpoch)).getD FAR_FUTURE_EPOCH ≠
              FAR_FUTURE_EPOCH ∧
            ((u.state.validators.data[i]?).all fun v =>
              decide (v.activationEpoch ≤ v.exitEpoch) || v.slashed) = true).card +
      ∑ i ∈ Finset.range u.state.validators.data.size,
        (if candidate i = true ∧
            (u.state.validators.data[i]?.map (·.activationEpoch)).getD FAR_FUTURE_EPOCH =
              FAR_FUTURE_EPOCH ∧
            ((u.state.validators.data[i]?).all fun v =>
              decide (v.activationEpoch ≤ v.exitEpoch) || v.slashed) = true then
          ((u.state.validators.data[i]?).map fun v => max v.effectiveBalance.toNat
            (min ((u.state.balances.data[i]?.map UInt64.toNat).getD 0)
              (withdrawalMaxEffectiveBalance preset u.fork v).toNat)).getD 0
        else 0) ≤
      ∑ i ∈ Finset.range u.state.validators.data.size, preKeyCharge candidate u.state i := by
    rw [Nat.mul_comm preset.MAX_EFFECTIVE_BALANCE.toNat,
      ← Finset.sum_const_nat (f := fun _ : Nat => preset.MAX_EFFECTIVE_BALANCE.toNat)
        (by intros; rfl),
      Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    cases found : u.state.validators.data[i]? with
    | none => simp [preKeyCharge, found]
    | some v =>
      simp only [Option.map_some, Option.getD_some, Option.all_some]
      unfold preKeyCharge
      rw [found]
      simp only [Option.map_some, Option.getD_some]
      by_cases chosen : candidate i = true
      · by_cases ordered : (decide (v.activationEpoch ≤ v.exitEpoch) || v.slashed) = true
        · -- An ordered key is not stranded, and a slashed one is never forgiven.
          have live : ¬ StrandedWithdrawable (getCurrentEpoch u.state) v := by
            intro gone
            simp only [Bool.or_eq_true, decide_eq_true_eq] at ordered
            rcases ordered with order | slashed
            · exact UInt64.not_lt.mpr order gone.1
            · rw [gone.2.1] at slashed
              exact Bool.noConfusion slashed
          simp only [chosen, ordered, true_and, and_true, ↓reduceIte]
          rw [ite_eq_right live]
          by_cases pending : v.activationEpoch = FAR_FUTURE_EPOCH
          · simp [pending]
          · simp [pending]
        · simp [ordered]
      · simp [chosen]
  simp only [candidate, decide_eq_true_eq] at bound initial final
  simpa only [not_not] using (Nat.add_le_add_right final _).trans (bound.trans
    (Nat.add_le_add (Nat.add_le_add_right initial _) (Nat.mul_le_mul_left _ (Nat.le_succ _))))

/-- Before Electra, each scheduled key retains at least one activation reserve. -/
theorem Run.scheduled_activation_reserve {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (early : x.fork < .pectra)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    (future : getCurrentEpoch x.state < v.activationEpoch)
    (assigned : v.activationEpoch ≠ FAR_FUTURE_EPOCH) :
    preset.MAX_EFFECTIVE_BALANCE ≤ v.effectiveBalance := by
  have epochFinite : getCurrentEpoch x.state < FAR_FUTURE_EPOCH := by
    have lower := UInt64.lt_iff_toNat_lt.mp future
    have upper := v.activationEpoch.toNat_lt
    have different := mt UInt64.toNat_inj.mp assigned
    rw [UInt64.lt_iff_toNat_lt]
    change _ < 18446744073709551615
    change v.activationEpoch.toNat ≠ 18446744073709551615 at different
    omega
  -- The key is not active yet, so it has no exit.
  have noExit : v.exitEpoch = FAR_FUTURE_EPOCH := by
    apply Classical.byContradiction
    intro exited
    have reached := run.exit_activated genesis (Nat.lt_trans early (by decide)) i v found exited
    exact absurd (UInt64.lt_of_lt_of_le future reached) (UInt64.lt_irrefl _)
  have reserve := (run_scheduled_reserve run genesis caps aligned epochFinite) early i v found
    noExit (UInt64.lt_iff_toNat_lt.mp future) assigned
  exact reserve.1

end EthLib.Consensus
