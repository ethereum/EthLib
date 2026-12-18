module

public import EthLib.Consensus.Proofs.Transition.ValidatorStep
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The balance reserved for an activation

A validator not yet activated keeps a balance that funds its effective balance.

Before Electra, a scheduled validator keeps the largest effective balance until it activates.

Along a run from genesis, every step keeps both facts.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Internal

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Assignment charges and remaining unassigned resources share one deposit-capacity ledger. -/
theorem Run.unassigned_assignment_resources_of_pending_law {g x u : ForkedBeaconState preset}
    -- A run from `g` reaches `x`.
    (shared : Run config checks g x)
    -- The state `g` is built from deposits at genesis.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- A run continues from `x` to `u`.
    (head : Run config checks x u)
    -- The caps of the preset and the least balance to activate are in order.
    (caps : CapOrder preset)
    -- The two caps and the least balance to activate are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The state `x` is from Electra on, and `cap` is a capacity per epoch.
    (electra : .pectra ≤ x.fork) (cap : Nat)
    -- The pending-deposit law, which the funding layer discharges, up to the fork of `u`.
    (pendingLaw : ∀ {f : Fork} (a b : BeaconState preset f) (e : .pectra ≤ f),
      -- The pending deposits take `a` to `b`, and the balances of `a` match its registry.
      f ≤ u.fork → processPendingDeposits config checks a e = .ok b → BalancesMatch a →
      -- The balance raises of the validators not withdrawable at `a` are counted.
      (∑ i ∈ Finset.range b.validators.data.size,
        if (a.validators.data[i]?.map (fun v =>
          decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch a).toNat))).getD false then 0
        else ((b.balances.data[i]?.map UInt64.toNat).getD 0) -
          ((a.balances.data[i]?.map UInt64.toNat).getD 0)) +
        -- With the new balance to consume, they are at most the old one plus `cap`.
        (b.depositBalanceToConsume e).toNat ≤ (a.depositBalanceToConsume e).toNat + cap)
    -- The block-carry law, discharged by the funding layer, keeps the deposit balance to consume.
    (blockLaw : ∀ {f : Fork} (a b : BeaconState preset f)
      (engine : ExecutionEngine preset f) (block : BeaconBlock preset f),
      f ≤ u.fork → processBlock config checks engine a block = .ok b →
      b.depositBalanceToConsume = a.depositBalanceToConsume) :
    -- A candidate has no assigned activation at `x`.
    let candidate := fun i : Nat =>
      (x.state.validators.data[i]?.map (·.activationEpoch)).getD FAR_FUTURE_EPOCH =
        FAR_FUTURE_EPOCH
    -- An assigned validator has an assigned activation at `u`.
    let assigned := fun i : Nat =>
      (u.state.validators.data[i]?.map (·.activationEpoch)).getD FAR_FUTURE_EPOCH ≠
        FAR_FUTURE_EPOCH
    -- The value of a validator is its effective balance, or its balance up to its cap if more.
    let value := fun (s : ForkedBeaconState preset) (i : Nat) =>
      ((s.state.validators.data[i]?).map fun v =>
        max v.effectiveBalance.toNat
          (min ((s.state.balances.data[i]?.map UInt64.toNat).getD 0)
            (maxEffectiveBalanceAtFork preset s.fork v).toNat)).getD 0
    -- It counts the largest effective balance before Electra for each candidate assigned at `u`.
    preset.MAX_EFFECTIVE_BALANCE.toNat *
        ((Finset.range u.state.validators.data.size).filter fun i =>
          candidate i ∧ assigned i).card +
      -- It adds the value at `u` of each candidate still unassigned.
      (∑ i ∈ Finset.range u.state.validators.data.size,
        if candidate i ∧ ¬ assigned i then value u i else 0) +
      -- It adds the deposit balance to consume at `u`, from Electra.
      ((if h : .pectra ≤ u.fork then
        (u.state.depositBalanceToConsume h).toNat else 0) : Nat) ≤
      -- The bound is the value at `x` of the candidates.
      (∑ i ∈ Finset.range x.state.validators.data.size,
        if candidate i then value x i else 0) +
      -- It adds the deposit balance to consume at `x`.
      (x.state.depositBalanceToConsume electra).toNat +
      -- It adds `cap` for each epoch from that of `x` through that of `u`.
      cap * ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat + 1) := by
  classical
  dsimp only
  let candidate := fun i : Nat => decide
    ((x.state.validators.data[i]?.map (·.activationEpoch)).getD FAR_FUTURE_EPOCH =
      FAR_FUTURE_EPOCH)
  have bound := preKeyCharge_run shared genesis head caps aligned electra
    candidate cap pendingLaw blockLaw
  have initial : (∑ i ∈ Finset.range x.state.validators.data.size,
      preKeyCharge candidate x.state i) =
      ∑ i ∈ Finset.range x.state.validators.data.size,
        if (x.state.validators.data[i]?.map (·.activationEpoch)).getD FAR_FUTURE_EPOCH =
            FAR_FUTURE_EPOCH then
          ((x.state.validators.data[i]?).map fun v => max v.effectiveBalance.toNat
            (min ((x.state.balances.data[i]?.map UInt64.toNat).getD 0)
              (maxEffectiveBalanceAtFork preset x.fork v).toNat)).getD 0
        else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    cases found : x.state.validators.data[i]? with
    | none => simp [preKeyCharge, candidate, found]
    | some v => simp [preKeyCharge, candidate, found]; split <;> simp_all
  rw [initial] at bound
  have final : (∑ i ∈ Finset.range u.state.validators.data.size,
      preKeyCharge candidate u.state i) =
      preset.MAX_EFFECTIVE_BALANCE.toNat *
        ((Finset.range u.state.validators.data.size).filter fun i =>
          candidate i = true ∧
            (u.state.validators.data[i]?.map (·.activationEpoch)).getD FAR_FUTURE_EPOCH ≠
              FAR_FUTURE_EPOCH).card +
      ∑ i ∈ Finset.range u.state.validators.data.size,
        if candidate i = true ∧
            (u.state.validators.data[i]?.map (·.activationEpoch)).getD FAR_FUTURE_EPOCH =
              FAR_FUTURE_EPOCH then
          ((u.state.validators.data[i]?).map fun v => max v.effectiveBalance.toNat
            (min ((u.state.balances.data[i]?.map UInt64.toNat).getD 0)
              (maxEffectiveBalanceAtFork preset u.fork v).toNat)).getD 0
        else 0 := by
    rw [Nat.mul_comm preset.MAX_EFFECTIVE_BALANCE.toNat,
      ← Finset.sum_const_nat (f := fun _ : Nat => preset.MAX_EFFECTIVE_BALANCE.toNat)
        (by intros; rfl),
      Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases found : u.state.validators.data[i]? with
    | none => simp [preKeyCharge, found]
    | some v =>
      by_cases chosen : candidate i = true <;>
        by_cases pending : v.activationEpoch = FAR_FUTURE_EPOCH <;>
        simp [preKeyCharge, found, chosen, pending]
  rw [final] at bound
  simp only [candidate, decide_eq_true_eq] at bound
  simpa only [not_not] using bound.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.le_succ _)) _)

/-- Before Electra, each scheduled key retains at least one activation reserve. -/
theorem Run.scheduled_activation_reserve {g x : ForkedBeaconState preset}
    -- A run from `g` reaches `x`.
    (run : Run config checks g x)
    -- The state `g` is built from deposits at genesis.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The caps of the preset and the least balance to activate are in order.
    (caps : CapOrder preset)
    -- The two caps and the least balance to activate are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The state `x` is before Electra.
    (early : x.fork < .pectra)
    -- The validator `v` is at position `i` of the registry of `x`.
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    -- Its activation epoch is after the current epoch.
    (future : getCurrentEpoch x.state < v.activationEpoch)
    -- Its activation epoch is assigned.
    (assigned : v.activationEpoch ≠ FAR_FUTURE_EPOCH) :
    -- Its effective balance is at least the largest effective balance before Electra.
    preset.MAX_EFFECTIVE_BALANCE ≤ v.effectiveBalance := by
  have epochFinite : getCurrentEpoch x.state < FAR_FUTURE_EPOCH := by
    have lower := UInt64.lt_iff_toNat_lt.mp future
    have upper := v.activationEpoch.toNat_lt
    have different := mt UInt64.toNat_inj.mp assigned
    rw [UInt64.lt_iff_toNat_lt]
    change _ < 18446744073709551615
    change v.activationEpoch.toNat ≠ 18446744073709551615 at different
    omega
  have reserve := (run_scheduled_reserve run genesis caps aligned epochFinite) early i v found
      (UInt64.lt_iff_toNat_lt.mp future) assigned
  exact reserve.1

end EthLib.Consensus
