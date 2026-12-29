module

public import EthLib.Consensus.Proofs.Transition.BuilderDebtWithdrawals
public import EthLib.Consensus.Proofs.Transition.Operations
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# The total deducted for Gloas withdrawals

The builder flag selects which balance pays each withdrawal of [EIP-7732].

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#state-transition
-/

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Fork}

/-- If each builder covers its withdrawals, their amounts leave the builder balances in full. -/
private theorem builderBalanceSum_foldlM_applyWithdrawal (gloas : .glamsterdam ≤ fork) :
    -- A list of withdrawals and the states before and after it.
    ∀ (withdrawals : List Withdrawal) (state after : BeaconState preset fork),
    -- The withdrawals apply in order.
    withdrawals.foldlM applyWithdrawal state = .ok after →
    -- The total for each registered builder fits its balance.
    (∀ (index : BuilderIndex) (builder : Builder),
      (state.builders gloas).data[index.toNat]? = some builder →
      withdrawnFrom withdrawals.toArray (convertBuilderIndexToValidatorIndex index) ≤
        builder.balance.toNat) →
    -- The drop in builder balances equals the sum of the withdrawals with the builder flag.
    builderBalanceSum after gloas + (withdrawals.map fun w =>
      if .glamsterdam ≤ fork ∧ isBuilderIndex w.validatorIndex = true then w.amount.toNat
      else 0).sum = builderBalanceSum state gloas
  | [], state, after, computed, _ => by
    cases computed
    rfl
  | withdrawal :: rest, state, after, computed, covered => by
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, step, restOk⟩ := computed
    simp only [List.map_cons, List.sum_cons]
    obtain ⟨run, ⟨named, inside, rfl⟩ | ⟨other, lowered⟩⟩ := applyWithdrawal_cases step
    · rw [ite_eq_left named]
      -- Clearing the builder flag selects the builder charged by this withdrawal.
      have found := getBuilder_eq_ok_iff.mp (run.builderOk named)
      have bound := covered _ _ found
      rw [convertBuilderIndexToValidatorIndex_convertValidatorIndexToBuilderIndex named.2,
        withdrawnFrom_cons, ite_eq_left rfl] at bound
      have paid := builderBalanceSum_putBuilder (state := state) (gloas := gloas)
        (builder := { run.builder with
          balance := saturatingSub run.builder.balance withdrawal.amount }) inside
      rw [(Array.getElem?_eq_some_iff.mp found).2] at paid
      simp only [toNat_saturatingSub] at paid
      -- Later withdrawals from this builder fit the balance left after this one.
      have tail := builderBalanceSum_foldlM_applyWithdrawal gloas rest _ after restOk
        fun index builder read => by
          by_cases same : convertValidatorIndexToBuilderIndex withdrawal.validatorIndex = index
          · subst same
            simp only [BeaconState.putBuilder, Array.getElem?_set_self inside,
              Option.some.injEq] at read
            subst read
            rw [convertBuilderIndexToValidatorIndex_convertValidatorIndexToBuilderIndex named.2,
              toNat_saturatingSub]
            omega
          · have apart : (convertValidatorIndexToBuilderIndex withdrawal.validatorIndex).toNat ≠
                index.toNat := fun h => same (UInt64.toNat_inj.mp h)
            have := covered index builder (by simpa [BeaconState.putBuilder, apart] using read)
            rw [withdrawnFrom_cons] at this
            omega
      dsimp only at tail
      omega
    · -- A validator withdrawal keeps all builder balances.
      rw [ite_eq_right other, Nat.zero_add]
      obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
      have tail := builderBalanceSum_foldlM_applyWithdrawal gloas rest _ after restOk
        fun index builder read => by
          have := covered index builder read
          rw [withdrawnFrom_cons] at this
          omega
      exact tail

/-- From Gloas, with bounded registries and covered debt, the expected withdrawals leave in full. -/
public theorem BuilderDebtSettled.balanceSum_applyExpectedWithdrawals
    -- The states before and after the withdrawals, from Gloas.
    {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    -- The fork supports withdrawals, and the list of expected withdrawals is given.
    {capella : .shapella ≤ fork} {expected : ExpectedWithdrawals}
    -- Each builder covers its debt after the parent requests.
    (holds : BuilderDebtSettled state gloas)
    -- Validator indices fit below the builder flag at bit 40.
    (validatorsFit : state.validators.data.size ≤ 2 ^ 40)
    -- Builder indices fit below that flag too.
    (buildersFit : (state.builders gloas).data.size ≤ 2 ^ 40)
    -- The state determines the withdrawals.
    (expectedOk : getExpectedWithdrawals state capella = .ok expected)
    -- Applying them succeeds.
    (computed : applyExpectedWithdrawals state capella expected = .ok after) :
    -- Together the balances fall by the full amount of the withdrawals.
    balanceSum after + builderBalanceSum after gloas +
        (expected.withdrawals.toList.map fun w => w.amount.toNat).sum =
      balanceSum state + builderBalanceSum state gloas := by
  have validators := EthLib.Consensus.balanceSum_applyExpectedWithdrawals expectedOk computed
  obtain ⟨applied, appliedOk, -, kept⟩ := applyExpectedWithdrawals_balances computed
  rw [applyWithdrawals, ← Array.foldlM_toList] at appliedOk
  have builders := builderBalanceSum_foldlM_applyWithdrawal gloas _ _ _ appliedOk
    fun index builder read => by
      have := holds.withdrawnFrom_le validatorsFit buildersFit expectedOk (index := index)
        (Array.getElem?_eq_some_iff.mp read).1
      simpa [builderBalance, read] using this
  have same : builderBalanceSum after gloas = builderBalanceSum applied gloas := by
    rw [builderBalanceSum, kept]
    rfl
  -- Split the total by the same builder flag that selects the registry of each withdrawal.
  rw [same, ← validators, ← builders]
  rw [Nat.add_add_add_comm, ← List.sum_map_add]
  congr 3
  funext w
  split <;> simp

end EthLib.Consensus
