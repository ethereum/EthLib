module

public import EthLib.Consensus.Proofs.Transition.Totality.Bound

/-!
# Proofs: a supply potential that bounds the slashed balances

The slashings record the effective balance of each validator that is slashed.

The supply does not bound them.

From Electra a block can lower a balance far below its effective balance.

A slashing later in that epoch records the effective balance.

The potential counts each validator that can still be slashed at the larger of the two.

It counts the slashed validators by the slashings that recorded them, while they are kept.

It also counts the pending deposits.

A validator with an exit, at or past its withdrawable epoch, cannot be slashed.

It counts at its balance: only a slashing moves a withdrawable epoch that is set.

That keeps the potential from rising when a consolidation moves the balance of its source.

So the potential should rise only by what flows in: deposits, rewards and whistleblower rewards.

The upgrade to Electra also adds, once, what it queues for slashed validators.

The potential is read at the current epoch during the blocks of an epoch.

It is read at the next epoch across the epoch transition, and it falls as the epoch grows.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork}

/-- The share of one validator in the supply potential, at an epoch.

A slashed validator has none, since the slashings counted it when it was slashed.

A validator with an exit, at or past its withdrawable epoch, has its balance.

Any other one has the larger of its balance and its effective balance. -/
def potentialShare (validator : Validator) (balance epoch : Nat) : Nat :=
  if validator.slashed then 0
  else if validator.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ validator.withdrawableEpoch.toNat ≤ epoch then
    balance
  else max balance validator.effectiveBalance.toNat

/-- The supply potential of a state, at an epoch.

It is the slashed balances, the pending deposits, and the share of each validator.

During the blocks of an epoch it is read at that epoch.

Across the epoch transition it is read at the next one. -/
def supplyPotential (state : BeaconState preset fork) (epoch : Nat) : Nat :=
  slashedBalanceSum state + pendingDepositSum state +
    ((List.range state.validators.data.size).map fun j =>
      ((state.validators.data[j]?).map fun validator =>
        potentialShare validator ((state.balances.data[j]?).map (·.toNat) |>.getD 0) epoch).getD
          0).sum

/-- The share of a validator does not grow with the epoch. -/
theorem potentialShare_anti (validator : Validator) (balance : Nat) {early late : Nat}
    (le : early ≤ late) :
    potentialShare validator balance late ≤ potentialShare validator balance early := by
  unfold potentialShare
  split
  · exact Nat.le_refl _
  · by_cases exited : validator.exitEpoch = FAR_FUTURE_EPOCH
    · simp [exited]
    · simp only [ne_eq, exited, not_false_eq_true, true_and]
      split <;> split <;> omega

/-- The supply potential does not grow with the epoch. -/
theorem supplyPotential_anti (state : BeaconState preset fork) {early late : Nat}
    (le : early ≤ late) : supplyPotential state late ≤ supplyPotential state early := by
  unfold supplyPotential
  refine Nat.add_le_add_left (sum_map_le_sum_map fun j _ => ?_) _
  cases state.validators.data[j]? with
  | none => exact Nat.le_refl _
  | some validator => exact potentialShare_anti validator _ le

/-- The slashed balances are at most the supply potential. -/
theorem slashedBalanceSum_le_supplyPotential (state : BeaconState preset fork) (epoch : Nat) :
    slashedBalanceSum state ≤ supplyPotential state epoch := by
  unfold supplyPotential
  omega

end EthLib.Consensus
