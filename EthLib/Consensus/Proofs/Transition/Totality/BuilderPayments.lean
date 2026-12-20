module

public import EthLib.Consensus.Proofs.Transition.Totality.Bound
public import EthLib.Consensus.Transition.BuilderPayments

import EthLib.Consensus.Proofs.Builders
import EthLib.Consensus.Proofs.Transition.BuilderPayments

/-!
# Proofs: the epoch step of builder payments succeeds

The settlement of [EIP-7732] can fail when it computes the payment quorum.

It succeeds under bounds on the registry and on the slots.

It keeps the bounds of a run of slots.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#beacon-chain-changes
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork}

/-- From Gloas, the epoch settlement of builder payments succeeds.

The registry must be within its limit, and the sum of effective balances below `2^64`.

An epoch must have at least six slots. -/
theorem processBuilderPendingPayments_total (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) (within : state.RegistryWithinLimit)
    (summed : effectiveBalanceSum state < 2 ^ 64) (slots : 6 ≤ preset.SLOTS_PER_EPOCH.toNat) :
    ∃ after, processBuilderPendingPayments state gloas = .ok after := by
  -- The quorum reads the total active balance, which needs the registry within its limit.
  --
  -- The sum of effective balances must also be below `2^64`.
  obtain ⟨total, totalOk, -, -⟩ := getTotalActiveBalance_exists_ok within summed
  -- At least six slots per epoch then make the quorum multiplication fit in 64 bits.
  have quorum := getBuilderPaymentQuorumThreshold_of_total totalOk slots
  simp only [processBuilderPendingPayments, quorum, bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl⟩

/-- The epoch settlement of builder payments keeps the bounds on the amounts of a run of slots. -/
theorem WithinBudget.processBuilderPendingPayments {budget scoreBound : Nat}
    {state after : BeaconState preset fork} (holds : WithinBudget budget scoreBound state)
    {gloas : .glamsterdam ≤ fork}
    (computed : processBuilderPendingPayments state gloas = .ok after) :
    WithinBudget budget scoreBound after := by
  -- The step changes only the pending builder payments and withdrawals.
  rw [processBuilderPendingPayments_eq computed]
  -- The bounds on the amounts that a run of slots needs read neither field, so the step keeps them.
  exact ⟨holds.within, holds.matched, holds.capped, holds.funded, holds.slashed, holds.scored,
    holds.carried⟩

end EthLib.Consensus
