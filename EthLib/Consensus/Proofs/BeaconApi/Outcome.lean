module

public import EthLib.Consensus.BeaconApi.Outcome

/-!
# Proofs: the answer to a submitted list

The answer for some failures lists exactly them, and is a success exactly when there are none.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

/-- The answer for some failures lists exactly those failures. -/
@[simp] theorem SubmitOutcome.failures_ofFailures (failures : List (Nat × String)) :
    (SubmitOutcome.ofFailures failures).failures = failures := by
  cases failures <;> rfl

/-- The answer for some failures is a success exactly when there are none. -/
@[simp] theorem SubmitOutcome.ofFailures_eq_accepted_iff {failures : List (Nat × String)} :
    SubmitOutcome.ofFailures failures = .accepted ↔ failures = [] := by
  cases failures <;> simp [SubmitOutcome.ofFailures]

end EthLib.Consensus.BeaconApi
