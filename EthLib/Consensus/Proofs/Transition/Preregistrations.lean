module

public import EthLib.Consensus.Proofs.Transition.Block
public import EthLib.Consensus.Transition.Preregistrations

/-!
# Proofs: the preregistrations of PQ

A preregistration request changes only the records of its kind.

The expiry of the records changes only the records.

A deposit that meets a record changes only the records of validators.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {state after : BeaconState preset fork}

/-- A validator preregistration request changes only the records of validators. -/
theorem processValidatorPreregistrationRequest_eq {pq : .pq ≤ fork}
    {request : ValidatorPreregistrationRequest}
    (computed : processValidatorPreregistrationRequest state pq request = .ok after) :
    ∃ records, after = { state with validatorPreregistrations := records } := by
  unfold processValidatorPreregistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; exact ⟨state.validatorPreregistrations, rfl⟩)
    | (cases computed; exact ⟨_, rfl⟩)
    | (cases computed; done)

/-- A builder preregistration request changes only the records of builders. -/
theorem processBuilderPreregistrationRequest_eq {pq : .pq ≤ fork}
    {request : BuilderPreregistrationRequest}
    (computed : processBuilderPreregistrationRequest state pq request = .ok after) :
    ∃ records, after = { state with builderPreregistrations := records } := by
  unfold processBuilderPreregistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; exact ⟨state.builderPreregistrations, rfl⟩)
    | (cases computed; exact ⟨_, rfl⟩)
    | (cases computed; done)

/-- The expiry of the preregistrations changes only the records. -/
theorem processPreregistrationExpiry_eq (state : BeaconState preset fork) :
    ∃ validators builders, processPreregistrationExpiry state =
      { state with
        validatorPreregistrations := validators
        builderPreregistrations := builders } := by
  unfold processPreregistrationExpiry
  split
  · exact ⟨_, _, rfl⟩
  · exact ⟨state.validatorPreregistrations, state.builderPreregistrations, rfl⟩

/-- Before PQ the expiry of the preregistrations changes nothing. -/
theorem processPreregistrationExpiry_of_lt_pq (early : fork < .pq)
    (state : BeaconState preset fork) : processPreregistrationExpiry state = state := by
  have notPq : ¬Fork.pq ≤ fork := Nat.not_le_of_lt early
  simp only [processPreregistrationExpiry, notPq, ↓reduceDIte]

/-- A deposit that meets a record changes only the records of validators. -/
theorem usePreregistration_eq {request : DepositRequest}
    (computed : usePreregistration state request = some after) :
    ∃ records, after = { state with validatorPreregistrations := records } := by
  unfold usePreregistration at computed
  split at computed
  · dsimp only at computed
    split at computed
    · split at computed
      · cases computed
        exact ⟨_, rfl⟩
      · cases computed
    · cases computed
      exact ⟨state.validatorPreregistrations, rfl⟩
  · cases computed
    exact ⟨state.validatorPreregistrations, rfl⟩

/-- Before PQ a deposit meets no record. -/
theorem usePreregistration_of_lt_pq (early : fork < .pq) (request : DepositRequest) :
    usePreregistration state request = some state := by
  have notPq : ¬Fork.pq ≤ fork := Nat.not_le_of_lt early
  simp only [usePreregistration, notPq, ↓reduceDIte]

/-- Only from PQ can a preregistration reject a deposit request. -/
theorem pq_le_of_usePreregistration_eq_none {request : DepositRequest}
    (rejected : usePreregistration state request = none) : .pq ≤ fork := by
  apply Nat.le_of_not_lt
  intro early
  rw [usePreregistration_of_lt_pq early] at rejected
  cases rejected

end EthLib.Consensus
