module

public import EthLib.Consensus.Proofs.Transition.BuilderRequests
public import EthLib.Consensus.Transition.ParentPayload
import EthLib.Consensus.Proofs.Transition.BuilderDebtBid

/-!
# Proofs: the builder deposits of a parent payload

Under [EIP-7732], a child applies the parent's requests when it builds on the parent's payload.

[EIP-8282] gives builders their own deposits, separate from the validator queue.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-7732.md#state-transition
[EIP-8282]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8282.md#consensus-layer-processing
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}

/-- The Gwei in the parent's builder deposit requests, including any the transition ignores.

Before Gloas it is 0. -/
def builderDepositAmount (body : BeaconBlockBody preset fork) : Nat :=
  if gloas : .glamsterdam ≤ fork then
    (((body.parentExecutionRequests gloas).builderDeposits gloas).data.toList.map
      (·.amount.toNat)).sum
  else 0

/-- A builder deposit adds at most its amount to the sum of the balances. -/
private theorem builderBalanceSum_processBuilderDepositRequest_le {request : BuilderDepositRequest}
    (ok : processBuilderDepositRequest config checks state gloas request = .ok after) :
    builderBalanceSum after gloas ≤ builderBalanceSum state gloas + request.amount.toNat := by
  cases credential : isBuilderWithdrawalCredential request.withdrawalCredentials with
  | false =>
    rw [processBuilderDepositRequest_of_not_builder credential] at ok
    cases ok
    exact Nat.le_add_right _ _
  | true =>
    cases found : findBuilderByPubkey state gloas request.pubkey with
    | some index =>
      exact Nat.le_of_eq (builderBalanceSum_processBuilderDepositRequest_known credential found ok)
    | none =>
      -- A valid signature lets the new key take a vacant position or join at the end.
      simp only [processBuilderDepositRequest, credential, found, Bool.true_eq_false,
        ↓reduceIte, bind_ok_iff] at ok
      obtain ⟨_, _, ok⟩ := ok
      split at ok
      · exact Nat.le_of_eq (builderBalanceSum_addBuilderToRegistry ok)
      · cases ok
        exact Nat.le_add_right _ _

/-- Starting an exit changes the withdrawable epoch and leaves the balance in place. -/
private theorem builderBalanceSum_processBuilderExitRequest {request : BuilderExitRequest}
    (ok : processBuilderExitRequest config state gloas request = .ok after) :
    builderBalanceSum after gloas = builderBalanceSum state gloas := by
  rcases processBuilderExitRequest_cases ok with rfl | ⟨_, -, -, -, -, exited⟩
  · rfl
  obtain ⟨inside, -, rfl⟩ := initiateBuilderExit_eq_ok_iff.mp exited
  exact Nat.add_right_cancel (builderBalanceSum_putBuilder inside)

/-- A parent payload raises the sum of the builder balances by at most its builder deposits. -/
theorem builderBalanceSum_processParentExecutionPayload_le {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks state gloas body = .ok after) :
    builderBalanceSum after gloas ≤ builderBalanceSum state gloas + builderDepositAmount body := by
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, _, _, _, _, deposited, exited, _, _, _, settledOk, depositsOk, withdrawalsOk,
      consolidationsOk, buildersOk, exitsOk, -, -, rfl⟩
  · exact Nat.le_add_right _ _
  -- Neither settling a payment nor processing the validator requests changes builder balances.
  have frame := builderFrame_validatorRequests depositsOk withdrawalsOk consolidationsOk
  have raised := foldlM_ok_le_add_sum (builderBalanceSum · gloas)
    (fun request : BuilderDepositRequest => request.amount.toNat)
    (fun _ _ _ step => builderBalanceSum_processBuilderDepositRequest_le step) buildersOk
  have kept := foldlM_ok_invariant (fun s => builderBalanceSum s gloas =
      builderBalanceSum deposited gloas)
    (fun _ _ _ held step => (builderBalanceSum_processBuilderExitRequest step).trans held)
    rfl exitsOk
  change builderBalanceSum exited gloas ≤ _
  rw [kept, builderDepositAmount, dite_eq_left gloas]
  unfold builderBalanceSum at raised
  rw [frame.builders, settleParentPayment_builders settledOk] at raised
  exact raised

end EthLib.Consensus
