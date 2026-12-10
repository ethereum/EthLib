module

public import EthLib.Consensus.Proofs.Transition.Operations

/-!
# Proofs: the check on the extras of a deposit's validator

From PQ the validator of a legacy deposit exits at once, and withdraws after the least delay.

The check fails exactly when that withdrawable epoch would reach `2^64`.

So a deposit that passes the check gives that validator its exit and its withdrawal.

[EIP-8530, Execution Requests][eip] specifies the legacy deposit.

[eip]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#execution-requests
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-- The check passes unless, from PQ, a legacy deposit's withdrawable epoch reaches `2^64`. -/
theorem checkDepositExtras_eq_ok_iff {state : BeaconState preset fork}
    {deposit : PendingDeposit} :
    checkDepositExtras config state deposit = .ok () ↔
      (.pq ≤ fork → isLegacyPubkey deposit.pubkey.bytes = true →
        (getCurrentEpoch state).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat <
          2 ^ 64) := by
  unfold checkDepositExtras
  by_cases h : Fork.pq ≤ fork ∧ isLegacyPubkey deposit.pubkey.bytes = true
  · simp only [h, and_self, ↓reduceIte, forall_const]
    rcases hadd :
        Uint64.addChecked (getCurrentEpoch state) config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY
      with e | c
    · -- An overflow fails the check, and the sum is not below `2^64`.
      simp only [discard, liftAccessor, liftArith, Except.mapError, Functor.mapConst]
      refine ⟨fun eq => (nomatch eq), fun lt => ?_⟩
      rw [Uint64.addChecked_of_lt lt] at hadd
      cases hadd
    · simp only [discard, liftAccessor, liftArith, Except.mapError, Functor.mapConst]
      exact ⟨fun _ => (Uint64.addChecked_ok_iff.mp hadd).1, fun _ => rfl⟩
  · simp only [h, ↓reduceIte]
    exact ⟨fun _ pq legacy => absurd ⟨pq, legacy⟩ h, fun _ => rfl⟩

/-- From PQ, a legacy deposit that passes the check gives its validator an exit now.

It also withdraws after the least delay. -/
theorem depositExtras_of_checkDepositExtras {state : BeaconState preset fork}
    {deposit : PendingDeposit} (pq : .pq ≤ fork)
    (legacy : isLegacyPubkey deposit.pubkey.bytes = true)
    (checked : checkDepositExtras config state deposit = .ok ()) :
    (depositExtras config state deposit).exitEpoch = getCurrentEpoch state ∧
      (depositExtras config state deposit).withdrawableEpoch.toNat =
        (getCurrentEpoch state).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
  have lt := checkDepositExtras_eq_ok_iff.mp checked pq legacy
  refine ⟨?_, ?_⟩ <;>
    simp only [depositExtras, pq, legacy, lt, and_self, ↓reduceIte, ↓reduceDIte,
      UInt64.toNat_add, Nat.mod_eq_of_lt lt]

/-- A deposit to a new key that changes the state passed the check.

With the theorem above, from PQ the validator of a legacy deposit exits at once. -/
theorem checkDepositExtras_of_applyPendingDeposit {checks : SignatureChecks}
    {state after : BeaconState preset fork} {deposit : PendingDeposit}
    (new : state.validators.data.findIdx? (·.pubkey == depositRegistryKey fork deposit.pubkey) =
      none)
    (computed : applyPendingDeposit config checks state deposit = .ok after)
    (changed : after ≠ state) :
    checkDepositExtras config state deposit = .ok () := by
  simp only [applyPendingDeposit, new] at computed
  split at computed
  · cases computed
    exact absurd rfl changed
  simp only [bind_ok_iff] at computed
  obtain ⟨_, _, computed⟩ := computed
  split at computed
  · -- The check runs before the validator is added.
    obtain ⟨_, checked, _⟩ := bind_ok_iff.mp computed
    exact checked
  · cases computed
    exact absurd rfl changed

end EthLib.Consensus
