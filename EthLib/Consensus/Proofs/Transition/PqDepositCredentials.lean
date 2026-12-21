module

public import EthLib.Consensus.Proofs.Transition.Operations

/-!
# Proofs: from PQ the first deposit to a new key fixes its non-BLS withdrawal credentials

From PQ the beacon chain checks no signature of a deposit.

Of two deposits that name one new key, the first gives the validator and its credentials.

This holds when those credentials are not BLS credentials, which from Heze add no validator.

The second adds its amount to the balance of that validator, whatever credentials it carries.

[EIP-8530][eip-8530] names this risk for the first deposit to a new key.

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#why-are-deposits-no-longer-signed
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state middle after : BeaconState preset fork} {first second : PendingDeposit}

/-- Raising the last balance of a list that ends with it gives the list that ends with the sum. -/
private theorem set_push_last {balances pushed : Array Gwei} {amount delta : Gwei} {index : Nat}
    (ends : pushed = balances.push amount) (last : index = balances.size)
    (inside : index < pushed.size) :
    pushed.set index (pushed[index] + delta) inside = balances.push (amount + delta) := by
  subst ends last
  rw [Array.set_push]
  simp

/-- The last balance of a list that ends with an amount is that amount. -/
private theorem getElem_push_last {balances pushed : Array Gwei} {amount : Gwei} {index : Nat}
    (ends : pushed = balances.push amount) (last : index = balances.size)
    (inside : index < pushed.size) : pushed[index] = amount := by
  subst ends last
  simp

/-- From PQ a deposit to a new key adds its validator, and checks no signature.

Its credentials must not be BLS credentials. -/
private theorem addValidatorToRegistry_of_applyPendingDeposit_pq (pq : .pq ≤ fork)
    -- No validator has the key of the deposit.
    (new : state.validators.data.findIdx? (·.pubkey == depositRegistryKey fork first.pubkey) =
      none)
    -- The withdrawal credentials of the deposit are not BLS credentials.
    (notBls : first.withdrawalCredentials[0] ≠ BLS_WITHDRAWAL_PREFIX[0])
    -- The deposit takes `state` to `middle`.
    (one : applyPendingDeposit config checks state first = .ok middle) :
    -- The addition of its validator gives `middle`.
    addValidatorToRegistry state first.pubkey first.withdrawalCredentials first.amount
      (depositExtras config state first) = .ok middle := by
  have notBoth :
      ¬(.hegota ≤ fork ∧ first.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]) :=
    fun both => notBls both.2
  -- From PQ the deposit check accepts every deposit.
  have accepted : depositSignatureAccepted config checks fork first = .ok true := by
    simp only [depositSignatureAccepted, pq, ↓reduceIte, pure, Except.pure]
  simp only [applyPendingDeposit, new, notBoth, ↓reduceIte, bind, Except.bind, accepted] at one
  split at one
  · cases one
  · exact one

/-- The second deposit finds the validator of the first, at the end of the old registry. -/
private theorem findIdx?_push_newKey
    -- No validator has the key of the first deposit.
    (new : state.validators.data.findIdx? (·.pubkey == depositRegistryKey fork first.pubkey) =
      none)
    -- The second deposit names the same key.
    (sameKey : depositRegistryKey fork second.pubkey = depositRegistryKey fork first.pubkey)
    -- The registry of `middle` ends with the validator of the first deposit.
    (added : middle.validators.data = state.validators.data.push
      (getValidatorFromDeposit preset fork first.pubkey first.withdrawalCredentials first.amount
        (depositExtras config state first))) :
    -- The key of the second deposit is found at the size of the old registry.
    middle.validators.data.findIdx? (·.pubkey == depositRegistryKey fork second.pubkey) =
      some state.validators.data.size := by
  -- The validator of a deposit has the key of the deposit, in the form of the registry.
  have key : (getValidatorFromDeposit preset fork first.pubkey first.withdrawalCredentials
      first.amount (depositExtras config state first)).pubkey =
        depositRegistryKey fork first.pubkey := rfl
  rw [added, Array.findIdx?_push, sameKey, new]
  simp [key]

/-- From PQ the first of two deposits to a new key gives the validator of that key.

That validator has the withdrawal credentials of the first deposit.

The second adds its amount to that balance.

No hypothesis checks a signature, and none reads the credentials of the second deposit. -/
theorem applyPendingDeposit_pq_newKey_topUp (pq : .pq ≤ fork)
    -- No validator has the key of the first deposit.
    (new : state.validators.data.findIdx? (·.pubkey == depositRegistryKey fork first.pubkey) =
      none)
    -- The second deposit names the same key.
    (sameKey : depositRegistryKey fork second.pubkey = depositRegistryKey fork first.pubkey)
    -- The withdrawal credentials of the first deposit are not BLS credentials.
    (notBls : first.withdrawalCredentials[0] ≠ BLS_WITHDRAWAL_PREFIX[0])
    -- The registry and the balances have one entry for each validator.
    (holds : BalancesMatch state)
    -- The first deposit takes `state` to `middle`.
    (one : applyPendingDeposit config checks state first = .ok middle)
    -- The second deposit takes `middle` to `after`.
    (two : applyPendingDeposit config checks middle second = .ok after) :
    -- The registry gets the validator of the first deposit at its end.
    after.validators.data = state.validators.data.push (getValidatorFromDeposit preset fork
        first.pubkey first.withdrawalCredentials first.amount
        (depositExtras config state first)) ∧
      -- The balances get the sum of both amounts at their end.
      after.balances.data = state.balances.data.push (first.amount + second.amount) := by
  obtain ⟨added, funded⟩ := addValidatorToRegistry_push
    (addValidatorToRegistry_of_applyPendingDeposit_pq pq new notBls one) holds
  have known := findIdx?_push_newKey (config := config) new sameKey added
  simp only [applyPendingDeposit, known, liftAccessor_ok, bind_ok_iff] at two
  obtain ⟨index, lifted, raised⟩ := two
  -- The index of the top-up is the size of the old registry.
  rw [liftArith, mapError_ok_iff, ofNatChecked_ok_iff] at lifted
  obtain ⟨inside, -, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
  exact ⟨added, set_push_last funded (lifted.2.trans holds.symm) inside⟩

/-- From PQ a second deposit to a new key applies exactly when both amounts sum below `2^64`.

So both deposits apply whenever the first applies and the two amounts sum below `2^64`. -/
theorem applyPendingDeposit_pq_newKey_topUp_ok_iff (pq : .pq ≤ fork)
    -- No validator has the key of the first deposit.
    (new : state.validators.data.findIdx? (·.pubkey == depositRegistryKey fork first.pubkey) =
      none)
    -- The second deposit names the same key.
    (sameKey : depositRegistryKey fork second.pubkey = depositRegistryKey fork first.pubkey)
    -- The withdrawal credentials of the first deposit are not BLS credentials.
    (notBls : first.withdrawalCredentials[0] ≠ BLS_WITHDRAWAL_PREFIX[0])
    -- The registry and the balances have one entry for each validator.
    (holds : BalancesMatch state)
    -- The first deposit takes `state` to `middle`.
    (one : applyPendingDeposit config checks state first = .ok middle) :
    -- The second deposit applies to `middle` exactly when both amounts sum below `2^64`.
    (∃ after, applyPendingDeposit config checks middle second = .ok after) ↔
      first.amount.toNat + second.amount.toNat < 2 ^ 64 := by
  have registered := addValidatorToRegistry_of_applyPendingDeposit_pq pq new notBls one
  obtain ⟨added, funded⟩ := addValidatorToRegistry_push registered holds
  have known := findIdx?_push_newKey (config := config) new sameKey added
  -- The size of the old registry fits 64 bits, and is the size of the old balances.
  have small := addValidatorToRegistry_size_lt registered
  have last : state.validators.data.size = state.balances.data.size := holds.symm
  have inside : state.validators.data.size < middle.balances.data.size := by
    rw [funded, Array.size_push, last]
    exact Nat.lt_succ_self _
  -- The balance at that index is the amount of the first deposit.
  have held : middle.balances.data[state.validators.data.size] = first.amount :=
    getElem_push_last funded last inside
  simp only [applyPendingDeposit, known, liftAccessor_ok, bind_ok_iff, liftArith, mapError_ok_iff,
    ofNatChecked_ok_iff]
  constructor
  · rintro ⟨_, index, ⟨-, same⟩, raised⟩
    obtain ⟨within, room, -⟩ := increaseBalance_eq_ok_iff.mp raised
    rwa [getElem_push_last funded (same.trans last) within] at room
  · intro fits
    have sized := UInt64.toNat_ofNat_of_lt' small
    refine ⟨_, UInt64.ofNat state.validators.data.size, ⟨small, sized⟩,
      increaseBalance_eq_ok_iff.mpr ⟨?_, ?_, rfl⟩⟩
    · rwa [sized]
    · simpa [sized, held] using fits

end EthLib.Consensus
