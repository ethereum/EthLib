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
      (validatorOfDeposit preset fork first.pubkey first.withdrawalCredentials first.amount
        (depositExtras config state first))) :
    -- The key of the second deposit is found at the size of the old registry.
    middle.validators.data.findIdx? (·.pubkey == depositRegistryKey fork second.pubkey) =
      some state.validators.data.size := by
  -- The validator of a deposit has the key of the deposit, in the form of the registry.
  have key : (validatorOfDeposit preset fork first.pubkey first.withdrawalCredentials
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
    after.validators.data = state.validators.data.push (validatorOfDeposit preset fork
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

/-! ## Builders -/

variable {gloas : .glamsterdam ≤ fork} {opening topUp : BuilderDepositRequest}

/-- A registry that takes one builder with a new key has that key at the index of the builder only.

The builder replaces the entry at the index, or joins the end. -/
private theorem getElem_of_set_or_push {registry result : Array Builder} {builder : Builder}
    {key : BLSPubkey} {index position : Nat}
    -- No builder of the old registry has the key.
    (absent : ∀ other ∈ registry, other.pubkey ≠ key)
    -- The new registry has the builder in place of the entry at the index, or at its end.
    (shape : (∃ inside : index < registry.size, result = registry.set index builder inside) ∨
      (index = registry.size ∧ result = registry.push builder))
    -- A position of the new registry has the key.
    (within : position < result.size) (keyed : result[position].pubkey = key) :
    -- The position is the index, and its entry is the builder.
    position = index ∧ result[position] = builder := by
  rcases shape with ⟨inside, rfl⟩ | ⟨rfl, rfl⟩
  · by_cases same : index = position
    · subst same
      exact ⟨rfl, Array.getElem_set_self inside⟩
    · have old : position < registry.size := by simpa using within
      rw [Array.getElem_set_ne inside old same] at keyed
      exact absurd keyed (absent _ (Array.getElem_mem old))
  · by_cases old : position < registry.size
    · rw [Array.getElem_push_lt old] at keyed
      exact absurd keyed (absent _ (Array.getElem_mem old))
    · have last : position = registry.size := by
        have bound : position < registry.size + 1 := by simpa using within
        omega
      subst last
      exact ⟨rfl, Array.getElem_push_eq⟩

/-- From PQ a builder deposit to a new key gives the registry a builder with that key.

Each entry with the key has the execution address and the amount of the deposit.

No signature is checked. -/
private theorem newKey_of_builderDeposit (pq : .pq ≤ fork)
    -- The deposit has the builder prefix.
    (prefixed : isBuilderWithdrawalCredential opening.withdrawalCredentials = true)
    -- No builder has the key of the deposit.
    (new : findBuilderByPubkey state gloas (depositRegistryKey fork opening.pubkey) = none)
    -- The deposit takes `state` to `middle`.
    (one : processBuilderDepositRequest config checks state gloas opening = .ok middle) :
    -- A builder of `middle` has the key.
    (∃ builder ∈ (middle.builders gloas).data,
      builder.pubkey = depositRegistryKey fork opening.pubkey) ∧
      -- Each position of `middle` with the key is below `2^64`.
      ∀ (position : Nat) (within : position < (middle.builders gloas).data.size),
        ((middle.builders gloas).data[position]).pubkey = depositRegistryKey fork opening.pubkey →
          position < 2 ^ 64 ∧
          -- Its builder has the execution address of the deposit.
          ((middle.builders gloas).data[position]).executionAddress =
            credentialAddress opening.withdrawalCredentials ∧
          -- Its balance is the amount of the deposit.
          ((middle.builders gloas).data[position]).balance = opening.amount ∧
          -- It has not started to exit, or a new withdrawable epoch fits 64 bits.
          (((middle.builders gloas).data[position]).withdrawableEpoch = FAR_FUTURE_EPOCH ∨
            (getCurrentEpoch middle).toNat + config.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat <
              2 ^ 64) := by
  have absent : ∀ other ∈ (state.builders gloas).data,
      other.pubkey ≠ depositRegistryKey fork opening.pubkey := fun other member same =>
    Array.findFinIdx?_eq_none_iff.mp new other member (beq_iff_eq.mpr same)
  rw [processBuilderDepositRequest_spec] at one
  simp only [prefixed, Bool.true_eq_false, ↓reduceIte, new, pq, true_and] at one
  split at one
  · rename_i small
    split at one
    · cases one
    · rename_i fine
      -- A legacy key starts the exit at once, and then the new epoch fits.
      have exiting : (if isLegacyPubkey opening.pubkey.bytes = true then
            getCurrentEpoch state + config.MIN_BUILDER_WITHDRAWABILITY_DELAY
          else FAR_FUTURE_EPOCH) = FAR_FUTURE_EPOCH ∨
          (getCurrentEpoch state).toNat + config.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat <
            2 ^ 64 := by
        by_cases legacy : isLegacyPubkey opening.pubkey.bytes = true
        · exact .inr (Decidable.byContradiction fun no => fine ⟨legacy, no⟩)
        · exact .inl (by simp only [legacy, Bool.false_eq_true, ↓reduceIte])
      split at one
      · rename_i inside
        have built := Except.ok.inj one
        -- The registry of `middle` has the new builder in place of the entry at the index.
        have shape : (middle.builders gloas).data =
            (state.builders gloas).data.set (getIndexForNewBuilder state gloas) _ inside :=
          (congrArg (fun other : BeaconState preset fork => (other.builders gloas).data) built).symm
        have epoch : getCurrentEpoch middle = getCurrentEpoch state := by
          rw [← built]
          rfl
        refine ⟨⟨_, by rw [shape]; exact Array.mem_set inside, rfl⟩,
          fun position within keyed => ?_⟩
        obtain ⟨rfl, same⟩ :=
          getElem_of_set_or_push absent (.inl ⟨inside, shape⟩) within keyed
        rw [same, epoch]
        exact ⟨small, rfl, rfl, exiting⟩
      · rename_i outside
        have built := Except.ok.inj one
        -- The registry of `middle` has the new builder at its end.
        have shape : (middle.builders gloas).data = (state.builders gloas).data.push _ :=
          (congrArg (fun other : BeaconState preset fork => (other.builders gloas).data) built).symm
        have epoch : getCurrentEpoch middle = getCurrentEpoch state := by
          rw [← built]
          rfl
        have atEnd : getIndexForNewBuilder state gloas = (state.builders gloas).data.size :=
          Nat.le_antisymm (getIndexForNewBuilder_le_size state gloas) (Nat.le_of_not_lt outside)
        refine ⟨⟨_, by rw [shape]; exact Array.mem_push_self, rfl⟩,
          fun position within keyed => ?_⟩
        obtain ⟨rfl, same⟩ :=
          getElem_of_set_or_push absent (.inr ⟨atEnd, shape⟩) within keyed
        rw [same, epoch]
        exact ⟨small, rfl, rfl, exiting⟩
  · cases one

/-- From PQ the first of two builder deposits to a new key gives the builder of that key.

That builder has the execution address of the first deposit.

The second adds its amount to that balance.

No hypothesis checks a signature, and none reads the address of the second deposit. -/
theorem processBuilderDepositRequest_pq_newKey_topUp (pq : .pq ≤ fork)
    -- The first deposit has the builder prefix.
    (openingPrefixed : isBuilderWithdrawalCredential opening.withdrawalCredentials = true)
    -- The second deposit has the builder prefix.
    (topUpPrefixed : isBuilderWithdrawalCredential topUp.withdrawalCredentials = true)
    -- No builder has the key of the first deposit.
    (new : findBuilderByPubkey state gloas (depositRegistryKey fork opening.pubkey) = none)
    -- The second deposit names the same key.
    (sameKey : depositRegistryKey fork topUp.pubkey = depositRegistryKey fork opening.pubkey)
    -- The first deposit takes `state` to `middle`.
    (one : processBuilderDepositRequest config checks state gloas opening = .ok middle)
    -- The second deposit takes `middle` to `after`.
    (two : processBuilderDepositRequest config checks middle gloas topUp = .ok after) :
    -- A builder of `after` has the key of the deposits.
    ∃ builder ∈ (after.builders gloas).data,
      builder.pubkey = depositRegistryKey fork opening.pubkey ∧
        -- Its execution address is the one that the first deposit names.
        builder.executionAddress = credentialAddress opening.withdrawalCredentials ∧
        -- Its balance is the sum of both amounts.
        builder.balance = opening.amount + topUp.amount := by
  obtain ⟨⟨builder, member, named⟩, facts⟩ :=
    newKey_of_builderDeposit pq openingPrefixed new one
  rw [processBuilderDepositRequest_spec] at two
  simp only [topUpPrefixed, Bool.true_eq_false, ↓reduceIte, sameKey] at two
  cases found :
      findBuilderByPubkey middle gloas (depositRegistryKey fork opening.pubkey) with
  | none =>
    -- The builder of the first deposit has the key, so the search finds a builder.
    exact absurd (beq_iff_eq.mpr named) (Array.findFinIdx?_eq_none_iff.mp found builder member)
  | some index =>
    simp only [found] at two
    -- The builder that the search finds has the key, so it is the builder of the first deposit.
    have keyed : ((middle.builders gloas).data[index.val]'index.isLt).pubkey =
        depositRegistryKey fork opening.pubkey :=
      beq_iff_eq.mp (Array.findFinIdx?_eq_some_iff.mp found).1
    obtain ⟨-, paid, funded, -⟩ := facts index.val index.isLt keyed
    split at two
    · split at two
      · cases two
      · split at two
        · cases two
          exact ⟨_, Array.mem_set index.isLt, keyed, paid,
            congrArg (· + topUp.amount) funded⟩
        · cases two
    · cases two

/-- From PQ a second builder deposit to a new key applies exactly when the amounts fit.

They fit when they sum below `2^64`.

So both deposits apply whenever the first applies and the two amounts sum below `2^64`. -/
theorem processBuilderDepositRequest_pq_newKey_topUp_ok_iff (pq : .pq ≤ fork)
    -- The first deposit has the builder prefix.
    (openingPrefixed : isBuilderWithdrawalCredential opening.withdrawalCredentials = true)
    -- The second deposit has the builder prefix.
    (topUpPrefixed : isBuilderWithdrawalCredential topUp.withdrawalCredentials = true)
    -- No builder has the key of the first deposit.
    (new : findBuilderByPubkey state gloas (depositRegistryKey fork opening.pubkey) = none)
    -- The second deposit names the same key.
    (sameKey : depositRegistryKey fork topUp.pubkey = depositRegistryKey fork opening.pubkey)
    -- The first deposit takes `state` to `middle`.
    (one : processBuilderDepositRequest config checks state gloas opening = .ok middle) :
    -- The second deposit applies to `middle` exactly when both amounts sum below `2^64`.
    (∃ after, processBuilderDepositRequest config checks middle gloas topUp = .ok after) ↔
      opening.amount.toNat + topUp.amount.toNat < 2 ^ 64 := by
  obtain ⟨⟨builder, member, named⟩, facts⟩ :=
    newKey_of_builderDeposit pq openingPrefixed new one
  rw [processBuilderDepositRequest_spec]
  simp only [topUpPrefixed, Bool.true_eq_false, ↓reduceIte, sameKey]
  cases found :
      findBuilderByPubkey middle gloas (depositRegistryKey fork opening.pubkey) with
  | none =>
    exact absurd (beq_iff_eq.mpr named) (Array.findFinIdx?_eq_none_iff.mp found builder member)
  | some index =>
    have keyed : ((middle.builders gloas).data[index.val]'index.isLt).pubkey =
        depositRegistryKey fork opening.pubkey :=
      beq_iff_eq.mp (Array.findFinIdx?_eq_some_iff.mp found).1
    obtain ⟨small, -, funded, exiting⟩ := facts index.val index.isLt keyed
    -- The balance that the search finds is the amount of the first deposit.
    have swap := congrArg (fun balance : Gwei => balance.toNat + topUp.amount.toNat < 2 ^ 64) funded
    simp only [small, ↓reduceIte]
    split
    · -- A builder that exits at once has an epoch that fits, so no epoch overflows.
      rename_i overflows
      rcases exiting with far | fits
      · exact absurd far overflows.1.1
      · exact absurd fits overflows.2
    · split
      · rename_i fits
        exact ⟨fun _ => Eq.mp swap fits, fun _ => ⟨_, rfl⟩⟩
      · rename_i exceeds
        refine ⟨fun applied => ?_, fun fits => absurd (Eq.mpr swap fits) exceeds⟩
        obtain ⟨_, applied⟩ := applied
        cases applied

end EthLib.Consensus
