module

public import EthLib.Consensus.Proofs.Transition.UpgradePq

/-!
# Proofs: from PQ a deposit to a key registered before the upgrade tops up its validator

At the upgrade to PQ, a validator with a registration takes the registered leanXMSS key.

A later deposit that names that key adds no validator, whatever its withdrawal credentials.

Its amount goes to a validator that holds the key, with credentials from before the upgrade.

So a deposit contract that refuses keys already in use must know every registered key.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {pre : BeaconState preset .hegota} {post after : BeaconState preset .pq}
  {deposit : PendingDeposit} {position : Nat} {pqData : Vector UInt8 80}

/-- After the upgrade to PQ, a registered validator holds the request form of its registered key.

It keeps the withdrawal credentials that it had before the upgrade. -/
theorem upgradeToPq_registered_validator
    -- The upgrade takes `pre` to `post`.
    (computed : upgradeToPq config pre = .ok post)
    -- The registry before the upgrade has a validator at `position`.
    (inside : position < pre.validators.data.size)
    -- That validator has a registration with `pqData`.
    (registered : (validatorPqData pre)[position.toUInt64]? = some pqData) :
    -- The registry after the upgrade has a validator at `position`.
    ∃ inPost : position < post.validators.data.size,
      -- It holds the request form of the registered key.
      post.validators.data[position].pubkey = requestPubkey ⟨pqKey pqData⟩ ∧
        -- It keeps its withdrawal credentials.
        post.validators.data[position].withdrawalCredentials =
          pre.validators.data[position].withdrawalCredentials := by
  obtain ⟨migrated, found, holds⟩ :=
    upgradeToPq_validator computed (Array.getElem?_eq_getElem inside)
  obtain ⟨inPost, rfl⟩ := Array.getElem?_eq_some_iff.mp found
  refine ⟨inPost, ?_, holds.kept.2.2⟩
  unfold PqMigrated at holds
  rw [registered] at holds
  rw [holds]

/-- From PQ a deposit to a key registered before the upgrade adds no validator.

It adds its amount to the balance of a validator that holds that key.

That validator has the withdrawal credentials it had before the upgrade.

No hypothesis reads the withdrawal credentials of the deposit, and none checks a signature. -/
theorem applyPendingDeposit_upgradeToPq_registered
    -- The upgrade takes `pre` to `post`.
    (computed : upgradeToPq config pre = .ok post)
    -- The registry before the upgrade has a validator at `position`.
    (inside : position < pre.validators.data.size)
    -- That validator has a registration with `pqData`.
    (registered : (validatorPqData pre)[position.toUInt64]? = some pqData)
    -- The deposit names the registered key.
    (named : depositRegistryKey .pq deposit.pubkey = requestPubkey ⟨pqKey pqData⟩)
    -- The deposit takes `post` to `after`.
    (applied : applyPendingDeposit config checks post deposit = .ok after) :
    -- The registry does not change.
    after.validators = post.validators ∧
      -- A validator at or before `position` holds the key, with its old credentials.
      ∃ (index : Nat) (validator old : Validator), index ≤ position ∧
        post.validators.data[index]? = some validator ∧
        validator.pubkey = requestPubkey ⟨pqKey pqData⟩ ∧
        pre.validators.data[index]? = some old ∧
        validator.withdrawalCredentials = old.withdrawalCredentials ∧
        -- Its balance grows by the amount of the deposit.
        ∃ balanced : index < post.balances.data.size,
          after = post.putBalance index balanced (post.balances.data[index] + deposit.amount) := by
  obtain ⟨inPost, key, -⟩ := upgradeToPq_registered_validator computed inside registered
  -- The validator at `position` holds the key of the deposit.
  have atPosition : (post.validators.data[position].pubkey ==
      depositRegistryKey .pq deposit.pubkey) = true := by
    simp [key, named]
  cases found : post.validators.data.findIdx?
      (·.pubkey == depositRegistryKey .pq deposit.pubkey) with
  | none =>
    -- The search cannot miss it.
    have missed := Array.of_findIdx?_eq_none found position
    simp only [Array.getElem?_eq_getElem inPost, atPosition] at missed
    exact absurd trivial missed
  | some first =>
    -- The search finds the first validator that holds it, at or before `position`.
    obtain ⟨small, holds, least⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    have before : first ≤ position := by
      by_contra late
      exact least position (by omega) atPosition
    simp only [applyPendingDeposit, found, liftAccessor_ok, bind_ok_iff] at applied
    obtain ⟨index, lifted, raised⟩ := applied
    rw [liftArith, mapError_ok_iff, ofNatChecked_ok_iff] at lifted
    obtain ⟨balanced, -, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
    have value : index.toNat = first := lifted.2
    subst value
    -- That validator comes from the validator at the same position before the upgrade.
    have preInside : index.toNat < pre.validators.data.size :=
      (upgradeToPq_validators_size computed) ▸ small
    obtain ⟨migrated, migratedAt, kept⟩ :=
      upgradeToPq_validator computed (Array.getElem?_eq_getElem preInside)
    have same : migrated = post.validators.data[index.toNat] :=
      (Array.getElem?_eq_some_iff.mp migratedAt).2.symm
    exact ⟨rfl, index.toNat, post.validators.data[index.toNat], pre.validators.data[index.toNat],
      before, Array.getElem?_eq_getElem small, (beq_iff_eq.mp holds).trans named,
      Array.getElem?_eq_getElem preInside, same ▸ kept.kept.2.2, balanced, rfl⟩

end EthLib.Consensus
