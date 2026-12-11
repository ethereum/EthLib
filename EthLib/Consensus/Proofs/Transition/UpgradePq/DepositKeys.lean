module

public import EthLib.Consensus.Proofs.DepositPubkey
public import EthLib.Consensus.Proofs.Transition.UpgradePq.PendingDeposits

/-!
# Proofs: the key of each pending deposit across the upgrade to PQ

The upgrade keeps each pending deposit in its place, and these theorems read one deposit.

A deposit for the key of a validator names the request form of that validator's PQ key.

So the registry key that the deposit names is the key of that validator.

A deposit for a key of no validator is unchanged.

It is legacy exactly when its key field does not start with the zero prefix.

[EIP-8530, Key Migration][eip] specifies the upgrade.

[eip]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#key-migration
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config}

/-- The pending deposits at PQ are as many as at Heze. -/
theorem computePendingDeposits_size (pre : BeaconState preset .hegota)
    (validators : Array Validator) :
    (computePendingDeposits pre validators).data.size =
      (pre.pendingDeposits (by decide)).data.size := by
  simp [computePendingDeposits]

/-- The pending deposit at a position at PQ, from the deposit at that position at Heze.

The validators of Heze are paired with the given PQ forms, position by position.

The first pair whose Heze validator has its key gives the request form of that leanXMSS key.

A deposit that matches no pair stays as it is.

Every other field stays. -/
theorem computePendingDeposits_getElem (pre : BeaconState preset .hegota)
    (validators : Array Validator) (i : Nat)
    (inside : i < (pre.pendingDeposits (by decide)).data.size) :
    (computePendingDeposits pre validators).data[i]'
        ((computePendingDeposits_size pre validators).symm ▸ inside) =
      match (pre.validators.data.zip validators).find?
          (·.1.pubkey == ((pre.pendingDeposits (by decide)).data[i]).pubkey) with
      | some (_, validator) =>
        { (pre.pendingDeposits (by decide)).data[i] with
          pubkey := requestPubkey validator.xmssPubkey }
      | none => (pre.pendingDeposits (by decide)).data[i] := by
  simp only [computePendingDeposits, Array.getElem_map]
  rfl

/-- In two zipped arrays of equal size, the first match is the pair at the first left match. -/
private theorem find?_zip_of_findIdx? {α β : Type} {as : Array α} {bs : Array β}
    {p : α → Bool} {position : Nat} (same : bs.size = as.size)
    (first : as.findIdx? p = some position) :
    ∃ (inside : position < as.size) (inside' : position < bs.size),
      (as.zip bs).find? (fun pair => p pair.1) = some (as[position], bs[position]) := by
  obtain ⟨inside, hit, earlier⟩ := Array.findIdx?_eq_some_iff_getElem.mp first
  refine ⟨inside, by omega, Array.find?_eq_some_iff_getElem.mpr ⟨hit, position,
    by simp [same, inside], by simp, fun j before => ?_⟩⟩
  simpa using earlier j before

/-- A migrated validator holds the request form of its leanXMSS key. -/
private theorem pqMigrated_keysAt {pre : BeaconState preset .hegota} {index : ValidatorIndex}
    {validator migrated : Validator} (holds : PqMigrated config pre index validator migrated) :
    migrated.pubkey = requestPubkey migrated.xmssPubkey := by
  unfold PqMigrated at holds
  split at holds
  · subst holds
    rfl
  · obtain ⟨-, rfl⟩ := holds
    rfl

/-- After the upgrade to PQ, a deposit for the key of a validator names its PQ key in request form.

The validator is the first one with the key before the upgrade. -/
theorem upgradeToPq_pendingDeposit_pubkey {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} (upgraded : upgradeToPq config pre = .ok after)
    {index position : Nat} (queued : index < (pre.pendingDeposits (by decide)).data.size)
    (first : pre.validators.data.findIdx?
      (·.pubkey == ((pre.pendingDeposits (by decide)).data[index]).pubkey) = some position) :
    ∃ (queued' : index < (after.pendingDeposits (by decide)).data.size)
      (inside : position < after.validators.data.size),
      ((after.pendingDeposits (by decide)).data[index]).pubkey =
        requestPubkey (after.validators.data[position]).xmssPubkey := by
  obtain ⟨validators, _, _, _, _, computed, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp upgraded
  obtain ⟨same, -, -⟩ := computeValidators_ok computed
  -- The first validator with the key is the first match among the zipped validators.
  obtain ⟨_, inside', found⟩ := find?_zip_of_findIdx? same first
  -- The queue after has the size of the queue before.
  have sized : index < (computePendingDeposits pre validators).data.size := by
    simpa [computePendingDeposits] using queued
  refine ⟨sized, inside', ?_⟩
  show ((computePendingDeposits pre validators).data[index]'sized).pubkey =
    requestPubkey validators[position].xmssPubkey
  -- The deposit takes the request form of the leanXMSS key of that validator.
  simp only [computePendingDeposits, Array.getElem_map]
  rw [found]

/-- After the upgrade to PQ, a deposit for the key of a validator names that validator's key.

The validator is the first one with the key before the upgrade. -/
theorem upgradeToPq_pendingDeposit_registryKey {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} (upgraded : upgradeToPq config pre = .ok after)
    {index position : Nat} (queued : index < (pre.pendingDeposits (by decide)).data.size)
    (first : pre.validators.data.findIdx?
      (·.pubkey == ((pre.pendingDeposits (by decide)).data[index]).pubkey) = some position) :
    ∃ (queued' : index < (after.pendingDeposits (by decide)).data.size)
      (inside : position < after.validators.data.size),
      depositRegistryKey .pq ((after.pendingDeposits (by decide)).data[index]).pubkey =
        (after.validators.data[position]).pubkey := by
  obtain ⟨queued', inside, named⟩ := upgradeToPq_pendingDeposit_pubkey upgraded queued first
  refine ⟨queued', inside, ?_⟩
  -- The registry key of a request form is that form.
  rw [named]
  simp only [depositRegistryKey, requestPubkey, computeDepositPubkey_prefixed]
  -- The validator holds the request form of its leanXMSS key at PQ.
  obtain ⟨validators, _, _, _, _, computed, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp upgraded
  obtain ⟨same, -, migrated⟩ := computeValidators_ok computed
  have before : position < pre.validators.data.size := by
    have : position < validators.size := inside
    omega
  exact (pqMigrated_keysAt (migrated position before)).symm

/-- After the upgrade to PQ, a pending deposit for a key of no validator is unchanged. -/
theorem upgradeToPq_pendingDeposit_of_new {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} (upgraded : upgradeToPq config pre = .ok after)
    {index : Nat} (queued : index < (pre.pendingDeposits (by decide)).data.size)
    (new : ∀ validator ∈ pre.validators.data,
      validator.pubkey ≠ ((pre.pendingDeposits (by decide)).data[index]).pubkey) :
    ∃ queued' : index < (after.pendingDeposits (by decide)).data.size,
      (after.pendingDeposits (by decide)).data[index] =
        (pre.pendingDeposits (by decide)).data[index] := by
  obtain ⟨validators, _, _, _, _, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp upgraded
  -- The queue after has the size of the queue before.
  have sized : index < (computePendingDeposits pre validators).data.size := by
    simpa [computePendingDeposits] using queued
  refine ⟨sized, ?_⟩
  -- No zipped validator holds the key, so the deposit is kept.
  have missing : (pre.validators.data.zip validators).find?
      (·.1.pubkey == ((pre.pendingDeposits (by decide)).data[index]).pubkey) = none := by
    rw [Array.find?_eq_none]
    rintro ⟨validator, _⟩ member
    simpa using new validator (Array.of_mem_zip member).1
  show (computePendingDeposits pre validators).data[index]'sized = _
  simp only [computePendingDeposits, Array.getElem_map]
  rw [missing]

end EthLib.Consensus
