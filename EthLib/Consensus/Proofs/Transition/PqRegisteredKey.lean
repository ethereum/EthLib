module

public import EthLib.Consensus.Proofs.Transition.Operations
public import EthLib.Consensus.Proofs.Transition.ValidatorKeysPq

/-!
# Proofs: a key registered before PQ names its validator until a deposit reaches it

After the upgrade, the steps of a chain keep the keys as a prefix and keep them distinct.

So the search for a registered key finds its validator.

A deposit to that key raises the balance of that validator.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Cryptography.Xmss

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {pre : BeaconState preset .hegota} {post : BeaconState preset .pq} {position : Nat}
  {pqData : Vector UInt8 80}

/-- After the upgrade to PQ, a registered validator holds the request form of its registered key.
-/
private theorem upgradeToPq_registered_pubkey
    -- The upgrade takes `pre` to `post`.
    (computed : upgradeToPq config pre = .ok post)
    -- The registry before the upgrade has a validator at `position`.
    (inside : position < pre.validators.data.size)
    -- That validator has a registration with `pqData`.
    (registered : (validatorPqData pre)[position.toUInt64]? = some pqData) :
    -- The validator at `position` after the upgrade holds the request form of the registered key.
    ∃ migrated, post.validators.data[position]? = some migrated ∧
      migrated.pubkey = requestPubkey ⟨pqKey pqData⟩ := by
  obtain ⟨migrated, found, holds⟩ :=
    upgradeToPq_validator computed (Array.getElem?_eq_getElem inside)
  refine ⟨migrated, found, ?_⟩
  rcases holds.pubkey_cases with ⟨data, other, key⟩ | ⟨missing, -⟩
  · rw [registered] at other
    cases other
    exact key
  · rw [registered] at missing
    cases missing

/-- In a state whose distinct keys extend those after the upgrade, a registered key is found.

The search finds the registered validator itself, at its position before the upgrade.

The keys after the upgrade must be distinct. -/
theorem findIdx?_registeredKey {state : BeaconState preset fork}
    -- The upgrade takes `pre` to `post`.
    (computed : upgradeToPq config pre = .ok post)
    -- The registry before the upgrade has a validator at `position`.
    (inside : position < pre.validators.data.size)
    -- That validator has a registration with `pqData`.
    (registered : (validatorPqData pre)[position.toUInt64]? = some pqData)
    -- The keys after the upgrade are a prefix of the keys of `state`.
    (kept : validatorKeys post <+: validatorKeys state)
    -- The keys of `state` are distinct.
    (unique : PubkeysDistinct state) :
    -- The first validator of `state` with the registered key is at `position`.
    state.validators.data.findIdx? (·.pubkey == requestPubkey ⟨pqKey pqData⟩) = some position := by
  obtain ⟨migrated, found, key⟩ := upgradeToPq_registered_pubkey computed inside registered
  obtain ⟨current, currentFound, same⟩ := validators_getElem?_of_validatorKeys_prefix kept found
  obtain ⟨small, rfl⟩ := Array.getElem?_eq_some_iff.mp currentFound
  refine Array.findIdx?_eq_some_iff_getElem.mpr ⟨small, by simp [same, key], ?_⟩
  -- A validator before `position` with that key would share it with the one at `position`.
  intro other lt holds
  have equal := unique.index_eq (Array.getElem?_eq_getElem (Nat.lt_trans lt small))
    (Array.getElem?_eq_getElem small) (by simpa [same, key] using holds)
  omega

/-- Along a chain from the upgrade to PQ, a registered key names the registered validator itself.

No two validators may share a key before the upgrade, and no two registrations a key.

Two BLS keys must not derive one legacy key, a collision of SHAKE256 at 40 bytes. -/
theorem findIdx?_registeredKey_of_chainSteps {last : ForkedBeaconState preset}
    -- The upgrade takes `pre` to `post`.
    (computed : upgradeToPq config pre = .ok post)
    -- No two validators share a key before the upgrade.
    (distinct : PubkeysDistinct pre)
    -- No two registrations share a key.
    (registrations : PqRegistrationsDistinct pre ⟨Nat.le_refl _, by decide⟩)
    -- No two keys before the upgrade derive one legacy key.
    (noCollision : ¬ LegacyKeyCollision (validatorKeys pre))
    -- The registry before the upgrade has a validator at `position`.
    (inside : position < pre.validators.data.size)
    -- That validator has a registration with `pqData`.
    (registered : (validatorPqData pre)[position.toUInt64]? = some pqData)
    -- Steps of a chain take the upgraded state to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨.pq, post⟩ last) :
    -- The first validator of `last` with the registered key is at `position`.
    last.state.validators.data.findIdx? (·.pubkey == requestPubkey ⟨pqKey pqData⟩) =
      some position := by
  have upgraded := (upgradeToPq_pubkeysDistinct computed distinct registrations).resolve_right
    noCollision
  -- The chain starts at PQ, so it never crosses into it.
  obtain ⟨kept, keptDistinct⟩ :=
    validatorKeys_prefix_and_distinct_of_chainSteps steps (.inr (Nat.le_refl _))
  exact findIdx?_registeredKey computed inside registered kept (keptDistinct upgraded)

/-- A deposit to a key registered before PQ raises the balance of the registered validator.

It holds in any state whose distinct keys extend those after the upgrade.

A chain from the upgrade keeps that, by `validatorKeys_prefix_and_distinct_of_chainSteps`.

No hypothesis reads the withdrawal credentials of the deposit, and none checks a signature. -/
theorem applyPendingDeposit_registeredKey {state after : BeaconState preset fork}
    {deposit : PendingDeposit}
    -- The upgrade takes `pre` to `post`.
    (computed : upgradeToPq config pre = .ok post)
    -- The registry before the upgrade has a validator at `position`.
    (inside : position < pre.validators.data.size)
    -- That validator has a registration with `pqData`.
    (registered : (validatorPqData pre)[position.toUInt64]? = some pqData)
    -- The keys after the upgrade are a prefix of the keys of `state`.
    (kept : validatorKeys post <+: validatorKeys state)
    -- The keys of `state` are distinct.
    (unique : PubkeysDistinct state)
    -- The deposit names the registered key, in the form of the registry.
    (named : depositRegistryKey fork deposit.pubkey = requestPubkey ⟨pqKey pqData⟩)
    -- The deposit takes `state` to `after`.
    (applied : applyPendingDeposit config checks state deposit = .ok after) :
    -- The index of `position` is below `2^64`.
    ∃ index : ValidatorIndex, index.toNat = position ∧
      -- The deposit raises the balance at that index by its amount.
      increaseBalance state index deposit.amount = .ok after := by
  have found := findIdx?_registeredKey computed inside registered kept unique
  rw [← named] at found
  exact applyPendingDeposit_known_increase found applied

end EthLib.Consensus
