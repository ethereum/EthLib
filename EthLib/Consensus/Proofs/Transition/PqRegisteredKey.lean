module

public import EthLib.Consensus.Proofs.Transition.Operations
public import EthLib.Consensus.Proofs.Transition.ValidatorKeysPq

/-!
# Proofs: a key registered before PQ names its validator along a chain

After the upgrade to PQ, only a validator registered for itself holds the key it registered.

The steps of a chain keep the keys as a prefix, so the search for that key still finds it.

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
    -- The validator at `position` after the upgrade is `migrated`.
    ∃ migrated, post.validators.data[position]? = some migrated ∧
      -- It holds the request form of its registered key.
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

/-- After the upgrade to PQ, no other validator holds the registered key of a validator.

Another registered validator holds the key of another registration, and registration keys differ.

An unregistered one holds a legacy key, and the upgrade drops a registration of a legacy key. -/
private theorem upgradeToPq_registeredKey_unique
    -- The upgrade takes `pre` to `post`.
    (computed : upgradeToPq config pre = .ok post)
    -- No two registrations share a key or an owner.
    (registrations : PqRegistrationsDistinct pre ⟨Nat.le_refl _, by decide⟩)
    -- The registry before the upgrade has a validator at `position`.
    (inside : position < pre.validators.data.size)
    -- That validator has a registration with `pqData`.
    (registered : (validatorPqData pre)[position.toUInt64]? = some pqData)
    -- After the upgrade, a validator is at `other`.
    {other : Nat} (otherInside : other < post.validators.data.size)
    -- That validator holds the registered key.
    (holds : post.validators.data[other].pubkey = requestPubkey ⟨pqKey pqData⟩) :
    -- It is the registered validator.
    other = position := by
  obtain ⟨validators, _, _, _, _, computedValidators, _, _, _, _, shape⟩ :=
    upgradeToPq_ok_iff.mp computed
  have same : post.validators.data = validators := by rw [shape]; rfl
  obtain ⟨size, bound, migrated⟩ := computeValidators_ok computedValidators
  have otherPre : other < pre.validators.data.size := by
    rw [← size, ← same]; exact otherInside
  have entry : post.validators.data[other] = validators[other] := by simp only [same]
  rw [entry] at holds
  obtain ⟨r, member, index, self, data, fresh⟩ := validatorPqData_getElem?_eq_some registered
  rcases (migrated other otherPre).pubkey_cases with ⟨dq, foundQ, keyQ⟩ | ⟨-, keyQ⟩ <;>
    rw [keyQ] at holds <;> have inner := requestPubkey_injective holds
  · -- Two registrations for themselves with one key are one registration, with one owner.
    obtain ⟨rq, memberQ, indexQ, selfQ, dataQ, -⟩ := validatorPqData_getElem?_eq_some foundQ
    have keys : rq.distinctKey = r.distinctKey := by
      simp only [ValidatorPQRegistration.distinctKey, self, selfQ, ↓reduceIte, data, dataQ]
      exact congrArg (Sum.inl ∘ XMSSPubkey.bytes) inner
    have sameR := List.inj_on_of_nodup_map registrations.1 (Array.mem_toList_iff.mpr memberQ)
      (Array.mem_toList_iff.mpr member) keys
    have indices : other.toUInt64 = position.toUInt64 := by rw [← indexQ, ← index, sameR]
    have := congrArg UInt64.toNat indices
    rw [Nat.toUInt64_eq, Nat.toUInt64_eq, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact this
  · -- A registered key is the legacy key of no validator.
    exact absurd (congrArg XMSSPubkey.bytes inner) (fresh _ (Array.getElem_mem otherPre))

/-- Right after the upgrade to PQ, the search for a registered key finds its validator.

Of the distinct registrations, only the distinct keys are used. -/
theorem upgradeToPq_findIdx?_registeredKey
    -- The upgrade takes `pre` to `post`.
    (computed : upgradeToPq config pre = .ok post)
    -- No two registrations share a key or an owner.
    (registrations : PqRegistrationsDistinct pre ⟨Nat.le_refl _, by decide⟩)
    -- The registry before the upgrade has a validator at `position`.
    (inside : position < pre.validators.data.size)
    -- That validator has a registration with `pqData`.
    (registered : (validatorPqData pre)[position.toUInt64]? = some pqData) :
    -- The first validator of `post` with the registered key is at `position`.
    post.validators.data.findIdx? (·.pubkey == requestPubkey ⟨pqKey pqData⟩) = some position := by
  obtain ⟨migrated, found, key⟩ := upgradeToPq_registered_pubkey computed inside registered
  obtain ⟨small, rfl⟩ := Array.getElem?_eq_some_iff.mp found
  refine Array.findIdx?_eq_some_iff_getElem.mpr ⟨small, by simp [key], ?_⟩
  intro other lt holds
  have equal := upgradeToPq_registeredKey_unique computed registrations inside registered
    (Nat.lt_trans lt small) (by simpa using holds)
  omega

/-- In a state whose keys extend those after the upgrade, the search for a registered key finds it.

Of the distinct registrations, only the distinct keys are used. -/
theorem findIdx?_registeredKey {state : BeaconState preset fork}
    -- The upgrade takes `pre` to `post`.
    (computed : upgradeToPq config pre = .ok post)
    -- No two registrations share a key or an owner.
    (registrations : PqRegistrationsDistinct pre ⟨Nat.le_refl _, by decide⟩)
    -- The registry before the upgrade has a validator at `position`.
    (inside : position < pre.validators.data.size)
    -- That validator has a registration with `pqData`.
    (registered : (validatorPqData pre)[position.toUInt64]? = some pqData)
    -- The keys after the upgrade are a prefix of the keys of `state`.
    (kept : validatorKeys post <+: validatorKeys state) :
    -- The first validator of `state` with the registered key is at `position`.
    state.validators.data.findIdx? (·.pubkey == requestPubkey ⟨pqKey pqData⟩) = some position := by
  obtain ⟨small, hit, earlier⟩ := Array.findIdx?_eq_some_iff_getElem.mp
    (upgradeToPq_findIdx?_registeredKey computed registrations inside registered)
  -- Each validator of `post` keeps its key at its position in `state`.
  have keeps : ∀ j (lj : j < post.validators.data.size), ∃ lt : j < state.validators.data.size,
      state.validators.data[j].pubkey = post.validators.data[j].pubkey := by
    intro j lj
    obtain ⟨current, found, same⟩ :=
      validators_getElem?_of_validatorKeys_prefix kept (Array.getElem?_eq_getElem lj)
    obtain ⟨lt, rfl⟩ := Array.getElem?_eq_some_iff.mp found
    exact ⟨lt, same⟩
  obtain ⟨lt, same⟩ := keeps position small
  refine Array.findIdx?_eq_some_iff_getElem.mpr ⟨lt, by rw [same]; exact hit, fun j before => ?_⟩
  obtain ⟨_, sameJ⟩ := keeps j (Nat.lt_trans before small)
  rw [sameJ]
  exact earlier j before

/-- Along a chain from the upgrade to PQ, a registered key names the registered validator itself.

Of the distinct registrations, only the distinct keys are used. -/
theorem findIdx?_registeredKey_of_chainSteps {last : ForkedBeaconState preset}
    -- The upgrade takes `pre` to `post`.
    (computed : upgradeToPq config pre = .ok post)
    -- No two registrations share a key or an owner.
    (registrations : PqRegistrationsDistinct pre ⟨Nat.le_refl _, by decide⟩)
    -- The registry before the upgrade has a validator at `position`.
    (inside : position < pre.validators.data.size)
    -- That validator has a registration with `pqData`.
    (registered : (validatorPqData pre)[position.toUInt64]? = some pqData)
    -- Steps of a chain take the upgraded state to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨.pq, post⟩ last) :
    -- The first validator of `last` with the registered key is at `position`.
    last.state.validators.data.findIdx? (·.pubkey == requestPubkey ⟨pqKey pqData⟩) =
      some position :=
  -- The chain starts at PQ, so it never crosses into it.
  findIdx?_registeredKey computed registrations inside registered
    (validatorKeys_prefix_and_distinct_of_chainSteps steps (.inr (Nat.le_refl _))).1

/-- A deposit to a key registered before PQ raises the balance of the registered validator.

It holds in any state whose keys extend those after the upgrade.

No hypothesis reads the withdrawal credentials of the deposit, and none checks a signature. -/
theorem applyPendingDeposit_registeredKey {state after : BeaconState preset fork}
    {deposit : PendingDeposit}
    -- The upgrade takes `pre` to `post`.
    (computed : upgradeToPq config pre = .ok post)
    -- No two registrations share a key or an owner.
    (registrations : PqRegistrationsDistinct pre ⟨Nat.le_refl _, by decide⟩)
    -- The registry before the upgrade has a validator at `position`.
    (inside : position < pre.validators.data.size)
    -- That validator has a registration with `pqData`.
    (registered : (validatorPqData pre)[position.toUInt64]? = some pqData)
    -- The keys after the upgrade are a prefix of the keys of `state`.
    (kept : validatorKeys post <+: validatorKeys state)
    -- The deposit names the registered key, in the form of the registry.
    (named : depositRegistryKey fork deposit.pubkey = requestPubkey ⟨pqKey pqData⟩)
    -- The deposit takes `state` to `after`.
    (applied : applyPendingDeposit config checks state deposit = .ok after) :
    -- The index of `position` is below `2^64`.
    ∃ index : ValidatorIndex, index.toNat = position ∧
      -- The deposit raises the balance at that index by its amount.
      increaseBalance state index deposit.amount = .ok after := by
  have found := findIdx?_registeredKey computed registrations inside registered kept
  rw [← named] at found
  exact applyPendingDeposit_known_increase found applied

end EthLib.Consensus
