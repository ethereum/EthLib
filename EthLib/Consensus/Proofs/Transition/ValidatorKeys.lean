module

public import EthLib.Consensus.Proofs.Transition.Chain
public import EthLib.Consensus.Proofs.Transition.Genesis

/-!
# Proofs: the validator keys along a chain

A chain of beacon states runs from the genesis state, one step at a time.

A step never overwrites the public key of a validator.

So the public keys before a step are a prefix of the keys after it.

Keys that are distinct before a step are distinct after it.

An indexed attestation valid in one state is valid in another with the same signer keys and domain.

The other state may be at a later fork, with the attestation carried to that fork's form.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- A validator keeps its public key at its position when the keys of the registry grow by suffix.

The two states may be at different forks. -/
theorem validators_getElem?_of_validatorKeys_prefix {post : Fork}
    {state : BeaconState preset fork} {after : BeaconState preset post}
    (kept : validatorKeys state <+: validatorKeys after) {i : Nat} {old : Validator}
    (found : state.validators.data[i]? = some old) :
    ∃ current, after.validators.data[i]? = some current ∧ current.pubkey = old.pubkey := by
  obtain ⟨inside, oldEq⟩ := Array.getElem?_eq_some_iff.mp found
  have small : i < (validatorKeys state).length := by simpa [validatorKeys] using inside
  have afterSmall : i < after.validators.data.size := by
    simpa [validatorKeys] using Nat.lt_of_lt_of_le small kept.length_le
  refine ⟨after.validators.data[i], by simp [afterSmall], ?_⟩
  have same := kept.getElem small
  simpa [validatorKeys, oldEq] using same.symm

/-- An indexed attestation in the form of another fork, with the same indices, data and signature.

The bound on the indices of the other fork must be at least that of the first. -/
def IndexedAttestation.atFork {post : Fork} (indexed : IndexedAttestation preset fork)
    (room : maxAttesters preset fork ≤ maxAttesters preset post) :
    IndexedAttestation preset post where
  attestingIndices := ⟨indexed.attestingIndices.data,
    withinBound_forkLimit_same (Nat.le_trans indexed.attestingIndices.size_le_limit room)⟩
  data := indexed.data
  signature := indexed.signature

/-- The bound on the indices of an indexed attestation grows from one fork to a later one.

It needs a committee in each slot, as the bound from Electra counts the committees of a slot. -/
theorem maxAttesters_le_of_le {post : Fork} (later : fork ≤ post)
    (committees : 0 < preset.MAX_COMMITTEES_PER_SLOT.toNat) :
    maxAttesters preset fork ≤ maxAttesters preset post := by
  unfold maxAttesters
  by_cases electra : Fork.pectra ≤ fork
  · have electraPost : Fork.pectra ≤ post := Nat.le_trans electra later
    simp only [electra, electraPost, ↓reduceIte, Nat.le_refl]
  · by_cases electraPost : Fork.pectra ≤ post
    · simp only [electra, electraPost, ↓reduceIte]
      exact Nat.le_mul_of_pos_right _ committees
    · simp only [electra, electraPost, ↓reduceIte, Nat.le_refl]

/-- An indexed attestation in the form of its own fork is itself. -/
theorem IndexedAttestation.atFork_refl (indexed : IndexedAttestation preset fork) :
    indexed.atFork (Nat.le_refl _) = indexed :=
  rfl

/-- An indexed attestation valid in one state is valid, carried, in a state of another fork.

There each signer must name the key that it names in the first state.

The other state must read the fork version of the first at the target epoch of the data.

It must also have the genesis validators root of the first. -/
theorem isValidIndexedAttestation_atFork_of_signerKeys {post : Fork}
    {one : BeaconState preset fork} {other : BeaconState preset post}
    {indexed : IndexedAttestation preset fork}
    (room : maxAttesters preset fork ≤ maxAttesters preset post)
    (valid : isValidIndexedAttestation config checks one indexed = .ok true)
    -- Each signer names in the other state the key that it names in the first.
    (keys : ∀ index ∈ indexed.attestingIndices.data.toList, ∀ validator,
      getValidator one index = .ok validator →
        ∃ current, getValidator other index = .ok current ∧ current.pubkey = validator.pubkey)
    -- The other state reads the fork version of the first at the target epoch of the data.
    (version : other.forkVersions.versionAt indexed.data.target.epoch =
      one.forkVersions.versionAt indexed.data.target.epoch)
    (genesisValidatorsRoot : other.genesisValidatorsRoot = one.genesisValidatorsRoot) :
    isValidIndexedAttestation config checks other (indexed.atFork room) = .ok true := by
  -- Each signer is in the first registry, so it reads one key in either state.
  have read : ∀ index ∈ indexed.attestingIndices.data.toList,
      (Validator.pubkey <$> liftAccessor (getValidator other index)) =
        (Validator.pubkey <$> liftAccessor (getValidator one index)) := by
    intro index member
    obtain ⟨validator, found⟩ : ∃ validator, one.validators.data[index.toNat]? = some validator :=
      ⟨_, Array.getElem?_eq_getElem (isValidIndexedAttestation_lt_size valid index member)⟩
    obtain ⟨current, currentFound, currentKey⟩ :=
      keys index member validator (getValidator_eq_ok_iff.mpr found)
    simp [getValidator_eq_ok_iff.mpr found, currentFound, liftAccessor, Except.mapError,
      Functor.map, Except.map, currentKey]
  have domain : getDomain config other DOMAIN_BEACON_ATTESTER (some indexed.data.target.epoch) =
      getDomain config one DOMAIN_BEACON_ATTESTER (some indexed.data.target.epoch) := by
    simp only [getDomain, Option.getD_some, version, genesisValidatorsRoot]
  unfold isValidIndexedAttestation at valid ⊢
  simp only [IndexedAttestation.atFork, bind_pure_comp, Array.mapM_eq_mapM_toList] at valid ⊢
  -- The two reads of the keys agree on every signer, so the two maps agree.
  rw [mapM_congr read, domain]
  exact valid

/-- An indexed attestation valid in one state is valid in another where each signer keeps its key.

The other state must read the fork version of the first at the target epoch of the data.

It must also have the genesis validators root of the first. -/
theorem isValidIndexedAttestation_of_signerKeys {one other : BeaconState preset fork}
    {indexed : IndexedAttestation preset fork}
    (valid : isValidIndexedAttestation config checks one indexed = .ok true)
    -- Each signer names in the other state the key that it names in the first.
    (keys : ∀ index ∈ indexed.attestingIndices.data.toList, ∀ validator,
      getValidator one index = .ok validator →
        ∃ current, getValidator other index = .ok current ∧ current.pubkey = validator.pubkey)
    -- The other state reads the fork version of the first at the target epoch of the data.
    (version : other.forkVersions.versionAt indexed.data.target.epoch =
      one.forkVersions.versionAt indexed.data.target.epoch)
    (genesisValidatorsRoot : other.genesisValidatorsRoot = one.genesisValidatorsRoot) :
    isValidIndexedAttestation config checks other indexed = .ok true :=
  isValidIndexedAttestation_atFork_of_signerKeys (Nat.le_refl _) valid keys version
    genesisValidatorsRoot

/-- An indexed attestation valid in one state is valid in another state.

The check reads only the keys of the signers, the fork versions and the genesis validators root.

So it is enough that both registries are prefixes of the keys of a common state.

The signers must be in the other registry.

The two states must agree on the fork versions and the genesis validators root. -/
theorem isValidIndexedAttestation_of_keys {post : Fork} {one other : BeaconState preset fork}
    {common : BeaconState preset post}
    {indexed : IndexedAttestation preset fork}
    (valid : isValidIndexedAttestation config checks one indexed = .ok true)
    (oneKeys : validatorKeys one <+: validatorKeys common)
    (otherKeys : validatorKeys other <+: validatorKeys common)
    -- The two states must agree on the fork versions.
    (forkVersions : other.forkVersions = one.forkVersions)
    -- They must also agree on the genesis validators root.
    (genesisValidatorsRoot : other.genesisValidatorsRoot = one.genesisValidatorsRoot)
    -- The signers must be in the other registry.
    (inside : ∀ index ∈ indexed.attestingIndices.data.toList,
      index.toNat < other.validators.data.size) :
    isValidIndexedAttestation config checks other indexed = .ok true := by
  refine isValidIndexedAttestation_of_signerKeys valid (fun index member validator read => ?_)
    (by rw [forkVersions]) genesisValidatorsRoot
  -- Each signer has the key of the common state at its position, in either state.
  have found := getValidator_eq_ok_iff.mp read
  obtain ⟨w, foundOther⟩ : ∃ w, other.validators.data[index.toNat]? = some w :=
    ⟨_, Array.getElem?_eq_getElem (inside index member)⟩
  obtain ⟨c, foundC, keyC⟩ := validators_getElem?_of_validatorKeys_prefix oneKeys found
  obtain ⟨c', foundC', keyC'⟩ := validators_getElem?_of_validatorKeys_prefix otherKeys foundOther
  rw [foundC, Option.some.injEq] at foundC'
  subst foundC'
  exact ⟨w, getValidator_eq_ok_iff.mpr foundOther, keyC'.symm.trans keyC⟩

/-- An indexed attestation valid in one state is valid in another state.

It is enough that the keys of a common state are a prefix of the keys of both.

The signers must be in the registry of that common state.

The two states must agree on the fork versions and the genesis validators root. -/
theorem isValidIndexedAttestation_of_common_keys {post : Fork}
    {one other : BeaconState preset fork} {common : BeaconState preset post}
    {indexed : IndexedAttestation preset fork}
    (valid : isValidIndexedAttestation config checks one indexed = .ok true)
    (oneKeys : validatorKeys common <+: validatorKeys one)
    (otherKeys : validatorKeys common <+: validatorKeys other)
    -- The two states must agree on the fork versions.
    (forkVersions : other.forkVersions = one.forkVersions)
    -- They must also agree on the genesis validators root.
    (genesisValidatorsRoot : other.genesisValidatorsRoot = one.genesisValidatorsRoot)
    -- The signers must be in the registry of the common state.
    (inside : ∀ index ∈ indexed.attestingIndices.data.toList,
      index.toNat < common.validators.data.size) :
    isValidIndexedAttestation config checks other indexed = .ok true := by
  refine isValidIndexedAttestation_of_signerKeys valid (fun index member validator read => ?_)
    (by rw [forkVersions]) genesisValidatorsRoot
  -- Each signer has the key of the common state at its position, in either state.
  obtain ⟨c, foundC⟩ : ∃ c, common.validators.data[index.toNat]? = some c :=
    ⟨_, Array.getElem?_eq_getElem (inside index member)⟩
  obtain ⟨atOne, foundOne, keyOne⟩ := validators_getElem?_of_validatorKeys_prefix oneKeys foundC
  obtain ⟨atOther, foundOther, keyOther⟩ :=
    validators_getElem?_of_validatorKeys_prefix otherKeys foundC
  rw [getValidator_eq_ok_iff.mp read, Option.some.injEq] at foundOne
  subst foundOne
  exact ⟨atOther, getValidator_eq_ok_iff.mpr foundOther, keyOther.trans keyOne.symm⟩

/-- One slot keeps the public keys as a prefix, and keeps distinct keys distinct. -/
theorem keys_advanceSlot {state after : BeaconState preset fork}
    (computed : advanceSlot config checks state = .ok after) :
    validatorKeys state <+: validatorKeys after ∧
      (PubkeysDistinct state → PubkeysDistinct after) := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have first := frame_processSlot run.cachedOk
  -- The epoch step is justification, which keeps the registry, then an epoch frame.
  have second : validatorKeys run.cached <+: validatorKeys run.epoched ∧
      (PubkeysDistinct run.cached → PubkeysDistinct run.epoched) := by
    obtain ⟨_, epochedOk⟩ | ⟨_, unchanged⟩ := processEpochIfLastSlot_cases run.epochedOk
    · obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame epochedOk
      have same : validatorKeys justified = validatorKeys run.cached := by
        unfold validatorKeys
        rw [(processJustificationAndFinalization_keeps justifiedOk).2.2.2.2.2.1]
      have kept := frame.toFrame.pubkeysPrefix
      have distinct := frame.toFrame.pubkeysDistinct
      rw [same] at kept
      unfold PubkeysDistinct at distinct
      rw [same] at distinct
      exact ⟨kept, distinct⟩
    · rw [unchanged]
      exact ⟨List.prefix_refl _, id⟩
  exact ⟨first.pubkeysPrefix.trans second.1, second.2 ∘ first.pubkeysDistinct⟩

/-- One step of a chain keeps the public keys as a prefix, and keeps distinct keys distinct. -/
private theorem keys_chainStep {forked after : ForkedBeaconState preset}
    (step : ChainStep config checks forked after) :
    validatorKeys forked.state <+: validatorKeys after.state ∧
      (PubkeysDistinct forked.state → PubkeysDistinct after.state) := by
  -- The prefix and the distinct keys hold at every fork that the specification covers.
  --
  -- They hold for slots, epochs, blocks and upgrades.
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    -- Each upgrade is an upgrade frame, which carries the keys.
    obtain ⟨kept, distinct⟩ := processUpgrades_induction
      (property := fun upgraded =>
        validatorKeys advanced <+: validatorKeys upgraded.state ∧
          (PubkeysDistinct advanced → PubkeysDistinct upgraded.state))
      (fun holds stepOk =>
        have frame := upgradeFrame_upgradeNext stepOk
        ⟨holds.1.trans frame.pubkeysPrefix, frame.pubkeysDistinct ∘ holds.2⟩)
      ⟨List.prefix_refl _, id⟩ upgraded
    obtain ⟨first, firstDistinct⟩ := keys_advanceSlot advancedOk
    exact ⟨first.trans kept, distinct ∘ firstDistinct⟩
  | block engine signed validateResult computed =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps computed
    have blockOk := blockRun.processedOk
    -- A deposit to a key that a validator has adds no validator.
    --
    -- A deposit to a key that no validator has adds at most one validator.
    --
    -- That validator goes at the end of the registry, with that key.
    --
    -- A deposit with an invalid signature adds none.
    --
    -- From Heze, a pending deposit to a new key with BLS withdrawal credentials adds none.
    --
    -- Before Electra a block credits a deposit at once.
    --
    -- From Electra a block registers a new key with no balance and queues the deposit.
    --
    -- A pending deposit, applied at an epoch, then raises a balance or adds a validator.
    have frame := frame_processBlock blockOk
    exact ⟨frame.pubkeysPrefix, frame.pubkeysDistinct⟩

/-- Along a run of steps of a chain, the public keys of the first state are a prefix of the last.

Keys that are distinct in the first state are distinct in the last.

So a chain from a later state keeps its keys distinct when they are distinct in that state. -/
theorem validatorKeys_prefix_and_distinct_of_chainSteps {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last) :
    validatorKeys first.state <+: validatorKeys last.state ∧
      (PubkeysDistinct first.state → PubkeysDistinct last.state) := by
  induction steps with
  | refl => exact ⟨List.prefix_refl _, id⟩
  | tail _ step more =>
    obtain ⟨kept, distinct⟩ := keys_chainStep step
    exact ⟨more.1.trans kept, distinct ∘ more.2⟩

/-- Along a chain from genesis, the public keys of the validators stay a prefix and stay distinct.

The keys of the genesis state, built from deposits, are a prefix of the keys of every state.

The keys of every state of the chain are distinct.

The specification defines genesis only at Phase 0. -/
theorem validatorKeys_prefix_and_distinct_of_genesis_chainSteps
    {eth1BlockHash : Hash32} {eth1Timestamp : UInt64} {deposits : Array Deposit}
    {genesis : BeaconState preset fork} {last : ForkedBeaconState preset}
    {phase0 : fork = .phase0}
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok genesis)
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, genesis⟩ last) :
    validatorKeys genesis <+: validatorKeys last.state ∧ PubkeysDistinct last.state := by
  have before := lt_altair_of_phase0 phase0
  obtain ⟨genesisTime, bodyRoot, _, root, frame, rfl⟩ :=
    initializeBeaconStateFromEth1_frame initialized
  -- The empty state before the deposits has no validator, so no two share a key.
  have empty : PubkeysDistinct (emptyGenesisState (preset := preset) config before genesisTime
      eth1BlockHash deposits.size.toUInt64 bodyRoot) := by
    simp [PubkeysDistinct, validatorKeys, emptyGenesisState]
  -- The genesis state has distinct keys, since it is built from the empty registry by deposits.
  have distinct := frame.pubkeysDistinct empty
  obtain ⟨kept, carried⟩ := validatorKeys_prefix_and_distinct_of_chainSteps steps
  exact ⟨kept, carried distinct⟩

/-- The key at a registry position, or the default key past the end. -/
def keyAt (state : BeaconState preset fork) (i : Nat) : Cryptography.Bls.BLSPubkey :=
  ((state.validators.data[i]?).map (·.pubkey)).getD default

end EthLib.Consensus
