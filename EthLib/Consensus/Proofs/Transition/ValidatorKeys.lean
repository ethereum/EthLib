module

public import EthLib.Consensus.Proofs.Containers.Attestation
public import EthLib.Consensus.Proofs.Transition.Chain
public import EthLib.Consensus.Proofs.Transition.Genesis
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Action.Defs

/-!
# Proofs: the validator keys along a chain

A chain of beacon states runs from the genesis state, one step at a time.

A step never overwrites the public key of a validator.

So the public keys before a step are a prefix of the keys after it.

Keys that are distinct before a step are distinct after it.

An indexed attestation stays valid at a fork whose bound fits it, with the same keys and domain.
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

/-- An indexed attestation valid in one state is valid, carried, in a state of another fork. -/
theorem isValidIndexedAttestation_atFork_of_signerKeys
    -- A second fork, a state of each fork, and an indexed attestation.
    {post : Fork}
    {one : BeaconState preset fork} {other : BeaconState preset post}
    {indexed : IndexedAttestation preset fork}
    -- The indices fit the bound of the fork of the other state.
    (fits : indexed.attestingIndices.data.size ≤ maxAttesters preset post)
    -- The attestation is valid in the first state.
    (valid : isValidIndexedAttestation config checks one indexed = .ok true)
    -- Each signer names in the other state the key that it names in the first.
    (keys : ∀ index ∈ indexed.attestingIndices.data.toList, ∀ validator,
      getValidator one index = .ok validator →
        ∃ current, getValidator other index = .ok current ∧ current.pubkey = validator.pubkey)
    -- The other state reads the fork version of the first at the target epoch of the data.
    (version : other.forkVersions.versionAt indexed.data.target.epoch =
      one.forkVersions.versionAt indexed.data.target.epoch)
    -- The other state has the genesis validators root of the first.
    (genesisValidatorsRoot : other.genesisValidatorsRoot = one.genesisValidatorsRoot) :
    -- The attestation, carried to the other fork, is valid in the other state.
    isValidIndexedAttestation config checks other (indexed.atFork fits) = .ok true := by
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

/-- An indexed attestation valid in one state stays valid where each signer keeps its key. -/
theorem isValidIndexedAttestation_of_signerKeys
    -- Two states and an indexed attestation.
    {one other : BeaconState preset fork}
    {indexed : IndexedAttestation preset fork}
    -- The attestation is valid in the first state.
    (valid : isValidIndexedAttestation config checks one indexed = .ok true)
    -- Each signer names in the other state the key that it names in the first.
    (keys : ∀ index ∈ indexed.attestingIndices.data.toList, ∀ validator,
      getValidator one index = .ok validator →
        ∃ current, getValidator other index = .ok current ∧ current.pubkey = validator.pubkey)
    -- The other state reads the fork version of the first at the target epoch of the data.
    (version : other.forkVersions.versionAt indexed.data.target.epoch =
      one.forkVersions.versionAt indexed.data.target.epoch)
    -- The other state has the genesis validators root of the first.
    (genesisValidatorsRoot : other.genesisValidatorsRoot = one.genesisValidatorsRoot) :
    -- The attestation is valid in the other state.
    isValidIndexedAttestation config checks other indexed = .ok true :=
  isValidIndexedAttestation_atFork_of_signerKeys indexed.attestingIndices.size_le_limit valid keys
    version genesisValidatorsRoot

/-- An indexed attestation valid in one state is valid in another state. -/
theorem isValidIndexedAttestation_of_keys
    -- A second fork, two states, a common state of the second fork, and an indexed attestation.
    {post : Fork} {one other : BeaconState preset fork}
    {common : BeaconState preset post}
    {indexed : IndexedAttestation preset fork}
    -- The attestation is valid in the first state.
    (valid : isValidIndexedAttestation config checks one indexed = .ok true)
    -- The keys of the first registry are a prefix of the keys of the common state.
    (oneKeys : validatorKeys one <+: validatorKeys common)
    -- The keys of the other registry are a prefix of the keys of the common state.
    (otherKeys : validatorKeys other <+: validatorKeys common)
    -- The two states must agree on the fork versions.
    (forkVersions : other.forkVersions = one.forkVersions)
    -- They must also agree on the genesis validators root.
    (genesisValidatorsRoot : other.genesisValidatorsRoot = one.genesisValidatorsRoot)
    -- The signers must be in the other registry.
    (inside : ∀ index ∈ indexed.attestingIndices.data.toList,
      index.toNat < other.validators.data.size) :
    -- The attestation is valid in the other state.
    isValidIndexedAttestation config checks other indexed = .ok true := by
  -- The check reads only the keys of the signers, the fork versions and the genesis root.
  --
  -- So it is enough that both registries are prefixes of the keys of a common state.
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

/-- An indexed attestation valid in one state is valid in another state. -/
theorem isValidIndexedAttestation_of_common_keys
    -- A second fork, two states, a common state of the second fork, and an indexed attestation.
    {post : Fork}
    {one other : BeaconState preset fork} {common : BeaconState preset post}
    {indexed : IndexedAttestation preset fork}
    -- The attestation is valid in the first state.
    (valid : isValidIndexedAttestation config checks one indexed = .ok true)
    -- The keys of the common state are a prefix of the keys of the first registry.
    (oneKeys : validatorKeys common <+: validatorKeys one)
    -- The keys of the common state are a prefix of the keys of the other registry.
    (otherKeys : validatorKeys common <+: validatorKeys other)
    -- The two states must agree on the fork versions.
    (forkVersions : other.forkVersions = one.forkVersions)
    -- They must also agree on the genesis validators root.
    (genesisValidatorsRoot : other.genesisValidatorsRoot = one.genesisValidatorsRoot)
    -- The signers must be in the registry of the common state.
    (inside : ∀ index ∈ indexed.attestingIndices.data.toList,
      index.toNat < common.validators.data.size) :
    -- The attestation is valid in the other state.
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

/-- Along a chain, a registered validator keeps its public key at its index. -/
theorem getValidator_pubkey_of_chainSteps {first last : ForkedBeaconState preset}
    -- A chain of steps from `first` to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    {index : ValidatorIndex} {validator : Validator}
    -- The validator is in the registry of `first`.
    (found : getValidator first.state index = .ok validator) :
    -- The registry of `last` holds a validator with the same key at the index.
    (·.pubkey) <$> getValidator last.state index = .ok validator.pubkey := by
  obtain ⟨kept, keptFound, same⟩ := validators_getElem?_of_validatorKeys_prefix
    (validatorKeys_prefix_and_distinct_of_chainSteps steps).1 (getValidator_eq_ok_iff.mp found)
  rw [getValidator_eq_ok_iff.mpr keptFound, map_ok, same]

/-- Along a chain from genesis, the keys of the validators stay a prefix and stay distinct. -/
theorem validatorKeys_prefix_and_distinct_of_genesis_chainSteps
    -- The hash and the time of the Eth1 block, and the deposits.
    {eth1BlockHash : Hash32} {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The genesis state and a state reached from it.
    {genesis : BeaconState preset fork} {last : ForkedBeaconState preset}
    -- The fork is Phase 0, the only fork at which the specification defines genesis.
    {phase0 : fork = .phase0}
    -- The genesis state is built from the Eth1 block and the deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok genesis)
    -- Steps of a chain take the genesis state to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, genesis⟩ last) :
    -- The keys of the genesis registry are a prefix of the keys of `last`.
    validatorKeys genesis <+: validatorKeys last.state ∧
      -- No two validators of `last` share a key.
      PubkeysDistinct last.state := by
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

/-- The positions that hold a key of a list of committees are at most the committee size per entry.

The registry has distinct keys, and each committee has at most `SYNC_COMMITTEE_SIZE` keys. -/
theorem PubkeysDistinct.listedPositions_card_le {state : BeaconState preset fork}
    (distinct : PubkeysDistinct state) (Ls : List (List Cryptography.Bls.BLSPubkey))
    (each : ∀ L ∈ Ls, L.length ≤ preset.SYNC_COMMITTEE_SIZE.toNat) :
    ((Finset.range state.validators.data.size).filter fun i =>
        ∃ w, state.validators.data[i]? = some w ∧ ∃ L ∈ Ls, w.pubkey ∈ L).card ≤
      preset.SYNC_COMMITTEE_SIZE.toNat * Ls.length := by
  classical
  have mapped : ((Finset.range state.validators.data.size).filter fun i =>
      ∃ w, state.validators.data[i]? = some w ∧ ∃ L ∈ Ls, w.pubkey ∈ L).card ≤
        Ls.flatten.toFinset.card := by
    refine Finset.card_le_card_of_injOn (keyAt state) (fun i member => ?_)
      (fun i mi j mj eq => ?_)
    · obtain ⟨w, found, L, hL, mem⟩ := (Finset.mem_filter.mp member).2
      simp only [keyAt, found, Option.map_some, Option.getD_some]
      exact List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨L, hL, mem⟩)
    · obtain ⟨w, found, -⟩ := (Finset.mem_filter.mp mi).2
      obtain ⟨w', found', -⟩ := (Finset.mem_filter.mp mj).2
      simp only [keyAt, found, found', Option.map_some, Option.getD_some] at eq
      exact distinct.index_eq found found' eq
  have total : Ls.flatten.length ≤ preset.SYNC_COMMITTEE_SIZE.toNat * Ls.length := by
    rw [List.length_flatten]
    have := List.sum_le_length_nsmul (Ls.map List.length) preset.SYNC_COMMITTEE_SIZE.toNat
      (fun a ha => by
        obtain ⟨L, hL, rfl⟩ := List.mem_map.mp ha
        exact each L hL)
    simpa [List.length_map, smul_eq_mul, Nat.mul_comm] using this
  exact mapped.trans ((List.toFinset_card_le _).trans total)

end EthLib.Consensus
