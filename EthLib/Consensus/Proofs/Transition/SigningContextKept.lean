module

public import EthLib.Consensus.Proofs.Transition.ForkVersions
public import EthLib.Consensus.Proofs.Transition.RunKept
public import EthLib.Consensus.Proofs.Transition.TargetSlots
public import EthLib.Consensus.Proofs.Transition.ValidatorKeys

/-!
# Proofs: a run of slots and blocks within one fork keeps what a signature check reads

A signature check reads the keys of the signers, the fork versions and the genesis validators root.

Within one fork, slots and blocks keep the keys of the registry as a prefix of the later keys.

They keep the fork versions and the genesis validators root.

So do the steps of a block up to each of its attestations.

Two such runs from one state carry the committee check and the indexed check of an attestation.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}

/-- Two states of one fork, of which the second keeps what a signature check reads in the first.

The keys of the first registry are a prefix of the keys of the second.

The fork versions and the genesis validators root are the same. -/
structure SigningContextKept (state after : BeaconState preset fork) : Prop where
  keys : validatorKeys state <+: validatorKeys after
  forkVersions : after.forkVersions = state.forkVersions
  genesisValidatorsRoot : after.genesisValidatorsRoot = state.genesisValidatorsRoot

theorem SigningContextKept.refl (state : BeaconState preset fork) :
    SigningContextKept state state :=
  ⟨List.prefix_refl _, rfl, rfl⟩

theorem SigningContextKept.trans {first second third : BeaconState preset fork}
    (one : SigningContextKept first second) (two : SigningContextKept second third) :
    SigningContextKept first third :=
  ⟨one.keys.trans two.keys, two.forkVersions.trans one.forkVersions,
    two.genesisValidatorsRoot.trans one.genesisValidatorsRoot⟩

/-- A frame keeps what a signature check reads. -/
theorem SigningContextKept.of_frame (frame : Frame state after) : SigningContextKept state after :=
  ⟨frame.pubkeysPrefix, frame.forkVersions, frame.genesisValidatorsRoot⟩

/-- One slot keeps what a signature check reads. -/
theorem signingContextKept_advanceSlot (computed : advanceSlot config checks state = .ok after) :
    SigningContextKept state after :=
  let ⟨versions, root, _⟩ := advanceSlot_kept computed
  ⟨(keys_advanceSlot computed).1, versions, root⟩

/-- A block keeps what a signature check reads. -/
theorem signingContextKept_processBlock {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    SigningContextKept state after :=
  .of_frame (frame_processBlock computed)

/-- Advancing to a later slot keeps what a signature check reads. -/
theorem signingContextKept_processSlots {slot : Slot}
    (computed : processSlots config checks state slot = .ok after) :
    SigningContextKept state after :=
  relation_of_processSlots SigningContextKept SigningContextKept.refl
    (fun one two => one.trans two) (fun ok => signingContextKept_advanceSlot ok) computed

/-- The state transition of a block keeps what a signature check reads. -/
theorem signingContextKept_stateTransition {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool}
    (computed : stateTransition config checks engine state signed validateResult = .ok after) :
    SigningContextKept state after :=
  relation_of_stateTransition SigningContextKept SigningContextKept.refl
    (fun one two => one.trans two) (fun ok => signingContextKept_advanceSlot ok)
    (fun ok => signingContextKept_processBlock ok) computed

/-- Steps of a chain that start and end at one fork keep what a signature check reads.

No upgrade lies between, so the fork versions stay. -/
theorem SigningContextKept.of_chainSteps {first last : BeaconState preset fork}
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, first⟩ ⟨fork, last⟩) :
    SigningContextKept first last := by
  -- Along the steps the fork never drops below the first, and it keeps the versions while equal.
  have versions := chainSteps_forkVersions (config := config) (checks := checks)
    (property := fun reached versions =>
      fork ≤ reached ∧ (reached = fork → versions = first.forkVersions))
    (fun {pre post} _ _ holds =>
      ⟨Nat.le_of_lt (Nat.lt_of_le_of_lt holds.1 post.property),
        fun same => absurd (same ▸ post.property) (Nat.not_lt_of_le holds.1)⟩)
    steps ⟨Nat.le_refl _, fun _ => rfl⟩
  exact ⟨(validatorKeys_prefix_and_distinct_of_chainSteps steps (.refl fork)).1, versions.2 rfl,
    genesisValidatorsRoot_chainSteps steps⟩

/-- A state at which a block runs an attestation follows the state before the block by a run. -/
theorem runKept_attestationsPrefix {block : BeaconBlock preset fork}
    {input proposersDone first mid : BeaconState preset fork}
    -- The steps of the block before its operations lead from `state` to `input`.
    (started : OperationsInput config checks engine state block input)
    -- The proposer slashings of the block lead from `input` to `proposersDone`.
    (proposers : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposersDone)
    -- The attester slashings of the block lead from `proposersDone` to `first`.
    (slashings : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposersDone = .ok first)
    {parentSlot : Slot} {earlier : List (Attestation preset fork)}
    -- Earlier attestations, such as those of the block, lead from `first` to `mid`.
    (attested : earlier.foldlM (processAttestation config checks · parentSlot ·) first = .ok mid) :
    -- The state `mid` follows `state` by a run of slots and blocks within one fork.
    RunKept state mid ∧
      -- The state `mid` keeps what a signature check reads in `state`.
      SigningContextKept state mid :=
  let ⟨frame, active, mixes⟩ := kept_attestationsPrefix started proposers slashings attested
  ⟨.of_frame frame active mixes, .of_frame frame⟩

/-- An indexed attestation valid in one state is valid in another that follows the same state. -/
theorem SigningContextKept.isValidIndexedAttestation {common one other : BeaconState preset fork}
    {indexed : IndexedAttestation preset fork} (before : fork < .pq)
    -- The state `one` keeps what a signature check reads in the common state.
    (toOne : SigningContextKept common one)
    -- The state `other` keeps what a signature check reads in the common state.
    (toOther : SigningContextKept common other)
    -- The signers are in the registry of the common state.
    (inside : ∀ index ∈ indexed.attestingIndices.data.toList,
      index.toNat < common.validators.data.size)
    -- The indexed attestation is valid in `one`.
    (valid : isValidIndexedAttestation config checks one indexed = .ok true) :
    -- The indexed attestation is valid in `other`.
    isValidIndexedAttestation config checks other indexed = .ok true :=
  isValidIndexedAttestation_of_common_keys before valid toOne.keys toOther.keys
    (toOther.forkVersions.trans toOne.forkVersions.symm)
    (toOther.genesisValidatorsRoot.trans toOne.genesisValidatorsRoot.symm) inside

/-- From PQ, states keeping the signing context of a common state agree on its leanXMSS keys. -/
theorem SigningContextKept.xmssPubkey_eq {common one other : BeaconState preset fork}
    -- The fork is PQ or later.
    (pq : .pq ≤ fork)
    -- The state `one` keeps the signing context of `common`.
    (toOne : SigningContextKept common one)
    -- The state `other` keeps the signing context of `common`.
    (toOther : SigningContextKept common other)
    -- The registry of `one` holds the keys of its fork.
    (oneKeys : KeysOfFork one)
    -- The registry of `other` holds the keys of its fork.
    (otherKeys : KeysOfFork other) {position : Nat}
    -- The position is inside `common`'s validator registry.
    (inside : position < common.validators.data.size) :
    -- Both states hold the same leanXMSS key at `position`.
    other.validators.data[position]?.map (·.xmssPubkey) =
      one.validators.data[position]?.map (·.xmssPubkey) := by
  have found : common.validators.data[position]? = some common.validators.data[position] :=
    Array.getElem?_eq_getElem inside
  obtain ⟨v, vFound, vKey⟩ := validators_getElem?_of_validatorKeys_prefix toOne.keys found
  obtain ⟨w, wFound, wKey⟩ := validators_getElem?_of_validatorKeys_prefix toOther.keys found
  have vAt := oneKeys v (Array.mem_of_getElem? vFound)
  have wAt := otherKeys w (Array.mem_of_getElem? wFound)
  unfold Validator.KeysAt at vAt wAt
  rw [ite_eq_left pq] at vAt wAt
  rw [vFound, wFound]
  simp only [Option.map_some, Option.some.injEq]
  exact requestPubkey_injective (wAt.symm.trans (wKey.trans (vKey.symm.trans vAt)))

/-- From PQ, an indexed attestation valid in one state is valid in another from a common state. -/
theorem SigningContextKept.isValidIndexedAttestation_of_pq
    {common one other : BeaconState preset fork} {indexed : IndexedAttestation preset fork}
    -- The fork is PQ or later.
    (pq : .pq ≤ fork)
    -- The state `one` keeps what a signature check reads in the common state.
    (toOne : SigningContextKept common one)
    -- The state `other` keeps what a signature check reads in the common state.
    (toOther : SigningContextKept common other)
    -- The registry of `one` holds the keys of its fork.
    (oneKeys : KeysOfFork one)
    -- The registry of `other` holds the keys of its fork.
    (otherKeys : KeysOfFork other)
    -- The signers are in the registry of the common state.
    (inside : ∀ index ∈ indexed.attestingIndices.data.toList,
      index.toNat < common.validators.data.size)
    -- The indexed attestation is valid in `one`.
    (valid : Consensus.isValidIndexedAttestation config checks one indexed = .ok true) :
    -- The indexed attestation is valid in `other`.
    Consensus.isValidIndexedAttestation config checks other indexed = .ok true := by
  -- Both states read the same leanXMSS key for each signer.
  have read : ∀ index ∈ indexed.attestingIndices.data.toList,
      (Validator.xmssPubkey <$> liftAccessor (getValidator other index)) =
        (Validator.xmssPubkey <$> liftAccessor (getValidator one index)) := by
    intro index member
    have same := toOne.xmssPubkey_eq pq toOther oneKeys otherKeys (inside index member)
    obtain ⟨c, commonFound⟩ : ∃ c, common.validators.data[index.toNat]? = some c :=
      ⟨_, Array.getElem?_eq_getElem (inside index member)⟩
    obtain ⟨v, oneFound, -⟩ := validators_getElem?_of_validatorKeys_prefix toOne.keys commonFound
    obtain ⟨w, otherFound, -⟩ :=
      validators_getElem?_of_validatorKeys_prefix toOther.keys commonFound
    rw [oneFound, otherFound, Option.map_some, Option.map_some, Option.some.injEq] at same
    simp [getValidator_eq_ok_iff.mpr oneFound, getValidator_eq_ok_iff.mpr otherFound,
      liftAccessor, Except.mapError, Functor.map, Except.map, same]
  -- Both states read the same attester domain.
  have domain : getDomain config other DOMAIN_BEACON_ATTESTER
        (some indexed.data.target.epoch) =
      getDomain config one DOMAIN_BEACON_ATTESTER (some indexed.data.target.epoch) := by
    simp only [getDomain, Option.getD_some,
      toOther.forkVersions.trans toOne.forkVersions.symm,
      toOther.genesisValidatorsRoot.trans toOne.genesisValidatorsRoot.symm]
  have notBefore : ¬ fork < .pq := Nat.not_lt.mpr pq
  unfold Consensus.isValidIndexedAttestation at valid ⊢
  simp only [notBefore, ↓reduceDIte, bind_pure_comp,
    Array.mapM_eq_mapM_toList] at valid ⊢
  rw [mapM_congr read, domain]
  exact valid

/-- From Electra, two runs from one state within one fork carry the checks of an attestation. -/
theorem RunKept.attestationChecks
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork) (before : fork < .pq)
    {common one other : BeaconState preset fork}
    {attestation : Attestation preset fork}
    -- The state `one` follows the common state by a run of slots and blocks within one fork.
    (oneRun : RunKept common one)
    -- The state `other` follows the common state by a run of slots and blocks within one fork.
    (otherRun : RunKept common other)
    -- The state `one` keeps what a signature check reads in the common state.
    (oneContext : SigningContextKept common one)
    -- The state `other` keeps what a signature check reads in the common state.
    (otherContext : SigningContextKept common other)
    -- The epoch of the slot is at most the last epoch of the lookahead of the common state.
    (final : (computeEpochAtSlot preset attestation.data.slot).toNat ≤
      (getCurrentEpoch common).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The activity of that epoch is fixed in the common state.
    (fixed : computeEpochAtSlot preset attestation.data.slot ≤ activityFixedEpoch common)
    -- The run to `one` ends before the mix that the seed of that epoch reads is written again.
    (oneInRing : (getCurrentEpoch one).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      (computeEpochAtSlot preset attestation.data.slot).toNat +
        preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The run to `other` ends before that mix is written again.
    (otherInRing : (getCurrentEpoch other).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      (computeEpochAtSlot preset attestation.data.slot).toNat +
        preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The target is the epoch of the slot.
    (slotEpoch : attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot)
    -- The attestation passes the committee check in `one`.
    (checked : checkAttestationCommittees config one attestation = .ok ())
    -- In `one`, the attestation has an indexed form that is valid.
    (valid : ∃ indexed,
      getIndexedAttestation config one attestation (.absent before) = .ok indexed ∧
        isValidIndexedAttestation config checks one indexed = .ok true) :
    -- The attestation passes the committee check in `other`.
    checkAttestationCommittees config other attestation = .ok () ∧
      -- In `other`, the attestation has an indexed form `indexed`.
      ∃ indexed, getIndexedAttestation config other attestation (.absent before) = .ok indexed ∧
        -- That indexed form is valid in `other`.
        isValidIndexedAttestation config checks other indexed = .ok true := by
  obtain ⟨kept, count⟩ := oneRun.committees_agree otherRun final fixed oneInRing otherInRing
  refine ⟨kept.checkAttestationCommittees electra count slotEpoch checked, ?_⟩
  obtain ⟨indexed, indexedOk, validOk⟩ := valid
  -- Both runs read the attesters of the common state, so the indexed form is the same.
  have oneAttesters := oneRun.getAttestingIndices_eq (config := config) final fixed oneInRing
  have otherAttesters := otherRun.getAttestingIndices_eq (config := config) final fixed
    otherInRing
  have sameIndexed : getIndexedAttestation config other attestation (.absent before) =
      getIndexedAttestation config one attestation (.absent before) := by
    simp only [getIndexedAttestation, oneAttesters, otherAttesters]
  obtain ⟨attesters, attestersOk, signers⟩ := getAttestingIndices_of_getIndexedAttestation indexedOk
  rw [oneAttesters] at attestersOk
  -- Each signer is active at the epoch of the slot in the common state, so it is in its registry.
  have inside : ∀ index ∈ indexed.attestingIndices.data.toList,
      index.toNat < common.validators.data.size := by
    intro index member
    rw [signers, List.toList_toArray] at member
    exact lt_size_of_mem_getActiveValidatorIndices
      (mem_getActiveValidatorIndices_of_getAttestingIndices attestersOk member)
  exact ⟨indexed, sameIndexed.trans indexedOk,
    SigningContextKept.isValidIndexedAttestation before oneContext otherContext inside validOk⟩

end EthLib.Consensus
