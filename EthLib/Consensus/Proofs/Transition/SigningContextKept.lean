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
  exact ⟨(validatorKeys_prefix_and_distinct_of_chainSteps steps).1, versions.2 rfl,
    genesisValidatorsRoot_chainSteps steps⟩

/-- Chain steps that start and end at one fork are a run of slots and blocks of that fork. -/
theorem RunKept.of_chainSteps {first last : BeaconState preset fork}
    -- A chain of steps leads from `first` to `last` within one fork.
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, first⟩ ⟨fork, last⟩) :
    -- The steps form a run of that fork.
    RunKept first last := by
  suffices along : ∀ reached,
      Relation.ReflTransGen (ChainStep config checks) ⟨fork, first⟩ reached →
      ∀ last, reached = ⟨fork, last⟩ → RunKept first last from along _ steps _ rfl
  intro reached steps
  induction steps with
  | refl =>
    intro last same
    cases same
    exact .refl _
  | tail earlier step more =>
    intro last same
    subst same
    -- No upgrade lies between, so the state before the last step is of the same fork.
    obtain ⟨middle, rfl⟩ := fork_eq_of_chainSteps earlier step
    rcases step.slot_or_block with advanced | ⟨_, _, processed⟩
    · exact (more middle rfl).trans (runKept_advanceSlot advanced)
    · exact (more middle rfl).trans (runKept_processBlock processed)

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

/-- Two states that keep the signing context of one state read one domain at each epoch. -/
theorem SigningContextKept.getDomain_eq {common one other : BeaconState preset fork}
    -- Both states keep the signing context of `common`.
    (toOne : SigningContextKept common one) (toOther : SigningContextKept common other)
    (domainType : DomainType) (epoch : Epoch) :
    -- They read the same domain of the type at the epoch.
    getDomain config other domainType (some epoch) =
      getDomain config one domainType (some epoch) := by
  simp only [getDomain, Option.getD_some, toOne.forkVersions, toOther.forkVersions,
    toOne.genesisValidatorsRoot, toOther.genesisValidatorsRoot]

/-- An indexed attestation valid in one state is valid in another that follows the same state. -/
theorem SigningContextKept.isValidIndexedAttestation {common one other : BeaconState preset fork}
    {indexed : IndexedAttestation preset fork}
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
  isValidIndexedAttestation_of_common_keys valid toOne.keys toOther.keys
    (toOther.forkVersions.trans toOne.forkVersions.symm)
    (toOther.genesisValidatorsRoot.trans toOne.genesisValidatorsRoot.symm) inside

/-- From Electra, two runs from one state within one fork carry the checks of an attestation. -/
theorem RunKept.attestationChecks
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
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
    (checked : checkAttestationCommittees one attestation = .ok ())
    -- In `one`, the attestation has an indexed form that is valid.
    (valid : ∃ indexed, getIndexedAttestation one attestation = .ok indexed ∧
      isValidIndexedAttestation config checks one indexed = .ok true) :
    -- The attestation passes the committee check in `other`.
    checkAttestationCommittees other attestation = .ok () ∧
      -- In `other`, the attestation has an indexed form `indexed`.
      ∃ indexed, getIndexedAttestation other attestation = .ok indexed ∧
        -- That indexed form is valid in `other`.
        isValidIndexedAttestation config checks other indexed = .ok true := by
  obtain ⟨kept, count⟩ := oneRun.committees_agree otherRun final fixed oneInRing otherInRing
  refine ⟨kept.checkAttestationCommittees electra count slotEpoch checked, ?_⟩
  obtain ⟨indexed, indexedOk, validOk⟩ := valid
  -- Both runs read the attesters of the common state, so the indexed form is the same.
  have oneAttesters := oneRun.getAttestingIndices_eq final fixed oneInRing
  have otherAttesters := otherRun.getAttestingIndices_eq final fixed otherInRing
  have sameIndexed : getIndexedAttestation other attestation =
      getIndexedAttestation one attestation := by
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
    SigningContextKept.isValidIndexedAttestation oneContext otherContext inside validOk⟩

end EthLib.Consensus
