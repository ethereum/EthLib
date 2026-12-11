module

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

/-- A state at which a block runs an attestation follows the state before the block by a run.

It follows the steps before the operations, the slashings and some attestations of the block.

It keeps the committees of nearby epochs and what a signature check reads. -/
theorem runKept_attestationState {block : BeaconBlock preset fork}
    {input proposersDone first mid : BeaconState preset fork}
    (started : OperationsInput config checks engine state block input)
    (proposers : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposersDone)
    (slashings : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposersDone = .ok first)
    {parentSlot : Slot} {earlier : List (Attestation preset fork)}
    -- The attestations that run before it.
    (attested : earlier.foldlM (processAttestation config checks · parentSlot ·) first = .ok mid) :
    RunKept state mid ∧ SigningContextKept state mid :=
  let ⟨frame, active, mixes⟩ := attestationState_kept started proposers slashings attested
  ⟨.of_frame frame active mixes, .of_frame frame⟩

/-- An indexed attestation valid in one state is valid in another that follows the same state.

Both keep what a signature check reads in that common state.

The signers must be in the registry of that common state. -/
theorem SigningContextKept.isValidIndexedAttestation {common one other : BeaconState preset fork}
    {indexed : IndexedAttestation preset fork}
    (toOne : SigningContextKept common one) (toOther : SigningContextKept common other)
    -- The signers are in the registry of the common state.
    (inside : ∀ index ∈ indexed.attestingIndices.data.toList,
      index.toNat < common.validators.data.size)
    (valid : isValidIndexedAttestation config checks one indexed = .ok true) :
    isValidIndexedAttestation config checks other indexed = .ok true := by
  refine isValidIndexedAttestation_of_signerKeys valid (fun index member validator read => ?_)
    (by rw [toOther.forkVersions, toOne.forkVersions])
    (toOther.genesisValidatorsRoot.trans toOne.genesisValidatorsRoot.symm)
  -- Each signer has the key of the common state at its position, in either state.
  obtain ⟨c, foundC⟩ : ∃ c, common.validators.data[index.toNat]? = some c :=
    ⟨_, Array.getElem?_eq_getElem (inside index member)⟩
  obtain ⟨atOne, foundOne, keyOne⟩ := validators_getElem?_of_validatorKeys_prefix toOne.keys foundC
  obtain ⟨atOther, foundOther, keyOther⟩ :=
    validators_getElem?_of_validatorKeys_prefix toOther.keys foundC
  rw [getValidator_eq_ok_iff.mp read, Option.some.injEq] at foundOne
  subst foundOne
  exact ⟨atOther, getValidator_eq_ok_iff.mpr foundOther, keyOther.trans keyOne.symm⟩

/-- From Electra, two runs from one state within one fork carry the checks of an attestation.

An attestation that passes both checks after one run passes them after the other run too.

Its target must be the epoch of its slot.

That epoch must be within the lookahead of the common state, and its activity fixed there.

Each run must also end before the mix of that epoch's seed is rewritten. -/
theorem RunKept.attestationChecks (electra : .pectra ≤ fork)
    {common one other : BeaconState preset fork}
    {attestation : Attestation preset fork}
    -- Both runs start at the common state and keep its signing context.
    (oneRun : RunKept common one) (otherRun : RunKept common other)
    (oneContext : SigningContextKept common one) (otherContext : SigningContextKept common other)
    -- The epoch of the slot is at most the last epoch of the lookahead of the common state.
    (final : (computeEpochAtSlot preset attestation.data.slot).toNat ≤
      (getCurrentEpoch common).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The activity of that epoch is fixed in the common state.
    (fixed : computeEpochAtSlot preset attestation.data.slot ≤ activityFixedEpoch common)
    -- Each run ends before the mix that the seed of that epoch reads is written again.
    (oneInRing : (getCurrentEpoch one).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      (computeEpochAtSlot preset attestation.data.slot).toNat +
        preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (otherInRing : (getCurrentEpoch other).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      (computeEpochAtSlot preset attestation.data.slot).toNat +
        preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The target is the epoch of the slot.
    (slotEpoch : attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot)
    (checked : checkAttestationCommittees one attestation = .ok ())
    (valid : ∃ indexed, getIndexedAttestation one attestation = .ok indexed ∧
      isValidIndexedAttestation config checks one indexed = .ok true) :
    checkAttestationCommittees other attestation = .ok () ∧
      ∃ indexed, getIndexedAttestation other attestation = .ok indexed ∧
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
