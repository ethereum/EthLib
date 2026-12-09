module

public import EthLib.Consensus.Proofs.Mutators
public import EthLib.Consensus.Proofs.Transition.AttesterSlashingEpoch

/-!
# Proofs: when a block accepts an attester slashing of one validator

An attester slashing carries two indexed attestations.

Here each names one validator only, by the same index, so each carries the signature of that key.

A state checks that the two data are slashable votes, and that both signatures verify there.

The validator must also be slashable at the epoch of the state.

Each signature verifies in the attester domain that the state reads at the target epoch of its data.

Then the state accepts the slashing exactly when it can slash the validator.

That last step can fail for reasons outside the slashing, such as checked arithmetic.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork}

/-- A signature by one key verifies on an attestation data in the domain that a state reads.

The domain is the attester domain at the target epoch of the data. -/
def SignsAttestationAt (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (key : Cryptography.Bls.BLSPubkey) (data : AttestationData)
    (signature : Cryptography.Bls.BLSSignature) : Prop :=
  ∃ domain root,
    getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain ∧
      computeSigningRoot data domain = .ok root ∧
      checks.fastAggregateVerify #[key] (packBytes root) signature = true

/-- The set of one index is that index alone. -/
private theorem sortedSet_singleton (index : ValidatorIndex) : sortedSet [index] = [index] := by
  simp [sortedSet, keepNew]

/-- The indices of an attestation of one validator are well shaped.

From Gloas the limit of attesters must be at least one. -/
theorem indicesWellShaped_of_single {attestation : IndexedAttestation preset fork}
    {index : ValidatorIndex} (single : attestation.attestingIndices.data.toList = [index])
    (bounded : .glamsterdam ≤ fork → 1 ≤ maxAttesters preset fork) :
    indicesWellShaped attestation = true := by
  simp only [indicesWellShaped, single]
  exact decide_eq_true ⟨List.cons_ne_nil _ _, List.pairwise_singleton _ _, bounded⟩

/-- An indexed attestation of one validator, signed by its key, is valid.

From Gloas the limit of attesters must be at least one.

This holds before PQ, while attestations carry a BLS signature. -/
private theorem isValidIndexedAttestation_single {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset fork} {attestation : IndexedAttestation preset fork}
    {index : ValidatorIndex} {validator : Validator} (before : fork < .pq)
    (single : attestation.attestingIndices.data.toList = [index])
    (bounded : .glamsterdam ≤ fork → 1 ≤ maxAttesters preset fork)
    (found : getValidator state index = .ok validator)
    (signs : SignsAttestationAt config checks state validator.pubkey attestation.data
      (attestation.signature before)) :
    isValidIndexedAttestation config checks state attestation = .ok true := by
  obtain ⟨domain, root, domained, rooted, verifies⟩ := signs
  have passes : ¬ ([index] = [] ∨ [index] ≠ sortedSet [index] ∨
      (.glamsterdam ≤ fork ∧ maxAttesters preset fork < [index].length)) := fun failed => by
    have shaped := indicesWellShaped_of_single single bounded
    rw [indicesWellShaped_eq_false_iff.mpr (single ▸ failed)] at shaped
    exact Bool.false_ne_true shaped
  simp only [isValidIndexedAttestation, single]
  rw [ite_eq_right passes]
  -- The key of the one index, the domain and the signing root all read as the signature needs.
  simp [before, Array.mapM_eq_mapM_toList, found, domained, rooted, verifies, liftAccessor,
    liftSsz, Except.mapError, bind, Except.bind, pure, Except.pure, List.mapM_cons, Functor.map,
    Except.map]

/-- An attester slashing of one validator by two valid attestations does what slashing it does.

Each attestation names the validator alone, and the two data are a double or surround vote.

The validator is slashable at the epoch of the state.

Then the state accepts the slashing exactly when slashing the validator succeeds.

Both then give the same result.

This holds at every fork. -/
theorem processAttesterSlashing_eq_slashValidator_of_valid_single {config : Config}
    {checks : SignatureChecks} {state : BeaconState preset fork}
    {slashing : AttesterSlashing preset fork} {index : ValidatorIndex} {validator : Validator}
    (first : slashing.attestation1.attestingIndices.data.toList = [index])
    (second : slashing.attestation2.attestingIndices.data.toList = [index])
    (conflict :
      isSlashableAttestationData slashing.attestation1.data slashing.attestation2.data = true)
    (valid1 : isValidIndexedAttestation config checks state slashing.attestation1 = .ok true)
    (valid2 : isValidIndexedAttestation config checks state slashing.attestation2 = .ok true)
    (found : getValidator state index = .ok validator)
    (slashable : isSlashableValidator validator (getCurrentEpoch state) = true) :
    processAttesterSlashing config checks state slashing =
      liftAccessor (slashValidator config state index) := by
  -- The validators in both attestations are the one index.
  have indices : slashingIndices slashing = [index] := by
    simp [slashingIndices, first, second, sortedSet_singleton]
  -- The one step of the slashing is the slashing of the validator, which succeeds or fails.
  cases slashes : slashValidator config state index with
  | error fault =>
    have folded : [index].foldlM (slashIfSlashable config) (state, false) =
        .error (.accessor fault) := by
      simp [slashIfSlashable, found, slashable, slashes, liftAccessor, Except.mapError, bind,
        Except.bind]
    simp [processAttesterSlashing, conflict, valid1, valid2, indices, folded, ensure, bind,
      Except.bind, liftAccessor, Except.mapError]
  | ok slashed =>
    have folded : [index].foldlM (slashIfSlashable config) (state, false) =
        .ok (slashed, true) := by
      simp [slashIfSlashable, found, slashable, slashes, liftAccessor, Except.mapError, bind,
        Except.bind, pure, Except.pure]
    simp [processAttesterSlashing, conflict, valid1, valid2, indices, folded, ensure, bind,
      Except.bind, pure, Except.pure, liftAccessor, Except.mapError]

/-- An attester slashing of one validator by its two signatures does what slashing it does.

The conditions are these:

- Each attestation names the validator alone, and the two data are a double or surround vote.
- Each signature verifies in the attester domain that the state reads at its target epoch.
- The validator is slashable at the epoch of the state.
  It is active, not slashed and not yet withdrawable.
- From Gloas, the limit of attesters of an indexed attestation is at least one.

Then the state accepts the slashing exactly when it can slash the validator.

Both then give the same result.

This holds before PQ, while attestations carry a BLS signature. -/
theorem processAttesterSlashing_eq_slashValidator_of_single {config : Config}
    {checks : SignatureChecks}
    {state : BeaconState preset fork} {slashing : AttesterSlashing preset fork}
    {index : ValidatorIndex} {validator : Validator} (before : fork < .pq)
    -- The first attestation names the validator alone, so it carries the signature of that key.
    (first : slashing.attestation1.attestingIndices.data.toList = [index])
    -- The second attestation names the validator alone too.
    (second : slashing.attestation2.attestingIndices.data.toList = [index])
    -- The two data are a double or surround vote.
    (conflict :
      isSlashableAttestationData slashing.attestation1.data slashing.attestation2.data = true)
    (found : getValidator state index = .ok validator)
    -- The validator is slashable at the epoch of the state.
    --
    -- So it is not slashed, it is activated, and it is not yet withdrawable.
    (slashable : isSlashableValidator validator (getCurrentEpoch state) = true)
    -- The first signature verifies in the attester domain that the state reads at its target epoch.
    (signedFirst : SignsAttestationAt config checks state validator.pubkey
      slashing.attestation1.data (slashing.attestation1.signature before))
    -- The second signature verifies in the same way, at the target epoch of its own data.
    (signedSecond : SignsAttestationAt config checks state validator.pubkey
      slashing.attestation2.data (slashing.attestation2.signature before))
    -- From Gloas, the limit of attesters of an indexed attestation is at least one.
    (bounded : .glamsterdam ≤ fork → 1 ≤ maxAttesters preset fork) :
    processAttesterSlashing config checks state slashing =
      liftAccessor (slashValidator config state index) := by
  exact processAttesterSlashing_eq_slashValidator_of_valid_single first second conflict
    (isValidIndexedAttestation_single before first bounded found signedFirst)
    (isValidIndexedAttestation_single before second bounded found signedSecond) found slashable

end EthLib.Consensus
