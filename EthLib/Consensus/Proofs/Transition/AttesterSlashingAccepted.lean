module

public import EthLib.Consensus.Proofs.Mutators
public import EthLib.Consensus.Transition.Block
import EthLib.Consensus.Proofs.Transition.AttestationAccepted

/-!
# Proofs: when a state accepts an attester slashing

An accepted attester slashing names, in both attestations, a validator that was slashable.

With two conflicting valid attestations, its last check fails exactly when none is slashable.

For one validator signed by its key, the state accepts it exactly when it can slash that validator.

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

/-- An indexed attestation of one validator, signed by its key, is valid. -/
private theorem isValidIndexedAttestation_single {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset fork} {attestation : IndexedAttestation preset fork}
    {index : ValidatorIndex} {validator : Validator}
    (single : attestation.attestingIndices.data.toList = [index])
    (found : getValidator state index = .ok validator)
    (signs : SignsAttestationAt config checks state validator.pubkey attestation.data
      attestation.signature) :
    isValidIndexedAttestation config checks state attestation = .ok true := by
  obtain ⟨domain, root, domained, rooted, verifies⟩ := signs
  have passes : ¬ ([index] = [] ∨ [index] ≠ sortedSet [index]) := by
    rw [sortedSet_singleton]
    rintro (empty | unsorted)
    · exact List.cons_ne_nil _ _ empty
    · exact unsorted rfl
  simp only [isValidIndexedAttestation, single]
  rw [ite_eq_right passes]
  -- The key of the one index, the domain and the signing root all read as the signature needs.
  simp [Array.mapM_eq_mapM_toList, found, domained, rooted, verifies, liftAccessor, liftSsz,
    Except.mapError, bind, Except.bind, pure, Except.pure, List.mapM_cons, Functor.map,
    Except.map]

/-- An attester slashing of one validator by its two signatures does what slashing it does.

The conditions are these:

- Each attestation names the validator alone, and the two data are a double or surround vote.
- Each signature verifies in the attester domain that the state reads at its target epoch.
- The validator is slashable at the epoch of the state.
  It is active, not slashed and not yet withdrawable.
- From Gloas, the limit of attesters of an indexed attestation is at least one.

Then the state accepts the slashing exactly when it can slash the validator.

Both then give the same result. -/
theorem processAttesterSlashing_eq_slashValidator_of_single {config : Config}
    {checks : SignatureChecks}
    {state : BeaconState preset fork} {slashing : AttesterSlashing preset fork}
    {index : ValidatorIndex} {validator : Validator}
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
      slashing.attestation1.data slashing.attestation1.signature)
    -- The second signature verifies in the same way, at the target epoch of its own data.
    (signedSecond : SignsAttestationAt config checks state validator.pubkey
      slashing.attestation2.data slashing.attestation2.signature) :
    processAttesterSlashing config checks state slashing =
      liftAccessor (slashValidator config state index) := by
  have valid1 := isValidIndexedAttestation_single first found signedFirst
  have valid2 := isValidIndexedAttestation_single second found signedSecond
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

/-- Steps that start with the flag set end with it set. -/
private theorem foldlM_slashIfSlashable_flagged {config : Config}
    {indices : List ValidatorIndex} {state after : BeaconState preset fork} {flag : Bool}
    (computed : indices.foldlM (slashIfSlashable config) (state, true) = .ok (after, flag)) :
    flag = true := by
  induction indices generalizing state with
  | nil => simp only [List.foldlM, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
           exact computed.2.symm
  | cons index rest ih =>
    simp only [List.foldlM, bind_ok_iff] at computed
    obtain ⟨⟨next, nextFlag⟩, stepped, computed⟩ := computed
    simp only [slashIfSlashable, bind_ok_iff, liftAccessor_ok] at stepped
    obtain ⟨validator, -, stepped⟩ := stepped
    split at stepped
    · obtain ⟨_, -, stepped⟩ := bind_ok_iff.mp stepped
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at stepped
      obtain ⟨rfl, rfl⟩ := stepped
      exact ih computed
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at stepped
      obtain ⟨rfl, rfl⟩ := stepped
      exact ih computed

/-- Steps that start with the flag unset set it exactly when one index names a slashable validator.

The validator is slashable in the first state, at its epoch.

Until a validator is slashed, each step returns the state it reads. -/
theorem foldlM_slashIfSlashable_flag_iff {config : Config} {indices : List ValidatorIndex}
    {state after : BeaconState preset fork} {flag : Bool}
    (computed : indices.foldlM (slashIfSlashable config) (state, false) = .ok (after, flag)) :
    flag = true ↔ ∃ index ∈ indices, ∃ validator, getValidator state index = .ok validator ∧
      isSlashableValidator validator (getCurrentEpoch state) = true := by
  induction indices generalizing state with
  | nil =>
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨-, rfl⟩ := computed
    simp
  | cons index rest ih =>
    simp only [List.foldlM, bind_ok_iff] at computed
    obtain ⟨⟨next, nextFlag⟩, stepped, computed⟩ := computed
    simp only [slashIfSlashable, bind_ok_iff, liftAccessor_ok] at stepped
    obtain ⟨validator, found, stepped⟩ := stepped
    split at stepped
    · -- The first slashable index slashes its validator, and the flag stays set.
      rename_i slashable
      obtain ⟨_, -, stepped⟩ := bind_ok_iff.mp stepped
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at stepped
      obtain ⟨rfl, rfl⟩ := stepped
      exact ⟨fun _ => ⟨index, List.mem_cons_self .., validator, found, slashable⟩,
        fun _ => foldlM_slashIfSlashable_flagged computed⟩
    · -- An index that is not slashable leaves the state and the flag.
      rename_i quiet
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at stepped
      obtain ⟨rfl, rfl⟩ := stepped
      rw [ih computed]
      constructor
      · rintro ⟨other, member, rest⟩
        exact ⟨other, List.mem_cons_of_mem _ member, rest⟩
      · rintro ⟨other, member, otherValidator, otherFound, slashable⟩
        rcases List.mem_cons.mp member with rfl | member
        · obtain rfl := Option.some.inj ((getValidator_eq_ok_iff.mp otherFound).symm.trans
            (getValidator_eq_ok_iff.mp found))
          exact absurd slashable quiet
        · exact ⟨other, member, otherValidator, otherFound, slashable⟩

/-- A failing step over indices fails with an accessor error. -/
private theorem foldlM_slashIfSlashable_error {config : Config} {indices : List ValidatorIndex}
    {step : BeaconState preset fork × Bool} {fault : TransitionError}
    (computed : indices.foldlM (slashIfSlashable config) step = .error fault) :
    ∃ cause, fault = .accessor cause := by
  induction indices generalizing step with
  | nil => simp [List.foldlM, pure, Except.pure] at computed
  | cons index rest ih =>
    obtain ⟨state, flag⟩ := step
    simp only [List.foldlM] at computed
    cases stepped : slashIfSlashable config (state, flag) index with
    | ok next =>
      rw [stepped] at computed
      exact ih computed
    | error stepFault =>
      rw [stepped] at computed
      cases computed
      simp only [slashIfSlashable, bind, Except.bind] at stepped
      cases found : getValidator state index with
      | error cause =>
        simp [found, liftAccessor, Except.mapError] at stepped
        exact ⟨_, stepped.symm⟩
      | ok validator =>
        simp only [found, liftAccessor, Except.mapError] at stepped
        split at stepped
        · cases slashed : slashValidator config state index with
          | error cause => simp [slashed] at stepped; exact ⟨_, stepped.symm⟩
          | ok after => simp [slashed, pure, Except.pure] at stepped
        · simp [pure, Except.pure] at stepped

/-- Steps over indices of validators that are not slashable return the state and the unset flag. -/
private theorem foldlM_slashIfSlashable_quiet {config : Config} {indices : List ValidatorIndex}
    {state : BeaconState preset fork}
    (quiet : ∀ index ∈ indices, ∃ validator, getValidator state index = .ok validator ∧
      isSlashableValidator validator (getCurrentEpoch state) = false) :
    indices.foldlM (slashIfSlashable config) (state, false) = .ok (state, false) := by
  induction indices with
  | nil => rfl
  | cons index rest ih =>
    obtain ⟨validator, found, notSlashable⟩ := quiet index (List.mem_cons_self ..)
    simp only [List.foldlM, slashIfSlashable, found, liftAccessor, Except.mapError, notSlashable,
      bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte]
    exact ih fun other member => quiet other (List.mem_cons_of_mem _ member)

/-- An accepted attester slashing names a validator in both attestations that was slashable.

It is slashable at the epoch of the state before the slashing. -/
theorem processAttesterSlashing_slashable_of_ok {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    ∃ index ∈ slashingIndices slashing, ∃ validator, getValidator state index = .ok validator ∧
      isSlashableValidator validator (getCurrentEpoch state) = true :=
  (foldlM_slashIfSlashable_flag_iff
    (foldlM_slashIfSlashable_of_processAttesterSlashing computed)).mp rfl

/-- A slashing of two conflicting valid attestations fails for want of a slashed validator.

It fails so exactly when no validator in both is slashable.

Then it fails with that error, which counts the validators in both. -/
theorem processAttesterSlashing_eq_noneSlashed_iff {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset fork} {slashing : AttesterSlashing preset fork}
    -- The two data are a double or surround vote.
    (conflict :
      isSlashableAttestationData slashing.attestation1.data slashing.attestation2.data = true)
    -- Both indexed attestations are valid in the state.
    (valid1 : isValidIndexedAttestation config checks state slashing.attestation1 = .ok true)
    (valid2 : isValidIndexedAttestation config checks state slashing.attestation2 = .ok true) :
    processAttesterSlashing config checks state slashing =
        .error (.noneSlashed (slashingIndices slashing).length) ↔
      ∀ index ∈ slashingIndices slashing, ∀ validator, getValidator state index = .ok validator →
        isSlashableValidator validator (getCurrentEpoch state) = false := by
  -- The result is the steps over the validators in both, then the check of the flag.
  have unfolded : processAttesterSlashing config checks state slashing =
      ((slashingIndices slashing).foldlM (slashIfSlashable config) (state, false)).bind
        fun result => if result.2 = true then .ok result.1
          else .error (.noneSlashed (slashingIndices slashing).length) := by
    simp only [processAttesterSlashing, conflict, valid1, valid2, ensure, bind, Except.bind,
      pure, Except.pure]
    cases (slashingIndices slashing).foldlM (slashIfSlashable config) (state, false) with
    | error => simp
    | ok result =>
      obtain ⟨after, flag⟩ := result
      cases flag <;> simp
  constructor
  · intro failed index member validator found
    cases folded : (slashingIndices slashing).foldlM (slashIfSlashable config) (state, false) with
    | error fault =>
      -- A failing step fails with an accessor error, which is not the missing-slash error.
      rw [unfolded, folded] at failed
      obtain ⟨cause, rfl⟩ := foldlM_slashIfSlashable_error folded
      cases failed
    | ok result =>
      rw [unfolded, folded] at failed
      obtain ⟨after, flag⟩ := result
      cases flag
      · cases slashable : isSlashableValidator validator (getCurrentEpoch state)
        · rfl
        · exact absurd ((foldlM_slashIfSlashable_flag_iff folded).mpr
            ⟨index, member, validator, found, slashable⟩) (by simp)
      · simp [Except.bind] at failed
  · intro quiet
    -- Each validator in both is named by the first valid attestation, so it is in the registry.
    have named : ∀ index ∈ slashingIndices slashing, ∃ validator,
        getValidator state index = .ok validator ∧
          isSlashableValidator validator (getCurrentEpoch state) = false := by
      intro index member
      have first : index ∈ slashing.attestation1.attestingIndices.data.toList := by
        rw [slashingIndices, mem_sortedSet, List.mem_filter] at member
        exact member.1
      obtain ⟨validator, found⟩ :
          ∃ validator, state.validators.data[index.toNat]? = some validator :=
        ⟨_, Array.getElem?_eq_getElem (isValidIndexedAttestation_lt_size valid1 index first)⟩
      have read := getValidator_eq_ok_iff.mpr found
      exact ⟨validator, read, quiet index member validator read⟩
    rw [unfolded, foldlM_slashIfSlashable_quiet named]
    rfl

end EthLib.Consensus
