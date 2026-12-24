module

public import EthLib.Consensus.Proofs.Mutators
public import EthLib.Consensus.Proofs.Transition.AttesterSlashingEpoch
import EthLib.Consensus.Proofs.Frames
import EthLib.Consensus.Proofs.Transition.Block
import EthLib.Consensus.Proofs.Transition.Invariants
import EthLib.Consensus.Proofs.Transition.StarkStatements
import EthLib.Consensus.Proofs.Transition.ValidatorKeys

/-!
# Proofs: when a state accepts an attester slashing

An accepted attester slashing names, in both attestations, a validator that was slashable.

It slashes every such validator, and newly slashes no other validator.

With two conflicting valid attestations, its last check fails exactly when none is slashable.

Take two conflicting attestations that each name one slashable validator alone, signed by its key.

The state then accepts the slashing exactly when it can slash that validator.

That last step can fail for reasons outside the slashing, such as checked arithmetic.

An accepted slashing fails on the state it leaves, since it leaves none in both slashable.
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
      checks.fastAggregateVerify #[key] (bytesOfVector root) signature = true

/-- The set of one index is that index alone. -/
private theorem sortedSet_singleton (index : ValidatorIndex) : sortedSet [index] = [index] := by
  simp [sortedSet, keepNew]

/-- The indices of an attestation of one validator are well shaped. -/
theorem indicesWellShaped_of_single {attestation : IndexedAttestation preset fork}
    {index : ValidatorIndex} (single : attestation.attestingIndices.data.toList = [index]) :
    indicesWellShaped attestation = true := by
  simp only [indicesWellShaped, single]
  exact decide_eq_true ⟨List.cons_ne_nil _ _, List.pairwise_singleton _ _⟩

/-- An indexed attestation of one validator, signed by its key, is valid.

This holds before PQ, while attestations carry a BLS signature. -/
private theorem isValidIndexedAttestation_single {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset fork} {attestation : IndexedAttestation preset fork}
    {index : ValidatorIndex} {validator : Validator} (before : fork < .pq)
    -- The attestation has the one attester `index`.
    (single : attestation.attestingIndices.data.toList = [index])
    -- The validator at `index` is `validator`.
    (found : getValidator state index = .ok validator)
    -- Its key signs the data of the attestation with the signature of the attestation.
    (signs : SignsAttestationAt config checks state validator.pubkey attestation.data
      (attestation.signature before)) :
    -- The attestation is valid.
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

/-- An attester slashing of one validator by its two signatures does what slashing it does. -/
theorem processAttesterSlashing_eq_slashValidator_of_single {config : Config}
    {checks : SignatureChecks}
    {state : BeaconState preset fork} {slashing : AttesterSlashing preset fork}
    {index : ValidatorIndex} {validator : Validator} (before : fork < .pq)
    -- The first attestation names the validator alone, so it carries the signature of that key.
    (first : slashing.attestation1.attestingIndices.data.toList = [index])
    -- The second names the validator alone too, so from Gloas the attester limit is at least one.
    (second : slashing.attestation2.attestingIndices.data.toList = [index])
    -- The two data are a double or surround vote.
    (conflict :
      isSlashableAttestationData slashing.attestation1.data slashing.attestation2.data = true)
    -- The validator at `index` is `validator`.
    (found : getValidator state index = .ok validator)
    -- The validator is slashable at the current epoch: not slashed, activated, not withdrawable.
    (slashable : isSlashableValidator validator (getCurrentEpoch state) = true)
    -- The first signature verifies in the attester domain that the state reads at its target epoch.
    (signedFirst : SignsAttestationAt config checks state validator.pubkey
      slashing.attestation1.data (slashing.attestation1.signature before))
    -- The second signature verifies in the same way, at the target epoch of its own data.
    (signedSecond : SignsAttestationAt config checks state validator.pubkey
      slashing.attestation2.data (slashing.attestation2.signature before)) :
    -- The step accepts the slashing exactly when it can slash the validator, with the same result.
    processAttesterSlashing config checks state slashing =
      liftAccessor (slashValidator config state index) := by
  exact processAttesterSlashing_eq_slashValidator_of_valid_single first second conflict
    (isValidIndexedAttestation_single before first found signedFirst)
    (isValidIndexedAttestation_single before second found signedSecond) found slashable

/-- Steps that start with the flag set end with it set. -/
private theorem foldlM_slashIfSlashable_flagged {config : Config}
    {indices : List ValidatorIndex} {state after : BeaconState preset fork} {flag : Bool}
    (computed : indices.foldlM (slashIfSlashable config) (state, true) = .ok (after, flag)) :
    flag = true :=
  foldlM_ok_invariant (fun step : BeaconState preset fork × Bool => step.2 = true)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ set stepped => by
      obtain ⟨-, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩ := slashIfSlashable_cases stepped
      · rfl
      · exact set) rfl computed

/-- Steps that start with the flag unset set it exactly when one index names a slashable validator.

The validator is slashable in the first state, at its epoch. -/
private theorem foldlM_slashIfSlashable_flag_iff {config : Config} {indices : List ValidatorIndex}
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
    -- Until a validator is slashed, each step returns the state it reads.
    simp only [List.foldlM, bind_ok_iff] at computed
    obtain ⟨⟨next, nextFlag⟩, stepped, computed⟩ := computed
    obtain ⟨run, ⟨slashable, -, rfl⟩ | ⟨quiet, rfl, rfl⟩⟩ := slashIfSlashable_cases stepped
    · -- The first slashable index slashes its validator, and the flag stays set.
      exact ⟨fun _ => ⟨index, List.mem_cons_self .., run.validator, run.validatorOk, slashable⟩,
        fun _ => foldlM_slashIfSlashable_flagged computed⟩
    · -- An index that is not slashable leaves the state and the flag.
      have found := run.validatorOk
      rw [ih computed]
      constructor
      · rintro ⟨other, member, rest⟩
        exact ⟨other, List.mem_cons_of_mem _ member, rest⟩
      · rintro ⟨other, member, otherValidator, otherFound, slashable⟩
        rcases List.mem_cons.mp member with rfl | member
        · obtain rfl := Option.some.inj ((getValidator_eq_ok_iff.mp otherFound).symm.trans
            (getValidator_eq_ok_iff.mp found))
          simp [slashable] at quiet
        · exact ⟨other, member, otherValidator, otherFound, slashable⟩

/-- A failing step over indices fails with an accessor error. -/
private theorem foldlM_slashIfSlashable_error {config : Config} {indices : List ValidatorIndex}
    {step : BeaconState preset fork × Bool} {fault : TransitionError}
    (computed : indices.foldlM (slashIfSlashable config) step = .error fault) :
    ∃ cause, fault = .accessor cause := by
  refine foldlM_error_of_step (fun _ => True)
    (fun fault : TransitionError => ∃ cause, fault = .accessor cause)
    (fun _ _ _ _ _ => trivial)
    (fun (pair : BeaconState preset fork × Bool) index stepFault _ stepped => ?_) trivial computed
  obtain ⟨state, flag⟩ := pair
  -- A step reads the validator, then slashes it if it is slashable, and nothing else fails.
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

/-- Slashing a validator keeps the current epoch. -/
private theorem getCurrentEpoch_slashValidator {config : Config}
    {state next : BeaconState preset fork} {index : ValidatorIndex}
    (slashed : slashValidator config state index = .ok next) :
    getCurrentEpoch next = getCurrentEpoch state := by
  obtain ⟨_, rfl⟩ := writesRegistry_slashValidator slashed
  rfl

/-- Steps over indices slash every validator at one of them that is slashable in the first state. -/
private theorem foldlM_slashIfSlashable_slashed {config : Config}
    {indices : List ValidatorIndex} {state after : BeaconState preset fork} {flag last : Bool}
    (computed : indices.foldlM (slashIfSlashable config) (state, flag) = .ok (after, last))
    {index : ValidatorIndex} (member : index ∈ indices) {validator : Validator}
    (found : getValidator state index = .ok validator)
    (slashable : isSlashableValidator validator (getCurrentEpoch state) = true) :
    slashedFlag after index = .ok true := by
  induction indices generalizing state flag with
  | nil => cases member
  | cons first rest ih =>
    simp only [List.foldlM, bind_ok_iff] at computed
    obtain ⟨⟨next, nextFlag⟩, stepped, restOk⟩ := computed
    obtain ⟨run, ⟨_, slashed, -⟩ | ⟨quiet, rfl, -⟩⟩ := slashIfSlashable_cases stepped
    · by_cases same : index = first
      · -- The step slashes the validator, and the later steps keep its flag.
        subst same
        exact (foldlM_slashIfSlashable rest restOk).2.1 index (slashValidator_slashedFlag slashed).1
      · -- Slashing another validator keeps this one's record and the epoch.
        refine ih restOk ((List.mem_cons.mp member).resolve_left same) ?_
          (getCurrentEpoch_slashValidator slashed ▸ slashable)
        rw [getValidator_slashValidator_of_ne slashed same, found]
    · by_cases same : index = first
      · -- The validator at the step is not slashable, against the premise.
        subst same
        obtain rfl := Except.ok.inj (run.validatorOk.symm.trans found)
        simp [slashable] at quiet
      · exact ih restOk ((List.mem_cons.mp member).resolve_left same) found slashable

/-- An accepted attester slashing slashes every validator in both that was slashable before it. -/
theorem processAttesterSlashing_slashed_of_slashable {config : Config}
    {checks : SignatureChecks} {state after : BeaconState preset fork}
    {slashing : AttesterSlashing preset fork}
    -- The attester slashing takes `state` to `after`.
    (computed : processAttesterSlashing config checks state slashing = .ok after)
    -- The validator is in both attestations of the slashing.
    {index : ValidatorIndex} (member : index ∈ slashingIndices slashing) {validator : Validator}
    -- The validator at `index` is `validator`.
    (found : getValidator state index = .ok validator)
    -- It is slashable at the epoch of the state before the slashing.
    (slashable : isSlashableValidator validator (getCurrentEpoch state) = true) :
    -- It is slashed after the slashing.
    slashedFlag after index = .ok true :=
  foldlM_slashIfSlashable_slashed (foldlM_slashIfSlashable_of_processAttesterSlashing computed)
    member found slashable

/-- Steps over indices leave a validator slashed only if it was, or was named and slashable.

It is slashable in the first state, at its epoch. -/
private theorem foldlM_slashIfSlashable_slashed_or_slashable {config : Config}
    {indices : List ValidatorIndex} {state after : BeaconState preset fork} {flag last : Bool}
    (computed : indices.foldlM (slashIfSlashable config) (state, flag) = .ok (after, last))
    {index : ValidatorIndex} (slashed : slashedFlag after index = .ok true) :
    slashedFlag state index = .ok true ∨ index ∈ indices ∧ ∃ validator,
      getValidator state index = .ok validator ∧
        isSlashableValidator validator (getCurrentEpoch state) = true := by
  induction indices generalizing state flag with
  | nil =>
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, -⟩ := computed
    exact .inl slashed
  | cons first rest ih =>
    simp only [List.foldlM, bind_ok_iff] at computed
    obtain ⟨⟨next, nextFlag⟩, stepped, restOk⟩ := computed
    obtain ⟨run, ⟨slashable, slashedNext, -⟩ | ⟨-, rfl, -⟩⟩ := slashIfSlashable_cases stepped
    · by_cases same : index = first
      · -- The step slashed this validator, which was slashable.
        subst same
        exact .inr ⟨List.mem_cons_self .., run.validator, run.validatorOk, slashable⟩
      · -- Slashing another validator keeps this one's record and the epoch.
        have kept := getValidator_slashValidator_of_ne slashedNext same
        have epoch := getCurrentEpoch_slashValidator slashedNext
        rcases ih restOk with before | ⟨member, validator, found, slashable⟩
        · exact .inl (by rw [slashedFlag, ← kept]; exact before)
        · exact .inr ⟨List.mem_cons_of_mem _ member, validator, kept ▸ found, epoch ▸ slashable⟩
    · rcases ih restOk with before | ⟨member, rest⟩
      · exact .inl before
      · exact .inr ⟨List.mem_cons_of_mem _ member, rest⟩

/-- **An accepted attester slashing slashes only validators that were slashable before it.** -/
theorem processAttesterSlashing_slashed_or_slashable {config : Config}
    {checks : SignatureChecks} {state after : BeaconState preset fork}
    {slashing : AttesterSlashing preset fork}
    -- The attester slashing takes `state` to `after`.
    (computed : processAttesterSlashing config checks state slashing = .ok after)
    -- The validator is slashed after it.
    {index : ValidatorIndex} (slashed : slashedFlag after index = .ok true) :
    -- Either the validator was slashed before.
    slashedFlag state index = .ok true ∨
      -- Or it is in both attestations of the slashing.
      index ∈ slashingIndices slashing ∧
        -- And it was slashable at the epoch of the state before the slashing.
        ∃ validator, getValidator state index = .ok validator ∧
          isSlashableValidator validator (getCurrentEpoch state) = true :=
  foldlM_slashIfSlashable_slashed_or_slashable
    (foldlM_slashIfSlashable_of_processAttesterSlashing computed) slashed

/-- A slashing of two conflicting valid attestations fails its last check exactly in one case. -/
theorem processAttesterSlashing_eq_noneSlashed_iff {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset fork} {slashing : AttesterSlashing preset fork}
    -- The two data are a double or surround vote.
    (conflict :
      isSlashableAttestationData slashing.attestation1.data slashing.attestation2.data = true)
    -- The first indexed attestation is valid in the state.
    (valid1 : isValidIndexedAttestation config checks state slashing.attestation1 = .ok true)
    -- The second indexed attestation is valid in the state.
    (valid2 : isValidIndexedAttestation config checks state slashing.attestation2 = .ok true) :
    -- The step fails with the error that no validator is slashed, which counts the ones in both.
    processAttesterSlashing config checks state slashing =
        .error (.noneSlashed (slashingIndices slashing).length) ↔
      -- No validator in both attestations is slashable at the epoch of the state.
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

/-- An attester slashing of one slashed validator by its two signatures fails at its last check. -/
theorem processAttesterSlashing_eq_noneSlashed_of_single {config : Config}
    {checks : SignatureChecks}
    {state : BeaconState preset fork} {slashing : AttesterSlashing preset fork}
    {index : ValidatorIndex} {validator : Validator}
    -- The fork is before PQ, while attestations carry a BLS signature.
    (before : fork < .pq)
    -- The first attestation names the validator alone.
    (first : slashing.attestation1.attestingIndices.data.toList = [index])
    -- The second names the validator alone too.
    (second : slashing.attestation2.attestingIndices.data.toList = [index])
    -- The two data are a double or surround vote.
    (conflict :
      isSlashableAttestationData slashing.attestation1.data slashing.attestation2.data = true)
    -- The validator at `index` is `validator`.
    (found : getValidator state index = .ok validator)
    -- The validator is already slashed.
    (slashed : validator.slashed = true)
    -- The first signature verifies in the attester domain that the state reads at its target epoch.
    (signedFirst : SignsAttestationAt config checks state validator.pubkey
      slashing.attestation1.data (slashing.attestation1.signature before))
    -- The second signature verifies in the same way, at the target epoch of its own data.
    (signedSecond : SignsAttestationAt config checks state validator.pubkey
      slashing.attestation2.data (slashing.attestation2.signature before)) :
    -- The step fails with the error that it slashed none of its one candidate.
    processAttesterSlashing config checks state slashing = .error (.noneSlashed 1) := by
  have indices : slashingIndices slashing = [index] := by
    simp [slashingIndices, first, second, sortedSet_singleton]
  have quiet := (processAttesterSlashing_eq_noneSlashed_iff conflict
    (isValidIndexedAttestation_single before first found signedFirst)
    (isValidIndexedAttestation_single before second found signedSecond)).mpr
  rw [indices] at quiet
  -- The one validator in both is slashed, so it is not slashable.
  refine quiet fun named member current read => ?_
  obtain rfl := List.mem_singleton.mp member
  obtain rfl := Except.ok.inj (read.symm.trans found)
  simp [isSlashableValidator, slashed]

/-- A validator unslashed after an accepted attester slashing has the record it had before it. -/
private theorem getValidator_of_unslashed {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {slashing : AttesterSlashing preset fork}
    -- The attester slashing takes `state` to `after`.
    (computed : processAttesterSlashing config checks state slashing = .ok after)
    {index : ValidatorIndex} {validator : Validator}
    -- The validator at the index after the slashing.
    (found : getValidator after index = .ok validator)
    -- That validator is not slashed.
    (unslashed : validator.slashed = false) :
    -- It is the validator at the index before the slashing.
    getValidator state index = .ok validator := by
  -- Each step slashes its own validator and keeps the record of every other.
  refine foldlM_slashIfSlashable_rel
    (fun s t => ∀ index validator, getValidator t index = .ok validator →
      validator.slashed = false → getValidator s index = .ok validator)
    (fun _ _ _ found _ => found)
    (fun one two index validator found unslashed =>
      one index validator (two index validator found unslashed) unslashed)
    (fun {_ _ slashedIndex _} _ _ slashed index validator found unslashed => ?_)
    (foldlM_slashIfSlashable_of_processAttesterSlashing computed) index validator found unslashed
  by_cases same : index = slashedIndex
  · subst same
    have flag := (slashValidator_slashedFlag slashed).1
    simp [slashedFlag, found, Except.map, unslashed] at flag
  · rw [← getValidator_slashValidator_of_ne slashed same]
    exact found

/-- Slashing one validator keeps slot, fork versions, genesis root, and registry keys.

Any position not newly slashed keeps its slashed flag and withdrawable epoch. -/
private theorem kept_slashValidator
    -- The preset, fork, configuration, states, and slashed validator index.
    {preset : Preset} {fork : Fork} {config : Config}
    {state after : BeaconState preset fork} {index : ValidatorIndex}
    -- Slashing the validator succeeds and leaves `after`.
    (computed : slashValidator config state index = .ok after) :
    -- The slot is preserved.
    after.slot = state.slot ∧
      -- The fork versions are preserved.
      after.forkVersions = state.forkVersions ∧
      -- The genesis validators root is preserved.
      after.genesisValidatorsRoot = state.genesisValidatorsRoot ∧
      -- The validator registry keeps its size.
      after.validators.data.size = state.validators.data.size ∧
      -- Every validator keeps its keys and non-newly-slashed fields.
      ∀ other old, getValidator state other = .ok old →
        ∃ new, getValidator after other = .ok new ∧
          new.pubkey = old.pubkey ∧ new.xmssPubkey = old.xmssPubkey ∧
          (new.slashed = true ∨
            (new.slashed = old.slashed ∧ new.withdrawableEpoch = old.withdrawableEpoch)) := by
  obtain ⟨run, rfl⟩ := slashValidator_ok computed
  -- The fields outside the registry writes are read from the last state.
  have fields : run.result.slot = state.slot ∧
      run.result.forkVersions = state.forkVersions ∧
      run.result.genesisValidatorsRoot = state.genesisValidatorsRoot := by
    have kept := writesRegistry_slashValidator computed
    obtain ⟨writes, written⟩ := kept
    rw [written]
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨fields.1, fields.2.1, fields.2.2, (sameSizes_slashValidator computed).1, ?_⟩
  intro other old found
  -- The registry of the result is the registry of the marked state.
  have registry : run.result.validators = run.marked.validators := by
    rw [run.validators_result, increaseBalance_validators run.whistleblowerPaidOk,
      increaseBalance_validators run.raisedOk,
      decreaseBalance_validators run.loweredOk]
  by_cases same : other = index
  · subst same
    -- The exited record has the keys of the record before the exit.
    have exitedKeys : run.validator.pubkey = old.pubkey ∧
        run.validator.xmssPubkey = old.xmssPubkey := by
      obtain ⟨validator, readOk, ⟨_, exitedEq⟩ | ⟨_, queued, exitEpoch,
        withdrawableEpoch, queue, _, set⟩⟩ :=
        initiateValidatorExit_ok run.exitedOk
      · rw [found] at readOk
        cases readOk
        have read : getValidator run.exited other = .ok old := by
          rw [exitedEq]
          exact found
        have eq : run.validator = old :=
          Except.ok.inj (run.validatorOk.symm.trans read)
        rw [eq]
        exact ⟨rfl, rfl⟩
      · rw [found] at readOk
        cases readOk
        have read : getValidator run.exited other =
            .ok { old with exitEpoch, withdrawableEpoch } :=
          getValidator_setValidator_self set
        have eq : run.validator = { old with exitEpoch, withdrawableEpoch } :=
          Except.ok.inj (run.validatorOk.symm.trans read)
        rw [eq]
        exact ⟨rfl, rfl⟩
    -- The slashed position holds the exited record, marked slashed.
    refine ⟨{ run.validator with
      slashed := true
      withdrawableEpoch := max run.validator.withdrawableEpoch run.withdrawable },
      ?_, exitedKeys.1, exitedKeys.2, .inl rfl⟩
    rw [getValidator_of_validators_eq registry]
    exact getValidator_setValidator_self run.markedOk
  · -- Every other position is untouched by both validator writes.
    refine ⟨old, ?_, rfl, rfl, .inr ⟨rfl, rfl⟩⟩
    rw [getValidator_of_validators_eq registry,
      getValidator_setValidator_of_ne run.markedOk same]
    obtain ⟨validator, readOk, ⟨_, exitedEq⟩ | ⟨_, queued, exitEpoch,
      withdrawableEpoch, queue, _, set⟩⟩ :=
      initiateValidatorExit_ok run.exitedOk
    · rw [exitedEq]
      exact found
    · rw [getValidator_setValidator_of_ne set same]
      have queuedValidators : queued.validators = state.validators := by
        obtain ⟨left, earliest, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
        rfl
      rw [getValidator_of_validators_eq queuedValidators]
      exact found

/-- Folding `slashIfSlashable` keeps slot, fork versions, genesis root, size, and keys.

Any position not newly slashed keeps its slashed flag and withdrawable epoch. -/
private theorem kept_fold
    -- The preset, fork, configuration, states, indices, and slashing flags.
    {preset : Preset} {fork : Fork} {config : Config}
    {state after : BeaconState preset fork} {indices : List ValidatorIndex}
    {flag last : Bool}
    -- Folding `slashIfSlashable` over `indices` succeeds and leaves `after`.
    (computed : indices.foldlM (slashIfSlashable config) (state, flag) =
      .ok (after, last)) :
    -- The slot is preserved.
    after.slot = state.slot ∧
      -- The fork versions are preserved.
      after.forkVersions = state.forkVersions ∧
      -- The genesis validators root is preserved.
      after.genesisValidatorsRoot = state.genesisValidatorsRoot ∧
      -- The validator registry keeps its size.
      after.validators.data.size = state.validators.data.size ∧
      -- Every validator keeps its keys and non-newly-slashed fields.
      ∀ other old, getValidator state other = .ok old →
        ∃ new, getValidator after other = .ok new ∧
          new.pubkey = old.pubkey ∧ new.xmssPubkey = old.xmssPubkey ∧
          (new.slashed = true ∨
            (new.slashed = old.slashed ∧ new.withdrawableEpoch = old.withdrawableEpoch)) := by
  apply foldlM_slashIfSlashable_rel
    (fun s t : BeaconState preset fork => t.slot = s.slot ∧
      t.forkVersions = s.forkVersions ∧
      t.genesisValidatorsRoot = s.genesisValidatorsRoot ∧
      t.validators.data.size = s.validators.data.size ∧
      ∀ other old, getValidator s other = .ok old →
        ∃ new, getValidator t other = .ok new ∧ new.pubkey = old.pubkey ∧
          new.xmssPubkey = old.xmssPubkey ∧
          (new.slashed = true ∨
            (new.slashed = old.slashed ∧
              new.withdrawableEpoch = old.withdrawableEpoch))) _ _ _ computed
  · intro s
    exact ⟨rfl, rfl, rfl, rfl, fun other old found =>
      ⟨old, found, rfl, rfl, .inr ⟨rfl, rfl⟩⟩⟩
  · intro first second third one two
    refine ⟨two.1.trans one.1, two.2.1.trans one.2.1,
      two.2.2.1.trans one.2.2.1, two.2.2.2.1.trans one.2.2.2.1, ?_⟩
    intro other old found
    obtain ⟨middle, middleFound, middlePubkey, middleXmss, middleCase⟩ :=
      one.2.2.2.2 other old found
    obtain ⟨new, newFound, newPubkey, newXmss, newCase⟩ :=
      two.2.2.2.2 other middle middleFound
    refine ⟨new, newFound, newPubkey.trans middlePubkey,
      newXmss.trans middleXmss, ?_⟩
    rcases newCase with slashed | ⟨slashedEq, withdrawableEq⟩
    · exact .inl slashed
    · rcases middleCase with middleSlashed | ⟨middleSlashedEq,
        middleWithdrawableEq⟩
      · exact .inl (slashedEq.trans middleSlashed)
      · exact .inr ⟨slashedEq.trans middleSlashedEq,
          withdrawableEq.trans middleWithdrawableEq⟩
  · intro s next index validator found slashable slashed
    exact kept_slashValidator slashed

/-- An indexed attestation stays valid when fork versions, genesis root, size, and keys match.

This holds in both the BLS and PQ leanXMSS regimes. -/
private theorem valid_of_kept
    -- The preset, fork, configuration, signature checks, and states.
    {preset : Preset} {fork : Fork} {config : Config}
    {checks : SignatureChecks} {state after : BeaconState preset fork}
    -- The successor state preserves slot, fork versions, genesis root, size, and keys.
    (kept : after.slot = state.slot ∧
      after.forkVersions = state.forkVersions ∧
      after.genesisValidatorsRoot = state.genesisValidatorsRoot ∧
      after.validators.data.size = state.validators.data.size ∧
      ∀ other old, getValidator state other = .ok old →
        ∃ new, getValidator after other = .ok new ∧ new.pubkey = old.pubkey ∧
          new.xmssPubkey = old.xmssPubkey ∧
          (new.slashed = true ∨
            (new.slashed = old.slashed ∧
              new.withdrawableEpoch = old.withdrawableEpoch)))
    -- The indexed attestation.
    {indexed : IndexedAttestation preset fork}
    -- The indexed attestation is valid in `state`.
    (valid : isValidIndexedAttestation config checks state indexed =
      .ok true) :
    -- The same indexed attestation remains valid in `after`.
    isValidIndexedAttestation config checks after indexed = .ok true := by
  by_cases before : fork < .pq
  · -- Before PQ the BLS keys and the domain are what the check reads.
    apply isValidIndexedAttestation_of_signerKeys before valid
    · intro index member validator found
      obtain ⟨new, newFound, pubkey, -, -⟩ := kept.2.2.2.2 index validator found
      exact ⟨new, newFound, pubkey⟩
    · rw [kept.2.1]
    · exact kept.2.2.1
  · -- From PQ the leanXMSS keys and the domain are what the check reads.
    have shape : ¬ (indexed.attestingIndices.data.toList = [] ∨
        indexed.attestingIndices.data.toList ≠
          sortedSet indexed.attestingIndices.data.toList) := by
      intro bad
      simp only [isValidIndexedAttestation, bad, ↓reduceIte] at valid
      cases valid
    have keysEq : indexed.attestingIndices.data.toList.toArray.mapM
        (fun index => do
          return (← liftAccessor (getValidator after index)).xmssPubkey) =
        indexed.attestingIndices.data.toList.toArray.mapM
          (fun index => do
            return (← liftAccessor (getValidator state index)).xmssPubkey) := by
      rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList]
      refine congrArg _ ?_
      apply mapM_congr
      intro index member
      cases found : getValidator state index with
      | ok old =>
        obtain ⟨new, newFound, -, xmss, -⟩ := kept.2.2.2.2 index old found
        simp only [liftAccessor, newFound, Except.mapError, bind,
          Except.bind, pure, Except.pure, xmss]
      | error fault =>
        have noneState : state.validators.data[index.toNat]? = none := by
          cases read : state.validators.data[index.toNat]? with
          | some validator =>
            rw [getValidator_eq_ok_iff.mpr read] at found
            cases found
          | none => rfl
        have noneAfter : after.validators.data[index.toNat]? = none := by
          rw [Array.getElem?_eq_none_iff] at noneState ⊢
          rw [kept.2.2.2.1]
          exact noneState
        have afterError : getValidator after index =
            .error (.indexOutOfRange index) := by
          unfold getValidator
          rw [noneAfter]
        have stateError : getValidator state index =
            .error (.indexOutOfRange index) := by
          unfold getValidator
          rw [noneState]
        rw [stateError] at found
        cases found
        simp only [liftAccessor, afterError, Except.mapError, bind,
          Except.bind]
    have domainEq : getDomain config after DOMAIN_BEACON_ATTESTER
        (some indexed.data.target.epoch) =
        getDomain config state DOMAIN_BEACON_ATTESTER
          (some indexed.data.target.epoch) :=
      getDomain_eq_of_eq kept.2.1 kept.2.2.1 _ _
    simp only [isValidIndexedAttestation, shape, ↓reduceIte, before,
      ↓reduceDIte, keysEq, domainEq] at valid ⊢
    exact valid

/-- **An attester slashing that a state accepts fails on the state it leaves.**

So before Electra, where a block holds two attester slashings, a block with two copies is invalid.

The second copy fails its last check, since no validator in both attestations is slashable. -/
theorem processAttesterSlashing_replay_noneSlashed {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {slashing : AttesterSlashing preset fork}
    -- The attester slashing takes `state` to `after`.
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    -- The same slashing fails at `after`, with the count of the indices in both attestations.
    processAttesterSlashing config checks after slashing =
      .error (.noneSlashed (slashingIndices slashing).length) := by
  obtain ⟨conflict, valid1, valid2⟩ := processAttesterSlashing_checks computed
  have frame := (frame_processAttesterSlashing computed).toFrame
  -- Each signer keeps its BLS and leanXMSS keys, and the domain inputs stay.
  --
  -- So both attestations stay valid, before PQ and from PQ.
  have kept := kept_fold (foldlM_slashIfSlashable_of_processAttesterSlashing computed)
  have stays : ∀ {indexed : IndexedAttestation preset fork},
      isValidIndexedAttestation config checks state indexed = .ok true →
        isValidIndexedAttestation config checks after indexed = .ok true :=
    fun valid => valid_of_kept kept valid
  refine (processAttesterSlashing_eq_noneSlashed_iff conflict (stays valid1) (stays valid2)).mpr ?_
  intro index member validator found
  cases unslashed : validator.slashed
  · -- An unslashed validator had its record before, so it was not slashable then either.
    have before := getValidator_of_unslashed computed found unslashed
    have epoch : getCurrentEpoch after = getCurrentEpoch state := by
      unfold getCurrentEpoch
      rw [frame.slot]
    rw [epoch]
    cases slashable : isSlashableValidator validator (getCurrentEpoch state)
    · rfl
    · have flag := processAttesterSlashing_slashed_of_slashable computed member before slashable
      simp [slashedFlag, found, Except.map, unslashed] at flag
  · -- A slashed validator is not slashable.
    simp [isSlashableValidator, unslashed]

end EthLib.Consensus
