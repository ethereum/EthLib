module

public import EthLib.Consensus.Proofs.Gossip.Operations
public import EthLib.Consensus.Proofs.Transition.AttesterSlashingEpoch

/-!
# Proofs: the checks of an attester slashing, cheapest first

Before PQ, the topic checks the validity of the first attestation before cheaper checks.

Those cheaper checks are the range of the second attestation and the slashable validator.

This module moves the cheaper checks, and the shape of the indices, before both validity checks.

The order then gives the same outcome: accept, ignore or reject.

From PQ each validity check verifies a STARK proof, and the topic runs this order itself.

The theorem compares outcomes without their reasons, and an error stays the same error.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Networking.Gossip Networking.Gossip.ValidationResult

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {seen : Seen} {store : Store preset} {state : BeaconState preset fork}
  {slashing : AttesterSlashing preset fork}

/-- A reordering of the checks of an attester slashing on its topic, cheapest first.

Before PQ it is a proof-side order, not the rule of the topic.

It keeps the first three checks in place.

Then the ranges, the index shape and the slashable validator run before the validity checks.
-/
def validateAttesterSlashingCheapFirst (config : Config) (checks : SignatureChecks) (seen : Seen)
    (store : Store preset) (slashing : AttesterSlashing preset fork)
    (currentTimeMs : UInt64) : Except ForkChoiceError ValidationResult := do
  -- From Fulu to PQ, IGNORE unless `ATTESTER_SLASHINGS_DISABLED_EPOCH` is still in the future.
  let opened ← attesterSlashingsOpen config fork store currentTimeMs
  (ignoreUnless opened "attester slashings are disabled").andThenM fun _ =>
  -- The validators that both attestations name.
  let slashable := slashableIndices slashing
  -- IGNORE unless one of them is not yet among the validators of valid attester slashings.
  (ignoreUnless (slashable.any (!seen.attesterSlashingIndices.contains ·))
    "all attester slashing indices already seen").andThenM fun _ =>
  -- REJECT unless the two data are slashable together: a double vote or a surround vote.
  (rejectUnless (isSlashableAttestationData slashing.attestation1.data
    slashing.attestation2.data) "attestation data is not slashable").andThenM fun _ => do
  -- The checks that follow read the state after the head.
  let state ← store.headState config fork checks
  -- REJECT unless every index of each attestation names a validator of that state.
  (rejectUnless (indicesInRange state slashing.attestation1)
    "validator index out of range in indexed attestation 1").andThenM fun _ =>
  (rejectUnless (indicesInRange state slashing.attestation2)
    "validator index out of range in indexed attestation 2").andThenM fun _ =>
  -- REJECT unless the indices of each attestation are nonempty, sorted, unique and few enough.
  (rejectUnless (indicesWellShaped slashing.attestation1)
    "invalid attesting indices in indexed attestation 1").andThenM fun _ =>
  (rejectUnless (indicesWellShaped slashing.attestation2)
    "invalid attesting indices in indexed attestation 2").andThenM fun _ =>
  -- REJECT unless one validator that both name is slashable at the current epoch.
  (rejectUnless (slashable.any (isSlashableIndex state))
    "no slashable validators in intersection").andThenM fun _ => do
  -- REJECT unless each attestation is valid in that state, its signature included.
  let valid1 ← (isValidIndexedAttestation config checks state slashing.attestation1).mapError
    .transition
  (rejectUnless valid1 "invalid indexed attestation 1").andThenM fun _ => do
  let valid2 ← (isValidIndexedAttestation config checks state slashing.attestation2).mapError
    .transition
  return rejectUnless valid2 "invalid indexed attestation 2"

/-- The checks of the indices of an attestation accept exactly on indices of the right shape.

Otherwise they reject; they never ignore. -/
private theorem checkAttestingIndices_accept_or_reject {number : Nat}
    {attestation : IndexedAttestation preset fork} :
    (checkAttestingIndices number attestation = accept ∧
        indicesWellShaped attestation = true) ∨
      ((∃ reason, checkAttestingIndices number attestation = reject reason) ∧
        indicesWellShaped attestation = false) := by
  cases shaped : indicesWellShaped attestation
  · refine .inr ⟨?_, rfl⟩
    have notAccept : checkAttestingIndices number attestation ≠ accept := fun accepted => by
      rw [checkAttestingIndices_eq_accept_iff.mp accepted] at shaped
      cases shaped
    rcases checkAttestingIndices_cases (number := number) (attestation := attestation) with
      accepted | rejected
    · exact absurd accepted notAccept
    · exact rejected
  · exact .inl ⟨checkAttestingIndices_eq_accept_iff.mpr shaped, rfl⟩

/-- The range check holds exactly when each index names a validator of the state. -/
theorem indicesInRange_eq_true {attestation : IndexedAttestation preset fork} :
    indicesInRange state attestation = true ↔
      ∀ index ∈ attestation.attestingIndices.data.toList,
        index.toNat < state.validators.data.size := by
  simp only [indicesInRange, List.all_eq_true, decide_eq_true_eq]

/-- The outcome in the cheapest order is its chain of checks, in order. -/
theorem validateAttesterSlashingCheapFirst_eq {valid1 valid2 opened : Bool}
    {currentTimeMs : UInt64}
    -- The topic takes attester slashings at the time exactly when `opened` holds.
    (clock : attesterSlashingsOpen config fork store currentTimeMs = .ok opened)
    -- The state after the head of the fork choice is `state`.
    (head : store.headState config fork checks = .ok state)
    -- The validity of the first attestation in `state` is computed, and it is `valid1`.
    (attestation1 : isValidIndexedAttestation config checks state slashing.attestation1 =
      .ok valid1)
    -- The validity of the second attestation in `state` is computed, and it is `valid2`.
    (attestation2 : isValidIndexedAttestation config checks state slashing.attestation2 =
      .ok valid2) :
    -- The cheapest order raises no error, and its outcome is the chain below.
    validateAttesterSlashingCheapFirst config checks seen store slashing currentTimeMs =
      -- IGNORE unless the topic still takes attester slashings.
      .ok ((ignoreUnless opened "attester slashings are disabled").andThen fun _ =>
        -- IGNORE unless a validator that both name is not yet among those of seen slashings.
        (ignoreUnless ((slashableIndices slashing).any
          (!seen.attesterSlashingIndices.contains ·))
          "all attester slashing indices already seen").andThen fun _ =>
        -- REJECT unless the two data are slashable together: a double vote or a surround vote.
        (rejectUnless (isSlashableAttestationData slashing.attestation1.data
          slashing.attestation2.data) "attestation data is not slashable").andThen fun _ =>
        -- REJECT unless each index of the first attestation names a validator of `state`.
        (rejectUnless (indicesInRange state slashing.attestation1)
          "validator index out of range in indexed attestation 1").andThen fun _ =>
        -- REJECT unless each index of the second attestation names a validator of `state`.
        (rejectUnless (indicesInRange state slashing.attestation2)
          "validator index out of range in indexed attestation 2").andThen fun _ =>
        -- REJECT unless the indices of the first attestation are nonempty and strictly increasing.
        (rejectUnless (indicesWellShaped slashing.attestation1)
          "invalid attesting indices in indexed attestation 1").andThen fun _ =>
        -- REJECT unless the indices of the second attestation are nonempty and strictly increasing.
        (rejectUnless (indicesWellShaped slashing.attestation2)
          "invalid attesting indices in indexed attestation 2").andThen fun _ =>
        -- REJECT unless a validator that both name is slashable at the current epoch of `state`.
        (rejectUnless ((slashableIndices slashing).any (isSlashableIndex state))
          "no slashable validators in intersection").andThen fun _ =>
        -- REJECT unless the first attestation is valid.
        (rejectUnless valid1 "invalid indexed attestation 1").andThen fun _ =>
        -- REJECT unless the second attestation is valid.
        rejectUnless valid2 "invalid indexed attestation 2") := by
  unfold validateAttesterSlashingCheapFirst
  cases opened
  · simp [clock, bind, Except.bind, pure, Except.pure]
  · simp only [clock, head, attestation1, attestation2, bind, Except.bind, pure, Except.pure,
      Except.mapError,
      ignoreUnless_andThenM, ignoreUnless_andThen, rejectUnless_andThenM, rejectUnless_andThen,
      apply_ite (Except.ok (ε := ForkChoiceError))]

/-- The cheapest order gives the outcome of the topic, up to the reason, with the same errors.

It accepts, ignores and rejects the same attester slashings, at every fork. -/
theorem validateAttesterSlashingCheapFirst_withoutReason {currentTimeMs : UInt64} :
    -- Both orders give the same outcome without its reason, or the same error.
    (validateAttesterSlashingCheapFirst config checks seen store slashing currentTimeMs).map
        withoutReason =
      (validateAttesterSlashing config checks seen store slashing currentTimeMs).map
        withoutReason := by
  -- Both orders read the clock first, so an error or a closed topic gives one outcome.
  cases clock : attesterSlashingsOpen config fork store currentTimeMs with
  | error e =>
    unfold validateAttesterSlashingCheapFirst validateAttesterSlashing
    simp [clock, bind, Except.bind]
  | ok opened =>
  cases opened
  · unfold validateAttesterSlashingCheapFirst validateAttesterSlashing
    simp [clock, bind, Except.bind, pure, Except.pure]
  cases head : store.headState config fork checks with
  | error e =>
    -- Both orders read the head state after the same three checks, so they fail alike.
    unfold validateAttesterSlashingCheapFirst validateAttesterSlashing
    simp only [clock, head, bind, Except.bind, pure, Except.pure, ignoreUnless, ↓reduceIte,
      andThenM]
  | ok state =>
    by_cases range1 : indicesInRange state slashing.attestation1 = true
    · -- An attestation whose indices name validators is checked without error.
      obtain ⟨valid1, attestation1⟩ := isValidIndexedAttestation_total (config := config)
        (checks := checks) (indicesInRange_eq_true.mp range1)
      by_cases range2 : indicesInRange state slashing.attestation2 = true
      · obtain ⟨valid2, attestation2⟩ := isValidIndexedAttestation_total (config := config)
          (checks := checks) (indicesInRange_eq_true.mp range2)
        -- Indices of the wrong shape make the validity check false.
        have shape1 : indicesWellShaped slashing.attestation1 = false → valid1 = false :=
          fun bad => Except.ok.inj (attestation1.symm.trans
            (isValidIndexedAttestation_of_indicesWellShaped_eq_false bad))
        have shape2 : indicesWellShaped slashing.attestation2 = false → valid2 = false :=
          fun bad => Except.ok.inj (attestation2.symm.trans
            (isValidIndexedAttestation_of_indicesWellShaped_eq_false bad))
        rw [validateAttesterSlashingCheapFirst_eq clock head attestation1 attestation2]
        by_cases before : fork < .pq
        · rw [validateAttesterSlashing_eq before clock head attestation1 attestation2, range1,
            range2]
          -- What is left is a chain of boolean checks, the same checks in both orders.
          generalize (slashableIndices slashing).any (!seen.attesterSlashingIndices.contains ·) =
            fresh
          generalize isSlashableAttestationData slashing.attestation1.data
            slashing.attestation2.data = data
          generalize (slashableIndices slashing).any (isSlashableIndex state) = slashable
          generalize indicesWellShaped slashing.attestation1 = well1 at shape1 ⊢
          generalize indicesWellShaped slashing.attestation2 = well2 at shape2 ⊢
          cases fresh <;> cases data <;> cases slashable <;> cases well1 <;> cases well2 <;>
            cases valid1 <;> cases valid2
          all_goals first | rfl | exact absurd (shape1 rfl) (by decide) |
            exact absurd (shape2 rfl) (by decide)
        · rw [validateAttesterSlashing_eq_of_pq (Nat.le_of_not_lt before) head attestation1
            attestation2, range1, range2]
          -- From PQ the checks of the indices pass exactly on indices of the right shape.
          have check1 := checkAttestingIndices_accept_or_reject (number := 1)
            (attestation := slashing.attestation1)
          have check2 := checkAttestingIndices_accept_or_reject (number := 2)
            (attestation := slashing.attestation2)
          generalize (slashableIndices slashing).any (!seen.attesterSlashingIndices.contains ·) =
            fresh
          generalize isSlashableAttestationData slashing.attestation1.data
            slashing.attestation2.data = data
          generalize (slashableIndices slashing).any (isSlashableIndex state) = slashable
          generalize checkAttestingIndices 1 slashing.attestation1 = c1 at check1 ⊢
          generalize checkAttestingIndices 2 slashing.attestation2 = c2 at check2 ⊢
          generalize indicesWellShaped slashing.attestation1 = well1 at shape1 check1 ⊢
          generalize indicesWellShaped slashing.attestation2 = well2 at shape2 check2 ⊢
          rcases check1 with ⟨rfl, rfl⟩ | ⟨⟨_, rfl⟩, rfl⟩ <;>
          rcases check2 with ⟨rfl, rfl⟩ | ⟨⟨_, rfl⟩, rfl⟩ <;>
          cases fresh <;> cases data <;> cases slashable <;> cases valid1 <;> cases valid2
          all_goals rfl
      · -- The second range rejects, after a first validity check that cannot fail.
        unfold validateAttesterSlashingCheapFirst validateAttesterSlashing
        simp only [clock, head, attestation1, range1, range2, bind, Except.bind, pure,
          Except.pure, Except.mapError, rejectUnless, ignoreUnless, Bool.false_eq_true,
          ↓reduceIte, andThenM]
        repeat' split
        all_goals simp_all [withoutReason, Except.map]
    · -- The first range rejects in both orders.
      unfold validateAttesterSlashingCheapFirst validateAttesterSlashing
      simp only [clock, head, range1, bind, Except.bind, pure, Except.pure, rejectUnless,
        ignoreUnless, Bool.false_eq_true, ↓reduceIte, andThenM]

/-- The cheapest order accepts exactly the attester slashings that the topic accepts. -/
theorem validateAttesterSlashingCheapFirst_eq_accept_iff {currentTimeMs : UInt64} :
    -- The cheapest order accepts the slashing exactly when the topic accepts it.
    validateAttesterSlashingCheapFirst config checks seen store slashing currentTimeMs =
        .ok accept ↔
      validateAttesterSlashing config checks seen store slashing currentTimeMs = .ok accept := by
  have same := validateAttesterSlashingCheapFirst_withoutReason (config := config)
    (checks := checks) (seen := seen) (store := store) (slashing := slashing)
    (currentTimeMs := currentTimeMs)
  constructor
  · intro accepted
    rw [accepted] at same
    revert same
    cases validateAttesterSlashing config checks seen store slashing currentTimeMs with
    | error => intro same; cases same
    | ok result => cases result <;> intro same <;> first | rfl | cases same
  · intro accepted
    rw [accepted] at same
    revert same
    cases validateAttesterSlashingCheapFirst config checks seen store slashing currentTimeMs with
    | error => intro same; cases same
    | ok result => cases result <;> intro same <;> first | rfl | cases same

end EthLib.Consensus
