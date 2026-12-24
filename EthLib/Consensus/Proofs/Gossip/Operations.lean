module

public import EthLib.Consensus.Gossip.Operations
public import EthLib.Networking.Proofs.Gossip.Validation

/-!
# Proofs: the outcomes of the operation topics

Each topic checks a message in a fixed order, so its outcome is a chain of checks.

Once the clock, the head state and each signature are computed, the outcome is that chain.

From the chain follows which messages each topic accepts, ignores and rejects.

A valid message records its key, and the same message is then ignored.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Networking.Gossip Networking.Gossip.ValidationResult

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {seen : Seen} {store : Store preset fork} {currentTimeMs : UInt64}
  {state : BeaconState preset fork}

/-- A set of seen keys answers false for a key exactly when the key is not in it. -/
theorem seenKeys_contains_eq_false {keys : Std.TreeSet ValidatorIndex} {index : ValidatorIndex} :
    keys.contains index = false ↔ index ∉ keys := by
  rw [Std.TreeSet.mem_iff_contains, Bool.not_eq_true]

/-! ## Voluntary exits -/

section VoluntaryExit

variable {signed : SignedVoluntaryExit} {future : Bool} {validator : Validator}
  {eligible : Epoch} {pending : Gwei} {valid : Bool}

/-- An exit whose validator has a valid exit already is ignored. -/
theorem validateVoluntaryExit_of_seen
    (known : signed.message.validatorIndex ∈ seen.voluntaryExitIndices) :
    validateVoluntaryExit config checks seen store signed currentTimeMs =
      .ok (.ignore "already seen voluntary exit for this validator") := by
  simp [validateVoluntaryExit, seenKeys_contains_eq_false, known, pure, Except.pure]

/-- A valid exit records its validator, so the same exit is then ignored. -/
theorem validateVoluntaryExit_recordVoluntaryExit :
    validateVoluntaryExit config checks (seen.recordVoluntaryExit signed) store signed
        currentTimeMs =
      .ok (.ignore "already seen voluntary exit for this validator") :=
  validateVoluntaryExit_of_seen (by simp [Seen.recordVoluntaryExit])

/-- After the seen keys and the clock, an exit naming no validator of the head state is rejected. -/
theorem validateVoluntaryExit_of_missing
    -- The clock gives `future`: whether the epoch of the exit is in the future.
    (clock : store.isFutureEpoch config signed.message.epoch currentTimeMs = .ok future)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The validator index of the exit names no validator of `state`.
    (missing : state.validators.data[signed.message.validatorIndex.toNat]? = none) :
    -- The outcome is the chain of checks below, in order.
    validateVoluntaryExit config checks seen store signed currentTimeMs =
      -- Ignore the exit if a valid exit of its validator was already seen.
      .ok ((ignoreUnless (!seen.voluntaryExitIndices.contains signed.message.validatorIndex)
          "already seen voluntary exit for this validator").andThen fun _ =>
        -- Ignore it if its epoch is in the future.
        (ignoreUnless (!future) "voluntary exit epoch is in the future").andThen fun _ =>
        -- Otherwise reject it, since its validator index is out of range.
        .reject "validator index out of range") := by
  unfold validateVoluntaryExit
  simp only [clock, head, missing, bind, Except.bind, pure, Except.pure,
    ignoreUnless_andThenM, ignoreUnless_andThen, apply_ite (Except.ok (ε := ForkChoiceError))]

/-- Once its inputs are computed, the outcome of an exit is its chain of checks, in order. -/
theorem validateVoluntaryExit_eq
    -- The clock gives `future`: whether the epoch of the exit is in the future.
    (clock : store.isFutureEpoch config signed.message.epoch currentTimeMs = .ok future)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The validator index of the exit names `validator` in `state`.
    (found : state.validators.data[signed.message.validatorIndex.toNat]? = some validator)
    -- Its activation epoch plus the shard committee period is `eligible`, with no overflow.
    (sum : addChecked validator.activationEpoch config.SHARD_COMMITTEE_PERIOD = .ok eligible)
    -- The balance that the validator has queued to withdraw is `pending`.
    (owed : pendingBalanceToWithdraw state signed.message.validatorIndex = .ok pending)
    -- The check of the exit signature against the public key of `validator` gives `valid`.
    (signature : isValidVoluntaryExitSignature config checks state validator.pubkey signed =
      .ok valid) :
    -- The outcome is the chain of checks below, in order.
    validateVoluntaryExit config checks seen store signed currentTimeMs =
      -- Ignore the exit if a valid exit of its validator was already seen.
      .ok ((ignoreUnless (!seen.voluntaryExitIndices.contains signed.message.validatorIndex)
          "already seen voluntary exit for this validator").andThen fun _ =>
        -- Ignore it if its epoch is in the future.
        (ignoreUnless (!future) "voluntary exit epoch is in the future").andThen fun _ =>
        -- Ignore it unless the exit epoch of the validator is the far future epoch.
        (ignoreUnless (validator.exitEpoch == FAR_FUTURE_EPOCH)
          "validator has already initiated exit").andThen fun _ =>
        -- Reject it unless the validator is active at the current epoch of `state`.
        (rejectUnless (isActiveValidator validator (getCurrentEpoch state))
          "validator is not active").andThen fun _ =>
        -- Reject it unless `eligible` is at most that current epoch.
        (rejectUnless (decide (eligible ≤ getCurrentEpoch state))
          "validator has not been active long enough").andThen fun _ =>
        -- Ignore it unless `pending` is 0.
        (ignoreUnless (pending == 0) "validator has pending partial withdrawals").andThen fun _ =>
        -- Reject it unless the signature is valid.
        rejectUnless valid "invalid voluntary exit signature") := by
  unfold validateVoluntaryExit
  simp only [clock, head, found, sum, owed, signature, bind, Except.bind, pure, Except.pure,
    Except.mapError,
    ignoreUnless_andThenM, ignoreUnless_andThen, rejectUnless_andThenM, rejectUnless_andThen,
    apply_ite (Except.ok (ε := ForkChoiceError))]

/-- Once its inputs are computed, an exit is ignored exactly in four cases. -/
theorem validateVoluntaryExit_ignored
    -- The clock gives `future`: whether the epoch of the exit is in the future.
    (clock : store.isFutureEpoch config signed.message.epoch currentTimeMs = .ok future)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The validator index of the exit names `validator` in `state`.
    (found : state.validators.data[signed.message.validatorIndex.toNat]? = some validator)
    -- Its activation epoch plus the shard committee period is `eligible`, with no overflow.
    (sum : addChecked validator.activationEpoch config.SHARD_COMMITTEE_PERIOD = .ok eligible)
    -- The balance that the validator has queued to withdraw is `pending`.
    (owed : pendingBalanceToWithdraw state signed.message.validatorIndex = .ok pending)
    -- The check of the exit signature against the public key of `validator` gives `valid`.
    (signature : isValidVoluntaryExitSignature config checks state validator.pubkey signed =
      .ok valid) :
    -- The exit is ignored for some reason exactly when one of the cases below holds.
    (∃ reason, validateVoluntaryExit config checks seen store signed currentTimeMs =
        .ok (.ignore reason)) ↔
      -- A valid exit of its validator was already seen.
      signed.message.validatorIndex ∈ seen.voluntaryExitIndices ∨
        -- Or its epoch is in the future.
        future = true ∨
        -- Or the exit epoch of the validator is not the far future epoch.
        validator.exitEpoch ≠ FAR_FUTURE_EPOCH ∨
        -- Or the validator is active at the current epoch of `state`, and two more facts hold.
        (isActiveValidator validator (getCurrentEpoch state) = true ∧
          -- The first is that `eligible` is at most that current epoch.
          eligible ≤ getCurrentEpoch state ∧
          -- The second is that `pending` is not 0.
          pending ≠ 0) := by
  rw [validateVoluntaryExit_eq clock head found sum owed signature]
  simp only [Except.ok.injEq, ignoreUnless_andThen, rejectUnless_andThen]
  repeat' split
  all_goals simp_all [seenKeys_contains_eq_false, UInt64.le_iff_toNat_le]
  all_goals omega

/-- Once its inputs are computed, an exit is valid exactly when every check passes. -/
theorem validateVoluntaryExit_eq_accept
    -- The clock gives `future`: whether the epoch of the exit is in the future.
    (clock : store.isFutureEpoch config signed.message.epoch currentTimeMs = .ok future)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The validator index of the exit names `validator` in `state`.
    (found : state.validators.data[signed.message.validatorIndex.toNat]? = some validator)
    -- Its activation epoch plus the shard committee period is `eligible`, with no overflow.
    (sum : addChecked validator.activationEpoch config.SHARD_COMMITTEE_PERIOD = .ok eligible)
    -- The balance that the validator has queued to withdraw is `pending`.
    (owed : pendingBalanceToWithdraw state signed.message.validatorIndex = .ok pending)
    -- The check of the exit signature against the public key of `validator` gives `valid`.
    (signature : isValidVoluntaryExitSignature config checks state validator.pubkey signed =
      .ok valid) :
    -- The exit is accepted exactly when all the facts below hold.
    validateVoluntaryExit config checks seen store signed currentTimeMs = .ok accept ↔
      -- No valid exit of its validator was seen yet.
      signed.message.validatorIndex ∉ seen.voluntaryExitIndices ∧
        -- Its epoch is not in the future.
        future = false ∧
        -- The exit epoch of the validator is the far future epoch.
        validator.exitEpoch = FAR_FUTURE_EPOCH ∧
        -- The validator is active at the current epoch of `state`.
        isActiveValidator validator (getCurrentEpoch state) = true ∧
        -- The epoch `eligible` is at most that current epoch.
        eligible ≤ getCurrentEpoch state ∧
        -- The value `pending` is 0.
        pending = 0 ∧
        -- The signature is valid.
        valid = true := by
  rw [validateVoluntaryExit_eq clock head found sum owed signature]
  simp only [Except.ok.injEq, ignoreUnless_andThen, rejectUnless_andThen]
  repeat' split
  all_goals simp_all [seenKeys_contains_eq_false, UInt64.le_iff_toNat_le]
  all_goals omega

end VoluntaryExit

/-! ## Proposer slashings -/

section ProposerSlashing

variable {slashing : ProposerSlashing} {proposer : Validator} {valid1 valid2 : Bool}

/-- A slashing of a proposer that has a valid slashing already is ignored. -/
theorem validateProposerSlashing_of_seen
    (known : slashing.signedHeader1.message.proposerIndex ∈ seen.proposerSlashingIndices) :
    validateProposerSlashing config checks seen store slashing =
      .ok (.ignore "already seen proposer slashing for this proposer") := by
  simp [validateProposerSlashing, seenKeys_contains_eq_false, known, pure, Except.pure]

/-- A valid proposer slashing records its proposer, so the same slashing is then ignored. -/
theorem validateProposerSlashing_recordProposerSlashing :
    validateProposerSlashing config checks (seen.recordProposerSlashing slashing) store slashing =
      .ok (.ignore "already seen proposer slashing for this proposer") :=
  validateProposerSlashing_of_seen (by simp [Seen.recordProposerSlashing])

/-- Once its inputs are computed, the outcome of a proposer slashing is its chain of checks. -/
theorem validateProposerSlashing_eq
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The proposer index of the first header names `proposer` in `state`.
    (found : state.validators.data[slashing.signedHeader1.message.proposerIndex.toNat]? =
      some proposer)
    -- The check of the first header signature against the public key of `proposer` gives `valid1`.
    (signature1 : isValidHeaderSignature config checks state proposer.pubkey
      slashing.signedHeader1 = .ok valid1)
    -- The check of the second header signature against that public key gives `valid2`.
    (signature2 : isValidHeaderSignature config checks state proposer.pubkey
      slashing.signedHeader2 = .ok valid2) :
    -- The outcome is the chain of checks below, in order.
    validateProposerSlashing config checks seen store slashing =
      -- Ignore the slashing if a valid slashing of its proposer was already seen.
      .ok ((ignoreUnless (!seen.proposerSlashingIndices.contains
          slashing.signedHeader1.message.proposerIndex)
          "already seen proposer slashing for this proposer").andThen fun _ =>
        -- Reject it unless the two headers have the same slot.
        (rejectUnless (slashing.signedHeader1.message.slot == slashing.signedHeader2.message.slot)
          "header slots do not match").andThen fun _ =>
        -- Reject it unless the two headers have the same proposer index.
        (rejectUnless (slashing.signedHeader1.message.proposerIndex ==
          slashing.signedHeader2.message.proposerIndex)
          "header proposer indices do not match").andThen fun _ =>
        -- Reject it unless the two headers differ.
        (rejectUnless (slashing.signedHeader1.message != slashing.signedHeader2.message)
          "headers are not different").andThen fun _ =>
        -- Reject it unless the proposer is slashable at the current epoch of `state`.
        (rejectUnless (isSlashableValidator proposer (getCurrentEpoch state))
          "proposer is not slashable").andThen fun _ =>
        -- Reject it unless the first signature is valid.
        (rejectUnless valid1 "invalid proposer slashing signature").andThen fun _ =>
        -- Reject it unless the second signature is valid.
        rejectUnless valid2 "invalid proposer slashing signature") := by
  unfold validateProposerSlashing
  simp only [head, found, signature1, signature2, bind, Except.bind, pure, Except.pure,
    ignoreUnless_andThenM, ignoreUnless_andThen, rejectUnless_andThenM, rejectUnless_andThen,
    apply_ite (Except.ok (ε := ForkChoiceError))]

/-- Once its inputs are computed, a proposer slashing is valid exactly when every check passes. -/
theorem validateProposerSlashing_eq_accept
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The proposer index of the first header names `proposer` in `state`.
    (found : state.validators.data[slashing.signedHeader1.message.proposerIndex.toNat]? =
      some proposer)
    -- The check of the first header signature against the public key of `proposer` gives `valid1`.
    (signature1 : isValidHeaderSignature config checks state proposer.pubkey
      slashing.signedHeader1 = .ok valid1)
    -- The check of the second header signature against that public key gives `valid2`.
    (signature2 : isValidHeaderSignature config checks state proposer.pubkey
      slashing.signedHeader2 = .ok valid2) :
    -- The slashing is accepted exactly when all the facts below hold.
    validateProposerSlashing config checks seen store slashing = .ok accept ↔
      -- No valid slashing of its proposer was seen yet.
      slashing.signedHeader1.message.proposerIndex ∉ seen.proposerSlashingIndices ∧
        -- The two headers have the same slot.
        slashing.signedHeader1.message.slot = slashing.signedHeader2.message.slot ∧
        -- The two headers have the same proposer index.
        slashing.signedHeader1.message.proposerIndex =
          slashing.signedHeader2.message.proposerIndex ∧
        -- The two headers differ.
        slashing.signedHeader1.message ≠ slashing.signedHeader2.message ∧
        -- The proposer is slashable at the current epoch of `state`.
        isSlashableValidator proposer (getCurrentEpoch state) = true ∧
        -- The first signature is valid.
        valid1 = true ∧
        -- The second signature is valid.
        valid2 = true := by
  rw [validateProposerSlashing_eq head found signature1 signature2]
  simp only [Except.ok.injEq, ignoreUnless_andThen, rejectUnless_andThen]
  repeat' split
  all_goals simp_all [seenKeys_contains_eq_false]

/-- Once its inputs are computed, a proposer slashing is ignored only as a duplicate. -/
theorem validateProposerSlashing_ignored
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The proposer index of the first header names `proposer` in `state`.
    (found : state.validators.data[slashing.signedHeader1.message.proposerIndex.toNat]? =
      some proposer)
    -- The check of the first header signature against the public key of `proposer` gives `valid1`.
    (signature1 : isValidHeaderSignature config checks state proposer.pubkey
      slashing.signedHeader1 = .ok valid1)
    -- The check of the second header signature against that public key gives `valid2`.
    (signature2 : isValidHeaderSignature config checks state proposer.pubkey
      slashing.signedHeader2 = .ok valid2) :
    -- The slashing is ignored for some reason exactly when the fact below holds.
    (∃ reason, validateProposerSlashing config checks seen store slashing =
        .ok (.ignore reason)) ↔
      -- A valid slashing of its proposer was already seen.
      slashing.signedHeader1.message.proposerIndex ∈ seen.proposerSlashingIndices := by
  rw [validateProposerSlashing_eq head found signature1 signature2]
  simp only [Except.ok.injEq, ignoreUnless_andThen, rejectUnless_andThen]
  repeat' split
  all_goals simp_all [seenKeys_contains_eq_false]

end ProposerSlashing

/-! ## Attester slashings -/

section AttesterSlashing

variable {slashing : AttesterSlashing preset fork} {valid1 valid2 : Bool}
  {currentTimeMs : UInt64} {opened : Bool}

/-- Before Fulu the topic takes attester slashings, and it reads no clock. -/
theorem attesterSlashingsOpen_of_lt_fulu
    -- The fork is before Fulu.
    (before : ¬ .fusaka ≤ fork) :
    -- The topic takes attester slashings.
    attesterSlashingsOpen config store currentTimeMs = .ok true := by
  simp [attesterSlashingsOpen, before, pure, Except.pure]

/-- Once the topic takes no attester slashing, it ignores every one, before any other check.

EIP-8560, §Attester Slashings Outside Blocks. -/
theorem validateAttesterSlashing_of_closed
    -- The topic takes no attester slashing at the time.
    (closed : attesterSlashingsOpen config store currentTimeMs = .ok false) :
    -- The slashing is ignored, whatever the seen validators, the head and the signatures.
    validateAttesterSlashing config checks seen store slashing currentTimeMs =
      .ok (.ignore "attester slashings are disabled") := by
  simp [validateAttesterSlashing, closed, bind, Except.bind, ignoreUnless, andThenM, pure,
    Except.pure]

/-- An attester slashing whose every slashable validator is already recorded is ignored.

This holds when the two attestations share no validator, since then nothing is new.

The reason is the seen one when the topic still takes attester slashings.

From Fulu, the topic reads the clock for that. -/
theorem validateAttesterSlashing_of_seen
    -- The topic still takes attester slashings at the time.
    (opened : attesterSlashingsOpen config store currentTimeMs = .ok true)
    (known : ∀ index ∈ slashableIndices slashing,
      index ∈ seen.attesterSlashingIndices) :
    validateAttesterSlashing config checks seen store slashing currentTimeMs =
      .ok (.ignore "all attester slashing indices already seen") := by
  have none_new : (slashableIndices slashing).any
      (!seen.attesterSlashingIndices.contains ·) = false := by
    simpa [seenKeys_contains_eq_false] using known
  simp [validateAttesterSlashing, opened, none_new, bind, Except.bind, pure, Except.pure]

/-- A valid attester slashing records its slashable validators.

So the same slashing is then ignored, for the same reason while the topic takes them. -/
theorem validateAttesterSlashing_recordAttesterSlashing
    -- The topic still takes attester slashings at the time.
    (opened : attesterSlashingsOpen config store currentTimeMs = .ok true) :
    validateAttesterSlashing config checks (seen.recordAttesterSlashing slashing) store
        slashing currentTimeMs =
      .ok (.ignore "all attester slashing indices already seen") :=
  validateAttesterSlashing_of_seen opened fun index mem => by
    simp [Seen.recordAttesterSlashing, mem]

/-- Once its inputs are computed, the outcome of an attester slashing is its chain of checks. -/
theorem validateAttesterSlashing_eq
    -- The topic takes attester slashings at the time exactly when `opened` holds.
    (clock : attesterSlashingsOpen config store currentTimeMs = .ok opened)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The validity of the first attestation in `state`, its signature included, is `valid1`.
    (attestation1 : isValidIndexedAttestation config checks state slashing.attestation1 =
      .ok valid1)
    -- The validity of the second attestation in `state`, its signature included, is `valid2`.
    (attestation2 : isValidIndexedAttestation config checks state slashing.attestation2 =
      .ok valid2) :
    -- The outcome is the chain of checks below, in order.
    validateAttesterSlashing config checks seen store slashing currentTimeMs =
      -- Ignore the slashing unless the topic still takes attester slashings.
      .ok ((ignoreUnless opened "attester slashings are disabled").andThen fun _ =>
        -- Ignore it unless a validator that both attestations name is not yet seen.
        (ignoreUnless ((slashableIndices slashing).any
          (!seen.attesterSlashingIndices.contains ·))
          "all attester slashing indices already seen").andThen fun _ =>
        -- Reject it unless the two data are slashable together: a double or a surround vote.
        (rejectUnless (isSlashableAttestationData slashing.attestation1.data
          slashing.attestation2.data) "attestation data is not slashable").andThen fun _ =>
        -- Reject it unless every index of the first attestation names a validator of `state`.
        (rejectUnless (indicesInRange state slashing.attestation1)
          "validator index out of range in indexed attestation 1").andThen fun _ =>
        -- Reject it unless the first attestation is valid.
        (rejectUnless valid1 "invalid indexed attestation 1").andThen fun _ =>
        -- Reject it unless every index of the second attestation names a validator of `state`.
        (rejectUnless (indicesInRange state slashing.attestation2)
          "validator index out of range in indexed attestation 2").andThen fun _ =>
        -- Reject it unless the second attestation is valid.
        (rejectUnless valid2 "invalid indexed attestation 2").andThen fun _ =>
        -- Reject it unless a validator that both name is slashable at the current epoch.
        rejectUnless ((slashableIndices slashing).any (isSlashableIndex state))
          "no slashable validators in intersection") := by
  unfold validateAttesterSlashing
  cases opened
  · simp [clock, bind, Except.bind, pure, Except.pure]
  · simp only [clock, head, attestation1, attestation2, bind, Except.bind, pure, Except.pure,
      Except.mapError,
      ignoreUnless_andThenM, ignoreUnless_andThen, rejectUnless_andThenM, rejectUnless_andThen,
      apply_ite (Except.ok (ε := ForkChoiceError))]

/-- Once its inputs are computed, an attester slashing is ignored only for two reasons.

The topic takes no attester slashing at the time, or no validator that both name is new. -/
theorem validateAttesterSlashing_ignored
    -- The topic takes attester slashings at the time exactly when `opened` holds.
    (clock : attesterSlashingsOpen config store currentTimeMs = .ok opened)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The validity of the first attestation in `state`, its signature included, is `valid1`.
    (attestation1 : isValidIndexedAttestation config checks state slashing.attestation1 =
      .ok valid1)
    -- The validity of the second attestation in `state`, its signature included, is `valid2`.
    (attestation2 : isValidIndexedAttestation config checks state slashing.attestation2 =
      .ok valid2) :
    -- The slashing is ignored for some reason exactly when one of the facts below holds.
    (∃ reason, validateAttesterSlashing config checks seen store slashing currentTimeMs =
        .ok (.ignore reason)) ↔
      -- The topic takes no attester slashing at the time.
      opened = false ∨
        -- Every validator that both attestations name is already seen.
        ∀ index ∈ slashableIndices slashing, index ∈ seen.attesterSlashingIndices := by
  rw [validateAttesterSlashing_eq clock head attestation1 attestation2]
  simp only [Except.ok.injEq, ignoreUnless_andThen, rejectUnless_andThen]
  repeat' split
  all_goals simp_all [seenKeys_contains_eq_false]

/-- Once its inputs are computed, an attester slashing is valid exactly when each check passes. -/
theorem validateAttesterSlashing_eq_accept
    -- The topic takes attester slashings at the time exactly when `opened` holds.
    (clock : attesterSlashingsOpen config store currentTimeMs = .ok opened)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The validity of the first attestation in `state`, its signature included, is `valid1`.
    (attestation1 : isValidIndexedAttestation config checks state slashing.attestation1 =
      .ok valid1)
    -- The validity of the second attestation in `state`, its signature included, is `valid2`.
    (attestation2 : isValidIndexedAttestation config checks state slashing.attestation2 =
      .ok valid2) :
    -- The slashing is accepted exactly when all the facts below hold.
    validateAttesterSlashing config checks seen store slashing currentTimeMs = .ok accept ↔
      -- The topic still takes attester slashings.
      opened = true ∧
        -- A validator that both attestations name is not yet seen.
        (∃ index ∈ slashableIndices slashing,
          index ∉ seen.attesterSlashingIndices) ∧
        -- The two data are slashable together: a double or a surround vote.
        isSlashableAttestationData slashing.attestation1.data slashing.attestation2.data = true ∧
        -- Every index of the first attestation names a validator of `state`.
        indicesInRange state slashing.attestation1 = true ∧
        -- The first attestation is valid.
        valid1 = true ∧
        -- Every index of the second attestation names a validator of `state`.
        indicesInRange state slashing.attestation2 = true ∧
        -- The second attestation is valid.
        valid2 = true ∧
        -- A validator that both name is slashable at the current epoch of `state`.
        ∃ index ∈ slashableIndices slashing, isSlashableIndex state index = true := by
  rw [validateAttesterSlashing_eq clock head attestation1 attestation2]
  simp only [Except.ok.injEq, ignoreUnless_andThen, rejectUnless_andThen]
  repeat' split
  all_goals simp_all [seenKeys_contains_eq_false]

end AttesterSlashing

/-! ## Changes of BLS credentials -/

section BlsToExecutionChange

variable {signed : SignedBLSToExecutionChange} {early : Bool} {validator : Validator}
  {valid : Bool}

/-- A change for a validator that has a valid change already is ignored. -/
theorem validateBlsToExecutionChange_of_seen
    (known : signed.message.validatorIndex ∈ seen.blsToExecutionChangeIndices) :
    validateBlsToExecutionChange config checks seen store signed currentTimeMs =
      .ok (.ignore "already seen BLS to execution change for this validator") := by
  simp [validateBlsToExecutionChange, seenKeys_contains_eq_false, known, pure, Except.pure]

/-- A valid change records its validator, so the same change is then ignored. -/
theorem validateBlsToExecutionChange_recordBlsToExecutionChange :
    validateBlsToExecutionChange config checks (seen.recordBlsToExecutionChange signed) store
        signed currentTimeMs =
      .ok (.ignore "already seen BLS to execution change for this validator") :=
  validateBlsToExecutionChange_of_seen (by simp [Seen.recordBlsToExecutionChange])

/-- Once its inputs are computed, the outcome of a change of credentials is its chain of checks.

The check compares the last 31 bytes of the credentials with the hash of the key.

The Capella networking specification sets it, §New `bls_to_execution_change`. -/
theorem validateBlsToExecutionChange_eq
    -- The clock gives `early`: whether the Capella fork epoch is in the future.
    (clock : store.isFutureEpoch config config.CAPELLA_FORK_EPOCH currentTimeMs = .ok early)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The validator index of the change names `validator` in `state`.
    (found : state.validators.data[signed.message.validatorIndex.toNat]? = some validator)
    -- The check of the change signature against the BLS key of the change gives `valid`.
    (signature : isValidBlsToExecutionChangeSignature config checks state signed = .ok valid) :
    -- The outcome is the chain of checks below, in order.
    validateBlsToExecutionChange config checks seen store signed currentTimeMs =
      -- Ignore the change if a valid change for its validator was already seen.
      .ok ((ignoreUnless (!seen.blsToExecutionChangeIndices.contains
          signed.message.validatorIndex)
          "already seen BLS to execution change for this validator").andThen fun _ =>
        -- Ignore it if the Capella fork epoch is in the future.
        (ignoreUnless (!early) "current epoch is pre-capella").andThen fun _ =>
        -- Reject it unless the withdrawal credentials of the validator have the BLS prefix.
        (rejectUnless (blsCredentialsPrefixed validator.withdrawalCredentials)
          "validator does not have BLS withdrawal credentials").andThen fun _ =>
        -- Reject it unless their last 31 bytes are those of the SHA-256 hash of its BLS key.
        (rejectUnless (blsCredentialsMatch validator.withdrawalCredentials
          signed.message.fromBlsPubkey)
          "pubkey does not match validator withdrawal credentials").andThen fun _ =>
        -- Reject it unless the signature is valid.
        rejectUnless valid "invalid BLS to execution change signature") := by
  unfold validateBlsToExecutionChange
  simp only [clock, head, found, signature, bind, Except.bind, pure, Except.pure,
    ignoreUnless_andThenM, ignoreUnless_andThen, rejectUnless_andThenM, rejectUnless_andThen,
    apply_ite (Except.ok (ε := ForkChoiceError))]

/-- Once its inputs are computed, a change of BLS credentials is ignored exactly in two cases. -/
theorem validateBlsToExecutionChange_ignored
    -- The clock gives `early`: whether the Capella fork epoch is in the future.
    (clock : store.isFutureEpoch config config.CAPELLA_FORK_EPOCH currentTimeMs = .ok early)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The validator index of the change names `validator` in `state`.
    (found : state.validators.data[signed.message.validatorIndex.toNat]? = some validator)
    -- The check of the change signature against the BLS key of the change gives `valid`.
    (signature : isValidBlsToExecutionChangeSignature config checks state signed = .ok valid) :
    -- The change is ignored for some reason exactly when one of the cases below holds.
    (∃ reason, validateBlsToExecutionChange config checks seen store signed currentTimeMs =
        .ok (.ignore reason)) ↔
      -- A valid change for its validator was already seen.
      signed.message.validatorIndex ∈ seen.blsToExecutionChangeIndices ∨
        -- Or the Capella fork epoch is in the future.
        early = true := by
  rw [validateBlsToExecutionChange_eq clock head found signature]
  simp only [Except.ok.injEq, ignoreUnless_andThen, rejectUnless_andThen]
  repeat' split
  all_goals simp_all [seenKeys_contains_eq_false]

/-- Once its inputs are computed, a change of credentials is valid exactly when all checks pass.

The check compares the last 31 bytes of the credentials with the hash of the key.

The Capella networking specification sets it, §New `bls_to_execution_change`. -/
theorem validateBlsToExecutionChange_eq_accept
    -- The clock gives `early`: whether the Capella fork epoch is in the future.
    (clock : store.isFutureEpoch config config.CAPELLA_FORK_EPOCH currentTimeMs = .ok early)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The validator index of the change names `validator` in `state`.
    (found : state.validators.data[signed.message.validatorIndex.toNat]? = some validator)
    -- The check of the change signature against the BLS key of the change gives `valid`.
    (signature : isValidBlsToExecutionChangeSignature config checks state signed = .ok valid) :
    -- The change is accepted exactly when all the facts below hold.
    validateBlsToExecutionChange config checks seen store signed currentTimeMs = .ok accept ↔
      -- No valid change for its validator was seen yet.
      signed.message.validatorIndex ∉ seen.blsToExecutionChangeIndices ∧
        -- The Capella fork epoch is not in the future.
        early = false ∧
        -- The withdrawal credentials of the validator have the BLS prefix.
        blsCredentialsPrefixed validator.withdrawalCredentials = true ∧
        -- Their last 31 bytes are those of the SHA-256 hash of the BLS key of the change.
        blsCredentialsMatch validator.withdrawalCredentials signed.message.fromBlsPubkey =
          true ∧
        -- The signature is valid.
        valid = true := by
  rw [validateBlsToExecutionChange_eq clock head found signature]
  simp only [Except.ok.injEq, ignoreUnless_andThen, rejectUnless_andThen]
  repeat' split
  all_goals simp_all [seenKeys_contains_eq_false]

end BlsToExecutionChange

end EthLib.Consensus
