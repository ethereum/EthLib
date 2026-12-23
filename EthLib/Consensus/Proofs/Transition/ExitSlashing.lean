module

public import EthLib.Consensus.Proofs.Transition.Committees
public import EthLib.Consensus.Proofs.Transition.Requests

/-!
# Proofs: starting an exit does not shield a validator from slashing

An exit sets the exit epoch after the current epoch, and the withdrawable epoch a delay after it.

An activated, unslashed exiting validator stays slashable until then, past its exit epoch.

This holds for a voluntary exit and, from Electra, for the source of a consolidation.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- An activated validator is slashable iff unslashed until its withdrawable epoch. -/
private theorem isSlashableValidator_of_window {validator : Validator} {epoch : Epoch}
    (activated : validator.activationEpoch ≤ epoch) (early : epoch < validator.withdrawableEpoch) :
    isSlashableValidator validator epoch = !validator.slashed := by
  simp [isSlashableValidator, activated, early]

/-- An activated validator that exits stays slashable, if unslashed, until it may withdraw. -/
theorem initiateValidatorExit_slashable {index : ValidatorIndex} {validator : Validator}
    -- The registry holds `validator` at the index.
    (found : getValidator state index = .ok validator)
    -- It is activated by the current epoch.
    (activated : validator.activationEpoch ≤ getCurrentEpoch state)
    -- It has not started to exit.
    (notExiting : validator.exitEpoch = FAR_FUTURE_EPOCH)
    -- The exit of the validator takes `state` to `after`.
    (computed : initiateValidatorExit config state index = .ok after) :
    -- The registry of `after` holds a validator `exited` at the index.
    ∃ exited, getValidator after index = .ok exited ∧
      -- Its exit epoch is after the current epoch.
      getCurrentEpoch state < exited.exitEpoch ∧
      -- From this epoch to its exit epoch plus the delay, it is slashable iff it was unslashed.
      ∀ epoch, getCurrentEpoch state ≤ epoch →
        epoch.toNat < exited.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
        isSlashableValidator exited epoch = !validator.slashed := by
  obtain ⟨read, readOk, ⟨started, -⟩ | ⟨-, queued, exitEpoch, withdrawableEpoch, queue, summed,
    set⟩⟩ := initiateValidatorExit_ok computed
  · rw [found] at readOk
    cases readOk
    exact absurd notExiting started
  · rw [found] at readOk
    cases readOk
    -- The exit queue gives an epoch after the current one, and the delay is added without a wrap.
    have later := exitEpochAndUpdateChurnAtFork_lt queue
    rw [getCurrentEpoch_removeValidatorPqRegistration] at later
    have sum := (Base.Uint64.addChecked_ok_iff.mp summed).2
    refine ⟨{ validator with exitEpoch, withdrawableEpoch }, getValidator_setValidator_self set,
      UInt64.lt_iff_toNat_lt.mpr (show _ < exitEpoch.toNat by omega), fun epoch reached below => ?_⟩
    dsimp only at below
    exact isSlashableValidator_of_window (UInt64.le_trans activated reached)
      (UInt64.lt_iff_toNat_lt.mpr (show _ < withdrawableEpoch.toNat by omega))

/-- A valid voluntary exit leaves its validator slashable, if unslashed, until it may withdraw. -/
theorem processVoluntaryExit_slashable {signed : SignedVoluntaryExit}
    -- The voluntary exit takes `state` to `after`.
    (computed : processVoluntaryExit config checks state signed = .ok after) :
    -- The registry of `state` holds a validator at the index of the exit.
    ∃ validator, getValidator state signed.message.validatorIndex = .ok validator ∧
    -- The registry of `after` holds a validator `exited` at that index.
    ∃ exited, getValidator after signed.message.validatorIndex = .ok exited ∧
      -- Its exit epoch is after the current epoch.
      getCurrentEpoch state < exited.exitEpoch ∧
      -- From this epoch to its exit epoch plus the delay, it is slashable iff it was unslashed.
      ∀ epoch, getCurrentEpoch state ≤ epoch →
        epoch.toNat < exited.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
        isSlashableValidator exited epoch = !validator.slashed := by
  obtain ⟨validator, found, active, notExiting, -⟩ := processVoluntaryExit_checks computed
  have activated : validator.activationEpoch ≤ getCurrentEpoch state := by
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
    exact active.1
  exact ⟨validator, found, initiateValidatorExit_slashable found activated notExiting
    (processVoluntaryExit_initiates computed)⟩

/-- From Electra, a consolidation source stays slashable, if unslashed, until it may withdraw. -/
theorem queueConsolidation_slashable {electra : .pectra ≤ fork}
    {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    -- The source is activated by the current epoch.
    (activated : source.activationEpoch ≤ getCurrentEpoch state)
    -- Queueing the consolidation takes `state` to `after`.
    (computed :
      queueConsolidation config state electra sourceIndex source targetIndex = .ok after) :
    -- The registry of `after` holds a validator `exited` at the index of the source.
    ∃ exited, getValidator after sourceIndex = .ok exited ∧
      -- Its exit epoch is after the current epoch.
      getCurrentEpoch state < exited.exitEpoch ∧
      -- From this epoch to its exit epoch plus the delay, it is slashable iff unslashed.
      ∀ epoch, getCurrentEpoch state ≤ epoch →
        epoch.toNat < exited.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
        isSlashableValidator exited epoch = !source.slashed := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps computed
  -- The consolidation churn gives an epoch after the current one, and the delay adds no wrap.
  have later := (computeConsolidationEpochAndUpdateChurn_first run.churned).1
  have sum := (Base.Uint64.addChecked_ok_iff.mp run.withdrawalOk).2
  -- The registry holds the written source record, since appending to the queue leaves it.
  have found := getValidator_setValidator_self run.writtenOk
  refine ⟨{ source with exitEpoch := run.churn.epoch, withdrawableEpoch := run.withdrawal }, found,
    UInt64.lt_iff_toNat_lt.mpr (show _ < run.churn.epoch.toNat by omega),
    fun epoch reached below => ?_⟩
  dsimp only at below
  exact isSlashableValidator_of_window (UInt64.le_trans activated reached)
    (UInt64.lt_iff_toNat_lt.mpr (show _ < run.withdrawal.toNat by omega))

/-- A proposer slashing whose checks all pass is the slashing of its proposer. -/
theorem processProposerSlashing_eq_slashValidator {slashing : ProposerSlashing fork}
    {proposer : Validator}
    -- The two headers have the same slot.
    (sameSlot : slashing.signedHeader1.message.slot = slashing.signedHeader2.message.slot)
    -- They have the same proposer.
    (sameProposer :
      slashing.signedHeader1.message.proposerIndex = slashing.signedHeader2.message.proposerIndex)
    -- They differ.
    (distinct : slashing.signedHeader1.message ≠ slashing.signedHeader2.message)
    -- The registry holds `proposer` at the index of the proposer.
    (found : getValidator state slashing.signedHeader1.message.proposerIndex = .ok proposer)
    -- The proposer is slashable in the current epoch.
    (slashable : isSlashableValidator proposer (getCurrentEpoch state) = true)
    -- The proposer signed the first header.
    (firstSigned :
      checkHeaderSignature config checks state proposer.pubkey proposer.xmssPubkey
        slashing.signedHeader1 = .ok ())
    -- The proposer signed the second header.
    (secondSigned :
      checkHeaderSignature config checks state proposer.pubkey proposer.xmssPubkey
        slashing.signedHeader2 = .ok ()) :
    -- The proposer slashing gives the same result as slashing the proposer.
    processProposerSlashing config checks state slashing =
      liftAccessor (slashValidator config state slashing.signedHeader1.message.proposerIndex) := by
  simp [processProposerSlashing, ensure, liftAccessor, Except.mapError, bind, Except.bind,
    sameSlot, ← sameProposer, distinct, found, slashable, firstSigned, secondSigned]

end EthLib.Consensus
