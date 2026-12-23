module

public import EthLib.Consensus.Proofs.Transition.AttesterSlashingAccepted
public import EthLib.Consensus.Proofs.Transition.Requests

/-!
# Proofs: starting an exit does not shield a validator from slashing

From Electra, starting an exit keeps the validator inside its slashable window.

This covers voluntary exits, consolidation requests and full withdrawal requests.

An unslashed exiting validator remains slashable by attester and proposer slashings.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- Inside its slashable window, a validator is slashable exactly when it is unslashed. -/
theorem isSlashableValidator_iff_of_window {mid : BeaconState preset fork}
    {validator : Validator}
    -- The validator is already activated at the current epoch.
    (activated : validator.activationEpoch ≤ getCurrentEpoch mid)
    -- The current epoch is before the validator withdrawable epoch.
    (early : getCurrentEpoch mid < validator.withdrawableEpoch) :
    -- The validator is slashable iff its slashed flag is false.
    isSlashableValidator validator (getCurrentEpoch mid) = true ↔ validator.slashed = false := by
  simp only [isSlashableValidator, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · intro h
    exact h.1.1
  · intro unslashed
    exact ⟨⟨unslashed, activated⟩, early⟩

/-- Inside its slashable window, an unslashed validator is slashed by any attester slashing. -/
theorem processAttesterSlashing_slashed_of_window {mid after : BeaconState preset fork}
    {index : ValidatorIndex} {validator : Validator} {slashing : AttesterSlashing preset fork}
    -- The validator is stored at `index`.
    (found : getValidator mid index = .ok validator)
    -- The validator is already activated at the current epoch.
    (activated : validator.activationEpoch ≤ getCurrentEpoch mid)
    -- The current epoch is before the validator withdrawable epoch.
    (early : getCurrentEpoch mid < validator.withdrawableEpoch)
    -- The validator is not yet slashed.
    (unslashed : validator.slashed = false)
    -- The attester slashing names `index`.
    (member : index ∈ slashingIndices slashing)
    -- Processing the attester slashing succeeds.
    (ok : processAttesterSlashing config checks mid slashing = .ok after) :
    -- The validator is marked slashed in `after`.
    slashedFlag after index = .ok true :=
  processAttesterSlashing_slashed_of_slashable ok member found
    ((isSlashableValidator_iff_of_window activated early).mpr unslashed)

/-- Inside its slashable window, a valid proposer slashing reduces to slashing the validator. -/
theorem processProposerSlashing_eq_slashValidator_of_window {mid : BeaconState preset fork}
    {index : ValidatorIndex} {validator : Validator} {slashing : ProposerSlashing}
    -- The validator is stored at `index`.
    (found : getValidator mid index = .ok validator)
    -- The validator is already activated at the current epoch.
    (activated : validator.activationEpoch ≤ getCurrentEpoch mid)
    -- The current epoch is before the validator withdrawable epoch.
    (early : getCurrentEpoch mid < validator.withdrawableEpoch)
    -- The validator is not yet slashed.
    (unslashed : validator.slashed = false)
    -- The first header names `index` as proposer.
    (named : slashing.signedHeader1.message.proposerIndex = index)
    -- Both headers have the same slot.
    (sameSlot : slashing.signedHeader1.message.slot = slashing.signedHeader2.message.slot)
    -- Both headers name the same proposer.
    (sameProposer :
      slashing.signedHeader1.message.proposerIndex = slashing.signedHeader2.message.proposerIndex)
    -- The two header messages differ.
    (distinct : slashing.signedHeader1.message ≠ slashing.signedHeader2.message)
    -- The first header signature checks.
    (sig1 :
      checkHeaderSignature config checks mid validator.pubkey slashing.signedHeader1 = .ok ())
    -- The second header signature checks.
    (sig2 :
      checkHeaderSignature config checks mid validator.pubkey slashing.signedHeader2 = .ok ()) :
    -- Processing the proposer slashing reduces to slashing `index`.
    processProposerSlashing config checks mid slashing =
      liftAccessor (slashValidator config mid index) := by
  have proposer2 : slashing.signedHeader2.message.proposerIndex = index :=
    sameProposer.symm.trans named
  have slashable := (isSlashableValidator_iff_of_window activated early).mpr unslashed
  simp [processProposerSlashing, ensure, liftAccessor, Except.mapError, bind, Except.bind,
    named, proposer2, sameSlot, distinct, found, slashable, sig1, sig2]

/-- From Electra, initiating an exit leaves an active unexited validator in its slashable window. -/
theorem initiateValidatorExit_slashableWindow {state mid : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    {index : ValidatorIndex} {validator : Validator}
    -- The validator is stored at `index` in `state`.
    (found : getValidator state index = .ok validator)
    -- The validator is active at the current epoch.
    (active : isActiveValidator validator (getCurrentEpoch state) = true)
    -- The validator has not yet started to exit.
    (stays : validator.exitEpoch = FAR_FUTURE_EPOCH)
    -- Initiating the exit succeeds.
    (ok : initiateValidatorExit config state index = .ok mid) :
    -- In `mid`, the validator sits inside its slashable window and is slashable iff unslashed.
    ∃ exited, getValidator mid index = .ok exited ∧
      exited.activationEpoch ≤ getCurrentEpoch mid ∧
      getCurrentEpoch mid < exited.withdrawableEpoch ∧
      (isSlashableValidator exited (getCurrentEpoch mid) = true ↔ exited.slashed = false) := by
  obtain ⟨other, foundOther, branch⟩ := initiateValidatorExit_ok ok
  rw [found] at foundOther
  obtain rfl : validator = other := Except.ok.inj foundOther
  cases branch with
  | inl left => exact absurd stays left.1
  | inr right =>
    obtain ⟨-, queued, exitEpoch, withdrawableEpoch, queue, summed, set⟩ := right
    have foundMid : getValidator mid index =
        .ok { validator with exitEpoch, withdrawableEpoch } :=
      getValidator_setValidator_self set
    have slotMid : mid.slot = state.slot := by
      obtain ⟨_, rfl⟩ := setValidator_ok set
      have queuedSlot : queued.slot = state.slot := by
        have queue' : computeExitEpochAndUpdateChurn config state electra
            validator.effectiveBalance = .ok (queued, exitEpoch) := by
          simpa only [exitEpochAndUpdateChurnAtFork, electra, ↓reduceDIte] using queue
        obtain ⟨run, runEq⟩ := computeExitEpochAndUpdateChurn_steps queue'
        have eqQueued : queued = run.result.1 := congrArg Prod.fst runEq
        rw [eqQueued]
      simp [BeaconState.putValidator, queuedSlot]
    have epochMid : getCurrentEpoch mid = getCurrentEpoch state := by
      simp [getCurrentEpoch, slotMid]
    have activated : validator.activationEpoch ≤ getCurrentEpoch state := by
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
      exact active.1
    have exitLate : (getCurrentEpoch state).toNat < exitEpoch.toNat := by
      have queue' : computeExitEpochAndUpdateChurn config state electra
          validator.effectiveBalance = .ok (queued, exitEpoch) := by
        simpa only [exitEpochAndUpdateChurnAtFork, electra, ↓reduceDIte] using queue
      have first := (computeExitEpochAndUpdateChurn_first queue').1
      omega
    have withdrawableLate : (getCurrentEpoch mid).toNat < withdrawableEpoch.toNat := by
      have sum := (Base.Uint64.addChecked_ok_iff.mp summed).2
      rw [epochMid]
      omega
    have early : getCurrentEpoch mid <
        ({ validator with exitEpoch, withdrawableEpoch } : Validator).withdrawableEpoch :=
      UInt64.lt_iff_toNat_lt.mpr withdrawableLate
    have activatedMid : ({ validator with exitEpoch, withdrawableEpoch } :
        Validator).activationEpoch ≤ getCurrentEpoch mid := by
      rw [epochMid]
      exact activated
    exact ⟨_, foundMid, activatedMid, early,
      isSlashableValidator_iff_of_window activatedMid early⟩

/-- From Electra, a voluntary exit leaves the exiting validator inside its slashable window. -/
theorem processVoluntaryExit_slashableWindow {state mid : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    {signed : SignedVoluntaryExit}
    -- Processing the voluntary exit succeeds.
    (ok : processVoluntaryExit config checks state signed = .ok mid) :
    -- In `mid`, the exiting validator is in its slashable window and slashable iff unslashed.
    ∃ exited, getValidator mid signed.message.validatorIndex = .ok exited ∧
      exited.activationEpoch ≤ getCurrentEpoch mid ∧
      getCurrentEpoch mid < exited.withdrawableEpoch ∧
      (isSlashableValidator exited (getCurrentEpoch mid) = true ↔ exited.slashed = false) := by
  obtain ⟨_, found, active, stays, -⟩ := processVoluntaryExit_checks ok
  exact initiateValidatorExit_slashableWindow electra found active stays
    (processVoluntaryExit_initiates ok)

/-- From Electra, queueing a consolidation leaves its source validator in its slashable window. -/
theorem queueConsolidation_slashableWindow {state mid : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    {request : ConsolidationRequest} {sourceIndex : ValidatorIndex} {source : Validator}
    {targetIndex : ValidatorIndex} {target : Validator}
    -- The consolidation request passes all acceptance checks.
    (accepted : ConsolidationAccepted config state electra request sourceIndex source
      targetIndex target)
    -- Queueing the consolidation succeeds.
    (queued : queueConsolidation config state electra sourceIndex source targetIndex = .ok mid) :
    -- In `mid`, the source validator is in its slashable window and slashable iff unslashed.
    ∃ exited, getValidator mid sourceIndex = .ok exited ∧
      exited.activationEpoch ≤ getCurrentEpoch mid ∧
      getCurrentEpoch mid < exited.withdrawableEpoch ∧
      (isSlashableValidator exited (getCurrentEpoch mid) = true ↔ exited.slashed = false) := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
  obtain ⟨inside, writtenEq⟩ := setValidator_ok run.writtenOk
  have found : getValidator run.result sourceIndex =
      .ok ({ source with exitEpoch := run.churn.epoch, withdrawableEpoch := run.withdrawal } :
        Validator) := by
    simp only [ConsolidationRun.result, writtenEq]
    exact getValidator_putValidator_self inside _
  have epochResult : getCurrentEpoch run.result = getCurrentEpoch state := by
    simp [getCurrentEpoch, writtenEq, BeaconState.putValidator]
  have activated : source.activationEpoch ≤ getCurrentEpoch state := by
    have active := accepted.sourceActive
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
    exact active.1
  have exitLate : (getCurrentEpoch state).toNat < run.churn.epoch.toNat := by
    have first := (computeConsolidationEpochAndUpdateChurn_first run.churned).1
    omega
  have withdrawableLate : (getCurrentEpoch run.result).toNat < run.withdrawal.toNat := by
    have sum := (Base.Uint64.addChecked_ok_iff.mp run.withdrawalOk).2
    rw [epochResult]
    omega
  have early : getCurrentEpoch run.result <
      ({ source with exitEpoch := run.churn.epoch, withdrawableEpoch := run.withdrawal } :
        Validator).withdrawableEpoch :=
    UInt64.lt_iff_toNat_lt.mpr withdrawableLate
  have activatedMid :
      ({ source with exitEpoch := run.churn.epoch, withdrawableEpoch := run.withdrawal } :
        Validator).activationEpoch ≤ getCurrentEpoch run.result := by
    rw [epochResult]
    exact activated
  exact ⟨_, found, activatedMid, early, isSlashableValidator_iff_of_window activatedMid early⟩

/-- From Electra, an accepted full withdrawal exit leaves its validator in its slashable window. -/
theorem withdrawalExit_slashableWindow {state mid : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    {request : WithdrawalRequest} {index : ValidatorIndex} {validator : Validator}
    -- The withdrawal request passes all acceptance checks.
    (accepted : WithdrawalAccepted config state request index validator)
    -- Initiating the full withdrawal exit succeeds.
    (ok : initiateValidatorExit config state index = .ok mid) :
    -- In `mid`, the exiting validator is in its slashable window and slashable iff unslashed.
    ∃ exited, getValidator mid index = .ok exited ∧
      exited.activationEpoch ≤ getCurrentEpoch mid ∧
      getCurrentEpoch mid < exited.withdrawableEpoch ∧
      (isSlashableValidator exited (getCurrentEpoch mid) = true ↔ exited.slashed = false) := by
  have found : getValidator state index = .ok validator :=
    getValidator_eq_ok_iff.mpr accepted.found
  have allowed := canRequestWithdrawal_eq_ok_true_iff.mp accepted.allowed
  exact initiateValidatorExit_slashableWindow electra found allowed.1 allowed.2.1 ok

end EthLib.Consensus
