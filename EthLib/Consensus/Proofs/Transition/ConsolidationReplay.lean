module

public import EthLib.Consensus.Proofs.Transition.EffectiveKept
public import EthLib.Consensus.Proofs.Transition.Invariants

/-!
# Proofs: a consolidation request read twice

The consolidation requests of a block come from the request contract of EIP-7251.

That contract takes the same request twice, so one block can hold two copies of it.

From Electra, a copy right after the first leaves the state as the first copy left it.

A switch to compounding credentials leaves credentials that fail the switch check.

A queued consolidation gives its source an exit epoch, which fails the checks of a request.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config}
  {state after : BeaconState preset fork}

/-- The first position with a key depends only on the keys of the registry. -/
theorem findValidatorByPubkey_map_val_of_validatorKeys {post : Base.Fork}
    {other : BeaconState preset post}
    -- The two registries hold the same keys, in the same order.
    (keys : validatorKeys other = validatorKeys state)
    (key : Cryptography.Bls.BLSPubkey) :
    -- The search for the key stops at the same position in both.
    (findValidatorByPubkey other key).map (·.val) =
      (findValidatorByPubkey state key).map (·.val) := by
  -- Both searches are a search for the key in the list of keys.
  have search : ∀ {f : Base.Fork} (s : BeaconState preset f),
      (findValidatorByPubkey s key).map (·.val) = (validatorKeys s).findIdx? (· == key) := by
    intro f s
    rw [findValidatorByPubkey, ← Array.findIdx?_eq_map_findFinIdx?_val, validatorKeys,
      List.findIdx?_map]
    cases s.validators.data
    simp [Function.comp_def]
  rw [search, search, keys]

/-- From Electra, a consolidation request on the state that it returned returns that state.

So a copy that directly follows the request changes nothing, when the delay is positive. -/
theorem processConsolidationRequest_replay_noop {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    -- The withdrawability delay is positive, so a queued source exits before `FAR_FUTURE_EPOCH`.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The request takes `state` to `after`.
    (computed : processConsolidationRequest config state electra request = .ok after) :
    -- The same request at `after` returns `after`.
    processConsolidationRequest config after electra request = .ok after := by
  -- The request keeps the keys, so the second copy finds the validators that the first found.
  have keys : validatorKeys after = validatorKeys state :=
    validatorKeys_eq_of_prefix_size (frame_processConsolidationRequest computed).pubkeysPrefix
      (sameSizes_processConsolidationRequest computed).1
  have find := findValidatorByPubkey_map_val_of_validatorKeys keys
  -- The request keeps the slot, the activity and the effective balances, so the total too.
  have step := activeStep_processConsolidationRequest computed
  have epoch : getCurrentEpoch after = getCurrentEpoch state := by
    simp only [getCurrentEpoch, step.1]
  have total : getTotalActiveBalance after = getTotalActiveBalance state :=
    DirectSafety.total_active_congr (step.2.mono (getCurrentEpoch_le_activityFixedEpoch state))
      epoch (effectiveKept_consolidationRequest computed)
  have churn :
      getConsolidationChurnLimit config after = getConsolidationChurnLimit config state := by
    simp only [getConsolidationChurnLimit, getActivationExitChurnLimit, getBalanceChurnLimit, total]
  rcases consolidationRequest_cases computed with rfl | ⟨index, validator, accepted, switched⟩ |
    ⟨sourceIndex, source, targetIndex, target, accepted, queued⟩
  · exact computed
  · -- The switched validator has compounding credentials, which fail the switch check.
    obtain ⟨-, record, recordOk, compounding⟩ :=
      switchToCompoundingValidator_compounding switched
    obtain ⟨position, found, value⟩ :=
      Option.map_eq_some_iff.mp ((find request.sourcePubkey).trans accepted.first)
    have checked : ofNatChecked position.val = .ok index :=
      ofNatChecked_ok_iff.mpr ⟨value ▸ index.toNat_lt, value.symm⟩
    have recordIs : after.validators.data[position] = record := by
      have read := getValidator_eq_ok_iff.mp recordOk
      rw [← value] at read
      simpa using read
    have notEth1 : hasEth1WithdrawalCredential record = false := by
      simp only [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential,
        beq_iff_eq] at compounding
      simp [hasEth1WithdrawalCredential, compounding, COMPOUNDING_WITHDRAWAL_PREFIX,
        ETH1_ADDRESS_WITHDRAWAL_PREFIX]
    rw [accepted.same] at found
    simp [processConsolidationRequest, accepted.same, found, checked, recordIs,
      isValidSwitchToCompoundingRequest, notEth1, bind, Except.bind, liftAccessor, liftArith,
      Except.mapError, pure, Except.pure]
  · -- The queued source has an exit epoch, which fails the check of the exit epochs.
    obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    have notFar : run.churn.epoch ≠ FAR_FUTURE_EPOCH := by
      have added := (addChecked_ok_iff.mp run.withdrawalOk).1
      intro far
      rw [far] at added
      simp only [FAR_FUTURE_EPOCH, UInt64.toNat_ofNat'] at added
      omega
    obtain ⟨sourcePosition, sourceFound, sourceValue⟩ :=
      Option.map_eq_some_iff.mp ((find request.sourcePubkey).trans accepted.sourceFirst)
    obtain ⟨targetPosition, targetFound, targetValue⟩ :=
      Option.map_eq_some_iff.mp ((find request.targetPubkey).trans accepted.targetFirst)
    have sourceChecked : ofNatChecked sourcePosition.val = .ok sourceIndex :=
      ofNatChecked_ok_iff.mpr ⟨sourceValue ▸ sourceIndex.toNat_lt, sourceValue.symm⟩
    have targetChecked : ofNatChecked targetPosition.val = .ok targetIndex :=
      ofNatChecked_ok_iff.mpr ⟨targetValue ▸ targetIndex.toNat_lt, targetValue.symm⟩
    have sourceIs : run.result.validators.data[sourcePosition] =
        { source with exitEpoch := run.churn.epoch, withdrawableEpoch := run.withdrawal } := by
      have read := getValidator_eq_ok_iff.mp (getValidator_setValidator_self run.writtenOk)
      rw [← sourceValue] at read
      simpa using read
    obtain ⟨limit, limitOk, -⟩ := accepted.churn
    unfold processConsolidationRequest
    simp only [accepted.different, beq_iff_eq, ↓reduceIte, bind, Except.bind, pure, Except.pure,
      liftAccessor, liftArith, Except.mapError, churn, limitOk, sourceFound, targetFound,
      sourceChecked, targetChecked, sourceIs, notFar, Bool.and_eq_true]
    repeat' split
    all_goals simp_all
