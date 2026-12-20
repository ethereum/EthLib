module

public import EthLib.Consensus.Proofs.Transition.ConsolidationReplay

/-!
# Proofs: a full-exit withdrawal request read twice

The withdrawal requests of a block come from the request contract of EIP-7002.

That contract takes the same request twice, so one block can hold two copies of it.

From Electra, a copy of a full exit right after the first leaves the state as the first copy left it.

An accepted full exit gives the validator an exit epoch, which fails the checks of a request.

A partial withdrawal has no such property: each copy queues one more pending withdrawal.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config}
  {state after : BeaconState preset fork}

/-- From Electra, a full-exit withdrawal request on the state that it returned returns that state.

So a copy that directly follows the request changes nothing, when the delay is positive. -/
theorem processWithdrawalRequest_replay_noop_of_fullExit {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    -- The request asks for a full exit.
    (fullExit : request.amount = FULL_EXIT_REQUEST_AMOUNT)
    -- The withdrawability delay is positive, so an exiting validator exits before `FAR_FUTURE_EPOCH`.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The request takes `state` to `after`.
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    -- The same request at `after` returns `after`.
    processWithdrawalRequest config after electra request = .ok after := by
  rcases withdrawalRequest_cases_owed computed with
    rfl | ⟨index, validator, accepted, exited⟩ | ⟨_, _, _, partialAmount, -⟩
  · exact computed
  -- A full exit never runs a partial withdrawal.
  rotate_left
  · exact absurd fullExit partialAmount
  -- The exit keeps the keys, so the second copy finds the validator that the first found.
  have keys : validatorKeys after = validatorKeys state :=
    validatorKeys_eq_of_prefix_size (frame_processWithdrawalRequest computed).pubkeysPrefix
      (sameSizes_processWithdrawalRequest computed).1
  obtain ⟨position, found, value⟩ := Option.map_eq_some_iff.mp
    ((findValidatorByPubkey_map_val_of_validatorKeys keys request.validatorPubkey).trans
      accepted.first)
  have checked : ofNatChecked position.val = .ok index :=
    ofNatChecked_ok_iff.mpr ⟨value ▸ index.toNat_lt, value.symm⟩
  obtain ⟨read, readOk, ⟨started, -⟩ |
      ⟨-, queued, exitEpoch, withdrawableEpoch, queue, summed, set⟩⟩ :=
    initiateValidatorExit_ok exited
  · -- An accepted validator has not started to exit.
    rw [getValidator_eq_ok_iff.mpr accepted.found] at readOk
    cases readOk
    exact absurd (canRequestWithdrawal_eq_ok_true_iff.mp accepted.allowed).2.1 started
  -- The exited validator has an exit epoch, which fails the check of a request.
  rw [getValidator_eq_ok_iff.mpr accepted.found] at readOk
  cases readOk
  have notFar : exitEpoch ≠ FAR_FUTURE_EPOCH := by
    have added := (addChecked_ok_iff.mp summed).1
    intro far
    rw [far] at added
    simp only [FAR_FUTURE_EPOCH, UInt64.toNat_ofNat'] at added
    omega
  have recordIs : after.validators.data[position] =
      { validator with exitEpoch, withdrawableEpoch } := by
    have read := getValidator_eq_ok_iff.mp (getValidator_setValidator_self set)
    rw [← value] at read
    simpa using read
  unfold processWithdrawalRequest
  simp [fullExit, found, checked, recordIs, accepted.address, canRequestWithdrawal, notFar, bind,
    Except.bind, liftAccessor, liftArith, Except.mapError, pure, Except.pure]

end EthLib.Consensus
