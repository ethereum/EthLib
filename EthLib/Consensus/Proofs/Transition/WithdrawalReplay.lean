module

public import EthLib.Consensus.Proofs.Transition.ConsolidationReplay

/-!
# Proofs: a withdrawal request read twice

The withdrawal requests of a block come from the request contract of EIP-7002.

That contract takes the same request twice, so one block can hold two copies of it.

From Electra, a request whose key first names an exiting validator leaves the state as it is.

So a second full exit right after the first changes nothing, with a positive withdrawability delay.

A partial withdrawal can differ: while excess balance remains, a second copy can queue one more.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config}
  {state after : BeaconState preset fork}

/-- From Electra, a withdrawal request for a validator whose exit has started returns the state.

This holds for any amount and any source address. -/
theorem processWithdrawalRequest_noop_of_exiting {electra : .pectra ≤ fork}
    {request : WithdrawalRequest} {index : ValidatorIndex} {validator : Validator}
    -- The first validator with the key of the request is at `index`.
    (first : (findValidatorByPubkey state request.validatorPubkey).map (·.val) = some index.toNat)
    -- The registry holds `validator` there.
    (found : state.validators.data[index.toNat]? = some validator)
    -- Its exit has started: its exit epoch is not `FAR_FUTURE_EPOCH`.
    (exiting : validator.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    -- The request returns the state.
    processWithdrawalRequest config state electra request = .ok state := by
  obtain ⟨position, located, value⟩ := Option.map_eq_some_iff.mp first
  have checked : ofNatChecked position.val = .ok index :=
    ofNatChecked_ok_iff.mpr ⟨value ▸ index.toNat_lt, value.symm⟩
  have record : state.validators.data[position] = validator := by
    rw [← value] at found
    simpa using found
  unfold processWithdrawalRequest
  simp [located, checked, record, canRequestWithdrawal, exiting, bind, Except.bind, liftAccessor,
    liftArith, Except.mapError, pure, Except.pure]

/-- From Electra, a full-exit withdrawal request on the state that it returned returns that state.

So a copy that directly follows it changes nothing, when the withdrawability delay is positive. -/
theorem processWithdrawalRequest_replay_noop_of_fullExit {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    -- The request asks for a full exit.
    (fullExit : request.amount = FULL_EXIT_REQUEST_AMOUNT)
    -- The withdrawability delay is positive, so the new exit epoch is below `FAR_FUTURE_EPOCH`.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The request takes `state` to `after`.
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    -- The same request at `after` returns `after`.
    processWithdrawalRequest config after electra request = .ok after := by
  -- A request that changed nothing changes nothing again.
  rcases withdrawalRequest_cases_owed computed with
    rfl | ⟨index, validator, -, accepted, exited⟩ | ⟨_, _, _, partialAmount, -⟩
  · exact computed
  -- A full exit never runs a partial withdrawal.
  rotate_left
  · exact absurd fullExit partialAmount
  -- The exit keeps the keys, so the second copy finds the validator that the first found.
  have keys : validatorKeys after = validatorKeys state :=
    validatorKeys_eq_of_prefix_size (frame_processWithdrawalRequest computed).pubkeysPrefix
      (sameSizes_processWithdrawalRequest computed).1
  have first := (findValidatorByPubkey_map_val_of_validatorKeys keys request.validatorPubkey).trans
    accepted.first
  obtain ⟨read, readOk, ⟨started, -⟩ |
      ⟨-, queued, exitEpoch, withdrawableEpoch, queue, summed, set⟩⟩ :=
    initiateValidatorExit_ok exited
  · -- An accepted validator has not started to exit.
    rw [getValidator_eq_ok_iff.mpr accepted.found] at readOk
    cases readOk
    exact absurd (canRequestWithdrawal_eq_ok_true_iff.mp accepted.allowed).2.1 started
  -- The exit gives the validator an exit epoch, below `FAR_FUTURE_EPOCH` by the delay.
  rw [getValidator_eq_ok_iff.mpr accepted.found] at readOk
  cases readOk
  have notFar : exitEpoch ≠ FAR_FUTURE_EPOCH := by
    have added := (addChecked_ok_iff.mp summed).1
    intro far
    rw [far] at added
    simp only [FAR_FUTURE_EPOCH, UInt64.toNat_ofNat'] at added
    omega
  exact processWithdrawalRequest_noop_of_exiting first
    (getValidator_eq_ok_iff.mp (getValidator_setValidator_self set)) notFar

end EthLib.Consensus
