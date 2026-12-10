module

public import EthLib.Consensus.Transition.ParentPayload
import EthLib.Base.Proofs.Uint64
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Transition.PqRegistrations
import EthLib.Consensus.Proofs.Transition.Requests

/-!
# Proofs: a consolidation removes the PQ registration of its source

At Heze, queueing a consolidation writes the exit of its source and removes its PQ registration.

The exit has started when the withdrawability delay is nonzero, as in mainnet and minimal.

A PQ registration request ignores a validator whose exit has started.

So PQ registration requests run directly on the state that follows cannot register the source.

The other requests of a payload, which run in between, are not covered here.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config}
  {state after : BeaconState preset fork} {electra : .pectra ≤ fork} {sourceIndex : ValidatorIndex}
  {source : Validator} {targetIndex : ValidatorIndex}

/-- Queueing a consolidation removes the first PQ registration of its source.

The last registration takes its place. -/
theorem queueConsolidation_validatorPqRegistrations
    (computed :
      queueConsolidation config state electra sourceIndex source targetIndex = .ok after) :
    after.validatorPqRegistrations =
      (fun heze => ⟨swapRemoveFirst (state.validatorPqRegistrations heze).data
        (·.validatorIndex == sourceIndex)⟩) := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps computed
  obtain ⟨_, hwritten⟩ := setValidator_ok run.writtenOk
  rw [ConsolidationRun.result, removeValidatorPqRegistration, hwritten]
  rfl

/-- Queueing a consolidation writes the exit of its source.

Its withdrawable epoch is exactly the withdrawability delay after its exit epoch. -/
theorem queueConsolidation_source
    (computed :
      queueConsolidation config state electra sourceIndex source targetIndex = .ok after) :
    ∃ exitEpoch withdrawableEpoch : Epoch,
      withdrawableEpoch.toNat =
          exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ∧
        after.validators.data[sourceIndex.toNat]? =
          some { source with exitEpoch := exitEpoch, withdrawableEpoch := withdrawableEpoch } := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps computed
  have found := getValidator_eq_ok_iff.mp (getValidator_setValidator_self run.writtenOk)
  refine ⟨run.churn.epoch, run.withdrawal, (addChecked_ok_iff.mp run.withdrawalOk).2, ?_⟩
  simpa [ConsolidationRun.result, validators_removeValidatorPqRegistration] using found

/-- With a nonzero withdrawability delay, queueing a consolidation starts the exit of its source. -/
theorem queueConsolidation_source_exiting
    (delay : config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY ≠ 0)
    (computed :
      queueConsolidation config state electra sourceIndex source targetIndex = .ok after) :
    ∃ validator, after.validators.data[sourceIndex.toNat]? = some validator ∧
      validator.exitEpoch ≠ FAR_FUTURE_EPOCH := by
  obtain ⟨exitEpoch, withdrawableEpoch, withdrawable, found⟩ := queueConsolidation_source computed
  refine ⟨_, found, fun far => ?_⟩
  have far : exitEpoch = FAR_FUTURE_EPOCH := far
  have positive : config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≠ 0 := fun zero =>
    delay (UInt64.toNat_inj.mp (by simpa using zero))
  have largest : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := by
    unfold FAR_FUTURE_EPOCH
    rw [UInt64.toNat_ofNat']
  -- The withdrawable epoch fits in 64 bits, so the exit epoch is below the largest epoch.
  have fits := withdrawableEpoch.toNat_lt
  rw [far, largest] at withdrawable
  omega

/-- The PQ registration requests of a payload keep an exiting validator unregistered. -/
theorem processParentPqRegistrations_unregistered {heze : .hegota ≤ fork ∧ fork < .pq}
    {requests : ExecutionRequests preset fork} {final : BeaconState preset fork}
    {index : ValidatorIndex} {validator : Validator}
    (found : state.validators.data[index.toNat]? = some validator)
    (exiting : validator.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (unregistered : ∀ r ∈ (state.validatorPqRegistrations heze).data, r.validatorIndex ≠ index)
    (computed : processParentPqRegistrations state requests = .ok final) :
    ∀ r ∈ (final.validatorPqRegistrations heze).data, r.validatorIndex ≠ index := by
  intro r member same
  rcases (processParentPqRegistrations_provenance (heze := heze) computed).1 r member with
    old | ⟨_, -, -, -, _, at_, open_, -, -⟩
  · exact unregistered r old same
  -- A new registration is for a validator that has not started to exit.
  · rw [same, found] at at_
    cases at_
    exact exiting open_

/-- Queueing a consolidation leaves no PQ registration of its source.

The registrations before have distinct owners, so the source has at most one. -/
theorem queueConsolidation_unregistered {heze : .hegota ≤ fork ∧ fork < .pq}
    (owners : ((state.validatorPqRegistrations heze).data.toList.map (·.validatorIndex)).Nodup)
    (computed :
      queueConsolidation config state electra sourceIndex source targetIndex = .ok after) :
    ∀ r ∈ (after.validatorPqRegistrations heze).data, r.validatorIndex ≠ sourceIndex := by
  intro r member
  rw [queueConsolidation_validatorPqRegistrations computed] at member
  exact ne_of_mem_swapRemoveFirst owners member

/-- With a nonzero withdrawability delay, a queued consolidation blocks a new registration.

PQ registration requests run directly on the state that follows skip its source.

The registrations before have distinct owners. -/
theorem queueConsolidation_suppresses_pqRegistration {heze : .hegota ≤ fork ∧ fork < .pq}
    {requests : ExecutionRequests preset fork} {final : BeaconState preset fork}
    (delay : config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY ≠ 0)
    (owners : ((state.validatorPqRegistrations heze).data.toList.map (·.validatorIndex)).Nodup)
    (computed :
      queueConsolidation config state electra sourceIndex source targetIndex = .ok after)
    (registered : processParentPqRegistrations after requests = .ok final) :
    ∀ r ∈ (final.validatorPqRegistrations heze).data, r.validatorIndex ≠ sourceIndex := by
  obtain ⟨validator, found, exiting⟩ := queueConsolidation_source_exiting delay computed
  exact processParentPqRegistrations_unregistered found exiting
    (queueConsolidation_unregistered owners computed) registered

end EthLib.Consensus
