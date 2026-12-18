module

public import EthLib.Consensus.Proofs.Transition.ValidatorStep

import EthLib.Consensus.Proofs.Churn
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.SlashedFlags
import EthLib.Consensus.Proofs.Transition.Withdrawals

/-!
# Slashed validators keep an assigned exit

A slashing assigns an exit epoch, so every slashed validator has one.

Each step keeps it, and a slashed validator stays slashed.

Its withdrawable epoch never decreases.

A slashed validator with an assigned exit keeps its withdrawable epoch.

A newly slashed validator withdraws at least a slashings vector after the slashing.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Internal

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Every slashed validator of the state has an assigned exit epoch. -/
def SlashedExitAssigned {f : Fork} (s : BeaconState preset f) : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v → v.slashed = true →
    v.exitEpoch ≠ FAR_FUTURE_EPOCH

/-- A state with the same registry has the same slashed exits. -/
theorem SlashedExitAssigned.of_validators_eq {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (same : t.validators.data = s.validators.data)
    (held : SlashedExitAssigned s) : SlashedExitAssigned t := by
  simpa only [SlashedExitAssigned, same] using held

/-- A step that keeps the caps keeps the slashed exits, when the withdrawal delay is positive. -/
theorem Internal.CapStep.slashed_exit_assigned {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (step : CapStep config s t)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (held : SlashedExitAssigned s) : SlashedExitAssigned t := by
  intro i w after flag
  by_cases inside : i < s.validators.data.size
  · have before := Array.getElem?_eq_getElem inside
    cases oldFlag : s.validators.data[i].slashed with
    | false => exact ((step.withdrawal i _ w before after).2 delay oldFlag flag).1
    | true => exact ((step.withdrawal i _ w before after).1 oldFlag
        (held i _ before oldFlag)).2.1
  · exact step.appended delay i w (by omega) after flag

/-- Proposer and attester slashings keep the exit of every slashed validator assigned. -/
theorem processSlashing_slashed_exit_assigned
    -- The states before and after.
    {f : Fork} {s t : BeaconState preset f}
    -- A proposer slashing or an attester slashing takes `s` to `t`.
    (step : (∃ sl : ProposerSlashing,
      processProposerSlashing config checks s sl = .ok t) ∨
      (∃ sl : AttesterSlashing preset f,
        processAttesterSlashing config checks s sl = .ok t))
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- Every slashed validator of `s` has an assigned exit epoch.
    (held : SlashedExitAssigned s) :
    -- Every slashed validator of `t` has an assigned exit epoch.
    SlashedExitAssigned t := by
  rcases step with ⟨sl, ok⟩ | ⟨sl, ok⟩
  · exact (CapStep.proposerSlashing ok).1.slashed_exit_assigned delay held
  · exact (CapStep.attesterSlashing ok).1.slashed_exit_assigned delay held

/-- Setting one validator keeps the slashed exits, when it keeps the slashed flag.

A validator that was slashed must keep an assigned exit. -/
theorem SlashedExitAssigned.of_setValidator {f : Fork} {s t : BeaconState preset f}
    {i : ValidatorIndex} {v w : Validator}
    (set : s.setValidator i w = .ok t) (flag : w.slashed = v.slashed)
    (kept : v.slashed = true → w.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (held : SlashedExitAssigned s) : SlashedExitAssigned t := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  intro j z read slashed
  by_cases eq : j = i.toNat
  · subst j
    have same : z = w := by
      simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] using read.symm
    subst z
    exact kept (flag ▸ slashed)
  · apply held j z ?_ slashed
    simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, eq, Ne.symm eq] using read

/-- Initiating an exit keeps the exit of every slashed validator assigned. -/
theorem initiateValidatorExit_slashed_exit_assigned {f : Fork} {s t : BeaconState preset f}
    {i : ValidatorIndex} (ok : initiateValidatorExit config s i = .ok t)
    (held : SlashedExitAssigned s) : SlashedExitAssigned t := by
  obtain ⟨v, found, ⟨_, rfl⟩ | ⟨far, queued, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok ok
  · exact held
  · obtain ⟨_, _, shape⟩ := exitEpochAndUpdateChurnAtFork_eq queue
    have data : queued.validators.data = s.validators.data := by rw [shape]
    have read : s.validators.data[i.toNat]? = some v := getValidator_eq_ok_iff.mp found
    -- The exiting validator had no exit, so it was not slashed.
    exact (held.of_validators_eq data).of_setValidator set rfl
      (fun flag => absurd far (held _ v read flag))

/-- A change to execution credentials keeps the exit of every slashed validator assigned. -/
theorem processBlsToExecutionChange_slashed_exit_assigned {f : Fork}
    {s t : BeaconState preset f} {signed : SignedBLSToExecutionChange}
    (ok : processBlsToExecutionChange config checks s signed = .ok t)
    (held : SlashedExitAssigned s) : SlashedExitAssigned t := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
  have found := run.validatorOk
  have set := run.nextOk
  exact held.of_setValidator set rfl
    (fun flag => held _ run.validator (getValidator_eq_ok_iff.mp found) flag)

private theorem switchToCompoundingValidator_slashed_exit_assigned {f : Fork}
    {s t : BeaconState preset f} {electra : .pectra ≤ f} {i : ValidatorIndex}
    (ok : switchToCompoundingValidator s electra i = .ok t)
    (held : SlashedExitAssigned s) : SlashedExitAssigned t := by
  obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps ok
  have found := getValidator_eq_ok_iff.mp run.validatorOk
  exact (held.of_setValidator run.switchedOk rfl
    (fun flag => held _ run.validator found flag)).of_validators_eq
      (congrArg (·.data) (queueExcessActiveBalance_validators run.queuedOk))

private theorem queueConsolidation_slashed_exit_assigned {f : Fork}
    {s t : BeaconState preset f} {electra : .pectra ≤ f} {i target : ValidatorIndex}
    {source : Validator}
    (found : getValidator s i = .ok source) (unset : source.exitEpoch = FAR_FUTURE_EPOCH)
    (ok : queueConsolidation config s electra i source target = .ok t)
    (held : SlashedExitAssigned s) : SlashedExitAssigned t := by
  -- The source has no exit, so it is not slashed.
  have clean : source.slashed = false := by
    cases flag : source.slashed with
    | false => rfl
    | true => exact (held _ source (getValidator_eq_ok_iff.mp found) flag unset).elim
  obtain ⟨run, rfl⟩ := queueConsolidation_steps ok
  have kept := (held.of_validators_eq rfl).of_setValidator run.writtenOk rfl
    (fun (flag : source.slashed = true) => by simp [clean] at flag)
  exact kept

/-- A consolidation request keeps the exit of every slashed validator assigned. -/
theorem processConsolidationRequest_slashed_exit_assigned {f : Fork}
    {s t : BeaconState preset f} {electra : .pectra ≤ f} {request : ConsolidationRequest}
    (ok : processConsolidationRequest config s electra request = .ok t)
    (held : SlashedExitAssigned s) : SlashedExitAssigned t := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switched⟩ |
      ⟨_, _, _, _, accepted, queued⟩
  · exact held
  · exact switchToCompoundingValidator_slashed_exit_assigned switched held
  · exact queueConsolidation_slashed_exit_assigned (getValidator_eq_ok_iff.mpr accepted.sourceAt)
      accepted.sourceStays queued held

/-- Along a run from genesis, every slashed validator has an assigned exit.

The withdrawal delay must be positive, so a slashing assigns an exit. -/
theorem run_slashed_exit_assigned {g x : ForkedBeaconState preset}
    (run : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (i : Nat) (w : Validator) (found : x.state.validators.data[i]? = some w)
    (slashed : w.slashed = true) : w.exitEpoch ≠ FAR_FUTURE_EPOCH := by
  have kept := (CapStep.run run caps).1
  obtain ⟨_, _, _, _, initialized⟩ := genesis
  have clean := initializeBeaconStateFromEth1_unslashed initialized
  by_cases inside : i < g.state.validators.data.size
  · have before : g.state.validators.data[i]? = some g.state.validators.data[i] :=
      Array.getElem?_eq_some_iff.mpr ⟨inside, rfl⟩
    exact ((kept.withdrawal i _ w before found).2 delay
      (clean _ (Array.mem_of_getElem? before)) slashed).1
  · exact kept.appended delay i w (by omega) found slashed

/-- From genesis, a slashed validator has an assigned activation epoch. -/
theorem Run.slashed_activation_assigned {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    (slashed : v.slashed = true) : v.activationEpoch ≠ FAR_FUTURE_EPOCH :=
  (run.slashed_activated genesis i v found slashed).2

/-- A newly slashed validator that had exited at the start was not yet withdrawable there. -/
theorem Run.newly_slashed_initial_exited_unwithdrawable {x y : ForkedBeaconState preset}
    -- A run from `x` to `y`.
    (run : Run config checks x y)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The position is `i`, and `v` and `w` are validator records.
    (i : Nat) (v w : Validator)
    -- The position `i` holds `v` in `x`.
    (before : x.state.validators.data[i]? = some v)
    -- The position `i` holds `w` in `y`.
    (after : y.state.validators.data[i]? = some w)
    -- The validator `v` is not slashed.
    (unslashed : v.slashed = false)
    -- The validator `w` is slashed.
    (slashed : w.slashed = true)
    -- The exit epoch of `v` is at or before the current epoch of `x`.
    (exited : v.exitEpoch ≤ getCurrentEpoch x.state) :
    -- The withdrawable epoch of `v` is after the current epoch of `x`.
    getCurrentEpoch x.state < v.withdrawableEpoch := by
  apply UInt64.not_le.mp
  intro withdrawn
  have flag := ((CapStep.run run caps).1.retired
    i v w before after exited unslashed withdrawn).1
  simp [slashed] at flag

/-- New slashings delay withdrawal by the slashings-vector length from the run's start epoch. -/
theorem Run.newly_slashed_withdrawableEpoch {x y : ForkedBeaconState preset}
    -- A run from `x` to `y`.
    (run : Run config checks x y)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The position is `i`, and `v` and `w` are validator records.
    (i : Nat) (v w : Validator)
    -- The position `i` holds `v` in `x`.
    (before : x.state.validators.data[i]? = some v)
    -- The position `i` holds `w` in `y`.
    (after : y.state.validators.data[i]? = some w)
    -- The validator `v` is not slashed.
    (unslashed : v.slashed = false)
    -- The validator `w` is slashed.
    (slashed : w.slashed = true) :
    -- The exit epoch of `w` is assigned.
    w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      -- Its withdrawable epoch is the slashings vector length or more after the start epoch.
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
        w.withdrawableEpoch.toNat :=
  ((CapStep.run run caps).1.withdrawal i v w before after).2
    delay unslashed slashed

/-- Before the slashings stage, a slashed validator with an assigned exit keeps that exit. -/
theorem EpochTrace.slashed_withdrawableEpoch_mono
    -- The states before and after.
    {fork : Fork} {s t : BeaconState preset fork}
    -- The stages of justification, inactivity, rewards and the registry take `s` to `t`.
    (trace : EpochTrace (EpochStage.action config checks)
      [.justification, .inactivity, .rewards, .registry] s t)
    -- The position is `i`, and `v` and `w` are validator records.
    (i : Nat) (v w : Validator)
    -- The position `i` holds `v` in `s`.
    (before : s.validators.data[i]? = some v)
    -- The position `i` holds `w` in `t`.
    (after : t.validators.data[i]? = some w)
    -- The validator `v` is slashed.
    (slashed : v.slashed = true)
    -- The exit epoch of `v` is assigned.
    (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    -- The validator `w` is slashed.
    w.slashed = true ∧
      -- It keeps the exit epoch.
      w.exitEpoch = v.exitEpoch ∧
      -- Its withdrawable epoch does not decrease.
      v.withdrawableEpoch ≤ w.withdrawableEpoch := by
  cases trace with | cons justified rest =>
    cases rest with | cons inactivity rest =>
      cases rest with | cons rewarded rest =>
        cases rest with | cons registered rest =>
          cases rest
          have one := (EpochStage.action_cases.mp justified).validators_eq
            ⟨nofun, nofun, nofun⟩
          have two := (EpochStage.action_cases.mp inactivity).validators_eq
            ⟨nofun, nofun, nofun⟩
          have three := (EpochStage.action_cases.mp rewarded).validators_eq
            ⟨nofun, nofun, nofun⟩
          have atRegistry := before
          rw [← one, ← two, ← three] at atRegistry
          have ok := EpochStage.action_cases.mp registered
          have kept := ((CapStep.registry ok).1.withdrawal i v w atRegistry after).1
            slashed assigned
          obtain ⟨last, located, life⟩ :=
            (registryLifecycle_processRegistryUpdates ok).validators i v atRegistry
          obtain rfl : last = w := Option.some.inj (located.symm.trans after)
          exact ⟨kept.1, life.exitEpoch assigned, by rw [kept.2.2]; exact UInt64.le_refl _⟩

/-- A slashed validator with an assigned exit stays slashed, with an assigned exit. -/
theorem Run.slashed_withdrawableEpoch_mono_epoch
    -- The first and last states of the run, and two states of the fork of `outer`.
    {x outer : ForkedBeaconState preset} {s t : BeaconState preset outer.fork}
    -- Some stages of an epoch.
    {stages : List EpochStage}
    -- A run from `x` to `outer`.
    (run : Run config checks x outer)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The cache step of the next slot takes `outer` to `s`.
    (cached : processSlot outer.state = .ok s)
    -- The stages take `s` to `t`.
    (trace : EpochTrace (EpochStage.action config checks) stages s t)
    -- The position is `i`, and `v` and `w` are validator records.
    (i : Nat) (v w : Validator)
    -- The position `i` holds `v` in `x`.
    (before : x.state.validators.data[i]? = some v)
    -- The position `i` holds `w` in `t`.
    (after : t.validators.data[i]? = some w)
    -- The validator `v` is slashed.
    (slashed : v.slashed = true)
    -- The exit epoch of `v` is assigned.
    (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    -- The validator `w` is slashed.
    w.slashed = true ∧
      -- Its exit epoch is assigned.
      w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      -- Its withdrawable epoch does not decrease.
      v.withdrawableEpoch ≤ w.withdrawableEpoch := by
  have runStep := (CapStep.run run caps).1
  -- The cache step keeps the registry, the slot and the proposer lookahead.
  have cacheStep : CapStep config outer.state s := by
    obtain ⟨_, rfl⟩ := processSlot_ok cached
    exact CapStep.data
  have span := (runStep.trans cacheStep).trans (CapStep.epochTrace trace)
  obtain ⟨flag, exit, same⟩ := (span.withdrawal i v w before after).1 slashed assigned
  exact ⟨flag, exit, by rw [same]; exact UInt64.le_refl _⟩

/-- A slashed validator with an assigned exit keeps its withdrawable epoch along a run. -/
theorem Run.slashed_withdrawable_eq {x y : ForkedBeaconState preset}
    -- A run from `x` to `y`.
    (run : Run config checks x y)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The position is `i`, and `v` and `w` are validator records.
    (i : Nat) (v w : Validator)
    -- The position `i` holds `v` in `x`.
    (before : x.state.validators.data[i]? = some v)
    -- The position `i` holds `w` in `y`.
    (after : y.state.validators.data[i]? = some w)
    -- The validator `v` is slashed.
    (slashed : v.slashed = true)
    -- The exit epoch of `v` is assigned.
    (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    -- The validator `w` is slashed.
    w.slashed = true ∧
      -- It keeps the withdrawable epoch.
      w.withdrawableEpoch = v.withdrawableEpoch := by
  -- A slashing sets the withdrawable epoch once, so a validator already slashed keeps it.
  obtain ⟨flag, -, same⟩ := ((CapStep.run run caps).1.withdrawal i v w
    before after).1 slashed assigned
  exact ⟨flag, same⟩

/-- From Altair, a validator that a step newly slashes was activated by the epoch of its start. -/
theorem Step.slashed_activated {a b : ForkedBeaconState preset}
    -- A step from `a` to `b`.
    (step : Step config checks a b)
    -- The fork of `a` is Altair or later.
    (altair : .altair ≤ a.fork)
    -- The fork of `b` is before Gloas.
    (early : b.fork < .glamsterdam)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The current epoch of `a` is below the far future epoch, and a position `i`.
    (finite : getCurrentEpoch a.state < FAR_FUTURE_EPOCH) (i : Nat)
    -- A validator at the position that has begun to exit at the start is activated there.
    (exited : ∀ v, a.state.validators.data[i]? = some v → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      v.activationEpoch ≤ getCurrentEpoch a.state)
    -- The position is slashed in `b`, and unslashed or absent from the registry in `a`.
    (flip : (!(a.state.validators.data[i]?.map (·.slashed)).getD false &&
      (b.state.validators.data[i]?.map (·.slashed)).getD false) = true) :
    -- The position holds a validator `v` in `a`.
    ∃ v, a.state.validators.data[i]? = some v ∧
      -- Its activation epoch is assigned.
      v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
      -- Its activation epoch is at most the current epoch of `a`.
      v.activationEpoch.toNat ≤ (getCurrentEpoch a.state).toNat := by
  have capped := (CapStep.run (Run.nil.snoc step) caps).1
  have chain := step.chainStep
  -- A step can assign an exit only to a key already activated by its starting epoch.
  have assignedActivated : ∀ {v w : Validator}, a.state.validators.data[i]? = some v →
      b.state.validators.data[i]? = some w → v.exitEpoch = FAR_FUTURE_EPOCH →
      w.exitEpoch ≠ FAR_FUTURE_EPOCH → v.activationEpoch ≤ getCurrentEpoch a.state :=
    fun found later unset set => chain.exit_assigned_activated altair found later unset set
  clear altair
  obtain ⟨before, after⟩ : (a.state.validators.data[i]?.map (·.slashed)).getD false = false ∧
      (b.state.validators.data[i]?.map (·.slashed)).getD false = true := by
    simpa only [Bool.and_eq_true, Bool.not_eq_true'] using flip
  obtain ⟨w, later, slashed⟩ : ∃ w, b.state.validators.data[i]? = some w ∧ w.slashed = true := by
    cases found : b.state.validators.data[i]? with
    | none => simp [found] at after
    | some w => exact ⟨w, rfl, by simpa [found] using after⟩
  cases step with
  -- A slot step sets no flag.
  | slot ok =>
    have := slashedFlagAt_advanceSlotAcross ok i
    simp only [slashedFlagAt, before, after] at this
    cases this
  | @block fork s t engine signed due ok =>
    cases found : s.validators.data[i]? with
    -- A block appends its new keys unassigned, so it does not append a slashed key.
    | none =>
      have outside := Array.getElem?_eq_none_iff.mp found
      have assigned := capped.appended delay i w outside later slashed
      -- The state after the block keeps its name, so the substitution below can replace it.
      obtain ⟨blockRun, done⟩ := applySignedBlock_steps ok
      have blockOk : processBlock config checks engine s signed.message = .ok t :=
        done ▸ blockRun.processedOk
      obtain ⟨run, processed⟩ := processBlock_ok blockOk
      have same : run.operated.validators.data = t.validators.data := by
        rw [processed]
        exact run.syncedStep_of (fun a b => a.validators.data = b.validators.data) (fun _ => rfl)
          fun _ synced => by
            obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
            rfl
      have size :=
        congrArg (·.data.size) (OperationsInput.validators_eq early (.of_run run.input))
      exact absurd (processOperations_new_validator_epochs_unassigned run.operatedOk i w
        (by simp only at size outside ⊢; omega) (by rw [same]; exact later)).2 assigned
    | some v =>
      have unslashed : v.slashed = false := by simpa [found] using before
      have set := ((capped.withdrawal i v w found later).2 delay unslashed slashed).1
      have reached : v.activationEpoch ≤ getCurrentEpoch s := by
        by_cases unset : v.exitEpoch = FAR_FUTURE_EPOCH
        -- The step assigns the exit, so the key is activated at its start.
        · exact assignedActivated found later unset set
        -- A key that has begun to exit at the start is activated there, by the hypothesis.
        · exact exited v found unset
      have bound : (getCurrentEpoch s).toNat < FAR_FUTURE_EPOCH.toNat :=
        UInt64.lt_iff_toNat_lt.mp finite
      refine ⟨v, rfl, fun far => ?_, UInt64.le_iff_toNat_le.mp reached⟩
      have := UInt64.le_iff_toNat_le.mp reached
      rw [far] at this
      change 18446744073709551615 ≤ _ at this
      change _ < 18446744073709551615 at bound
      omega

end EthLib.Consensus
