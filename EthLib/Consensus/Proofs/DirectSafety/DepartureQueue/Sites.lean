module

public import EthLib.Consensus.Proofs.DirectSafety.IntervalFunding
public import EthLib.Consensus.Proofs.Transition.DepartureQueue.Trace
-- The proofs use the private trace bounds and the rules for composing them.
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Trace
-- The proofs use the private queue frames, including registry coverage and the site prefix.
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Frames
import EthLib.Consensus.Proofs.Transition.BalanceCappedWithdrawals
import EthLib.Consensus.Proofs.Transition.PartialWithdrawalQueue
import EthLib.Consensus.Proofs.Transition.BlockStep
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.WithdrawalAmounts
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Batteries.Data.UInt

/-!
# Departure call sites

The witnesses locate exit and consolidation calls in the steps of a block, epoch or run.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Every consolidation call takes its initial epoch and churn rate from a listed state. -/
def ConsolidationCallSites (preset : Preset) (config : Config)
    (calls : List (IndexedDepartureCall preset config)) (sites : List (ForkedBeaconState preset)) :
    Prop :=
  ∀ called ∈ calls, ∃ site ∈ sites,
    computeActivationExitEpoch preset (getCurrentEpoch site.state) = .ok called.call.first ∧
      getConsolidationChurnLimit config site.state = .ok called.call.rate

/-- Registry coverage supplies the matching premise for every charge of a concrete step. -/
private theorem DepartureCoverage.step_charges {x y : ForkedBeaconState preset}
    (step : Step config checks x y) {calls : List (IndexedDepartureCall preset config)}
    (covered : DepartureCoverage x.state y.state calls) :
    ∀ charge ∈ step.departureCharges, ∃ called ∈ calls,
      called.index = some charge.index ∧ called.call.epoch.toNat = charge.epoch ∧
        called.call.amount.toNat = charge.amount := by
  intro charge member
  obtain ⟨⟨old, i⟩, before, produced⟩ := List.mem_filterMap.mp member
  have found : x.state.validators.data[i]? = some old := by
    simpa only [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList] using before
  dsimp only at produced
  split at produced
  · cases produced
  · rename_i next after
    split at produced
    · rename_i assigned
      have conditions : old.exitEpoch = FAR_FUTURE_EPOCH ∧
          next.exitEpoch ≠ FAR_FUTURE_EPOCH := by simpa using assigned
      cases Option.some.inj produced
      obtain ⟨called, member, index, epoch, amount⟩ :=
        covered i old next found after conditions.1 conditions.2
      exact ⟨called, member, index, congrArg UInt64.toNat epoch, congrArg UInt64.toNat amount⟩
    · cases produced

/-- An exit scheduling operation supplies a call with exactly its input and output queues. -/
private theorem exitQueueCall_of_computed {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {amount : Gwei} {epoch : Epoch}
    (ok : computeExitEpochAndUpdateChurn config s electra amount = .ok (t, epoch)) :
    ∃ call : DepartureQueueCall,
      call.earliest = s.earliestExitEpoch electra ∧
      call.available = s.exitBalanceToConsume electra ∧
      call.amount = amount ∧ call.epoch = epoch ∧
      call.left = t.exitBalanceToConsume electra ∧
      exitChurnLimit config s = .ok call.rate ∧
      computeActivationExitEpoch preset (getCurrentEpoch s) = .ok call.first := by
  -- The result is a pair, so the equation is taken apart by its components.
  obtain ⟨run, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps ok
  exact ⟨⟨_, _, run.firstEpoch, run.perEpochChurn, amount, run.epoch, run.left, run.placed⟩,
    rfl, rfl, rfl, rfl, rfl, run.perEpochChurnOk, run.firstEpochOk⟩

/-- A consolidation scheduling operation supplies its exact balance-queue call. -/
private theorem consolidationQueueCall_of_computed {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {amount : Gwei} {epoch : Epoch}
    (ok : computeConsolidationEpochAndUpdateChurn config s electra amount = .ok (t, epoch)) :
    ∃ call : DepartureQueueCall,
      call.earliest = s.earliestConsolidationEpoch electra ∧
      call.available = s.consolidationBalanceToConsume electra ∧
      call.amount = amount ∧ call.epoch = epoch ∧
      call.left = t.consolidationBalanceToConsume electra ∧
      getConsolidationChurnLimit config s = .ok call.rate ∧
      computeActivationExitEpoch preset (getCurrentEpoch s) = .ok call.first := by
  obtain ⟨run, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps ok
  exact ⟨⟨_, _, run.firstEpoch, run.perEpochChurn, amount, run.epoch, run.left, run.placed⟩,
    rfl, rfl, rfl, rfl, rfl, run.perEpochChurnOk, run.firstEpochOk⟩

/-- An initiated exit spends its old effective balance and retains the assigned queue epoch. -/
private theorem initiateExit_call {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {index : ValidatorIndex}
    (ok : initiateValidatorExit config s index = .ok t) :
    t = s ∨ ∃ (v : Validator) (call : DepartureQueueCall),
      getValidator s index = .ok v ∧ v.exitEpoch = FAR_FUTURE_EPOCH ∧
      call.amount = v.effectiveBalance ∧
      call.earliest = s.earliestExitEpoch electra ∧
      call.available = s.exitBalanceToConsume electra ∧
      call.epoch = t.earliestExitEpoch electra ∧
      call.left = t.exitBalanceToConsume electra ∧
      exitChurnLimit config s = .ok call.rate ∧
      computeActivationExitEpoch preset (getCurrentEpoch s) = .ok call.first ∧
      ∃ next, getValidator t index = .ok next ∧ next.exitEpoch = call.epoch := by
  obtain ⟨v, found, unchanged | ⟨far, queued, epoch, withdrawable, scheduled, _, set⟩⟩ :=
    initiateValidatorExit_ok ok
  · exact .inl unchanged.2
  · have called : computeExitEpochAndUpdateChurn config s electra v.effectiveBalance =
        .ok (queued, epoch) := by simpa only [exitQueue, electra, ↓reduceDIte] using scheduled
    obtain ⟨call, earliest, available, amount, placed, left, rate, firstOk⟩ :=
      exitQueueCall_of_computed electra called
    have queuedEpoch := (computeExitEpochAndUpdateChurn_earliest called).1
    have read := getValidator_setValidator_self set
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    exact .inr ⟨v, call, found, far, amount, earliest, available,
      placed.trans queuedEpoch.symm, left, rate, firstOk, _, read, placed.symm⟩

/-- Initiating an exit leaves every other registry entry unchanged. -/
private theorem initiateExit_other {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {index other : ValidatorIndex}
    (ok : initiateValidatorExit config s index = .ok t) (different : other ≠ index) :
    getValidator t other = getValidator s other := by
  obtain ⟨v, _, unchanged | ⟨_, queued, epoch, _, scheduled, _, set⟩⟩ :=
    initiateValidatorExit_ok ok
  · rw [unchanged.2]
  · have called : computeExitEpochAndUpdateChurn config s electra v.effectiveBalance =
        .ok (queued, epoch) := by simpa only [exitQueue, electra, ↓reduceDIte] using scheduled
    rw [getValidator_setValidator_of_ne set different]
    exact getValidator_of_validators_eq (computeExitEpochAndUpdateChurn_earliest called).2.1 _

/-- A newly assigned exit identifies the unique registry entry charged by its call. -/
private theorem initiateExit_charge {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {index other : ValidatorIndex} {old next : Validator}
    (ok : initiateValidatorExit config s index = .ok t)
    (before : getValidator s other = .ok old) (after : getValidator t other = .ok next)
    (unset : old.exitEpoch = FAR_FUTURE_EPOCH) (assigned : next.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    other = index ∧ ∃ call : DepartureQueueCall,
      call.amount = old.effectiveBalance ∧ call.epoch = next.exitEpoch ∧
      call.earliest = s.earliestExitEpoch electra ∧
      call.available = s.exitBalanceToConsume electra ∧
      call.epoch = t.earliestExitEpoch electra ∧
      call.left = t.exitBalanceToConsume electra ∧
      exitChurnLimit config s = .ok call.rate := by
  have differentStates : t ≠ s := by
    intro same
    subst t
    have equal := Except.ok.inj (before.symm.trans after)
    exact assigned (equal ▸ unset)
  have sameIndex : other = index := by
    by_contra different
    have unchanged := initiateExit_other electra ok different
    have equal := Except.ok.inj (before.symm.trans (unchanged ▸ after))
    exact assigned (equal ▸ unset)
  subst other
  obtain same | ⟨v, call, found, _, amount, earliest, available, placed, left, rate,
    _, later, read, epoch⟩ := initiateExit_call electra ok
  · exact False.elim (differentStates same)
  · have oldSame := Except.ok.inj (found.symm.trans before)
    have nextSame := Except.ok.inj (read.symm.trans after)
    subst v later
    exact ⟨rfl, call, amount, epoch.symm, earliest, available, placed, left, rate⟩

/-- Partial withdrawals may spend exit capacity while leaving every validator unchanged.

A request that spends it queues the amount of its call, from the epoch of the call plus the delay.
-/
private theorem partialWithdrawal_call {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {index : ValidatorIndex} {v : Validator} {amount owed : Gwei}
    (ok : requestPartialWithdrawal config s electra index v amount owed = .ok t) :
    t.validators = s.validators ∧
      (t = s ∨ ∃ call : DepartureQueueCall,
        call.earliest = s.earliestExitEpoch electra ∧
        call.available = s.exitBalanceToConsume electra ∧
        call.epoch = t.earliestExitEpoch electra ∧
        call.left = t.exitBalanceToConsume electra ∧
        exitChurnLimit config s = .ok call.rate ∧
        computeActivationExitEpoch preset (getCurrentEpoch s) = .ok call.first ∧
        ∃ withdrawable : Epoch, (t.pendingPartialWithdrawals electra).data =
            (s.pendingPartialWithdrawals electra).data.push ⟨index, call.amount, withdrawable⟩ ∧
          withdrawable.toNat =
            call.epoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨balance, _, kept, _, ok⟩ := ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨⟨queued, epoch⟩, called, withdrawable, delayed, pending, appended, rfl⟩ := ok
    obtain ⟨call, earliest, available, amountEq, placed, left, rate, firstOk⟩ :=
      exitQueueCall_of_computed electra called
    obtain ⟨queuedEpoch, registry, _⟩ := computeExitEpochAndUpdateChurn_earliest called
    -- The churn call changes only the exit queue, so the request appends to the old queue.
    have queue : queued.pendingPartialWithdrawals = s.pendingPartialWithdrawals := by
      obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps called
      rfl
    have sum := (Uint64.addChecked_ok_iff.mp (mapError_ok_iff.mp delayed)).2
    refine ⟨registry, .inr ⟨call, earliest, available, placed.trans queuedEpoch.symm,
      left, rate, firstOk, withdrawable, ?_, by rw [sum, ← placed]⟩⟩
    rw [amountEq]
    change pending.data = _
    rw [appendWithinLimit_data appended, queue]
  · cases ok
    exact ⟨rfl, .inl rfl⟩

/-- Scheduling a consolidation spends the source balance before changing its exit epoch. -/
private theorem queueConsolidation_call {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (ok : queueConsolidation config s electra sourceIndex source targetIndex = .ok t) :
    ∃ call : DepartureQueueCall,
      call.amount = source.effectiveBalance ∧
      call.earliest = s.earliestConsolidationEpoch electra ∧
      call.available = s.consolidationBalanceToConsume electra ∧
      call.epoch = t.earliestConsolidationEpoch electra ∧
      call.left = t.consolidationBalanceToConsume electra ∧
      getConsolidationChurnLimit config s = .ok call.rate ∧
      computeActivationExitEpoch preset (getCurrentEpoch s) = .ok call.first ∧
      ∃ next, getValidator t sourceIndex = .ok next ∧ next.exitEpoch = call.epoch := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps ok
  obtain ⟨call, earliest, available, amount, placed, left, rate, firstOk⟩ :=
    consolidationQueueCall_of_computed electra run.churned
  have queuedEpoch := (computeConsolidationEpochAndUpdateChurn_earliest run.churned).1
  have read := getValidator_setValidator_self run.writtenOk
  obtain ⟨inside, written⟩ := setValidator_ok run.writtenOk
  unfold ConsolidationRun.result
  rw [written] at read ⊢
  exact ⟨call, amount, earliest, available, placed.trans queuedEpoch.symm, left,
    rate, firstOk, _, read, placed.symm⟩

/-- Consolidation scheduling leaves registry entries other than its source unchanged. -/
private theorem queueConsolidation_other {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {sourceIndex targetIndex other : ValidatorIndex}
    {source : Validator}
    (ok : queueConsolidation config s electra sourceIndex source targetIndex = .ok t)
    (different : other ≠ sourceIndex) : getValidator t other = getValidator s other := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps ok
  have kept := getValidator_setValidator_of_ne run.writtenOk different
  exact kept

/-- A consolidation charge comes from its unique source and uses that source's old balance. -/
private theorem queueConsolidation_charge {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {sourceIndex targetIndex other : ValidatorIndex}
    {source old next : Validator}
    (sourceFound : getValidator s sourceIndex = .ok source)
    (ok : queueConsolidation config s electra sourceIndex source targetIndex = .ok t)
    (before : getValidator s other = .ok old) (after : getValidator t other = .ok next)
    (unset : old.exitEpoch = FAR_FUTURE_EPOCH) (assigned : next.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    other = sourceIndex ∧ ∃ call : DepartureQueueCall,
      call.amount = old.effectiveBalance ∧ call.epoch = next.exitEpoch ∧
      call.earliest = s.earliestConsolidationEpoch electra ∧
      call.available = s.consolidationBalanceToConsume electra ∧
      call.epoch = t.earliestConsolidationEpoch electra ∧
      call.left = t.consolidationBalanceToConsume electra ∧
      getConsolidationChurnLimit config s = .ok call.rate := by
  have sameIndex : other = sourceIndex := by
    by_contra different
    have unchanged := queueConsolidation_other electra ok different
    have equal := Except.ok.inj (before.symm.trans (unchanged ▸ after))
    exact assigned (equal ▸ unset)
  subst other
  have sourceSame := Except.ok.inj (sourceFound.symm.trans before)
  subst source
  obtain ⟨call, amount, earliest, available, placed, left, rate, _, later, read, epoch⟩ :=
    queueConsolidation_call electra ok
  have nextSame := Except.ok.inj (read.symm.trans after)
  subst later
  exact ⟨rfl, call, amount, epoch.symm, earliest, available, placed, left, rate⟩

private theorem queueConsolidation_indexedTrace_site {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (sourceFound : getValidator s sourceIndex = .ok source)
    (ok : queueConsolidation config s electra sourceIndex source targetIndex = .ok t) :
    ∃ called : IndexedDepartureCall preset config,
      (getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ called.call.first.toNat ∧
      DepartureQueueTrace (s.earliestConsolidationEpoch electra)
        (s.consolidationBalanceToConsume electra) [called.call]
        (t.earliestConsolidationEpoch electra) (t.consolidationBalanceToConsume electra) ∧
      getConsolidationChurnLimit config s = .ok called.call.rate ∧
      computeActivationExitEpoch preset (getCurrentEpoch s) = .ok called.call.first ∧
      called.entry = none ∧
      ∀ other old next, getValidator s other = .ok old → getValidator t other = .ok next →
        old.exitEpoch = FAR_FUTURE_EPOCH → next.exitEpoch ≠ FAR_FUTURE_EPOCH →
        called.index = some other.toNat ∧ called.call.epoch = next.exitEpoch ∧
          called.call.amount = old.effectiveBalance := by
  obtain ⟨call, amount, earliest, available, placed, left, rate, firstOk, later, read, epoch⟩ :=
    queueConsolidation_call electra ok
  refine ⟨⟨some sourceIndex.toNat, call, none, by simp, nofun⟩, ?_, ?_, rate, firstOk, rfl, ?_⟩
  · have first := (computeActivationExitEpoch_ok_iff.mp firstOk).2
    dsimp only
    omega
  · change DepartureQueueTrace _ _ [call] _ _
    rw [← earliest, ← available, ← placed, ← left]
    exact .cons call (.nil _ _)
  · intro other old next before after unset assigned
    have sameIndex :=
      (queueConsolidation_charge electra sourceFound ok before after unset assigned).1
    subst other
    have oldSame := Except.ok.inj (sourceFound.symm.trans before)
    have nextSame := Except.ok.inj (read.symm.trans after)
    subst old next
    exact ⟨rfl, epoch.symm, amount⟩

/-- A partial withdrawal request keeps the registry and makes at most one untagged exit call.

The call reads the state's own exit churn and activation epoch. -/
private theorem partial_exit_site {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {index : ValidatorIndex} {v : Validator} {amount owed : Gwei}
    (ok : requestPartialWithdrawal config s electra index v amount owed = .ok t) :
    t.validators = s.validators ∧ ∃ calls : List (IndexedDepartureCall preset config),
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
      PartialsAppended electra s t calls ∧
      ∀ called ∈ calls, called.index = none ∧
        exitChurnLimit config s = .ok called.call.rate ∧
        computeActivationExitEpoch preset (getCurrentEpoch s) = .ok called.call.first := by
  obtain ⟨registry, same | ⟨call, earliest, available, placed, left, rate, firstOk,
    withdrawable, appended, delayed⟩⟩ := partialWithdrawal_call electra ok
  · subst t
    exact ⟨rfl, [], .nil _ _, .of_kept rfl, by simp⟩
  · refine ⟨registry, [⟨none, call, some ⟨index, call.amount, withdrawable⟩, by simp,
      fun pending same => by cases same; exact ⟨rfl, delayed⟩⟩], ?_, ?_, ?_⟩
    · change DepartureQueueTrace _ _ [call] _ _
      rw [← earliest, ← available, ← placed, ← left]
      exact .cons call (.nil _ _)
    · rw [PartialsAppended, appended, Array.toList_push]
      rfl
    · intro called member
      obtain rfl := List.mem_singleton.mp member
      exact ⟨rfl, rate, firstOk⟩

/-- An exit makes at most one call, tagged with the exiting validator.

The call reads the state's own exit churn and activation epoch. -/
private theorem initiate_exit_site {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {index : ValidatorIndex}
    (ok : initiateValidatorExit config s index = .ok t) :
    ∃ calls : List (IndexedDepartureCall preset config),
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
      PartialsAppended electra s t calls ∧
      (∀ called ∈ calls, exitChurnLimit config s = .ok called.call.rate ∧
        computeActivationExitEpoch preset (getCurrentEpoch s) = .ok called.call.first) ∧
      ∀ other old next, getValidator s other = .ok old → getValidator t other = .ok next →
        old.exitEpoch = FAR_FUTURE_EPOCH → next.exitEpoch ≠ FAR_FUTURE_EPOCH →
        ∃ called ∈ calls, called.index = some other.toNat ∧
          called.call.epoch = next.exitEpoch ∧ called.call.amount = old.effectiveBalance := by
  have kept : (t.pendingPartialWithdrawals electra).data =
      (s.pendingPartialWithdrawals electra).data :=
    congrArg (fun q => q.2.2) (initiateExit_consolidationFrame electra ok)
  obtain same | ⟨v, call, found, _, amount, earliest, available, placed, left, rate,
    firstOk, later, read, epoch⟩ := initiateExit_call electra ok
  · subst t
    refine ⟨[], .nil _ _, .of_kept rfl, by simp, ?_⟩
    intro other old next before after unset assigned
    have equal := Except.ok.inj (before.symm.trans after)
    exact False.elim (assigned (equal ▸ unset))
  · refine ⟨[⟨some index.toNat, call, none, by simp, nofun⟩], ?_,
      by rw [PartialsAppended, kept]; simp, ?_, ?_⟩
    · change DepartureQueueTrace _ _ [call] _ _
      rw [← earliest, ← available, ← placed, ← left]
      exact .cons call (.nil _ _)
    · intro called member
      obtain rfl := List.mem_singleton.mp member
      exact ⟨rate, firstOk⟩
    · intro other old next before after unset assigned
      have sameIndex := (initiateExit_charge electra ok before after unset assigned).1
      subst other
      have oldSame := Except.ok.inj (found.symm.trans before)
      have nextSame := Except.ok.inj (read.symm.trans after)
      subst old next
      exact ⟨_, List.mem_singleton_self _, rfl, epoch.symm, amount⟩

/-- A registry entry update makes exit calls only through an ejection.

Each call reads the state's own exit churn and activation epoch. -/
private theorem registry_entry_exit_site {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) (early : fork < .glamsterdam) {activation : Epoch} {index : Nat}
    (ok : updateRegistryEntryElectra config activation s index = .ok t) :
    ∃ calls : List (IndexedDepartureCall preset config),
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
      DepartureCoverage s t calls ∧ PartialsAppended electra s t calls ∧
      ∀ called ∈ calls, exitChurnLimit config s = .ok called.call.rate ∧
        computeActivationExitEpoch preset (getCurrentEpoch s) = .ok called.call.first := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨validator, found, ok⟩ := ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨epoch, _, set⟩ := ok
    have covered := DepartureCoverage.setValidatorAt (config := config) found set rfl
    obtain ⟨_, rfl⟩ := setValidatorAt_ok set
    exact ⟨[], .nil _ _, covered, .of_kept rfl, by simp⟩
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨validatorIndex, _, exited⟩ := ok
    obtain ⟨calls, trace, appended, sites, covered⟩ := initiate_exit_site electra exited
    exact ⟨calls, trace, DepartureCoverage.of_accessor early covered, appended, sites⟩
  split at ok
  · have set := liftAccessor_ok.mp ok
    have covered := DepartureCoverage.setValidatorAt (config := config) found set rfl
    obtain ⟨_, rfl⟩ := setValidatorAt_ok set
    exact ⟨[], .nil _ _, covered, .of_kept rfl, by simp⟩
  · cases ok
    exact ⟨[], .nil _ _, DepartureCoverage.of_data rfl, .of_kept rfl, by simp⟩

/-- A slashing makes the exit calls of its exit, and covers the slashed validator.

Each call reads the state's own exit churn and activation epoch. -/
private theorem slashing_exit_site {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) (early : fork < .glamsterdam)
    {index : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config s index whistleblower = .ok t) :
    ∃ calls : List (IndexedDepartureCall preset config),
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
      DepartureCoverage s t calls ∧ PartialsAppended electra s t calls ∧
      ∀ called ∈ calls, exitChurnLimit config s = .ok called.call.rate ∧
        computeActivationExitEpoch preset (getCurrentEpoch s) = .ok called.call.first := by
  obtain ⟨run, done⟩ := slashValidator_ok ok
  obtain ⟨calls, trace, appended, sites, covered⟩ := initiate_exit_site electra run.exitedOk
  rw [run.result_eq_last_of_lt_gloas early] at done
  subst t
  have registry := (increaseBalance_validators run.lastOk).trans
    ((increaseBalance_validators run.raisedOk).trans (decreaseBalance_validators run.loweredOk))
  have frame : departureQueues electra run.last = departureQueues electra run.exited := by
    rw [departureQueues_increase electra run.lastOk, departureQueues_increase electra run.raisedOk,
      departureQueues_decrease electra run.loweredOk]
    obtain ⟨_, marked⟩ := setValidator_ok run.markedOk
    rw [marked]
    rfl
  refine ⟨calls, ?_, DepartureCoverage.of_accessor early ?_,
    appended.kept_right (congrArg (fun q => q.2.2.2.2) frame), sites⟩
  · have epoch := congrArg Prod.fst frame
    have balance := congrArg (fun q => q.2.1) frame
    change run.last.earliestExitEpoch electra = run.exited.earliestExitEpoch electra at epoch
    change run.last.exitBalanceToConsume electra = run.exited.exitBalanceToConsume electra
      at balance
    rw [epoch, balance]
    exact trace
  · intro other old next before after unset assigned
    have readMarked := (getValidator_of_validators_eq registry other).symm.trans after
    by_cases same : other = index
    · subst other
      have sameNext := Except.ok.inj
        ((getValidator_setValidator_self run.markedOk).symm.trans readMarked)
      subst next
      exact covered index old run.validator before run.validatorOk unset assigned
    · have readExited := (getValidator_setValidator_of_ne run.markedOk same).symm.trans readMarked
      exact covered other old next before readExited unset assigned

private theorem exit_sites_fold {fork : Fork} {α ε : Type}
    {operation : BeaconState preset fork → α → Except ε (BeaconState preset fork)}
    (electra : .pectra ≤ fork)
    (invariant : BeaconState preset fork → Prop)
    (localTrace : ∀ s item t, operation s item = .ok t →
      ∃ calls : List (IndexedDepartureCall preset config),
        DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
          (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
        DepartureCoverage s t calls ∧ PartialsAppended electra s t calls ∧
        ∀ called ∈ calls, exitChurnLimit config s = .ok called.call.rate ∧
          computeActivationExitEpoch preset (getCurrentEpoch s) = .ok called.call.first)
    (lifecycle : ∀ s item t, operation s item = .ok t → RegistryLifecycle s t)
    (frame : ∀ s item t, operation s item = .ok t → invariant s →
      SitePrefix s t ∧ t.slot = s.slot ∧ invariant t)
    {items : List α} {s t : BeaconState preset fork}
    (ok : items.foldlM operation s = .ok t) (initial : invariant s) :
    ∃ calls : List (IndexedDepartureCall preset config),
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
      DepartureCoverage s t calls ∧ PartialsAppended electra s t calls ∧
      ∀ called ∈ calls, ∃ site : BeaconState preset fork,
        SitePrefix s site ∧ site.slot = s.slot ∧
        exitChurnLimit config site = .ok called.call.rate ∧
        computeActivationExitEpoch preset (getCurrentEpoch site) = .ok called.call.first := by
  induction items generalizing s with
  | nil =>
    cases ok
    exact ⟨[], .nil _ _, .of_data rfl, .of_kept rfl, by simp⟩
  | cons item items ih =>
    simp only [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨middle, stepped, rest⟩ := ok
    obtain ⟨first, firstTrace, firstCoverage, firstAppended, firstSites⟩ :=
      localTrace s item middle stepped
    have framed := frame s item middle stepped initial
    obtain ⟨later, laterTrace, laterCoverage, laterAppended, laterSites⟩ := ih rest framed.2.2
    refine ⟨first ++ later, ?_, ?_, firstAppended.append laterAppended, ?_⟩
    · simpa only [List.map_append] using firstTrace.append laterTrace
    · exact firstCoverage.append_of_effectiveKept laterCoverage (lifecycle _ _ _ stepped)
        (RegistryLifecycle.foldlM lifecycle rest) framed.1.effective
    · intro called member
      rcases List.mem_append.mp member with member | member
      · exact ⟨s, .refl _, rfl, firstSites called member⟩
      · obtain ⟨site, beforeSite, slot, rate, first⟩ := laterSites called member
        exact ⟨site, framed.1.trans beforeSite, slot.trans framed.2.1, rate, first⟩

private theorem registry_entry_site_frame {fork : Fork} {s t : BeaconState preset fork}
    {activation : Epoch} {index : Nat}
    (later : (getCurrentEpoch s).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < activation.toNat)
    (ok : updateRegistryEntryElectra config activation s index = .ok t) :
    SitePrefix s t ∧ t.slot = s.slot := by
  have framed := frame_updateRegistryEntryElectra ok
  refine ⟨⟨framed.registryGrows, ?_, effectiveKept_registryElectra ok⟩, framed.slot⟩
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨validator, found, ok⟩ := ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, set⟩ := ok
    exact activeStep_setValidatorAt found (fun _ _ => by simp only [isActiveValidator]) set
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, exited⟩ := ok
    exact activeStep_initiateValidatorExit exited
  split at ok
  · rename_i eligible
    simp only [isEligibleForActivation, Bool.and_eq_true, beq_iff_eq] at eligible
    exact activeStep_setValidatorAt found (fun _ le => isActiveValidator_eq_of_activation
      (.inl eligible.2) (activityFixedEpoch_lt_of_toNat_lt later) le) (liftAccessor_ok.mp ok)
  · cases ok
    exact .refl _

private theorem registry_fold_exit_sites {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) (early : fork < .glamsterdam) {activation : Epoch}
    {indices : List Nat}
    (later : (getCurrentEpoch s).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < activation.toNat)
    (ok : indices.foldlM (updateRegistryEntryElectra config activation) s = .ok t) :
    ∃ calls : List (IndexedDepartureCall preset config),
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
      DepartureCoverage s t calls ∧ PartialsAppended electra s t calls ∧
      ∀ called ∈ calls, ∃ site : BeaconState preset fork,
        SitePrefix s site ∧ site.slot = s.slot ∧
        exitChurnLimit config site = .ok called.call.rate ∧
        computeActivationExitEpoch preset (getCurrentEpoch site) = .ok called.call.first := by
  apply exit_sites_fold electra
    (fun state => (getCurrentEpoch state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat <
      activation.toNat)
    (fun _ _ _ computed => registry_entry_exit_site electra early computed) ?_ ?_ ok later
  · intro a index b computed
    simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨validator, found, computed⟩ := computed
    split at computed
    · simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨_, _, set⟩ := computed
      exact .setValidatorAt found set ⟨fun _ => rfl, fun _ => rfl⟩
    split at computed
    · simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨_, _, exited⟩ := computed
      exact registryLifecycle_initiateValidatorExit exited
    split at computed
    · rename_i eligible
      have far := activationEpoch_of_isEligibleForActivation eligible
      exact .setValidatorAt found (liftAccessor_ok.mp computed)
        ⟨fun set => absurd far set, fun _ => rfl⟩
    · cases computed
      exact .refl _
  · intro a index b computed bound
    have framed := registry_entry_site_frame bound computed
    refine ⟨framed.1, framed.2, ?_⟩
    simpa only [getCurrentEpoch, framed.2] using bound

private theorem withdrawal_request_exit_site {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) (early : fork < .glamsterdam) {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t) :
    ∃ calls : List (IndexedDepartureCall preset config),
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
      DepartureCoverage s t calls ∧ PartialsAppended electra s t calls ∧
      ∀ called ∈ calls, exitChurnLimit config s = .ok called.call.rate ∧
        computeActivationExitEpoch preset (getCurrentEpoch s) = .ok called.call.first := by
  rcases withdrawalRequest_cases ok with same | ⟨index, _, _, exited⟩ |
    ⟨index, v, owed, _, withdrawn⟩
  · subst t
    exact ⟨[], .nil _ _, .of_data rfl, .of_kept rfl, by simp⟩
  · obtain ⟨calls, trace, appended, sites, covered⟩ := initiate_exit_site electra exited
    exact ⟨calls, trace, DepartureCoverage.of_accessor early covered, appended, sites⟩
  · obtain ⟨registry, calls, trace, appended, sites⟩ := partial_exit_site electra withdrawn
    refine ⟨calls, trace, ?_, appended, fun called member => (sites called member).2⟩
    intro i old next before after unset assigned
    have equal := Option.some.inj
      (before.symm.trans (by simpa only [registry] using after))
    exact False.elim (assigned (equal ▸ unset))

private theorem withdrawal_fold_exit_sites {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) (early : fork < .glamsterdam)
    {requests : List WithdrawalRequest}
    (ok : requests.foldlM (processWithdrawalRequest config · electra ·) s = .ok t) :
    ∃ calls : List (IndexedDepartureCall preset config),
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
      DepartureCoverage s t calls ∧ PartialsAppended electra s t calls ∧
      ∀ called ∈ calls, ∃ site : BeaconState preset fork,
        SitePrefix s site ∧ site.slot = s.slot ∧
        exitChurnLimit config site = .ok called.call.rate ∧
        computeActivationExitEpoch preset (getCurrentEpoch site) = .ok called.call.first := by
  apply exit_sites_fold electra (fun _ => True)
    (fun _ _ _ computed => withdrawal_request_exit_site electra early computed)
    (fun _ _ _ computed => registryLifecycle_processWithdrawalRequest computed) ?_ ok trivial
  intro a request b computed _
  have framed := frame_processWithdrawalRequest computed
  exact ⟨⟨framed.registryGrows, activeStep_processWithdrawalRequest computed,
    effectiveKept_withdrawalRequest computed⟩, framed.slot, trivial⟩

/-- Calls that read their activation epoch at a state with the slot of `s` start no earlier.

They start at or after the epoch of `s`. -/
private theorem callsFrom_of_sites {fork : Fork} {s : BeaconState preset fork}
    {calls : List (IndexedDepartureCall preset config)}
    (sites : ∀ called ∈ calls, ∃ site : BeaconState preset fork, site.slot = s.slot ∧
      computeActivationExitEpoch preset (getCurrentEpoch site) = .ok called.call.first) :
    DepartureCallsFrom ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) calls := by
  intro called member
  obtain ⟨site, slot, first⟩ := sites called member
  have bound := (computeActivationExitEpoch_ok_iff.mp first).2
  have epoch : getCurrentEpoch site = getCurrentEpoch s := by simp only [getCurrentEpoch, slot]
  rw [epoch] at bound
  omega

/-- Calls that read a state with the slot of `s` start no earlier than the epoch of `s`.

Their rates stay within the bound that each of their states keeps. -/
private theorem exit_sites_bounds {fork : Fork} {s : BeaconState preset fork}
    (early : fork < .glamsterdam) (exitCap : Nat) (below : ExitRateBelow config exitCap s)
    {calls : List (IndexedDepartureCall preset config)}
    (sites : ∀ called ∈ calls, ∃ site : BeaconState preset fork, SitePrefix s site ∧
      site.slot = s.slot ∧ exitChurnLimit config site = .ok called.call.rate ∧
      computeActivationExitEpoch preset (getCurrentEpoch site) = .ok called.call.first) :
    DepartureCallsFrom ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
      calls ∧ ∀ called ∈ calls,
      called.call.rate.toNat ≤ exitCap := by
  refine ⟨callsFrom_of_sites fun called member => ?_, fun called member => ?_⟩
  · obtain ⟨site, _, slot, _, first⟩ := sites called member
    exact ⟨site, slot, first⟩
  · obtain ⟨_, kept, _, rate, _⟩ := sites called member
    exact ExitRateBelow.of_prefix early kept below _ rate

/-- An Electra epoch calls the exit queue only in its registry updates.

Each queue trace, coverage and append of those updates is also one of the whole epoch. -/
private theorem epoch_registry_cut {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) (early : fork < .glamsterdam)
    (ok : processEpoch config checks s = .ok t) :
    ∃ rewarded registered, processRegistryUpdates config rewarded = .ok registered ∧
      rewarded.slot = s.slot ∧ rewarded.validators = s.validators ∧
      ∀ calls : List (IndexedDepartureCall preset config),
        DepartureQueueTrace (rewarded.earliestExitEpoch electra)
          (rewarded.exitBalanceToConsume electra) (calls.map (·.call))
          (registered.earliestExitEpoch electra) (registered.exitBalanceToConsume electra) →
        DepartureCoverage rewarded registered calls →
        PartialsAppended electra rewarded registered calls →
        DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
          (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
        DepartureCoverage s t calls ∧ PartialsAppended electra s t calls := by
  -- Cut the schedule at registry updates, the only stage that calls the exit queue.
  obtain ⟨rewarded, registered, head, entriesOk, tail⟩ := processEpoch_registryCut ok
  -- The stages before registry updates keep the slot, the registry and both queues.
  have headKept : rewarded.slot = s.slot ∧ rewarded.validators = s.validators ∧
      departureQueues electra rewarded = departureQueues electra s := by
    apply head.transport (fun a b => b.slot = a.slot ∧ b.validators = a.validators ∧
        departureQueues electra b = departureQueues electra a) (fun _ => ⟨rfl, rfl, rfl⟩)
      (by
        intro _ _ _ one two
        exact ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.trans one.2.2⟩)
    intro k member a b computed
    have edge := EpochStage.action_cases.mp computed
    have other : k ≠ .registry := by rintro rfl; simp at member
    exact ⟨edge.slot_eq, edge.validators_eq ⟨other, by rintro rfl; simp at member,
      by rintro rfl; simp at member⟩, epochStage_departureQueues electra early edge other⟩
  -- The stages after it keep both queues and assign no exit.
  have tailKept : departureQueues electra t = departureQueues electra registered ∧
      DepartureCoverage (config := config) registered t [] ∧ RegistryLifecycle registered t := by
    apply tail.transport (fun a b => departureQueues electra b = departureQueues electra a ∧
        DepartureCoverage (config := config) a b [] ∧ RegistryLifecycle a b)
      (fun _ => ⟨rfl, .of_data rfl, .refl _⟩)
      (by
        intro _ _ _ one two
        exact ⟨two.1.trans one.1, one.2.1.suffix_of_empty two.2.1 one.2.2 two.2.2,
          one.2.2.trans two.2.2⟩)
    intro k member a b computed
    have edge := EpochStage.action_cases.mp computed
    have other : k ≠ .registry := by
      rintro rfl
      simp [EpochStage.middleStages, EpochStage.tailStages] at member
    exact ⟨epochStage_departureQueues electra early edge other, epochStage_coverage edge other⟩
  have registryLife := registryLifecycle_processRegistryUpdates entriesOk
  refine ⟨rewarded, registered, entriesOk, headKept.1, headKept.2.1, ?_⟩
  intro calls queued covered appended
  have firstEpoch := congrArg Prod.fst headKept.2.2
  have firstBalance := congrArg (fun q => q.2.1) headKept.2.2
  have lastEpoch := congrArg Prod.fst tailKept.1
  have lastBalance := congrArg (fun q => q.2.1) tailKept.1
  change rewarded.earliestExitEpoch electra = s.earliestExitEpoch electra at firstEpoch
  change rewarded.exitBalanceToConsume electra = s.exitBalanceToConsume electra at firstBalance
  change t.earliestExitEpoch electra = registered.earliestExitEpoch electra at lastEpoch
  change t.exitBalanceToConsume electra = registered.exitBalanceToConsume electra at lastBalance
  rw [firstEpoch, firstBalance] at queued
  rw [lastEpoch, lastBalance]
  refine ⟨queued, ?_,
    (appended.kept_left (congrArg (fun q => q.2.2.2.2) headKept.2.2)).kept_right
      (congrArg (fun q => q.2.2.2.2) tailKept.1)⟩
  intro i old next a b
  apply covered.suffix_of_empty tailKept.2.1 registryLife tailKept.2.2 i old next _ b
  simpa only [headKept.2.1] using a

/-- An Electra epoch spends departure capacity only in the registry's exit calls. -/
private theorem epoch_indexedTrace {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) (early : fork < .glamsterdam)
    (exitCap : Nat) (below : ExitRateBelow config exitCap s)
    (ok : processEpoch config checks s = .ok t) :
    ∃ calls : List (IndexedDepartureCall preset config),
      DepartureCallsFrom ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) calls ∧
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
      DepartureCoverage s t calls ∧ (∀ called ∈ calls,
        called.call.rate.toNat ≤ exitCap) ∧
      PartialsAppended electra s t calls := by
  obtain ⟨rewarded, registered, entriesOk, slot, same, cut⟩ := epoch_registry_cut electra early ok
  obtain ⟨activation, computed, entries⟩ :=
    processRegistryUpdates_ok_of_electra electra early entriesOk
  have exactEpoch := (computeActivationExitEpoch_ok_iff.mp computed).2
  have later : (getCurrentEpoch rewarded).toNat + preset.MAX_SEED_LOOKAHEAD.toNat <
      activation.toNat := by omega
  obtain ⟨calls, queued, covered, appended, sites⟩ :=
    registry_fold_exit_sites electra early later entries
  have belowRewarded : ExitRateBelow config exitCap rewarded :=
    ExitRateBelow.of_validators early (congrArg (·.data) same) slot below
  obtain ⟨firsts, rates⟩ := exit_sites_bounds early exitCap belowRewarded sites
  obtain ⟨trace, coverage, partials⟩ := cut calls queued covered appended
  refine ⟨calls, ?_, trace, coverage, rates, partials⟩
  simpa only [getCurrentEpoch, slot] using firsts

/-- Slot caching and increment preserve epoch charge coverage and its pre-update amounts. -/
private theorem slot_indexedTrace {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) (early : fork < .glamsterdam)
    (exitCap : Nat) (below : ExitRateBelow config exitCap s)
    (ok : advanceSlot config checks s = .ok t) :
    ∃ calls : List (IndexedDepartureCall preset config),
      DepartureCallsFrom ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) calls ∧
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
      DepartureCoverage s t calls ∧ (∀ called ∈ calls,
        called.call.rate.toNat ≤ exitCap) ∧
      PartialsAppended electra s t calls := by
  simp only [advanceSlot, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨_, _, cached, cache, advanced, advance, rfl⟩ := ok
  obtain ⟨_, rfl⟩ := processSlot_ok cache
  obtain ⟨_, advance⟩ | ⟨_, rfl⟩ := epochIfLast_cases advance
  · obtain ⟨calls, firsts, trace, covered, rates, appended⟩ :=
      epoch_indexedTrace electra early exitCap
        (ExitRateBelow.of_validators early (by rfl) (by rfl) below) advance
    exact ⟨calls, firsts, trace, covered, rates, appended⟩
  · exact ⟨[], by simp [DepartureCallsFrom], .nil _ _, .of_data rfl, by simp, .of_kept rfl⟩

/-- Record the input of a request that appended a pending consolidation. -/
private def consolidationRequestSites {fork : Fork} (electra : .pectra ≤ fork)
    (state after : BeaconState preset fork) : List (ForkedBeaconState preset) :=
  if (after.pendingConsolidations electra).data.size ≠
      (state.pendingConsolidations electra).data.size then [⟨fork, state⟩] else []

/-- Consolidation requests never spend the separate exit queue. -/
private theorem consolidationRequest_exitFrame {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {request : ConsolidationRequest}
    (ok : processConsolidationRequest config s electra request = .ok t) :
    t.earliestExitEpoch electra = s.earliestExitEpoch electra ∧
      t.exitBalanceToConsume electra = s.exitBalanceToConsume electra ∧
      (t.pendingPartialWithdrawals electra).data = (s.pendingPartialWithdrawals electra).data := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switched⟩ | ⟨i, v, j, _, _, called⟩
  · exact ⟨rfl, rfl, rfl⟩
  · have frame := switchToCompounding_departureQueues electra switched
    exact ⟨congrArg Prod.fst frame, congrArg (fun q => q.2.1) frame,
      congrArg (fun q => q.2.2.2.2) frame⟩
  · obtain ⟨run, rfl⟩ := queueConsolidation_steps called
    obtain ⟨_, written⟩ := setValidator_ok run.writtenOk
    unfold ConsolidationRun.result
    rw [written]
    exact ⟨rfl, rfl, rfl⟩

private theorem switchToCompounding_coverage {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {index : ValidatorIndex}
    (ok : switchToCompoundingValidator s electra index = .ok t) :
    DepartureCoverage (config := config) s t [] := by
  obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps ok
  have found := run.validatorOk
  have setAt := run.switchedOk
  rw [setValidator_eq_setValidatorAt] at setAt
  have covered := DepartureCoverage.setValidatorAt (config := config)
    (by rwa [← getValidator_eq_getValidatorAt] : getValidatorAt s index.toNat = .ok run.validator)
    setAt rfl
  apply covered.suffix
    (RegistryLifecycle.setValidator found run.switchedOk ⟨fun _ => rfl, fun _ => rfl⟩)
  intro i old next before after
  rw [queueExcessActiveBalance_validators run.queuedOk] at after
  cases Option.some.inj (before.symm.trans after)
  rfl

/-- A credential switch keeps the pending consolidations. -/
private theorem switchToCompounding_pendingConsolidations {fork : Fork}
    {s t : BeaconState preset fork} (electra : .pectra ≤ fork) {index : ValidatorIndex}
    (ok : switchToCompoundingValidator s electra index = .ok t) :
    (t.pendingConsolidations electra).data = (s.pendingConsolidations electra).data := by
  obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps ok
  obtain ⟨_, switched⟩ := setValidator_ok run.switchedOk
  obtain ⟨_, queued⟩ := queueExcessActiveBalance_writes run.queuedOk
  rw [SwitchToCompoundingValidatorRun.result, queued, switched]
  rfl

/-- An ignored request or credential switch records no site.

A request that appends a pending consolidation records its input. -/
private theorem consolidationRequest_sites_cases {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {request : ConsolidationRequest}
    (ok : processConsolidationRequest config s electra request = .ok t) :
    (consolidationRequestSites electra s t = [] ∧
      departureQueues electra t = departureQueues electra s ∧
      DepartureCoverage (config := config) s t []) ∨
    ∃ sourceIndex source targetIndex,
      consolidationRequestSites electra s t = [⟨fork, s⟩] ∧
      getValidator s sourceIndex = .ok source ∧
      queueConsolidation config s electra sourceIndex source targetIndex = .ok t := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switched⟩ |
    ⟨sourceIndex, source, targetIndex, _, accepted, queued⟩
  · exact .inl ⟨by simp [consolidationRequestSites], rfl, .of_data rfl⟩
  · have size := congrArg Array.size (switchToCompounding_pendingConsolidations electra switched)
    exact .inl ⟨by simp [consolidationRequestSites, size],
      switchToCompounding_departureQueues electra switched,
      switchToCompounding_coverage electra switched⟩
  · have grew : (t.pendingConsolidations electra).data.size ≠
        (s.pendingConsolidations electra).data.size := by
      obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
      obtain ⟨_, written⟩ := setValidator_ok run.writtenOk
      change run.pending.data.size ≠ (s.pendingConsolidations electra).data.size
      rw [appendWithinLimit_data run.pendingOk, Array.size_push, written]
      exact Nat.succ_ne_self _
    exact .inr ⟨sourceIndex, source, targetIndex, by simp [consolidationRequestSites, grew],
      getValidator_eq_ok_iff.mpr accepted.sourceAt, queued⟩

/-- Replay requests in order, retaining each actual consolidation queue input. -/
private def consolidationRequestsSites {fork : Fork} (config : Config) (electra : .pectra ≤ fork)
    (state : BeaconState preset fork) : List ConsolidationRequest →
      Except TransitionError (BeaconState preset fork × List (ForkedBeaconState preset))
  | [] => pure (state, [])
  | request :: rest => do
    let next ← processConsolidationRequest config state electra request
    let (last, later) ← consolidationRequestsSites config electra next rest
    return (last, consolidationRequestSites electra state next ++ later)

private theorem consolidationRequestsSites_result {fork : Fork}
    {electra : .pectra ≤ fork} {s t : BeaconState preset fork}
    {requests : List ConsolidationRequest}
    (ok : requests.foldlM (processConsolidationRequest config · electra ·) s = .ok t) :
    ∃ sites, consolidationRequestsSites config electra s requests = .ok (t, sites) := by
  induction requests generalizing s with
  | nil => cases ok; exact ⟨[], rfl⟩
  | cons request rest ih =>
    obtain ⟨next, stepped, remaining⟩ := bind_ok_iff.mp ok
    obtain ⟨sites, replayed⟩ := ih remaining
    exact ⟨consolidationRequestSites electra s next ++ sites, by
      simp only [consolidationRequestsSites, stepped, replayed, bind, Except.bind, pure,
        Except.pure]⟩

private theorem consolidationRequestsSites_indexedTrace_sites {fork : Fork}
    (electra : .pectra ≤ fork)
    (early : fork < .glamsterdam) {s t : BeaconState preset fork}
    {sites : List (ForkedBeaconState preset)} {requests : List ConsolidationRequest}
    (ok : consolidationRequestsSites config electra s requests = .ok (t, sites))
    (folded : requests.foldlM (processConsolidationRequest config · electra ·) s = .ok t)
    (cap : Nat)
    (rates : ∀ site ∈ sites, ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
      getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap) :
    ∃ calls : List (IndexedDepartureCall preset config),
      DepartureCallsFrom ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) calls ∧
      DepartureQueueTrace (s.earliestConsolidationEpoch electra)
        (s.consolidationBalanceToConsume electra) (calls.map (·.call))
        (t.earliestConsolidationEpoch electra) (t.consolidationBalanceToConsume electra) ∧
      DepartureCoverage s t calls ∧ (∀ called ∈ calls, called.call.rate.toNat ≤ cap) ∧
      ConsolidationCallSites preset config calls sites ∧ ∀ called ∈ calls, called.entry = none := by
  induction requests generalizing s sites with
  | nil =>
    cases ok
    exact ⟨[], by simp [DepartureCallsFrom], .nil _ _, DepartureCoverage.of_data rfl,
      by simp, by simp [ConsolidationCallSites], by simp⟩
  | cons request rest ih =>
    simp only [consolidationRequestsSites, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨middle, stepped, ⟨last, later⟩, replayed, rfl, rfl⟩ := ok
    obtain ⟨foldedMiddle, foldedStep, foldedRest⟩ := bind_ok_iff.mp folded
    have same := Except.ok.inj (foldedStep.symm.trans stepped)
    subst foldedMiddle
    obtain ⟨tailCalls, tailFrom, tail, tailCoverage, tailRates, tailSites, tailEntries⟩ :=
      ih replayed foldedRest
      (fun site mem h rate computed => rates site (List.mem_append_right _ mem) h rate computed)
    have epoch : getCurrentEpoch middle = getCurrentEpoch s := by
      simp only [getCurrentEpoch, (frame_processConsolidationRequest stepped).slot]
    rw [epoch] at tailFrom
    have tailLifecycle := RegistryLifecycle.foldlM
      (fun _ _ _ computed => registryLifecycle_processConsolidationRequest computed) foldedRest
    rcases consolidationRequest_sites_cases electra stepped with ⟨recorded, frame, coverage⟩ |
      ⟨sourceIndex, source, targetIndex, recorded, found, scheduled⟩
    · rw [recorded, List.nil_append]
      have epoch := congrArg (fun q => q.2.2.1) frame
      have balance := congrArg (fun q => q.2.2.2.1) frame
      change middle.earliestConsolidationEpoch electra = s.earliestConsolidationEpoch electra
        at epoch
      change middle.consolidationBalanceToConsume electra =
        s.consolidationBalanceToConsume electra at balance
      rw [epoch, balance] at tail
      exact ⟨tailCalls, tailFrom, tail, coverage.append_of_effectiveKept tailCoverage
        (registryLifecycle_processConsolidationRequest stepped) tailLifecycle
        (effectiveKept_consolidationRequest stepped), tailRates, tailSites, tailEntries⟩
    · rw [recorded] at rates ⊢
      obtain ⟨call, first, head, rate, firstOk, entry, covered⟩ :=
        queueConsolidation_indexedTrace_site electra found scheduled
      have coverage : DepartureCoverage s middle [call] :=
        DepartureCoverage.of_accessor early (by
          intro other old next before after unset assigned
          exact ⟨call, List.mem_singleton_self _,
            covered other old next before after unset assigned⟩)
      refine ⟨call :: tailCalls, ?_, head.append tail, ?_, ?_, ?_, ?_⟩
      · intro called member
        exact (List.mem_cons.mp member).elim (fun same => same ▸ first) (tailFrom called)
      · exact coverage.append_of_effectiveKept tailCoverage
          (registryLifecycle_processConsolidationRequest stepped) tailLifecycle
          (effectiveKept_consolidationRequest stepped)
      · intro called member
        rcases List.mem_cons.mp member with rfl | member
        · exact rates ⟨fork, s⟩ (by simp) electra called.call.rate rate
        · exact tailRates called member
      · intro called member
        rcases List.mem_cons.mp member with rfl | member
        · exact ⟨⟨fork, s⟩, by simp, firstOk, rate⟩
        · obtain ⟨site, present, paired⟩ := tailSites called member
          exact ⟨site, List.mem_append_right _ present, paired⟩
      · intro called member
        exact (List.mem_cons.mp member).elim (fun same => same ▸ entry) (tailEntries called)

/-- Deposit requests keep the registry, the activity and the effective balances. -/
private theorem depositRequests_sitePrefix {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {deposits : List DepositRequest}
    (ok : deposits.foldlM (processDepositRequest · electra ·) s = .ok t) : SitePrefix s t :=
  SitePrefix.fold
    (fun _ _ _ h => ⟨(frame_processDepositRequest h).registryGrows,
      activeStep_processDepositRequest h, effectiveKept_depositRequest h⟩) ok

/-- Withdrawal requests keep the registry, the activity and the effective balances. -/
private theorem withdrawalRequests_sitePrefix {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {requests : List WithdrawalRequest}
    (ok : requests.foldlM (processWithdrawalRequest config · electra ·) s = .ok t) :
    SitePrefix s t :=
  SitePrefix.fold
    (fun _ _ _ h => ⟨(frame_processWithdrawalRequest h).registryGrows,
      activeStep_processWithdrawalRequest h, effectiveKept_withdrawalRequest h⟩) ok

/-- Each request fold keeps the queues it does not use. -/
private theorem executionRequests_queueFrames {fork : Fork} (electra : .pectra ≤ fork)
    {s deposited withdrawn t : BeaconState preset fork}
    {deposits : List DepositRequest} {withdrawals : List WithdrawalRequest}
    {consolidations : List ConsolidationRequest}
    (depositedOk : deposits.foldlM (processDepositRequest · electra ·) s = .ok deposited)
    (withdrawnOk : withdrawals.foldlM (processWithdrawalRequest config · electra ·)
      deposited = .ok withdrawn)
    (consolidatedOk : consolidations.foldlM (processConsolidationRequest config · electra ·)
      withdrawn = .ok t) :
    departureQueues electra deposited = departureQueues electra s ∧
      ((departureQueues electra withdrawn).2.2.1, (departureQueues electra withdrawn).2.2.2.1) =
        ((departureQueues electra deposited).2.2.1, (departureQueues electra deposited).2.2.2.1) ∧
      t.earliestExitEpoch electra = withdrawn.earliestExitEpoch electra ∧
      t.exitBalanceToConsume electra = withdrawn.exitBalanceToConsume electra := by
  refine ⟨?_, ?_, ?_⟩
  · exact foldlM_ok_rel (fun a b => departureQueues electra b = departureQueues electra a)
      (fun _ => rfl) (fun one two => two.trans one)
      (fun _ _ _ ok => depositRequest_departureQueues electra ok) depositedOk
  · let queue (a : BeaconState preset fork) :=
      ((departureQueues electra a).2.2.1, (departureQueues electra a).2.2.2.1)
    exact foldlM_ok_rel (fun a b => queue b = queue a)
      (fun _ => rfl) (fun one two => two.trans one)
      (fun _ _ _ ok => withdrawalRequest_consolidationFrame electra ok) withdrawnOk
  · let queue (a : BeaconState preset fork) :=
      (a.earliestExitEpoch electra, a.exitBalanceToConsume electra)
    have kept : queue t = queue withdrawn := foldlM_ok_rel (fun a b => queue b = queue a)
      (fun _ => rfl) (fun one two => two.trans one)
      (fun _ _ _ ok =>
        let frame := consolidationRequest_exitFrame electra ok
        Prod.ext frame.1 frame.2.1) consolidatedOk
    exact ⟨congrArg Prod.fst kept, congrArg Prod.snd kept⟩

private theorem executionRequests_sites {fork : Fork} (electra : .pectra ≤ fork)
    (early : fork < .glamsterdam) {s deposited withdrawn t : BeaconState preset fork}
    {deposits : List DepositRequest} {withdrawals : List WithdrawalRequest}
    {consolidations : List ConsolidationRequest} {sites : List (ForkedBeaconState preset)}
    (depositedOk : deposits.foldlM (processDepositRequest · electra ·) s = .ok deposited)
    (withdrawnOk : withdrawals.foldlM (processWithdrawalRequest config · electra ·)
      deposited = .ok withdrawn)
    (consolidatedOk : consolidations.foldlM (processConsolidationRequest config · electra ·)
      withdrawn = .ok t)
    (replayed : consolidationRequestsSites config electra withdrawn consolidations =
      .ok (t, sites)) (cap : Nat)
    (rates : ∀ site ∈ sites, ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
      getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap) :
    ∃ exits cons : List (IndexedDepartureCall preset config),
      DepartureCallsFrom ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) cons ∧
      DepartureCoverage s t (exits ++ cons) ∧
      DepartureQueueTrace (deposited.earliestExitEpoch electra)
        (deposited.exitBalanceToConsume electra) (exits.map (·.call))
        (withdrawn.earliestExitEpoch electra) (withdrawn.exitBalanceToConsume electra) ∧
      DepartureQueueTrace (withdrawn.earliestConsolidationEpoch electra)
        (withdrawn.consolidationBalanceToConsume electra) (cons.map (·.call))
        (t.earliestConsolidationEpoch electra) (t.consolidationBalanceToConsume electra) ∧
      PartialsAppended electra s t exits ∧
      (∀ called ∈ cons, called.entry = none) ∧
      (∀ called ∈ cons, called.call.rate.toNat ≤ cap) ∧
      ConsolidationCallSites preset config cons sites ∧
      ∀ called ∈ exits, ∃ site : BeaconState preset fork,
        SitePrefix s site ∧ site.slot = s.slot ∧
        exitChurnLimit config site = .ok called.call.rate ∧
        computeActivationExitEpoch preset (getCurrentEpoch site) = .ok called.call.first := by
  obtain ⟨exits, exitTrace, exitCoverage, appended, exitSites⟩ :=
    withdrawal_fold_exit_sites electra early withdrawnOk
  obtain ⟨cons, consFrom, consTrace, consCoverage, consRates, consSites, consEntries⟩ :=
    consolidationRequestsSites_indexedTrace_sites electra early replayed consolidatedOk cap rates
  have depositData : deposited.validators = s.validators :=
    foldlM_ok_invariant (fun t => t.validators = s.validators)
      (fun _ _ _ kept ok => (processDepositRequest_ok ok).2.1.trans kept) rfl depositedOk
  have depositPrefix : SitePrefix s deposited := depositRequests_sitePrefix electra depositedOk
  have withdrawnPrefix : SitePrefix deposited withdrawn :=
    withdrawalRequests_sitePrefix electra withdrawnOk
  have withdrawnEpoch : getCurrentEpoch withdrawn = getCurrentEpoch s := by
    simp only [getCurrentEpoch, withdrawnPrefix.active.1, depositPrefix.active.1]
  rw [withdrawnEpoch] at consFrom
  have coverage := exitCoverage.append_of_effectiveKept consCoverage
    (RegistryLifecycle.foldlM
      (fun _ _ _ ok => registryLifecycle_processWithdrawalRequest ok) withdrawnOk)
    (RegistryLifecycle.foldlM
      (fun _ _ _ ok => registryLifecycle_processConsolidationRequest ok) consolidatedOk)
    withdrawnPrefix.effective
  have depositedKept := congrArg (fun q => q.2.2.2.2)
    (foldlM_ok_invariant (fun t => departureQueues electra t = departureQueues electra s)
      (fun _ _ _ kept ok => (depositRequest_departureQueues electra ok).trans kept) rfl depositedOk)
  have consolidatedKept : (t.pendingPartialWithdrawals electra).data =
      (withdrawn.pendingPartialWithdrawals electra).data :=
    foldlM_ok_invariant (fun t => (t.pendingPartialWithdrawals electra).data =
        (withdrawn.pendingPartialWithdrawals electra).data)
      (fun _ _ _ kept ok => (consolidationRequest_exitFrame electra ok).2.2.trans kept) rfl
      consolidatedOk
  refine ⟨exits, cons, consFrom, ?_, exitTrace, consTrace,
    (appended.kept_left depositedKept).kept_right consolidatedKept,
    consEntries, consRates, consSites, ?_⟩
  · intro i old next before after
    apply coverage i old next _ after
    simpa only [depositData] using before
  · intro called member
    obtain ⟨site, kept, slot, rate, first⟩ := exitSites called member
    exact ⟨site, depositPrefix.trans kept, slot.trans depositPrefix.active.1, rate, first⟩

private theorem executionRequests_coverage_sites {fork : Fork} (electra : .pectra ≤ fork)
    (early : fork < .glamsterdam) {s deposited withdrawn t : BeaconState preset fork}
    {deposits : List DepositRequest} {withdrawals : List WithdrawalRequest}
    {consolidations : List ConsolidationRequest} {sites : List (ForkedBeaconState preset)}
    (depositedOk : deposits.foldlM (processDepositRequest · electra ·) s = .ok deposited)
    (withdrawnOk : withdrawals.foldlM (processWithdrawalRequest config · electra ·)
      deposited = .ok withdrawn)
    (consolidatedOk : consolidations.foldlM (processConsolidationRequest config · electra ·)
      withdrawn = .ok t)
    (replayed : consolidationRequestsSites config electra withdrawn consolidations =
      .ok (t, sites)) (cap exitCap : Nat)
    (below : ExitRateBelow config exitCap s)
    (rates : ∀ site ∈ sites, ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
      getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap) :
    ∃ exits consolidations : List (IndexedDepartureCall preset config),
      DepartureCallsFrom ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
        (exits ++ consolidations) ∧
      DepartureCoverage s t (exits ++ consolidations) ∧
      DepartureQueueTrace (deposited.earliestExitEpoch electra)
        (deposited.exitBalanceToConsume electra) (exits.map (·.call))
        (withdrawn.earliestExitEpoch electra) (withdrawn.exitBalanceToConsume electra) ∧
      DepartureQueueTrace (withdrawn.earliestConsolidationEpoch electra)
        (withdrawn.consolidationBalanceToConsume electra) (consolidations.map (·.call))
        (t.earliestConsolidationEpoch electra) (t.consolidationBalanceToConsume electra) ∧
      (∀ called ∈ exits,
        called.call.rate.toNat ≤ exitCap) ∧
      (∀ called ∈ consolidations, called.call.rate.toNat ≤ cap) ∧
      ConsolidationCallSites preset config consolidations sites ∧
      PartialsAppended electra s t exits ∧ ∀ called ∈ consolidations, called.entry = none := by
  obtain ⟨exits, consolidations, consFrom, coverage, exitTrace, consolidationTrace,
    appended, consEntries, consRates, consSites, exitSites⟩ :=
    executionRequests_sites electra early depositedOk withdrawnOk consolidatedOk replayed cap rates
  obtain ⟨exitsFrom, exitRates⟩ := exit_sites_bounds early exitCap below exitSites
  exact ⟨exits, consolidations, exitsFrom.append consFrom, coverage, exitTrace, consolidationTrace,
    exitRates, consRates, consSites, appended, consEntries⟩

/-- The block prefix keeps the registry and records exit calls in queue order. -/
private structure BlockExitSites (config : Config) {fork : Fork} (electra : .pectra ≤ fork)
    (s t : BeaconState preset fork) : Prop where
  lifecycle : RegistryLifecycle s t
  kept : SitePrefix s t
  consolidation : (departureQueues electra t).2.2 = (departureQueues electra s).2.2
  calls : ∃ calls : List (IndexedDepartureCall preset config),
    DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
      (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
    DepartureCoverage s t calls ∧ PartialsAppended electra s t calls ∧
    ∀ called ∈ calls, ∃ site : BeaconState preset fork,
      SitePrefix s site ∧ site.slot = s.slot ∧
      exitChurnLimit config site = .ok called.call.rate ∧
      computeActivationExitEpoch preset (getCurrentEpoch site) = .ok called.call.first

private theorem BlockExitSites.of_queues {fork : Fork} {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} (life : RegistryLifecycle s t) (kept : SitePrefix s t)
    (coverage : DepartureCoverage (config := config) s t [])
    (queues : departureQueues electra t = departureQueues electra s) :
    BlockExitSites config electra s t := by
  refine ⟨life, kept, congrArg (·.2.2) queues, [], ?_, coverage,
    .of_kept (congrArg (·.2.2.2.2) queues), by simp⟩
  have epoch := congrArg Prod.fst queues
  have balance := congrArg (·.2.1) queues
  change t.earliestExitEpoch electra = s.earliestExitEpoch electra at epoch
  change t.exitBalanceToConsume electra = s.exitBalanceToConsume electra at balance
  rw [epoch, balance]
  exact .nil _ _

private theorem BlockExitSites.refl {fork : Fork} {electra : .pectra ≤ fork}
    (s : BeaconState preset fork) : BlockExitSites config electra s s :=
  .of_queues (.refl s) (.refl s) (.of_data rfl) rfl

private theorem BlockExitSites.trans {fork : Fork} {electra : .pectra ≤ fork}
    {s t u : BeaconState preset fork}
    (one : BlockExitSites config electra s t) (two : BlockExitSites config electra t u) :
    BlockExitSites config electra s u := by
  obtain ⟨first, firstTrace, firstCoverage, firstAppended, firstSites⟩ := one.calls
  obtain ⟨later, laterTrace, laterCoverage, laterAppended, laterSites⟩ := two.calls
  refine ⟨one.lifecycle.trans two.lifecycle, one.kept.trans two.kept,
    two.consolidation.trans one.consolidation, first ++ later, ?_,
    firstCoverage.append_of_effectiveKept laterCoverage one.lifecycle two.lifecycle
      one.kept.effective, firstAppended.append laterAppended, ?_⟩
  · simpa only [List.map_append] using firstTrace.append laterTrace
  · intro called member
    rcases List.mem_append.mp member with member | member
    · exact firstSites called member
    · obtain ⟨site, kept, slot, rate, first⟩ := laterSites called member
      exact ⟨site, one.kept.trans kept, slot.trans one.kept.active.1, rate, first⟩

private theorem BlockExitSites.slash {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) (early : fork < .glamsterdam) {index : ValidatorIndex}
    {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config s index whistleblower = .ok t) :
    BlockExitSites config electra s t := by
  obtain ⟨calls, trace, coverage, appended, read⟩ := slashing_exit_site electra early ok
  exact ⟨registryLifecycle_slashValidator ok,
    ⟨(frame_slashValidator ok).registryGrows, activeStep_slashValidator ok,
      effectiveKept_slash ok⟩, slashing_consolidationFrame electra ok,
    calls, trace, coverage, appended, fun called member => ⟨s, .refl s, rfl, read called member⟩⟩

/-- Slashings and exits record calls, and each other operation preserves both departure queues. -/
private theorem blockExitSitesLaws {fork : Fork} (electra : .pectra ≤ fork)
    (early : fork < .glamsterdam) :
    BlockPreRequestLaws (preset := preset) config checks (BlockExitSites config electra) := by
  let sites := sitePrefixPreRequestLaws (preset := preset) (config := config)
    (checks := checks) (fork := fork)
  let life := (registryLifecycleBlockLaws (preset := preset) (config := config)
    (checks := checks) (fork := fork)).toBlockPreRequestLaws
  exact {
    refl := BlockExitSites.refl
    trans := fun one two => one.trans two
    proposerSlashing := fun ok =>
      BlockExitSites.slash electra early (slashValidator_of_processProposerSlashing ok)
    attesterSlashing := fun ok =>
      foldlM_slashIfSlashable_rel (BlockExitSites config electra) BlockExitSites.refl
        (fun one two => one.trans two)
        (fun _ _ slashed => BlockExitSites.slash electra early slashed)
        (foldlM_slashIfSlashable_of_processAttesterSlashing ok)
    attestation := fun ok =>
      .of_queues (registryLifecycle_processAttestation ok) (sites.attestation ok)
        (.of_data (congrArg (·.data) (processAttestation_registry ok).1))
        (attestation_departureQueues electra ok)
    deposit := fun ok =>
      .of_queues (registryLifecycle_processDeposit ok) (sites.deposit ok)
        (deposit_coverage electra ok) (deposit_departureQueues electra ok)
    initiateValidatorExit := fun ok => by
      obtain ⟨calls, trace, appended, read, coverage⟩ := initiate_exit_site electra ok
      exact ⟨registryLifecycle_initiateValidatorExit ok, sites.initiateValidatorExit ok,
        initiateExit_consolidationFrame electra ok, calls, trace,
        .of_accessor early coverage, appended,
        fun called member => ⟨_, .refl _, rfl, read called member⟩⟩
    setValidatorAt := fun found written bls credentials =>
      .of_queues (life.setValidatorAt found written bls credentials)
        (sites.setValidatorAt found written bls credentials)
        (.setValidatorAt found written (by rw [credentials]))
        (departureQueues_setValidatorAt electra written) }

/-- The block prefix reaches execution requests before any consolidation queue call. -/
private def blockConsolidationSites {fork : Fork} (config : Config) (checks : SignatureChecks)
    (engine : ExecutionEngine preset fork) (state : BeaconState preset fork)
    (block : BeaconBlock preset fork) :
    Except TransitionError (List (ForkedBeaconState preset)) := do
  if electra : .pectra ≤ fork ∧ fork < .glamsterdam then
    have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) electra.1
    have before : fork < .hegota := Nat.lt_trans electra.2 (by decide)
    let parentSlot := state.latestBlockHeader.slot
    let state ← processBlockHeader state block
    let state ← processBlockExecution config checks engine state block.body bellatrix
    let state ← processRandao config checks state block.body
    let state ← processEth1Data before state block.body
    let expected ← expectedDepositCount state before
    let deposits := (block.body.deposits before).data
    ensure (deposits.size = expected) (.wrongDepositCount deposits.size expected)
    let state ← block.body.proposerSlashings.data.foldlM
      (processProposerSlashing config checks) state
    let state ← block.body.attesterSlashings.data.foldlM
      (processAttesterSlashing config checks) state
    let state ← block.body.attestations.data.foldlM
      (processAttestation config checks · parentSlot ·) state
    let state ← deposits.foldlM (processDeposit config checks before) state
    let state ← block.body.voluntaryExits.data.foldlM (processVoluntaryExit config checks) state
    let state ← processBlsToExecutionChanges config checks state block.body
    let requests := block.body.executionRequests electra
    let state ← requests.deposits.data.foldlM (processDepositRequest · electra.1 ·) state
    let state ← requests.withdrawals.data.foldlM
      (processWithdrawalRequest config · electra.1 ·) state
    return (← consolidationRequestsSites config electra.1 state
      requests.consolidations.data.toList).2
  else return []

/-- The number of queued partial withdrawals that a block reads.

Its withdrawals are those that the state after its header expects, from Capella on. -/
private def blockPartialsTaken {fork : Fork} (state : BeaconState preset fork)
    (block : BeaconBlock preset fork) : Nat :=
  if capella : .shapella ≤ fork then
    (((processBlockHeader state block >>= (getExpectedWithdrawals · capella)).toOption).map
      (·.processedPartialWithdrawalsCount.toNat)).getD 0
  else 0

private theorem block_indexedTrace_sites {fork : Fork} (electra : .pectra ≤ fork)
    (early : fork < .glamsterdam) {engine : ExecutionEngine preset fork}
    {s t : BeaconState preset fork} {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine s block = .ok t) (cap exitCap : Nat)
    (below : ExitRateBelow config exitCap s)
    (rates : ∀ sites, blockConsolidationSites config checks engine s block = .ok sites →
      ∀ site ∈ sites, ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap) :
    ∃ sites, blockConsolidationSites config checks engine s block = .ok sites ∧
    ∃ exits consolidations : List (IndexedDepartureCall preset config),
      DepartureCallsFrom ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
        (exits ++ consolidations) ∧
      DepartureCoverage s t (exits ++ consolidations) ∧
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (exits.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
      DepartureQueueTrace (s.earliestConsolidationEpoch electra)
        (s.consolidationBalanceToConsume electra) (consolidations.map (·.call))
        (t.earliestConsolidationEpoch electra) (t.consolidationBalanceToConsume electra) ∧
      (∀ called ∈ exits,
        called.call.rate.toNat ≤ exitCap) ∧
      (∀ called ∈ consolidations, called.call.rate.toNat ≤ cap) ∧
      ConsolidationCallSites preset config consolidations sites ∧
      (∀ called ∈ consolidations, called.entry = none) ∧
      blockPartialsTaken s block ≤ (s.pendingPartialWithdrawals electra).data.size ∧
      (t.pendingPartialWithdrawals electra).data.toList =
        (s.pendingPartialWithdrawals electra).data.toList.drop (blockPartialsTaken s block) ++
          exits.filterMap (·.entry) := by
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) electra
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) electra
  have before : fork < .hegota := Nat.lt_trans early (by decide)
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt early
  obtain ⟨voted, operated, started, operatedOk, headData, tailData, tailFrame⟩ :=
    block_departure_parts electra early ok
  obtain ⟨parented, headed, executed, revealed, paidOk, headedOk, executedOk, revealedOk,
    votedOk⟩ := started
  simp only [notGloas, bellatrix, before, ↓reduceDIte, pure, Except.pure,
    Except.ok.injEq] at paidOk executedOk votedOk
  subst paidOk
  obtain ⟨expected, proposed, attested, votedAtt, deposited, exited, changed, expectedOk,
    count, proposedOk, attestedOk, votedAttOk, depositedOk, exitedOk, changedOk, requestsOk⟩ :=
    processOperations_preGloas_folds early operatedOk
  rw [dite_eq_left electra] at requestsOk
  have requestsLife := registryLifecycle_processExecutionRequests requestsOk
  obtain ⟨requested, withdrawn, requestedOk, withdrawnOk, consolidatedOk⟩ :=
    processExecutionRequests_folds requestsOk
  obtain ⟨sites, replayed⟩ := consolidationRequestsSites_result consolidatedOk
  have ensured : ensure ((block.body.deposits before).data.size = expected)
      (TransitionError.wrongDepositCount (block.body.deposits before).data.size expected) =
        .ok () := ensure_ok_iff.mpr count
  -- The replay reaches the same withdrawal output before recording consolidation sites.
  have recorded : blockConsolidationSites config checks engine s block = .ok sites := by
    rw [blockConsolidationSites, dite_eq_left ⟨electra, early⟩]
    simp only [headedOk, executedOk, revealedOk, votedOk, expectedOk, ensured,
      ← Array.foldlM_toList, proposedOk, attestedOk, votedAttOk, depositedOk, exitedOk,
      changedOk, requestedOk, withdrawnOk, replayed, pure, Except.pure, bind, Except.bind]
  have belowVoted : ExitRateBelow config exitCap voted :=
    ExitRateBelow.of_prefix early (blockHead_sitePrefix headedOk executedOk revealedOk votedOk)
      below
  have prefixSites := (blockExitSitesLaws electra early).preRequests
    proposedOk attestedOk votedAttOk depositedOk exitedOk changedOk
  have belowChanged : ExitRateBelow config exitCap changed :=
    ExitRateBelow.of_prefix early prefixSites.kept belowVoted
  obtain ⟨first, firstTrace, firstCoverage, firstAppended, firstSites⟩ := prefixSites.calls
  obtain ⟨firstFrom, firstRates⟩ := exit_sites_bounds early exitCap belowVoted firstSites
  obtain ⟨exits, consolidations, requestsFrom, covered, exitTrace, consolidationTrace,
    exitRates, consolidationRates, consolidationSites, requestsAppended, consolidationEntries⟩ :=
    executionRequests_coverage_sites electra early requestedOk withdrawnOk consolidatedOk
      replayed cap exitCap belowChanged (rates sites recorded)
  have headSlot : voted.slot = s.slot :=
    (frame_processEth1Data votedOk).slot.trans
      ((frame_processRandao revealedOk).slot.trans
        ((frame_processBlockExecution executedOk).slot.trans
          (frame_processBlockHeader headedOk).slot))
  have prefixSlot : changed.slot = voted.slot := prefixSites.kept.active.1
  have headEpoch : getCurrentEpoch voted = getCurrentEpoch s := by
    simp only [getCurrentEpoch, headSlot]
  have prefixEpoch : getCurrentEpoch changed = getCurrentEpoch s := by
    simp only [getCurrentEpoch, prefixSlot, headSlot]
  rw [headEpoch] at firstFrom
  rw [prefixEpoch] at requestsFrom
  obtain ⟨requestedFrame, withdrawnFrame, operatedFrame⟩ :=
    executionRequests_queueFrames electra requestedOk withdrawnOk consolidatedOk
  obtain ⟨planned, plannedOk, executedFrame⟩ :=
    ((blockExecution_departureQueues electra executedOk).resolve_right
      fun ⟨g, _⟩ => Nat.not_le_of_lt early g).2
  have headFrame := blockHead_departureQueues electra headedOk executedFrame revealedOk votedOk
  have taken : blockPartialsTaken s block = planned.processedPartialWithdrawalsCount.toNat := by
    simp [blockPartialsTaken, capella, headedOk, plannedOk, Except.toOption, bind, Except.bind]
  have headQueue :
      headed.pendingPartialWithdrawals electra = s.pendingPartialWithdrawals electra := by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headedOk
    rfl
  have operatedCoverage : DepartureCoverage voted operated
      ((first ++ exits) ++ consolidations) := by
    simpa only [List.append_assoc] using
      firstCoverage.append_of_effectiveKept covered prefixSites.lifecycle requestsLife
        prefixSites.kept.effective
  refine ⟨sites, recorded, first ++ exits, consolidations, ?_, ?_, ?_, ?_, ?_, consolidationRates,
    consolidationSites, consolidationEntries, ?_, ?_⟩
  · simpa only [List.append_assoc] using firstFrom.append requestsFrom
  · intro i old next a b
    apply operatedCoverage i old next
    · simpa only [headData] using a
    · simpa only [tailData] using b
  · have requestedEpoch := congrArg Prod.fst requestedFrame
    have requestedBalance := congrArg (fun q => q.2.1) requestedFrame
    change requested.earliestExitEpoch electra = changed.earliestExitEpoch electra
      at requestedEpoch
    change requested.exitBalanceToConsume electra = changed.exitBalanceToConsume electra
      at requestedBalance
    rw [requestedEpoch, requestedBalance] at exitTrace
    have linked := firstTrace.append exitTrace
    have firstEpoch := congrArg Prod.fst headFrame
    have firstBalance := congrArg (fun q => q.2.1) headFrame
    have lastEpoch := congrArg Prod.fst tailFrame
    have lastBalance := congrArg (fun q => q.2.1) tailFrame
    change voted.earliestExitEpoch electra = s.earliestExitEpoch electra at firstEpoch
    change voted.exitBalanceToConsume electra = s.exitBalanceToConsume electra at firstBalance
    change t.earliestExitEpoch electra = operated.earliestExitEpoch electra at lastEpoch
    change t.exitBalanceToConsume electra = operated.exitBalanceToConsume electra at lastBalance
    rw [firstEpoch, firstBalance] at linked
    rw [List.map_append, lastEpoch, lastBalance, operatedFrame.1, operatedFrame.2]
    exact linked
  · have initial := withdrawnFrame.trans
      ((congrArg (fun q => (q.2.2.1, q.2.2.2.1)) requestedFrame).trans
        ((congrArg (fun p => (p.1, p.2.1)) prefixSites.consolidation).trans
          (congrArg (fun q => (q.2.2.1, q.2.2.2.1)) headFrame)))
    have firstEpoch := congrArg Prod.fst initial
    have firstBalance := congrArg Prod.snd initial
    have lastEpoch := congrArg (fun q => q.2.2.1) tailFrame
    have lastBalance := congrArg (fun q => q.2.2.2.1) tailFrame
    change withdrawn.earliestConsolidationEpoch electra = s.earliestConsolidationEpoch electra
      at firstEpoch
    change withdrawn.consolidationBalanceToConsume electra = s.consolidationBalanceToConsume electra
      at firstBalance
    change t.earliestConsolidationEpoch electra = operated.earliestConsolidationEpoch electra
      at lastEpoch
    change t.consolidationBalanceToConsume electra = operated.consolidationBalanceToConsume electra
      at lastBalance
    rw [firstEpoch, firstBalance] at consolidationTrace
    rw [lastEpoch, lastBalance]
    exact consolidationTrace
  · intro called member
    exact (List.mem_append.mp member).elim (firstRates called) (exitRates called)
  · rw [taken, ← headQueue]
    exact (getExpectedWithdrawals_bounds plannedOk).2.2.1 electra
  · have last := congrArg (fun q => q.2.2.2.2.toList) tailFrame
    have head := congrArg (fun q => q.2.2.2.2.toList) headFrame
    change (t.pendingPartialWithdrawals electra).data.toList =
      (operated.pendingPartialWithdrawals electra).data.toList at last
    change (voted.pendingPartialWithdrawals electra).data.toList =
      ((s.pendingPartialWithdrawals electra).data.extract
        planned.processedPartialWithdrawalsCount.toNat
        (s.pendingPartialWithdrawals electra).data.size).toList at head
    rw [last, requestsAppended, firstAppended, head, taken, List.filterMap_append,
      List.append_assoc]
    simp

/-- The states at which a block reads the consolidation churn limit, in order. -/
@[no_expose] def _root_.EthLib.Consensus.Step.consolidationSites {x y : ForkedBeaconState preset}
    (step : Step config checks x y) : List (ForkedBeaconState preset) :=
  match step with
  | .slot _ => []
  | .block engine signed _ _ =>
    ((blockConsolidationSites config checks engine x.state signed.message).toOption).getD []

/-- The states at which the blocks of a run read the consolidation churn limit, in order. -/
def _root_.EthLib.Consensus.Run.consolidationSites {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → List (ForkedBeaconState preset)
  | _, .nil => []
  | _, .snoc pre step => pre.consolidationSites ++ step.consolidationSites

/-- The number of queued partial withdrawals that a step reads. -/
private def _root_.EthLib.Consensus.Step.partialsTaken {x y : ForkedBeaconState preset}
    (step : Step config checks x y) : Nat :=
  match step with
  | .slot _ => 0
  | .block _ signed _ _ => blockPartialsTaken x.state signed.message

/-- The number of queued partial withdrawals that the steps of a run read. -/
private def _root_.EthLib.Consensus.Run.partialsTaken {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → Nat
  | _, .nil => 0
  | _, .snoc pre step => pre.partialsTaken + step.partialsTaken

/-- The queued partial withdrawals that a step reads: the front of the queue at its start.

A block reads them after its header, which keeps the queue. -/
private def _root_.EthLib.Consensus.Step.partialsRemoved {x y : ForkedBeaconState preset}
    (step : Step config checks x y) : List PendingPartialWithdrawal :=
  if electra : .pectra ≤ x.fork then
    (x.state.pendingPartialWithdrawals electra).data.toList.take step.partialsTaken
  else []

/-- The queued partial withdrawals that the steps of a run read, in order. -/
private def _root_.EthLib.Consensus.Run.partialsRemoved {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → List PendingPartialWithdrawal
  | _, .nil => []
  | _, .snoc pre step => pre.partialsRemoved ++ step.partialsRemoved

/-- The consolidation sites of two runs in turn are those of the first, then the second. -/
private theorem _root_.EthLib.Consensus.Run.consolidationSites_append
    {a b c : ForkedBeaconState preset} (one : Run config checks a b)
    (two : Run config checks b c) :
    (one.append two).consolidationSites = one.consolidationSites ++ two.consolidationSites := by
  induction two with
  | nil => simp [Run.append, Run.consolidationSites]
  | snoc two step ih => simp only [Run.append, Run.consolidationSites, ih, List.append_assoc]

/-- A request that grows the pending consolidations records its input state as a site. -/
private theorem consolidationRequestsSites_mem {fork : Fork} (electra : .pectra ≤ fork)
    {s mid next last : BeaconState preset fork} {sites : List (ForkedBeaconState preset)}
    {pre rest : List ConsolidationRequest} {request : ConsolidationRequest}
    (ok : consolidationRequestsSites config electra s (pre ++ request :: rest) =
      .ok (last, sites))
    (reached : pre.foldlM (processConsolidationRequest config · electra ·) s = .ok mid)
    (stepped : processConsolidationRequest config mid electra request = .ok next)
    (grows : (next.pendingConsolidations electra).data.size ≠
      (mid.pendingConsolidations electra).data.size) :
    (⟨fork, mid⟩ : ForkedBeaconState preset) ∈ sites := by
  induction pre generalizing s sites last with
  | nil =>
    cases reached
    simp only [List.nil_append, consolidationRequestsSites, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨recorded, ran, ⟨_, _⟩, _, _, rfl⟩ := ok
    have same := Except.ok.inj (ran.symm.trans stepped)
    subst next
    simp [consolidationRequestSites, grows]
  | cons head tail ih =>
    simp only [List.cons_append, consolidationRequestsSites, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨middle, headOk, ⟨_, later⟩, replayed, _, rfl⟩ := ok
    simp only [List.foldlM_cons, headOk, bind, Except.bind] at reached
    exact List.mem_append_right _ (ih replayed reached)

/-- Only a consolidation request that schedules its source moves the consolidation queue.

Each other block operation keeps the consolidation epoch and balance of the queue. -/
theorem consolidationQueue_dispatch {fork : Fork} (electra : .pectra ≤ fork)
    (early : fork < .glamsterdam) {s t : BeaconState preset fork} :
    let Kept := t.earliestConsolidationEpoch electra = s.earliestConsolidationEpoch electra ∧
      t.consolidationBalanceToConsume electra = s.consolidationBalanceToConsume electra
    ((∃ (engine : ExecutionEngine preset fork) (block : BeaconBlock preset fork),
        OperationsInput config checks engine s block t) → Kept) ∧
    ((∃ slashing, processProposerSlashing config checks s slashing = .ok t) → Kept) ∧
    ((∃ slashing, processAttesterSlashing config checks s slashing = .ok t) → Kept) ∧
    ((∃ parentSlot attestation,
        processAttestation config checks s parentSlot attestation = .ok t) → Kept) ∧
    ((∃ (before : fork < .hegota) (deposit : Deposit),
        processDeposit config checks before s deposit = .ok t) → Kept) ∧
    ((∃ exit, processVoluntaryExit config checks s exit = .ok t) → Kept) ∧
    ((∃ change, processBlsToExecutionChange config checks s change = .ok t) → Kept) ∧
    ((∃ request, processDepositRequest s electra request = .ok t) → Kept) ∧
    ((∃ request, processWithdrawalRequest config s electra request = .ok t) → Kept) ∧
    ((∃ (altair : .altair ≤ fork) (aggregate : SyncAggregate preset),
        processSyncAggregate config checks s altair aggregate = .ok t) → Kept) ∧
    -- A request returns its state, switches credentials, or schedules its source.
    (∀ request, processConsolidationRequest config s electra request = .ok t →
      t = s ∨ (∃ index, switchToCompoundingValidator s electra index = .ok t) ∨
        ∃ (sourceIndex targetIndex : ValidatorIndex) (source : Validator),
          getValidator s sourceIndex = .ok source ∧
          queueConsolidation config s electra sourceIndex source targetIndex = .ok t) ∧
    -- A credential switch keeps the queue.
    (∀ index, switchToCompoundingValidator s electra index = .ok t → Kept) ∧
    -- A scheduled source always makes one queue call.
    (∀ (sourceIndex targetIndex : ValidatorIndex) (source : Validator),
      queueConsolidation config s electra sourceIndex source targetIndex = .ok t →
      ∃ call : DepartureQueueCall,
        call.amount = source.effectiveBalance ∧
        -- The call reads its input and churn rate before the request.
        call.earliest = s.earliestConsolidationEpoch electra ∧
        call.available = s.consolidationBalanceToConsume electra ∧
        call.epoch = t.earliestConsolidationEpoch electra ∧
        call.left = t.consolidationBalanceToConsume electra ∧
        getConsolidationChurnLimit config s = .ok call.rate ∧
        computeActivationExitEpoch preset (getCurrentEpoch s) = .ok call.first ∧
        ∃ next, getValidator t sourceIndex = .ok next ∧ next.exitEpoch = call.epoch) := by
  intro Kept
  -- Each frame below equates the consolidation part of the departure queues.
  have kept (frame : (departureQueues electra t).2.2 = (departureQueues electra s).2.2) :
      Kept := ⟨congrArg Prod.fst frame, congrArg (fun q => q.2.1) frame⟩
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) electra
  have before : fork < .hegota := Nat.lt_trans early (by decide)
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt early
  refine ⟨?_, fun ⟨_, ok⟩ => kept (proposerSlashing_consolidationFrame electra ok),
    fun ⟨_, ok⟩ => kept (attesterSlashing_consolidationFrame electra ok),
    fun ⟨_, _, ok⟩ => kept (congrArg (·.2.2) (attestation_departureQueues electra ok)),
    fun ⟨_, _, ok⟩ => kept (congrArg (·.2.2) (deposit_departureQueues electra ok)),
    fun ⟨_, ok⟩ => kept (initiateExit_consolidationFrame electra
      (processVoluntaryExit_initiates ok)),
    fun ⟨_, ok⟩ => kept (congrArg (·.2.2) (credentials_departureQueues electra ok)),
    fun ⟨_, ok⟩ => kept (congrArg (·.2.2) (depositRequest_departureQueues electra ok)),
    fun ⟨_, ok⟩ => ?_, fun ⟨_, _, ok⟩ => ?_, fun _ ok => ?_,
    fun _ ok => kept (congrArg (·.2.2) (switchToCompounding_departureQueues electra ok)),
    fun _ _ _ ok => queueConsolidation_call electra ok⟩
  · rintro ⟨engine, block, parented, headed, executed, revealed, paidOk, headedOk, executedOk,
      revealedOk, votedOk⟩
    simp only [notGloas, bellatrix, before, ↓reduceDIte, pure, Except.pure,
      Except.ok.injEq] at paidOk executedOk votedOk
    subst paidOk
    obtain ⟨planned, _, executedFrame⟩ :=
      ((blockExecution_departureQueues electra executedOk).resolve_right
        fun ⟨g, _⟩ => Nat.not_le_of_lt early g).2
    have frame := blockHead_departureQueues electra headedOk executedFrame revealedOk votedOk
    refine ⟨(congrArg (fun q => q.2.2.1) frame).trans ?_,
      (congrArg (fun q => q.2.2.2.1) frame).trans ?_⟩ <;> rfl
  · have frame := withdrawalRequest_consolidationFrame electra ok
    exact ⟨congrArg Prod.fst frame, congrArg Prod.snd frame⟩
  · obtain ⟨_, rfl⟩ := processSyncAggregate_eq ok
    exact ⟨rfl, rfl⟩
  · rcases consolidationRequest_cases ok with same | ⟨index, _, _, switched⟩ |
      ⟨sourceIndex, source, targetIndex, _, accepted, queued⟩
    · exact .inl same
    · exact .inr (.inl ⟨index, switched⟩)
    · exact .inr (.inr ⟨sourceIndex, targetIndex, source,
        getValidator_eq_ok_iff.mpr accepted.sourceAt, queued⟩)

/-- A slot step keeps the consolidation queue, across its epoch and its fork upgrades. -/
theorem advanceSlotAcross_consolidationQueue {u v : ForkedBeaconState preset}
    (electra : .pectra ≤ u.fork) (target : .pectra ≤ v.fork) (early : v.fork < .glamsterdam)
    (ok : advanceSlotAcross config checks u = .ok v) :
    v.state.earliestConsolidationEpoch target = u.state.earliestConsolidationEpoch electra ∧
      v.state.consolidationBalanceToConsume target =
        u.state.consolidationBalanceToConsume electra := by
  have sourceEarly := Nat.lt_of_le_of_lt (Step.slot ok).chainStep.fork_le early
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  obtain ⟨frame, _, _, _⟩ := upgrades_departureQueues (s := ⟨u.fork, advanced⟩)
    electra early upgraded target
  have both := (congrArg (fun q => q.2.2) frame).trans
    (slot_consolidationFrame electra sourceEarly advancedOk)
  exact ⟨congrArg Prod.fst both, congrArg (fun q => q.2.1) both⟩

/-- A request that grows the pending consolidations runs at a site of its block.

The premises are the operations of the block, in order, up to the request. -/
theorem Step.consolidationSites_of_request {fork : Fork} (electra : .pectra ≤ fork)
    (early : fork < .glamsterdam) {s t : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    {due : upgradeDue config ⟨fork, s⟩ = false}
    {ok : applySignedBlock config checks engine s signed true = .ok t}
    {before : fork < .hegota} {expected : Nat}
    {input proposed attested voted deposited exited changed requested withdrawn consolidated mid
      next : BeaconState preset fork}
    {pre rest : List ConsolidationRequest} {request : ConsolidationRequest}
    (inputOk : OperationsInput config checks engine s signed.message input)
    (expectedOk : expectedDepositCount input before = .ok expected)
    (count : (signed.message.body.deposits before).data.size = expected)
    (proposedOk : signed.message.body.proposerSlashings.data.foldlM
      (processProposerSlashing config checks) input = .ok proposed)
    (attestedOk : signed.message.body.attesterSlashings.data.foldlM
      (processAttesterSlashing config checks) proposed = .ok attested)
    (votedOk : signed.message.body.attestations.data.foldlM
      (processAttestation config checks · s.latestBlockHeader.slot ·) attested = .ok voted)
    (depositedOk : (signed.message.body.deposits before).data.foldlM
      (processDeposit config checks before) voted = .ok deposited)
    (exitedOk : signed.message.body.voluntaryExits.data.foldlM
      (processVoluntaryExit config checks) deposited = .ok exited)
    (changedOk : processBlsToExecutionChanges config checks exited signed.message.body =
      .ok changed)
    (requestedOk : (signed.message.body.executionRequests ⟨electra, early⟩).deposits.data.foldlM
      (processDepositRequest · electra ·) changed = .ok requested)
    (withdrawnOk :
      (signed.message.body.executionRequests ⟨electra, early⟩).withdrawals.data.foldlM
        (processWithdrawalRequest config · electra ·) requested = .ok withdrawn)
    (consolidatedOk :
      (signed.message.body.executionRequests ⟨electra, early⟩).consolidations.data.toList.foldlM
        (processConsolidationRequest config · electra ·) withdrawn = .ok consolidated)
    (split : (signed.message.body.executionRequests ⟨electra, early⟩).consolidations.data.toList =
      pre ++ request :: rest)
    (reached : pre.foldlM (processConsolidationRequest config · electra ·) withdrawn = .ok mid)
    (stepped : processConsolidationRequest config mid electra request = .ok next)
    (grows : (next.pendingConsolidations electra).data.size ≠
      (mid.pendingConsolidations electra).data.size) :
    (⟨fork, mid⟩ : ForkedBeaconState preset) ∈
      (Step.block (checks := checks) engine signed due ok).consolidationSites := by
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) electra
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt early
  obtain ⟨parented, headed, executed, revealed, paidOk, headedOk, executedOk, revealedOk,
    inputOk⟩ := inputOk
  simp only [notGloas, bellatrix, before, ↓reduceDIte, pure, Except.pure,
    Except.ok.injEq] at paidOk executedOk inputOk
  subst paidOk
  -- The request list of the block, run from the withdrawal output, records the sites.
  obtain ⟨sites, replayed⟩ := consolidationRequestsSites_result consolidatedOk
  have ensured : ensure ((signed.message.body.deposits before).data.size = expected)
      (TransitionError.wrongDepositCount (signed.message.body.deposits before).data.size
        expected) = .ok () := ensure_ok_iff.mpr count
  -- The site replay of the block reaches the same withdrawal output.
  have recorded : blockConsolidationSites config checks engine s signed.message =
      .ok sites := by
    rw [blockConsolidationSites, dite_eq_left ⟨electra, early⟩]
    simp only [headedOk, executedOk, revealedOk, inputOk, expectedOk, ensured,
      proposedOk, attestedOk, votedOk, depositedOk, exitedOk, changedOk,
      requestedOk, withdrawnOk, replayed, pure, Except.pure, bind, Except.bind]
  change _ ∈ ((blockConsolidationSites config checks engine s signed.message).toOption).getD []
  rw [recorded]
  rw [split] at replayed
  exact consolidationRequestsSites_mem electra replayed reached stepped grows

/-- One step's indexed calls trace both departure queues with exit churn at most `exitCap`. -/
private theorem step_indexedTrace_sites_cap {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (electra : .pectra ≤ x.fork)
    (early : y.fork < .glamsterdam) (targetElectra : .pectra ≤ y.fork) (cap exitCap : Nat)
    (below : ExitRateBelow config exitCap x.state)
    (rates : ∀ site ∈ step.consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap) :
    ∃ exits consolidations : List (IndexedDepartureCall preset config),
      DepartureCallsFrom ((getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
        (exits ++ consolidations) ∧
      DepartureCoverage x.state y.state (exits ++ consolidations) ∧
      DepartureQueueTrace (x.state.earliestExitEpoch electra)
        (x.state.exitBalanceToConsume electra) (exits.map (·.call))
        (y.state.earliestExitEpoch targetElectra) (y.state.exitBalanceToConsume targetElectra) ∧
      DepartureQueueTrace (x.state.earliestConsolidationEpoch electra)
        (x.state.consolidationBalanceToConsume electra) (consolidations.map (·.call))
        (y.state.earliestConsolidationEpoch targetElectra)
        (y.state.consolidationBalanceToConsume targetElectra) ∧
      (∀ called ∈ exits,
        called.call.rate.toNat ≤ exitCap) ∧
      (∀ called ∈ consolidations, called.call.rate.toNat ≤ cap) ∧
      ConsolidationCallSites preset config consolidations step.consolidationSites ∧
      (∀ called ∈ consolidations, called.entry = none) ∧
      step.partialsTaken ≤ (x.state.pendingPartialWithdrawals electra).data.size ∧
      (y.state.pendingPartialWithdrawals targetElectra).data.toList =
        (x.state.pendingPartialWithdrawals electra).data.toList.drop step.partialsTaken ++
          exits.filterMap (·.entry) := by
  have sourceEarly := Nat.lt_of_le_of_lt step.chainStep.fork_le early
  cases step with
  | slot ok =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    obtain ⟨frame, data, _, _⟩ := upgrades_departureQueues (s := ⟨x.fork, advanced⟩)
      electra early upgraded targetElectra
    obtain ⟨calls, firsts, trace, covered, exitRates, appended⟩ :=
      slot_indexedTrace electra sourceEarly exitCap below advancedOk
    have consolidationFrame := slot_consolidationFrame electra sourceEarly advancedOk
    have first := congrArg Prod.fst frame
    have left := congrArg (fun q => q.2.1) frame
    change y.state.earliestExitEpoch targetElectra = advanced.earliestExitEpoch electra at first
    change y.state.exitBalanceToConsume targetElectra = advanced.exitBalanceToConsume electra
      at left
    refine ⟨calls, [], ?_, ?_, ?_, ?_, exitRates, by simp,
      by simp [ConsolidationCallSites], by simp, Nat.zero_le _, ?_⟩
    · simpa only [List.append_nil] using firsts
    · simpa only [List.append_nil] using
        (show DepartureCoverage x.state y.state calls from fun i old next before after =>
          covered i old next before (by simpa only [data] using after))
    · rw [first, left]
      exact trace
    · have both := (congrArg (fun q => q.2.2) frame).trans consolidationFrame
      have epoch := congrArg Prod.fst both
      have balance := congrArg (fun q => q.2.1) both
      change y.state.earliestConsolidationEpoch targetElectra =
        x.state.earliestConsolidationEpoch electra at epoch
      change y.state.consolidationBalanceToConsume targetElectra =
        x.state.consolidationBalanceToConsume electra at balance
      rw [epoch, balance]
      exact .nil _ _
    · have kept := congrArg (fun q => q.2.2.2.2.toList) frame
      change (y.state.pendingPartialWithdrawals targetElectra).data.toList =
        (advanced.pendingPartialWithdrawals electra).data.toList at kept
      rw [kept, appended]
      rfl
  | block engine signed due ok =>
    have processed := (applySignedBlock_ok ok).2.1
    obtain ⟨sites, recorded, traced⟩ := block_indexedTrace_sites electra early processed cap
      exitCap below
      (by
        intro sites recorded site member h rate computed
        apply rates site ?_ h rate computed
        simpa only [Step.consolidationSites, recorded, Except.toOption, Option.getD_some] using
          member)
    simpa only [Step.consolidationSites, Step.partialsTaken, recorded, Except.toOption,
      Option.getD_some] using traced

private theorem step_indexedTrace_sites {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (electra : .pectra ≤ x.fork)
    (early : y.fork < .glamsterdam) (targetElectra : .pectra ≤ y.fork) (cap : Nat)
    (rates : ∀ site ∈ step.consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap) :
    ∃ exits consolidations : List (IndexedDepartureCall preset config),
      DepartureCallsFrom ((getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
        (exits ++ consolidations) ∧
      DepartureCoverage x.state y.state (exits ++ consolidations) ∧
      DepartureQueueTrace (x.state.earliestExitEpoch electra)
        (x.state.exitBalanceToConsume electra) (exits.map (·.call))
        (y.state.earliestExitEpoch targetElectra) (y.state.exitBalanceToConsume targetElectra) ∧
      DepartureQueueTrace (x.state.earliestConsolidationEpoch electra)
        (x.state.consolidationBalanceToConsume electra) (consolidations.map (·.call))
        (y.state.earliestConsolidationEpoch targetElectra)
        (y.state.consolidationBalanceToConsume targetElectra) ∧
      (∀ called ∈ exits,
        called.call.rate.toNat ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat) ∧
      (∀ called ∈ consolidations, called.call.rate.toNat ≤ cap) ∧
      ConsolidationCallSites preset config consolidations step.consolidationSites ∧
      (∀ called ∈ consolidations, called.entry = none) ∧
      step.partialsTaken ≤ (x.state.pendingPartialWithdrawals electra).data.size ∧
      (y.state.pendingPartialWithdrawals targetElectra).data.toList =
        (x.state.pendingPartialWithdrawals electra).data.toList.drop step.partialsTaken ++
          exits.filterMap (·.entry) :=
  step_indexedTrace_sites_cap step electra early targetElectra cap _
    (ExitRateBelow.of_max (Nat.lt_of_le_of_lt step.chainStep.fork_le early) x.state) rates

/-- A run's indexed calls trace both departure queues with exit churn at most `exitCap`. -/
private theorem run_indexedTrace_sites_cap {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork)
    (early : y.fork < .glamsterdam) (targetElectra : .pectra ≤ y.fork) (cap exitCap : Nat)
    (exitSteps : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ExitRateBelow config exitCap u.state)
    (rates : ∀ site ∈ tail.consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap) :
    ∃ exits consolidations : List (IndexedDepartureCall preset config),
      DepartureCallsFrom ((getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
        (exits ++ consolidations) ∧
      (∀ charge ∈ tail.departureCharges, ∃ called ∈ exits ++ consolidations,
        called.index = some charge.index ∧ called.call.epoch.toNat = charge.epoch ∧
          called.call.amount.toNat = charge.amount) ∧
      DepartureQueueTrace (x.state.earliestExitEpoch electra)
        (x.state.exitBalanceToConsume electra) (exits.map (·.call))
        (y.state.earliestExitEpoch targetElectra) (y.state.exitBalanceToConsume targetElectra) ∧
      DepartureQueueTrace (x.state.earliestConsolidationEpoch electra)
        (x.state.consolidationBalanceToConsume electra) (consolidations.map (·.call))
        (y.state.earliestConsolidationEpoch targetElectra)
        (y.state.consolidationBalanceToConsume targetElectra) ∧
      (∀ called ∈ exits,
        called.call.rate.toNat ≤ exitCap) ∧
      (∀ called ∈ consolidations, called.call.rate.toNat ≤ cap) ∧
      ConsolidationCallSites preset config consolidations tail.consolidationSites ∧
      (∀ called ∈ consolidations, called.entry = none) ∧
      tail.partialsRemoved.length = tail.partialsTaken ∧
      tail.partialsRemoved ++ (y.state.pendingPartialWithdrawals targetElectra).data.toList =
        (x.state.pendingPartialWithdrawals electra).data.toList ++
          exits.filterMap (·.entry) := by
  induction tail with
  | nil =>
    exact ⟨[], [], by simp [DepartureCallsFrom], by simp [Run.departureCharges],
      .nil _ _, .nil _ _, by simp, by simp, by simp [ConsolidationCallSites], by simp,
      by simp [Run.partialsRemoved, Run.partialsTaken], by simp [Run.partialsRemoved]⟩
  | @snoc middle last pre step ih =>
    have middleElectra := Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps)
    obtain ⟨firstExits, firstConsolidations, firstFrom, firstMatched, firstExitTrace,
      firstConsolidationTrace, firstExitRates, firstConsolidationRates, firstSites,
      firstEntries, firstBound, firstQueue⟩ := ih
        (Nat.lt_of_le_of_lt step.chainStep.fork_le early) middleElectra
        (fun {u w} step' contained => exitSteps step' (.earlier contained step))
        (fun site member h rate computed =>
          rates site (List.mem_append_left _ member) h rate computed)
    obtain ⟨lastExits, lastConsolidations, lastFrom, covered, lastExitTrace,
      lastConsolidationTrace, lastExitRates, lastConsolidationRates, lastSites,
      lastEntries, lastBound, lastQueue⟩ :=
      step_indexedTrace_sites_cap step middleElectra early targetElectra cap exitCap
        (exitSteps step (.last pre step))
        (fun site member h rate computed =>
          rates site (List.mem_append_right _ member) h rate computed)
    rw [← Array.length_toList] at lastBound
    have removed : step.partialsRemoved =
        (middle.state.pendingPartialWithdrawals middleElectra).data.toList.take
          step.partialsTaken := by
      unfold Step.partialsRemoved
      split
      · rfl
      · contradiction
    refine ⟨firstExits ++ lastExits, firstConsolidations ++ lastConsolidations,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have ordered := UInt64.le_iff_toNat_le.mp
        (currentEpoch_le_of_chainSteps pre.chainSteps)
      have lastFrom := DepartureCallsFrom.mono
        (start := (getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
        lastFrom (by omega)
      intro called member
      simp only [List.mem_append] at member
      rcases member with (one | two) | (three | four)
      · exact firstFrom called (List.mem_append_left _ one)
      · exact lastFrom called (List.mem_append_left _ two)
      · exact firstFrom called (List.mem_append_right _ three)
      · exact lastFrom called (List.mem_append_right _ four)
    · intro charge member
      rcases List.mem_append.mp member with earlier | latest
      · obtain ⟨called, present, paired⟩ := firstMatched charge earlier
        refine ⟨called, ?_, paired⟩
        simp only [List.mem_append] at present ⊢
        exact present.elim (fun h => .inl (.inl h)) (fun h => .inr (.inl h))
      · obtain ⟨called, present, paired⟩ := covered.step_charges step charge latest
        refine ⟨called, ?_, paired⟩
        simp only [List.mem_append] at present ⊢
        exact present.elim (fun h => .inl (.inr h)) (fun h => .inr (.inr h))
    · simpa only [List.map_append] using firstExitTrace.append lastExitTrace
    · simpa only [List.map_append] using firstConsolidationTrace.append lastConsolidationTrace
    · intro called member
      exact (List.mem_append.mp member).elim (firstExitRates called) (lastExitRates called)
    · intro called member
      exact (List.mem_append.mp member).elim
        (firstConsolidationRates called) (lastConsolidationRates called)
    · intro called member
      rcases List.mem_append.mp member with first | last
      · obtain ⟨site, present, paired⟩ := firstSites called first
        exact ⟨site, List.mem_append_left _ present, paired⟩
      · obtain ⟨site, present, paired⟩ := lastSites called last
        exact ⟨site, List.mem_append_right _ present, paired⟩
    · intro called member
      exact (List.mem_append.mp member).elim (firstEntries called) (lastEntries called)
    · simp only [Run.partialsRemoved, Run.partialsTaken, removed, List.length_append,
        List.length_take, firstBound]
      omega
    · rw [Run.partialsRemoved, removed, lastQueue, List.filterMap_append, List.append_assoc,
        ← List.append_assoc (List.take _ _), List.take_append_drop, ← List.append_assoc,
        firstQueue, List.append_assoc]

private theorem run_indexedTrace_sites {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork)
    (early : y.fork < .glamsterdam) (targetElectra : .pectra ≤ y.fork) (cap : Nat)
    (rates : ∀ site ∈ tail.consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap) :
    ∃ exits consolidations : List (IndexedDepartureCall preset config),
      DepartureCallsFrom ((getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
        (exits ++ consolidations) ∧
      (∀ charge ∈ tail.departureCharges, ∃ called ∈ exits ++ consolidations,
        called.index = some charge.index ∧ called.call.epoch.toNat = charge.epoch ∧
          called.call.amount.toNat = charge.amount) ∧
      DepartureQueueTrace (x.state.earliestExitEpoch electra)
        (x.state.exitBalanceToConsume electra) (exits.map (·.call))
        (y.state.earliestExitEpoch targetElectra) (y.state.exitBalanceToConsume targetElectra) ∧
      DepartureQueueTrace (x.state.earliestConsolidationEpoch electra)
        (x.state.consolidationBalanceToConsume electra) (consolidations.map (·.call))
        (y.state.earliestConsolidationEpoch targetElectra)
        (y.state.consolidationBalanceToConsume targetElectra) ∧
      (∀ called ∈ exits,
        called.call.rate.toNat ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat) ∧
      (∀ called ∈ consolidations, called.call.rate.toNat ≤ cap) ∧
      ConsolidationCallSites preset config consolidations tail.consolidationSites ∧
      (∀ called ∈ consolidations, called.entry = none) ∧
      tail.partialsRemoved.length = tail.partialsTaken ∧
      tail.partialsRemoved ++ (y.state.pendingPartialWithdrawals targetElectra).data.toList =
        (x.state.pendingPartialWithdrawals electra).data.toList ++
          exits.filterMap (·.entry) :=
  run_indexedTrace_sites_cap tail electra early targetElectra cap _
    (fun {u _} _ contained =>
      let ⟨_, _, _, uEarly, _⟩ := Apriori.Internal.Run.contains_step_facts contained early
      ExitRateBelow.of_max uEarly u.state) rates

/-- Each departure charge of a run exits at least the seed lookahead after the next epoch. -/
theorem Run.departureCharges_epoch_ge_start {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork)
    (early : y.fork < .glamsterdam) :
    ∀ c ∈ tail.departureCharges,
      (getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ c.epoch := by
  obtain ⟨exits, consolidations, firsts, matched, -⟩ :=
    run_indexedTrace_sites tail electra early
      (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)) (2 ^ 64)
      (fun _ _ _ rate _ => (UInt64.toNat_lt rate).le)
  intro charge member
  obtain ⟨called, present, -, epoch, -⟩ := matched charge member
  have placed := called.call.epoch_ge.2
  have first := firsts called present
  omega

private theorem consolidationRequestSites_input {fork : Fork}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork}
    (site : ForkedBeaconState preset) (member : site ∈ consolidationRequestSites electra s t) :
    site = ⟨fork, s⟩ := by
  unfold consolidationRequestSites at member
  split at member
  · exact List.mem_singleton.mp member
  · simp at member

private theorem consolidationRequestsSites_prefix {fork : Fork}
    {electra : .pectra ≤ fork} {s t : BeaconState preset fork}
    {sites : List (ForkedBeaconState preset)} {requests : List ConsolidationRequest}
    (ok : consolidationRequestsSites config electra s requests = .ok (t, sites))
    (site : ForkedBeaconState preset) (member : site ∈ sites) :
    ∃ u : BeaconState preset fork, site = ⟨fork, u⟩ ∧ SitePrefix s u := by
  induction requests generalizing s sites with
  | nil => cases ok; simp at member
  | cons request rest ih =>
    simp only [consolidationRequestsSites, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨next, stepped, ⟨last, later⟩, replayed, rfl, rfl⟩ := ok
    rcases List.mem_append.mp member with first | tail
    · exact ⟨s, consolidationRequestSites_input site first, .refl s⟩
    · obtain ⟨u, same, kept⟩ := ih replayed tail
      exact ⟨u, same, (SitePrefix.mk
        (frame_processConsolidationRequest stepped).registryGrows
        (activeStep_processConsolidationRequest stepped)
        (effectiveKept_consolidationRequest stepped)).trans kept⟩

private theorem blockConsolidationSites_prefix {fork : Fork}
    {engine : ExecutionEngine preset fork} {s : BeaconState preset fork}
    {block : BeaconBlock preset fork} {sites : List (ForkedBeaconState preset)}
    (ok : blockConsolidationSites config checks engine s block = .ok sites)
    (site : ForkedBeaconState preset) (member : site ∈ sites) :
    ∃ u : BeaconState preset fork, site = ⟨fork, u⟩ ∧ SitePrefix s u := by
  unfold blockConsolidationSites at ok
  split at ok
  · rename_i electra
    simp only [bind_ok_iff, ensure_ok_iff, pure, Except.pure, Except.ok.injEq,
      ← Array.foldlM_toList] at ok
    obtain ⟨headed, headedOk, executed, executedOk, revealed, revealedOk, voted, votedOk,
      expected, expectedOk, _, count, proposed, proposedOk, attested, attestedOk,
      votedAtt, votedAttOk, deposited, depositedOk, exited, exitedOk, changed, changedOk,
      requested, requestedOk, withdrawn, withdrawnOk, ⟨last, recorded⟩, replayed, rfl⟩ := ok
    have prior := blockHead_sitePrefix headedOk executedOk revealedOk votedOk
    have operations := (sitePrefixPreRequestLaws (config := config) (checks := checks)).preRequests
      proposedOk attestedOk votedAttOk depositedOk exitedOk changedOk
    have requests : SitePrefix changed requested := depositRequests_sitePrefix electra.1 requestedOk
    have withdrawals : SitePrefix requested withdrawn :=
      withdrawalRequests_sitePrefix electra.1 withdrawnOk
    obtain ⟨u, same, kept⟩ := consolidationRequestsSites_prefix replayed site member
    exact ⟨u, same, prior.trans (operations.trans (requests.trans (withdrawals.trans kept)))⟩
  · cases ok; simp at member

/-- A consolidation site of a run from Electra lies between Electra and Gloas.

It is no earlier than the run's first epoch.

In that epoch it reads the total active balance of the run's first state. -/
theorem consolidationSite_epoch_total {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork)
    (early : y.fork < .glamsterdam)
    (site : ForkedBeaconState preset) (member : site ∈ tail.consolidationSites) :
    .pectra ≤ site.fork ∧ site.fork < .glamsterdam ∧
      getCurrentEpoch x.state ≤ getCurrentEpoch site.state ∧
      (getCurrentEpoch site.state = getCurrentEpoch x.state →
        getTotalActiveBalance site.state = getTotalActiveBalance x.state) := by
  induction tail with
  | nil => simp [Run.consolidationSites] at member
  | @snoc middle last pre step ih =>
    have middleEarly := Nat.lt_of_le_of_lt step.chainStep.fork_le early
    have middleElectra := Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps)
    rcases List.mem_append.mp member with previous | current
    · exact ih middleEarly previous
    · cases step with
      | slot ok => simp [Step.consolidationSites] at current
      | @block fork before after engine signed due applied =>
        unfold Step.consolidationSites at current
        cases replay : blockConsolidationSites config checks engine before signed.message with
        | error err => simp [replay, Except.toOption] at current
        | ok sites =>
          simp only [replay, Except.toOption, Option.getD_some] at current
          obtain ⟨u, rfl, kept⟩ := blockConsolidationSites_prefix replay site current
          have epoch : getCurrentEpoch u = getCurrentEpoch before := by
            simp only [getCurrentEpoch, kept.active.1]
          refine ⟨middleElectra, middleEarly, ?_, ?_⟩
          · rw [epoch]
            exact currentEpoch_le_of_chainSteps pre.chainSteps
          · intro same
            have first := total_active_congr
              ((activeKept_of_chainSteps pre.chainSteps).mono
                (getCurrentEpoch_le_activityFixedEpoch x.state))
              (epoch.symm.trans same)
              (run_same_epoch_effective pre (epoch.symm.trans same))
            have second := total_active_congr
              (kept.active.2.mono (getCurrentEpoch_le_activityFixedEpoch before)) epoch
              kept.effective
            exact second.trans first

/-- A consolidation site reads the consolidation churn of the input state of a step of the run. -/
theorem consolidationSite_rate {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (early : y.fork < .glamsterdam)
    (site : ForkedBeaconState preset) (member : site ∈ tail.consolidationSites) :
    ∃ (u w : ForkedBeaconState preset) (step : Step config checks u w), tail.Contains step ∧
      (.pectra ≤ site.fork → .pectra ≤ u.fork) ∧
      ∀ rate : Gwei, getConsolidationChurnLimit config site.state = .ok rate →
        getConsolidationChurnLimit config u.state = .ok rate := by
  induction tail with
  | nil => simp [Run.consolidationSites] at member
  | @snoc middle last pre step ih =>
    have middleEarly := Nat.lt_of_le_of_lt step.chainStep.fork_le early
    rcases List.mem_append.mp member with previous | current
    · obtain ⟨u, w, found, contained, forks, rate⟩ := ih middleEarly previous
      exact ⟨u, w, found, .earlier contained step, forks, rate⟩
    · cases step with
      | slot ok => simp [Step.consolidationSites] at current
      | @block fork before after engine signed due applied =>
        unfold Step.consolidationSites at current
        cases replay : blockConsolidationSites config checks engine before signed.message with
        | error err => simp [replay, Except.toOption] at current
        | ok sites =>
          simp only [replay, Except.toOption, Option.getD_some] at current
          obtain ⟨u, rfl, kept⟩ := blockConsolidationSites_prefix replay site current
          have epoch : getCurrentEpoch u = getCurrentEpoch before := by
            simp only [getCurrentEpoch, kept.active.1]
          have total := total_active_congr
            (kept.active.2.mono (getCurrentEpoch_le_activityFixedEpoch before)) epoch
            kept.effective
          refine ⟨_, _, _, .last pre (.block engine signed due applied), id, ?_⟩
          intro rate computed
          have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt middleEarly
          rw [← computed]
          simp only [getConsolidationChurnLimit, notGloas, ↓reduceIte,
            getActivationExitChurnLimit, getBalanceChurnLimit, total]

private theorem exit_site_total_eq {fork : Fork} {s site : BeaconState preset fork}
    (kept : SitePrefix s site) :
    getTotalActiveBalance site = getTotalActiveBalance s := by
  have epoch : getCurrentEpoch site = getCurrentEpoch s := by
    simp only [getCurrentEpoch, kept.active.1]
  exact total_active_congr
    (kept.active.2.mono (getCurrentEpoch_le_activityFixedEpoch s)) epoch kept.effective

private theorem execution_requests_covered_exit_sites {fork : Fork} (electra : .pectra ≤ fork)
    (early : fork < .glamsterdam) {s deposited withdrawn t : BeaconState preset fork}
    {deposits : List DepositRequest} {withdrawals : List WithdrawalRequest}
    {consolidations : List ConsolidationRequest} {sites : List (ForkedBeaconState preset)}
    (depositedOk : deposits.foldlM (processDepositRequest · electra ·) s = .ok deposited)
    (withdrawnOk : withdrawals.foldlM (processWithdrawalRequest config · electra ·)
      deposited = .ok withdrawn)
    (consolidatedOk : consolidations.foldlM (processConsolidationRequest config · electra ·)
      withdrawn = .ok t)
    (replayed : consolidationRequestsSites config electra withdrawn consolidations =
      .ok (t, sites)) (cap : Nat)
    (rates : ∀ site ∈ sites, ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
      getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap) :
    ∃ exits cons : List (IndexedDepartureCall preset config),
      DepartureCoverage s t (exits ++ cons) ∧
      DepartureQueueTrace (deposited.earliestExitEpoch electra)
        (deposited.exitBalanceToConsume electra) (exits.map (·.call))
        (withdrawn.earliestExitEpoch electra) (withdrawn.exitBalanceToConsume electra) ∧
      DepartureQueueTrace (withdrawn.earliestConsolidationEpoch electra)
        (withdrawn.consolidationBalanceToConsume electra) (cons.map (·.call))
        (t.earliestConsolidationEpoch electra) (t.consolidationBalanceToConsume electra) ∧
      PartialsAppended electra s t exits ∧
      (∀ called ∈ cons, called.entry = none) ∧
      (∀ called ∈ cons, called.call.rate.toNat ≤ cap) ∧
      ConsolidationCallSites preset config cons sites ∧
      ∀ called ∈ exits, ∃ site : BeaconState preset fork,
        SitePrefix s site ∧ site.slot = s.slot ∧
        exitChurnLimit config site = .ok called.call.rate ∧
        computeActivationExitEpoch preset (getCurrentEpoch site) = .ok called.call.first := by
  obtain ⟨exits, consolidations, _, witnesses⟩ :=
    executionRequests_sites electra early depositedOk withdrawnOk consolidatedOk replayed cap rates
  exact ⟨exits, consolidations, witnesses⟩

private theorem operations_covered_exit_sites {fork : Fork} (electra : .pectra ≤ fork)
    (early : fork < .glamsterdam) {s t : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    (ok : processOperations config checks s body parentSlot = .ok t) :
    ∃ exits cons : List (IndexedDepartureCall preset config),
      DepartureCoverage s t (exits ++ cons) ∧
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (exits.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
      PartialsAppended electra s t exits ∧
      (∀ called ∈ cons, called.entry = none) ∧
      DepartureQueueTrace (s.earliestConsolidationEpoch electra)
        (s.consolidationBalanceToConsume electra) (cons.map (·.call))
        (t.earliestConsolidationEpoch electra) (t.consolidationBalanceToConsume electra) ∧
      (∀ called ∈ cons, ∃ site : BeaconState preset fork,
        SitePrefix s site ∧ site.slot = s.slot ∧
        getConsolidationChurnLimit config site = .ok called.call.rate ∧
        computeActivationExitEpoch preset (getCurrentEpoch site) = .ok called.call.first) ∧
      ∀ called ∈ exits, ∃ site : BeaconState preset fork,
        SitePrefix s site ∧ site.slot = s.slot ∧
        exitChurnLimit config site = .ok called.call.rate ∧
        computeActivationExitEpoch preset (getCurrentEpoch site) = .ok called.call.first := by
  obtain ⟨_, proposed, attested, voted, deposited, exited, changed, _, _, proposedOk,
    attestedOk, votedOk, depositedOk, exitedOk, changedOk, requestsOk⟩ :=
    processOperations_preGloas_folds early ok
  rw [dite_eq_left electra] at requestsOk
  have requestsLife := registryLifecycle_processExecutionRequests requestsOk
  obtain ⟨requested, withdrawn, requestedOk, withdrawnOk, consolidatedOk⟩ :=
    processExecutionRequests_folds requestsOk
  obtain ⟨sites, replayed⟩ := consolidationRequestsSites_result consolidatedOk
  have prefixSites := (blockExitSitesLaws electra early).preRequests
    proposedOk attestedOk votedOk depositedOk exitedOk changedOk
  obtain ⟨one, oneTrace, oneCoverage, oneAppended, oneSites⟩ := prefixSites.calls
  obtain ⟨two, cons, twoCoverage, twoTrace, consTrace, twoAppended, entries, _,
    consSites, twoSites⟩ :=
    execution_requests_covered_exit_sites electra early requestedOk withdrawnOk consolidatedOk
      replayed (2 ^ 64) (fun _ _ _ rate _ => (UInt64.toNat_lt rate).le)
  have prior := prefixSites.kept
  have coverage := oneCoverage.append_of_effectiveKept twoCoverage
    prefixSites.lifecycle requestsLife prior.effective
  obtain ⟨depositedFrame, withdrawnFrame, lastFrame⟩ :=
    executionRequests_queueFrames electra requestedOk withdrawnOk consolidatedOk
  refine ⟨one ++ two, cons, ?_, ?_, oneAppended.append twoAppended, entries, ?_, ?_, ?_⟩
  · simpa only [List.append_assoc] using coverage
  · have firstEpoch := congrArg Prod.fst depositedFrame
    have firstBalance := congrArg (fun q => q.2.1) depositedFrame
    change requested.earliestExitEpoch electra = changed.earliestExitEpoch electra at firstEpoch
    change requested.exitBalanceToConsume electra = changed.exitBalanceToConsume electra
      at firstBalance
    rw [firstEpoch, firstBalance] at twoTrace
    rw [lastFrame.1, lastFrame.2, List.map_append]
    exact oneTrace.append twoTrace
  · have initial := withdrawnFrame.trans
      ((congrArg (fun q => (q.2.2.1, q.2.2.2.1)) depositedFrame).trans
        (congrArg (fun p => (p.1, p.2.1)) prefixSites.consolidation))
    have epoch := congrArg Prod.fst initial
    have balance := congrArg Prod.snd initial
    change withdrawn.earliestConsolidationEpoch electra = s.earliestConsolidationEpoch electra
      at epoch
    change withdrawn.consolidationBalanceToConsume electra = s.consolidationBalanceToConsume electra
      at balance
    rw [epoch, balance] at consTrace
    exact consTrace
  · intro called member
    obtain ⟨site, present, first, rate⟩ := consSites called member
    obtain ⟨u, rfl, kept⟩ := consolidationRequestsSites_prefix replayed site present
    have depositedPrefix : SitePrefix changed requested :=
      depositRequests_sitePrefix electra requestedOk
    have withdrawnPrefix : SitePrefix requested withdrawn :=
      withdrawalRequests_sitePrefix electra withdrawnOk
    have priorSite := prior.trans (depositedPrefix.trans (withdrawnPrefix.trans
      ⟨kept.grows, kept.active, kept.effective⟩))
    exact ⟨u, priorSite, priorSite.active.1, rate, first⟩
  · intro called member
    rcases List.mem_append.mp member with member | member
    · exact oneSites called member
    · obtain ⟨site, kept, slot, rate, first⟩ := twoSites called member
      exact ⟨site, prior.trans kept, slot.trans prior.active.1, rate, first⟩

private theorem block_exit_sites {fork : Fork} (electra : .pectra ≤ fork)
    (early : fork < .glamsterdam) {engine : ExecutionEngine preset fork}
    {s t : BeaconState preset fork} {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine s block = .ok t) :
    ∃ calls cons : List (IndexedDepartureCall preset config),
      DepartureCoverage s t (calls ++ cons) ∧
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
      (t.pendingPartialWithdrawals electra).data.toList =
        (s.pendingPartialWithdrawals electra).data.toList.drop (blockPartialsTaken s block) ++
          calls.filterMap (·.entry) ∧
      DepartureQueueTrace (s.earliestConsolidationEpoch electra)
        (s.consolidationBalanceToConsume electra) (cons.map (·.call))
        (t.earliestConsolidationEpoch electra) (t.consolidationBalanceToConsume electra) ∧
      (∀ called ∈ cons, called.entry = none) ∧
      (∀ called ∈ cons, ∃ site : BeaconState preset fork,
        SitePrefix s site ∧ site.slot = s.slot ∧
        getConsolidationChurnLimit config site = .ok called.call.rate ∧
        computeActivationExitEpoch preset (getCurrentEpoch site) = .ok called.call.first) ∧
      ∀ called ∈ calls, ∃ site : BeaconState preset fork,
        SitePrefix s site ∧ site.slot = s.slot ∧
        exitChurnLimit config site = .ok called.call.rate ∧
        computeActivationExitEpoch preset (getCurrentEpoch site) = .ok called.call.first := by
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) electra
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) electra
  have before : fork < .hegota := Nat.lt_trans early (by decide)
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt early
  obtain ⟨voted, operated, started, operatedOk, headData, tailData, tailFrame⟩ :=
    block_departure_parts electra early ok
  obtain ⟨parented, headed, executed, revealed, paidOk, headedOk, executedOk, revealedOk,
    votedOk⟩ := started
  simp only [notGloas, bellatrix, before, ↓reduceDIte, pure, Except.pure,
    Except.ok.injEq] at paidOk executedOk votedOk
  subst paidOk
  obtain ⟨calls, cons, covered, trace, appended, entries, consTrace, consSites, sites⟩ :=
    operations_covered_exit_sites electra early operatedOk
  have prior := blockHead_sitePrefix headedOk executedOk revealedOk votedOk
  obtain ⟨planned, plannedOk, executedFrame⟩ :=
    ((blockExecution_departureQueues electra executedOk).resolve_right
      fun ⟨g, _⟩ => Nat.not_le_of_lt early g).2
  have headFrame := blockHead_departureQueues electra headedOk executedFrame revealedOk votedOk
  have taken : blockPartialsTaken s block = planned.processedPartialWithdrawalsCount.toNat := by
    simp [blockPartialsTaken, capella, headedOk, plannedOk, Except.toOption, bind, Except.bind]
  refine ⟨calls, cons, ?_, ?_, ?_, ?_, entries, ?_, ?_⟩
  · intro i old next a b
    exact covered i old next (by simpa only [headData] using a)
      (by simpa only [tailData] using b)
  · have firstEpoch := congrArg Prod.fst headFrame
    have firstBalance := congrArg (fun q => q.2.1) headFrame
    have lastEpoch := congrArg Prod.fst tailFrame
    have lastBalance := congrArg (fun q => q.2.1) tailFrame
    change voted.earliestExitEpoch electra = s.earliestExitEpoch electra at firstEpoch
    change voted.exitBalanceToConsume electra = s.exitBalanceToConsume electra at firstBalance
    change t.earliestExitEpoch electra = operated.earliestExitEpoch electra at lastEpoch
    change t.exitBalanceToConsume electra = operated.exitBalanceToConsume electra at lastBalance
    rw [firstEpoch, firstBalance] at trace
    rw [lastEpoch, lastBalance]
    exact trace
  · have firstQueue := congrArg (fun q => q.2.2.2.2.toList) headFrame
    have lastQueue := congrArg (fun q => q.2.2.2.2.toList) tailFrame
    change (t.pendingPartialWithdrawals electra).data.toList =
      (operated.pendingPartialWithdrawals electra).data.toList at lastQueue
    change (voted.pendingPartialWithdrawals electra).data.toList =
      ((s.pendingPartialWithdrawals electra).data.extract
        planned.processedPartialWithdrawalsCount.toNat
        (s.pendingPartialWithdrawals electra).data.size).toList at firstQueue
    rw [lastQueue, appended, firstQueue, taken]
    simp
  · have initial := congrArg (fun q => (q.2.2.1, q.2.2.2.1)) headFrame
    have firstEpoch := congrArg Prod.fst initial
    have firstBalance := congrArg Prod.snd initial
    have lastEpoch := congrArg (fun q => q.2.2.1) tailFrame
    have lastBalance := congrArg (fun q => q.2.2.2.1) tailFrame
    change voted.earliestConsolidationEpoch electra = s.earliestConsolidationEpoch electra
      at firstEpoch
    change voted.consolidationBalanceToConsume electra = s.consolidationBalanceToConsume electra
      at firstBalance
    change t.earliestConsolidationEpoch electra = operated.earliestConsolidationEpoch electra
      at lastEpoch
    change t.consolidationBalanceToConsume electra = operated.consolidationBalanceToConsume electra
      at lastBalance
    rw [firstEpoch, firstBalance] at consTrace
    rw [lastEpoch, lastBalance]
    exact consTrace
  · intro called member
    obtain ⟨site, kept, slot, rate, first⟩ := consSites called member
    exact ⟨site, prior.trans kept, slot.trans prior.active.1, rate, first⟩
  · intro called member
    obtain ⟨site, kept, slot, rate, first⟩ := sites called member
    exact ⟨site, prior.trans kept, slot.trans prior.active.1, rate, first⟩

end EthLib.Consensus.DirectSafety
