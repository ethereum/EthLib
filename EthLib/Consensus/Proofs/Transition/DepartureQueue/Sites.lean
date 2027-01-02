module

public import EthLib.Base.Proofs.Forall2
public import EthLib.Consensus.Proofs.Transition.DepartureQueue.Charges
public import EthLib.Consensus.Proofs.Transition.DepartureQueue.Trace
public import EthLib.Consensus.Proofs.Transition.Requests
-- The proofs use the private trace bounds and the rules for composing them.
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Trace
-- The proofs use the private queue frames, including registry coverage and the site prefix.
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Frames
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.PreElectra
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
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork) {amount : Gwei} {epoch : Epoch}
    -- The exit queue, for the balance `amount`, takes `s` to `t` and gives the exit `epoch`.
    (ok : computeExitEpochAndUpdateChurn config s electra amount = .ok (t, epoch)) :
    -- Some call of the balance queue matches the step.
    ∃ call : DepartureQueueCall,
      -- The call starts from the earliest exit epoch of `s`.
      call.earliest = s.earliestExitEpoch electra ∧
      -- The call starts from the exit balance to consume of `s`.
      call.available = s.exitBalanceToConsume electra ∧
      -- The call spends `amount`.
      call.amount = amount ∧
      -- The call gives the exit `epoch`.
      call.epoch = epoch ∧
      -- The balance the call leaves is the exit balance to consume of `t`.
      call.left = t.exitBalanceToConsume electra ∧
      -- The rate of the call is the exit churn limit of `s`.
      exitChurnLimitAtFork config s = .ok call.rate ∧
      -- The first epoch of the call is the activation exit epoch of the current epoch of `s`.
      computeActivationExitEpoch preset (getCurrentEpoch s) = .ok call.first := by
  -- The result is a pair, so the equation is taken apart by its components.
  obtain ⟨run, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps ok
  exact ⟨⟨_, _, run.firstEpoch, run.perEpochChurn, amount, run.epoch, run.left, run.placed⟩,
    rfl, rfl, rfl, rfl, rfl, run.perEpochChurnOk, run.firstEpochOk⟩

/-- A consolidation scheduling operation supplies its exact balance-queue call. -/
private theorem consolidationQueueCall_of_computed {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork) {amount : Gwei} {epoch : Epoch}
    -- The consolidation queue, for `amount`, takes `s` to `t` and gives the consolidation `epoch`.
    (ok : computeConsolidationEpochAndUpdateChurn config s electra amount = .ok (t, epoch)) :
    -- Some call of the balance queue matches the step.
    ∃ call : DepartureQueueCall,
      -- The call starts from the earliest consolidation epoch of `s`.
      call.earliest = s.earliestConsolidationEpoch electra ∧
      -- The call starts from the consolidation balance to consume of `s`.
      call.available = s.consolidationBalanceToConsume electra ∧
      -- The call spends `amount`.
      call.amount = amount ∧
      -- The call gives the consolidation `epoch`.
      call.epoch = epoch ∧
      -- The balance the call leaves is the consolidation balance to consume of `t`.
      call.left = t.consolidationBalanceToConsume electra ∧
      -- The rate of the call is the consolidation churn limit of `s`.
      getConsolidationChurnLimit config s = .ok call.rate ∧
      -- The first epoch of the call is the activation exit epoch of the current epoch of `s`.
      computeActivationExitEpoch preset (getCurrentEpoch s) = .ok call.first := by
  obtain ⟨run, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps ok
  exact ⟨⟨_, _, run.firstEpoch, run.perEpochChurn, amount, run.epoch, run.left, run.placed⟩,
    rfl, rfl, rfl, rfl, rfl, run.perEpochChurnOk, run.firstEpochOk⟩

/-- An initiated exit spends its old effective balance and retains the assigned queue epoch. -/
private theorem initiateExit_call {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork) {index : ValidatorIndex}
    -- Initiating the exit of the validator at `index` takes `s` to `t`.
    (ok : initiateValidatorExit config s index = .ok t) :
    -- The state stays, or some validator `v` and some call of the balance queue match the step.
    t = s ∨ ∃ (v : Validator) (call : DepartureQueueCall),
      -- The validator at `index` of `s` is `v`.
      getValidator s index = .ok v ∧ v.exitEpoch = FAR_FUTURE_EPOCH ∧
      -- The call spends the effective balance of `v`.
      call.amount = v.effectiveBalance ∧
      -- The call starts from the earliest exit epoch of `s`.
      call.earliest = s.earliestExitEpoch electra ∧
      -- The call starts from the exit balance to consume of `s`.
      call.available = s.exitBalanceToConsume electra ∧
      -- The call gives the earliest exit epoch of `t`.
      call.epoch = t.earliestExitEpoch electra ∧
      -- The balance the call leaves is the exit balance to consume of `t`.
      call.left = t.exitBalanceToConsume electra ∧
      -- The rate of the call is the exit churn limit of `s`.
      exitChurnLimitAtFork config s = .ok call.rate ∧
      -- The first epoch of the call is the activation exit epoch of the current epoch of `s`.
      computeActivationExitEpoch preset (getCurrentEpoch s) = .ok call.first ∧
      -- The validator at `index` of `t` exits at the epoch of the call.
      ∃ next, getValidator t index = .ok next ∧ next.exitEpoch = call.epoch := by
  obtain ⟨v, found, unchanged | ⟨far, queued, epoch, withdrawable, scheduled, _, set⟩⟩ :=
    initiateValidatorExit_ok ok
  · exact .inl unchanged.2
  · have called : computeExitEpochAndUpdateChurn config (removeValidatorPqRegistration s index)
        electra v.effectiveBalance = .ok (queued, epoch) := by
      simpa only [exitEpochAndUpdateChurnAtFork, electra, ↓reduceDIte] using scheduled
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
  · have called : computeExitEpochAndUpdateChurn config (removeValidatorPqRegistration s index)
        electra v.effectiveBalance = .ok (queued, epoch) := by
      simpa only [exitEpochAndUpdateChurnAtFork, electra, ↓reduceDIte] using scheduled
    rw [getValidator_setValidator_of_ne set different]
    exact getValidator_of_validators_eq (computeExitEpochAndUpdateChurn_earliest called).2.1 _

/-- A newly assigned exit identifies the unique registry entry charged by its call. -/
private theorem initiateExit_charge {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork) {index other : ValidatorIndex} {old next : Validator}
    -- Initiating the exit of the validator at `index` takes `s` to `t`.
    (ok : initiateValidatorExit config s index = .ok t)
    -- The validator at `other` is `old` in `s`.
    (before : getValidator s other = .ok old)
    -- The validator at `other` is `next` in `t`.
    (after : getValidator t other = .ok next)
    -- The exit epoch of `old` is unset.
    (unset : old.exitEpoch = FAR_FUTURE_EPOCH)
    -- The exit epoch of `next` is assigned.
    (assigned : next.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    -- The validator index `other` is `index`.
    other = index ∧
      -- Some call of the balance queue matches the step.
      ∃ call : DepartureQueueCall,
      -- The call spends the effective balance of `old`.
      call.amount = old.effectiveBalance ∧
      -- The call gives the exit epoch of `next`.
      call.epoch = next.exitEpoch ∧
      -- The call starts from the earliest exit epoch of `s`.
      call.earliest = s.earliestExitEpoch electra ∧
      -- The call starts from the exit balance to consume of `s`.
      call.available = s.exitBalanceToConsume electra ∧
      -- The call gives the earliest exit epoch of `t`.
      call.epoch = t.earliestExitEpoch electra ∧
      -- The balance the call leaves is the exit balance to consume of `t`.
      call.left = t.exitBalanceToConsume electra ∧
      -- The rate of the call is the exit churn limit of `s`.
      exitChurnLimitAtFork config s = .ok call.rate := by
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

/-- Partial withdrawals may spend exit capacity while leaving every validator unchanged. -/
private theorem partialWithdrawal_call {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork) {index : ValidatorIndex} {v : Validator} {amount owed : Gwei}
    -- The partial withdrawal request of the validator at `index` takes `s` to `t`.
    (ok : requestPartialWithdrawal config s electra index v amount owed = .ok t) :
    -- The registry stays.
    t.validators = s.validators ∧
      -- The state stays, or some call of the balance queue matches the step.
      (t = s ∨ ∃ call : DepartureQueueCall,
        -- The call starts from the earliest exit epoch of `s`.
        call.earliest = s.earliestExitEpoch electra ∧
        -- The call starts from the exit balance to consume of `s`.
        call.available = s.exitBalanceToConsume electra ∧
        -- The call gives the earliest exit epoch of `t`.
        call.epoch = t.earliestExitEpoch electra ∧
        -- The balance the call leaves is the exit balance to consume of `t`.
        call.left = t.exitBalanceToConsume electra ∧
        -- The rate of the call is the exit churn limit of `s`.
        exitChurnLimitAtFork config s = .ok call.rate ∧
        -- The first epoch of the call is the activation exit epoch of the current epoch of `s`.
        computeActivationExitEpoch preset (getCurrentEpoch s) = .ok call.first ∧
        -- The queue of partial withdrawals gains an entry for `index` with the amount of the call.
        ∃ withdrawable : Epoch, (t.pendingPartialWithdrawals electra).data =
            (s.pendingPartialWithdrawals electra).data.push
              { validatorIndex := index
                amount := call.amount
                withdrawableEpoch := withdrawable } ∧
          -- The entry is withdrawable from the epoch of the call plus the withdrawability delay.
          withdrawable.toNat =
            call.epoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) := by
  rcases requestPartialWithdrawal_steps ok with rfl | ⟨_, queued, epoch, withdrawable, pending,
      called, delayed, appended, rfl⟩
  · exact ⟨rfl, .inl rfl⟩
  · obtain ⟨call, earliest, available, amountEq, placed, left, rate, firstOk⟩ :=
      exitQueueCall_of_computed electra called
    obtain ⟨queuedEpoch, registry, _⟩ := computeExitEpochAndUpdateChurn_earliest called
    -- The churn call changes only the exit queue, so the request appends to the old queue.
    have queue : queued.pendingPartialWithdrawals = s.pendingPartialWithdrawals := by
      obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps called
      rfl
    have sum := (Uint64.addChecked_ok_iff.mp delayed).2
    refine ⟨registry, .inr ⟨call, earliest, available, placed.trans queuedEpoch.symm,
      left, rate, firstOk, withdrawable, ?_, by rw [sum, ← placed]⟩⟩
    rw [amountEq]
    change pending.data = _
    rw [appendWithinLimit_data appended, queue]

/-- Scheduling a consolidation spends the source balance before changing its exit epoch. -/
theorem queueConsolidation_call {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork) {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    -- Queueing the consolidation of `source` into the target takes `s` to `t`.
    (ok : queueConsolidation config s electra sourceIndex source targetIndex = .ok t) :
    -- Some call of the balance queue matches the step.
    ∃ call : DepartureQueueCall,
      -- The call spends the effective balance of `source`.
      call.amount = source.effectiveBalance ∧
      -- The call starts from the earliest consolidation epoch of `s`.
      call.earliest = s.earliestConsolidationEpoch electra ∧
      -- The call starts from the consolidation balance to consume of `s`.
      call.available = s.consolidationBalanceToConsume electra ∧
      -- The call gives the earliest consolidation epoch of `t`.
      call.epoch = t.earliestConsolidationEpoch electra ∧
      -- The balance the call leaves is the consolidation balance to consume of `t`.
      call.left = t.consolidationBalanceToConsume electra ∧
      -- The rate of the call is the consolidation churn limit of `s`.
      getConsolidationChurnLimit config s = .ok call.rate ∧
      -- The first epoch of the call is the activation exit epoch of the current epoch of `s`.
      computeActivationExitEpoch preset (getCurrentEpoch s) = .ok call.first ∧
      -- The source validator of `t` exits at the epoch of the call.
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
    -- The fork is Electra or later, with validator indices `sourceIndex`, `targetIndex`, `other`.
    (electra : .pectra ≤ fork) {sourceIndex targetIndex other : ValidatorIndex}
    {source old next : Validator}
    -- The validator at `sourceIndex` of `s` is `source`.
    (sourceFound : getValidator s sourceIndex = .ok source)
    -- Queueing the consolidation of `source` into the target takes `s` to `t`.
    (ok : queueConsolidation config s electra sourceIndex source targetIndex = .ok t)
    -- The validator at `other` is `old` in `s`.
    (before : getValidator s other = .ok old)
    -- The validator at `other` is `next` in `t`.
    (after : getValidator t other = .ok next)
    -- The exit epoch of `old` is unset.
    (unset : old.exitEpoch = FAR_FUTURE_EPOCH)
    -- The exit epoch of `next` is assigned.
    (assigned : next.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    -- The validator index `other` is `sourceIndex`.
    other = sourceIndex ∧
      -- Some call of the balance queue matches the step.
      ∃ call : DepartureQueueCall,
      -- The call spends the effective balance of `old`.
      call.amount = old.effectiveBalance ∧
      -- The call gives the exit epoch of `next`.
      call.epoch = next.exitEpoch ∧
      -- The call starts from the earliest consolidation epoch of `s`.
      call.earliest = s.earliestConsolidationEpoch electra ∧
      -- The call starts from the consolidation balance to consume of `s`.
      call.available = s.consolidationBalanceToConsume electra ∧
      -- The call gives the earliest consolidation epoch of `t`.
      call.epoch = t.earliestConsolidationEpoch electra ∧
      -- The balance the call leaves is the consolidation balance to consume of `t`.
      call.left = t.consolidationBalanceToConsume electra ∧
      -- The rate of the call is the consolidation churn limit of `s`.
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

/-- A consolidation request that appended an entry, with the state it read. -/
structure ConsolidationSite (preset : Preset) where
  input : ForkedBeaconState preset
  request : ConsolidationRequest

/-- Match one indexed call to its accepted request, including both queue boundaries. -/
def ConsolidationSite.Matches (called : IndexedDepartureCall preset config)
    (site : ConsolidationSite preset) : Prop :=
  let s := site.input.state
  ∃ (electra : .pectra ≤ site.input.fork) (t : BeaconState preset site.input.fork)
    (i : ValidatorIndex) (source : Validator) (j : ValidatorIndex) (target : Validator),
    ConsolidationAccepted config s electra site.request i source j target ∧
    processConsolidationRequest config s electra site.request = .ok t ∧
    computeActivationExitEpoch preset (getCurrentEpoch s) = .ok called.call.first ∧
    getConsolidationChurnLimit config s = .ok called.call.rate ∧
    called.index = some i.toNat ∧ called.call.amount = source.effectiveBalance ∧
    s.earliestConsolidationEpoch electra = called.call.earliest ∧
    s.consolidationBalanceToConsume electra = called.call.available ∧
    t.earliestConsolidationEpoch electra = called.call.epoch ∧
    t.consolidationBalanceToConsume electra = called.call.left

/-- The ordered pairing supplies the site of each call. -/
private theorem consolidationCallSites_of_matches
    {calls : List (IndexedDepartureCall preset config)} {sites : List (ConsolidationSite preset)}
    (paired : List.Forall₂ ConsolidationSite.Matches calls sites) :
    ConsolidationCallSites preset config calls (sites.map (·.input)) := by
  intro called member
  obtain ⟨site, present, _, _, _, _, _, _, _, _, first, rate, -⟩ :=
    exists_mem_of_forall₂ paired member
  exact ⟨site.input, List.mem_map_of_mem present, first, rate⟩

private theorem queueConsolidation_indexedTrace_site {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork) {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    {target : Validator} {request : ConsolidationRequest}
    -- The request passes each check.
    (accepted : ConsolidationAccepted config s electra request sourceIndex source
      targetIndex target)
    -- Processing the request gives `t`.
    (stepped : processConsolidationRequest config s electra request = .ok t) :
    -- Some indexed call of the balance queue matches the step.
    ∃ called : IndexedDepartureCall preset config,
      -- The indexed call charges the source of this request at this site.
      ConsolidationSite.Matches called { input := ⟨fork, s⟩, request := request } ∧
      -- The call takes the consolidation queue of `s` to that of `t`.
      DepartureQueueTrace (s.earliestConsolidationEpoch electra)
        (s.consolidationBalanceToConsume electra) [called.call]
        (t.earliestConsolidationEpoch electra) (t.consolidationBalanceToConsume electra) ∧
      -- The call appends no partial withdrawal.
      called.entry = none ∧
      -- Each validator with an exit newly assigned from `s` to `t` matches the call.
      ∀ other old next, getValidator s other = .ok old → getValidator t other = .ok next →
        old.exitEpoch = FAR_FUTURE_EPOCH → next.exitEpoch ≠ FAR_FUTURE_EPOCH →
        -- The call is tagged with that validator.
        called.index = some other.toNat ∧
          -- The validator exits at the epoch of the call.
          called.call.epoch = next.exitEpoch ∧
          -- The effective balance of the validator in `s` is the amount of the call.
          called.call.amount = old.effectiveBalance := by
  have ok := (processConsolidationRequest_eq_queueConsolidation accepted).symm.trans stepped
  obtain ⟨call, amount, earliest, available, placed, left, rate, firstOk, later, read, epoch⟩ :=
    queueConsolidation_call electra ok
  have sourceFound := getValidator_eq_ok_iff.mpr accepted.sourceAt
  refine ⟨⟨some sourceIndex.toNat, call, none, by simp, nofun⟩, ?_, ?_, rfl, ?_⟩
  · exact ⟨electra, t, sourceIndex, source, targetIndex, target, accepted, stepped, firstOk,
      rate, rfl, amount, earliest.symm, available.symm, placed.symm, left.symm⟩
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

/-- A partial withdrawal request keeps the registry and makes at most one untagged exit call. -/
private theorem partial_exit_site {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork) {index : ValidatorIndex} {v : Validator} {amount owed : Gwei}
    -- The partial withdrawal request of the validator at `index` takes `s` to `t`.
    (ok : requestPartialWithdrawal config s electra index v amount owed = .ok t) :
    -- The registry stays.
    t.validators = s.validators ∧
      -- Some list of indexed calls matches the step.
      ∃ calls : List (IndexedDepartureCall preset config),
      -- The calls take the exit queue of `s` to that of `t`.
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
      -- The calls append their entries, in order, to the queue of partial withdrawals.
      PartialsAppended electra s t calls ∧
      -- Each call is tagged with no validator.
      ∀ called ∈ calls, called.index = none ∧
        -- The rate of the call is the exit churn limit of `s`.
        exitChurnLimitAtFork config s = .ok called.call.rate ∧
        -- The first epoch of the call is the activation exit epoch of the current epoch of `s`.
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

/-- An exit makes at most one call, tagged with the exiting validator. -/
private theorem initiate_exit_site {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork) {index : ValidatorIndex}
    -- Initiating the exit of the validator at `index` takes `s` to `t`.
    (ok : initiateValidatorExit config s index = .ok t) :
    -- Some list of indexed calls matches the step.
    ∃ calls : List (IndexedDepartureCall preset config),
      -- The calls take the exit queue of `s` to that of `t`.
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
      -- The calls append their entries, in order, to the queue of partial withdrawals.
      PartialsAppended electra s t calls ∧
      -- The rate of each call is the exit churn limit of `s`.
      (∀ called ∈ calls, exitChurnLimitAtFork config s = .ok called.call.rate ∧
        -- The first epoch of the call is the activation exit epoch of the current epoch of `s`.
        computeActivationExitEpoch preset (getCurrentEpoch s) = .ok called.call.first) ∧
      -- Each validator with an exit newly assigned from `s` to `t` has a call of the list.
      ∀ other old next, getValidator s other = .ok old → getValidator t other = .ok next →
        old.exitEpoch = FAR_FUTURE_EPOCH → next.exitEpoch ≠ FAR_FUTURE_EPOCH →
        -- The call is tagged with that validator.
        ∃ called ∈ calls, called.index = some other.toNat ∧
          -- The call gives its exit epoch and spends its effective balance in `s`.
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

/-- A registry entry update makes exit calls only through an ejection. -/
private theorem registry_entry_exit_site {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- Each position of the registry of `s` fits a 64-bit validator index.
    (indexable : s.RegistryIndexable) {activation : Epoch}
    -- The update of the registry entry at `index` takes `s` to `t`.
    {index : Nat} (ok : updateRegistryEntryElectra config activation s index = .ok t) :
    -- Some list of indexed calls matches the step.
    ∃ calls : List (IndexedDepartureCall preset config),
      -- The calls take the exit queue of `s` to that of `t`.
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
      -- The calls cover every newly assigned exit from `s` to `t`.
      DepartureCoverage s t calls ∧
      -- The calls append their entries, in order, to the queue of partial withdrawals.
      PartialsAppended electra s t calls ∧
      -- The rate of each call is the exit churn limit of `s`.
      ∀ called ∈ calls, exitChurnLimitAtFork config s = .ok called.call.rate ∧
        -- The first epoch of the call is the activation exit epoch of the current epoch of `s`.
        computeActivationExitEpoch preset (getCurrentEpoch s) = .ok called.call.first := by
  obtain ⟨_, found, ⟨-, _, -, set⟩ | ⟨-, -, _, -, exited⟩ | ⟨-, -, -, set⟩ | ⟨-, -, -, rfl⟩⟩ :=
    updateRegistryEntryElectra_steps ok
  · have covered := DepartureCoverage.setValidatorAt (config := config) found set rfl
    obtain ⟨_, rfl⟩ := setValidatorAt_ok set
    exact ⟨[], .nil _ _, covered, .of_kept rfl, by simp⟩
  · obtain ⟨calls, trace, appended, sites, covered⟩ := initiate_exit_site electra exited
    exact ⟨calls, trace, DepartureCoverage.of_accessor indexable covered, appended, sites⟩
  · have covered := DepartureCoverage.setValidatorAt (config := config) found set rfl
    obtain ⟨_, rfl⟩ := setValidatorAt_ok set
    exact ⟨[], .nil _ _, covered, .of_kept rfl, by simp⟩
  · exact ⟨[], .nil _ _, DepartureCoverage.of_data rfl, .of_kept rfl, by simp⟩

/-- A slashing makes the exit calls of its exit, and covers the slashed validator. -/
private theorem slashing_exit_site {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- Each position of the registry of `s` fits a 64-bit validator index.
    (indexable : s.RegistryIndexable)
    {index : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    -- The slashing of the validator at `index` takes `s` to `t`.
    (ok : slashValidator config s index whistleblower = .ok t) :
    -- Some list of indexed calls matches the step.
    ∃ calls : List (IndexedDepartureCall preset config),
      -- The calls take the exit queue of `s` to that of `t`.
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
      -- The calls cover every newly assigned exit from `s` to `t`.
      DepartureCoverage s t calls ∧
      -- The calls append their entries, in order, to the queue of partial withdrawals.
      PartialsAppended electra s t calls ∧
      -- The rate of each call is the exit churn limit of `s`.
      ∀ called ∈ calls, exitChurnLimitAtFork config s = .ok called.call.rate ∧
        -- The first epoch of the call is the activation exit epoch of the current epoch of `s`.
        computeActivationExitEpoch preset (getCurrentEpoch s) = .ok called.call.first := by
  obtain ⟨run, done⟩ := slashValidator_ok ok
  obtain ⟨calls, trace, appended, sites, covered⟩ := initiate_exit_site electra run.exitedOk
  -- From Gloas the result also cancels builder payments, which no queue reads.
  rw [run.result_writes] at done
  subst t
  have registry := (increaseBalance_validators run.whistleblowerPaidOk).trans
    ((increaseBalance_validators run.raisedOk).trans (decreaseBalance_validators run.loweredOk))
  have frame :
      departureQueues electra run.whistleblowerPaid = departureQueues electra run.exited := by
    rw [departureQueues_increase electra run.whistleblowerPaidOk,
      departureQueues_increase electra run.raisedOk,
      departureQueues_decrease electra run.loweredOk]
    obtain ⟨_, marked⟩ := setValidator_ok run.markedOk
    rw [marked]
    rfl
  refine ⟨calls, ?_, DepartureCoverage.of_accessor indexable ?_,
    appended.kept_right (congrArg (fun q => q.2.2.2.2) frame), sites⟩
  · have epoch := congrArg Prod.fst frame
    have balance := congrArg (fun q => q.2.1) frame
    change run.whistleblowerPaid.earliestExitEpoch electra = run.exited.earliestExitEpoch electra
      at epoch
    change
      run.whistleblowerPaid.exitBalanceToConsume electra = run.exited.exitBalanceToConsume electra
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
    -- An operation on a state and an item.
    {operation : BeaconState preset fork → α → Except ε (BeaconState preset fork)}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- A property of the states that the fold keeps.
    (invariant : BeaconState preset fork → Prop)
    -- Each successful operation from a state with the property has a list of indexed calls.
    (localTrace : ∀ s item t, operation s item = .ok t → invariant s →
      ∃ calls : List (IndexedDepartureCall preset config),
        -- The calls take the exit queue of `s` to that of `t`.
        DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
          (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
        -- The calls cover every newly assigned exit from `s` to `t`.
        DepartureCoverage s t calls ∧
        -- The calls append their entries, in order, to the queue of partial withdrawals.
        PartialsAppended electra s t calls ∧
        -- The rate of each call is the exit churn limit of `s`.
        ∀ called ∈ calls, exitChurnLimitAtFork config s = .ok called.call.rate ∧
          -- The first epoch of the call is the activation exit epoch of the current epoch of `s`.
          computeActivationExitEpoch preset (getCurrentEpoch s) = .ok called.call.first)
    -- Each successful operation keeps each validator at its position, with its assigned epochs.
    (lifecycle : ∀ s item t, operation s item = .ok t → RegistryLifecycle s t)
    -- Each successful operation from a state with the property meets three more facts.
    (frame : ∀ s item t, operation s item = .ok t → invariant s →
      -- The registry does not shrink, and the operation keeps activity and effective balances.
      SitePrefix s t ∧
        -- The operation keeps the slot.
        t.slot = s.slot ∧
        -- The state after the operation has the property.
        invariant t)
    {items : List α} {s t : BeaconState preset fork}
    -- The fold of the operation over `items` takes `s` to `t`.
    (ok : items.foldlM operation s = .ok t)
    -- The state `s` has the property.
    (initial : invariant s) :
    -- Some list of indexed calls matches the fold.
    ∃ calls : List (IndexedDepartureCall preset config),
      -- The calls take the exit queue of `s` to that of `t`.
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
      -- The calls cover every newly assigned exit from `s` to `t`.
      DepartureCoverage s t calls ∧
      -- The calls append their entries, in order, to the queue of partial withdrawals.
      PartialsAppended electra s t calls ∧
      -- Each call reads some state `site`.
      ∀ called ∈ calls, ∃ site : BeaconState preset fork,
        -- From `s` to `site`, the registry never shrinks, and activity and effective balances stay.
        SitePrefix s site ∧
        -- The slot of `site` is that of `s`.
        site.slot = s.slot ∧
        -- The rate of the call is the exit churn limit of `site`.
        exitChurnLimitAtFork config site = .ok called.call.rate ∧
        -- The first epoch of the call is the activation exit epoch of the current epoch of `site`.
        computeActivationExitEpoch preset (getCurrentEpoch site) = .ok called.call.first := by
  induction items generalizing s with
  | nil =>
    cases ok
    exact ⟨[], .nil _ _, .of_data rfl, .of_kept rfl, by simp⟩
  | cons item items ih =>
    simp only [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨middle, stepped, rest⟩ := ok
    obtain ⟨first, firstTrace, firstCoverage, firstAppended, firstSites⟩ :=
      localTrace s item middle stepped initial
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
  obtain ⟨_, found, ⟨-, _, -, set⟩ | ⟨-, -, _, -, exited⟩ | ⟨-, -, eligible, set⟩ |
      ⟨-, -, -, rfl⟩⟩ := updateRegistryEntryElectra_steps ok
  · exact activeStep_setValidatorAt found (fun _ _ => by simp only [isActiveValidator]) set
  · exact activeStep_initiateValidatorExit exited
  · simp only [isEligibleForActivation, Bool.and_eq_true, beq_iff_eq] at eligible
    exact activeStep_setValidatorAt found (fun _ le => isActiveValidator_eq_of_activation
      (.inl eligible.2) (activityFixedEpoch_lt_of_toNat_lt later) le) set
  · exact .refl _

private theorem registry_fold_exit_sites {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- Each position of the registry of `s` fits a 64-bit validator index.
    (indexable : s.RegistryIndexable) {activation : Epoch}
    {indices : List Nat}
    -- The epoch `activation` is past the seed lookahead of the current epoch of `s`.
    (later : (getCurrentEpoch s).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < activation.toNat)
    -- The updates of the registry entries at `indices` take `s` to `t`.
    (ok : indices.foldlM (updateRegistryEntryElectra config activation) s = .ok t) :
    -- Some list of indexed calls matches the updates.
    ∃ calls : List (IndexedDepartureCall preset config),
      -- The calls take the exit queue of `s` to that of `t`.
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
      -- The calls cover every newly assigned exit from `s` to `t`.
      DepartureCoverage s t calls ∧
      -- The calls append their entries, in order, to the queue of partial withdrawals.
      PartialsAppended electra s t calls ∧
      -- Each call reads some state `site`.
      ∀ called ∈ calls, ∃ site : BeaconState preset fork,
        -- From `s` to `site`, the registry never shrinks, and activity and effective balances stay.
        SitePrefix s site ∧
        -- The slot of `site` is that of `s`.
        site.slot = s.slot ∧
        -- The rate of the call is the exit churn limit of `site`.
        exitChurnLimitAtFork config site = .ok called.call.rate ∧
        -- The first epoch of the call is the activation exit epoch of the current epoch of `site`.
        computeActivationExitEpoch preset (getCurrentEpoch site) = .ok called.call.first := by
  apply exit_sites_fold electra
    (fun state => (getCurrentEpoch state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat <
      activation.toNat ∧ state.RegistryIndexable)
    (fun _ _ _ computed bound => registry_entry_exit_site electra bound.2 computed)
    ?_ ?_ ok ⟨later, indexable⟩
  · intro a index b computed
    obtain ⟨_, found, ⟨-, _, -, set⟩ | ⟨-, -, _, -, exited⟩ | ⟨-, -, eligible, set⟩ |
        ⟨-, -, -, rfl⟩⟩ := updateRegistryEntryElectra_steps computed
    · exact .setValidatorAt found set ⟨fun _ => rfl, fun _ => rfl⟩
    · exact registryLifecycle_initiateValidatorExit exited
    · have far := activationEpoch_of_isEligibleForActivation eligible
      exact .setValidatorAt found set ⟨fun set => absurd far set, fun _ => rfl⟩
    · exact .refl _
  · intro a index b computed bound
    have framed := registry_entry_site_frame bound.1 computed
    refine ⟨framed.1, framed.2, ?_, ?_⟩
    · simpa only [getCurrentEpoch, framed.2] using bound.1
    · exact (sameSizes_updateRegistryEntryElectra computed).1.trans_le bound.2

private theorem withdrawal_request_exit_site {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- Each position of the registry of `s` fits a 64-bit validator index.
    (indexable : s.RegistryIndexable) {request : WithdrawalRequest}
    -- The withdrawal request takes `s` to `t`.
    (ok : processWithdrawalRequest config s electra request = .ok t) :
    -- Some list of indexed calls matches the step.
    ∃ calls : List (IndexedDepartureCall preset config),
      -- The calls take the exit queue of `s` to that of `t`.
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
      -- The calls cover every newly assigned exit from `s` to `t`.
      DepartureCoverage s t calls ∧
      -- The calls append their entries, in order, to the queue of partial withdrawals.
      PartialsAppended electra s t calls ∧
      -- The rate of each call is the exit churn limit of `s`.
      ∀ called ∈ calls, exitChurnLimitAtFork config s = .ok called.call.rate ∧
        -- The first epoch of the call is the activation exit epoch of the current epoch of `s`.
        computeActivationExitEpoch preset (getCurrentEpoch s) = .ok called.call.first := by
  rcases withdrawalRequest_cases ok with same | ⟨index, _, _, exited⟩ |
    ⟨index, v, owed, _, withdrawn⟩
  · subst t
    exact ⟨[], .nil _ _, .of_data rfl, .of_kept rfl, by simp⟩
  · obtain ⟨calls, trace, appended, sites, covered⟩ := initiate_exit_site electra exited
    exact ⟨calls, trace, DepartureCoverage.of_accessor indexable covered, appended, sites⟩
  · obtain ⟨registry, calls, trace, appended, sites⟩ := partial_exit_site electra withdrawn
    refine ⟨calls, trace, ?_, appended, fun called member => (sites called member).2⟩
    intro i old next before after unset assigned
    have equal := Option.some.inj
      (before.symm.trans (by simpa only [registry] using after))
    exact False.elim (assigned (equal ▸ unset))

private theorem withdrawal_fold_exit_sites {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- Each position of the registry of `s` fits a 64-bit validator index.
    (indexable : s.RegistryIndexable)
    {requests : List WithdrawalRequest}
    -- The withdrawal requests take `s` to `t`.
    (ok : requests.foldlM (processWithdrawalRequest config · electra ·) s = .ok t) :
    -- Some list of indexed calls matches the requests.
    ∃ calls : List (IndexedDepartureCall preset config),
      -- The calls take the exit queue of `s` to that of `t`.
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
      -- The calls cover every newly assigned exit from `s` to `t`.
      DepartureCoverage s t calls ∧
      -- The calls append their entries, in order, to the queue of partial withdrawals.
      PartialsAppended electra s t calls ∧
      -- Each call reads some state `site`.
      ∀ called ∈ calls, ∃ site : BeaconState preset fork,
        -- From `s` to `site`, the registry never shrinks, and activity and effective balances stay.
        SitePrefix s site ∧
        -- The slot of `site` is that of `s`.
        site.slot = s.slot ∧
        -- The rate of the call is the exit churn limit of `site`.
        exitChurnLimitAtFork config site = .ok called.call.rate ∧
        -- The first epoch of the call is the activation exit epoch of the current epoch of `site`.
        computeActivationExitEpoch preset (getCurrentEpoch site) = .ok called.call.first := by
  apply exit_sites_fold electra BeaconState.RegistryIndexable
    (fun _ _ _ computed bound => withdrawal_request_exit_site electra bound computed)
    (fun _ _ _ computed => registryLifecycle_processWithdrawalRequest computed) ?_ ok indexable
  intro a request b computed bound
  have framed := frame_processWithdrawalRequest computed
  exact ⟨⟨framed.registryGrows, activeStep_processWithdrawalRequest computed,
    effectiveKept_withdrawalRequest computed⟩, framed.slot,
    (sameSizes_processWithdrawalRequest computed).1.trans_le bound⟩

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

/-- Calls that read a state with the slot of `s` start no earlier than the epoch of `s`. -/
private theorem exit_sites_bounds {fork : Fork} {s : BeaconState preset fork}
    -- The exit churn limit of `s`, when it is computed, is at most `exitCap`.
    (exitCap : Nat) (below : ExitRateBelow config exitCap s)
    {calls : List (IndexedDepartureCall preset config)}
    -- Each call reads some state `site`.
    (sites : ∀ called ∈ calls, ∃ site : BeaconState preset fork,
      -- From `s` to `site`, the registry never shrinks, and activity and effective balances stay.
      SitePrefix s site ∧
      -- The slot of `site` is that of `s`.
      site.slot = s.slot ∧
      -- The rate of the call is the exit churn limit of `site`.
      exitChurnLimitAtFork config site = .ok called.call.rate ∧
      -- The first epoch of the call is the activation exit epoch of the current epoch of `site`.
      computeActivationExitEpoch preset (getCurrentEpoch site) = .ok called.call.first) :
    -- Every call starts no earlier than the epoch past the seed lookahead of the epoch of `s`.
    DepartureCallsFrom ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
      calls ∧
      -- The rate of every call is at most `exitCap`.
      ∀ called ∈ calls,
      called.call.rate.toNat ≤ exitCap := by
  refine ⟨callsFrom_of_sites fun called member => ?_, fun called member => ?_⟩
  · obtain ⟨site, _, slot, _, first⟩ := sites called member
    exact ⟨site, slot, first⟩
  · obtain ⟨_, kept, _, rate, _⟩ := sites called member
    exact ExitRateBelow.of_prefix kept below _ rate

/-- From Electra, an epoch calls the exit queue only in its registry updates. -/
private theorem epoch_registry_cut {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The epoch transition takes `s` to `t`.
    (ok : processEpoch config checks s = .ok t) :
    -- The registry updates of the epoch take some state `rewarded` to `registered`.
    ∃ rewarded registered, processRegistryUpdates config rewarded = .ok registered ∧
      -- The slot of `rewarded` is that of `s`.
      rewarded.slot = s.slot ∧
      -- The registry of `rewarded` is that of `s`.
      rewarded.validators = s.validators ∧
      -- Each list of calls with these three properties for the updates has them for the epoch.
      ∀ calls : List (IndexedDepartureCall preset config),
        -- The calls take the exit queue of `rewarded` to that of `registered`.
        DepartureQueueTrace (rewarded.earliestExitEpoch electra)
          (rewarded.exitBalanceToConsume electra) (calls.map (·.call))
          (registered.earliestExitEpoch electra) (registered.exitBalanceToConsume electra) →
        -- The calls cover every newly assigned exit from `rewarded` to `registered`.
        DepartureCoverage rewarded registered calls →
        -- The calls append their entries, in order, to the queue of partial withdrawals.
        PartialsAppended electra rewarded registered calls →
        -- The calls then take the exit queue of `s` to that of `t`.
        DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
          (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
        -- The list covers every newly assigned exit from `s` to `t`.
        DepartureCoverage s t calls ∧
        -- The list appends its entries from `s` to `t` too.
        PartialsAppended electra s t calls := by
  -- Cut the stage schedule at registry updates, the only stage that calls the exit queue.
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
      by rintro rfl; simp at member⟩, epochStage_departureQueues electra edge other⟩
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
    exact ⟨epochStage_departureQueues electra edge other, epochStage_coverage edge other⟩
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

/-- From Electra, an epoch spends departure capacity only in the registry's exit calls. -/
private theorem epoch_indexedTrace {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- Each position of the registry of `s` fits a 64-bit validator index.
    (indexable : s.RegistryIndexable)
    -- The exit churn limit of `s`, when it is computed, is at most `exitCap`.
    (exitCap : Nat) (below : ExitRateBelow config exitCap s)
    -- The epoch transition takes `s` to `t`.
    (ok : processEpoch config checks s = .ok t) :
    -- Some list of indexed calls matches the epoch.
    ∃ calls : List (IndexedDepartureCall preset config),
      -- Every call starts no earlier than the epoch past the seed lookahead of the epoch of `s`.
      DepartureCallsFrom ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) calls ∧
      -- The calls take the exit queue of `s` to that of `t`.
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
      -- The calls cover every newly assigned exit from `s` to `t`.
      DepartureCoverage s t calls ∧
      -- The rate of every call is at most `exitCap`.
      (∀ called ∈ calls,
        called.call.rate.toNat ≤ exitCap) ∧
      -- The calls append their entries, in order, to the queue of partial withdrawals.
      PartialsAppended electra s t calls := by
  obtain ⟨rewarded, registered, entriesOk, slot, same, cut⟩ := epoch_registry_cut electra ok
  obtain ⟨activation, computed, entries⟩ :=
    processRegistryUpdates_ok_of_electra electra entriesOk
  have exactEpoch := (computeActivationExitEpoch_ok_iff.mp computed).2
  have later : (getCurrentEpoch rewarded).toNat + preset.MAX_SEED_LOOKAHEAD.toNat <
      activation.toNat := by omega
  obtain ⟨calls, queued, covered, appended, sites⟩ :=
    registry_fold_exit_sites electra
      (by unfold BeaconState.RegistryIndexable; rw [same]; exact indexable) later entries
  have belowRewarded : ExitRateBelow config exitCap rewarded :=
    ExitRateBelow.of_validators (congrArg (·.data) same) slot below
  obtain ⟨firsts, rates⟩ := exit_sites_bounds exitCap belowRewarded sites
  obtain ⟨trace, coverage, partials⟩ := cut calls queued covered appended
  refine ⟨calls, ?_, trace, coverage, rates, partials⟩
  simpa only [getCurrentEpoch, slot] using firsts

/-- Slot caching and increment preserve epoch charge coverage and its pre-update amounts. -/
private theorem slot_indexedTrace {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- Each position of the registry of `s` fits a 64-bit validator index.
    (indexable : s.RegistryIndexable)
    -- The exit churn limit of `s`, when it is computed, is at most `exitCap`.
    (exitCap : Nat) (below : ExitRateBelow config exitCap s)
    -- One slot step takes `s` to `t`.
    (ok : advanceSlot config checks s = .ok t) :
    -- Some list of indexed calls matches the slot.
    ∃ calls : List (IndexedDepartureCall preset config),
      -- Every call starts no earlier than the epoch past the seed lookahead of the epoch of `s`.
      DepartureCallsFrom ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) calls ∧
      -- The calls take the exit queue of `s` to that of `t`.
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
      -- The calls cover every newly assigned exit from `s` to `t`.
      DepartureCoverage s t calls ∧
      -- The rate of every call is at most `exitCap`.
      (∀ called ∈ calls,
        called.call.rate.toNat ≤ exitCap) ∧
      -- The calls append their entries, in order, to the queue of partial withdrawals.
      PartialsAppended electra s t calls := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have advance := run.epochedOk
  rw [cachedEq] at advance
  obtain ⟨_, advance⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases advance
  · obtain ⟨calls, firsts, trace, covered, rates, appended⟩ :=
      epoch_indexedTrace electra (by exact indexable) exitCap
        (ExitRateBelow.of_validators (by rfl) (by rfl) below) advance
    exact ⟨calls, firsts, trace, covered, rates, appended⟩
  · rw [AdvanceSlotRun.result, same]
    exact ⟨[], by simp [DepartureCallsFrom], .nil _ _, .of_data rfl, by simp, .of_kept rfl⟩

/-- Record the input of a request that appended a pending consolidation. -/
private def consolidationRequestSites {fork : Fork} (electra : .pectra ≤ fork)
    (state after : BeaconState preset fork) (request : ConsolidationRequest) :
    List (ConsolidationSite preset) :=
  if (after.pendingConsolidations electra).data.size ≠
      (state.pendingConsolidations electra).data.size then
    [{ input := ⟨fork, state⟩, request := request }]
  else []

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

/-- An ignored request or credential switch records no site, and a queued one records its input. -/
private theorem consolidationRequest_sites_cases {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork) {request : ConsolidationRequest}
    -- The consolidation request takes `s` to `t`.
    (ok : processConsolidationRequest config s electra request = .ok t) :
    -- The request records no site.
    (consolidationRequestSites electra s t request = [] ∧
      -- The request keeps the departure queues and the partial withdrawals.
      departureQueues electra t = departureQueues electra s ∧
      -- The request assigns no new exit.
      DepartureCoverage (config := config) s t []) ∨
    -- Or the request records `s` as its one site.
    ∃ sourceIndex source targetIndex target,
      consolidationRequestSites electra s t request = [{ input := ⟨fork, s⟩, request := request }] ∧
      -- The request passes the consolidation checks at the recorded input.
      ConsolidationAccepted config s electra request sourceIndex source targetIndex target := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switched⟩ |
    ⟨sourceIndex, source, targetIndex, target, accepted, queued⟩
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
    exact .inr ⟨sourceIndex, source, targetIndex, target, by simp [consolidationRequestSites, grew],
      accepted⟩

/-- Replay requests in order, retaining each actual consolidation queue input. -/
private def consolidationRequestsSites {fork : Fork} (config : Config) (electra : .pectra ≤ fork)
    (state : BeaconState preset fork) : List ConsolidationRequest →
      Except TransitionError (BeaconState preset fork × List (ConsolidationSite preset))
  | [] => pure (state, [])
  | request :: rest => do
    let next ← processConsolidationRequest config state electra request
    let (last, later) ← consolidationRequestsSites config electra next rest
    return (last, consolidationRequestSites electra state next request ++ later)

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
    exact ⟨consolidationRequestSites electra s next request ++ sites, by
      simp only [consolidationRequestsSites, stepped, replayed, bind, Except.bind, pure,
        Except.pure]⟩

private theorem consolidationRequestSites_input {fork : Fork}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {request : ConsolidationRequest}
    (site : ForkedBeaconState preset)
    (member : site ∈ (consolidationRequestSites electra s t request).map (·.input)) :
    site = ⟨fork, s⟩ := by
  unfold consolidationRequestSites at member
  split at member
  · simpa using member
  · simp at member

private theorem consolidationRequestsSites_prefix {fork : Fork}
    {electra : .pectra ≤ fork} {s t : BeaconState preset fork}
    {sites : List (ConsolidationSite preset)} {requests : List ConsolidationRequest}
    (ok : consolidationRequestsSites config electra s requests = .ok (t, sites))
    (site : ForkedBeaconState preset) (member : site ∈ sites.map (·.input)) :
    ∃ u : BeaconState preset fork, site = ⟨fork, u⟩ ∧ SitePrefix s u := by
  induction requests generalizing s sites with
  | nil => cases ok; simp at member
  | cons request rest ih =>
    simp only [consolidationRequestsSites, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨next, stepped, ⟨last, later⟩, replayed, rfl, rfl⟩ := ok
    rw [List.map_append] at member
    rcases List.mem_append.mp member with first | tail
    · exact ⟨s, consolidationRequestSites_input site first, .refl s⟩
    · obtain ⟨u, same, kept⟩ := ih replayed tail
      exact ⟨u, same, (SitePrefix.mk
        (frame_processConsolidationRequest stepped).registryGrows
        (activeStep_processConsolidationRequest stepped)
        (effectiveKept_consolidationRequest stepped)).trans kept⟩

private theorem consolidationRequestsSites_indexedTrace_sites {fork : Fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork) {s t : BeaconState preset fork}
    -- Each position of the registry of `s` fits a 64-bit validator index.
    (indexable : s.RegistryIndexable)
    {sites : List (ConsolidationSite preset)} {requests : List ConsolidationRequest}
    -- The replay of the consolidation requests from `s` gives `t` and the sites `sites`.
    (ok : consolidationRequestsSites config electra s requests = .ok (t, sites))
    -- The consolidation requests take `s` to `t`.
    (folded : requests.foldlM (processConsolidationRequest config · electra ·) s = .ok t) :
    -- Some list of indexed calls matches the requests.
    ∃ calls : List (IndexedDepartureCall preset config),
      -- The calls take the consolidation queue of `s` to that of `t`.
      DepartureQueueTrace (s.earliestConsolidationEpoch electra)
        (s.consolidationBalanceToConsume electra) (calls.map (·.call))
        (t.earliestConsolidationEpoch electra) (t.consolidationBalanceToConsume electra) ∧
      -- The calls cover every newly assigned exit from `s` to `t`.
      DepartureCoverage s t calls ∧
      -- The calls match the accepted requests in order.
      List.Forall₂ ConsolidationSite.Matches calls sites ∧
      -- No call appends a partial withdrawal.
      ∀ called ∈ calls, called.entry = none := by
  induction requests generalizing s sites with
  | nil =>
    cases ok
    exact ⟨[], .nil _ _, DepartureCoverage.of_data rfl, .nil, by simp⟩
  | cons request rest ih =>
    simp only [consolidationRequestsSites, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨middle, stepped, ⟨last, later⟩, replayed, rfl, rfl⟩ := ok
    obtain ⟨foldedMiddle, foldedStep, foldedRest⟩ := bind_ok_iff.mp folded
    have same := Except.ok.inj (foldedStep.symm.trans stepped)
    subst foldedMiddle
    obtain ⟨tailCalls, tail, tailCoverage, tailSites, tailEntries⟩ := ih
      ((sameSizes_processConsolidationRequest stepped).1.trans_le indexable) replayed foldedRest
    have tailLifecycle := RegistryLifecycle.foldlM
      (fun _ _ _ computed => registryLifecycle_processConsolidationRequest computed) foldedRest
    rcases consolidationRequest_sites_cases electra stepped with ⟨recorded, frame, coverage⟩ |
      ⟨sourceIndex, source, targetIndex, target, recorded, accepted⟩
    · rw [recorded, List.nil_append]
      have epoch := congrArg (fun q => q.2.2.1) frame
      have balance := congrArg (fun q => q.2.2.2.1) frame
      change middle.earliestConsolidationEpoch electra = s.earliestConsolidationEpoch electra
        at epoch
      change middle.consolidationBalanceToConsume electra =
        s.consolidationBalanceToConsume electra at balance
      rw [epoch, balance] at tail
      exact ⟨tailCalls, tail, coverage.append_of_effectiveKept tailCoverage
        (registryLifecycle_processConsolidationRequest stepped) tailLifecycle
        (effectiveKept_consolidationRequest stepped), tailSites, tailEntries⟩
    · rw [recorded]
      obtain ⟨call, paired, head, entry, covered⟩ :=
        queueConsolidation_indexedTrace_site electra accepted stepped
      have coverage : DepartureCoverage s middle [call] :=
        DepartureCoverage.of_accessor indexable (by
          intro other old next before after unset assigned
          exact ⟨call, List.mem_singleton_self _,
            covered other old next before after unset assigned⟩)
      refine ⟨call :: tailCalls, head.append tail, ?_, ?_, ?_⟩
      · exact coverage.append_of_effectiveKept tailCoverage
          (registryLifecycle_processConsolidationRequest stepped) tailLifecycle
          (effectiveKept_consolidationRequest stepped)
      · exact .cons paired tailSites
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
private theorem executionRequests_queueFrames {fork : Fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The states `s`, `deposited`, `withdrawn`, `t` and the lists of requests between them.
    {s deposited withdrawn t : BeaconState preset fork}
    {deposits : List DepositRequest} {withdrawals : List WithdrawalRequest}
    {consolidations : List ConsolidationRequest}
    -- The deposit requests take `s` to `deposited`.
    (depositedOk : deposits.foldlM (processDepositRequest · electra ·) s = .ok deposited)
    -- The withdrawal requests take `deposited` to `withdrawn`.
    (withdrawnOk : withdrawals.foldlM (processWithdrawalRequest config · electra ·)
      deposited = .ok withdrawn)
    -- The consolidation requests take `withdrawn` to `t`.
    (consolidatedOk : consolidations.foldlM (processConsolidationRequest config · electra ·)
      withdrawn = .ok t) :
    -- The deposit requests keep the departure queues and the partial withdrawals.
    departureQueues electra deposited = departureQueues electra s ∧
      -- Withdrawal requests keep the earliest epoch and the balance to consume of consolidations.
      ((departureQueues electra withdrawn).2.2.1, (departureQueues electra withdrawn).2.2.2.1) =
        ((departureQueues electra deposited).2.2.1, (departureQueues electra deposited).2.2.2.1) ∧
      -- The consolidation requests keep the earliest exit epoch.
      t.earliestExitEpoch electra = withdrawn.earliestExitEpoch electra ∧
      -- The consolidation requests keep the exit balance to consume.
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

private theorem executionRequests_sites {fork : Fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The states `s`, `deposited`, `withdrawn` and `t` around the folds.
    {s deposited withdrawn t : BeaconState preset fork}
    -- Each position of the registry of `s` fits a 64-bit validator index.
    (indexable : s.RegistryIndexable)
    -- The lists `deposits`, `withdrawals`, `consolidations` of requests, and the list `sites`.
    {deposits : List DepositRequest} {withdrawals : List WithdrawalRequest}
    {consolidations : List ConsolidationRequest} {sites : List (ConsolidationSite preset)}
    -- The deposit requests take `s` to `deposited`.
    (depositedOk : deposits.foldlM (processDepositRequest · electra ·) s = .ok deposited)
    -- The withdrawal requests take `deposited` to `withdrawn`.
    (withdrawnOk : withdrawals.foldlM (processWithdrawalRequest config · electra ·)
      deposited = .ok withdrawn)
    -- The consolidation requests take `withdrawn` to `t`.
    (consolidatedOk : consolidations.foldlM (processConsolidationRequest config · electra ·)
      withdrawn = .ok t)
    -- The replay of the consolidation requests from `withdrawn` gives `t` and `sites`.
    (replayed : consolidationRequestsSites config electra withdrawn consolidations =
      .ok (t, sites)) :
    -- Some lists of exit calls `exits` and consolidation calls `cons` match the requests.
    ∃ exits cons : List (IndexedDepartureCall preset config),
      -- The exit calls, then the consolidation calls, cover every new exit from `s` to `t`.
      DepartureCoverage s t (exits ++ cons) ∧
      -- The exit calls take the exit queue of `deposited` to that of `withdrawn`.
      DepartureQueueTrace (deposited.earliestExitEpoch electra)
        (deposited.exitBalanceToConsume electra) (exits.map (·.call))
        (withdrawn.earliestExitEpoch electra) (withdrawn.exitBalanceToConsume electra) ∧
      -- The consolidation calls take the consolidation queue of `withdrawn` to that of `t`.
      DepartureQueueTrace (withdrawn.earliestConsolidationEpoch electra)
        (withdrawn.consolidationBalanceToConsume electra) (cons.map (·.call))
        (t.earliestConsolidationEpoch electra) (t.consolidationBalanceToConsume electra) ∧
      -- The exit calls append their entries, in order, to the queue of partial withdrawals.
      PartialsAppended electra s t exits ∧
      -- No consolidation call appends a partial withdrawal.
      (∀ called ∈ cons, called.entry = none) ∧
      -- The calls match the accepted requests in order.
      List.Forall₂ ConsolidationSite.Matches cons sites ∧
      -- Up to `withdrawn`, the registry never shrinks, and activity and effective balances stay.
      SitePrefix s withdrawn ∧
      -- Each exit call reads a state `site`.
      ∀ called ∈ exits, ∃ site : BeaconState preset fork,
        -- From `s` to `site`, the registry never shrinks, and activity and effective balances stay.
        SitePrefix s site ∧
        -- The slot of `site` is that of `s`.
        site.slot = s.slot ∧
        -- The rate of the call is the exit churn limit of `site`.
        exitChurnLimitAtFork config site = .ok called.call.rate ∧
        -- The first epoch of the call is the activation exit epoch of the current epoch of `site`.
        computeActivationExitEpoch preset (getCurrentEpoch site) = .ok called.call.first := by
  have depositData : deposited.validators = s.validators :=
    foldlM_ok_invariant (fun t => t.validators = s.validators)
      (fun _ _ _ kept ok => (validators_processDepositRequest ok).trans kept) rfl depositedOk
  have depositedIndexable : deposited.RegistryIndexable := by
    unfold BeaconState.RegistryIndexable
    rw [depositData]
    exact indexable
  have withdrawnIndexable : withdrawn.RegistryIndexable :=
    foldlM_ok_invariant BeaconState.RegistryIndexable
      (fun _ _ _ bound ok => (sameSizes_processWithdrawalRequest ok).1.trans_le bound)
      depositedIndexable withdrawnOk
  obtain ⟨exits, exitTrace, exitCoverage, appended, exitSites⟩ :=
    withdrawal_fold_exit_sites electra depositedIndexable withdrawnOk
  obtain ⟨cons, consTrace, consCoverage, consSites, consEntries⟩ :=
    consolidationRequestsSites_indexedTrace_sites electra withdrawnIndexable replayed
      consolidatedOk
  have depositPrefix : SitePrefix s deposited := depositRequests_sitePrefix electra depositedOk
  have withdrawnPrefix : SitePrefix deposited withdrawn :=
    withdrawalRequests_sitePrefix electra withdrawnOk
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
  refine ⟨exits, cons, ?_, exitTrace, consTrace,
    (appended.kept_left depositedKept).kept_right consolidatedKept,
    consEntries, consSites, depositPrefix.trans withdrawnPrefix, ?_⟩
  · intro i old next before after
    apply coverage i old next _ after
    simpa only [depositData] using before
  · intro called member
    obtain ⟨site, kept, slot, rate, first⟩ := exitSites called member
    exact ⟨site, depositPrefix.trans kept, slot.trans depositPrefix.active.1, rate, first⟩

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
      exitChurnLimitAtFork config site = .ok called.call.rate ∧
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
    (electra : .pectra ≤ fork) (indexable : s.RegistryIndexable) {index : ValidatorIndex}
    {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config s index whistleblower = .ok t) :
    BlockExitSites config electra s t := by
  obtain ⟨calls, trace, coverage, appended, read⟩ := slashing_exit_site electra indexable ok
  exact ⟨registryLifecycle_slashValidator ok,
    ⟨(frame_slashValidator ok).registryGrows, activeStep_slashValidator ok,
      effectiveKept_slash ok⟩, slashing_consolidationFrame electra ok,
    calls, trace, coverage, appended, fun called member => ⟨s, .refl s, rfl, read called member⟩⟩

/-- If each registry position of `s` fits a 64-bit index, `s` to `t` records its exit calls.

Each registry position of `t` then fits one too. -/
private def IndexedExitSites (config : Config) {fork : Fork} (electra : .pectra ≤ fork)
    (s t : BeaconState preset fork) : Prop :=
  s.RegistryIndexable → BlockExitSites config electra s t ∧ t.RegistryIndexable

private theorem IndexedExitSites.of_sites {fork : Fork} {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} (sites : BlockExitSites config electra s t)
    (kept : s.RegistryIndexable → t.RegistryIndexable) : IndexedExitSites config electra s t :=
  fun indexable => ⟨sites, kept indexable⟩

private theorem IndexedExitSites.slash {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {index : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config s index whistleblower = .ok t) :
    IndexedExitSites config electra s t :=
  fun indexable => ⟨BlockExitSites.slash electra indexable ok,
    (frame_slashValidator ok).registryIndexable indexable⟩

/-- An exit records its one call, and keeps every registry position a 64-bit index. -/
private theorem IndexedExitSites.initiate {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {index : ValidatorIndex}
    (ok : initiateValidatorExit config s index = .ok t) : IndexedExitSites config electra s t := by
  intro indexable
  obtain ⟨calls, trace, appended, read, coverage⟩ := initiate_exit_site electra ok
  exact ⟨⟨registryLifecycle_initiateValidatorExit ok,
    ⟨(frame_initiateValidatorExit ok).registryGrows, activeStep_initiateValidatorExit ok,
      effectiveKept_exit ok⟩,
    initiateExit_consolidationFrame electra ok, calls, trace,
    .of_accessor indexable coverage, appended,
    fun called member => ⟨_, .refl _, rfl, read called member⟩⟩,
    (frame_initiateValidatorExit ok).registryIndexable indexable⟩

/-- Slashings and exits record calls, and each other operation preserves both departure queues.

Each operation keeps every registry position a 64-bit index. -/
private theorem blockExitSitesLaws {fork : Fork} (electra : .pectra ≤ fork) :
    BlockPreRequestLaws (preset := preset) config checks (IndexedExitSites config electra) := by
  let sites := sitePrefixPreRequestLaws (preset := preset) (config := config)
    (checks := checks) (fork := fork)
  let life := (registryLifecycleBlockLaws (preset := preset) (config := config)
    (checks := checks) (fork := fork)).toBlockPreRequestLaws
  exact {
    refl := fun s => .of_sites (BlockExitSites.refl s) id
    trans := fun one two indexable =>
      let first := one indexable
      let second := two first.2
      ⟨first.1.trans second.1, second.2⟩
    proposerSlashing := fun ok =>
      IndexedExitSites.slash electra (slashValidator_of_processProposerSlashing ok)
    attesterSlashing := fun ok =>
      foldlM_slashIfSlashable_rel (IndexedExitSites config electra)
        (fun s => .of_sites (BlockExitSites.refl s) id)
        (fun one two indexable =>
          let first := one indexable
          let second := two first.2
          ⟨first.1.trans second.1, second.2⟩)
        (fun _ _ slashed => IndexedExitSites.slash electra slashed)
        (foldlM_slashIfSlashable_of_processAttesterSlashing ok)
    attestation := fun ok =>
      .of_sites (.of_queues (registryLifecycle_processAttestation ok) (sites.attestation ok)
        (.of_data (congrArg (·.data) (processAttestation_registry ok).1))
        (attestation_departureQueues electra ok)) (frame_processAttestation ok).registryIndexable
    deposit := fun ok =>
      .of_sites (.of_queues (registryLifecycle_processDeposit ok) (sites.deposit ok)
        (deposit_coverage electra ok) (deposit_departureQueues electra ok))
        (frame_processDeposit ok).registryIndexable
    initiateValidatorExit := fun ok => IndexedExitSites.initiate electra ok
    setValidatorAt := fun found written bls credentials =>
      .of_sites (.of_queues (life.setValidatorAt found written bls credentials)
        (sites.setValidatorAt found written bls credentials)
        (.setValidatorAt found written (by rw [credentials]))
        (departureQueues_setValidatorAt electra written))
        fun indexable => (sameSizes_setValidatorAt written).1.trans_le indexable }

/-- From Gloas, a full parent payload reaches its consolidation requests before any queue call.

An empty parent runs no request.

It skips the checks of the payload, which change no state. -/
private def parentConsolidationSites {fork : Fork} (config : Config) (gloas : .glamsterdam ≤ fork)
    (state : BeaconState preset fork) (body : BeaconBlockBody preset fork) :
    Except TransitionError (List (ConsolidationSite preset)) := do
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) gloas
  if (body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
      (state.latestExecutionPayloadBid gloas).blockHash then
    return []
  let requests := body.parentExecutionRequests gloas
  let state ← settleParentPayment state gloas
  let state ← requests.deposits.data.toList.foldlM (processDepositRequest · electra ·) state
  let state ← requests.withdrawals.data.toList.foldlM
    (processWithdrawalRequest config · electra ·) state
  return (← consolidationRequestsSites config electra state requests.consolidations.data.toList).2

/-- The block prefix reaches execution requests before any consolidation queue call.

From Gloas the requests are those of the parent payload, before the header. -/
private def blockConsolidationSites {fork : Fork} (config : Config) (checks : SignatureChecks)
    (engine : ExecutionEngine preset fork) (state : BeaconState preset fork)
    (block : BeaconBlock preset fork) :
    Except TransitionError (List (ConsolidationSite preset)) := do
  if electra : .pectra ≤ fork ∧ fork < .glamsterdam then
    have before : fork < .hegota := Nat.lt_trans electra.2 (by decide)
    let parentSlot := state.latestBlockHeader.slot
    let state ← stateBeforeOperations config checks engine state block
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
    let state ← block.body.exits.foldlM (processVoluntaryExit config checks) state
    let state ← processBlsToExecutionChanges config checks state block.body
    let requests := block.body.executionRequests electra
    let state ← requests.deposits.data.foldlM (processDepositRequest · electra.1 ·) state
    let state ← requests.withdrawals.data.foldlM
      (processWithdrawalRequest config · electra.1 ·) state
    return (← consolidationRequestsSites config electra.1 state
      requests.consolidations.data.toList).2
  else if gloas : .glamsterdam ≤ fork then parentConsolidationSites config gloas state block.body
  else return []

private theorem blockConsolidationSites_ok {fork : Fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The fork is before Gloas.
    (early : fork < .glamsterdam)
    {engine : ExecutionEngine preset fork} {s : BeaconState preset fork}
    -- The block, the fork before Heze, and the expected count of deposits.
    {block : BeaconBlock preset fork} {before : fork < .hegota} {expected : Nat}
    -- The states after each stage of the block, up to `last` after the consolidation requests.
    {input proposed slashed attested deposited exited changed requested withdrawn last :
      BeaconState preset fork}
    {sites : List (ConsolidationSite preset)}
    -- The input stage takes `s` to `input`.
    (started : OperationsInput config checks engine s block input)
    -- The state `input` expects `expected` deposits.
    (counted : expectedDepositCount input before = .ok expected)
    -- The block carries `expected` deposits.
    (count : (block.body.deposits before).data.size = expected)
    -- The proposer slashings take `input` to `proposed`.
    (proposedOk : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposed)
    -- The attester slashings take `proposed` to `slashed`.
    (slashedOk : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposed = .ok slashed)
    -- The attestations take `slashed` to `attested`.
    (attestedOk : block.body.attestations.data.toList.foldlM
      (processAttestation config checks · s.latestBlockHeader.slot ·) slashed = .ok attested)
    -- The deposits take `attested` to `deposited`.
    (depositedOk : (block.body.deposits before).data.toList.foldlM
      (processDeposit config checks before) attested = .ok deposited)
    -- The voluntary exits take `deposited` to `exited`.
    (exitedOk : block.body.exits.toList.foldlM
      (processVoluntaryExit config checks) deposited = .ok exited)
    -- The BLS-to-execution changes take `exited` to `changed`.
    (changedOk : processBlsToExecutionChanges config checks exited block.body = .ok changed)
    -- The deposit requests take `changed` to `requested`.
    (requestedOk : (block.body.executionRequests ⟨electra, early⟩).deposits.data.toList.foldlM
      (processDepositRequest · electra ·) changed = .ok requested)
    -- The withdrawal requests take `requested` to `withdrawn`.
    (withdrawnOk : (block.body.executionRequests ⟨electra, early⟩).withdrawals.data.toList.foldlM
      (processWithdrawalRequest config · electra ·) requested = .ok withdrawn)
    -- The replay of the consolidation requests from `withdrawn` gives `last` and `sites`.
    (replayed : consolidationRequestsSites config electra withdrawn
      (block.body.executionRequests ⟨electra, early⟩).consolidations.data.toList =
        .ok (last, sites)) :
    -- The consolidation sites of the block are `sites`.
    blockConsolidationSites config checks engine s block = .ok sites := by
  obtain ⟨run, rfl⟩ := started.exists_run
  have startedOk := stateBeforeOperations_eq_result run
  have ensured : ensure ((block.body.deposits before).data.size = expected)
      (TransitionError.wrongDepositCount (block.body.deposits before).data.size expected) =
        .ok () := ensure_ok_iff.mpr count
  rw [blockConsolidationSites, dite_eq_left ⟨electra, early⟩]
  simp only [startedOk, counted, ensured, ← Array.foldlM_toList, proposedOk, slashedOk, attestedOk,
    depositedOk, exitedOk, changedOk, requestedOk, withdrawnOk, replayed, pure, Except.pure,
    bind, Except.bind]

/-- The number of queued partial withdrawals that a block reads.

Its withdrawals are those that the state after its header expects, from Capella on.

From Gloas the header follows the parent payload, and a block on an empty parent reads none. -/
private def blockPartialsTaken {fork : Fork} (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (block : BeaconBlock preset fork) : Nat :=
  if capella : .shapella ≤ fork then
    let headed := (if gloas : .glamsterdam ≤ fork then
        processParentExecutionPayload config checks state gloas block.body
      else pure state) >>= (processBlockHeader · block)
    let full (headed : BeaconState preset fork) : Bool :=
      if gloas : .glamsterdam ≤ fork then isParentBlockFull headed gloas else true
    ((headed >>= fun headed =>
      if full headed then
        getExpectedWithdrawals headed capella >>= fun expected =>
          pure expected.processedPartialWithdrawalsCount.toNat
      else pure 0).toOption).getD 0
  else 0

/-- Coverage reads only the registries of its two states. -/
private theorem DepartureCoverage.of_eq_data {f h f' h' : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {s' : BeaconState preset f'} {t' : BeaconState preset h'}
    {calls : List (IndexedDepartureCall preset config)} (covered : DepartureCoverage s t calls)
    (left : s'.validators.data = s.validators.data)
    (right : t'.validators.data = t.validators.data) : DepartureCoverage s' t' calls := by
  intro i old next before after
  rw [left] at before
  rw [right] at after
  exact covered i old next before after

/-- From Gloas, the operations of a block keep a relation that each of their steps keeps.

The payload attestations keep the state. -/
private theorem operationsGloas_rel {fork : Fork}
    {R : BeaconState preset fork → BeaconState preset fork → Prop}
    (laws : BlockPreRequestLaws config checks R) {s : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {gloas : .glamsterdam ≤ fork} {parentSlot : Slot}
    (run : OperationsGloasRun config checks s body gloas parentSlot) : R s run.result := by
  have proposed := foldlM_ok_rel R laws.refl (fun one two => laws.trans one two)
    (fun _ _ _ ok => laws.proposerSlashing ok) run.proposerSlashedOk
  have slashed := foldlM_ok_rel R laws.refl (fun one two => laws.trans one two)
    (fun _ _ _ ok => laws.attesterSlashing ok) run.attesterSlashedOk
  have attested := foldlM_ok_rel R laws.refl (fun one two => laws.trans one two)
    (fun _ _ _ ok => laws.attestation ok) run.attestedOk
  have exited := foldlM_ok_rel R laws.refl (fun one two => laws.trans one two)
    (fun _ _ _ ok => laws.initiateValidatorExit (processVoluntaryExit_initiates ok)) run.exitedOk
  have changed := foldlM_ok_rel R laws.refl (fun one two => laws.trans one two)
    (fun _ _ _ ok => laws.blsChange ok) run.changedOk
  rw [run.result_eq_changed]
  exact laws.trans proposed (laws.trans slashed (laws.trans attested (laws.trans exited changed)))

/-- The steps of a block from its header to its operations keep the registry. -/
private theorem blockHead_queues {fork : Fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    {engine : ExecutionEngine preset fork} {s : BeaconState preset fork}
    {block : BeaconBlock preset fork}
    -- The states that the block reaches before its operations.
    (run : StateBeforeOperationsRun config checks engine s block) :
    -- The steps after the parent payload keep the registry.
    run.result.validators = run.parented.validators ∧
    -- From Gloas, the parent block is full.
    (((∀ gloas : .glamsterdam ≤ fork, isParentBlockFull run.headed gloas = true) ∧
        -- The state after the header expects some withdrawals `expected`.
        ∃ expected, getExpectedWithdrawals run.headed (Nat.le_trans (by decide) electra) =
            .ok expected ∧
          -- The queues are those after the parent payload, less the read partial withdrawals.
          departureQueues electra run.result = departureQueues electra
            (updatePendingPartialWithdrawals run.parented electra
              expected.processedPartialWithdrawalsCount)) ∨
      -- Or from Gloas the parent block is empty.
      ∃ gloas : .glamsterdam ≤ fork, isParentBlockFull run.headed gloas = false ∧
        -- The departure queues and the partial withdrawals stay.
        departureQueues electra run.result = departureQueues electra run.parented) := by
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) electra
  have executedOk := run.executedOk bellatrix
  -- The vote and the RANDAO reveal keep the registry and the queues.
  have voted : run.voted.validators = run.revealed.validators ∧
      departureQueues electra run.voted = departureQueues electra run.revealed := by
    by_cases before : fork < .hegota
    · have rest := (processEth1Data_eq (run.votedOk before)).2.2
      have validators := congrArg (·.validators) rest
      have queues := congrArg (departureQueues electra) rest
      exact ⟨validators, queues⟩
    · rw [run.votedSkipped (Nat.le_of_not_lt before)]
      exact ⟨rfl, rfl⟩
  obtain ⟨_, revealed⟩ := processRandao_eq run.revealedOk
  obtain ⟨_, _, headed⟩ := processBlockHeader_eq run.headedOk
  have tail : departureQueues electra run.result = departureQueues electra run.executed := by
    rw [StateBeforeOperationsRun.result, voted.2, revealed]
    rfl
  refine ⟨?_, ?_⟩
  · rw [StateBeforeOperationsRun.result, voted.1, revealed]
    change run.executed.validators = _
    rw [processBlockExecution_validators executedOk, headed]
  rcases blockExecution_departureQueues electra executedOk with
    ⟨full, expected, expectedOk, frame⟩ | ⟨gloas, empty, frame⟩
  · refine .inl ⟨full, expected, expectedOk, ?_⟩
    rw [tail, frame, headed]
    rfl
  · refine .inr ⟨gloas, empty, ?_⟩
    rw [tail, frame, headed]
    rfl

/-- The parent payload keeps the activity and the effective balances, and grows no registry. -/
private theorem parentPayload_sitePrefix {fork : Fork} {gloas : .glamsterdam ≤ fork}
    {s t : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks s gloas body = .ok t) : SitePrefix s t :=
  ⟨(frame_processParentExecutionPayload ok).registryGrows,
    processParentExecutionPayload_step_of ActiveStep ActiveStep.refl ActiveStep.trans
      (fun frame validators => ActiveStep.of_validators (congrArg (·.data) validators) frame.slot)
      activeStep_processWithdrawalRequest activeStep_processConsolidationRequest
      activeStep_processVoluntaryExitRequest ok,
    (effectiveKept_parentPayload ok).1⟩

/-- The payment of the parent's builder keeps the registry, the slot and both departure queues. -/
private theorem settle_sitePrefix {fork : Fork} {gloas : .glamsterdam ≤ fork}
    {s t : BeaconState preset fork} (electra : .pectra ≤ fork)
    (ok : settleParentPayment s gloas = .ok t) :
    SitePrefix s t ∧ t.validators = s.validators ∧
      departureQueues electra t = departureQueues electra s := by
  have same := settleParentPayment_eq ok
  have validators : t.validators = s.validators := by rw [same]
  refine ⟨⟨Nat.le_of_eq (congrArg (·.data.size) validators).symm,
    ActiveStep.of_validators (congrArg (·.data) validators) (by rw [same]),
    effectiveKept_data (congrArg (·.data) validators)⟩, validators, ?_⟩
  rw [same]
  rfl

/-- The sites of a full parent payload lie after the payment of its builder.

Each of them keeps the activity and the effective balances of the state before the payload. -/
private theorem parentConsolidationSites_prefix {fork : Fork} {gloas : .glamsterdam ≤ fork}
    {s : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    {sites : List (ConsolidationSite preset)}
    (ok : parentConsolidationSites config gloas s body = .ok sites)
    (site : ForkedBeaconState preset) (member : site ∈ sites.map (·.input)) :
    ∃ u : BeaconState preset fork, site = ⟨fork, u⟩ ∧ SitePrefix s u := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) gloas
  unfold parentConsolidationSites at ok
  split at ok
  · cases ok
    simp at member
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨settled, settledOk, deposited, depositedOk, withdrawn, withdrawnOk, ⟨last, recorded⟩,
    replayed, rfl⟩ := ok
  have settledPrefix := (settle_sitePrefix electra settledOk).1
  have deposits := depositRequests_sitePrefix electra depositedOk
  have withdrawals : SitePrefix deposited withdrawn :=
    withdrawalRequests_sitePrefix electra withdrawnOk
  obtain ⟨u, same, kept⟩ := consolidationRequestsSites_prefix replayed site member
  exact ⟨u, same, settledPrefix.trans (deposits.trans (withdrawals.trans kept))⟩

/-- The voluntary exit requests of a parent payload record their exit calls in queue order.

They start from the state after the PQ registrations, which change only their own records.

Before PQ there is no such request. -/
private theorem parentVoluntaryExits_sites {fork : Fork} (electra : .pectra ≤ fork)
    {s t : BeaconState preset fork} {requests : ExecutionRequests preset fork}
    {validatorPq builderPq} (indexable : s.RegistryIndexable)
    (ok : processParentVoluntaryExits config { s with
      validatorPqRegistrations := validatorPq
      builderPqRegistrations := builderPq } requests = .ok t) :
    BlockExitSites config electra s t := by
  -- The records of the PQ registrations are no part of the departure facts.
  generalize midEq : ({ s with
    validatorPqRegistrations := validatorPq
    builderPqRegistrations := builderPq } : BeaconState preset fork) = mid at ok
  have data : mid.validators = s.validators := by rw [← midEq]
  have slot : mid.slot = s.slot := by rw [← midEq]
  have queues : departureQueues electra mid = departureQueues electra s := by
    rw [← midEq]
    rfl
  refine (BlockExitSites.of_queues (.of_data (congrArg (·.data) data))
    ⟨Nat.le_of_eq (congrArg (·.data.size) data).symm,
      .of_validators (congrArg (·.data) data) slot, effectiveKept_data (congrArg (·.data) data)⟩
    (.of_data (congrArg (·.data) data)) queues).trans ?_
  replace indexable : mid.RegistryIndexable := by
    unfold BeaconState.RegistryIndexable
    rw [data]
    exact indexable
  clear midEq
  unfold processParentVoluntaryExits at ok
  split at ok
  · rw [← Array.foldlM_toList] at ok
    refine (foldlM_ok_rel (IndexedExitSites config electra)
      (fun s => .of_sites (BlockExitSites.refl s) id)
      (fun one two indexable =>
        let first := one indexable
        let second := two first.2
        ⟨first.1.trans second.1, second.2⟩)
      (fun _ _ _ step => ?_) ok indexable).1
    rcases voluntaryExitRequest_cases step with rfl | ⟨_, _, _, exited⟩
    · exact .of_sites (BlockExitSites.refl _) id
    · exact IndexedExitSites.initiate electra exited
  · cases ok
    exact .refl _

/-- The parent payload records its exit and consolidation calls in queue order. -/
private theorem parentPayload_sites {fork : Fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork) {s parented : BeaconState preset fork}
    -- A block body, and each position of the registry of `s` fits a 64-bit validator index.
    {body : BeaconBlockBody preset fork} (indexable : s.RegistryIndexable)
    -- The parent payload of the body takes `s` to `parented`.
    (ok : processParentExecutionPayload config checks s gloas body = .ok parented) :
    -- The parent payload reaches the consolidation sites `sites`.
    ∃ sites, parentConsolidationSites config gloas s body = .ok sites ∧
    -- Some lists of exit calls `exits` and consolidation calls `cons` match the parent payload.
    ∃ exits cons : List (IndexedDepartureCall preset config),
      -- The exit calls, then the consolidation calls, cover every new exit to `parented`.
      DepartureCoverage s parented (exits ++ cons) ∧
      -- The exit calls take the exit queue of `s` to that of `parented`.
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (exits.map (·.call)) (parented.earliestExitEpoch electra)
        (parented.exitBalanceToConsume electra) ∧
      -- The consolidation calls take the consolidation queue of `s` to that of `parented`.
      DepartureQueueTrace (s.earliestConsolidationEpoch electra)
        (s.consolidationBalanceToConsume electra) (cons.map (·.call))
        (parented.earliestConsolidationEpoch electra)
        (parented.consolidationBalanceToConsume electra) ∧
      -- The exit calls append their entries, in order, to the queue of partial withdrawals.
      PartialsAppended electra s parented exits ∧
      -- No consolidation call appends a partial withdrawal.
      (∀ called ∈ cons, called.entry = none) ∧
      -- The calls match the accepted requests in order.
      List.Forall₂ ConsolidationSite.Matches cons sites ∧
      -- Each site is a state `source` of the fork.
      (∀ site ∈ sites.map (·.input), ∃ source : BeaconState preset fork, site = ⟨fork, source⟩ ∧
        -- Up to `source`, the registry never shrinks, and activity and effective balances stay.
        SitePrefix s source) ∧
      -- Each exit call reads a state `site`.
      ∀ called ∈ exits, ∃ site : BeaconState preset fork,
        -- From `s` to `site`, the registry never shrinks, and activity and effective balances stay.
        SitePrefix s site ∧ site.slot = s.slot ∧
        -- The rate of the call is the exit churn limit of `site`.
        exitChurnLimitAtFork config site = .ok called.call.rate ∧
        -- The first epoch of the call is the activation exit epoch of the current epoch of `site`.
        computeActivationExitEpoch preset (getCurrentEpoch site) = .ok called.call.first := by
  rcases processParentExecutionPayload_ok ok with ⟨empty, _, rfl⟩ |
    ⟨full, settled, deposited, withdrawn, consolidated, builderDeposited, exited, _, _,
      requested, bits, settledOk, depositedOk, withdrawnOk, consolidatedOk, buildersOk, exitsOk,
      -, requestedOk, -, parentedEq⟩
  -- An empty parent runs no request.
  · refine ⟨[], ?_, [], [], .of_data rfl, .nil _ _, .nil _ _, .of_kept rfl, by simp,
      .nil, by simp, by simp⟩
    simp only [parentConsolidationSites, ne_eq, empty, not_false_eq_true, ↓reduceIte, pure,
      Except.pure]
  obtain ⟨settledPrefix, settledData, settledQueues⟩ := settle_sitePrefix electra settledOk
  have settledIndexable : settled.RegistryIndexable := by
    unfold BeaconState.RegistryIndexable
    rw [settledData]
    exact indexable
  obtain ⟨sites, replayed⟩ := consolidationRequestsSites_result consolidatedOk
  obtain ⟨exits, cons, covered, exitTrace, consTrace, appended, entries, consSites, prefixed,
    exitSites⟩ :=
    executionRequests_sites electra settledIndexable depositedOk withdrawnOk consolidatedOk replayed
  obtain ⟨depositedFrame, withdrawnFrame, consolidatedEpoch, consolidatedBalance⟩ :=
    executionRequests_queueFrames electra depositedOk withdrawnOk consolidatedOk
  -- The request folds keep the size of the registry, the slot and the effective balances.
  have consolidatedSize : consolidated.validators.data.size = s.validators.data.size := by
    have deposits := foldlM_ok_rel
      (fun a b : BeaconState preset fork => b.validators.data.size = a.validators.data.size)
      (fun _ => rfl) (fun one two => two.trans one)
      (fun _ _ _ h => congrArg (·.data.size) (validators_processDepositRequest h)) depositedOk
    have withdrawals := foldlM_ok_rel
      (fun a b : BeaconState preset fork => b.validators.data.size = a.validators.data.size)
      (fun _ => rfl) (fun one two => two.trans one)
      (fun _ _ _ h => (sameSizes_processWithdrawalRequest h).1) withdrawnOk
    have consolidations := foldlM_ok_rel
      (fun a b : BeaconState preset fork => b.validators.data.size = a.validators.data.size)
      (fun _ => rfl) (fun one two => two.trans one)
      (fun _ _ _ h => (sameSizes_processConsolidationRequest h).1) consolidatedOk
    rw [consolidations, withdrawals, deposits, settledData]
  have consPrefix : SitePrefix withdrawn consolidated :=
    SitePrefix.fold
      (fun _ _ _ h => ⟨(frame_processConsolidationRequest h).registryGrows,
        activeStep_processConsolidationRequest h, effectiveKept_consolidationRequest h⟩)
      consolidatedOk
  have requestsPrefix : SitePrefix settled consolidated := prefixed.trans consPrefix
  have requestsLife : RegistryLifecycle settled consolidated := by
    have deposits := foldlM_ok_rel RegistryLifecycle RegistryLifecycle.refl
      (fun one two => one.trans two)
      (fun _ _ _ h => registryLifecycle_processDepositRequest h) depositedOk
    have withdrawals := foldlM_ok_rel RegistryLifecycle RegistryLifecycle.refl
      (fun one two => one.trans two)
      (fun _ _ _ h => registryLifecycle_processWithdrawalRequest h) withdrawnOk
    have consolidations := foldlM_ok_rel RegistryLifecycle RegistryLifecycle.refl
      (fun one two => one.trans two)
      (fun _ _ _ h => registryLifecycle_processConsolidationRequest h) consolidatedOk
    exact deposits.trans (withdrawals.trans consolidations)
  -- The builder requests keep the registry, the slot and both queues.
  have builders : departureQueues electra exited = departureQueues electra consolidated ∧
      exited.validators = consolidated.validators ∧ exited.slot = consolidated.slot := by
    have deposits := foldlM_ok_invariant
      (fun u => departureQueues electra u = departureQueues electra consolidated ∧
        u.validators = consolidated.validators ∧ u.slot = consolidated.slot)
      (fun _ _ _ kept ok => by
        obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
        exact kept) ⟨rfl, rfl, rfl⟩ buildersOk
    exact foldlM_ok_invariant
      (fun u => departureQueues electra u = departureQueues electra consolidated ∧
        u.validators = consolidated.validators ∧ u.slot = consolidated.slot)
      (fun _ _ _ kept ok => by
        obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
        exact kept) deposits exitsOk
  have exitedIndexable : exited.RegistryIndexable := by
    unfold BeaconState.RegistryIndexable
    rw [builders.2.1, consolidatedSize]
    exact indexable
  -- From PQ the voluntary exit requests record their exit calls after the builder requests.
  have voluntary : BlockExitSites config electra consolidated requested :=
    (BlockExitSites.of_queues (.of_data (congrArg (·.data) builders.2.1))
      ⟨Nat.le_of_eq (congrArg (·.data.size) builders.2.1).symm,
        .of_validators (congrArg (·.data) builders.2.1) builders.2.2,
        effectiveKept_data (congrArg (·.data) builders.2.1)⟩
      (.of_data (congrArg (·.data) builders.2.1)) builders.1).trans
      (parentVoluntaryExits_sites electra exitedIndexable requestedOk)
  obtain ⟨voluntaryCalls, voluntaryTrace, voluntaryCoverage, voluntaryAppended,
    voluntarySites⟩ := voluntary.calls
  -- The record of the payload keeps the registry and the queues.
  have parentQueues : departureQueues electra parented = departureQueues electra requested := by
    rw [parentedEq]
    rfl
  have parentData : parented.validators = requested.validators := by
    rw [parentedEq]
  -- The queues that each fold starts from are those of the state before the payload.
  have startQueues : departureQueues electra deposited = departureQueues electra s :=
    depositedFrame.trans settledQueues
  have exitStart := congrArg Prod.fst startQueues
  have balanceStart := congrArg (·.2.1) startQueues
  change deposited.earliestExitEpoch electra = s.earliestExitEpoch electra at exitStart
  change deposited.exitBalanceToConsume electra = s.exitBalanceToConsume electra at balanceStart
  have consStart := withdrawnFrame.trans (congrArg (fun q => (q.2.2.1, q.2.2.2.1)) startQueues)
  have consEpochStart := congrArg Prod.fst consStart
  have consBalanceStart := congrArg Prod.snd consStart
  change withdrawn.earliestConsolidationEpoch electra = s.earliestConsolidationEpoch electra
    at consEpochStart
  change withdrawn.consolidationBalanceToConsume electra = s.consolidationBalanceToConsume electra
    at consBalanceStart
  have exitEnd := congrArg Prod.fst parentQueues
  have balanceEnd := congrArg (·.2.1) parentQueues
  have consEpochEnd := congrArg (·.2.2.1) parentQueues
  have consBalanceEnd := congrArg (·.2.2.2.1) parentQueues
  change parented.earliestExitEpoch electra = requested.earliestExitEpoch electra at exitEnd
  change parented.exitBalanceToConsume electra = requested.exitBalanceToConsume electra
    at balanceEnd
  change parented.earliestConsolidationEpoch electra =
    requested.earliestConsolidationEpoch electra at consEpochEnd
  change parented.consolidationBalanceToConsume electra =
    requested.consolidationBalanceToConsume electra at consBalanceEnd
  have consEpochVoluntary := congrArg Prod.fst voluntary.consolidation
  have consBalanceVoluntary := congrArg (·.2.1) voluntary.consolidation
  change requested.earliestConsolidationEpoch electra =
    consolidated.earliestConsolidationEpoch electra at consEpochVoluntary
  change requested.consolidationBalanceToConsume electra =
    consolidated.consolidationBalanceToConsume electra at consBalanceVoluntary
  refine ⟨sites, ?_, exits ++ voluntaryCalls, cons, ?_, ?_, ?_, ?_, entries, consSites, ?_, ?_⟩
  · simp only [parentConsolidationSites, ne_eq, full, not_true_eq_false, ↓reduceIte, settledOk,
      depositedOk, withdrawnOk, replayed, bind, Except.bind, pure, Except.pure]
  · -- The voluntary exits follow the consolidations, but coverage ignores the order of calls.
    have joined := covered.append_of_effectiveKept voluntaryCoverage requestsLife
      voluntary.lifecycle requestsPrefix.effective
    intro i old next before after unset assigned
    rw [congrArg (·.data) settledData.symm] at before
    rw [congrArg (·.data) parentData] at after
    obtain ⟨called, member, rest⟩ := joined i old next before after unset assigned
    refine ⟨called, ?_, rest⟩
    simp only [List.mem_append] at member ⊢
    tauto
  · rw [exitEnd, balanceEnd, ← exitStart, ← balanceStart, List.map_append]
    refine exitTrace.append ?_
    rw [← consolidatedEpoch, ← consolidatedBalance]
    exact voluntaryTrace
  · rw [consEpochEnd, consBalanceEnd, consEpochVoluntary, consBalanceVoluntary,
      ← consEpochStart, ← consBalanceStart]
    exact consTrace
  · exact ((appended.append voluntaryAppended).kept_left
      (congrArg (·.2.2.2.2) settledQueues)).kept_right (congrArg (·.2.2.2.2) parentQueues)
  · intro site member
    obtain ⟨source, same, kept⟩ := consolidationRequestsSites_prefix replayed site member
    exact ⟨source, same, settledPrefix.trans (prefixed.trans kept)⟩
  · intro called member
    rcases List.mem_append.mp member with member | member
    · obtain ⟨site, kept, slot, rate, first⟩ := exitSites called member
      exact ⟨site, settledPrefix.trans kept, slot.trans settledPrefix.active.1, rate, first⟩
    · obtain ⟨site, kept, slot, rate, first⟩ := voluntarySites called member
      have before := settledPrefix.trans requestsPrefix
      exact ⟨site, before.trans kept, slot.trans before.active.1, rate, first⟩

/-- A list whose first `n` entries all satisfy `p`, with no entry of `l₂` satisfying it.

Then the first `n` entries of `l₁ ++ l₂` lie in `l₁`. -/
private theorem take_le_length_of_late {α : Type} {l₁ l₂ : List α} {n : Nat} {p : α → Prop}
    (inside : n ≤ (l₁ ++ l₂).length) (taken : ∀ x ∈ (l₁ ++ l₂).take n, p x)
    (late : ∀ x ∈ l₂, ¬ p x) : n ≤ l₁.length := by
  by_contra beyond
  cases l₂ with
  | nil => simp only [List.append_nil] at inside; omega
  | cons x rest =>
    apply late x List.mem_cons_self
    apply taken
    rw [List.take_append]
    apply List.mem_append_right
    obtain ⟨k, hk⟩ : ∃ k, n - l₁.length = k + 1 := ⟨n - l₁.length - 1, by omega⟩
    rw [hk]
    simp

private structure BlockDepartureSites {fork : Fork} (electra : .pectra ≤ fork)
    (engine : ExecutionEngine preset fork) (s t : BeaconState preset fork)
    (block : BeaconBlock preset fork) (sites : List (ConsolidationSite preset))
    (exits consolidations : List (IndexedDepartureCall preset config)) : Prop where
  recorded : blockConsolidationSites config checks engine s block = .ok sites
  coverage : DepartureCoverage s t (exits ++ consolidations)
  exitTrace : DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
    (exits.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra)
  consolidationTrace : DepartureQueueTrace (s.earliestConsolidationEpoch electra)
    (s.consolidationBalanceToConsume electra) (consolidations.map (·.call))
    (t.earliestConsolidationEpoch electra) (t.consolidationBalanceToConsume electra)
  matchesRequests : List.Forall₂ ConsolidationSite.Matches consolidations sites
  consolidationEntries : ∀ called ∈ consolidations, called.entry = none
  partialCount : blockPartialsTaken config checks s block ≤
    (s.pendingPartialWithdrawals electra).data.size
  partials : (t.pendingPartialWithdrawals electra).data.toList =
    (s.pendingPartialWithdrawals electra).data.toList.drop
        (blockPartialsTaken config checks s block) ++
      exits.filterMap (·.entry)
  consolidationPrefixes : ∀ site ∈ sites.map (·.input),
    ∃ source : BeaconState preset fork, site = ⟨fork, source⟩ ∧ SitePrefix s source
  exitSources : ∀ called ∈ exits, ∃ site : BeaconState preset fork,
    SitePrefix s site ∧ site.slot = s.slot ∧ exitChurnLimitAtFork config site
      = .ok called.call.rate ∧
    computeActivationExitEpoch preset (getCurrentEpoch site) = .ok called.call.first

private theorem BlockDepartureSites.consolidationSites {fork : Fork}
    {electra : .pectra ≤ fork} {engine : ExecutionEngine preset fork}
    {s t : BeaconState preset fork} {block : BeaconBlock preset fork}
    {sites : List (ConsolidationSite preset)}
    {exits cons : List (IndexedDepartureCall preset config)}
    (witnessed : BlockDepartureSites (checks := checks) electra engine s t block sites exits cons) :
    ConsolidationCallSites preset config cons (sites.map (·.input)) :=
  consolidationCallSites_of_matches witnessed.matchesRequests

private theorem BlockDepartureSites.consolidationSources {fork : Fork}
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    {engine : ExecutionEngine preset fork} {s t : BeaconState preset fork}
    {block : BeaconBlock preset fork} {sites : List (ConsolidationSite preset)}
    {exits consolidations : List (IndexedDepartureCall preset config)}
    -- The block from `s` to `t` has the sites `sites`, the exit calls and the consolidation calls.
    (witnessed : BlockDepartureSites (checks := checks) electra engine s t block sites exits
      consolidations) :
    -- Each consolidation call reads a state `site`.
    ∀ called ∈ consolidations, ∃ site : BeaconState preset fork,
      -- From `s` to `site`, the registry never shrinks, and activity and effective balances stay.
      SitePrefix s site ∧
      -- The slot of `site` is that of `s`.
      site.slot = s.slot ∧
      -- The rate of the call is the consolidation churn limit of `site`.
      getConsolidationChurnLimit config site = .ok called.call.rate ∧
      -- The first epoch of the call is the activation exit epoch of the current epoch of `site`.
      computeActivationExitEpoch preset (getCurrentEpoch site) = .ok called.call.first := by
  intro called member
  obtain ⟨site, present, first, rate⟩ := witnessed.consolidationSites called member
  obtain ⟨source, rfl, kept⟩ := witnessed.consolidationPrefixes site present
  exact ⟨source, kept, kept.active.1, rate, first⟩

/-- From Gloas, a block records the calls of its parent payload, then those of its operations. -/
private theorem block_departure_sites_gloas {fork : Fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork) {engine : ExecutionEngine preset fork}
    {s t : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- Each position of the registry of `s` fits a 64-bit validator index.
    (indexable : s.RegistryIndexable)
    -- The block takes `s` to `t`.
    (ok : processBlock config checks engine s block = .ok t) :
    -- The block has some sites, exit calls and consolidation calls.
    ∃ sites exits consolidations,
      BlockDepartureSites (config := config) (checks := checks) electra engine s t block sites
        exits consolidations := by
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) electra
  have notEarly : ¬ (.pectra ≤ fork ∧ fork < .glamsterdam) :=
    fun range => Nat.not_le_of_lt range.2 gloas
  obtain ⟨_, operated, started, operatedOk, -, -, -, tailData, tailFrame⟩ :=
    processBlock_parts_of (fun _ _ => True) (fun _ _ => True)
      (fun a b => b.validators = a.validators ∧
        departureQueues electra b = departureQueues electra a)
      (fun _ => trivial) (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩)
      (fun synced => by
        obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
        exact ⟨rfl, rfl⟩) ok
  obtain ⟨run, rfl⟩ := started.exists_run
  have parentedOk := run.parentedOk gloas
  obtain ⟨sites, recordedParent, parentExits, cons, parentCoverage, parentExitTrace,
    parentConsTrace, parentAppended, consEntries, consSites, consPrefixes, parentExitSites⟩ :=
    parentPayload_sites electra gloas indexable parentedOk
  have parentPrefix := parentPayload_sitePrefix parentedOk
  have headPrefix := blockHead_sitePrefix (Nat.le_trans (by decide) electra) run
  obtain ⟨headData, headQueues⟩ := blockHead_queues electra run
  have resultIndexable : run.result.RegistryIndexable := by
    unfold BeaconState.RegistryIndexable
    rw [headData, (effectiveKept_parentPayload parentedOk).2]
    exact indexable
  obtain ⟨opsRun, rfl⟩ := processOperations_steps_of_gloas gloas operatedOk
  obtain ⟨opsSites, -⟩ :=
    operationsGloas_rel (blockExitSitesLaws (checks := checks) electra) opsRun resultIndexable
  obtain ⟨opExits, opTrace, opCoverage, opAppended, opSites⟩ := opsSites.calls
  -- The head keeps both queue epochs and balances, so the parent and the operations chain.
  have headKept : run.result.earliestExitEpoch electra = run.parented.earliestExitEpoch electra ∧
      run.result.exitBalanceToConsume electra = run.parented.exitBalanceToConsume electra ∧
      run.result.earliestConsolidationEpoch electra =
        run.parented.earliestConsolidationEpoch electra ∧
      run.result.consolidationBalanceToConsume electra =
        run.parented.consolidationBalanceToConsume electra := by
    rcases headQueues with ⟨-, _, -, frame⟩ | ⟨_, -, frame⟩ <;>
    exact ⟨congrArg Prod.fst frame, congrArg (·.2.1) frame, congrArg (·.2.2.1) frame,
      congrArg (·.2.2.2.1) frame⟩
  have tailExit := congrArg Prod.fst tailFrame
  have tailBalance := congrArg (·.2.1) tailFrame
  have tailConsEpoch := congrArg (·.2.2.1) tailFrame
  have tailConsBalance := congrArg (·.2.2.2.1) tailFrame
  have tailPartials := congrArg (·.2.2.2.2.toList) tailFrame
  change t.earliestExitEpoch electra = opsRun.result.earliestExitEpoch electra at tailExit
  change t.exitBalanceToConsume electra = opsRun.result.exitBalanceToConsume electra at tailBalance
  change t.earliestConsolidationEpoch electra =
    opsRun.result.earliestConsolidationEpoch electra at tailConsEpoch
  change t.consolidationBalanceToConsume electra =
    opsRun.result.consolidationBalanceToConsume electra at tailConsBalance
  change (t.pendingPartialWithdrawals electra).data.toList =
    (opsRun.result.pendingPartialWithdrawals electra).data.toList at tailPartials
  have opsConsEpoch := congrArg Prod.fst opsSites.consolidation
  have opsConsBalance := congrArg (·.2.1) opsSites.consolidation
  change opsRun.result.earliestConsolidationEpoch electra =
    run.result.earliestConsolidationEpoch electra at opsConsEpoch
  change opsRun.result.consolidationBalanceToConsume electra =
    run.result.consolidationBalanceToConsume electra at opsConsBalance
  -- The head reads `taken` partials, all of them queued before the block.
  obtain ⟨taken, takenEq, headPartials, bound⟩ :
      ∃ taken, blockPartialsTaken config checks s block = taken ∧
        (run.result.pendingPartialWithdrawals electra).data.toList =
          (run.parented.pendingPartialWithdrawals electra).data.toList.drop taken ∧
        taken ≤ (s.pendingPartialWithdrawals electra).data.size := by
    obtain ⟨_, _, headed⟩ := processBlockHeader_eq run.headedOk
    rcases headQueues with ⟨full, expected, expectedOk, frame⟩ | ⟨_, empty, frame⟩
    · refine ⟨expected.processedPartialWithdrawalsCount.toNat, ?_, ?_, ?_⟩
      · simp [blockPartialsTaken, capella, gloas, parentedOk, run.headedOk, full gloas,
          expectedOk, Except.toOption, bind, Except.bind, pure, Except.pure]
      · rw [← updatePendingPartialWithdrawals_toList]
        exact congrArg (·.2.2.2.2.toList) frame
      · -- The withdrawals read only entries withdrawable by the epoch of the block.
        obtain ⟨_, _, _, _, partialsOk, -⟩ := getExpectedWithdrawals_partials electra expectedOk
        have due := (getPendingPartialWithdrawals_taken partialsOk).1
        have inside := (getExpectedWithdrawals_bounds expectedOk).2.2.1 electra
        have headedPartials : (run.headed.pendingPartialWithdrawals electra).data.toList =
            (s.pendingPartialWithdrawals electra).data.toList ++
              parentExits.filterMap (·.entry) := by
          rw [headed]
          exact parentAppended
        have headedEpoch : getCurrentEpoch run.headed = getCurrentEpoch s := by
          simp only [getCurrentEpoch, headed, parentPrefix.active.1]
        rw [← Array.length_toList]
        apply take_le_length_of_late (l₂ := parentExits.filterMap (·.entry))
          (p := fun entry => entry.withdrawableEpoch ≤ getCurrentEpoch s)
        · rw [← headedPartials, Array.length_toList]
          exact inside
        · rw [← headedPartials, ← headedEpoch]
          exact due
        · -- The parent payload queues an entry only after the seed lookahead.
          intro entry member late
          obtain ⟨called, present, pushed⟩ := List.mem_filterMap.mp member
          have withdrawable := (called.pushed entry pushed).2
          have first := callsFrom_of_sites (s := s) (calls := parentExits)
            (fun called member =>
              let ⟨site, _, slot, _, first⟩ := parentExitSites called member
              ⟨site, slot, first⟩) called present
          have placed := called.call.epoch_ge.2
          have read := UInt64.le_iff_toNat_le.mp late
          omega
    · refine ⟨0, ?_, ?_, Nat.zero_le _⟩
      · simp [blockPartialsTaken, capella, gloas, parentedOk, run.headedOk, empty,
          Except.toOption, bind, Except.bind, pure, Except.pure]
      · rw [List.drop_zero]
        exact congrArg (·.2.2.2.2.toList) frame
  have opLife : RegistryLifecycle run.parented t :=
    ((RegistryLifecycle.of_data (congrArg (·.data) headData)).trans opsSites.lifecycle).trans
      (.of_data (congrArg (·.data) tailData))
  have combined := parentCoverage.append_of_effectiveKept
    (opCoverage.of_eq_data (congrArg (·.data) headData.symm) (congrArg (·.data) tailData))
    (registryLifecycle_processParentExecutionPayload parentedOk) opLife parentPrefix.effective
  refine ⟨sites, parentExits ++ opExits, cons, ⟨?_, ?_, ?_, ?_, consSites, consEntries, ?_, ?_,
    consPrefixes, ?_⟩⟩
  · rw [blockConsolidationSites, dite_eq_right notEarly, dite_eq_left gloas]
    exact recordedParent
  · intro i old next before after unset assigned
    obtain ⟨called, member, paired⟩ := combined i old next before after unset assigned
    refine ⟨called, ?_, paired⟩
    simp only [List.mem_append] at member ⊢
    tauto
  · rw [headKept.1, headKept.2.1] at opTrace
    rw [List.map_append, tailExit, tailBalance]
    exact parentExitTrace.append opTrace
  · rw [tailConsEpoch, tailConsBalance, opsConsEpoch, opsConsBalance, headKept.2.2.1,
      headKept.2.2.2]
    exact parentConsTrace
  · rw [takenEq]
    exact bound
  · rw [takenEq, tailPartials, opAppended, headPartials, parentAppended,
      List.drop_append_of_le_length (by simpa only [Array.length_toList] using bound),
      List.filterMap_append, List.append_assoc]
  · intro called member
    rcases List.mem_append.mp member with earlier | later
    · exact parentExitSites called earlier
    · obtain ⟨site, kept, slot, rate, first⟩ := opSites called later
      have prior := parentPrefix.trans headPrefix
      exact ⟨site, prior.trans kept, slot.trans prior.active.1, rate, first⟩

private theorem block_departure_sites_early {fork : Fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The fork is before Gloas.
    (early : fork < .glamsterdam) {engine : ExecutionEngine preset fork}
    {s t : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- Each position of the registry of `s` fits a 64-bit validator index.
    (indexable : s.RegistryIndexable)
    -- The block takes `s` to `t`.
    (ok : processBlock config checks engine s block = .ok t) :
    -- The block has some sites, exit calls and consolidation calls.
    ∃ sites exits consolidations,
      BlockDepartureSites (config := config) (checks := checks) electra engine s t block sites
        exits consolidations := by
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) electra
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) electra
  have before : fork < .hegota := Nat.lt_trans early (by decide)
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt early
  obtain ⟨_, operated, started, operatedOk, headData, tailData, tailFrame⟩ :=
    block_departure_parts electra early ok
  have inputOk := started
  obtain ⟨run, rfl⟩ := started.exists_run
  -- Before Gloas no parent payload runs, so the header runs on the state before the block.
  have headedOk := run.headedOk
  rw [run.parentedBefore early] at headedOk
  have executedOk := run.executedOk bellatrix
  have revealedOk := run.revealedOk
  have votedOk := run.votedOk before
  obtain ⟨expected, proposed, attested, votedAtt, deposited, exited, changed, expectedOk,
    count, proposedOk, attestedOk, votedAttOk, depositedOk, exitedOk, changedOk, requestsOk⟩ :=
    processOperations_preGloas_folds early operatedOk
  rw [dite_eq_left electra] at requestsOk
  have requestsLife := registryLifecycle_processExecutionRequests requestsOk
  obtain ⟨requested, withdrawn, requestedOk, withdrawnOk, consolidatedOk⟩ :=
    processExecutionRequests_folds requestsOk
  obtain ⟨sites, replayed⟩ := consolidationRequestsSites_result consolidatedOk
  have recorded := blockConsolidationSites_ok electra early inputOk expectedOk count
    proposedOk attestedOk votedAttOk depositedOk exitedOk changedOk requestedOk withdrawnOk
    replayed
  have headPrefix := blockHead_sitePrefix bellatrix run
  rw [run.parentedBefore early] at headPrefix
  have resultIndexable : run.result.RegistryIndexable := by
    unfold BeaconState.RegistryIndexable
    rw [headData]
    exact indexable
  have prefixSites := (blockExitSitesLaws electra).preRequests
    proposedOk attestedOk votedAttOk depositedOk exitedOk changedOk resultIndexable
  have prior := headPrefix.trans prefixSites.1.kept
  obtain ⟨first, firstTrace, firstCoverage, firstAppended, firstSites⟩ := prefixSites.1.calls
  obtain ⟨exits, consolidations, covered, exitTrace, consolidationTrace,
    requestsAppended, consolidationEntries, consolidationSites, requestPrefix, requestSites⟩ :=
    executionRequests_sites electra prefixSites.2 requestedOk withdrawnOk consolidatedOk replayed
  obtain ⟨requestedFrame, withdrawnFrame, operatedFrame⟩ :=
    executionRequests_queueFrames electra requestedOk withdrawnOk consolidatedOk
  obtain ⟨planned, plannedOk, executedFrame⟩ :=
    ((blockExecution_departureQueues electra executedOk).resolve_right
      fun ⟨g, _⟩ => Nat.not_le_of_lt early g).2
  have headFrame := blockHead_departureQueues electra headedOk executedFrame revealedOk votedOk
  have taken : blockPartialsTaken config checks s block =
      planned.processedPartialWithdrawalsCount.toNat := by
    simp [blockPartialsTaken, capella, notGloas, headedOk, plannedOk, Except.toOption, bind,
      Except.bind, pure, Except.pure]
  have headQueue :
      run.headed.pendingPartialWithdrawals electra = s.pendingPartialWithdrawals electra := by
    obtain ⟨_, _, same⟩ := processBlockHeader_eq headedOk
    rw [same]
  have operatedCoverage : DepartureCoverage run.result operated
      ((first ++ exits) ++ consolidations) := by
    simpa only [List.append_assoc] using
      firstCoverage.append_of_effectiveKept covered prefixSites.1.lifecycle requestsLife
        prefixSites.1.kept.effective
  refine ⟨sites, first ++ exits, consolidations, ⟨recorded, ?_, ?_, ?_, consolidationSites,
    consolidationEntries, ?_, ?_, ?_, ?_⟩⟩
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
    change run.result.earliestExitEpoch electra = s.earliestExitEpoch electra at firstEpoch
    change run.result.exitBalanceToConsume electra = s.exitBalanceToConsume electra at firstBalance
    change t.earliestExitEpoch electra = operated.earliestExitEpoch electra at lastEpoch
    change t.exitBalanceToConsume electra = operated.exitBalanceToConsume electra at lastBalance
    rw [firstEpoch, firstBalance] at linked
    rw [List.map_append, lastEpoch, lastBalance, operatedFrame.1, operatedFrame.2]
    exact linked
  · have initial := withdrawnFrame.trans
      ((congrArg (fun q => (q.2.2.1, q.2.2.2.1)) requestedFrame).trans
        ((congrArg (fun p => (p.1, p.2.1)) prefixSites.1.consolidation).trans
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
  · rw [taken, ← headQueue]
    exact (getExpectedWithdrawals_bounds plannedOk).2.2.1 electra
  · have last := congrArg (fun q => q.2.2.2.2.toList) tailFrame
    have head := congrArg (fun q => q.2.2.2.2.toList) headFrame
    change (t.pendingPartialWithdrawals electra).data.toList =
      (operated.pendingPartialWithdrawals electra).data.toList at last
    change (run.result.pendingPartialWithdrawals electra).data.toList =
      ((s.pendingPartialWithdrawals electra).data.extract
        planned.processedPartialWithdrawalsCount.toNat
        (s.pendingPartialWithdrawals electra).data.size).toList at head
    rw [last, requestsAppended, firstAppended, head, taken, List.filterMap_append,
      List.append_assoc]
    simp
  · intro site present
    obtain ⟨source, same, kept⟩ := consolidationRequestsSites_prefix replayed site present
    exact ⟨source, same, prior.trans (requestPrefix.trans kept)⟩
  · intro called member
    rcases List.mem_append.mp member with earlier | later
    · obtain ⟨site, kept, slot, rate, first⟩ := firstSites called earlier
      exact ⟨site, headPrefix.trans kept, slot.trans headPrefix.active.1, rate, first⟩
    · obtain ⟨site, kept, slot, rate, first⟩ := requestSites called later
      exact ⟨site, prior.trans kept, slot.trans prior.active.1, rate, first⟩

/-- From Electra, a block records its departure calls and the sites they read.

Before Gloas its execution requests run last; from Gloas those of its parent run first. -/
private theorem block_departure_sites {fork : Fork} (electra : .pectra ≤ fork)
    {engine : ExecutionEngine preset fork} {s t : BeaconState preset fork}
    {block : BeaconBlock preset fork} (indexable : s.RegistryIndexable)
    (ok : processBlock config checks engine s block = .ok t) :
    ∃ sites exits consolidations,
      BlockDepartureSites (config := config) (checks := checks) electra engine s t block sites
        exits consolidations := by
  by_cases gloas : .glamsterdam ≤ fork
  · exact block_departure_sites_gloas electra gloas indexable ok
  · exact block_departure_sites_early electra (Nat.lt_of_not_le gloas) indexable ok

private theorem block_indexedTrace_sites {fork : Fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    {engine : ExecutionEngine preset fork}
    {s t : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- Each position of the registry of `s` fits a 64-bit validator index.
    (indexable : s.RegistryIndexable)
    -- The block takes `s` to `t`, and `cap` and `exitCap` are two bounds on rates.
    (ok : processBlock config checks engine s block = .ok t) (cap exitCap : Nat)
    -- The exit churn limit of `s`, when it is computed, is at most `exitCap`.
    (below : ExitRateBelow config exitCap s)
    -- The consolidation churn limit of each consolidation site of the block is at most `cap`.
    (rates : ∀ sites, blockConsolidationSites config checks engine s block = .ok sites →
      ∀ site ∈ sites.map (·.input), ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap) :
    -- The consolidation sites of the block are some `sites`.
    ∃ sites, blockConsolidationSites config checks engine s block = .ok sites ∧
    -- Some lists of exit calls and consolidation calls match the block.
    ∃ exits consolidations : List (IndexedDepartureCall preset config),
      -- Every call starts no earlier than the epoch past the seed lookahead of the epoch of `s`.
      DepartureCallsFrom ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
        (exits ++ consolidations) ∧
      -- The exit calls, then the consolidation calls, cover every new exit from `s` to `t`.
      DepartureCoverage s t (exits ++ consolidations) ∧
      -- The exit calls take the exit queue of `s` to that of `t`.
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (exits.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
      -- The consolidation calls take the consolidation queue of `s` to that of `t`.
      DepartureQueueTrace (s.earliestConsolidationEpoch electra)
        (s.consolidationBalanceToConsume electra) (consolidations.map (·.call))
        (t.earliestConsolidationEpoch electra) (t.consolidationBalanceToConsume electra) ∧
      -- The rate of every exit call is at most `exitCap`.
      (∀ called ∈ exits,
        called.call.rate.toNat ≤ exitCap) ∧
      -- The rate of every consolidation call is at most `cap`.
      (∀ called ∈ consolidations, called.call.rate.toNat ≤ cap) ∧
      -- Each consolidation call takes its first epoch and its rate from a state of `sites`.
      ConsolidationCallSites preset config consolidations (sites.map (·.input)) ∧
      -- No consolidation call appends a partial withdrawal.
      (∀ called ∈ consolidations, called.entry = none) ∧
      -- The block reads at most as many partial withdrawals as `s` queues.
      blockPartialsTaken config checks s block ≤ (s.pendingPartialWithdrawals electra).data.size ∧
      -- The queue of partial withdrawals of `t` is that of `s` without the entries the block reads.
      (t.pendingPartialWithdrawals electra).data.toList =
        (s.pendingPartialWithdrawals electra).data.toList.drop
            (blockPartialsTaken config checks s block) ++
          -- Then it gains the entries of the exit calls, in order.
          exits.filterMap (·.entry) := by
  obtain ⟨sites, exits, consolidations, witnessed⟩ := block_departure_sites electra indexable ok
  obtain ⟨exitFrom, exitRates⟩ := exit_sites_bounds exitCap below witnessed.exitSources
  have consolidationFrom := callsFrom_of_sites (s := s) (calls := consolidations) fun called mem =>
    let ⟨site, _, slot, _, first⟩ := witnessed.consolidationSources called mem
    ⟨site, slot, first⟩
  refine ⟨sites, witnessed.recorded, exits, consolidations, exitFrom.append consolidationFrom,
    witnessed.coverage, witnessed.exitTrace, witnessed.consolidationTrace, exitRates, ?_,
    witnessed.consolidationSites, witnessed.consolidationEntries, witnessed.partialCount,
    witnessed.partials⟩
  intro called member
  obtain ⟨site, present, _, rate⟩ := witnessed.consolidationSites called member
  obtain ⟨source, rfl, _⟩ := witnessed.consolidationPrefixes site present
  exact rates _ witnessed.recorded _ present electra _ rate

/-- The accepted requests of the block, from its parent payload from Gloas on. -/
@[no_expose] def _root_.EthLib.Consensus.Step.acceptedConsolidations
    {x y : ForkedBeaconState preset} (step : Step config checks x y) :
    List (ConsolidationSite preset) :=
  match step with
  | .slot _ => []
  | .block engine signed _ _ =>
    ((blockConsolidationSites config checks engine x.state signed.message).toOption).getD []

/-- The input states of requests that queue a consolidation, in block order.

From Gloas they are the input states of the parent payload's requests that queue one. -/
def _root_.EthLib.Consensus.Step.consolidationSites {x y : ForkedBeaconState preset}
    (step : Step config checks x y) : List (ForkedBeaconState preset) :=
  step.acceptedConsolidations.map (·.input)

/-- The input states of requests that queue a consolidation, in run order. -/
def _root_.EthLib.Consensus.Run.consolidationSites {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → List (ForkedBeaconState preset)
  | _, .nil => []
  | _, .snoc pre step => pre.consolidationSites ++ step.consolidationSites

/-- The number of queued partial withdrawals that a step reads. -/
private def _root_.EthLib.Consensus.Step.partialsTaken {x y : ForkedBeaconState preset}
    (step : Step config checks x y) : Nat :=
  match step with
  | .slot _ => 0
  | .block _ signed _ _ => blockPartialsTaken config checks x.state signed.message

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
theorem _root_.EthLib.Consensus.Run.consolidationSites_append
    {a b c : ForkedBeaconState preset} (one : Run config checks a b)
    (two : Run config checks b c) :
    (one.append two).consolidationSites = one.consolidationSites ++ two.consolidationSites := by
  induction two with
  | nil => simp [Run.append, Run.consolidationSites]
  | snoc two step ih => simp only [Run.append, Run.consolidationSites, ih, List.append_assoc]

/-- A request that grows the pending consolidations records its input state as a site. -/
private theorem consolidationRequestsSites_mem {fork : Fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    {s mid next last : BeaconState preset fork} {sites : List (ConsolidationSite preset)}
    {pre rest : List ConsolidationRequest} {request : ConsolidationRequest}
    -- The replay of the requests `pre`, then `request`, then `rest`, gives `last` and `sites`.
    (ok : consolidationRequestsSites config electra s (pre ++ request :: rest) =
      .ok (last, sites))
    -- The requests `pre` take `s` to `mid`.
    (reached : pre.foldlM (processConsolidationRequest config · electra ·) s = .ok mid)
    -- The request `request` takes `mid` to `next`.
    (stepped : processConsolidationRequest config mid electra request = .ok next)
    -- The request changes the number of pending consolidations.
    (grows : (next.pendingConsolidations electra).data.size ≠
      (mid.pendingConsolidations electra).data.size) :
    -- The state `mid` is one of the sites.
    (⟨fork, mid⟩ : ForkedBeaconState preset) ∈ sites.map (·.input) := by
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
    rw [List.map_append]
    exact List.mem_append_right _ (ih replayed reached)

/-- Only a consolidation request that sets its source's exit epoch moves the consolidation queue. -/
theorem consolidationQueue_dispatch {fork : Fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The fork is before Gloas.
    (early : fork < .glamsterdam) {s t : BeaconState preset fork} :
    -- The property `Kept` says that `t` has the earliest consolidation epoch of `s`.
    let Kept := t.earliestConsolidationEpoch electra = s.earliestConsolidationEpoch electra ∧
      -- The property `Kept` also says that `t` has the consolidation balance to consume of `s`.
      t.consolidationBalanceToConsume electra = s.consolidationBalanceToConsume electra
    -- The input stage of a block keeps the consolidation queue.
    ((∃ (engine : ExecutionEngine preset fork) (block : BeaconBlock preset fork),
        OperationsInput config checks engine s block t) → Kept) ∧
    -- A proposer slashing keeps the consolidation queue.
    ((∃ slashing, processProposerSlashing config checks s slashing = .ok t) → Kept) ∧
    -- An attester slashing keeps the consolidation queue.
    ((∃ slashing, processAttesterSlashing config checks s slashing = .ok t) → Kept) ∧
    -- An attestation keeps the consolidation queue.
    ((∃ parentSlot attestation,
        processAttestation config checks s parentSlot attestation = .ok t) → Kept) ∧
    -- Before Heze, a deposit keeps the consolidation queue.
    ((∃ (before : fork < .hegota) (deposit : Deposit),
        processDeposit config checks before s deposit = .ok t) → Kept) ∧
    -- A voluntary exit keeps the consolidation queue.
    ((∃ exit, processVoluntaryExit config checks s exit = .ok t) → Kept) ∧
    -- A change of withdrawal credentials keeps the consolidation queue.
    ((∃ change, processBlsToExecutionChange config checks s change = .ok t) → Kept) ∧
    -- A deposit request keeps the consolidation queue.
    ((∃ request, processDepositRequest s electra request = .ok t) → Kept) ∧
    -- A withdrawal request keeps the consolidation queue.
    ((∃ request, processWithdrawalRequest config s electra request = .ok t) → Kept) ∧
    -- From Altair, a sync aggregate keeps the consolidation queue.
    ((∃ (altair : .altair ≤ fork ∧ fork < .pq) (aggregate : SyncAggregate preset),
        processSyncAggregate config checks s altair aggregate = .ok t) → Kept) ∧
    -- A consolidation request returns its state.
    (∀ request, processConsolidationRequest config s electra request = .ok t →
      -- Or the request switches the credentials of some validator.
      t = s ∨ (∃ index, switchToCompoundingValidator s electra index = .ok t) ∨
        -- Or the request queues some `source` at `sourceIndex` into `targetIndex`.
        ∃ (sourceIndex targetIndex : ValidatorIndex) (source : Validator),
          -- The validator at `sourceIndex` of `s` is `source`.
          getValidator s sourceIndex = .ok source ∧
          -- The consolidation of `source` into `targetIndex` takes `s` to `t`.
          queueConsolidation config s electra sourceIndex source targetIndex = .ok t) ∧
    -- A credential switch keeps the consolidation queue.
    (∀ index, switchToCompoundingValidator s electra index = .ok t → Kept) ∧
    -- A queued consolidation makes one call of the consolidation queue.
    (∀ (sourceIndex targetIndex : ValidatorIndex) (source : Validator),
      queueConsolidation config s electra sourceIndex source targetIndex = .ok t →
      ∃ call : DepartureQueueCall,
        -- The call spends the effective balance of `source`.
        call.amount = source.effectiveBalance ∧
        -- The call starts from the earliest consolidation epoch of `s`.
        call.earliest = s.earliestConsolidationEpoch electra ∧
        -- The call starts from the consolidation balance to consume of `s`.
        call.available = s.consolidationBalanceToConsume electra ∧
        -- The call gives the earliest consolidation epoch of `t`.
        call.epoch = t.earliestConsolidationEpoch electra ∧
        -- The balance the call leaves is the consolidation balance to consume of `t`.
        call.left = t.consolidationBalanceToConsume electra ∧
        -- The rate of the call is the consolidation churn limit of `s`.
        getConsolidationChurnLimit config s = .ok call.rate ∧
        -- The first epoch of the call is the activation exit epoch of the current epoch of `s`.
        computeActivationExitEpoch preset (getCurrentEpoch s) = .ok call.first ∧
        -- Some validator `next` is at `sourceIndex` of `t`.
        ∃ next, getValidator t sourceIndex = .ok next ∧ next.exitEpoch = call.epoch) := by
  intro Kept
  -- Each frame below equates the consolidation part of the departure queues.
  have kept (frame : (departureQueues electra t).2.2 = (departureQueues electra s).2.2) :
      Kept := ⟨congrArg Prod.fst frame, congrArg (fun q => q.2.1) frame⟩
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) electra
  have before : fork < .hegota := Nat.lt_trans early (by decide)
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
  · rintro ⟨engine, block, started⟩
    obtain ⟨run, rfl⟩ := started.exists_run
    -- Before Gloas no parent payload runs, so the header runs on the state before the block.
    have headedOk := run.headedOk
    rw [run.parentedBefore early] at headedOk
    have executedOk := run.executedOk bellatrix
    have votedOk := run.votedOk before
    obtain ⟨planned, _, executedFrame⟩ :=
      ((blockExecution_departureQueues electra executedOk).resolve_right
        fun ⟨g, _⟩ => Nat.not_le_of_lt early g).2
    have frame := blockHead_departureQueues electra headedOk executedFrame run.revealedOk votedOk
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

/-- A slot step keeps the consolidation queue, across its epoch and its fork upgrades.

It does so at every fork from Electra, when the step does not cross into PQ. -/
theorem advanceSlotAcross_consolidationQueue {u v : ForkedBeaconState preset}
    (electra : .pectra ≤ u.fork) (target : .pectra ≤ v.fork) (within : PqUncrossed u.fork v.fork)
    (ok : advanceSlotAcross config checks u = .ok v) :
    v.state.earliestConsolidationEpoch target = u.state.earliestConsolidationEpoch electra ∧
      v.state.consolidationBalanceToConsume target =
        u.state.consolidationBalanceToConsume electra := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  obtain ⟨frame, _, _, _⟩ := upgrades_departureQueues (s := ⟨u.fork, advanced⟩)
    electra within upgraded target
  have both := (congrArg (fun q => q.2.2) frame).trans
    (slot_consolidationFrame electra advancedOk)
  exact ⟨congrArg Prod.fst both, congrArg (fun q => q.2.1) both⟩

/-- A request that grows the pending consolidations runs at a site of its block. -/
theorem Step.consolidationSites_of_request {fork : Fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The fork is before Gloas.
    (early : fork < .glamsterdam) {s t : BeaconState preset fork}
    -- These are the engine and the signed block of a block step from `s` to `t`.
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    -- No fork upgrade is due at `s`.
    {due : upgradeDue config ⟨fork, s⟩ = false}
    -- The block takes `s` to `t`, with its result validated.
    {ok : applySignedBlock config checks engine s signed true = .ok t}
    -- The fork is before Heze, and `expected` counts deposits.
    {before : fork < .hegota} {expected : Nat}
    {input proposed attested voted deposited exited changed requested withdrawn consolidated mid
      next : BeaconState preset fork}
    {pre rest : List ConsolidationRequest} {request : ConsolidationRequest}
    -- The input stage takes `s` to `input`.
    (inputOk : OperationsInput config checks engine s signed.message input)
    -- The expected count of deposits at `input` is `expected`.
    (expectedOk : expectedDepositCount input before = .ok expected)
    -- The body holds `expected` deposits.
    (count : (signed.message.body.deposits before).data.size = expected)
    -- The proposer slashings take `input` to `proposed`.
    (proposedOk : signed.message.body.proposerSlashings.data.foldlM
      (processProposerSlashing config checks) input = .ok proposed)
    -- The attester slashings take `proposed` to `attested`.
    (attestedOk : signed.message.body.attesterSlashings.data.foldlM
      (processAttesterSlashing config checks) proposed = .ok attested)
    -- The attestations take `attested` to `voted`.
    (votedOk : signed.message.body.attestations.data.foldlM
      (processAttestation config checks · s.latestBlockHeader.slot ·) attested = .ok voted)
    -- The deposits take `voted` to `deposited`.
    (depositedOk : (signed.message.body.deposits before).data.foldlM
      (processDeposit config checks before) voted = .ok deposited)
    -- The voluntary exits take `deposited` to `exited`.
    (exitedOk : signed.message.body.exits.foldlM
      (processVoluntaryExit config checks) deposited = .ok exited)
    -- The changes of withdrawal credentials take `exited` to `changed`.
    (changedOk : processBlsToExecutionChanges config checks exited signed.message.body =
      .ok changed)
    -- The deposit requests take `changed` to `requested`.
    (requestedOk : (signed.message.body.executionRequests ⟨electra, early⟩).deposits.data.foldlM
      (processDepositRequest · electra ·) changed = .ok requested)
    -- The withdrawal requests take `requested` to `withdrawn`.
    (withdrawnOk :
      (signed.message.body.executionRequests ⟨electra, early⟩).withdrawals.data.foldlM
        (processWithdrawalRequest config · electra ·) requested = .ok withdrawn)
    -- The consolidation requests take `withdrawn` to `consolidated`.
    (consolidatedOk :
      (signed.message.body.executionRequests ⟨electra, early⟩).consolidations.data.toList.foldlM
        (processConsolidationRequest config · electra ·) withdrawn = .ok consolidated)
    -- The consolidation requests are `pre`, then `request`, then `rest`.
    (split : (signed.message.body.executionRequests ⟨electra, early⟩).consolidations.data.toList =
      pre ++ request :: rest)
    -- The requests `pre` take `withdrawn` to `mid`.
    (reached : pre.foldlM (processConsolidationRequest config · electra ·) withdrawn = .ok mid)
    -- The request `request` takes `mid` to `next`.
    (stepped : processConsolidationRequest config mid electra request = .ok next)
    -- The request changes the number of pending consolidations.
    (grows : (next.pendingConsolidations electra).data.size ≠
      (mid.pendingConsolidations electra).data.size) :
    -- The state `mid` is a consolidation site of the block step.
    (⟨fork, mid⟩ : ForkedBeaconState preset) ∈
      (Step.block (checks := checks) engine signed due ok).consolidationSites := by
  obtain ⟨sites, replayed⟩ := consolidationRequestsSites_result consolidatedOk
  rw [← Array.foldlM_toList] at proposedOk attestedOk votedOk depositedOk exitedOk
  rw [← Array.foldlM_toList] at requestedOk withdrawnOk
  have recorded := blockConsolidationSites_ok electra early inputOk expectedOk count proposedOk
    attestedOk votedOk depositedOk exitedOk changedOk requestedOk withdrawnOk replayed
  simp only [Step.consolidationSites, Step.acceptedConsolidations, recorded, Except.toOption,
    Option.getD_some]
  rw [split] at replayed
  exact consolidationRequestsSites_mem electra replayed reached stepped grows

/-- From Gloas, a parent request growing the pending consolidations runs at a site of its block. -/
theorem Step.consolidationSites_of_parent_request {fork : Fork}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {s t : BeaconState preset fork}
    -- These are the engine and the signed block of a block step from `s` to `t`.
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    -- No fork upgrade is due at `s`.
    {due : upgradeDue config ⟨fork, s⟩ = false}
    -- The block takes `s` to `t`, with its result validated.
    {ok : applySignedBlock config checks engine s signed true = .ok t}
    {settled deposited withdrawn consolidated mid next : BeaconState preset fork}
    {pre rest : List ConsolidationRequest} {request : ConsolidationRequest}
    -- The parent is full.
    (full : (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
      (s.latestExecutionPayloadBid gloas).blockHash)
    -- The payment of the builder of the parent payload takes `s` to `settled`.
    (settledOk : settleParentPayment s gloas = .ok settled)
    -- The deposit requests of the parent take `settled` to `deposited`.
    (depositedOk : (signed.message.body.parentExecutionRequests gloas).deposits.data.toList.foldlM
      (processDepositRequest · (Nat.le_trans (by decide) gloas) ·) settled = .ok deposited)
    -- The withdrawal requests of the parent take `deposited` to `withdrawn`.
    (withdrawnOk :
      (signed.message.body.parentExecutionRequests gloas).withdrawals.data.toList.foldlM
        (processWithdrawalRequest config · (Nat.le_trans (by decide) gloas) ·) deposited =
        .ok withdrawn)
    -- The consolidation requests of the parent take `withdrawn` to `consolidated`.
    (consolidatedOk :
      (signed.message.body.parentExecutionRequests gloas).consolidations.data.toList.foldlM
        (processConsolidationRequest config · (Nat.le_trans (by decide) gloas) ·) withdrawn =
        .ok consolidated)
    -- The consolidation requests of the parent are `pre`, then `request`, then `rest`.
    (split : (signed.message.body.parentExecutionRequests gloas).consolidations.data.toList =
      pre ++ request :: rest)
    -- The requests `pre` take `withdrawn` to `mid`.
    (reached : pre.foldlM (processConsolidationRequest config · (Nat.le_trans (by decide) gloas) ·)
      withdrawn = .ok mid)
    -- The request `request` takes `mid` to `next`.
    (stepped : processConsolidationRequest config mid (Nat.le_trans (by decide) gloas) request =
      .ok next)
    -- The request changes the number of pending consolidations.
    (grows : (next.pendingConsolidations (Nat.le_trans (by decide) gloas)).data.size ≠
      (mid.pendingConsolidations (Nat.le_trans (by decide) gloas)).data.size) :
    -- The state `mid` is a consolidation site of the block step.
    (⟨fork, mid⟩ : ForkedBeaconState preset) ∈
      (Step.block (checks := checks) engine signed due ok).consolidationSites := by
  obtain ⟨sites, replayed⟩ := consolidationRequestsSites_result consolidatedOk
  have notEarly : ¬ (.pectra ≤ fork ∧ fork < .glamsterdam) :=
    fun early => absurd gloas (Nat.not_le_of_lt early.2)
  -- From Gloas the sites are those of the parent payload, which is full.
  have recorded : blockConsolidationSites config checks engine s signed.message = .ok sites := by
    simp only [blockConsolidationSites, notEarly, gloas, ↓reduceDIte, parentConsolidationSites,
      full, ne_eq, not_true_eq_false, ↓reduceIte, settledOk, depositedOk, withdrawnOk, replayed,
      bind, Except.bind, pure, Except.pure]
  simp only [Step.consolidationSites, Step.acceptedConsolidations, recorded, Except.toOption,
    Option.getD_some]
  rw [split] at replayed
  exact consolidationRequestsSites_mem _ replayed reached stepped grows

/-- One step's indexed calls trace both departure queues with exit churn at most `exitCap`.

The step does not cross into PQ. -/
private theorem step_indexedTrace_sites_cap {x y : ForkedBeaconState preset}
    -- A step takes `x` to `y`.
    (step : Step config checks x y)
    -- The fork of `x` is Electra or later.
    (electra : .pectra ≤ x.fork)
    -- Each position of the registry of `x` fits a 64-bit validator index.
    (indexable : x.state.RegistryIndexable)
    -- The fork of `y` is Electra or later, and `cap` and `exitCap` are two bounds on rates.
    (targetElectra : .pectra ≤ y.fork)
    (within : PqUncrossed x.fork y.fork) (cap exitCap : Nat)
    -- The exit churn limit of `x`, when it is computed, is at most `exitCap`.
    (below : ExitRateBelow config exitCap x.state)
    -- The consolidation churn limit of each consolidation site of the step is at most `cap`.
    (rates : ∀ site ∈ step.consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap) :
    -- Some lists of exit calls and consolidation calls match the step.
    ∃ exits consolidations : List (IndexedDepartureCall preset config),
      -- Every call starts no earlier than the epoch past the seed lookahead of the epoch of `x`.
      DepartureCallsFrom ((getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
        (exits ++ consolidations) ∧
      -- The exit calls, then the consolidation calls, cover every new exit from `x` to `y`.
      DepartureCoverage x.state y.state (exits ++ consolidations) ∧
      -- The exit calls take the exit queue of `x` to that of `y`.
      DepartureQueueTrace (x.state.earliestExitEpoch electra)
        (x.state.exitBalanceToConsume electra) (exits.map (·.call))
        (y.state.earliestExitEpoch targetElectra) (y.state.exitBalanceToConsume targetElectra) ∧
      -- The consolidation calls take the consolidation queue of `x` to that of `y`.
      DepartureQueueTrace (x.state.earliestConsolidationEpoch electra)
        (x.state.consolidationBalanceToConsume electra) (consolidations.map (·.call))
        (y.state.earliestConsolidationEpoch targetElectra)
        (y.state.consolidationBalanceToConsume targetElectra) ∧
      -- The rate of every exit call is at most `exitCap`.
      (∀ called ∈ exits,
        called.call.rate.toNat ≤ exitCap) ∧
      -- The rate of every consolidation call is at most `cap`.
      (∀ called ∈ consolidations, called.call.rate.toNat ≤ cap) ∧
      -- Each consolidation call takes its first epoch and its rate from a site of the step.
      ConsolidationCallSites preset config consolidations step.consolidationSites ∧
      -- No consolidation call appends a partial withdrawal.
      (∀ called ∈ consolidations, called.entry = none) ∧
      -- The step reads at most as many partial withdrawals as `x` queues.
      step.partialsTaken ≤ (x.state.pendingPartialWithdrawals electra).data.size ∧
      -- The queue of partial withdrawals of `y` is that of `x` without the entries the step reads.
      (y.state.pendingPartialWithdrawals targetElectra).data.toList =
        (x.state.pendingPartialWithdrawals electra).data.toList.drop step.partialsTaken ++
          -- Then it gains the entries of the exit calls, in order.
          exits.filterMap (·.entry) := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    obtain ⟨frame, data, _, _⟩ := upgrades_departureQueues (s := ⟨x.fork, advanced⟩)
      electra within upgraded targetElectra
    obtain ⟨calls, firsts, trace, covered, exitRates, appended⟩ :=
      slot_indexedTrace electra indexable exitCap below advancedOk
    have consolidationFrame := slot_consolidationFrame electra advancedOk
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
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    have processed := run.processedOk
    obtain ⟨sites, recorded, traced⟩ := block_indexedTrace_sites electra indexable
      processed cap exitCap below
      (by
        intro sites recorded site member h rate computed
        apply rates site ?_ h rate computed
        simpa only [Step.consolidationSites, Step.acceptedConsolidations, recorded,
          Except.toOption, Option.getD_some] using member)
    simpa only [Step.consolidationSites, Step.acceptedConsolidations, Step.partialsTaken, recorded,
      Except.toOption, Option.getD_some] using traced

private theorem step_indexedTrace_sites {x y : ForkedBeaconState preset}
    -- A step takes `x` to `y`.
    (step : Step config checks x y)
    -- The fork of `x` is Electra or later.
    (electra : .pectra ≤ x.fork)
    -- The fork of `y` is before Gloas.
    (early : y.fork < .glamsterdam)
    -- The fork of `y` is Electra or later, and `cap` bounds the consolidation rates.
    (targetElectra : .pectra ≤ y.fork) (cap : Nat)
    -- The consolidation churn limit of each consolidation site of the step is at most `cap`.
    (rates : ∀ site ∈ step.consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap) :
    -- Some lists of exit calls and consolidation calls match the step.
    ∃ exits consolidations : List (IndexedDepartureCall preset config),
      -- Every call starts no earlier than the epoch past the seed lookahead of the epoch of `x`.
      DepartureCallsFrom ((getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
        (exits ++ consolidations) ∧
      -- The exit calls, then the consolidation calls, cover every new exit from `x` to `y`.
      DepartureCoverage x.state y.state (exits ++ consolidations) ∧
      -- The exit calls take the exit queue of `x` to that of `y`.
      DepartureQueueTrace (x.state.earliestExitEpoch electra)
        (x.state.exitBalanceToConsume electra) (exits.map (·.call))
        (y.state.earliestExitEpoch targetElectra) (y.state.exitBalanceToConsume targetElectra) ∧
      -- The consolidation calls take the consolidation queue of `x` to that of `y`.
      DepartureQueueTrace (x.state.earliestConsolidationEpoch electra)
        (x.state.consolidationBalanceToConsume electra) (consolidations.map (·.call))
        (y.state.earliestConsolidationEpoch targetElectra)
        (y.state.consolidationBalanceToConsume targetElectra) ∧
      -- The rate of every exit call is at most the maximum activation and exit churn.
      (∀ called ∈ exits,
        called.call.rate.toNat ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat) ∧
      -- The rate of every consolidation call is at most `cap`.
      (∀ called ∈ consolidations, called.call.rate.toNat ≤ cap) ∧
      -- Each consolidation call takes its first epoch and its rate from a site of the step.
      ConsolidationCallSites preset config consolidations step.consolidationSites ∧
      -- No consolidation call appends a partial withdrawal.
      (∀ called ∈ consolidations, called.entry = none) ∧
      -- The step reads at most as many partial withdrawals as `x` queues.
      step.partialsTaken ≤ (x.state.pendingPartialWithdrawals electra).data.size ∧
      -- The queue of partial withdrawals of `y` is that of `x` without the entries the step reads.
      (y.state.pendingPartialWithdrawals targetElectra).data.toList =
        (x.state.pendingPartialWithdrawals electra).data.toList.drop step.partialsTaken ++
          -- Then it gains the entries of the exit calls, in order.
          exits.filterMap (·.entry) :=
  step_indexedTrace_sites_cap step electra
    (BeaconState.RegistryWithinLimit.indexable
      (x.state.validators.size_le (Nat.lt_of_le_of_lt step.chainStep.fork_le early)))
    targetElectra (.of_lt_pq (Nat.lt_trans early (by decide))) cap _
    (ExitRateBelow.of_max (Nat.lt_of_le_of_lt step.chainStep.fork_le early) x.state) rates

/-- A run's indexed calls trace both departure queues with exit churn at most `exitCap`.

The run does not cross into PQ. -/
private theorem run_indexedTrace_sites_cap {x y : ForkedBeaconState preset}
    -- A run from `x` to `y`, and the fork of `x` is Electra or later.
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork)
    -- The fork of `y` is Electra or later, and `cap` and `exitCap` are two bounds on rates.
    (targetElectra : .pectra ≤ y.fork) (within : PqUncrossed x.fork y.fork) (cap exitCap : Nat)
    -- Where each step of the run starts, each registry position fits a 64-bit validator index.
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    -- Where each step of the run starts, the exit churn limit is at most `exitCap`.
    (exitSteps : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ExitRateBelow config exitCap u.state)
    -- The consolidation churn limit of each consolidation site of the run is at most `cap`.
    (rates : ∀ site ∈ tail.consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap) :
    -- Some lists of exit calls and consolidation calls match the run.
    ∃ exits consolidations : List (IndexedDepartureCall preset config),
      -- Every call starts no earlier than the epoch past the seed lookahead of the epoch of `x`.
      DepartureCallsFrom ((getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
        (exits ++ consolidations) ∧
      -- Each departure charge of the run has a call tagged with its position.
      (∀ charge ∈ tail.departureCharges, ∃ called ∈ exits ++ consolidations,
        called.index = some charge.index ∧
          -- The call is at the epoch of the charge.
          called.call.epoch.toNat = charge.epoch ∧
          -- The call spends the amount of the charge.
          called.call.amount.toNat = charge.amount) ∧
      -- The exit calls take the exit queue of `x` to that of `y`.
      DepartureQueueTrace (x.state.earliestExitEpoch electra)
        (x.state.exitBalanceToConsume electra) (exits.map (·.call))
        (y.state.earliestExitEpoch targetElectra) (y.state.exitBalanceToConsume targetElectra) ∧
      -- The consolidation calls take the consolidation queue of `x` to that of `y`.
      DepartureQueueTrace (x.state.earliestConsolidationEpoch electra)
        (x.state.consolidationBalanceToConsume electra) (consolidations.map (·.call))
        (y.state.earliestConsolidationEpoch targetElectra)
        (y.state.consolidationBalanceToConsume targetElectra) ∧
      -- The rate of every exit call is at most `exitCap`.
      (∀ called ∈ exits,
        called.call.rate.toNat ≤ exitCap) ∧
      -- The rate of every consolidation call is at most `cap`.
      (∀ called ∈ consolidations, called.call.rate.toNat ≤ cap) ∧
      -- Each consolidation call takes its first epoch and its rate from a site of the run.
      ConsolidationCallSites preset config consolidations tail.consolidationSites ∧
      -- No consolidation call appends a partial withdrawal.
      (∀ called ∈ consolidations, called.entry = none) ∧
      -- The run removes as many partial withdrawals as it reads.
      tail.partialsRemoved.length = tail.partialsTaken ∧
      -- The removed entries, then the queue of partial withdrawals of `y`, are the queue of `x`.
      tail.partialsRemoved ++ (y.state.pendingPartialWithdrawals targetElectra).data.toList =
        (x.state.pendingPartialWithdrawals electra).data.toList ++
          -- Then it gains the entries of the exit calls, in order.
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
      firstEntries, firstBound, firstQueue⟩ := ih middleElectra
        (within.prefix step.chainStep.fork_le)
        (fun {u w} step' contained => indexable step' (.earlier contained step))
        (fun {u w} step' contained => exitSteps step' (.earlier contained step))
        (fun site member h rate computed =>
          rates site (List.mem_append_left _ member) h rate computed)
    obtain ⟨lastExits, lastConsolidations, lastFrom, covered, lastExitTrace,
      lastConsolidationTrace, lastExitRates, lastConsolidationRates, lastSites,
      lastEntries, lastBound, lastQueue⟩ :=
      step_indexedTrace_sites_cap step middleElectra (indexable step (.last pre step))
        targetElectra (within.suffix (fork_le_of_chainSteps pre.chainSteps)) cap exitCap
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
    -- A run from `x` to `y`, and the fork of `x` is Electra or later.
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork)
    -- The fork of `y` is before Gloas.
    (early : y.fork < .glamsterdam)
    -- The fork of `y` is Electra or later, and `cap` bounds the consolidation rates.
    (targetElectra : .pectra ≤ y.fork) (cap : Nat)
    -- The consolidation churn limit of each consolidation site of the run is at most `cap`.
    (rates : ∀ site ∈ tail.consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap) :
    -- Some lists of exit calls and consolidation calls match the run.
    ∃ exits consolidations : List (IndexedDepartureCall preset config),
      -- Every call starts no earlier than the epoch past the seed lookahead of the epoch of `x`.
      DepartureCallsFrom ((getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
        (exits ++ consolidations) ∧
      -- Each departure charge of the run has a call tagged with its position.
      (∀ charge ∈ tail.departureCharges, ∃ called ∈ exits ++ consolidations,
        called.index = some charge.index ∧
          -- The call is at the epoch of the charge.
          called.call.epoch.toNat = charge.epoch ∧
          -- The call spends the amount of the charge.
          called.call.amount.toNat = charge.amount) ∧
      -- The exit calls take the exit queue of `x` to that of `y`.
      DepartureQueueTrace (x.state.earliestExitEpoch electra)
        (x.state.exitBalanceToConsume electra) (exits.map (·.call))
        (y.state.earliestExitEpoch targetElectra) (y.state.exitBalanceToConsume targetElectra) ∧
      -- The consolidation calls take the consolidation queue of `x` to that of `y`.
      DepartureQueueTrace (x.state.earliestConsolidationEpoch electra)
        (x.state.consolidationBalanceToConsume electra) (consolidations.map (·.call))
        (y.state.earliestConsolidationEpoch targetElectra)
        (y.state.consolidationBalanceToConsume targetElectra) ∧
      -- The rate of every exit call is at most the maximum activation and exit churn.
      (∀ called ∈ exits,
        called.call.rate.toNat ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat) ∧
      -- The rate of every consolidation call is at most `cap`.
      (∀ called ∈ consolidations, called.call.rate.toNat ≤ cap) ∧
      -- Each consolidation call takes its first epoch and its rate from a site of the run.
      ConsolidationCallSites preset config consolidations tail.consolidationSites ∧
      -- No consolidation call appends a partial withdrawal.
      (∀ called ∈ consolidations, called.entry = none) ∧
      -- The run removes as many partial withdrawals as it reads.
      tail.partialsRemoved.length = tail.partialsTaken ∧
      -- The removed entries, then the queue of partial withdrawals of `y`, are the queue of `x`.
      tail.partialsRemoved ++ (y.state.pendingPartialWithdrawals targetElectra).data.toList =
        (x.state.pendingPartialWithdrawals electra).data.toList ++
          -- Then it gains the entries of the exit calls, in order.
          exits.filterMap (·.entry) :=
  run_indexedTrace_sites_cap tail electra targetElectra
    (.of_lt_pq (Nat.lt_trans early (by decide))) cap _
    (fun {u _} _ contained =>
      let ⟨_, _, _, uEarly, _⟩ := Apriori.Internal.Run.contains_step_facts contained early
      BeaconState.RegistryWithinLimit.indexable (u.state.validators.size_le uEarly))
    (fun {u _} _ contained =>
      let ⟨_, _, _, uEarly, _⟩ := Apriori.Internal.Run.contains_step_facts contained early
      ExitRateBelow.of_max uEarly u.state) rates

/-- From Electra, every departure charge of a run exits a seed lookahead after the next epoch.

It holds when each step starts with 64-bit registry positions, on a run that does not cross into PQ.
-/
private theorem run_departureCharges_epoch_ge_start_electra {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork) (within : PqUncrossed x.fork y.fork)
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable) :
    ∀ c ∈ tail.departureCharges,
      (getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ c.epoch := by
  -- Every rate fits 64 bits, so that cap serves for both queues.
  obtain ⟨exits, consolidations, firsts, matched, -⟩ :=
    run_indexedTrace_sites_cap tail electra
      (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)) within (2 ^ 64) (2 ^ 64)
      indexable
      (fun _ _ rate _ => (UInt64.toNat_lt rate).le)
      (fun _ _ _ rate _ => (UInt64.toNat_lt rate).le)
  intro charge member
  obtain ⟨called, present, -, epoch, -⟩ := matched charge member
  have placed := called.call.epoch_ge.2
  have first := firsts called present
  omega

/-- At every fork, a departure charge of a run that stays on one side of PQ exits a lookahead late.

That is, it exits a seed lookahead after the next epoch of the start.

It holds when each step starts with 64-bit registry positions.

Each step charges at least that far after its own epoch, which only grows along the run. -/
theorem Run.departureCharges_epoch_ge_start_of_indexable {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (within : PqUncrossed x.fork y.fork)
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable) :
    ∀ c ∈ tail.departureCharges,
      (getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ c.epoch := by
  induction tail with
  | nil => intro charge member; simp [Run.departureCharges] at member
  | @snoc middle last pre step ih =>
    intro charge member
    simp only [Run.departureCharges, List.mem_append] at member
    rcases member with earlier | here
    · exact ih (within.prefix (fork_le_of_chainSteps (Run.nil.snoc step).chainSteps))
        (fun inner contained => indexable inner (.earlier contained step)) charge earlier
    · have grows := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
      by_cases electra : .pectra ≤ middle.fork
      · -- The run of the last step alone starts where that step starts.
        have one := run_departureCharges_epoch_ge_start_electra (Run.nil.snoc step) electra
          (within.suffix (fork_le_of_chainSteps pre.chainSteps))
          (fun inner contained => by
            cases contained with
            | last => exact indexable step (.last pre step)
            | earlier contained => cases contained)
          charge (by simpa [Run.departureCharges] using here)
        omega
      · -- A step that starts before Electra stays before PQ, since the run does not cross it.
        have lastPq : last.fork < .pq := by
          rcases within with early | late
          · exact early
          · exact absurd (Nat.le_trans late (fork_le_of_chainSteps pre.chainSteps))
              (fun reached => electra (Nat.le_trans (by decide) reached))
        have one := departureCharges_epoch_ge_beforeElectra step (Nat.lt_of_not_le electra)
          lastPq charge here
        omega

/-- Before Gloas, every departure charge of a run exits a seed lookahead after the next epoch.

Each step charges at least that far after its own epoch, which only grows along the run. -/
theorem Run.departureCharges_epoch_ge_start_of_lt_glamsterdam {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (early : y.fork < .glamsterdam) :
    ∀ c ∈ tail.departureCharges,
      (getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ c.epoch :=
  -- Before Gloas the type of the registry bounds it.
  Run.departureCharges_epoch_ge_start_of_indexable tail
    (.of_lt_pq (Nat.lt_trans early (by decide))) fun {u _} _ contained =>
    let ⟨_, _, _, uEarly, _⟩ := Apriori.Internal.Run.contains_step_facts contained early
    BeaconState.RegistryWithinLimit.indexable (u.state.validators.size_le uEarly)

private theorem blockConsolidationSites_prefix {fork : Fork}
    {engine : ExecutionEngine preset fork} {s : BeaconState preset fork}
    {block : BeaconBlock preset fork} {sites : List (ConsolidationSite preset)}
    (ok : blockConsolidationSites config checks engine s block = .ok sites)
    (site : ForkedBeaconState preset) (member : site ∈ sites.map (·.input)) :
    ∃ u : BeaconState preset fork, site = ⟨fork, u⟩ ∧ SitePrefix s u := by
  unfold blockConsolidationSites at ok
  split at ok
  · rename_i electra
    have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) electra.1
    simp only [bind_ok_iff, ensure_ok_iff, pure, Except.pure, Except.ok.injEq,
      ← Array.foldlM_toList] at ok
    obtain ⟨_, startedOk,
      expected, expectedOk, _, count, proposed, proposedOk, attested, attestedOk,
      votedAtt, votedAttOk, deposited, depositedOk, exited, exitedOk, changed, changedOk,
      requested, requestedOk, withdrawn, withdrawnOk, ⟨last, recorded⟩, replayed, rfl⟩ := ok
    obtain ⟨run, rfl⟩ := stateBeforeOperations_ok startedOk
    -- Before Gloas no parent payload runs, so the header runs on the state before the block.
    have prior := blockHead_sitePrefix bellatrix run
    rw [run.parentedBefore electra.2] at prior
    have operations := (sitePrefixPreRequestLaws (config := config) (checks := checks)).preRequests
      proposedOk attestedOk votedAttOk depositedOk exitedOk changedOk
    have requests : SitePrefix changed requested := depositRequests_sitePrefix electra.1 requestedOk
    have withdrawals : SitePrefix requested withdrawn :=
      withdrawalRequests_sitePrefix electra.1 withdrawnOk
    obtain ⟨u, same, kept⟩ := consolidationRequestsSites_prefix replayed site member
    exact ⟨u, same, prior.trans (operations.trans (requests.trans (withdrawals.trans kept)))⟩
  · split at ok
    · exact parentConsolidationSites_prefix ok site member
    · cases ok; simp at member

/-- A consolidation site of a run from Electra lies from Electra up to the run's last fork.

It is no earlier than the run's first epoch.

In that epoch it reads the total active balance of the run's first state.

The run does not cross into PQ, whose upgrade exits each unregistered validator. -/
theorem consolidationSite_epoch_total_any_fork {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork)
    (within : PqUncrossed x.fork y.fork)
    (site : ForkedBeaconState preset) (member : site ∈ tail.consolidationSites) :
    .pectra ≤ site.fork ∧ site.fork ≤ y.fork ∧
      getCurrentEpoch x.state ≤ getCurrentEpoch site.state ∧
      (getCurrentEpoch site.state = getCurrentEpoch x.state →
        getTotalActiveBalance site.state = getTotalActiveBalance x.state) := by
  induction tail with
  | nil => simp [Run.consolidationSites] at member
  | @snoc middle last pre step ih =>
    have middleElectra := Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps)
    have stepFork := step.chainStep.fork_le
    have middleWithin := within.prefix stepFork
    rcases List.mem_append.mp member with previous | current
    · obtain ⟨siteElectra, siteFork, rest⟩ := ih middleWithin previous
      exact ⟨siteElectra, Nat.le_trans siteFork stepFork, rest⟩
    · cases step with
      | slot ok => simp [Step.consolidationSites, Step.acceptedConsolidations] at current
      | @block fork before after engine signed due applied =>
        unfold Step.consolidationSites Step.acceptedConsolidations at current
        cases replay : blockConsolidationSites config checks engine before signed.message with
        | error err => simp [replay, Except.toOption] at current
        | ok sites =>
          simp only [replay, Except.toOption, Option.getD_some] at current
          obtain ⟨u, rfl, kept⟩ := blockConsolidationSites_prefix replay site current
          have epoch : getCurrentEpoch u = getCurrentEpoch before := by
            simp only [getCurrentEpoch, kept.active.1]
          refine ⟨middleElectra, stepFork, ?_, ?_⟩
          · rw [epoch]
            exact currentEpoch_le_of_chainSteps pre.chainSteps
          · intro same
            have first := total_active_congr
              ((activeKept_of_chainSteps pre.chainSteps middleWithin).mono
                (getCurrentEpoch_le_activityFixedEpoch x.state))
              (epoch.symm.trans same)
              (run_same_epoch_effective pre (epoch.symm.trans same))
            have second := total_active_congr
              (kept.active.2.mono (getCurrentEpoch_le_activityFixedEpoch before)) epoch
              kept.effective
            exact second.trans first

/-- A consolidation site of a run from Electra lies between Electra and Gloas. -/
theorem consolidationSite_epoch_total {x y : ForkedBeaconState preset}
    -- A run from `x` to `y`, and the fork of `x` is Electra or later.
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork)
    -- The fork of `y` is before Gloas.
    (early : y.fork < .glamsterdam)
    -- A consolidation site of the run.
    (site : ForkedBeaconState preset) (member : site ∈ tail.consolidationSites) :
    -- The fork of the site is Electra or later.
    .pectra ≤ site.fork ∧ site.fork < .glamsterdam ∧
      -- The site is no earlier than the first epoch of the run.
      getCurrentEpoch x.state ≤ getCurrentEpoch site.state ∧
      -- If the site is in that epoch, its total active balance is that of `x`.
      (getCurrentEpoch site.state = getCurrentEpoch x.state →
        getTotalActiveBalance site.state = getTotalActiveBalance x.state) := by
  obtain ⟨siteElectra, siteFork, rest⟩ :=
    consolidationSite_epoch_total_any_fork tail electra (.of_lt_pq (Nat.lt_trans early (by decide)))
      site member
  exact ⟨siteElectra, Nat.lt_of_le_of_lt siteFork early, rest⟩

/-- A consolidation site reads the consolidation churn of the input state of a step of the run.

It holds at every fork. -/
theorem consolidationSite_rate_any_fork {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (site : ForkedBeaconState preset) (member : site ∈ tail.consolidationSites) :
    ∃ (u w : ForkedBeaconState preset) (step : Step config checks u w), tail.Contains step ∧
      (.pectra ≤ site.fork → .pectra ≤ u.fork) ∧
      ∀ rate : Gwei, getConsolidationChurnLimit config site.state = .ok rate →
        getConsolidationChurnLimit config u.state = .ok rate := by
  induction tail with
  | nil => simp [Run.consolidationSites] at member
  | @snoc middle last pre step ih =>
    rcases List.mem_append.mp member with previous | current
    · obtain ⟨u, w, found, contained, forks, rate⟩ := ih previous
      exact ⟨u, w, found, .earlier contained step, forks, rate⟩
    · cases step with
      | slot ok => simp [Step.consolidationSites, Step.acceptedConsolidations] at current
      | @block fork before after engine signed due applied =>
        unfold Step.consolidationSites Step.acceptedConsolidations at current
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
          rw [← computed]
          simp only [getConsolidationChurnLimit, getActivationExitChurnLimit,
            getBalanceChurnLimit, total]

/-- Before Gloas, a consolidation site reads the consolidation churn where a step of the run starts.
-/
theorem consolidationSite_rate {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (_early : y.fork < .glamsterdam)
    (site : ForkedBeaconState preset) (member : site ∈ tail.consolidationSites) :
    ∃ (u w : ForkedBeaconState preset) (step : Step config checks u w), tail.Contains step ∧
      (.pectra ≤ site.fork → .pectra ≤ u.fork) ∧
      ∀ rate : Gwei, getConsolidationChurnLimit config site.state = .ok rate →
        getConsolidationChurnLimit config u.state = .ok rate :=
  consolidationSite_rate_any_fork tail site member

private theorem exit_site_total_eq {fork : Fork} {s site : BeaconState preset fork}
    (kept : SitePrefix s site) :
    getTotalActiveBalance site = getTotalActiveBalance s := by
  have epoch : getCurrentEpoch site = getCurrentEpoch s := by
    simp only [getCurrentEpoch, kept.active.1]
  exact total_active_congr
    (kept.active.2.mono (getCurrentEpoch_le_activityFixedEpoch s)) epoch kept.effective

private theorem block_exit_sites {fork : Fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The fork is before Gloas.
    (early : fork < .glamsterdam) {engine : ExecutionEngine preset fork}
    {s t : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- The block takes `s` to `t`.
    (ok : processBlock config checks engine s block = .ok t) :
    -- Some lists of exit calls `calls` and consolidation calls `cons` match the block.
    ∃ calls cons : List (IndexedDepartureCall preset config),
      -- The exit calls, then the consolidation calls, cover every new exit from `s` to `t`.
      DepartureCoverage s t (calls ++ cons) ∧
      -- The exit calls take the exit queue of `s` to that of `t`.
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
      -- The queue of partial withdrawals of `t` is that of `s` without the entries the block reads.
      (t.pendingPartialWithdrawals electra).data.toList =
        (s.pendingPartialWithdrawals electra).data.toList.drop
            (blockPartialsTaken config checks s block) ++
          -- Then it gains the entries of the exit calls, in order.
          calls.filterMap (·.entry) ∧
      -- The consolidation calls take the consolidation queue of `s` to that of `t`.
      DepartureQueueTrace (s.earliestConsolidationEpoch electra)
        (s.consolidationBalanceToConsume electra) (cons.map (·.call))
        (t.earliestConsolidationEpoch electra) (t.consolidationBalanceToConsume electra) ∧
      -- No consolidation call appends a partial withdrawal.
      (∀ called ∈ cons, called.entry = none) ∧
      -- Each consolidation call reads a state `site`.
      (∀ called ∈ cons, ∃ site : BeaconState preset fork,
        -- From `s` to `site`, the registry never shrinks, and activity and effective balances stay.
        SitePrefix s site ∧
        -- The slot of `site` is that of `s`.
        site.slot = s.slot ∧
        -- The rate of the call is the consolidation churn limit of `site`.
        getConsolidationChurnLimit config site = .ok called.call.rate ∧
        -- The first epoch of the call is the activation exit epoch of the current epoch of `site`.
        computeActivationExitEpoch preset (getCurrentEpoch site) = .ok called.call.first) ∧
      -- Each exit call reads a state `site`.
      ∀ called ∈ calls, ∃ site : BeaconState preset fork,
        -- From `s` to `site`, the registry never shrinks, and activity and effective balances stay.
        SitePrefix s site ∧
        -- The slot of `site` is that of `s`.
        site.slot = s.slot ∧
        -- The rate of the call is the exit churn limit of `site`.
        exitChurnLimitAtFork config site = .ok called.call.rate ∧
        -- The first epoch of the call is the activation exit epoch of the current epoch of `site`.
        computeActivationExitEpoch preset (getCurrentEpoch site) = .ok called.call.first := by
  obtain ⟨_, calls, cons, witnessed⟩ := block_departure_sites electra
    (BeaconState.RegistryWithinLimit.indexable (s.validators.size_le early)) ok
  exact ⟨calls, cons, witnessed.coverage, witnessed.exitTrace, witnessed.partials,
    witnessed.consolidationTrace, witnessed.consolidationEntries, witnessed.consolidationSources,
    witnessed.exitSources⟩

end EthLib.Consensus.DirectSafety
