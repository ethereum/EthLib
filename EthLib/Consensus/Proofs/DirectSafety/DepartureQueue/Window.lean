module

public import EthLib.Consensus.Proofs.DirectSafety.IntervalFunding
public import EthLib.Consensus.Proofs.DirectSafety.DepartureQueue.Sites
public import EthLib.Consensus.Proofs.DirectSafety.DepartureQueue.PreElectra
-- The proofs use the private indexed traces and the counts of partial withdrawals.
import all EthLib.Consensus.Proofs.DirectSafety.DepartureQueue.Sites
-- The proofs use the private cohort bounds for the part of a run before Electra.
import all EthLib.Consensus.Proofs.DirectSafety.DepartureQueue.PreElectra
-- The proofs use the private trace bounds and the rules for composing them.
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Trace
-- The proofs use the private queue frames, including registry coverage and the site prefix.
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Frames
import EthLib.Consensus.Proofs.Transition.BalanceCappedWithdrawals
import EthLib.Consensus.Proofs.Transition.PartialWithdrawalQueue
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.WithdrawalAmounts
import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Batteries.Data.UInt

/-!
# Departure bounds over a window

Before Gloas, the charges of a run fit the capacity of the departure queues.

Partial withdrawal charges follow the entries consumed from their queue.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Index uniqueness turns matching tagged calls into an injection of charges into calls. -/
private theorem departureCharges_inject {charges : List DepartureCharge}
    {calls : List (IndexedDepartureCall preset config)} (unique : (charges.map (·.index)).Nodup)
    (matched : ∀ charge ∈ charges, ∃ called ∈ calls,
      called.index = some charge.index ∧ called.call.epoch.toNat = charge.epoch ∧
      called.call.amount.toNat = charge.amount) :
    ∃ injection : Fin charges.length → Fin calls.length,
      Function.Injective injection ∧
      ∀ i, (calls[injection i]).index = some charges[i].index ∧
        (calls[injection i]).call.epoch.toNat = charges[i].epoch ∧
        (calls[injection i]).call.amount.toNat = charges[i].amount := by
  classical
  have position (i : Fin charges.length) : ∃ j : Fin calls.length,
      calls[j].index = some charges[i].index ∧
      calls[j].call.epoch.toNat = charges[i].epoch ∧
      calls[j].call.amount.toNat = charges[i].amount := by
    obtain ⟨called, member, index, epoch, amount⟩ := matched charges[i] (List.getElem_mem _)
    obtain ⟨j, inside, atIndex⟩ := List.getElem_of_mem member
    refine ⟨⟨j, inside⟩, ?_⟩
    change calls[j].index = _ ∧ calls[j].call.epoch.toNat = _ ∧ calls[j].call.amount.toNat = _
    rw [atIndex]
    exact ⟨index, epoch, amount⟩
  choose injection paired using position
  refine ⟨injection, ?_, paired⟩
  intro i j same
  have indices : charges[i].index = charges[j].index :=
    Option.some.inj ((paired i).1.symm.trans (same ▸ (paired j).1))
  apply Fin.ext
  exact unique.eq_of_getElem_eq (by simp) (by simp)
    (by simpa using indices)

/-- An injection preserving amounts and completion epochs bounds every filtered charge sum. -/
private theorem departureCharges_le_calls {charges : List DepartureCharge}
    {calls : List (IndexedDepartureCall preset config)} (unique : (charges.map (·.index)).Nodup)
    (matched : ∀ charge ∈ charges, ∃ called ∈ calls,
      called.index = some charge.index ∧ called.call.epoch.toNat = charge.epoch ∧
      called.call.amount.toNat = charge.amount) (high : Nat) :
    ((charges.filter fun c => c.epoch ≤ high).map (·.amount)).sum ≤
      ((calls.filter fun c => c.call.epoch.toNat ≤ high).map fun c => c.call.amount.toNat).sum := by
  classical
  obtain ⟨injection, injective, paired⟩ := departureCharges_inject unique matched
  have bound := Finset.sum_le_sum_of_injOn
    (f := fun i : Fin charges.length => if charges[i].epoch ≤ high then charges[i].amount else 0)
    (g := fun j : Fin calls.length =>
      if calls[j].call.epoch.toNat ≤ high then calls[j].call.amount.toNat else 0)
    (s := Finset.univ) (t := Finset.univ) injection
    (fun _ _ _ _ same => injective same) (by simp)
    (fun i _ => by rw [(paired i).2.1, (paired i).2.2])
    (fun _ _ _ => Nat.zero_le _)
  have sums {α : Type} (xs : List α) (epoch amount : α → Nat) :
      (∑ i : Fin xs.length, if epoch xs[i] ≤ high then amount xs[i] else 0) =
        ((xs.filter fun x => epoch x ≤ high).map amount).sum := by
    rw [← List.sum_ofFn]
    change (List.ofFn (fun i : Fin xs.length =>
      if epoch xs[i.val] ≤ high then amount xs[i.val] else 0)).sum = _
    rw [List.ofFn_getElem_eq_map xs (fun x => if epoch x ≤ high then amount x else 0)]
    exact Base.sum_map_ite_eq_sum_filter (fun x => epoch x ≤ high) amount xs
  rw [sums charges (·.epoch) (·.amount),
    sums calls (fun c => c.call.epoch.toNat) (fun c => c.call.amount.toNat)] at bound
  exact bound

/-- The entries of the calls hold the amounts of the calls with no index. -/
private theorem partials_entries_sum (calls : List (IndexedDepartureCall preset config)) :
    ((calls.filterMap (·.entry)).map (·.amount.toNat)).sum =
      ((calls.filter (·.index.isNone)).map (·.call.amount.toNat)).sum := by
  induction calls with
  | nil => rfl
  | cons called rest ih =>
    cases entry : called.entry with
    | none =>
      have indexed : called.index.isNone = false := by
        cases index : called.index with
        | none => simpa [entry] using called.tagged.mp index
        | some _ => rfl
      simp [entry, indexed, ih]
    | some pending =>
      have unindexed : called.index = none := called.tagged.mpr (by simp [entry])
      simp [entry, unindexed, ih,
        (called.pushed pending entry).1]

/-- The departure calls in the window fit the queue budget with exit churn at most `exitCap`. -/
private theorem exit_calls_le_window_electra_cap {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork)
    (early : y.fork < .glamsterdam) (high cap exitCap : Nat)
    (exitSteps : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ExitRateBelow config exitCap u.state)
    (rates : ∀ site ∈ tail.consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap) :
    ∃ calls : List (IndexedDepartureCall preset config),
      (∀ charge ∈ tail.departureCharges, ∃ called ∈ calls,
        called.index = some charge.index ∧ called.call.epoch.toNat = charge.epoch ∧
          called.call.amount.toNat = charge.amount) ∧
      (∀ targetElectra : .pectra ≤ y.fork,
        tail.partialsRemoved.length = tail.partialsTaken ∧
        tail.partialsRemoved ++ (y.state.pendingPartialWithdrawals targetElectra).data.toList =
          (x.state.pendingPartialWithdrawals electra).data.toList ++
            calls.filterMap (·.entry)) ∧
      (tail.partialsRemoved.map (·.amount.toNat)).sum ≤
        ((x.state.pendingPartialWithdrawals electra).data.toList.map (·.amount.toNat)).sum +
          ((calls.filter (·.index.isNone)).map (·.call.amount.toNat)).sum ∧
      ((calls.filter fun c => c.call.epoch.toNat ≤ high + 1).map
          fun c => c.call.amount.toNat).sum ≤
        (if (x.state.earliestExitEpoch electra).toNat ≤ high + 1 then
          (x.state.exitBalanceToConsume electra).toNat else 0) +
        (if (x.state.earliestConsolidationEpoch electra).toNat ≤ high + 1 then
          (x.state.consolidationBalanceToConsume electra).toNat else 0) +
        (high + 2 - max (getCurrentEpoch x.state).toNat
          (x.state.earliestExitEpoch electra).toNat) *
          exitCap +
        (high + 2 - max (getCurrentEpoch x.state).toNat
          (x.state.earliestConsolidationEpoch electra).toNat) * cap := by
  have targetElectra := Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)
  obtain ⟨exits, consolidations, firsts, matched, exitTrace, consolidationTrace,
    exitRates, consolidationRates, -, entries, bound, queue⟩ :=
    run_indexedTrace_sites_cap tail electra early targetElectra cap exitCap exitSteps rates
  have unqueued : consolidations.filterMap (·.entry) = [] :=
    List.filterMap_eq_nil_iff.mpr entries
  refine ⟨exits ++ consolidations, matched, fun _ => ?_, ?_, ?_⟩
  · rw [List.filterMap_append, unqueued, List.append_nil]
    exact ⟨bound, queue⟩
  · have sums := congrArg (fun l => (l.map (·.amount.toNat)).sum) queue
    simp only [List.map_append, List.sum_append] at sums
    rw [← partials_entries_sum, List.filterMap_append, unqueued, List.append_nil]
    omega
  have queueBound {calls : List (IndexedDepartureCall preset config)} {first last : Epoch}
      {available left : Gwei}
      (trace : DepartureQueueTrace first available (calls.map (·.call)) last left) (cap : Nat)
      (rates : ∀ called ∈ calls, called.call.rate.toNat ≤ cap)
      (firsts : DepartureCallsFrom
        ((getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) calls) :
      ((calls.filter fun called => called.call.epoch.toNat ≤ high + 1).map
        fun called => called.call.amount.toNat).sum ≤
          (if first.toNat ≤ high + 1 then available.toNat else 0) +
            (high + 2 - max (getCurrentEpoch x.state).toNat first.toNat) * cap := by
    have budget := trace.window_le_from (getCurrentEpoch x.state).toNat (high + 1) cap
      (by
        intro call member
        obtain ⟨called, present, rfl⟩ := List.mem_map.mp member
        exact rates called present)
      (by
        intro call member
        obtain ⟨called, present, rfl⟩ := List.mem_map.mp member
        have first := firsts called present
        omega)
    simpa only [List.filter_map, List.map_map, Function.comp_def,
      Nat.add_assoc, Nat.reduceAdd] using budget
  have exitBound := queueBound exitTrace exitCap exitRates
    (fun called member => firsts called (List.mem_append_left _ member))
  have consolidationBound := queueBound consolidationTrace cap consolidationRates
    (fun called member => firsts called (List.mem_append_right _ member))
  simp only [List.filter_append, List.map_append, List.sum_append]
  omega

/-- The exit-queue calls of a run from Electra, and their spending in a window, before Gloas. -/
private theorem exit_calls_le_window_electra {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork)
    (early : y.fork < .glamsterdam) (high cap : Nat)
    (rates : ∀ site ∈ tail.consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap) :
    -- The calls carry the registry index of each departure, or no index for a partial withdrawal.
    --
    -- A call with no index carries the entry it queues for its amount.
    --
    -- That entry is due from the epoch of the call plus the delay.
    ∃ calls : List (IndexedDepartureCall preset config),
      -- Each departure charge is a call with its index, its exit epoch and its amount.
      (∀ charge ∈ tail.departureCharges, ∃ called ∈ calls,
        called.index = some charge.index ∧ called.call.epoch.toNat = charge.epoch ∧
          called.call.amount.toNat = charge.amount) ∧
      -- The blocks of the run read entries from the front of the queue of partial withdrawals.
      --
      -- Those entries, then the queue at `y`, are the queue at `x`, then the entries of the calls.
      (∀ targetElectra : .pectra ≤ y.fork,
        tail.partialsRemoved.length = tail.partialsTaken ∧
        tail.partialsRemoved ++ (y.state.pendingPartialWithdrawals targetElectra).data.toList =
          (x.state.pendingPartialWithdrawals electra).data.toList ++
            calls.filterMap (·.entry)) ∧
      -- So each entry read is pending at `x`, or is the entry of its own call with no index.
      --
      -- That call has the amount of the entry.
      (tail.partialsRemoved.map (·.amount.toNat)).sum ≤
        ((x.state.pendingPartialWithdrawals electra).data.toList.map (·.amount.toNat)).sum +
          ((calls.filter (·.index.isNone)).map (·.call.amount.toNat)).sum ∧
      -- Calls with an epoch at most `high + 1` spend at most the carry and the churn of the queues.
      --
      -- That bound counts departures and partial withdrawals together.
      ((calls.filter fun c => c.call.epoch.toNat ≤ high + 1).map
          fun c => c.call.amount.toNat).sum ≤
        (if (x.state.earliestExitEpoch electra).toNat ≤ high + 1 then
          (x.state.exitBalanceToConsume electra).toNat else 0) +
        (if (x.state.earliestConsolidationEpoch electra).toNat ≤ high + 1 then
          (x.state.consolidationBalanceToConsume electra).toNat else 0) +
        -- The churn of each queue counts each epoch from where that queue opens.
        (high + 2 - max (getCurrentEpoch x.state).toNat
          (x.state.earliestExitEpoch electra).toNat) *
          config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat +
        (high + 2 - max (getCurrentEpoch x.state).toNat
          (x.state.earliestConsolidationEpoch electra).toNat) * cap :=
  exit_calls_le_window_electra_cap tail electra early high cap _
    (fun {u _} _ contained =>
      let ⟨_, _, _, uEarly, _⟩ := Apriori.Internal.Run.contains_step_facts contained early
      ExitRateBelow.of_max uEarly u.state) rates

/-- Post-Electra departures spend only carry-in capacity and eligible epochs in the window.

The exit churn limit at the input of each step of the run is at most `exitCap`.

The exit queue then adds at most `exitCap` for each epoch of the window. -/
theorem departure_charges_le_window_electra_cap {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork)
    (early : y.fork < .glamsterdam) (high cap exitCap : Nat)
    (exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimit config u.state = .ok rate → rate.toNat ≤ exitCap)
    (rates : ∀ site ∈ tail.consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap) :
    ((tail.departureCharges.filter fun c => c.epoch ≤ high + 1).map (·.amount)).sum ≤
      (if (x.state.earliestExitEpoch electra).toNat ≤ high + 1 then
        (x.state.exitBalanceToConsume electra).toNat else 0) +
      (if (x.state.earliestConsolidationEpoch electra).toNat ≤ high + 1 then
        (x.state.consolidationBalanceToConsume electra).toNat else 0) +
      (high + 2 - max (getCurrentEpoch x.state).toNat (x.state.earliestExitEpoch electra).toNat) *
        exitCap +
      (high + 2 - max (getCurrentEpoch x.state).toNat
        (x.state.earliestConsolidationEpoch electra).toNat) * cap := by
  obtain ⟨calls, matched, -, -, bound⟩ :=
    exit_calls_le_window_electra_cap tail electra early high cap exitCap exitRates rates
  exact (departureCharges_le_calls (departureCharges_run_indices tail) matched (high + 1)).trans
    bound

/-- Post-Electra departures spend only carry-in capacity and eligible epochs in the window. -/
private theorem departure_charges_le_window_electra {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork)
    (early : y.fork < .glamsterdam) (high cap : Nat)
    (rates : ∀ site ∈ tail.consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap) :
    ((tail.departureCharges.filter fun c => c.epoch ≤ high + 1).map (·.amount)).sum ≤
      (if (x.state.earliestExitEpoch electra).toNat ≤ high + 1 then
        (x.state.exitBalanceToConsume electra).toNat else 0) +
      (if (x.state.earliestConsolidationEpoch electra).toNat ≤ high + 1 then
        (x.state.consolidationBalanceToConsume electra).toNat else 0) +
      (high + 2 - max (getCurrentEpoch x.state).toNat (x.state.earliestExitEpoch electra).toNat) *
        config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat +
      (high + 2 - max (getCurrentEpoch x.state).toNat
        (x.state.earliestConsolidationEpoch electra).toNat) * cap :=
  departure_charges_le_window_electra_cap tail electra early high cap _
    (fun {_ _} _ contained _ computed =>
      let ⟨_, _, _, uEarly, _⟩ := Apriori.Internal.Run.contains_step_facts contained early
      exitChurnLimit_le_cap uEarly computed) rates

/-- Before Gloas, a step charges each departure at an exit epoch no earlier than its input epoch.

Before Electra the exit is placed from the current epoch on.

From Electra each charge is a queue call, which starts no earlier than the current epoch. -/
theorem departureCharges_epoch_ge {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (early : y.fork < .glamsterdam)
    (charge : DepartureCharge) (member : charge ∈ step.departureCharges) :
    (getCurrentEpoch x.state).toNat ≤ charge.epoch := by
  by_cases electra : .pectra ≤ x.fork
  · -- Every rate fits 64 bits, so that cap serves for the consolidation calls.
    obtain ⟨_, _, firsts, covered, -⟩ := step_indexedTrace_sites step electra early
      (Nat.le_trans electra step.chainStep.fork_le) (2 ^ 64)
      (fun _ _ _ rate _ => (UInt64.toNat_lt rate).le)
    obtain ⟨called, present, -, epoch, -⟩ := covered.step_charges step charge member
    have placed := called.call.epoch_ge.2
    have first := firsts called present
    omega
  · exact departureCharges_epoch_ge_beforeElectra step (Nat.lt_of_not_ge electra)
      early charge member

private structure InitializedDepartureQueues (s : ForkedBeaconState preset)
    (electra : .pectra ≤ s.fork) : Prop where
  exitLater : (getCurrentEpoch s.state).toNat < (s.state.earliestExitEpoch electra).toNat
  exitCap : (s.state.exitBalanceToConsume electra).toNat ≤
    config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat
  consolidationFirst : computeActivationExitEpoch preset (getCurrentEpoch s.state) =
    .ok (s.state.earliestConsolidationEpoch electra)
  consolidationRate : getConsolidationChurnLimit config s.state =
    .ok (s.state.consolidationBalanceToConsume electra)

private theorem initialized_electra {s : BeaconState preset .dencun}
    {t : BeaconState preset .pectra} (ok : upgradeToElectra config s = .ok t) :
    InitializedDepartureQueues (config := config) ⟨.pectra, t⟩
      (show Fork.pectra ≤ .pectra from Nat.le_refl _) := by
  obtain ⟨epoch, _, exitRate, consolidationRate⟩ := electra_crossing_queues ok
  obtain ⟨first, exitEpoch, exitCapacity, consolidationCapacity, firstOk, _, fields⟩ :=
    electra_departure_initialization ok
  have firstField := congrArg (fun q => q.2.2.1) fields
  change t.earliestConsolidationEpoch (by decide) = first at firstField
  refine ⟨?_, exitChurnLimit_le_cap (by decide) exitRate, ?_, consolidationRate⟩
  · rw [epoch]
    exact (electra_departure_epochs ok).1
  · rw [epoch, firstField]
    exact firstOk

private theorem initialized_upgrades {s t : ForkedBeaconState preset}
    (electra : .pectra ≤ s.fork) (early : t.fork < .glamsterdam)
    (ok : processUpgrades config checks s = .ok t) (targetElectra : .pectra ≤ t.fork)
    (initial : InitializedDepartureQueues (config := config) s electra) :
    InitializedDepartureQueues (config := config) t targetElectra := by
  obtain ⟨fields, data, _, _⟩ := upgrades_departureQueues electra early ok targetElectra
  have epoch : getCurrentEpoch t.state = getCurrentEpoch s.state := by
    simp only [getCurrentEpoch, processUpgrades_slot ok]
  have sourceEarly := Nat.lt_of_le_of_lt (processUpgrades_fork_le ok) early
  have total := total_active_congr (ActiveKept.of_validators data _) epoch
    (by intro i _; simp only [effectiveAt, data])
  have notGloas : ¬ .glamsterdam ≤ t.fork := Nat.not_le_of_lt early
  have sourceNotGloas : ¬ .glamsterdam ≤ s.fork := Nat.not_le_of_lt sourceEarly
  have consolidation : getConsolidationChurnLimit config t.state =
      getConsolidationChurnLimit config s.state := by
    simp only [getConsolidationChurnLimit, notGloas,
      sourceNotGloas, ↓reduceIte, getActivationExitChurnLimit,
      getBalanceChurnLimit, total]
  have exitEpoch := congrArg Prod.fst fields
  have exitBalance := congrArg (fun q => q.2.1) fields
  have consolidationEpoch := congrArg (fun q => q.2.2.1) fields
  have consolidationBalance := congrArg (fun q => q.2.2.2.1) fields
  change t.state.earliestExitEpoch targetElectra = s.state.earliestExitEpoch electra at exitEpoch
  change t.state.exitBalanceToConsume targetElectra = s.state.exitBalanceToConsume electra
    at exitBalance
  change t.state.earliestConsolidationEpoch targetElectra =
    s.state.earliestConsolidationEpoch electra at consolidationEpoch
  change t.state.consolidationBalanceToConsume targetElectra =
    s.state.consolidationBalanceToConsume electra at consolidationBalance
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [epoch, exitEpoch] using initial.exitLater
  · simpa only [exitBalance] using initial.exitCap
  · simpa only [epoch, consolidationEpoch] using initial.consolidationFirst
  · simpa only [consolidationBalance] using consolidation.trans initial.consolidationRate

private theorem crossing_upgrades_initialized {s t : ForkedBeaconState preset}
    (before : s.fork < .pectra) (electra : .pectra ≤ t.fork)
    (early : t.fork < .glamsterdam) (ok : processUpgrades config checks s = .ok t) :
    InitializedDepartureQueues (config := config) t electra := by
  fun_induction processUpgrades config checks s generalizing t with
  | case1 s due ih =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    by_cases stillBefore : next.val.fork < .pectra
    · exact ih next stillBefore electra early rest
    · have nextElectra := Nat.le_of_not_lt stillBefore
      have initial : InitializedDepartureQueues (config := config) next.val nextElectra := by
        obtain ⟨fork, state⟩ := s
        cases fork
        all_goals try (solve | simp (config := { decide := true }) at before)
        all_goals
          simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
            throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at nextOk
        · obtain ⟨_, _, rfl⟩ := nextOk
          simp (config := { decide := true }) at nextElectra
        · subst nextOk; simp (config := { decide := true }) at nextElectra
        · subst nextOk; simp (config := { decide := true }) at nextElectra
        · subst nextOk; simp (config := { decide := true }) at nextElectra
        · obtain ⟨_, upgraded, rfl⟩ := nextOk
          exact initialized_electra upgraded
      exact initialized_upgrades nextElectra early rest electra initial
  | case2 s notDue => cases ok; exact False.elim (Nat.not_lt_of_ge electra before)

private theorem crossing_initialized {s t : ForkedBeaconState preset}
    (step : Step config checks s t) (before : s.fork < .pectra)
    (electra : .pectra ≤ t.fork) (early : t.fork < .glamsterdam) :
    InitializedDepartureQueues (config := config) t electra := by
  cases step with
  | block engine signed due ok => exact False.elim (Nat.not_lt_of_ge electra before)
  | slot ok =>
    obtain ⟨advanced, _, upgraded⟩ := bind_ok_iff.mp ok
    exact crossing_upgrades_initialized (s := ⟨s.fork, advanced⟩) before electra early upgraded

private theorem initialized_charges_le_window {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork)
    (early : y.fork < .glamsterdam) (high cap : Nat)
    (initial : InitializedDepartureQueues (config := config) x electra)
    (rates : ∀ site ∈ tail.consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap) :
    ((tail.departureCharges.filter fun c => c.epoch ≤ high).map (·.amount)).sum ≤
      (high + 1 - (getCurrentEpoch x.state).toNat) *
        (config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat + cap) := by
  have targetElectra := Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)
  obtain ⟨exits, consolidations, _, matched, exitTrace, consolidationTrace,
    exitRates, consolidationRates, sites, -⟩ :=
    run_indexedTrace_sites tail electra early targetElectra cap rates
  have charges := departureCharges_le_calls (departureCharges_run_indices tail) matched high
  have exitBound := exitTrace.window_le_initialized (getCurrentEpoch x.state).toNat high
    config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat initial.exitLater
    (by
      intro call member
      obtain ⟨called, present, rfl⟩ := List.mem_map.mp member
      exact exitRates called present)
    (by intro _ _; exact Or.inl initial.exitCap)
  have first := (computeActivationExitEpoch_ok_iff.mp initial.consolidationFirst).2
  have consolidationLater : (getCurrentEpoch x.state).toNat <
      (x.state.earliestConsolidationEpoch electra).toNat := by omega
  have startup : ∀ call ∈ consolidations.map (·.call),
      (x.state.consolidationBalanceToConsume electra).toNat ≤ cap ∨
        x.state.earliestConsolidationEpoch electra < call.first := by
    intro call member
    obtain ⟨called, present, rfl⟩ := List.mem_map.mp member
    obtain ⟨site, listed, firstOk, rateOk⟩ := sites called present
    obtain ⟨_, siteEarly, ordered, total⟩ := consolidationSite_epoch_total tail electra early
      site listed
    by_cases same : getCurrentEpoch site.state = getCurrentEpoch x.state
    · have sameTotal := total same
      have sourceEarly := Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early
      have notGloas : ¬ .glamsterdam ≤ site.fork := Nat.not_le_of_lt siteEarly
      have sourceNotGloas : ¬ .glamsterdam ≤ x.fork := Nat.not_le_of_lt sourceEarly
      have sameRate : getConsolidationChurnLimit config site.state =
          getConsolidationChurnLimit config x.state := by
        simp only [getConsolidationChurnLimit, notGloas, sourceNotGloas, ↓reduceIte,
          getActivationExitChurnLimit, getBalanceChurnLimit, sameTotal]
      have equal := Except.ok.inj (rateOk.symm.trans
        (sameRate.trans initial.consolidationRate))
      exact Or.inl (equal ▸ consolidationRates called present)
    · have later := (computeActivationExitEpoch_ok_iff.mp firstOk).2
      have epochNe : (getCurrentEpoch site.state).toNat ≠ (getCurrentEpoch x.state).toNat :=
        fun equal => same (UInt64.toNat_inj.mp equal)
      have ordered := UInt64.le_iff_toNat_le.mp ordered
      right
      rw [UInt64.lt_iff_toNat_lt]
      omega
  have consolidationBound := consolidationTrace.window_le_initialized
    (getCurrentEpoch x.state).toNat high cap consolidationLater
    (by
      intro call member
      obtain ⟨called, present, rfl⟩ := List.mem_map.mp member
      exact consolidationRates called present) startup
  simp only [List.filter_map, List.map_map, Function.comp_def] at exitBound consolidationBound
  simp only [List.filter_append, List.map_append, List.sum_append] at charges
  rw [Nat.mul_add]
  omega

private theorem upgrades_electra_epoch {s t : ForkedBeaconState preset}
    (ok : processUpgrades config checks s = .ok t)
    (initial : .pectra ≤ s.fork → config.ELECTRA_FORK_EPOCH.toNat ≤
      (getCurrentEpoch s.state).toNat) :
    .pectra ≤ t.fork → config.ELECTRA_FORK_EPOCH.toNat ≤
      (getCurrentEpoch t.state).toNat := by
  fun_induction processUpgrades config checks s generalizing t with
  | case1 s due ih =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    apply ih next rest
    intro electra
    have slot := (upgradeFrame_upgradeNext nextOk).slot
    have epoch : getCurrentEpoch next.val.state = getCurrentEpoch s.state := by
      simp only [getCurrentEpoch, slot]
    rw [epoch]
    by_cases old : .pectra ≤ s.fork
    · exact initial old
    · obtain ⟨fork, state⟩ := s
      cases fork <;> simp only at old
      all_goals try (exact False.elim (old (by decide)))
      all_goals simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
        throw] at nextOk
      all_goals try contradiction
      all_goals (obtain ⟨_, _, rfl⟩ := nextOk)
      all_goals try (exact False.elim (of_decide_eq_false rfl electra))
      simp only [upgradeDue, Config.nextFork, Option.any_some, Bool.and_eq_true,
        beq_iff_eq] at due
      have scheduled : getCurrentEpoch state = config.ELECTRA_FORK_EPOCH := by
        exact due.2
      rw [scheduled]
  | case2 s notDue => cases ok; exact initial

/-- The queues carry bounded capacity at the end `y` of a run from a state `x` after genesis.

The exit capacity at `y` is at most the largest per-epoch exit churn.

The consolidation capacity at `y` is at most the larger of its capacity at `x` and `cap`.

Here `cap` bounds the consolidation churn at each site of the run from `x`. -/
theorem queueCarry_le_of_run {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork)
    (early : y.fork < .glamsterdam) (targetElectra : .pectra ≤ y.fork) (cap : Nat)
    (rates : ∀ site ∈ tail.consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap) :
    (y.state.exitBalanceToConsume targetElectra).toNat ≤
        config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat ∧
      (y.state.consolidationBalanceToConsume targetElectra).toNat ≤
        max (x.state.consolidationBalanceToConsume electra).toNat cap := by
  constructor
  · have gBefore : g.fork < .pectra := by
      refine Nat.lt_of_not_ge fun late => ?_
      exact absurd (Nat.lt_of_le_of_lt late genesis.before) (by decide)
    obtain ⟨u, v, head, step, rest, uBefore, vElectra, -⟩ :=
      split_electra_crossing (shared.append tail) gBefore targetElectra
    have vEarly : v.fork < .glamsterdam :=
      Nat.lt_of_le_of_lt (fork_le_of_chainSteps rest.chainSteps) early
    have initial := crossing_initialized (config := config) step uBefore vElectra vEarly
    obtain ⟨exits, -, -, -, exitTrace, -, exitRates, -⟩ :=
      run_indexedTrace_sites rest vElectra early targetElectra (2 ^ 64)
        (fun _ _ _ rate _ => (UInt64.toNat_lt rate).le)
    have bound := exitTrace.left_le config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat
      (fun call member => by
        obtain ⟨called, present, rfl⟩ := List.mem_map.mp member
        exact exitRates called present)
    have start := initial.exitCap
    omega
  · obtain ⟨-, consolidations, -, -, -, consolidationTrace, -, consolidationRates, -⟩ :=
      run_indexedTrace_sites tail electra early targetElectra cap rates
    exact consolidationTrace.left_le cap
      (fun call member => by
        obtain ⟨called, present, rfl⟩ := List.mem_map.mp member
        exact consolidationRates called present)

/-- A state of a run from genesis that is at Electra is at or after its fork epoch. -/
theorem reachable_electra_epoch {g y : ForkedBeaconState preset}
    (run : Run config checks g y) (genesis : Genesis (config := config) (checks := checks) g) :
    .pectra ≤ y.fork → config.ELECTRA_FORK_EPOCH.toNat ≤
      (getCurrentEpoch y.state).toNat := by
  induction run with
  | nil =>
    intro electra
    exact absurd (Nat.lt_of_le_of_lt electra genesis.before) (by decide)
  | @snoc middle last pre step ih =>
    cases step with
    | slot ok =>
      obtain ⟨advanced, advanceOk, upgrades⟩ := bind_ok_iff.mp ok
      apply upgrades_electra_epoch upgrades
      intro electra
      have previous := ih electra
      have moved := advanceSlot_slot advanceOk
      have epochs : (getCurrentEpoch middle.state).toNat ≤
          (getCurrentEpoch advanced).toNat := by
        simp only [getCurrentEpoch_toNat]
        exact Nat.div_le_div_right (by omega)
      exact previous.trans epochs
    | block engine signed due ok =>
      intro electra
      have previous := ih electra
      have slot := (frame_processBlock (applySignedBlock_ok ok).2.1).slot
      simpa only [getCurrentEpoch, slot] using previous

/-- A run that crosses into Electra charges the count churn before the crossing.

After it, the run charges the Electra caps from the first Electra state `v` on. -/
private theorem crossing_charges_split {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset)
    (early : y.fork < .glamsterdam) (high countBound cap : Nat)
    (counted : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.fork < .pectra → activeCount u.state ≤ countBound)
    (rates : ∀ site ∈ tail.consolidationSites, .pectra ≤ site.fork → ∀ (rate : Gwei),
      getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap)
    (before : x.fork < .pectra) (targetElectra : .pectra ≤ y.fork) :
    ∃ v : ForkedBeaconState preset, Nonempty (Run config checks g v) ∧ .pectra ≤ v.fork ∧
      (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch v.state).toNat ∧
      ((tail.departureCharges.filter fun c => c.epoch ≤ high + 1).map (·.amount)).sum ≤
        (high + 2 - (getCurrentEpoch x.state).toNat) *
          (max 1 (cohortCap config countBound) * preset.MAX_EFFECTIVE_BALANCE.toNat) +
        (high + 2 - (getCurrentEpoch v.state).toNat) *
          (config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat + cap) := by
  obtain ⟨u, v, pre, crossing, post, uBefore, vElectra, same⟩ :=
    split_electra_crossing tail before targetElectra
  subst tail
  have vEarly := Nat.lt_of_le_of_lt (fork_le_of_chainSteps post.chainSteps) early
  have legacy := crossing_charges_le_window shared pre crossing genesis caps uBefore
    vEarly (high + 1) countBound
    fun later member => counted later ((Run.contains_append _ _ _).mpr (.inl member))
  have balance := initialized_charges_le_window post vElectra early (high + 1)
    cap (crossing_initialized crossing uBefore vElectra vEarly)
    (by
      intro site member h rate computed
      apply rates site _ h rate computed
      rw [Run.consolidationSites_append]
      exact List.mem_append_right _ member)
  have ordered := UInt64.le_iff_toNat_le.mp
    (currentEpoch_le_of_chainSteps (pre.snoc crossing).chainSteps)
  refine ⟨v, ⟨shared.append (pre.snoc crossing)⟩, vElectra, ordered, ?_⟩
  rw [Run.departureCharges_append, List.filter_append, List.map_append, List.sum_append]
  simp only [Nat.add_assoc, Nat.reduceAdd] at legacy balance
  exact Nat.add_le_add legacy balance

/-- The first epoch whose exit churn is open at `x`: the earliest exit epoch from Electra.

Before Electra it is the current epoch. -/
def exitQueueStart (x : ForkedBeaconState preset) : Nat :=
  if electra : .pectra ≤ x.fork then (x.state.earliestExitEpoch electra).toNat
  else (getCurrentEpoch x.state).toNat

/-- The first epoch whose consolidation churn is open at `x`, from Electra.

Before Electra it is the current epoch. -/
def consolidationQueueStart (x : ForkedBeaconState preset) : Nat :=
  if electra : .pectra ≤ x.fork then (x.state.earliestConsolidationEpoch electra).toNat
  else (getCurrentEpoch x.state).toNat

/-- Before Gloas, the departure charges of a run fit the queues from where each one opens at `x`.

The bound covers the charges whose exit epoch is at most `high + 1`. -/
theorem departure_charges_le_window_from {g x y : ForkedBeaconState preset}
    -- The run starts at a state `x` reached from genesis and ends at a state `y` before Gloas.
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset caps are assumed in order, as in the bound on a window from the current epoch.
    (caps : CapOrder preset)
    (early : y.fork < .glamsterdam) (high countBound consolidationCap : Nat)
    -- `countBound` bounds the active validators where each step of the run starts before Electra.
    (counted : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.fork < .pectra → activeCount u.state ≤ countBound)
    -- From Electra, the consolidation churn where each step starts is at most `consolidationCap`.
    (rates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → .pectra ≤ u.fork → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ consolidationCap) :
    ((tail.departureCharges.filter fun c => c.epoch ≤ high + 1).map (·.amount)).sum ≤
      -- The first summand is the unspent capacity of the two queues at `x`, their carry.
      (if electra : .pectra ≤ x.fork then
        (if (x.state.earliestExitEpoch electra).toNat ≤ high + 1 then
          (x.state.exitBalanceToConsume electra).toNat else 0) +
        (if (x.state.earliestConsolidationEpoch electra).toNat ≤ high + 1 then
          (x.state.consolidationBalanceToConsume electra).toNat else 0)
       else 0) +
      -- Here `e` is the current epoch of `x`.
      --
      -- Before Electra at `x`, the exit queue adds `L * MAX_EFFECTIVE_BALANCE` per epoch.
      --
      -- It counts from the later of `e` and the start of the queue to `high + 1`.
      --
      -- Here `L` is the larger of 1 and the pre-Electra churn limit of `countBound` validators.
      (high + 2 - max (getCurrentEpoch x.state).toNat (exitQueueStart x)) *
        (if x.fork < .pectra then max 1 (cohortCap config countBound) *
          preset.MAX_EFFECTIVE_BALANCE.toNat else 0) +
      -- The Electra caps count only from the Electra fork epoch on.
      --
      -- Each counts to `high + 1` from the latest of `e`, its queue's start and the fork epoch.
      --
      -- The exit queue adds `MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT` per epoch.
      (high + 2 - max (getCurrentEpoch x.state).toNat
        (max (exitQueueStart x) config.ELECTRA_FORK_EPOCH.toNat)) *
          config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat +
      -- The consolidation queue adds `consolidationCap` per epoch.
      (high + 2 - max (getCurrentEpoch x.state).toNat
        (max (consolidationQueueStart x) config.ELECTRA_FORK_EPOCH.toNat)) *
          consolidationCap := by
  replace rates : ∀ site ∈ tail.consolidationSites, .pectra ≤ site.fork → ∀ (rate : Gwei),
      getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ consolidationCap := by
    intro site member electra rate computed
    obtain ⟨_, _, step, contained, forks, same⟩ := consolidationSite_rate tail early site member
    exact rates step contained (forks electra) rate (same rate computed)
  by_cases electra : .pectra ≤ x.fork
  · have bound := departure_charges_le_window_electra tail electra early high
      consolidationCap rates
    have notBefore : ¬ x.fork < .pectra := Nat.not_lt_of_ge electra
    -- A state from Electra is at or after the fork epoch, so the fork epoch moves no start.
    have late := reachable_electra_epoch shared genesis electra
    have later (start : Nat) : max (getCurrentEpoch x.state).toNat
        (max start config.ELECTRA_FORK_EPOCH.toNat) =
          max (getCurrentEpoch x.state).toNat start := by omega
    simp only [electra, ↓reduceDIte, notBefore, ↓reduceIte, Nat.mul_zero,
      Nat.add_zero, exitQueueStart, consolidationQueueStart, later]
    exact bound
  · have before : x.fork < .pectra := Nat.lt_of_not_ge electra
    simp only [electra, ↓reduceDIte, before, ↓reduceIte, Nat.zero_add, exitQueueStart,
      consolidationQueueStart, Nat.max_self]
    by_cases targetBefore : y.fork < .pectra
    · have bound := pre_electra_charges_le_window shared tail genesis caps targetBefore
        (high + 1) countBound counted
      exact bound.trans (Nat.le_add_right_of_le (Nat.le_add_right _ _))
    · -- The Electra caps count from the first Electra state, which is at the fork epoch or later.
      obtain ⟨v, ⟨reached⟩, vElectra, ordered, bound⟩ := crossing_charges_split shared tail
        genesis caps early high countBound consolidationCap counted rates before
        (Nat.le_of_not_lt targetBefore)
      have late := reachable_electra_epoch reached genesis vElectra
      have suffix : high + 2 - (getCurrentEpoch v.state).toNat ≤
          high + 2 - max (getCurrentEpoch x.state).toNat
            (max (getCurrentEpoch x.state).toNat config.ELECTRA_FORK_EPOCH.toNat) := by omega
      have exits := Nat.mul_le_mul_right
        config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat suffix
      have consolidations := Nat.mul_le_mul_right consolidationCap suffix
      rw [Nat.mul_add] at bound
      omega

/-- Before Gloas, the departure charges of a run fit the queue capacity of a window of epochs.

The bound covers the charges whose exit epoch is at most `high + 1`. -/
theorem departure_charges_le_window {g x y : ForkedBeaconState preset}
    -- The run starts at a state `x` reached from genesis and ends at a state `y` before Gloas.
    --
    -- A charge is a validator's effective balance, counted when its unset exit epoch is assigned.
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset caps are assumed in order.
    --
    -- `MAX_EFFECTIVE_BALANCE` is at most `MIN_ACTIVATION_BALANCE`.
    --
    -- `MIN_ACTIVATION_BALANCE` is at most `MAX_EFFECTIVE_BALANCE_ELECTRA`.
    (caps : CapOrder preset)
    (early : y.fork < .glamsterdam) (high registryBound consolidationCap : Nat)
    -- `registryBound` bounds the size of the registry at `y`.
    (registryBounded : y.state.validators.data.size ≤ registryBound)
    -- From Electra, the consolidation churn where each step starts is at most `consolidationCap`.
    --
    -- That bound on the churn is an assumption.
    (rates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → .pectra ≤ u.fork → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ consolidationCap) :
    ((tail.departureCharges.filter fun c => c.epoch ≤ high + 1).map (·.amount)).sum ≤
      -- The bound is the carry at `x` plus `H` times the per-epoch caps, where `H = high + 2 - e`.
      --
      -- From Electra at `x`, the carry is the unspent capacity of the two queues.
      --
      -- They are the exit queue and the consolidation queue.
      --
      -- A queue adds its capacity only when its earliest open epoch is at most `high + 1`.
      --
      -- Before Electra at `x`, the carry is zero.
      --
      -- The carry is unspent queue capacity, not departures that are already assigned.
      (if electra : .pectra ≤ x.fork then
        (if (x.state.earliestExitEpoch electra).toNat ≤ high + 1 then
          (x.state.exitBalanceToConsume electra).toNat else 0) +
        (if (x.state.earliestConsolidationEpoch electra).toNat ≤ high + 1 then
          (x.state.consolidationBalanceToConsume electra).toNat else 0)
       else 0) +
      -- Here `e` is the current epoch of `x`, so `H` counts the epochs from `e` to `high + 1`.
      --
      -- Both ends are counted.
      (high + 2 - (getCurrentEpoch x.state).toNat) *
        -- The caps are `MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT` and `consolidationCap`.
        --
        -- Before Electra at `x`, the caps also add `L * MAX_EFFECTIVE_BALANCE`.
        --
        -- `L` is the larger of 1 and the pre-Electra churn limit of `registryBound` validators.
        ((if x.fork < .pectra then max 1 (cohortCap config registryBound) *
          preset.MAX_EFFECTIVE_BALANCE.toNat else 0) +
         config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat + consolidationCap) := by
  -- The registry only grows, so each step starts with at most `registryBound` active validators.
  have counted : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.fork < .pectra → activeCount u.state ≤ registryBound := by
    intro u w step member _
    obtain ⟨_, post, _⟩ := tail.contains_split step member
    exact (activeCount_le_size u.state).trans
      ((registryGrows_of_chainSteps ((Run.nil.snoc step).append post).chainSteps).trans
        registryBounded)
  have bound := departure_charges_le_window_from shared tail genesis caps early high
    registryBound consolidationCap counted rates
  have horizon (start : Nat) : high + 2 - max (getCurrentEpoch x.state).toNat start ≤
      high + 2 - (getCurrentEpoch x.state).toNat :=
    Nat.sub_le_sub_left (Nat.le_max_left _ _) _
  have count := Nat.mul_le_mul_right (if x.fork < .pectra then
    max 1 (cohortCap config registryBound) * preset.MAX_EFFECTIVE_BALANCE.toNat else 0)
      (horizon (exitQueueStart x))
  have exits := Nat.mul_le_mul_right config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat
    (horizon (max (exitQueueStart x) config.ELECTRA_FORK_EPOCH.toNat))
  have consolidations := Nat.mul_le_mul_right consolidationCap
    (horizon (max (consolidationQueueStart x) config.ELECTRA_FORK_EPOCH.toNat))
  rw [Nat.mul_add (high + 2 - (getCurrentEpoch x.state).toNat) (_ + _), Nat.mul_add]
  omega

/-- A window that ends before the Electra fork epoch is charged only the count churn.

An Electra part of the run starts at the fork epoch, after the window, so it adds nothing. -/
theorem departure_charges_le_window_before_fork {g x y : ForkedBeaconState preset}
    -- The run starts at a state `x` before Electra, reached from genesis, and ends before Gloas.
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset)
    (early : y.fork < .glamsterdam) (high registryBound : Nat)
    (registryBounded : y.state.validators.data.size ≤ registryBound)
    (before : x.fork < .pectra) (preFork : high + 1 < config.ELECTRA_FORK_EPOCH.toNat) :
    ((tail.departureCharges.filter fun c => c.epoch ≤ high + 1).map (·.amount)).sum ≤
      -- The bound is `H` times the cap `L * MAX_EFFECTIVE_BALANCE`, where `H = high + 2 - e`.
      --
      -- Here `e` is the current epoch of `x`.
      --
      -- `L` is the larger of 1 and the pre-Electra churn limit of `registryBound` validators.
      (high + 2 - (getCurrentEpoch x.state).toNat) *
        (max 1 (cohortCap config registryBound) * preset.MAX_EFFECTIVE_BALANCE.toNat) := by
  have counted : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.fork < .pectra → activeCount u.state ≤ registryBound := by
    intro u w step member _
    obtain ⟨_, post, _⟩ := tail.contains_split step member
    exact (activeCount_le_size u.state).trans
      ((registryGrows_of_chainSteps ((Run.nil.snoc step).append post).chainSteps).trans
        registryBounded)
  -- The Electra terms start after the window, so any bound on the rates serves: each fits 64 bits.
  have bound := departure_charges_le_window_from shared tail genesis caps early high
    registryBound (2 ^ 64) counted (fun _ _ _ rate _ => (UInt64.toNat_lt rate).le)
  have electra : ¬ .pectra ≤ x.fork := Nat.not_le_of_lt before
  have empty (start : Nat) : high + 2 - max (getCurrentEpoch x.state).toNat
      (max start config.ELECTRA_FORK_EPOCH.toNat) = 0 := by omega
  simpa only [electra, ↓reduceDIte, before, ↓reduceIte, empty, exitQueueStart, Nat.max_self,
    Nat.zero_add, Nat.add_zero, Nat.zero_mul] using bound

section
variable {partialDebit : ValidatorIndex → BalanceEvent preset → Nat}

private theorem indexed_partial_amounts_le (entries : List PendingPartialWithdrawal)
    (indices : Finset Nat) (small : ∀ i ∈ indices, i < 2 ^ 64) :
    (∑ i ∈ indices, ((entries.filter (·.validatorIndex = UInt64.ofNat i)).map
      (·.amount.toNat)).sum) ≤ (entries.map (·.amount.toNat)).sum := by
  induction entries with
  | nil => simp
  | cons entry entries ih =>
    have point (i : Nat) :
        (((entry :: entries).filter (·.validatorIndex = UInt64.ofNat i)).map
          (·.amount.toNat)).sum =
        (if entry.validatorIndex = UInt64.ofNat i then entry.amount.toNat else 0) +
          ((entries.filter (·.validatorIndex = UInt64.ofNat i)).map (·.amount.toNat)).sum := by
      by_cases same : entry.validatorIndex = UInt64.ofNat i <;> simp [same]
    simp_rw [point]
    rw [Finset.sum_add_distrib, List.map_cons, List.sum_cons]
    apply Nat.add_le_add _ ih
    have singleton (i : Nat) (member : i ∈ indices) :
        entry.validatorIndex = UInt64.ofNat i ↔ i = entry.validatorIndex.toNat := by
      constructor
      · intro eq
        have converted := congrArg UInt64.toNat eq
        simpa only [UInt64.toNat_ofNat_of_lt' (small i member)] using converted.symm
      · intro eq
        subst i
        simp
    calc
      _ = ∑ i ∈ indices, if i = entry.validatorIndex.toNat then entry.amount.toNat else 0 := by
        apply Finset.sum_congr rfl
        intro i member
        simp only [singleton i member]
      _ ≤ entry.amount.toNat := by
        by_cases member : entry.validatorIndex.toNat ∈ indices <;> simp [member]
private theorem partial_withdrawals_total_le {fork : Fork} {state : BeaconState preset fork}
    {electra : .pectra ≤ fork} {start next : WithdrawalIndex} {partials : Array Withdrawal}
    {count : Nat} (early : fork < .glamsterdam)
    (computed : getPendingPartialWithdrawals state electra start #[] =
      .ok (partials, next, count)) :
    (∑ i ∈ Finset.range state.validators.data.size, withdrawnFrom partials (UInt64.ofNat i)) ≤
      (((state.pendingPartialWithdrawals electra).data.toList.take count).map
        (·.amount.toNat)).sum := by
  have point := (getPendingPartialWithdrawals_taken computed).2
  apply (Finset.sum_le_sum (fun i _ => point (UInt64.ofNat i))).trans
  apply indexed_partial_amounts_le
  intro i member
  have bound := state.validators.bound early
  have size := preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
  have inside := Finset.mem_range.mp member
  omega
private theorem partial_queue_telescope_due
    (removed remaining initial added : List PendingPartialWithdrawal)
    (cutoff : Nat) (queue : removed ++ remaining = initial ++ added)
    (due : ∀ entry ∈ removed, entry.withdrawableEpoch.toNat ≤ cutoff) :
    (removed.map (·.amount.toNat)).sum +
      ((remaining.filter (fun entry => entry.withdrawableEpoch.toNat ≤ cutoff)).map
            (·.amount.toNat)).sum ≤
      ((initial.filter (fun entry => entry.withdrawableEpoch.toNat ≤ cutoff)).map
            (·.amount.toNat)).sum +
        ((added.filter (fun entry => entry.withdrawableEpoch.toNat ≤ cutoff)).map
              (·.amount.toNat)).sum := by
  have retained : removed.filter (fun entry => entry.withdrawableEpoch.toNat ≤ cutoff) =
      removed := by
    apply List.filter_eq_self.mpr
    intro entry member
    exact decide_eq_true (due entry member)
  have totals := congrArg (fun entries : List PendingPartialWithdrawal =>
    ((entries.filter (fun entry => entry.withdrawableEpoch.toNat ≤ cutoff)).map
          (·.amount.toNat)).sum) queue
  simp only [List.filter_append, List.map_append, List.sum_append, retained] at totals
  omega
private theorem expected_partial_pass {fork : Fork} {state : BeaconState preset fork}
    {electra : .pectra ≤ fork} {expected : ExpectedWithdrawals}
    (early : fork < .glamsterdam)
    (computed : getExpectedWithdrawals state (Nat.le_trans (by decide) electra) = .ok expected) :
    ∃ partials next,
      getPendingPartialWithdrawals state electra
        (state.nextWithdrawalIndex (Nat.le_trans (by decide) electra)) #[] =
          .ok (partials, next, expected.processedPartialWithdrawalsCount.toNat) := by
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt early
  unfold getExpectedWithdrawals at computed
  simp only [notGloas, electra, ↓reduceDIte, pure, Except.pure, bind_ok_iff,
    Except.ok.injEq, liftCount_ok_iff] at computed
  obtain ⟨⟨builders, index1, count1⟩, first, ⟨partials, index2, count2⟩, partialsOk,
    ⟨buildersSweep, index3, count3⟩, third, ⟨sweep, index4, count4⟩, _, _, -, _, ⟨-, rfl⟩, _, -,
    _, -, rfl⟩ := computed
  cases first
  cases third
  exact ⟨partials, index2, partialsOk⟩
/-- A cost of balance events that only payload withdrawals pay.

The debits of all keys select every entry; the debit of one key selects its entries. -/
structure PartialCost (cost : BalanceEvent preset → Nat)
    (keep : PendingPartialWithdrawal → Bool) : Prop where
  -- Every event other than a withdrawals event costs nothing.
  quiet : ∀ e : BalanceEvent preset, e.source ≠ .withdrawals → cost e = 0
  -- A withdrawals event reads queued partial withdrawals.
  --
  -- It costs at most the amounts of those that `keep` selects.
  paid : ∀ {fork : Fork} {state finish : BeaconState preset fork} (electra : .pectra ≤ fork)
    {partials : Array Withdrawal} {next : WithdrawalIndex} {count : Nat} (credit debit : Nat),
    fork < .glamsterdam →
    getPendingPartialWithdrawals state electra
      (state.nextWithdrawalIndex (Nat.le_trans (by decide) electra)) #[] =
        .ok (partials, next, count) →
    cost ⟨.withdrawals, ⟨fork, state⟩, ⟨fork, finish⟩, credit, debit⟩ ≤
      ((((state.pendingPartialWithdrawals electra).data.toList.take count).filter keep).map
        (·.amount.toNat)).sum
  -- Every slot costs nothing.
  slot : ∀ {x y : ForkedBeaconState preset} (ok : advanceSlotAcross config checks x = .ok y),
    y.fork < .glamsterdam → ∀ {events : List (BalanceEvent preset)},
    (Step.slot ok).balanceEvents = .ok events → (events.map cost).sum = 0

variable {cost : BalanceEvent preset → Nat} {keep : PendingPartialWithdrawal → Bool}

private theorem partial_event_expected_le (charged : PartialCost (config := config)
      (checks := checks) cost keep) {fork : Fork} {state finish : BeaconState preset fork}
    {electra : .pectra ≤ fork} {expected : ExpectedWithdrawals} {credit debit : Nat}
    (early : fork < .glamsterdam)
    (computed : getExpectedWithdrawals state (Nat.le_trans (by decide) electra) = .ok expected) :
    cost ⟨.withdrawals, ⟨fork, state⟩, ⟨fork, finish⟩, credit, debit⟩ ≤
      ((((state.pendingPartialWithdrawals electra).data.toList.take
        expected.processedPartialWithdrawalsCount.toNat).filter keep).map (·.amount.toNat)).sum ∧
      ∀ entry ∈ (state.pendingPartialWithdrawals electra).data.toList.take
        expected.processedPartialWithdrawalsCount.toNat,
        entry.withdrawableEpoch ≤ getCurrentEpoch state := by
  obtain ⟨partials, next, partialsOk⟩ := expected_partial_pass early computed
  exact ⟨charged.paid electra credit debit early partialsOk,
    (getPendingPartialWithdrawals_taken partialsOk).1⟩
private theorem execution_partial_consumption (charged : PartialCost (config := config)
      (checks := checks) cost keep) {fork : Fork} {s t : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork} {credit debit : Nat}
    (electra : .pectra ≤ fork) (early : fork < .glamsterdam)
    (ok : processBlockExecution config checks engine s body bellatrix = .ok t) :
    ∃ expected, getExpectedWithdrawals s (Nat.le_trans (by decide) electra) = .ok expected ∧
      (s.pendingPartialWithdrawals electra).data.toList.take
          expected.processedPartialWithdrawalsCount.toNat ++
        (t.pendingPartialWithdrawals electra).data.toList =
          (s.pendingPartialWithdrawals electra).data.toList ∧
      cost ⟨.withdrawals, ⟨fork, s⟩, ⟨fork, t⟩, credit, debit⟩ ≤
        ((((s.pendingPartialWithdrawals electra).data.toList.take
          expected.processedPartialWithdrawalsCount.toNat).filter keep).map (·.amount.toNat)).sum ∧
      ∀ entry ∈ (s.pendingPartialWithdrawals electra).data.toList.take
        expected.processedPartialWithdrawalsCount.toNat,
        entry.withdrawableEpoch ≤ getCurrentEpoch s := by
  obtain ⟨expected, expectedOk, queues⟩ :=
    ((blockExecution_departureQueues electra ok).resolve_right
      fun ⟨g, _⟩ => Nat.not_le_of_lt early g).2
  have same := congrArg (fun q => q.2.2.2.2) queues
  change (t.pendingPartialWithdrawals electra).data =
    (s.pendingPartialWithdrawals electra).data.extract
      expected.processedPartialWithdrawalsCount.toNat
      (s.pendingPartialWithdrawals electra).data.size at same
  have reads := partial_event_expected_le charged (electra := electra)
    (finish := t) (credit := credit) (debit := debit)
    early expectedOk
  refine ⟨expected, expectedOk, ?_, reads⟩
  rw [same]
  simp only [Array.toList_extract, List.extract]
  rw [← Array.length_toList, ← List.length_drop, List.take_length]
  exact List.take_append_drop _ _
private theorem block_partial_removal {fork : Fork} {s headed finish : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    {due : upgradeDue config ⟨fork, s⟩ = false}
    {applied : applySignedBlock config checks engine s signed true = .ok finish}
    {expected : ExpectedWithdrawals}
    (electra : .pectra ≤ fork)
    (header : processBlockHeader s signed.message = .ok headed)
    (computed : getExpectedWithdrawals headed (Nat.le_trans (by decide) electra) =
      .ok expected) :
    (Step.block engine signed due applied).partialsRemoved =
      (headed.pendingPartialWithdrawals electra).data.toList.take
        expected.processedPartialWithdrawalsCount.toNat := by
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) electra
  have taken : blockPartialsTaken s signed.message =
      expected.processedPartialWithdrawalsCount.toNat := by
    simp [blockPartialsTaken, capella, header, computed, Except.toOption, bind, Except.bind]
  simp only [Step.partialsRemoved, electra, ↓reduceDIte, Step.partialsTaken, taken]
  obtain ⟨_, _, rfl⟩ := processBlockHeader_eq header
  rfl
private theorem block_execution_partial_bound (charged : PartialCost (config := config)
      (checks := checks) cost keep) {fork : Fork}
    {s headed executed finish : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    {due : upgradeDue config ⟨fork, s⟩ = false}
    {applied : applySignedBlock config checks engine s signed true = .ok finish}
    {credit debit : Nat} (electra : .pectra ≤ fork) (early : fork < .glamsterdam)
    (header : processBlockHeader s signed.message = .ok headed)
    (execution : processBlockExecution config checks engine headed signed.message.body
      (Nat.le_trans (by decide) electra) = .ok executed) :
    cost ⟨.withdrawals, ⟨fork, headed⟩, ⟨fork, executed⟩, credit, debit⟩ ≤
      ((((Step.block engine signed due applied).partialsRemoved).filter keep).map
        (·.amount.toNat)).sum ∧
    ∀ entry ∈ (Step.block engine signed due applied).partialsRemoved,
      entry.withdrawableEpoch ≤ getCurrentEpoch s := by
  obtain ⟨expected, expectedOk, _, bound, dueEntries⟩ :=
    execution_partial_consumption charged (credit := credit)
        (debit := debit) electra early execution
  rw [block_partial_removal electra header expectedOk]
  refine ⟨bound, ?_⟩
  intro entry member
  have dueEntry := dueEntries entry member
  obtain ⟨_, _, rfl⟩ := processBlockHeader_eq header
  exact dueEntry
private theorem block_partial_stages {fork : Fork} {s finish : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    (electra : .pectra ≤ fork) (early : fork < .glamsterdam)
    (applied : applySignedBlock config checks engine s signed true = .ok finish) :
    ∃ headed executed,
      processBlockHeader s signed.message = .ok headed ∧
      processBlockExecution config checks engine headed signed.message.body
        (Nat.le_trans (by decide) electra) = .ok executed := by
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) electra
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt early
  obtain ⟨_, _, started, _, _, _⟩ :=
    processBlock_operationsInput (applySignedBlock_ok applied).2.1
  obtain ⟨parented, headed, executed, revealed, paidOk, headedOk, executedOk, _, _⟩ := started
  simp only [notGloas, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at paidOk
  subst parented
  simp only [bellatrix, ↓reduceDIte] at executedOk
  exact ⟨headed, executed, headedOk, executedOk⟩
private theorem record_nonwithdrawal_filter {fork : Fork} {source : BalanceSource}
    {limits : BeaconState preset fork → Except TransitionError (Nat × Nat)}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    {pre post : BalanceReplay preset fork} (different : source ≠ .withdrawals)
    (ok : recordBalance source limits action pre = .ok post) :
    post.2.filter (fun e => e.source == .withdrawals) =
      pre.2.filter (fun e => e.source == .withdrawals) := by
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨⟨credit, debit⟩, _, after, _, rfl⟩ := ok
  simp [List.filter_append, different]
private theorem carry_withdrawal_filter {fork : Fork}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    {pre post : BalanceReplay preset fork} (ok : carryBalance action pre = .ok post) :
    post.2.filter (fun e => e.source == .withdrawals) =
      pre.2.filter (fun e => e.source == .withdrawals) := by
  simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨_, _, rfl⟩ := ok
  rfl
private theorem block_withdrawal_filter {fork : Fork} {s : BeaconState preset fork}
    (early : fork < .glamsterdam) (engine : ExecutionEngine preset fork)
    (block : BeaconBlock preset fork) (electra : .pectra ≤ fork)
    {post : BalanceReplay preset fork}
    (ok : blockBalanceReplay (config := config) (checks := checks)
      early engine s block = .ok post) :
    ∃ headed executed credit debit,
      processBlockHeader s block = .ok headed ∧
      processBlockExecution config checks engine headed block.body
        (Nat.le_trans (by decide) electra) = .ok executed ∧
      post.2.filter (fun e => e.source == .withdrawals) =
        [⟨.withdrawals, ⟨fork, headed⟩, ⟨fork, executed⟩, credit, debit⟩] := by
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) electra
  have preserve {pre post : BalanceReplay preset fork}
      {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
      (ok : carryBalance action pre = .ok post) :
      post.2.filter (fun e => e.source == .withdrawals) =
        pre.2.filter (fun e => e.source == .withdrawals) := carry_withdrawal_filter ok
  unfold blockBalanceReplay at ok
  obtain ⟨headed, headerOk, ok⟩ := bind_ok_iff.mp ok
  simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at headerOk
  obtain ⟨head, header, rfl⟩ := headerOk
  simp only [bellatrix, ↓reduceDIte] at ok
  obtain ⟨executed, executionOk, rest⟩ := bind_ok_iff.mp ok
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at executionOk
  obtain ⟨⟨credit, debit⟩, _, after, execution, rfl⟩ := executionOk
  simp only [bind_ok_iff] at rest
  obtain ⟨randao, randaoOk, voted, votedOk, expected, _, _, _,
    proposed, proposedOk, attested, attestedOk, rewarded, rewardedOk, deposited, depositOk,
    exited, exitOk, changed, changedOk, rest⟩ := rest
  have first := preserve randaoOk
  have second := (preserve votedOk).trans first
  have proposedKept := foldlM_ok_invariant
    (fun pre => pre.2.filter (fun e => e.source == .withdrawals) =
      [⟨.withdrawals, ⟨fork, head⟩, ⟨fork, after⟩, credit, debit⟩])
    (fun _ _ _ prior step => (record_nonwithdrawal_filter (by decide) step).trans prior)
    (by simpa using second) proposedOk
  have attestedKept := foldlM_ok_invariant _
    (fun _ _ _ prior step => (record_nonwithdrawal_filter (by decide) step).trans prior)
    proposedKept attestedOk
  have rewardedKept := foldlM_ok_invariant _
    (fun _ _ _ prior step => (record_nonwithdrawal_filter (by decide) step).trans prior)
    attestedKept rewardedOk
  have depositedKept := foldlM_ok_invariant _
    (fun _ _ _ prior step => (record_nonwithdrawal_filter (by decide) step).trans prior)
    rewardedKept depositOk
  have changedKept := (preserve changedOk).trans ((preserve exitOk).trans depositedKept)
  simp only [electra, ↓reduceDIte, bind_ok_iff] at rest
  obtain ⟨deposits, depositsOk, withdrawals, withdrawalsOk, requested, requestsOk, rest⟩ := rest
  have requestedKept := foldlM_ok_invariant _
    (fun _ _ _ prior step => (record_nonwithdrawal_filter (by decide) step).trans prior)
    ((preserve withdrawalsOk).trans ((preserve depositsOk).trans changedKept)) requestsOk
  refine ⟨head, after, credit, debit, header, execution, ?_⟩
  split at rest
  · exact (record_nonwithdrawal_filter (by decide) rest).trans requestedKept
  · cases rest; exact requestedKept
private theorem partial_sum_filter (charged : PartialCost (config := config) (checks := checks)
      cost keep) (events : List (BalanceEvent preset)) :
    (events.map cost).sum =
      ((events.filter (fun e => e.source == .withdrawals)).map cost).sum := by
  induction events with
  | nil => rfl
  | cons e events ih =>
    by_cases source : e.source = .withdrawals
    · simpa [source] using congrArg (fun total => cost e + total) ih
    · simpa [source, charged.quiet e source] using ih
private theorem block_partial_sum (charged : PartialCost (config := config) (checks := checks)
      cost keep) {fork : Fork} {s finish : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    {due : upgradeDue config ⟨fork, s⟩ = false}
    {applied : applySignedBlock config checks engine s signed true = .ok finish}
    (electra : .pectra ≤ fork) (early : fork < .glamsterdam)
    {events : List (BalanceEvent preset)}
    (replayed : (Step.block engine signed due applied).balanceEvents = .ok events) :
    (events.map cost).sum ≤
      ((((Step.block engine signed due applied).partialsRemoved).filter keep).map
        (·.amount.toNat)).sum ∧
    ∀ entry ∈ (Step.block engine signed due applied).partialsRemoved,
      entry.withdrawableEpoch ≤ getCurrentEpoch s := by
  obtain ⟨headed, executed, credit, debit, header, execution, filtered⟩ :=
    block_withdrawal_filter early engine signed.message electra
      (Step.balanceEvents_block early replayed)
  have bound :=
      block_execution_partial_bound charged (due := due)
      (applied := applied)
    (credit := credit) (debit := debit) electra early header execution
  rw [partial_sum_filter charged, filtered]
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    using bound
/-- Before Gloas, a computed consolidation churn limit reads a total active balance. -/
theorem consolidationChurnLimit_total {fork : Fork} {s : BeaconState preset fork}
    {rate : Gwei} (early : fork < .glamsterdam)
    (computed : getConsolidationChurnLimit config s = .ok rate) :
    ∃ total, getTotalActiveBalance s = .ok total := by
  simp only [getConsolidationChurnLimit,
    show ¬ .glamsterdam ≤ fork from Nat.not_le_of_lt early, ↓reduceIte,
    getBalanceChurnLimit, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨_, ⟨total, read, _⟩, _⟩ := computed
  exact ⟨total, read⟩
variable (slot_zero : ∀ {x y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks x = .ok y) (_early : y.fork < .glamsterdam)
    {events : List (BalanceEvent preset)},
    (Step.slot ok).balanceEvents = .ok events →
    (events.map fun e => ∑ i ∈ Finset.range e.before.state.validators.data.size,
      partialDebit (UInt64.ofNat i) e).sum = 0)

private theorem step_partial_sum (charged : PartialCost (config := config) (checks := checks)
      cost keep) {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (electra : .pectra ≤ x.fork)
    (early : y.fork < .glamsterdam) {events : List (BalanceEvent preset)}
    (replayed : step.balanceEvents = .ok events) :
    (events.map cost).sum ≤ ((step.partialsRemoved.filter keep).map (·.amount.toNat)).sum ∧
    ∀ entry ∈ step.partialsRemoved,
      entry.withdrawableEpoch ≤ getCurrentEpoch x.state := by
  cases step with
  | slot ok =>
    rw [charged.slot ok early replayed]
    exact ⟨Nat.zero_le _, by simp [Step.partialsRemoved, electra, Step.partialsTaken]⟩
  | block engine signed due applied =>
    exact block_partial_sum charged electra early replayed
private theorem run_partial_sum (charged : PartialCost (config := config) (checks := checks)
      cost keep) {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork)
    (early : y.fork < .glamsterdam) {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events) :
    (events.map cost).sum ≤ ((tail.partialsRemoved.filter keep).map (·.amount.toNat)).sum ∧
    ∀ entry ∈ tail.partialsRemoved,
      entry.withdrawableEpoch ≤ getCurrentEpoch y.state := by
  induction tail generalizing events with
  | nil =>
    cases replayed
    exact ⟨by simp [Run.partialsRemoved], by simp [Run.partialsRemoved]⟩
  | @snoc middle last pre step ih =>
    have middleElectra := Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps)
    have middleEarly := Nat.lt_of_le_of_lt step.chainStep.fork_le early
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    have first := ih middleEarly priorOk
    have later := step.chainStep.currentEpoch_le
    have lastDue : ∀ entry ∈ step.partialsRemoved,
        entry.withdrawableEpoch ≤ getCurrentEpoch last.state := by
      cases step with
      | slot ok => simp [Step.partialsRemoved, Step.partialsTaken]
      | block engine signed due applied =>
        obtain ⟨headed, executed, header, execution⟩ :=
          block_partial_stages middleElectra early applied
        have bound := block_execution_partial_bound charged (due := due) (applied := applied)
          (credit := 0) (debit := 0) middleElectra early header execution
        exact fun entry member => UInt64.le_trans (bound.2 entry member) later
    constructor
    · split at rest
      · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
        obtain ⟨added, addedOk, rfl⟩ := rest
        have one := (step_partial_sum charged step middleElectra early addedOk).1
        simp only [List.map_append, List.sum_append, Run.partialsRemoved, List.filter_append]
        omega
      · cases rest
        simp only [Run.partialsRemoved, List.map_append, List.sum_append, List.filter_append]
        omega
    · intro entry member
      rcases List.mem_append.mp member with old | new
      · exact UInt64.le_trans (first.2 entry old) later
      · exact lastDue entry new
/-- The cost of the events of a branch is at most its selected entries due by a cutoff.

The entries are those of the queue at its start and those appended along it.

The cutoff is at or after its end.

The removed entries, then the queue at the end, are the start queue, then the appended ones. -/
private theorem run_partial_queue_due_of
    (charged : PartialCost (config := config) (checks := checks) cost keep)
    {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork)
    (early : y.fork < .glamsterdam) {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events)
    (cutoff : Nat) (endpoint : (getCurrentEpoch y.state).toNat ≤ cutoff)
    (added : List PendingPartialWithdrawal)
    (queue : tail.partialsRemoved ++
        (y.state.pendingPartialWithdrawals
          (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps))).data.toList =
      (x.state.pendingPartialWithdrawals electra).data.toList ++ added) :
    (events.map cost).sum +
      ((((y.state.pendingPartialWithdrawals
        (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps))).data.toList.filter
          keep).filter (fun entry => entry.withdrawableEpoch.toNat ≤ cutoff)).map
            (·.amount.toNat)).sum ≤
      ((((x.state.pendingPartialWithdrawals electra).data.toList.filter keep).filter
        (fun entry => entry.withdrawableEpoch.toNat ≤ cutoff)).map (·.amount.toNat)).sum +
      (((added.filter keep).filter (fun entry => entry.withdrawableEpoch.toNat ≤ cutoff)).map
        (·.amount.toNat)).sum := by
  have replay := run_partial_sum charged tail electra early replayed
  have kept := congrArg (List.filter keep) queue
  simp only [List.filter_append] at kept
  exact (Nat.add_le_add_right replay.1 _).trans (partial_queue_telescope_due _ _ _ _ cutoff kept
    (fun entry member => (UInt64.le_iff_toNat_le.mp
      (replay.2 entry (List.mem_of_mem_filter member))).trans endpoint))
include slot_zero in
/-- The debits of all keys are a cost that selects every queued entry. -/
private theorem partialCost_all
    (partialDebit_eq : partialDebit = fun i event =>
  if event.source = .withdrawals then
    if electra : .pectra ≤ event.before.fork then
      match getPendingPartialWithdrawals event.before.state electra
          (event.before.state.nextWithdrawalIndex (Nat.le_trans (by decide) electra)) #[] with
      | .ok (partials, _, _) => withdrawnFrom partials i
      | .error _ => 0
    else 0
  else 0) :
    PartialCost (config := config) (checks := checks)
      (fun e => ∑ i ∈ Finset.range e.before.state.validators.data.size,
        partialDebit (UInt64.ofNat i) e) (fun _ => true) where
  quiet e source := by simp [partialDebit_eq, source]
  paid := by
    intro _ _ _ electra _ _ _ _ _ early computed
    simpa only [partialDebit_eq, electra, ↓reduceIte, ↓reduceDIte, computed, List.filter_true]
      using partial_withdrawals_total_le early computed
  slot ok early _ replayed := slot_zero ok early replayed
include slot_zero in
private theorem run_partial_queue_due
    (partialDebit_eq : partialDebit = fun i event =>
  if event.source = .withdrawals then
    if electra : .pectra ≤ event.before.fork then
      match getPendingPartialWithdrawals event.before.state electra
          (event.before.state.nextWithdrawalIndex (Nat.le_trans (by decide) electra)) #[] with
      | .ok (partials, _, _) => withdrawnFrom partials i
      | .error _ => 0
    else 0
  else 0) {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork)
    (early : y.fork < .glamsterdam) {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events)
    (cutoff : Nat) (endpoint : (getCurrentEpoch y.state).toNat ≤ cutoff)
    (added : List PendingPartialWithdrawal)
    (queue : tail.partialsRemoved ++
        (y.state.pendingPartialWithdrawals
          (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps))).data.toList =
      (x.state.pendingPartialWithdrawals electra).data.toList ++ added) :
    (events.map fun e => ∑ i ∈ Finset.range e.before.state.validators.data.size,
      partialDebit (UInt64.ofNat i) e).sum ≤
      (((x.state.pendingPartialWithdrawals electra).data.toList.filter
        (fun entry => entry.withdrawableEpoch.toNat ≤ cutoff)).map (·.amount.toNat)).sum +
      ((added.filter (fun entry => entry.withdrawableEpoch.toNat ≤ cutoff)).map
        (·.amount.toNat)).sum := by
  have net := run_partial_queue_due_of
    (partialCost_all slot_zero partialDebit_eq) tail electra early replayed cutoff endpoint
    added queue
  simp only [List.filter_true] at net
  exact Nat.le_of_add_right_le net
private theorem partials_entries_due_sum (calls : List (IndexedDepartureCall preset config))
    (cutoff : Nat) :
    (((calls.filterMap (·.entry)).filter
      (fun entry => entry.withdrawableEpoch.toNat ≤ cutoff)).map (·.amount.toNat)).sum =
    ((calls.filter fun called => called.index.isNone &&
      decide (called.call.epoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
        cutoff)).map (·.call.amount.toNat)).sum := by
  induction calls with
  | nil => rfl
  | cons called rest ih =>
    cases entry : called.entry with
    | none =>
      have indexed : called.index.isNone = false := by
        cases index : called.index with
        | none => simpa [entry] using called.tagged.mp index
        | some _ => rfl
      simp [entry, indexed, ih]
    | some pending =>
      have unindexed : called.index = none := called.tagged.mpr (by simp [entry])
      have pushed := called.pushed pending entry
      have due : pending.withdrawableEpoch.toNat ≤ cutoff ↔
          called.call.epoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
            cutoff := by
        rw [pushed.2]
      by_cases ready : pending.withdrawableEpoch.toNat ≤ cutoff
      · simp [entry, unindexed, ready, due.mp ready, pushed.1, ih]
      · have late := mt due.mpr ready
        simp [entry, unindexed, ready, late, ih]
private theorem departure_charges_indexed {charges : List DepartureCharge}
    {calls : List (IndexedDepartureCall preset config)}
    (unique : (charges.map (·.index)).Nodup)
    (matched : ∀ charge ∈ charges, ∃ called ∈ calls,
      called.index = some charge.index ∧ called.call.epoch.toNat = charge.epoch ∧
        called.call.amount.toNat = charge.amount) (cutoff : Nat) :
    ((charges.filter fun charge => charge.epoch ≤ cutoff).map (·.amount)).sum ≤
      (((calls.filter (·.index.isSome)).filter
        (fun called => called.call.epoch.toNat ≤ cutoff)).map (·.call.amount.toNat)).sum := by
  apply departureCharges_le_calls unique
  intro charge member
  obtain ⟨called, present, index, epoch, amount⟩ := matched charge member
  refine ⟨called, List.mem_filter.mpr ⟨present, ?_⟩, index, epoch, amount⟩
  simp [index]
private theorem indexed_partial_calls_disjoint
    (calls : List (IndexedDepartureCall preset config)) (cutoff : Nat) :
    (((calls.filter (·.index.isSome)).filter
      (fun called => called.call.epoch.toNat ≤ cutoff)).map (·.call.amount.toNat)).sum +
    ((calls.filter fun called => called.index.isNone &&
      decide (called.call.epoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
        cutoff)).map (·.call.amount.toNat)).sum ≤
    ((calls.filter fun called => called.call.epoch.toNat ≤ cutoff).map
      (·.call.amount.toNat)).sum := by
  induction calls with
  | nil => exact Nat.le_refl _
  | cons called rest ih =>
    simp only [List.filter_filter] at ih
    cases index : called.index with
    | none =>
      by_cases due : called.call.epoch.toNat +
          config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤ cutoff
      · have before : called.call.epoch.toNat ≤ cutoff := by omega
        simp [index, due, before]; omega
      · by_cases before : called.call.epoch.toNat ≤ cutoff <;> simp [index, due, before] <;> omega
    | some i =>
      by_cases before : called.call.epoch.toNat ≤ cutoff <;> simp [index, before] <;> omega
include slot_zero in
/-- Joint departure charges and partial payments fit the two queue windows. -/
theorem run_joint_partial_window
    (partialDebit_eq : partialDebit = fun i event =>
  if event.source = .withdrawals then
    if electra : .pectra ≤ event.before.fork then
      match getPendingPartialWithdrawals event.before.state electra
          (event.before.state.nextWithdrawalIndex (Nat.le_trans (by decide) electra)) #[] with
      | .ok (partials, _, _) => withdrawnFrom partials i
      | .error _ => 0
    else 0
  else 0) {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork)
    (early : y.fork < .glamsterdam) {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events)
    (endpoint : (getCurrentEpoch y.state).toNat ≤ high + 1) (cap : Nat)
    (rates : ∀ {u v : ForkedBeaconState preset} (step : Step config checks u v),
      tail.Contains step → .pectra ≤ u.fork →
      ∀ total, getTotalActiveBalance u.state = .ok total → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ cap) :
    ((tail.departureCharges.filter fun charge => charge.epoch ≤ high + 1).map (·.amount)).sum +
      (events.map fun e => ∑ i ∈ Finset.range e.before.state.validators.data.size,
        partialDebit (UInt64.ofNat i) e).sum ≤
      (((x.state.pendingPartialWithdrawals electra).data.toList.filter
        (fun entry => entry.withdrawableEpoch.toNat ≤ high + 1)).map (·.amount.toNat)).sum +
      (if (x.state.earliestExitEpoch electra).toNat ≤ high + 1 then
        (x.state.exitBalanceToConsume electra).toNat else 0) +
      (if (x.state.earliestConsolidationEpoch electra).toNat ≤ high + 1 then
        (x.state.consolidationBalanceToConsume electra).toNat else 0) +
      (high + 2 - max (getCurrentEpoch x.state).toNat
        (x.state.earliestExitEpoch electra).toNat) *
        config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat +
      (high + 2 - max (getCurrentEpoch x.state).toNat
        (x.state.earliestConsolidationEpoch electra).toNat) * cap := by
  replace rates : ∀ site ∈ tail.consolidationSites, .pectra ≤ site.fork → ∀ rate : Gwei,
      getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap := by
    intro site member electra rate computed
    obtain ⟨_, _, step, contained, forks, same⟩ := consolidationSite_rate tail early site member
    have computed := same rate computed
    obtain ⟨_, _, _, sourceEarly, _⟩ := Apriori.Internal.Run.contains_step_facts contained early
    obtain ⟨total, read⟩ := consolidationChurnLimit_total sourceEarly computed
    exact rates step contained (forks electra) total read rate computed
  obtain ⟨calls, matched, queues, _, budget⟩ :=
    exit_calls_le_window_electra tail electra early high cap rates
  have target := Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)
  have partials :=
      run_partial_queue_due (partialDebit_eq := partialDebit_eq) (slot_zero := slot_zero) tail
      electra early replayed (high + 1) endpoint
    (calls.filterMap (·.entry)) (queues target).2
  rw [partials_entries_due_sum] at partials
  have charges := departure_charges_indexed (departureCharges_run_indices tail) matched (high + 1)
  have disjoint := indexed_partial_calls_disjoint calls (high + 1)
  omega

end

section
variable {x : ForkedBeaconState preset}
variable {ceilingValue exitEnvelope consEnvelope : Nat → Nat}
variable (callRate : ∀ {fork : Fork} {s : BeaconState preset fork}
    (_early : fork < .glamsterdam) (call : DepartureQueueCall),
    computeActivationExitEpoch preset (getCurrentEpoch s) = .ok call.first →
    exitChurnLimit config s = .ok call.rate → ∀ {total : Gwei},
    getTotalActiveBalance s = .ok total →
    total.toNat ≤ ceilingValue ((getCurrentEpoch s).toNat - (getCurrentEpoch x.state).toNat) →
    ∀ n, call.first.toNat ≤ n → call.earliest.toNat < n → n ≤ call.epoch.toNat →
    call.rate.toNat ≤ exitEnvelope (n - (getCurrentEpoch x.state).toNat))
variable (consRate : ∀ {fork : Fork} {s : BeaconState preset fork}
    (_early : fork < .glamsterdam) {total rate : Gwei},
    getTotalActiveBalance s = .ok total →
    getConsolidationChurnLimit config s = .ok rate → ∀ {atEpoch : Nat},
    total.toNat ≤ ceilingValue atEpoch → rate.toNat ≤ consEnvelope (ceilingValue atEpoch))
variable (consMono : Monotone (fun atEpoch => consEnvelope (ceilingValue atEpoch)))

/-- Before Gloas, a computed exit churn limit reads a total active balance. -/
theorem exitChurnLimit_total {fork : Fork} {s : BeaconState preset fork} {rate : Gwei}
    (early : fork < .glamsterdam) (computed : exitChurnLimit config s = .ok rate) :
    ∃ total, getTotalActiveBalance s = .ok total := by
  simp only [exitChurnLimit, show ¬ .glamsterdam ≤ fork from Nat.not_le_of_lt early,
    ↓reduceIte, getActivationExitChurnLimit, getBalanceChurnLimit, bind_ok_iff,
    pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨_, ⟨total, read, _⟩, _⟩ := computed
  exact ⟨total, read⟩
include callRate in
private theorem registry_fold_exit_rates
    {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) (early : fork < .glamsterdam) {activation : Epoch}
    {indices : List Nat}
    (later : (getCurrentEpoch s).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < activation.toNat)
    (ok : indices.foldlM (updateRegistryEntryElectra config activation) s = .ok t)
    (ceiling : ∀ total, getTotalActiveBalance s = .ok total → total.toNat ≤ ceilingValue
      ((getCurrentEpoch s).toNat - (getCurrentEpoch x.state).toNat)) :
    ∃ calls : List (IndexedDepartureCall preset config),
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
      DepartureCoverage s t calls ∧ PartialsAppended electra s t calls ∧
      DepartureCallsFrom (getCurrentEpoch s).toNat calls ∧
      ∀ called ∈ calls, ∀ n, called.call.first.toNat ≤ n → called.call.earliest.toNat < n →
        n ≤ called.call.epoch.toNat → called.call.rate.toNat ≤
          exitEnvelope (n - (getCurrentEpoch x.state).toNat) := by
  obtain ⟨calls, trace, coverage, appended, sites⟩ :=
    registry_fold_exit_sites electra early later ok
  refine ⟨calls, trace, coverage, appended, ?_, ?_⟩
  · exact (callsFrom_of_sites (s := s) (calls := calls) fun called member => by
      obtain ⟨site, _, slot, _, first⟩ := sites called member
      exact ⟨site, slot, first⟩).mono (by omega)
  intro called member
  obtain ⟨site, kept, slot, rate, first⟩ := sites called member
  obtain ⟨total, totalRead⟩ := exitChurnLimit_total early rate
  have read : getTotalActiveBalance s = .ok total :=
    (exit_site_total_eq kept).symm.trans totalRead
  have siteCeiling : total.toNat ≤ ceilingValue
      ((getCurrentEpoch site).toNat - (getCurrentEpoch x.state).toNat) := by
    simpa only [getCurrentEpoch, slot] using ceiling total read
  exact callRate early called.call first rate totalRead siteCeiling
include callRate consRate in
private theorem block_exit_rates
    {fork : Fork} (electra : .pectra ≤ fork)
    (early : fork < .glamsterdam) {engine : ExecutionEngine preset fork}
    {s t : BeaconState preset fork} {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine s block = .ok t)
    (ceiling : ∀ total, getTotalActiveBalance s = .ok total → total.toNat ≤ ceilingValue
      ((getCurrentEpoch s).toNat - (getCurrentEpoch x.state).toNat)) :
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
      DepartureCallsFrom (getCurrentEpoch s).toNat cons ∧
      (∀ called ∈ cons, called.call.rate.toNat ≤ consEnvelope
        (ceilingValue
          ((getCurrentEpoch s).toNat - (getCurrentEpoch x.state).toNat))) ∧
      DepartureCallsFrom (getCurrentEpoch s).toNat calls ∧
      ∀ called ∈ calls, ∀ n, called.call.first.toNat ≤ n → called.call.earliest.toNat < n →
        n ≤ called.call.epoch.toNat → called.call.rate.toNat ≤
          exitEnvelope (n - (getCurrentEpoch x.state).toNat) := by
  obtain ⟨calls, cons, covered, trace, appended, consTrace, entries, consSites, sites⟩ :=
    block_exit_sites electra early ok
  refine ⟨calls, cons, covered, trace, appended, consTrace, entries, ?_, ?_, ?_, ?_⟩
  · exact (callsFrom_of_sites (s := s) (calls := cons) fun called member => by
      obtain ⟨site, _, slot, _, first⟩ := consSites called member
      exact ⟨site, slot, first⟩).mono (by omega)
  · intro called member
    obtain ⟨site, kept, _, rate, _⟩ := consSites called member
    obtain ⟨total, totalRead⟩ := consolidationChurnLimit_total early rate
    have read : getTotalActiveBalance s = .ok total :=
      (exit_site_total_eq kept).symm.trans totalRead
    exact consRate early totalRead rate (ceiling total read)
  · exact (callsFrom_of_sites (s := s) (calls := calls) fun called member => by
      obtain ⟨site, _, slot, _, first⟩ := sites called member
      exact ⟨site, slot, first⟩).mono (by omega)
  intro called member
  obtain ⟨site, kept, slot, rate, first⟩ := sites called member
  obtain ⟨total, totalRead⟩ := exitChurnLimit_total early rate
  have read : getTotalActiveBalance s = .ok total :=
    (exit_site_total_eq kept).symm.trans totalRead
  have siteCeiling : total.toNat ≤ ceilingValue
      ((getCurrentEpoch site).toNat - (getCurrentEpoch x.state).toNat) := by
    simpa only [getCurrentEpoch, slot] using ceiling total read
  exact callRate early called.call first rate totalRead siteCeiling
include callRate in
private theorem registry_updates_exit_rates
    {fork : Fork} (electra : .pectra ≤ fork)
    (early : fork < .glamsterdam) {s t : BeaconState preset fork}
    (ok : processRegistryUpdates config s = .ok t)
    (ceiling : ∀ total, getTotalActiveBalance s = .ok total → total.toNat ≤ ceilingValue
      ((getCurrentEpoch s).toNat - (getCurrentEpoch x.state).toNat)) :
    ∃ calls : List (IndexedDepartureCall preset config),
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
      DepartureCoverage s t calls ∧ PartialsAppended electra s t calls ∧
      DepartureCallsFrom (getCurrentEpoch s).toNat calls ∧
      ∀ called ∈ calls, ∀ n, called.call.first.toNat ≤ n → called.call.earliest.toNat < n →
        n ≤ called.call.epoch.toNat → called.call.rate.toNat ≤
          exitEnvelope (n - (getCurrentEpoch x.state).toNat) := by
  obtain ⟨activation, computed, entries⟩ := processRegistryUpdates_ok_of_electra electra early ok
  have exactEpoch := (computeActivationExitEpoch_ok_iff.mp computed).2
  have later : (getCurrentEpoch s).toNat + preset.MAX_SEED_LOOKAHEAD.toNat <
      activation.toNat := by omega
  exact registry_fold_exit_rates (callRate := callRate)  electra early later entries ceiling
include callRate in
private theorem epoch_exit_rates
    {fork : Fork} (electra : .pectra ≤ fork)
    (early : fork < .glamsterdam) {s t : BeaconState preset fork}
    (ok : processEpoch config checks s = .ok t)
    (ceiling : ∀ total, getTotalActiveBalance s = .ok total → total.toNat ≤ ceilingValue
      ((getCurrentEpoch s).toNat - (getCurrentEpoch x.state).toNat)) :
    ∃ calls : List (IndexedDepartureCall preset config),
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
      DepartureCoverage s t calls ∧
      PartialsAppended electra s t calls ∧
      DepartureCallsFrom (getCurrentEpoch s).toNat calls ∧
      ∀ called ∈ calls, ∀ n, called.call.first.toNat ≤ n → called.call.earliest.toNat < n →
        n ≤ called.call.epoch.toNat → called.call.rate.toNat ≤
          exitEnvelope (n - (getCurrentEpoch x.state).toNat) := by
  obtain ⟨rewarded, registered, entriesOk, slot, validators, cut⟩ :=
    epoch_registry_cut electra early ok
  have totalEq : getTotalActiveBalance rewarded = getTotalActiveBalance s := by
    simp only [getTotalActiveBalance, getActiveValidatorIndicesChecked, getCurrentEpoch,
      slot, validators, getTotalBalance]
    rfl
  have rewardedCeiling : ∀ total, getTotalActiveBalance rewarded = .ok total →
      total.toNat ≤ ceilingValue
      ((getCurrentEpoch rewarded).toNat - (getCurrentEpoch x.state).toNat) := by
    intro total read
    simpa only [getCurrentEpoch, slot] using ceiling total (totalEq.symm.trans read)
  obtain ⟨calls, queued, covered, appended, firsts, rates⟩ :=
    registry_updates_exit_rates (callRate := callRate) electra early entriesOk rewardedCeiling
  obtain ⟨trace, coverage, partials⟩ := cut calls queued covered appended
  refine ⟨calls, trace, coverage, partials, ?_, rates⟩
  simpa only [getCurrentEpoch, slot] using firsts
include callRate in
private theorem slot_exit_rates
    {fork : Fork} (electra : .pectra ≤ fork)
    (early : fork < .glamsterdam) {s t : BeaconState preset fork}
    (ok : advanceSlot config checks s = .ok t)
    (ceiling : ∀ total, getTotalActiveBalance s = .ok total → total.toNat ≤ ceilingValue
      ((getCurrentEpoch s).toNat - (getCurrentEpoch x.state).toNat)) :
    ∃ calls : List (IndexedDepartureCall preset config),
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
      DepartureCoverage s t calls ∧
      PartialsAppended electra s t calls ∧
      DepartureCallsFrom (getCurrentEpoch s).toNat calls ∧
      ∀ called ∈ calls, ∀ n, called.call.first.toNat ≤ n → called.call.earliest.toNat < n →
        n ≤ called.call.epoch.toNat → called.call.rate.toNat ≤
          exitEnvelope (n - (getCurrentEpoch x.state).toNat) := by
  simp only [advanceSlot, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨_, _, cached, cache, advanced, advance, rfl⟩ := ok
  obtain ⟨_, rfl⟩ := processSlot_ok cache
  obtain ⟨_, advance⟩ | ⟨_, rfl⟩ := epochIfLast_cases advance
  · obtain ⟨calls, trace, covered, appended, firsts, rates⟩ :=
      epoch_exit_rates (callRate := callRate)  electra early advance ceiling
    exact ⟨calls, trace, covered, appended, firsts, rates⟩
  · exact ⟨[], .nil _ _, .of_data rfl, .of_kept rfl, by simp [DepartureCallsFrom], by simp⟩
include callRate consRate in
private theorem step_exit_rates
    {u v : ForkedBeaconState preset}
    (step : Step config checks u v) (electra : .pectra ≤ u.fork)
    (early : v.fork < .glamsterdam) (targetElectra : .pectra ≤ v.fork)
    (ceiling : ∀ total, getTotalActiveBalance u.state = .ok total → total.toNat ≤ ceilingValue
      ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat)) :
    ∃ calls cons : List (IndexedDepartureCall preset config),
      DepartureCoverage u.state v.state (calls ++ cons) ∧
      DepartureQueueTrace (u.state.earliestExitEpoch electra)
        (u.state.exitBalanceToConsume electra) (calls.map (·.call))
        (v.state.earliestExitEpoch targetElectra) (v.state.exitBalanceToConsume targetElectra) ∧
      (v.state.pendingPartialWithdrawals targetElectra).data.toList =
        (u.state.pendingPartialWithdrawals electra).data.toList.drop step.partialsTaken ++
          calls.filterMap (·.entry) ∧
      DepartureQueueTrace (u.state.earliestConsolidationEpoch electra)
        (u.state.consolidationBalanceToConsume electra) (cons.map (·.call))
        (v.state.earliestConsolidationEpoch targetElectra)
        (v.state.consolidationBalanceToConsume targetElectra) ∧
      (∀ called ∈ cons, called.entry = none) ∧
      DepartureCallsFrom (getCurrentEpoch u.state).toNat cons ∧
      (∀ called ∈ cons, called.call.rate.toNat ≤ consEnvelope
        (ceilingValue
          ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat))) ∧
      DepartureCallsFrom (getCurrentEpoch u.state).toNat calls ∧
      ∀ called ∈ calls, ∀ n, called.call.first.toNat ≤ n → called.call.earliest.toNat < n →
        n ≤ called.call.epoch.toNat → called.call.rate.toNat ≤
          exitEnvelope (n - (getCurrentEpoch x.state).toNat) := by
  have sourceEarly := Nat.lt_of_le_of_lt step.chainStep.fork_le early
  cases step with
  | slot ok =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    obtain ⟨frame, data⟩ := upgrades_departureQueues (s := ⟨u.fork, advanced⟩)
      electra early upgraded targetElectra
    obtain ⟨calls, trace, covered, appended, firsts, rates⟩ :=
      slot_exit_rates (callRate := callRate)  electra sourceEarly advancedOk ceiling
    have epoch := congrArg Prod.fst frame
    have balance := congrArg (fun q => q.2.1) frame
    have queue := congrArg (fun q => q.2.2.2.2.toList) frame
    change v.state.earliestExitEpoch targetElectra = advanced.earliestExitEpoch electra at epoch
    change v.state.exitBalanceToConsume targetElectra = advanced.exitBalanceToConsume electra
      at balance
    change (v.state.pendingPartialWithdrawals targetElectra).data.toList =
      (advanced.pendingPartialWithdrawals electra).data.toList at queue
    refine ⟨calls, [], ?_, ?_, ?_, ?_, by simp, by simp [DepartureCallsFrom],
      by simp, firsts, rates⟩
    · simpa only [List.append_nil] using
        (show DepartureCoverage u.state v.state calls from fun i old next before after =>
          covered i old next before (by simpa only [data] using after))
    · rw [epoch, balance]
      exact trace
    · rw [queue, appended]
      rfl
    · have both := (congrArg (fun q => q.2.2) frame).trans
        (slot_consolidationFrame electra sourceEarly advancedOk)
      have epoch := congrArg Prod.fst both
      have balance := congrArg (fun q => q.2.1) both
      change v.state.earliestConsolidationEpoch targetElectra =
        u.state.earliestConsolidationEpoch electra at epoch
      change v.state.consolidationBalanceToConsume targetElectra =
        u.state.consolidationBalanceToConsume electra at balance
      rw [epoch, balance]
      exact .nil _ _
  | block engine signed due ok =>
    exact block_exit_rates (callRate := callRate) (consRate := consRate)  electra early
        (applySignedBlock_ok ok).2.1 ceiling
include callRate consRate consMono in
private theorem run_exit_rates
    (electraX : .pectra ≤ x.fork) {y : ForkedBeaconState preset}
    (tail : Run config checks x y) (early : y.fork < .glamsterdam)
    (targetElectra : .pectra ≤ y.fork)
    (ceilings : ∀ {u v} (step : Step config checks u v), tail.Contains step →
      ∀ total, getTotalActiveBalance u.state = .ok total → total.toNat ≤
        ceilingValue
          ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat)) :
    ∃ calls cons : List (IndexedDepartureCall preset config),
      (∀ charge ∈ tail.departureCharges, ∃ called ∈ calls ++ cons,
        called.index = some charge.index ∧ called.call.epoch.toNat = charge.epoch ∧
          called.call.amount.toNat = charge.amount) ∧
      DepartureQueueTrace (x.state.earliestExitEpoch electraX)
        (x.state.exitBalanceToConsume electraX) (calls.map (·.call))
        (y.state.earliestExitEpoch targetElectra) (y.state.exitBalanceToConsume targetElectra) ∧
      tail.partialsRemoved ++ (y.state.pendingPartialWithdrawals targetElectra).data.toList =
        (x.state.pendingPartialWithdrawals electraX).data.toList ++ calls.filterMap (·.entry) ∧
      DepartureQueueTrace (x.state.earliestConsolidationEpoch electraX)
        (x.state.consolidationBalanceToConsume electraX) (cons.map (·.call))
        (y.state.earliestConsolidationEpoch targetElectra)
        (y.state.consolidationBalanceToConsume targetElectra) ∧
      (∀ called ∈ cons, called.entry = none) ∧
      DepartureCallsFrom (getCurrentEpoch x.state).toNat cons ∧
      (∀ called ∈ cons, called.call.rate.toNat ≤ consEnvelope
        (ceilingValue
          ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat))) ∧
      DepartureCallsFrom (getCurrentEpoch x.state).toNat calls ∧
      ∀ called ∈ calls, ∀ n, called.call.first.toNat ≤ n → called.call.earliest.toNat < n →
        n ≤ called.call.epoch.toNat → called.call.rate.toNat ≤
          exitEnvelope (n - (getCurrentEpoch x.state).toNat) := by
  induction tail with
  | nil => exact ⟨[], [], by simp [Run.departureCharges], .nil _ _, by simp [Run.partialsRemoved],
      .nil _ _, by simp, by simp [DepartureCallsFrom], by simp,
      by simp [DepartureCallsFrom], by simp⟩
  | @snoc middle last pre step ih =>
    have middleElectra := Nat.le_trans electraX (fork_le_of_chainSteps pre.chainSteps)
    obtain ⟨one, firstCons, firstMatched, oneTrace, oneQueue, firstConsTrace, firstEntries,
      firstConsFrom, firstConsRates, oneFrom, oneRates⟩ :=
      ih (Nat.lt_of_le_of_lt step.chainStep.fork_le early) middleElectra
        (fun previous member => ceilings previous (.earlier member _))
    obtain ⟨two, lastCons, covered, twoTrace, twoQueue, lastConsTrace, lastEntries,
      lastConsFrom, lastConsRates, twoFrom, twoRates⟩ :=
      step_exit_rates (callRate := callRate) (consRate := consRate)  step middleElectra early
          targetElectra
        (ceilings step (.last _ _))
    have removed : step.partialsRemoved =
        (middle.state.pendingPartialWithdrawals middleElectra).data.toList.take
          step.partialsTaken := by
      unfold Step.partialsRemoved
      split
      · rfl
      · contradiction
    refine ⟨one ++ two, firstCons ++ lastCons, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    · simpa only [List.map_append] using oneTrace.append twoTrace
    · rw [Run.partialsRemoved, removed, twoQueue, List.filterMap_append, List.append_assoc,
        ← List.append_assoc (List.take _ _), List.take_append_drop, ← List.append_assoc,
        oneQueue, List.append_assoc]
    · simpa only [List.map_append] using firstConsTrace.append lastConsTrace
    · intro called member
      exact (List.mem_append.mp member).elim (firstEntries called) (lastEntries called)
    · exact firstConsFrom.append (lastConsFrom.mono
        (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)))
    · have epochOrder := UInt64.le_iff_toNat_le.mp
        step.chainStep.currentEpoch_le
      have ordered : (getCurrentEpoch middle.state).toNat - (getCurrentEpoch x.state).toNat ≤
          (getCurrentEpoch last.state).toNat - (getCurrentEpoch x.state).toNat := by omega
      have cap := consMono ordered
      intro called member
      exact (List.mem_append.mp member).elim
        (fun h => (firstConsRates called h).trans cap)
        (fun h => (lastConsRates called h).trans cap)
    · exact oneFrom.append (twoFrom.mono
        (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)))
    · intro called member
      exact (List.mem_append.mp member).elim (oneRates called) (twoRates called)

include callRate in
/-- Partial debits fit the initial queue and the appended exit-call trace. -/
theorem run_partial_queue_trace
    {partialDebit : ValidatorIndex → BalanceEvent preset → Nat}
    (partialDebit_eq : partialDebit = fun i event =>
      if event.source = .withdrawals then
        if electra : .pectra ≤ event.before.fork then
          match getPendingPartialWithdrawals event.before.state electra
              (event.before.state.nextWithdrawalIndex (Nat.le_trans (by decide) electra)) #[] with
          | .ok (partials, _, _) => withdrawnFrom partials i
          | .error _ => 0
        else 0
      else 0)
    (slot_zero : ∀ {u v : ForkedBeaconState preset}
      (ok : advanceSlotAcross config checks u = .ok v) (_early : v.fork < .glamsterdam)
      {events : List (BalanceEvent preset)}, (Step.slot ok).balanceEvents = .ok events →
      (events.map fun e => ∑ i ∈ Finset.range e.before.state.validators.data.size,
        partialDebit (UInt64.ofNat i) e).sum = 0)
    (high horizon : Nat)
    (electra : .pectra ≤ x.fork) {y : ForkedBeaconState preset}
    (tail : Run config checks x y) (early : y.fork < .glamsterdam)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    (endpoint : (getCurrentEpoch y.state).toNat ≤ horizon)
    (ceilings : ∀ {u v} (step : Step config checks u v), tail.Contains step →
      ∀ total, getTotalActiveBalance u.state = .ok total → total.toNat ≤
        ceilingValue ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat)) :
    ∃ calls : List (IndexedDepartureCall preset config),
      DepartureQueueTrace (x.state.earliestExitEpoch electra)
        (x.state.exitBalanceToConsume electra) (calls.map (·.call))
        (y.state.earliestExitEpoch (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)))
        (y.state.exitBalanceToConsume
              (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps))) ∧
      DepartureCallsFrom (getCurrentEpoch x.state).toNat calls ∧
      (∀ called ∈ calls, ∀ n, called.call.first.toNat ≤ n → called.call.earliest.toNat < n →
        n ≤ called.call.epoch.toNat → called.call.rate.toNat ≤
          exitEnvelope (n - (getCurrentEpoch x.state).toNat)) ∧
      (events.map fun e => ∑ i ∈ Finset.range e.before.state.validators.data.size,
        partialDebit (UInt64.ofNat i) e).sum ≤
        (((x.state.pendingPartialWithdrawals electra).data.toList.filter
          (fun entry => entry.withdrawableEpoch.toNat ≤ horizon)).map (·.amount.toNat)).sum +
        ((calls.filter fun called => called.index.isNone &&
          decide (called.call.epoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
            horizon)).map (·.call.amount.toNat)).sum := by
  obtain ⟨calls, _, _, trace, queue, _, _, _, _, firsts, rates⟩ :=
    run_exit_rates (callRate := callRate) (consEnvelope := fun _ => 2 ^ 64)
      (consRate := by
        intro fork s early total rate read computed atEpoch bound
        exact (UInt64.toNat_lt rate).le)
      (consMono := monotone_const)
      electra tail early
      (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)) ceilings
  have partials := run_partial_queue_due (partialDebit_eq := partialDebit_eq)
    (slot_zero := slot_zero) tail electra early replayed horizon endpoint
    (calls.filterMap (·.entry)) queue
  rw [partials_entries_due_sum] at partials
  exact ⟨calls, trace, firsts, rates, partials⟩

/-- A branch's partial cost plus the kept due entries it leaves is at most those it had and added.

An entry is kept when `keep` selects it.

Every entry counted is due by the cutoff. -/
theorem run_partial_queue_net {cost : BalanceEvent preset → Nat}
    {keep : PendingPartialWithdrawal → Bool}
    (charged : PartialCost (config := config) (checks := checks) cost keep) (high cutoff : Nat)
    (electra : .pectra ≤ x.fork) {y : ForkedBeaconState preset}
    (tail : Run config checks x y) (early : y.fork < .glamsterdam)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    (endpoint : (getCurrentEpoch y.state).toNat ≤ cutoff) :
    -- The kept entries are those of the queue at the start, and those appended along the branch.
    ∃ added : List PendingPartialWithdrawal,
      -- Each appended entry is due no earlier than the withdrawal delay after the start.
      (∀ entry ∈ added, (getCurrentEpoch x.state).toNat +
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤ entry.withdrawableEpoch.toNat) ∧
      (events.map cost).sum +
        ((((y.state.pendingPartialWithdrawals
          (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps))).data.toList.filter
            keep).filter (fun entry => entry.withdrawableEpoch.toNat ≤ cutoff)).map
              (·.amount.toNat)).sum ≤
        ((((x.state.pendingPartialWithdrawals electra).data.toList.filter keep).filter
          (fun entry => entry.withdrawableEpoch.toNat ≤ cutoff)).map (·.amount.toNat)).sum +
        (((added.filter keep).filter (fun entry => entry.withdrawableEpoch.toNat ≤ cutoff)).map
          (·.amount.toNat)).sum := by
  obtain ⟨calls, _, _, _, queue, _, _, _, _, firsts, _⟩ :=
    run_exit_rates (ceilingValue := fun _ => 2 ^ 64) (exitEnvelope := fun _ => 2 ^ 64)
      (callRate := by intros; exact (UInt64.toNat_lt _).le)
      (consEnvelope := fun _ => 2 ^ 64)
      (consRate := by intros; exact (UInt64.toNat_lt _).le)
      (consMono := monotone_const)
      electra tail early (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps))
      (fun _ _ total _ => (UInt64.toNat_lt total).le)
  refine ⟨calls.filterMap (·.entry), ?_,
    run_partial_queue_due_of charged tail electra early replayed cutoff endpoint _ queue⟩
  intro entry member
  obtain ⟨called, present, found⟩ := List.mem_filterMap.mp member
  have pushed := (called.pushed entry found).2
  have spent := called.call.epoch_ge.2
  have first := firsts called present
  omega

end

section

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The number of block steps of a run whose starting epoch is at or after a cutoff. -/
private def blocksFrom (cutoff : Nat) {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → Nat
  | _, .nil => 0
  | _, .snoc pre (.slot _) => blocksFrom cutoff pre
  | _, @Run.snoc _ _ _ _ middle _ pre (.block ..) =>
      blocksFrom cutoff pre + if cutoff ≤ (getCurrentEpoch middle.state).toNat then 1 else 0

/-- Either no block of the run starts at or after the cutoff, or a suffix holds all of them. -/
private theorem blocksFrom_split {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (cutoff : Nat) :
    blocksFrom cutoff tail = 0 ∨
      ∃ (z : ForkedBeaconState preset) (suffix : Run config checks z y),
        cutoff ≤ (getCurrentEpoch z.state).toNat ∧ blocksFrom cutoff tail ≤ suffix.blockCount := by
  induction tail with
  | nil => exact .inl rfl
  | @snoc middle last pre step ih =>
    rcases ih with zero | ⟨z, suffix, atCutoff, bounded⟩
    · cases step with
      | slot ok =>
        left
        exact zero
      | @block fork before after engine signed due applied =>
        by_cases reached : cutoff ≤ (getCurrentEpoch before).toNat
        · right
          refine ⟨⟨fork, before⟩, Run.nil.snoc (.block engine signed due applied), reached, ?_⟩
          change blocksFrom cutoff pre +
            (if cutoff ≤ (getCurrentEpoch before).toNat then 1 else 0) ≤ 0 + 1
          rw [zero, ite_eq_left reached]
        · left
          change blocksFrom cutoff pre +
            (if cutoff ≤ (getCurrentEpoch before).toNat then 1 else 0) = 0
          rw [zero, ite_eq_right reached]
    · right
      refine ⟨z, suffix.snoc step, atCutoff, ?_⟩
      cases step with
      | slot ok =>
        exact bounded
      | @block fork before after engine signed due applied =>
        change blocksFrom cutoff pre +
          (if cutoff ≤ (getCurrentEpoch before).toNat then 1 else 0) ≤ suffix.blockCount + 1
        split <;> omega

/-- Blocks starting at or after the cutoff number at most one per slot through the horizon. -/
private theorem blocksFrom_le {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (cutoff horizon : Nat)
    (endpoint : (getCurrentEpoch y.state).toNat ≤ horizon)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) :
    blocksFrom cutoff tail ≤
      if cutoff ≤ horizon then (horizon + 1 - cutoff) * preset.SLOTS_PER_EPOCH.toNat else 0 := by
  rcases blocksFrom_split tail cutoff with zero | ⟨z, suffix, atCutoff, bounded⟩
  · rw [zero]
    exact Nat.zero_le _
  · have ordered := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps suffix.chainSteps)
    have within : cutoff ≤ horizon := by omega
    rw [ite_eq_left within]
    have span : (getCurrentEpoch y.state).toNat + 1 - (getCurrentEpoch z.state).toNat ≤
        horizon + 1 - cutoff := by omega
    exact bounded.trans ((suffix.blockCount_le_epochs positive).trans
      (Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat span))

/-- Every validator paid a partial withdrawal comes from an early removed entry or a late sweep. -/
private theorem run_partial_paid_split
    {partialDebit : ValidatorIndex → BalanceEvent preset → Nat}
    (partialDebit_eq : partialDebit = fun i event =>
      if event.source = .withdrawals then
        if electra : .pectra ≤ event.before.fork then
          match getPendingPartialWithdrawals event.before.state electra
              (event.before.state.nextWithdrawalIndex (Nat.le_trans (by decide) electra)) #[] with
          | .ok (partials, _, _) => withdrawnFrom partials i
          | .error _ => 0
        else 0
      else 0)
    (slot_no_withdrawals : ∀ {u v : ForkedBeaconState preset}
      (ok : advanceSlotAcross config checks u = .ok v) (_early : v.fork < .glamsterdam)
      {events : List (BalanceEvent preset)},
      (Step.slot ok).balanceEvents = .ok events → ∀ e ∈ events, e.source ≠ .withdrawals)
    (high cutoff horizon : Nat) {x y : ForkedBeaconState preset}
    (electra : .pectra ≤ x.fork) (tail : Run config checks x y) (early : y.fork < .glamsterdam)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    (endpoint : (getCurrentEpoch y.state).toNat ≤ horizon) :
    ∃ latePaid : Finset ValidatorIndex,
      latePaid.card ≤
        blocksFrom cutoff tail * preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat ∧
      ∀ e ∈ events, ∀ i : ValidatorIndex, 0 < partialDebit i e →
        (∃ entry ∈ tail.partialsRemoved,
          entry.withdrawableEpoch.toNat ≤ horizon ∧
          entry.withdrawableEpoch.toNat < cutoff ∧
          entry.validatorIndex = i) ∨ i ∈ latePaid := by
  induction tail generalizing events with
  | nil =>
    cases replayed
    exact ⟨∅, by exact Nat.zero_le _, by simp⟩
  | @snoc middle last pre step ih =>
    have middleElectra := Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps)
    have middleEarly := Nat.lt_of_le_of_lt step.chainStep.fork_le early
    have middleEpoch : (getCurrentEpoch middle.state).toNat ≤ horizon :=
      (UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le).trans endpoint
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    obtain ⟨latePrior, cardPrior, coverPrior⟩ := ih middleEarly priorOk middleEpoch
    have coverPriorLift : ∀ e ∈ prior, ∀ i : ValidatorIndex, 0 < partialDebit i e →
        (∃ entry ∈ (pre.snoc step).partialsRemoved,
          entry.withdrawableEpoch.toNat ≤ horizon ∧
          entry.withdrawableEpoch.toNat < cutoff ∧
          entry.validatorIndex = i) ∨ i ∈ latePrior := by
      intro e member i positive
      rcases coverPrior e member i positive with ⟨entry, removed, due, before, same⟩ | late
      · exact .inl ⟨entry, List.mem_append_left _ removed, due, before, same⟩
      · exact .inr late
    split at rest
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
      obtain ⟨added, addedOk, rfl⟩ := rest
      cases step with
      | slot ok =>
        refine ⟨latePrior, cardPrior, ?_⟩
        intro e member i positive
        rcases List.mem_append.mp member with old | fresh
        · exact coverPriorLift e old i positive
        · have quiet := slot_no_withdrawals ok early addedOk e fresh
          simp [partialDebit_eq, quiet] at positive
      | @block fork before after engine signed due applied =>
        obtain ⟨headed, executed, credit, debit, header, execution, filtered⟩ :=
          block_withdrawal_filter early engine signed.message middleElectra
            (Step.balanceEvents_block early addedOk)
        obtain ⟨expected, expectedOk, _⟩ :=
          ((blockExecution_departureQueues middleElectra execution).resolve_right
            fun ⟨g, _⟩ => Nat.not_le_of_lt early g).2
        obtain ⟨partials, next, partialsOk⟩ :=
          expected_partial_pass (electra := middleElectra) early expectedOk
        have removed := block_partial_removal (due := due) (applied := applied)
          middleElectra header expectedOk
        have taken := getPendingPartialWithdrawals_taken partialsOk
        have addedPositive : ∀ e ∈ added, ∀ i : ValidatorIndex, 0 < partialDebit i e →
            0 < withdrawnFrom partials i := by
          intro e member i positive
          have source : e.source = .withdrawals := by
            by_contra different
            simp [partialDebit_eq, different] at positive
          have inFiltered : e ∈ added.filter (fun ev => ev.source == .withdrawals) :=
            List.mem_filter.mpr ⟨member, by simp [source]⟩
          rw [filtered, List.mem_singleton] at inFiltered
          subst inFiltered
          have electraFork : .pectra ≤ fork := middleElectra
          simpa only [partialDebit_eq, electraFork, ↓reduceIte, ↓reduceDIte, partialsOk]
            using positive
        by_cases reached : cutoff ≤ (getCurrentEpoch before).toNat
        · let stepPaid : Finset ValidatorIndex := (partials.toList.map (·.validatorIndex)).toFinset
          refine ⟨latePrior ∪ stepPaid, ?_, ?_⟩
          · have stepCard : stepPaid.card ≤
                preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat := by
              calc
                stepPaid.card ≤ (partials.toList.map (·.validatorIndex)).length :=
                  List.toFinset_card_le _
                _ = partials.size := by simp
                _ ≤ preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat :=
                  getPendingPartialWithdrawals_size_le partialsOk
            calc
              (latePrior ∪ stepPaid).card ≤ latePrior.card + stepPaid.card :=
                Finset.card_union_le _ _
              _ ≤ blocksFrom cutoff pre *
                    preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat +
                  preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat :=
                Nat.add_le_add cardPrior stepCard
              _ = (blocksFrom cutoff pre + 1) *
                    preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat := by
                rw [Nat.add_mul, Nat.one_mul]
              _ = blocksFrom cutoff (pre.snoc (.block engine signed due applied)) *
                    preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat := by
                change (blocksFrom cutoff pre + 1) * _ =
                  (blocksFrom cutoff pre +
                    if cutoff ≤ (getCurrentEpoch before).toNat then 1 else 0) * _
                rw [ite_eq_left reached]
          · intro e member i positive
            rcases List.mem_append.mp member with old | fresh
            · rcases coverPriorLift e old i positive with earlyHit | lateHit
              · exact .inl earlyHit
              · exact .inr (Finset.mem_union_left _ lateHit)
            · right
              apply Finset.mem_union_right
              have paid := addedPositive e fresh i positive
              by_contra absent
              have apart : ∀ w ∈ partials.toList, w.validatorIndex ≠ i := by
                intro w wMem same
                exact absent (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, wMem, same⟩))
              have zero := withdrawnFrom_eq_zero apart
              omega
        · refine ⟨latePrior, ?_, ?_⟩
          · change latePrior.card ≤
              (blocksFrom cutoff pre +
                if cutoff ≤ (getCurrentEpoch before).toNat then 1 else 0) * _
            rw [ite_eq_right reached, Nat.add_zero]
            exact cardPrior
          intro e member i positive
          rcases List.mem_append.mp member with old | fresh
          · exact coverPriorLift e old i positive
          · left
            have paid := addedPositive e fresh i positive
            have sumPos : 0 <
                (((Step.block engine signed due applied).partialsRemoved.filter
                  (·.validatorIndex = i)).map (·.amount.toNat)).sum := by
              rw [removed]
              exact Nat.lt_of_lt_of_le paid (taken.2 i)
            have nonempty :
                ((Step.block engine signed due applied).partialsRemoved.filter
                  (·.validatorIndex = i)) ≠ [] := by
              intro empty
              simp [empty] at sumPos
            obtain ⟨entry, entryMem⟩ := List.exists_mem_of_ne_nil _ nonempty
            obtain ⟨inStep, sameIndex⟩ := List.mem_filter.mp entryMem
            have dueHead := taken.1 entry (removed ▸ inStep)
            have sameEpoch : getCurrentEpoch headed = getCurrentEpoch before := by
              obtain ⟨_, _, rfl⟩ := processBlockHeader_eq header
              rfl
            have dueMiddle : entry.withdrawableEpoch.toNat ≤ (getCurrentEpoch before).toNat :=
              UInt64.le_iff_toNat_le.mp (sameEpoch ▸ dueHead)
            refine ⟨entry, List.mem_append_right _ inStep, ?_, ?_, of_decide_eq_true sameIndex⟩
            · exact dueMiddle.trans middleEpoch
            · omega
    · cases rest
      refine ⟨latePrior, ?_, coverPriorLift⟩
      have mono : blocksFrom cutoff pre ≤ blocksFrom cutoff (pre.snoc step) := by
        cases step with
        | slot _ => exact Nat.le_refl _
        | block _ _ _ _ => exact Nat.le_add_right _ _
      exact cardPrior.trans (Nat.mul_le_mul_right _ mono)

/-- Validators paid a pending partial withdrawal number at most early due entries plus late sweeps.

The cutoff is the start of the exit queue plus the withdrawal delay, before any new request matures.

From the cutoff through the horizon, each slot pays at most one sweep. -/
theorem run_partial_paid_card_le
    -- The debit and the slot fact of the a priori bound, which is defined downstream.
    {partialDebit : ValidatorIndex → BalanceEvent preset → Nat}
    (partialDebit_eq : partialDebit = fun i event =>
      if event.source = .withdrawals then
        if electra : .pectra ≤ event.before.fork then
          match getPendingPartialWithdrawals event.before.state electra
              (event.before.state.nextWithdrawalIndex (Nat.le_trans (by decide) electra)) #[] with
          | .ok (partials, _, _) => withdrawnFrom partials i
          | .error _ => 0
        else 0
      else 0)
    (slot_no_withdrawals : ∀ {u v : ForkedBeaconState preset}
      (ok : advanceSlotAcross config checks u = .ok v) (_early : v.fork < .glamsterdam)
      {events : List (BalanceEvent preset)},
      (Step.slot ok).balanceEvents = .ok events → ∀ e ∈ events, e.source ≠ .withdrawals)
    (high horizon : Nat) {x y : ForkedBeaconState preset}
    (electra : .pectra ≤ x.fork) (tail : Run config checks x y) (early : y.fork < .glamsterdam)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    (endpoint : (getCurrentEpoch y.state).toNat ≤ horizon)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) :
    let cutoff :=
      max ((getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
        (x.state.earliestExitEpoch electra).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat
    ∃ paid : Finset ValidatorIndex,
      (∀ e ∈ events, ∀ i : ValidatorIndex, 0 < partialDebit i e → i ∈ paid) ∧
      paid.card ≤
        (x.state.pendingPartialWithdrawals electra).data.toList.countP (fun w =>
          decide (w.withdrawableEpoch.toNat ≤ horizon) &&
            decide (w.withdrawableEpoch.toNat < cutoff)) +
        if cutoff ≤ horizon then
          (horizon + 1 - cutoff) * preset.SLOTS_PER_EPOCH.toNat *
            preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat
        else 0 := by
  dsimp only
  let cutoff :=
    max ((getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
      (x.state.earliestExitEpoch electra).toNat +
    config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat
  let keep : PendingPartialWithdrawal → Bool := fun w =>
    decide (w.withdrawableEpoch.toNat ≤ horizon) && decide (w.withdrawableEpoch.toNat < cutoff)
  obtain ⟨latePaid, lateCard, cover⟩ := run_partial_paid_split (partialDebit_eq := partialDebit_eq)
    slot_no_withdrawals high cutoff horizon electra tail early replayed endpoint
  let earlyPaid : Finset ValidatorIndex :=
    ((tail.partialsRemoved.filter keep).map (·.validatorIndex)).toFinset
  refine ⟨earlyPaid ∪ latePaid, ?_, ?_⟩
  · intro e member i positiveDebit
    rcases cover e member i positiveDebit with ⟨entry, removed, due, before, same⟩ | late
    · apply Finset.mem_union_left
      apply List.mem_toFinset.mpr
      exact List.mem_map.mpr ⟨entry, List.mem_filter.mpr
        ⟨removed, by simp [keep, due, before]⟩, same⟩
    · exact Finset.mem_union_right _ late
  · have targetElectra := Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)
    obtain ⟨exits, _, firsts, _, trace, _, _, _, _, _, _, queue⟩ :=
      run_indexedTrace_sites tail electra early targetElectra (2 ^ 64)
        (fun _ _ _ rate _ => (UInt64.toNat_lt rate).le)
    have addedAfter : ∀ entry ∈ exits.filterMap (·.entry), keep entry = false := by
      intro entry member
      obtain ⟨called, present, found⟩ := List.mem_filterMap.mp member
      have pushed := (called.pushed entry found).2
      have afterFirst := called.call.epoch_ge.2
      have firstBound := firsts called (List.mem_append_left _ present)
      have queueBound := trace.earliest_le called.call (List.mem_map.mpr ⟨called, present, rfl⟩)
      have afterCutoff : ¬ entry.withdrawableEpoch.toNat < cutoff := by omega
      simp [keep, afterCutoff]
    have filteredQueue := congrArg (fun l => (l.filter keep).length) queue
    simp only [List.filter_append, List.length_append] at filteredQueue
    have addedNil : (exits.filterMap (·.entry)).filter keep = [] :=
      List.filter_eq_nil_iff.mpr fun entry member => by simp [addedAfter entry member]
    rw [addedNil, List.length_nil, Nat.add_zero] at filteredQueue
    have earlyCard : earlyPaid.card ≤
        (x.state.pendingPartialWithdrawals electra).data.toList.countP keep := by
      calc
        earlyPaid.card ≤ ((tail.partialsRemoved.filter keep).map (·.validatorIndex)).length :=
          List.toFinset_card_le _
        _ = (tail.partialsRemoved.filter keep).length := by simp
        _ ≤ ((x.state.pendingPartialWithdrawals electra).data.toList.filter keep).length := by
          omega
        _ = (x.state.pendingPartialWithdrawals electra).data.toList.countP keep :=
          (List.countP_eq_length_filter ..).symm
    have lateBound : latePaid.card ≤
        if cutoff ≤ horizon then
          (horizon + 1 - cutoff) * preset.SLOTS_PER_EPOCH.toNat *
            preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat
        else 0 := by
      have blocks := blocksFrom_le tail cutoff horizon endpoint positive
      have scaled := lateCard.trans (Nat.mul_le_mul_right _ blocks)
      by_cases reached : cutoff ≤ horizon
      · simpa [reached] using scaled
      · simpa [reached] using scaled
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add earlyCard lateBound)

end

end EthLib.Consensus.DirectSafety
