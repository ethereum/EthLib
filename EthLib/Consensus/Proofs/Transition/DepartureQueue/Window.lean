module

public import EthLib.Consensus.Proofs.Transition.DepartureQueue.Charges
public import EthLib.Consensus.Proofs.Transition.DepartureQueue.Sites
public import EthLib.Consensus.Proofs.Transition.DepartureQueue.PreElectra
public import EthLib.Consensus.Proofs.Transition.FfgStake
import EthLib.Consensus.Proofs.Transition.FfgJustification
import EthLib.Consensus.Proofs.Transition.ValidatorCaps
import EthLib.Consensus.Proofs.Transition.Totality.Rewards
-- The proofs use the private indexed traces and the counts of partial withdrawals.
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Sites
-- The proofs use the private cohort bounds for the part of a run before Electra.
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.PreElectra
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

The charges of a run fit the capacity of the departure queues.

From Electra the charges at one exit epoch fit one churn and one straddling call per queue.

Before Gloas they bound the stake behind the churn term of a justification step.

Most bounds assume a fork before Gloas; the bounds with caller caps hold at every fork.

A run reaches Gloas only across the first slot of its fork epoch.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Index uniqueness turns matching tagged calls into an injection of charges into calls. -/
private theorem departureCharges_inject {charges : List DepartureCharge}
    {calls : List (IndexedDepartureCall preset config)}
    -- No two charges have the same registry position.
    (unique : (charges.map (·.index)).Nodup)
    -- Each charge has a call in `calls`.
    (matched : ∀ charge ∈ charges, ∃ called ∈ calls,
      -- That call has the registry position of the charge.
      called.index = some charge.index ∧
      -- It has the exit epoch of the charge.
      called.call.epoch.toNat = charge.epoch ∧
      -- It has the amount of the charge.
      called.call.amount.toNat = charge.amount) :
    -- Some map sends the positions of the charges to positions of the calls.
    ∃ injection : Fin charges.length → Fin calls.length,
      -- The map is injective.
      Function.Injective injection ∧
      -- Each charge goes to a call with its registry position.
      ∀ i, (calls[injection i]).index = some charges[i].index ∧
        -- That call has the exit epoch of the charge.
        (calls[injection i]).call.epoch.toNat = charges[i].epoch ∧
        -- That call has the amount of the charge.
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

/-- An injection preserving completion epochs bounds each filtered charge sum by call weights. -/
private theorem departureCharges_le_weights {charges : List DepartureCharge}
    {calls : List (IndexedDepartureCall preset config)}
    -- No two charges have the same registry position.
    (unique : (charges.map (·.index)).Nodup)
    -- Each charge has a call in `calls`.
    (matched : ∀ charge ∈ charges, ∃ called ∈ calls,
      -- That call has the registry position of the charge.
      called.index = some charge.index ∧
      -- It has the exit epoch of the charge.
      called.call.epoch.toNat = charge.epoch ∧
      -- It has the amount of the charge.
      called.call.amount.toNat = charge.amount)
    -- A condition on exit epochs, and a weight for each call.
    (keep : Nat → Prop) [DecidablePred keep] (weight : IndexedDepartureCall preset config → Nat)
    -- Each call weighs at least the amount of each charge that it matches.
    (covers : ∀ called ∈ calls, ∀ charge ∈ charges, called.index = some charge.index →
      called.call.amount.toNat = charge.amount → charge.amount ≤ weight called) :
    -- The charges whose exit epoch meets the condition sum to at most a bound.
    ((charges.filter fun c => keep c.epoch).map (·.amount)).sum ≤
      -- The bound is the weights of the calls whose exit epoch meets it.
      ((calls.filter fun c => keep c.call.epoch.toNat).map weight).sum := by
  classical
  obtain ⟨injection, injective, paired⟩ := departureCharges_inject unique matched
  have bound := Finset.sum_le_sum_of_injOn
    (f := fun i : Fin charges.length => if keep charges[i].epoch then charges[i].amount else 0)
    (g := fun j : Fin calls.length =>
      if keep calls[j].call.epoch.toNat then weight calls[j] else 0)
    (s := Finset.univ) (t := Finset.univ) injection
    (fun _ _ _ _ same => injective same) (by simp)
    (fun i _ => by
      rw [(paired i).2.1]
      split
      · exact covers _ (List.getElem_mem _) _ (List.getElem_mem _) (paired i).1 (paired i).2.2
      · exact Nat.le_refl _)
    (fun _ _ _ => Nat.zero_le _)
  have sums {α : Type} (xs : List α) (epoch : α → Nat) (amount : α → Nat) :
      (∑ i : Fin xs.length, if keep (epoch xs[i]) then amount xs[i] else 0) =
        ((xs.filter fun x => keep (epoch x)).map amount).sum := by
    rw [← List.sum_ofFn]
    change (List.ofFn (fun i : Fin xs.length =>
      if keep (epoch xs[i.val]) then amount xs[i.val] else 0)).sum = _
    rw [List.ofFn_getElem_eq_map xs (fun x => if keep (epoch x) then amount x else 0)]
    exact Base.sum_map_ite_eq_sum_filter (fun x => keep (epoch x)) amount xs
  rw [sums charges (·.epoch) (·.amount),
    sums calls (fun c => c.call.epoch.toNat) weight] at bound
  exact bound

/-- An injection preserving amounts and completion epochs bounds every filtered charge sum. -/
private theorem departureCharges_le_calls {charges : List DepartureCharge}
    {calls : List (IndexedDepartureCall preset config)} (unique : (charges.map (·.index)).Nodup)
    (matched : ∀ charge ∈ charges, ∃ called ∈ calls,
      called.index = some charge.index ∧ called.call.epoch.toNat = charge.epoch ∧
      called.call.amount.toNat = charge.amount) (high : Nat) :
    ((charges.filter fun c => c.epoch ≤ high).map (·.amount)).sum ≤
      ((calls.filter fun c => c.call.epoch.toNat ≤ high).map fun c => c.call.amount.toNat).sum :=
  departureCharges_le_weights unique matched (· ≤ high) (fun c => c.call.amount.toNat)
    (fun _ _ _ _ _ same => Nat.le_of_eq same.symm)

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
    -- A run from `x` to `y`.
    (tail : Run config checks x y)
    -- The run starts at Electra or later.
    (electra : .pectra ≤ x.fork) (within : PqUncrossed x.fork y.fork)
    -- A last epoch `high`, a cap `cap` on the consolidation churn and `exitCap` on the exit churn.
    (high cap exitCap : Nat)
    -- Each step of the run starts with registry positions that fit 64 bits.
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    -- Each step of the run starts with an exit churn limit of at most `exitCap`.
    (exitSteps : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ExitRateBelow config exitCap u.state)
    -- Each state that queues a consolidation has a consolidation churn limit of at most `cap`.
    (rates : ∀ site ∈ tail.consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap) :
    -- Some queue calls witness the run.
    ∃ calls : List (IndexedDepartureCall preset config),
      -- Each charge of the run has a call in `calls`.
      (∀ charge ∈ tail.departureCharges, ∃ called ∈ calls,
        -- That call has the registry position of the charge.
        called.index = some charge.index ∧
          -- It has the exit epoch of the charge.
          called.call.epoch.toNat = charge.epoch ∧
          -- It has the amount of the charge.
          called.call.amount.toNat = charge.amount) ∧
      -- If `y` is at Electra or later, the run reads as many queue entries as it counts.
      (∀ targetElectra : .pectra ≤ y.fork,
        tail.partialsRemoved.length = tail.partialsTaken ∧
        -- The entries read, then the queue of `y`, are the queue of `x`, then the entries queued.
        tail.partialsRemoved ++ (y.state.pendingPartialWithdrawals targetElectra).data.toList =
          (x.state.pendingPartialWithdrawals electra).data.toList ++
            calls.filterMap (·.entry)) ∧
      -- The amounts read are at most the queue of `x` plus the calls with no index.
      (tail.partialsRemoved.map (·.amount.toNat)).sum ≤
        ((x.state.pendingPartialWithdrawals electra).data.toList.map (·.amount.toNat)).sum +
          ((calls.filter (·.index.isNone)).map (·.call.amount.toNat)).sum ∧
      -- The calls that exit by `high + 1` spend at most a bound.
      ((calls.filter fun c => c.call.epoch.toNat ≤ high + 1).map
          fun c => c.call.amount.toNat).sum ≤
        -- The bound has the exit churn left in `x`, if its epoch is at most `high + 1`.
        (if (x.state.earliestExitEpoch electra).toNat ≤ high + 1 then
          (x.state.exitBalanceToConsume electra).toNat else 0) +
        -- It has the consolidation churn left in `x`, if its epoch is at most `high + 1`.
        (if (x.state.earliestConsolidationEpoch electra).toNat ≤ high + 1 then
          (x.state.consolidationBalanceToConsume electra).toNat else 0) +
        -- It has `exitCap` for each epoch to `high + 1` from the later of now and the exit epoch.
        (high + 2 - max (getCurrentEpoch x.state).toNat
          (x.state.earliestExitEpoch electra).toNat) *
          exitCap +
        -- It has `cap` for each such epoch from the later of now and the consolidation epoch.
        (high + 2 - max (getCurrentEpoch x.state).toNat
          (x.state.earliestConsolidationEpoch electra).toNat) * cap := by
  have targetElectra := Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)
  obtain ⟨exits, consolidations, firsts, matched, exitTrace, consolidationTrace,
    exitRates, consolidationRates, -, entries, bound, queue⟩ :=
    run_indexedTrace_sites_cap tail electra targetElectra within cap exitCap indexable exitSteps
      rates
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

/-- Before Gloas, the exit churn at the start of each step of a run is at most its cap. -/
theorem _root_.EthLib.Consensus.Run.exitChurn_le_of_lt_glamsterdam {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (early : y.fork < .glamsterdam) :
    ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w), tail.Contains step →
      ∀ rate : Gwei, exitChurnLimitAtFork config u.state = .ok rate →
        rate.toNat ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat :=
  fun {u _} _ contained =>
    let ⟨_, _, _, uEarly, _⟩ := Apriori.Internal.Run.contains_step_facts contained early
    ExitRateBelow.of_max uEarly u.state

/-- The exit-queue calls of a run from Electra, and their spending in a window, before Gloas. -/
private theorem exit_calls_le_window_electra {x y : ForkedBeaconState preset}
    -- A run from `x` to `y`.
    (tail : Run config checks x y)
    -- The run starts at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- The run ends at a fork before Gloas.
    (early : y.fork < .glamsterdam)
    -- A last epoch `high` and a cap `cap` on the consolidation churn.
    (high cap : Nat)
    -- Each state that queues a consolidation has a consolidation churn limit of at most `cap`.
    (rates : ∀ site ∈ tail.consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap) :
    -- Some calls witness the run, each with a registry index, or none for a partial withdrawal.
    ∃ calls : List (IndexedDepartureCall preset config),
      -- Each departure charge is a call with its index, its exit epoch and its amount.
      (∀ charge ∈ tail.departureCharges, ∃ called ∈ calls,
        called.index = some charge.index ∧ called.call.epoch.toNat = charge.epoch ∧
          called.call.amount.toNat = charge.amount) ∧
      -- If `y` is at Electra or later, the run reads as many queue entries as it counts.
      (∀ targetElectra : .pectra ≤ y.fork,
        tail.partialsRemoved.length = tail.partialsTaken ∧
        -- The blocks of the run read entries from the front of the queue of partial withdrawals.
        tail.partialsRemoved ++ (y.state.pendingPartialWithdrawals targetElectra).data.toList =
          -- Those entries, then the queue at `y`, are the queue at `x`, then the call entries.
          (x.state.pendingPartialWithdrawals electra).data.toList ++
            -- A call with no index queues its amount, withdrawable from its epoch plus the delay.
            calls.filterMap (·.entry)) ∧
      -- The amounts read, each pending at `x` or a call's own entry, are at most these two sums.
      (tail.partialsRemoved.map (·.amount.toNat)).sum ≤
        -- The first term sums the amounts of the queue of partial withdrawals at `x`.
        ((x.state.pendingPartialWithdrawals electra).data.toList.map (·.amount.toNat)).sum +
          -- The second term sums the amounts of the calls with no index.
          ((calls.filter (·.index.isNone)).map (·.call.amount.toNat)).sum ∧
      -- The calls with an epoch at most `high + 1`, partial withdrawals too, spend at most a bound.
      ((calls.filter fun c => c.call.epoch.toNat ≤ high + 1).map
          fun c => c.call.amount.toNat).sum ≤
        -- The bound has the exit churn left in `x`, if its epoch is at most `high + 1`.
        (if (x.state.earliestExitEpoch electra).toNat ≤ high + 1 then
          (x.state.exitBalanceToConsume electra).toNat else 0) +
        -- It has the consolidation churn left in `x`, if its epoch is at most `high + 1`.
        (if (x.state.earliestConsolidationEpoch electra).toNat ≤ high + 1 then
          (x.state.consolidationBalanceToConsume electra).toNat else 0) +
        -- It has a churn for each epoch to `high + 1` from the later of now and the exit epoch.
        (high + 2 - max (getCurrentEpoch x.state).toNat
          (x.state.earliestExitEpoch electra).toNat) *
          -- That churn is `MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT`.
          config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat +
        -- It has `cap` for each such epoch from the later of now and the consolidation epoch.
        (high + 2 - max (getCurrentEpoch x.state).toNat
          (x.state.earliestConsolidationEpoch electra).toNat) * cap :=
  exit_calls_le_window_electra_cap tail electra (.of_lt_pq (Nat.lt_trans early (by decide)))
    high cap _
    (tail.steps_indexable
      (BeaconState.RegistryWithinLimit.indexable (y.state.validators.size_le early)))
    (tail.exitChurn_le_of_lt_glamsterdam early) rates

/-- Post-Electra departures spend only carry-in capacity and eligible epochs in the window. -/
theorem departure_charges_le_window_electra_cap {x y : ForkedBeaconState preset}
    -- A run from `x` to `y`.
    (tail : Run config checks x y)
    -- The run starts at Electra or later.
    (electra : .pectra ≤ x.fork) (within : PqUncrossed x.fork y.fork)
    -- A last epoch `high`, a cap `cap` on the consolidation churn and `exitCap` on the exit churn.
    (high cap exitCap : Nat)
    -- Each step of the run starts with registry positions that fit 64 bits.
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    -- Each step of the run starts with an exit churn limit of at most `exitCap`.
    (exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap)
    -- Each state that queues a consolidation has a consolidation churn limit of at most `cap`.
    (rates : ∀ site ∈ tail.consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap) :
    -- The charges of the run with an exit epoch by `high + 1` sum to at most a bound.
    ((tail.departureCharges.filter fun c => c.epoch ≤ high + 1).map (·.amount)).sum ≤
      -- The bound has the exit churn left in `x`, if its epoch is at most `high + 1`.
      (if (x.state.earliestExitEpoch electra).toNat ≤ high + 1 then
        (x.state.exitBalanceToConsume electra).toNat else 0) +
      -- It has the consolidation churn left in `x`, if its epoch is at most `high + 1`.
      (if (x.state.earliestConsolidationEpoch electra).toNat ≤ high + 1 then
        (x.state.consolidationBalanceToConsume electra).toNat else 0) +
      -- It has `exitCap` for each epoch to `high + 1` from the later of now and the exit epoch.
      (high + 2 - max (getCurrentEpoch x.state).toNat (x.state.earliestExitEpoch electra).toNat) *
        exitCap +
      -- It has `cap` for each such epoch from the later of now and the consolidation epoch.
      (high + 2 - max (getCurrentEpoch x.state).toNat
        (x.state.earliestConsolidationEpoch electra).toNat) * cap := by
  obtain ⟨calls, matched, -, -, bound⟩ :=
    exit_calls_le_window_electra_cap tail electra within high cap exitCap indexable exitRates
      rates
  exact (departureCharges_le_calls (departureCharges_run_indices tail) matched (high + 1)).trans
    bound

/-- From Electra, the charges of a run at one exit epoch are at most a term per queue. -/
theorem departure_charges_at_epoch_le {x y : ForkedBeaconState preset}
    -- A run from `x` to `y`.
    (tail : Run config checks x y)
    -- The run starts at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- An exit epoch `target`, the churn caps `cap` and `exitCap`, and a charge bound `big`.
    (target cap exitCap big : Nat)
    -- Each step of the run starts with registry positions that fit 64 bits.
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    -- Each step of the run starts with an exit churn limit of at most `exitCap`.
    (exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap)
    -- Each state that queues a consolidation has a consolidation churn limit of at most `cap`.
    (rates : ∀ site ∈ tail.consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap)
    -- Each charge of the run is at most `big`.
    (bounded : ∀ charge ∈ tail.departureCharges, charge.amount ≤ big)
    (within : PqUncrossed x.fork y.fork) :
    -- The charges of the run at the exit epoch `target` sum to at most a term per queue.
    ((tail.departureCharges.filter fun c => c.epoch = target).map (·.amount)).sum ≤
      -- An exit queue of `x` before `target` adds `exitCap`, and `big` for a straddling call.
      (if (x.state.earliestExitEpoch electra).toNat < target then exitCap + big
        -- If it is at `target`, it adds the churn left there, and past `target` it adds nothing.
        else if (x.state.earliestExitEpoch electra).toNat = target then
          (x.state.exitBalanceToConsume electra).toNat else 0) +
      -- The consolidation queue does the same with `cap` and its own churn left.
      (if (x.state.earliestConsolidationEpoch electra).toNat < target then cap + big
        else if (x.state.earliestConsolidationEpoch electra).toNat = target then
          (x.state.consolidationBalanceToConsume electra).toNat else 0) := by
  have targetElectra := Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)
  obtain ⟨exits, consolidations, -, matched, exitTrace, consolidationTrace,
    exitCallRates, consolidationRates, -⟩ :=
    run_indexedTrace_sites_cap tail electra targetElectra within cap exitCap indexable exitRates
      rates
  -- Each call weighs its amount, cut at `big`; a charged call weighs its whole amount.
  let weight (called : IndexedDepartureCall preset config) := min called.call.amount.toNat big
  have charged := departureCharges_le_weights (departureCharges_run_indices tail) matched
    (· = target) weight (fun _ _ charge member _ same => by
      have := bounded charge member
      simp only [weight]
      omega)
  -- Each queue's calls at the epoch then fit the potential of its trace.
  have queueBound {calls : List (IndexedDepartureCall preset config)} {first last : Epoch}
      {available left : Gwei}
      (trace : DepartureQueueTrace first available (calls.map (·.call)) last left) (cap : Nat)
      (rates : ∀ called ∈ calls, called.call.rate.toNat ≤ cap) :
      ((calls.filter fun called => called.call.epoch.toNat = target).map weight).sum ≤
        if first.toNat < target then cap + big
        else if first.toNat = target then available.toNat else 0 := by
    have bound := DepartureQueueTrace.epoch_le_weighted target cap big
      (calls.map fun called => (called.call, weight called))
      (by simpa only [List.map_map, Function.comp_def] using trace)
      (by
        intro item member
        obtain ⟨called, present, rfl⟩ := List.mem_map.mp member
        exact ⟨rates called present, Nat.min_le_left _ _, Nat.min_le_right _ _⟩)
    simpa only [List.filter_map, List.map_map, Function.comp_def] using bound
  have exitBound := queueBound exitTrace exitCap exitCallRates
  have consolidationBound := queueBound consolidationTrace cap consolidationRates
  simp only [List.filter_append, List.map_append, List.sum_append] at charged
  omega

/-- Before Gloas, a step charges each departure at an exit epoch no earlier than its input epoch.

It is the bound of the run of that step alone, which is a seed lookahead later. -/
theorem departureCharges_epoch_ge {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (early : y.fork < .glamsterdam)
    (charge : DepartureCharge) (member : charge ∈ step.departureCharges) :
    (getCurrentEpoch x.state).toNat ≤ charge.epoch := by
  have := Run.departureCharges_epoch_ge_start_of_lt_glamsterdam (Run.nil.snoc step) early charge
    (by simpa [Run.departureCharges] using member)
  omega

/-- The orders on the churn constants under which no churn of Electra exceeds its Gloas form.

The Gloas exit and consolidation quotients are not zero and at most the Electra quotient.

The least Electra churn is at most the cap of the activation and exit churn.

So the exit churn and the consolidation churn of a total do not drop across the Gloas fork. -/
structure GloasChurnOrder (config : Config) : Prop where
  /-- The quotient of the Gloas exit churn is not zero. -/
  exitQuotient : config.CHURN_LIMIT_QUOTIENT_GLOAS ≠ 0
  /-- The quotient of the Gloas exit churn is at most the quotient of the Electra churn. -/
  exitShare : config.CHURN_LIMIT_QUOTIENT_GLOAS ≤ config.CHURN_LIMIT_QUOTIENT
  /-- The quotient of the Gloas consolidation churn is not zero. -/
  consolidationQuotient : config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT ≠ 0
  /-- The quotient of the Gloas consolidation churn is at most the quotient of the Electra churn. -/
  consolidationShare : config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT ≤ config.CHURN_LIMIT_QUOTIENT
  /-- The least Electra churn is at most the cap of the activation and exit churn. -/
  floor : config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA ≤
    config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT

/-- The mainnet configuration orders its churn constants. -/
theorem GloasChurnOrder.mainnet : GloasChurnOrder Config.mainnet :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- The minimal configuration orders its churn constants. -/
theorem GloasChurnOrder.minimal : GloasChurnOrder Config.minimal :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Rounding down to a multiple keeps the order of two amounts. -/
private theorem round_le_round {low high increment : Nat} (le : low ≤ high) :
    low - low % increment ≤ high - high % increment := by
  have lowSplit := Nat.div_add_mod low increment
  have highSplit := Nat.div_add_mod high increment
  have multiples : increment * (low / increment) ≤ increment * (high / increment) :=
    Nat.mul_le_mul_left _ (Nat.div_le_div_right le)
  omega

/-- A nonzero quotient has a positive value. -/
private theorem toNat_pos_of_ne {quotient : UInt64} (nonzero : quotient ≠ 0) :
    0 < quotient.toNat :=
  Nat.pos_of_ne_zero fun zero => nonzero (UInt64.toNat_inj.mp (by simpa using zero))

/-- The exit churn of a total does not drop at a later fork.

Across the Gloas fork it needs the order on the churn constants. -/
theorem exitChurnLimitAtFork_le_of_forks {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (forks : f ≤ h)
    (order : f < .glamsterdam → .glamsterdam ≤ h → GloasChurnOrder config)
    (total : getTotalActiveBalance t = getTotalActiveBalance s) {rate : Gwei}
    (computed : exitChurnLimitAtFork config s = .ok rate) :
    ∃ later : Gwei, exitChurnLimitAtFork config t = .ok later ∧ rate.toNat ≤ later.toNat := by
  by_cases late : .glamsterdam ≤ f
  · -- Both forks are from Gloas, so both churns read the same total by the same rule.
    have targetLate : .glamsterdam ≤ h := Nat.le_trans late forks
    refine ⟨rate, ?_, Nat.le_refl _⟩
    rw [← computed]
    simp only [exitChurnLimitAtFork, late, targetLate, ↓reduceIte, getExitChurnLimit, total]
  by_cases targetLate : .glamsterdam ≤ h
  · -- The Electra churn is at most its uncapped form, whose quotient is the larger one.
    have ordered := order (Nat.lt_of_not_ge late) targetLate
    simp only [exitChurnLimitAtFork, late, ↓reduceIte, getActivationExitChurnLimit, bind_ok_iff,
      pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨whole, wholeOk, rfl⟩ := computed
    obtain ⟨sum, sumOk, -, rounded⟩ := getBalanceChurnLimit_ok_iff.mp wholeOk
    -- The churn of the earlier fork is computed, so the increment is not zero.
    have later := (roundToIncrement_ok_iff (amount := max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
      (sum / config.CHURN_LIMIT_QUOTIENT_GLOAS))).mpr ⟨(roundToIncrement_ok_iff.mp rounded).1, rfl⟩
    refine ⟨_, (ite_eq_left targetLate).trans (getExitChurnLimit_ok_iff.mpr
      ⟨sum, total.trans sumOk, ordered.exitQuotient, later⟩), ?_⟩
    rw [UInt64.toNat_min, toNat_roundToIncrement rounded, toNat_roundToIncrement later,
      UInt64.toNat_max, UInt64.toNat_max, UInt64.toNat_div, UInt64.toNat_div]
    exact Nat.le_trans (Nat.min_le_right _ _) (round_le_round (max_le_max_left _
      (Nat.div_le_div_left (UInt64.le_iff_toNat_le.mp ordered.exitShare)
        (toNat_pos_of_ne ordered.exitQuotient))))
  · -- Both forks are before Gloas, so both churns read the same total by the same rule.
    refine ⟨rate, ?_, Nat.le_refl _⟩
    rw [← computed]
    simp only [exitChurnLimitAtFork, late, targetLate, ↓reduceIte, getActivationExitChurnLimit,
      getBalanceChurnLimit, total]

/-- The consolidation churn of a total does not drop at a later fork.

Across the Gloas fork it needs the order on the churn constants. -/
theorem consolidationChurnLimit_le_of_forks {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (forks : f ≤ h)
    (order : f < .glamsterdam → .glamsterdam ≤ h → GloasChurnOrder config)
    (total : getTotalActiveBalance t = getTotalActiveBalance s) {rate : Gwei}
    (computed : getConsolidationChurnLimit config s = .ok rate) :
    ∃ later : Gwei, getConsolidationChurnLimit config t = .ok later ∧
      rate.toNat ≤ later.toNat := by
  by_cases late : .glamsterdam ≤ f
  · -- Both forks are from Gloas, so both churns read the same total by the same rule.
    have targetLate : .glamsterdam ≤ h := Nat.le_trans late forks
    refine ⟨rate, ?_, Nat.le_refl _⟩
    rw [← computed]
    simp only [getConsolidationChurnLimit, late, targetLate, ↓reduceIte, total]
  by_cases targetLate : .glamsterdam ≤ h
  · have ordered := order (Nat.lt_of_not_ge late) targetLate
    have wholeOk : ∃ whole, getBalanceChurnLimit config s = .ok whole := by
      simp only [getConsolidationChurnLimit, late, ↓reduceIte, bind_ok_iff] at computed
      obtain ⟨whole, wholeOk, -⟩ := computed
      exact ⟨whole, wholeOk⟩
    obtain ⟨whole, wholeOk⟩ := wholeOk
    have exitOk : getActivationExitChurnLimit config s =
        .ok (min config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT whole) := by
      simp [getActivationExitChurnLimit, wholeOk, bind, Except.bind, pure, Except.pure]
    -- In Electra the consolidation churn is the balance churn less the activation and exit churn.
    have parts := getConsolidationChurnLimit_add (Nat.lt_of_not_ge late) computed exitOk wholeOk
    obtain ⟨sum, sumOk, -, wholeRounded⟩ := getBalanceChurnLimit_ok_iff.mp wholeOk
    -- The churn of the earlier fork is computed, so the increment is not zero.
    have later := (roundToIncrement_ok_iff
      (amount := sum / config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT)).mpr
        ⟨(roundToIncrement_ok_iff.mp wholeRounded).1, rfl⟩
    refine ⟨_, (getConsolidationChurnLimit_ok_iff_of_gloas targetLate).mpr
      ⟨sum, total.trans sumOk, ordered.consolidationQuotient, later⟩, ?_⟩
    -- A positive Electra consolidation churn needs a balance churn above the cap.
    --
    -- That balance churn is above the least churn, so it is the rounded share of the total.
    have floor := UInt64.le_iff_toNat_le.mp ordered.floor
    have shares := round_le_round (increment := preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
      (Nat.div_le_div_left (a := sum.toNat)
        (UInt64.le_iff_toNat_le.mp ordered.consolidationShare)
        (toNat_pos_of_ne ordered.consolidationQuotient))
    rw [UInt64.toNat_min, toNat_roundToIncrement wholeRounded, UInt64.toNat_max,
      UInt64.toNat_div] at parts
    rw [toNat_roundToIncrement later, UInt64.toNat_div]
    have rounded := Nat.mod_le (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
      (sum.toNat / config.CHURN_LIMIT_QUOTIENT.toNat)) preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    rcases Nat.le_total config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
      (sum.toNat / config.CHURN_LIMIT_QUOTIENT.toNat) with low | high
    · rw [Nat.max_eq_right low] at parts rounded
      omega
    · rw [Nat.max_eq_left high] at parts rounded
      omega
  · -- Both forks are before Gloas, so both churns read the same total by the same rule.
    refine ⟨rate, ?_, Nat.le_refl _⟩
    rw [← computed]
    simp only [getConsolidationChurnLimit, late, targetLate, ↓reduceIte,
      getActivationExitChurnLimit, getBalanceChurnLimit, total]

/-- A run with a departure charge has a first step. -/
private theorem Run.first_step {v y : ForkedBeaconState preset} (post : Run config checks v y) :
    (∃ (w : ForkedBeaconState preset) (first : Step config checks v w), post.Contains first) ∨
      post.departureCharges = [] := by
  suffices strong : (∃ (w : ForkedBeaconState preset) (first : Step config checks v w),
      post.Contains first) ∨ (post.departureCharges = [] ∧
        ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
          ¬ post.Contains step) from strong.imp id And.left
  induction post with
  | nil => exact .inr ⟨rfl, fun _ member => nomatch member⟩
  | snoc pre step ih =>
    rcases ih with ⟨w, first, contained⟩ | ⟨-, none⟩
    · exact .inl ⟨w, first, .earlier contained step⟩
    · cases pre with
      | nil => exact .inl ⟨_, step, .last .nil step⟩
      | snoc pre last => exact absurd (.last pre last) (none last)

/-- A queue that opens after `epoch` and carries at most `rate` spends at most `rate` per epoch.

The epochs count from `epoch` to `high + 1`. -/
private theorem carry_window_le {epoch start carry rate : Nat} (high : Nat)
    (later : epoch < start) (fits : carry ≤ rate) :
    (if start ≤ high + 1 then carry else 0) + (high + 2 - max epoch start) * rate ≤
      (high + 2 - epoch) * rate := by
  split
  · have count : high + 2 - max epoch start + 1 ≤ high + 2 - epoch := by omega
    calc carry + (high + 2 - max epoch start) * rate
        ≤ rate + (high + 2 - max epoch start) * rate := Nat.add_le_add_right fits _
      _ = (high + 2 - max epoch start + 1) * rate := by rw [Nat.succ_mul, Nat.add_comm]
      _ ≤ (high + 2 - epoch) * rate := Nat.mul_le_mul_right _ count
  · have none : high + 2 - max epoch start = 0 := by omega
    rw [none, Nat.zero_mul, Nat.zero_add]
    exact Nat.zero_le _

/-- Both departure queues open after the current epoch and carry at most one epoch of churn. -/
private structure InitializedDepartureQueues (s : ForkedBeaconState preset)
    (electra : .pectra ≤ s.fork) : Prop where
  exitLater : (getCurrentEpoch s.state).toNat < (s.state.earliestExitEpoch electra).toNat
  exitCarry : ∃ rate : Gwei, exitChurnLimitAtFork config s.state = .ok rate ∧
    (s.state.exitBalanceToConsume electra).toNat ≤ rate.toNat
  consolidationLater :
    (getCurrentEpoch s.state).toNat < (s.state.earliestConsolidationEpoch electra).toNat
  consolidationCarry : ∃ rate : Gwei, getConsolidationChurnLimit config s.state = .ok rate ∧
    (s.state.consolidationBalanceToConsume electra).toNat ≤ rate.toNat

private theorem initialized_electra {s : BeaconState preset .dencun}
    {t : BeaconState preset .pectra} (ok : upgradeToElectra config s = .ok t) :
    InitializedDepartureQueues (config := config) ⟨.pectra, t⟩
      (show Fork.pectra ≤ .pectra from Nat.le_refl _) := by
  obtain ⟨epoch, _, exitRate, consolidationRate⟩ := electra_crossing_queues ok
  obtain ⟨exitLater, consolidationLater⟩ := electra_departure_epochs ok
  refine ⟨?_, ⟨_, exitRate, Nat.le_refl _⟩, ?_, ⟨_, consolidationRate, Nat.le_refl _⟩⟩
  · rw [epoch]
    exact exitLater
  · rw [epoch]
    exact consolidationLater

private theorem initialized_upgrades {s t : ForkedBeaconState preset}
    (electra : .pectra ≤ s.fork) (beforePq : t.fork < .pq)
    (order : .glamsterdam ≤ t.fork → GloasChurnOrder config)
    (ok : processUpgrades config checks s = .ok t) (targetElectra : .pectra ≤ t.fork)
    (initial : InitializedDepartureQueues (config := config) s electra) :
    InitializedDepartureQueues (config := config) t targetElectra := by
  obtain ⟨fields, data, _, _⟩ := upgrades_departureQueues electra (.inl beforePq) ok targetElectra
  have epoch : getCurrentEpoch t.state = getCurrentEpoch s.state := by
    simp only [getCurrentEpoch, processUpgrades_slot ok]
  have total := total_active_congr (ActiveKept.of_validators data _) epoch
    (by intro i _; simp only [effectiveAt, data])
  have forks := processUpgrades_fork_le ok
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
  -- The churns read the same total, and do not drop at the later fork.
  obtain ⟨exitRate, exitOk, exitFits⟩ := initial.exitCarry
  obtain ⟨exitLater, exitLaterOk, exitGrows⟩ :=
    exitChurnLimitAtFork_le_of_forks forks (fun _ gloas => order gloas) total exitOk
  obtain ⟨consolidationRate, consolidationOk, consolidationFits⟩ := initial.consolidationCarry
  obtain ⟨consolidationLater, consolidationLaterOk, consolidationGrows⟩ :=
    consolidationChurnLimit_le_of_forks forks (fun _ gloas => order gloas) total consolidationOk
  refine ⟨?_, ⟨exitLater, exitLaterOk, ?_⟩, ?_, ⟨consolidationLater, consolidationLaterOk, ?_⟩⟩
  · simpa only [epoch, exitEpoch] using initial.exitLater
  · rw [exitBalance]
    exact exitFits.trans exitGrows
  · simpa only [epoch, consolidationEpoch] using initial.consolidationLater
  · rw [consolidationBalance]
    exact consolidationFits.trans consolidationGrows

private theorem crossing_upgrades_initialized {s t : ForkedBeaconState preset}
    (before : s.fork < .pectra) (electra : .pectra ≤ t.fork) (beforePq : t.fork < .pq)
    (order : .glamsterdam ≤ t.fork → GloasChurnOrder config)
    (ok : processUpgrades config checks s = .ok t) :
    InitializedDepartureQueues (config := config) t electra := by
  fun_induction processUpgrades config checks s generalizing t with
  | case1 s due ih =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    by_cases stillBefore : next.val.fork < .pectra
    · exact ih next stillBefore electra beforePq order rest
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
      exact initialized_upgrades nextElectra beforePq order rest electra initial
  | case2 s notDue => cases ok; exact False.elim (Nat.not_lt_of_ge electra before)

private theorem crossing_initialized {s t : ForkedBeaconState preset}
    (step : Step config checks s t) (before : s.fork < .pectra)
    (electra : .pectra ≤ t.fork) (beforePq : t.fork < .pq)
    (order : .glamsterdam ≤ t.fork → GloasChurnOrder config) :
    InitializedDepartureQueues (config := config) t electra := by
  cases step with
  | block engine signed due ok => exact False.elim (Nat.not_lt_of_ge electra before)
  | slot ok =>
    obtain ⟨advanced, _, upgraded⟩ := bind_ok_iff.mp ok
    exact crossing_upgrades_initialized (s := ⟨s.fork, advanced⟩) before electra beforePq order
      upgraded

/-- From a state `v` whose queues are initialized, the charges fit the caps from `v`'s epoch. -/
private theorem initialized_charges_le_window {v y : ForkedBeaconState preset}
    -- A run from `v` to `y`.
    (post : Run config checks v y)
    -- The run starts at Electra or later.
    (electra : .pectra ≤ v.fork) (within : PqUncrossed v.fork y.fork)
    -- A last epoch `high`, a cap `exitCap` on the exit churn and `cap` on the consolidation churn.
    (high exitCap cap : Nat)
    -- Both queues of `v` open after its epoch and hold at most one churn of `v`.
    (initial : InitializedDepartureQueues (config := config) v electra)
    -- Each step of the run starts with registry positions that fit 64 bits.
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      post.Contains step → u.state.RegistryIndexable)
    -- Each step of the run starts with an exit churn limit of at most `exitCap`.
    (exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      post.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap)
    -- Each step of the run starts with a consolidation churn limit of at most `cap`.
    (rates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      post.Contains step → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ cap) :
    -- The charges with an exit epoch by `high + 1` sum to at most a bound.
    ((post.departureCharges.filter fun c => c.epoch ≤ high + 1).map (·.amount)).sum ≤
      -- The bound is `exitCap + cap` for each epoch from that of `v` to `high + 1`.
      (high + 2 - (getCurrentEpoch v.state).toNat) * (exitCap + cap) := by
  rcases Run.first_step post with ⟨w, first, contained⟩ | empty
  · -- The first step starts at `v`, so each carry is at most the cap of its queue.
    obtain ⟨exitRate, exitOk, exitFits⟩ := initial.exitCarry
    obtain ⟨consolidationRate, consolidationOk, consolidationFits⟩ := initial.consolidationCarry
    have bound := departure_charges_le_window_electra_cap post electra within high cap exitCap
      indexable exitRates (fun site member _ rate computed => by
        obtain ⟨_, _, step, stepIn, -, same⟩ := consolidationSite_rate_any_fork post site member
        exact rates step stepIn rate (same rate computed))
    have exits := carry_window_le high initial.exitLater
      (exitFits.trans (exitRates first contained exitRate exitOk))
    have consolidations := carry_window_le high initial.consolidationLater
      (consolidationFits.trans (rates first contained consolidationRate consolidationOk))
    rw [Nat.mul_add]
    omega
  · simp only [empty, List.filter_nil, List.map_nil, List.sum_nil]
    exact Nat.zero_le _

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
      simp only [upgradeDue, Config.nextConsensusFork, Option.any_some, Bool.and_eq_true,
        beq_iff_eq] at due
      have scheduled : getCurrentEpoch state = config.ELECTRA_FORK_EPOCH := by
        exact due.2
      rw [scheduled]
  | case2 s notDue => cases ok; exact initial

/-- The queues carry bounded capacity at the end `y` of a run from a state `x` after genesis. -/
theorem queueCarry_le_of_run {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from the genesis state `g`.
    (shared : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    -- A run from `x` to `y`, which starts at Electra or later.
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork)
    -- The state `y` is at a fork before Gloas.
    (early : y.fork < .glamsterdam)
    -- The state `y` is at Electra or later.
    (targetElectra : .pectra ≤ y.fork)
    -- A cap on the consolidation churn.
    (cap : Nat)
    -- Each state that queues a consolidation has a consolidation churn limit of at most `cap`.
    (rates : ∀ site ∈ tail.consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap) :
    -- The exit capacity at `y` is at most the largest per-epoch activation and exit churn.
    (y.state.exitBalanceToConsume targetElectra).toNat ≤
        config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat ∧
      -- The consolidation capacity at `y` is at most the larger of that at `x` and `cap`.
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
    have initial := crossing_initialized (config := config) step uBefore vElectra
      (Nat.lt_trans vEarly (by decide)) (fun gloas => absurd vEarly (Nat.not_lt_of_le gloas))
    obtain ⟨exits, -, -, -, exitTrace, -, exitRates, -⟩ :=
      run_indexedTrace_sites rest vElectra early targetElectra (2 ^ 64)
        (fun _ _ _ rate _ => (UInt64.toNat_lt rate).le)
    have bound := exitTrace.left_le config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat
      (fun call member => by
        obtain ⟨called, present, rfl⟩ := List.mem_map.mp member
        exact exitRates called present)
    obtain ⟨rate, rateOk, fits⟩ := initial.exitCarry
    have start := fits.trans (exitChurnLimitAtFork_le_cap vEarly rateOk)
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
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have slot := (frame_processBlock blockRun.processedOk).slot
      simpa only [getCurrentEpoch, slot] using previous

/-- The queues carry bounded capacity at the end `y` of a run from Electra, at every fork. -/
theorem queueCarry_le_of_tail {x y : ForkedBeaconState preset}
    -- A run from `x` to `y`, which starts at Electra or later.
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork) (within : PqUncrossed x.fork y.fork)
    -- A cap `cap` on the consolidation churn and a cap `exitCap` on the exit churn.
    (cap exitCap : Nat)
    -- Each step of the run starts with registry positions that fit 64 bits.
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    -- Each step of the run starts with an exit churn limit of at most `exitCap`.
    (exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap)
    -- Each state that queues a consolidation has a consolidation churn limit of at most `cap`.
    (rates : ∀ site ∈ tail.consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap) :
    -- The exit capacity at `y` is at most the larger of that at `x` and `exitCap`.
    (y.state.exitBalanceToConsume
        (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps))).toNat ≤
        max (x.state.exitBalanceToConsume electra).toNat exitCap ∧
      -- The consolidation capacity at `y` is at most the larger of that at `x` and `cap`.
      (y.state.consolidationBalanceToConsume
        (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps))).toNat ≤
        max (x.state.consolidationBalanceToConsume electra).toNat cap := by
  obtain ⟨exits, consolidations, -, -, exitTrace, consolidationTrace, exitCalls,
    consolidationCalls, -⟩ :=
    run_indexedTrace_sites_cap tail electra
      (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)) within cap exitCap indexable
      (fun step contained => exitRates step contained) rates
  refine ⟨exitTrace.left_le exitCap fun call member => ?_,
    consolidationTrace.left_le cap fun call member => ?_⟩
  · obtain ⟨called, present, rfl⟩ := List.mem_map.mp member
    exact exitCalls called present
  · obtain ⟨called, present, rfl⟩ := List.mem_map.mp member
    exact consolidationCalls called present

/-- From before Gloas, the upgrades of a slot reach Gloas only at the first slot of its fork epoch.
-/
private theorem upgrades_gloas_slot {s t : ForkedBeaconState preset}
    (ok : processUpgrades config checks s = .ok t) (before : s.fork < .glamsterdam)
    (after : .glamsterdam ≤ t.fork) :
    s.state.slot.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 ∧
      (getCurrentEpoch s.state).toNat = config.GLOAS_FORK_EPOCH.toNat := by
  fun_induction processUpgrades config checks s generalizing t with
  | case1 s due ih =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    have slot := (upgradeFrame_upgradeNext nextOk).slot
    have epoch : getCurrentEpoch next.val.state = getCurrentEpoch s.state := by
      simp only [getCurrentEpoch, slot]
    by_cases nextBefore : next.val.fork < .glamsterdam
    · rw [← slot, ← epoch]
      exact ih next rest nextBefore after
    -- The upgrade into Gloas is the one from Fulu, due at the first slot of the Gloas fork epoch.
    have named := upgradeNext_fork nextOk
    have nextAfter : .glamsterdam ≤ next.val.fork := Nat.le_of_not_lt nextBefore
    obtain ⟨fork, state⟩ := s
    cases fork
    all_goals simp only [Config.nextConsensusFork, Option.map_some, Option.map_none, reduceCtorEq,
      Option.some.injEq] at named
    case fusaka =>
      simp only [upgradeDue, Config.nextConsensusFork, Option.any_some, Bool.and_eq_true,
        beq_iff_eq] at due
      obtain ⟨first, scheduled⟩ := due
      refine ⟨?_, ?_⟩
      · rw [← UInt64.toNat_mod, first]
        rfl
      · simp only [getCurrentEpoch, scheduled]
    -- Every other consensus fork moves to a fork before Gloas, or is not before Gloas.
    all_goals first
      | exact absurd before (Nat.lt_irrefl _)
      | (dsimp only at before; exact absurd before (by decide))
      | (rw [← named] at nextAfter
         exact absurd nextAfter (by decide))
  | case2 s notDue =>
    cases ok
    exact absurd after (Nat.not_le_of_lt before)

/-- A run from before Gloas that reaches Gloas starts before its fork epoch and ends at or after.
-/
theorem epoch_lt_gloas_of_run {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (before : x.fork < .glamsterdam) (after : .glamsterdam ≤ y.fork) :
    (getCurrentEpoch x.state).toNat < config.GLOAS_FORK_EPOCH.toNat ∧
      config.GLOAS_FORK_EPOCH.toNat ≤ (getCurrentEpoch y.state).toNat := by
  induction tail with
  | nil => exact absurd after (Nat.not_le_of_lt before)
  | @snoc middle last pre step ih =>
    have later := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
    by_cases reached : .glamsterdam ≤ middle.fork
    · obtain ⟨first, second⟩ := ih reached
      exact ⟨first, second.trans later⟩
    cases step with
    | block engine signed due ok => exact absurd after reached
    | slot ok =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
      obtain ⟨first, epoch⟩ := upgrades_gloas_slot upgraded (Nat.lt_of_not_le reached) after
      have moved := advanceSlot_slot advancedOk
      have kept := processUpgrades_slot upgraded
      have start := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
      simp only [getCurrentEpoch_toNat] at epoch first start ⊢
      rw [kept]
      refine ⟨?_, Nat.le_of_eq epoch.symm⟩
      -- The slot before the first slot of the fork epoch lies in the epoch before it.
      have split := Nat.div_add_mod advanced.slot.toNat preset.SLOTS_PER_EPOCH.toNat
      change advanced.slot.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 at first
      change advanced.slot.toNat / preset.SLOTS_PER_EPOCH.toNat =
        config.GLOAS_FORK_EPOCH.toNat at epoch
      rw [first, epoch, Nat.add_zero] at split
      have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
        rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | positive
        · rw [zero, Nat.zero_mul] at split
          omega
        · exact positive
      have below : middle.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat <
          config.GLOAS_FORK_EPOCH.toNat :=
        (Nat.div_lt_iff_lt_mul positive).mpr (by rw [Nat.mul_comm]; omega)
      omega

/-- A run that crosses into Electra charges the count churn before the crossing, the caps after. -/
private theorem crossing_charges_split {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from the genesis state `g`, and a run goes from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The caps on effective balances are ordered.
    (caps : CapOrder preset)
    -- A last epoch `high`, a bound `countBound` on the active count, and caps `exitCap`, `cap`.
    (high countBound exitCap cap : Nat)
    -- Each step of the run starts with registry positions that fit 64 bits.
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    -- Each step before Electra starts with at most `countBound` active validators.
    (counted : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.fork < .pectra → activeCount u.state ≤ countBound)
    -- Each step from Electra starts with an exit churn limit of at most `exitCap`.
    (exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → .pectra ≤ u.fork → ∀ rate : Gwei,
        exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap)
    -- Each step from Electra starts with a consolidation churn limit of at most `cap`.
    (rates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → .pectra ≤ u.fork → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ cap)
    -- If the run reaches Gloas from before Electra, the churn constants of Gloas are in order.
    (order : x.fork < .pectra → .glamsterdam ≤ y.fork → GloasChurnOrder config)
    -- The run starts before Electra.
    (before : x.fork < .pectra)
    -- The run ends at Electra or later.
    (targetElectra : .pectra ≤ y.fork) (beforePq : y.fork < .pq) :
    -- Some state `v` is reached from `g`.
    ∃ v : ForkedBeaconState preset, Nonempty (Run config checks g v) ∧ .pectra ≤ v.fork ∧
      -- The epoch of `v` is at or after that of `x`.
      (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch v.state).toNat ∧
      -- The charges of the run with an exit epoch by `high + 1` sum to at most two terms.
      ((tail.departureCharges.filter fun c => c.epoch ≤ high + 1).map (·.amount)).sum ≤
        -- From the epoch of `x`, each epoch to `high + 1` adds a count churn of full balances.
        (high + 2 - (getCurrentEpoch x.state).toNat) *
          (max 1 (cohortCap config countBound) * preset.MAX_EFFECTIVE_BALANCE.toNat) +
        -- From the epoch of `v`, each epoch to `high + 1` adds `exitCap + cap`.
        (high + 2 - (getCurrentEpoch v.state).toNat) * (exitCap + cap) := by
  obtain ⟨u, v, pre, crossing, post, uBefore, vElectra, same⟩ :=
    split_electra_crossing tail before targetElectra
  subst tail
  have vBeforePq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps post.chainSteps) beforePq
  have legacy := crossing_charges_le_window shared pre crossing genesis caps uBefore vBeforePq
    (high + 1) countBound
    fun later member => counted later ((Run.contains_append _ _ _).mpr (.inl member))
  have later {a b : ForkedBeaconState preset} {step : Step config checks a b}
      (member : post.Contains step) : ((pre.snoc crossing).append post).Contains step :=
    (Run.contains_append _ _ _).mpr (.inr member)
  -- Each step after the crossing starts from Electra.
  have electra {a b : ForkedBeaconState preset} {step : Step config checks a b}
      (member : post.Contains step) : .pectra ≤ a.fork :=
    Nat.le_trans vElectra (post.fork_le_of_contains member)
  have balance := initialized_charges_le_window post vElectra (.of_lt_pq beforePq) high exitCap cap
    (crossing_initialized crossing uBefore vElectra vBeforePq
      (fun gloas => order before (Nat.le_trans gloas (fork_le_of_chainSteps post.chainSteps))))
    (fun step member => indexable step (later member))
    (fun step member => exitRates step (later member) (electra member))
    (fun step member => rates step (later member) (electra member))
  have ordered := UInt64.le_iff_toNat_le.mp
    (currentEpoch_le_of_chainSteps (pre.snoc crossing).chainSteps)
  refine ⟨v, ⟨shared.append (pre.snoc crossing)⟩, vElectra, ordered, ?_⟩
  rw [Run.departureCharges_append, List.filter_append, List.map_append, List.sum_append]
  simp only [Nat.add_assoc, Nat.reduceAdd] at legacy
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

/-- At every fork, the departure charges of a run fit the queues from where each opens at `x`. -/
theorem departure_charges_le_window_from_cap {g x y : ForkedBeaconState preset}
    -- The run starts at a state `x` reached from genesis and does not cross into PQ.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    (within : PqUncrossed x.fork y.fork)
    -- The preset caps are assumed in order, as in the bound on a window from the current epoch.
    (caps : CapOrder preset) (high countBound exitCap consolidationCap : Nat)
    -- Each step of the run starts with 64-bit registry positions.
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    -- `countBound` bounds the active validators where each step of the run starts before Electra.
    (counted : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.fork < .pectra → activeCount u.state ≤ countBound)
    -- From Electra, the exit churn where each step starts is at most `exitCap`.
    (exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → .pectra ≤ u.fork → ∀ rate : Gwei,
        exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap)
    -- From Electra, the consolidation churn where each step starts is at most `consolidationCap`.
    (rates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → .pectra ≤ u.fork → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ consolidationCap)
    -- If the run crosses from before Electra into Gloas, the churn constants are assumed ordered.
    (order : x.fork < .pectra → .glamsterdam ≤ y.fork → GloasChurnOrder config) :
    -- The charges of the run with an exit epoch at most `high + 1` sum to at most a bound.
    ((tail.departureCharges.filter fun c => c.epoch ≤ high + 1).map (·.amount)).sum ≤
      -- The first summand is the unspent capacity of the queues at `x`, or 0 before Electra.
      (if electra : .pectra ≤ x.fork then
        -- From Electra, it has the exit churn left in `x`, if its epoch is at most `high + 1`.
        (if (x.state.earliestExitEpoch electra).toNat ≤ high + 1 then
          (x.state.exitBalanceToConsume electra).toNat else 0) +
        -- It has the consolidation churn left in `x`, if its epoch is at most `high + 1`.
        (if (x.state.earliestConsolidationEpoch electra).toNat ≤ high + 1 then
          (x.state.consolidationBalanceToConsume electra).toNat else 0)
       else 0) +
      -- The exit queue counts each epoch to `high + 1` from the later of now and its start.
      (high + 2 - max (getCurrentEpoch x.state).toNat (exitQueueStart x)) *
        -- Before Electra at `x`, it adds `L * MAX_EFFECTIVE_BALANCE` per epoch, else nothing.
        (if x.fork < .pectra then
          -- `L` is the larger of 1 and the pre-Electra churn limit of `countBound` validators.
          max 1 (cohortCap config countBound) *
          preset.MAX_EFFECTIVE_BALANCE.toNat else 0) +
      -- The exit queue also adds `exitCap` for each epoch to `high + 1` from Electra on.
      (high + 2 - max (getCurrentEpoch x.state).toNat
        -- It counts from the latest of now, its start and the Electra fork epoch.
        (max (exitQueueStart x) config.ELECTRA_FORK_EPOCH.toNat)) * exitCap +
      -- The consolidation queue adds `consolidationCap` for each epoch to `high + 1`.
      (high + 2 - max (getCurrentEpoch x.state).toNat
        -- It counts from the latest of now, its start and the Electra fork epoch.
        (max (consolidationQueueStart x) config.ELECTRA_FORK_EPOCH.toNat)) *
          consolidationCap := by
  have siteRates : ∀ site ∈ tail.consolidationSites, .pectra ≤ site.fork → ∀ (rate : Gwei),
      getConsolidationChurnLimit config site.state = .ok rate →
        rate.toNat ≤ consolidationCap := by
    intro site member electra rate computed
    obtain ⟨_, _, step, contained, forks, same⟩ := consolidationSite_rate_any_fork tail site member
    exact rates step contained (forks electra) rate (same rate computed)
  by_cases electra : .pectra ≤ x.fork
  · have bound := departure_charges_le_window_electra_cap tail electra within high
      consolidationCap exitCap indexable
      (fun step contained => exitRates step contained
        (Nat.le_trans electra (tail.fork_le_of_contains contained))) siteRates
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
    -- A run from before Electra that does not cross into PQ ends before PQ.
    have beforePq : y.fork < .pq :=
      within.elim id fun late => absurd (Nat.lt_of_le_of_lt late before) (by decide)
    simp only [electra, ↓reduceDIte, before, ↓reduceIte, Nat.zero_add, exitQueueStart,
      consolidationQueueStart, Nat.max_self]
    by_cases targetBefore : y.fork < .pectra
    · have bound := pre_electra_charges_le_window shared tail genesis caps targetBefore
        (high + 1) countBound counted
      exact bound.trans (Nat.le_add_right_of_le (Nat.le_add_right _ _))
    · -- The caps count from the first Electra state, which is at the fork epoch or later.
      obtain ⟨v, ⟨reached⟩, vElectra, ordered, bound⟩ := crossing_charges_split shared tail
        genesis caps high countBound exitCap consolidationCap indexable counted exitRates rates
        order before (Nat.le_of_not_lt targetBefore) beforePq
      have late := reachable_electra_epoch reached genesis vElectra
      have suffix : high + 2 - (getCurrentEpoch v.state).toNat ≤
          high + 2 - max (getCurrentEpoch x.state).toNat
            (max (getCurrentEpoch x.state).toNat config.ELECTRA_FORK_EPOCH.toNat) := by omega
      have exits := Nat.mul_le_mul_right exitCap suffix
      have consolidations := Nat.mul_le_mul_right consolidationCap suffix
      rw [Nat.mul_add] at bound
      omega

/-- Before Gloas, the departure charges of a run fit the queues from where each one opens at `x`. -/
theorem departure_charges_le_window_from {g x y : ForkedBeaconState preset}
    -- The run starts at a state `x` reached from genesis and ends at a state `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset caps are assumed in order, as in the bound on a window from the current epoch.
    (caps : CapOrder preset)
    -- The run ends at a fork before Gloas.
    (early : y.fork < .glamsterdam)
    -- A last epoch `high`, a bound `countBound` on the active count and a consolidation cap.
    (high countBound consolidationCap : Nat)
    -- `countBound` bounds the active validators where each step of the run starts before Electra.
    (counted : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.fork < .pectra → activeCount u.state ≤ countBound)
    -- From Electra, the consolidation churn where each step starts is at most `consolidationCap`.
    (rates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → .pectra ≤ u.fork → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ consolidationCap) :
    -- The charges of the run with an exit epoch at most `high + 1` sum to at most a bound.
    ((tail.departureCharges.filter fun c => c.epoch ≤ high + 1).map (·.amount)).sum ≤
      -- The first summand is the unspent capacity of the queues at `x`, or 0 before Electra.
      (if electra : .pectra ≤ x.fork then
        -- From Electra, it has the exit churn left in `x`, if its epoch is at most `high + 1`.
        (if (x.state.earliestExitEpoch electra).toNat ≤ high + 1 then
          (x.state.exitBalanceToConsume electra).toNat else 0) +
        -- It has the consolidation churn left in `x`, if its epoch is at most `high + 1`.
        (if (x.state.earliestConsolidationEpoch electra).toNat ≤ high + 1 then
          (x.state.consolidationBalanceToConsume electra).toNat else 0)
       else 0) +
      -- The exit queue counts each epoch to `high + 1` from the later of now and its start.
      (high + 2 - max (getCurrentEpoch x.state).toNat (exitQueueStart x)) *
        -- Before Electra at `x`, it adds `L * MAX_EFFECTIVE_BALANCE` per epoch, else nothing.
        (if x.fork < .pectra then
          -- `L` is the larger of 1 and the pre-Electra churn limit of `countBound` validators.
          max 1 (cohortCap config countBound) *
          preset.MAX_EFFECTIVE_BALANCE.toNat else 0) +
      -- The exit queue also adds a cap for each epoch to `high + 1` from Electra on.
      (high + 2 - max (getCurrentEpoch x.state).toNat
        -- It counts from the latest of now, its start and the Electra fork epoch.
        (max (exitQueueStart x) config.ELECTRA_FORK_EPOCH.toNat)) *
          -- That cap is `MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT`.
          config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat +
      -- The consolidation queue adds `consolidationCap` for each epoch to `high + 1`.
      (high + 2 - max (getCurrentEpoch x.state).toNat
        -- It counts from the latest of now, its start and the Electra fork epoch.
        (max (consolidationQueueStart x) config.ELECTRA_FORK_EPOCH.toNat)) *
          consolidationCap :=
  -- Before Gloas, registry positions fit 64 bits and the exit churn is at most its cap.
  departure_charges_le_window_from_cap shared tail genesis
    (.of_lt_pq (Nat.lt_trans early (by decide))) caps high countBound
    config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat consolidationCap
    (fun {u _} _ contained =>
      let ⟨_, _, _, uEarly, _⟩ := Apriori.Internal.Run.contains_step_facts contained early
      BeaconState.RegistryWithinLimit.indexable (u.state.validators.size_le uEarly))
    counted
    (fun {_ _} _ contained _ _ computed =>
      let ⟨_, _, _, uEarly, _⟩ := Apriori.Internal.Run.contains_step_facts contained early
      exitChurnLimitAtFork_le_cap uEarly computed)
    rates (fun _ gloas => absurd early (Nat.not_lt_of_le gloas))

/-- Before Gloas, the departure charges of a run fit the queue capacity of a window of epochs. -/
theorem departure_charges_le_window {g x y : ForkedBeaconState preset}
    -- The run starts at a state `x` reached from genesis and ends at a state `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- Assume the caps do not fall from `MAX_EFFECTIVE_BALANCE` to `MAX_EFFECTIVE_BALANCE_ELECTRA`.
    (caps : CapOrder preset)
    -- The run ends at a fork before Gloas.
    (early : y.fork < .glamsterdam)
    -- A last epoch `high`, a registry bound `registryBound` and a consolidation cap.
    (high registryBound consolidationCap : Nat)
    -- `registryBound` bounds the size of the registry at `y`.
    (registryBounded : y.state.validators.data.size ≤ registryBound)
    -- Assume each step from Electra starts with a consolidation churn at most `consolidationCap`.
    (rates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → .pectra ≤ u.fork → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ consolidationCap) :
    -- The charges of the run with an exit epoch at most `high + 1` sum to at most a bound.
    ((tail.departureCharges.filter fun c => c.epoch ≤ high + 1).map
        -- A charge is a validator's effective balance, counted when its unset exit epoch is set.
        (·.amount)).sum ≤
      -- First comes the carry at `x`: unspent queue capacity, not departures already assigned.
      (if electra : .pectra ≤ x.fork then
        -- From Electra, the exit queue adds its churn left if its epoch is at most `high + 1`.
        (if (x.state.earliestExitEpoch electra).toNat ≤ high + 1 then
          (x.state.exitBalanceToConsume electra).toNat else 0) +
        -- The consolidation queue adds its churn left if its earliest epoch is at most `high + 1`.
        (if (x.state.earliestConsolidationEpoch electra).toNat ≤ high + 1 then
          (x.state.consolidationBalanceToConsume electra).toNat else 0)
       -- Before Electra at `x`, the carry is zero.
       else 0) +
      -- Then each epoch from the current epoch of `x` to `high + 1`, both counted, adds the caps.
      (high + 2 - (getCurrentEpoch x.state).toNat) *
        -- Before Electra at `x`, the caps add `L * MAX_EFFECTIVE_BALANCE`.
        ((if x.fork < .pectra then
          -- `L` is the larger of 1 and the pre-Electra churn limit of `registryBound` validators.
          max 1 (cohortCap config registryBound) *
          preset.MAX_EFFECTIVE_BALANCE.toNat else 0) +
         -- The caps are `MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT` and `consolidationCap`.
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

/-! ## The stake that leaves at one epoch -/

/-- Every charge of a run from a state reached from genesis is at most the Electra cap.

The preset must order its caps. -/
theorem _root_.EthLib.Consensus.Run.departureCharge_amount_le {g w x : ForkedBeaconState preset}
    (suffix : Run config checks w x) (shared : Run config checks g w)
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset) :
    ∀ c ∈ suffix.departureCharges, c.amount ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat := by
  induction suffix with
  | nil => simp [Run.departureCharges]
  | @snoc middle last pre step ih =>
    intro charge member
    rcases List.mem_append.mp member with earlier | latest
    · exact ih charge earlier
    · obtain ⟨⟨old, i⟩, present, added⟩ := List.mem_filterMap.mp latest
      dsimp only at added
      split at added
      · cases added
      · split at added
        · cases Option.some.inj added
          have found : middle.state.validators.data[i]? = some old := by
            simpa only [Array.getElem?_toList] using List.mem_zipIdx_iff_getElem?.mp present
          -- The charge is an effective balance of a state reached from genesis.
          have capped := UInt64.le_iff_toNat_le.mp ((shared.append pre).effectiveBalance_capped
            genesis caps old (Array.mem_of_getElem? found))
          have largest := maxEffectiveBalanceAtFork_le_largestEffectiveBalance preset
            middle.fork old
          have activation := UInt64.le_iff_toNat_le.mp caps.activation
          have compounding := UInt64.le_iff_toNat_le.mp caps.compounding
          unfold Preset.largestEffectiveBalance at largest
          dsimp only
          omega
        · cases added

/-- How far the effective balances that a run charges at the chosen exit epochs rise by its end.

Each term is the effective balance at the end less the charge, and a fall counts as zero. -/
def _root_.EthLib.Consensus.Run.departureRise {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (keep : Nat → Prop) [DecidablePred keep] : Nat :=
  ((tail.departureCharges.filter fun c => keep c.epoch).map fun c =>
    effectiveAt y c.index - c.amount).sum

/-- A charged effective balance rises by at most its balance above the charge and its increases.

The balance is read at the start of the run, and the increases along the whole run. -/
theorem departureRise_charge_le {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (charge : DepartureCharge)
    (member : charge ∈ tail.departureCharges) :
    effectiveAt y charge.index - charge.amount ≤
      (actualBalanceAt x charge.index - charge.amount) +
        pathCredits charge.index tail.balancePath := by
  -- The step that assigns the exit splits the run, and reads the charge before it.
  obtain ⟨a, b, pre, step, post, split, v, -, atA, -, -, -, amount, -⟩ :=
    tail.departure_charge_site charge member
  have whole : pre.append ((Run.nil.snoc step).append post) = tail := by
    rw [Run.append_assoc]
    exact split
  -- From the step on, the effective balance rises by its excess balance and the increases.
  have gain := effective_gain_from_balance ((Run.nil.snoc step).append post) charge.index
    (Array.getElem?_eq_some_iff.mp atA).1
  have charged : effectiveAt a charge.index = charge.amount := by
    simp only [effectiveAt, atA, Option.map_some, Option.getD_some, amount]
  -- Up to the step, the balance rises by at most the increases.
  have grown := balance_le_pathCredits charge.index pre.balancePath x a
    (Run.balancePath_ends pre).1 (Run.balancePath_ends pre).2
  have credits := Run.pathCredits_append pre ((Run.nil.snoc step).append post) charge.index
  rw [whole] at credits
  omega

/-- The charged effective balances rise by at most their excess balances and increases.

Each balance is read at the start of the run, and the increases along the whole run. -/
theorem _root_.EthLib.Consensus.Run.departureRise_le_credits {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (keep : Nat → Prop) [DecidablePred keep] :
    tail.departureRise keep ≤ ((tail.departureCharges.filter fun c => keep c.epoch).map fun c =>
      (actualBalanceAt x c.index - c.amount) + pathCredits c.index tail.balancePath).sum :=
  List.sum_le_sum fun c member =>
    departureRise_charge_le tail c (List.mem_filter.mp member).1

/-- After a state reached from genesis, charged effective balances also stay within their caps. -/
theorem _root_.EthLib.Consensus.Run.departureRise_le {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from the genesis state `g`.
    (shared : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    -- The caps on effective balances are ordered, and a run goes from `x` to `y`.
    (caps : CapOrder preset) (tail : Run config checks x y)
    -- A condition on exit epochs.
    (keep : Nat → Prop) [DecidablePred keep] :
    -- The rise of the charges whose exit epoch meets the condition is at most a sum over them.
    tail.departureRise keep ≤ ((tail.departureCharges.filter fun c => keep c.epoch).map fun c =>
      -- Each charge adds at most its cap at `y` less the charge.
      min ((((y.state.validators.data[c.index]?).map fun v =>
          (maxEffectiveBalanceAtFork preset y.fork v).toNat).getD 0) - c.amount)
        -- It adds at most its balance at `x` above the charge, plus its increases along the run.
        ((actualBalanceAt x c.index - c.amount) + pathCredits c.index tail.balancePath)).sum := by
  refine List.sum_le_sum fun c member => le_min ?_
    (departureRise_charge_le tail c (List.mem_filter.mp member).1)
  -- Every effective balance of a state reached from genesis is at most its cap.
  cases found : y.state.validators.data[c.index]? with
  | none => simp [effectiveAt, found]
  | some v =>
    have capped := UInt64.le_iff_toNat_le.mp ((shared.append tail).effectiveBalance_capped
      genesis caps v (Array.mem_of_getElem? found))
    simp only [effectiveAt, found, Option.map_some, Option.getD_some]
    omega

/-- How far the effective balances at the start exceed the charges at the chosen exit epochs.

Each term is the effective balance at the start less the charge, and a rise counts as zero.

The charge is the effective balance before the step that assigns the exit. -/
def _root_.EthLib.Consensus.Run.departureDrop {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (keep : Nat → Prop) [DecidablePred keep] : Nat :=
  ((tail.departureCharges.filter fun c => keep c.epoch).map fun c =>
    effectiveAt x c.index - c.amount).sum

/-- Validators that a run sends to chosen exit epochs weigh at most its charges there and excess. -/
theorem _root_.EthLib.Consensus.Run.chargedExitStake_le {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (keep : Nat → Prop) [DecidablePred keep] (weight : Nat → Nat)
    (members : Finset ValidatorIndex)
    -- Each member exits at a chosen epoch at the end of the run, and at none chosen at the start.
    (charged : ∀ i ∈ members, (∃ v, y.state.validators.data[i.toNat]? = some v ∧
        v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ keep v.exitEpoch.toNat) ∧
      ¬∃ old, x.state.validators.data[i.toNat]? = some old ∧ keep old.exitEpoch.toNat)
    (beforePq : y.fork < .pq) :
    -- The weight of the members is at most two sums.
    Models.stake (fun i => weight i.toNat) members ≤
      -- The first sum is the charges of the run at the chosen epochs.
      ((tail.departureCharges.filter fun c => keep c.epoch).map (·.amount)).sum +
      -- Any weight is allowed, so each charged validator also adds its weight above its charge.
      ((tail.departureCharges.filter fun c => keep c.epoch).map fun c =>
        weight c.index - c.amount).sum := by
  classical
  let chosen := tail.departureCharges.filter fun c => keep c.epoch
  -- Every member has a charge at a chosen epoch, with its own position.
  have covered : ∀ i ∈ members, i.toNat ∈ (chosen.map (·.index)).toFinset := by
    intro i member
    obtain ⟨⟨v, found, assigned, kept⟩, fresh⟩ := charged i member
    rcases tail.exit_inherited_or_charged i.toNat v found assigned beforePq with
      ⟨old, oldFound, same⟩ | ⟨charge, present, index, chargeEpoch⟩
    · exact absurd ⟨old, oldFound, by rw [same]; exact kept⟩ fresh
    · simp only [List.mem_toFinset, List.mem_map]
      exact ⟨charge, List.mem_filter.mpr ⟨present, by simp [chargeEpoch, kept]⟩, index⟩
  -- A run charges each position once, so the charged positions sum without repeats.
  have unique : (chosen.map (·.index)).Nodup :=
    (departureCharges_run_indices tail).sublist (List.Sublist.map _ List.filter_sublist)
  unfold Models.stake
  rw [← Finset.sum_image (f := weight) (fun _ _ _ _ same => UInt64.toNat_inj.mp same)]
  calc
    _ ≤ ∑ n ∈ (chosen.map (·.index)).toFinset, weight n :=
      Finset.sum_le_sum_of_subset (fun n member => by
        obtain ⟨i, inside, rfl⟩ := Finset.mem_image.mp member
        exact covered i inside)
    _ = (chosen.map fun c => weight c.index).sum := by
      rw [List.sum_toFinset _ unique, List.map_map]
      rfl
    -- Each charged weight is its charge plus its excess.
    _ ≤ (chosen.map (·.amount)).sum + (chosen.map fun c => weight c.index - c.amount).sum := by
      rw [← List.sum_map_add]
      exact List.sum_le_sum fun c _ => by omega

/-- The stake of validators that exit at one epoch at the end of a run is at most three terms. -/
theorem _root_.EthLib.Consensus.Run.exitingStake_le {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (target : Nat)
    (exiting : Finset ValidatorIndex)
    -- Each member exits at the epoch at the end of the run.
    (exits : ∀ i ∈ exiting, ∃ v, y.state.validators.data[i.toNat]? = some v ∧
      v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ v.exitEpoch.toNat = target)
    (beforePq : y.fork < .pq) :
    -- The stake of the members at the end of the run is at most three terms.
    Models.stake (fun i => balanceAt y.state i.toNat) exiting ≤
      -- The first is the stake of the members that already exit at the epoch at the start.
      Models.stake (fun i => balanceAt y.state i.toNat) (exiting.filter fun i =>
        ∃ old, x.state.validators.data[i.toNat]? = some old ∧ old.exitEpoch.toNat = target) +
      -- The second is the sum of the charges of the run at the epoch.
      ((tail.departureCharges.filter fun c => c.epoch = target).map (·.amount)).sum +
      -- The third is the rise of the effective balances charged at the epoch.
      tail.departureRise (· = target) := by
  classical
  let weight := fun i : ValidatorIndex => balanceAt y.state i.toNat
  let inherited := exiting.filter fun i =>
    ∃ old, x.state.validators.data[i.toNat]? = some old ∧ old.exitEpoch.toNat = target
  -- The other members are charged at the epoch; the two reads of an effective balance agree.
  have others : Models.stake weight (exiting \ inherited) ≤
      ((tail.departureCharges.filter fun c => c.epoch = target).map (·.amount)).sum +
        tail.departureRise (· = target) :=
    tail.chargedExitStake_le (· = target) (balanceAt y.state) _ (fun i member => by
      simp only [Finset.mem_sdiff, inherited, Finset.mem_filter, not_and] at member
      exact ⟨exits i member.1, member.2 member.1⟩) beforePq
  have parts := Models.stake_add_stake_sdiff (w := weight) inherited exiting
  rw [Finset.sdiff_eq_empty_iff_subset.mpr (Finset.filter_subset _ _), Models.stake_empty]
    at parts
  change Models.stake weight exiting ≤ Models.stake weight inherited + _ + _
  omega

/-- A bound on the stake that a run from Electra lets exit at an epoch.

It leaves out the exits set at the start of the run.

It counts the exit queue, the consolidation queue and the rise of the balances charged there.

It counts `exitCap` as the exit churn and `cap` as the consolidation churn. -/
def _root_.EthLib.Consensus.Run.departureAllowance {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork) (exitCap cap big target : Nat) :
    Nat :=
  -- The cap of the exit churn and a straddling call, the churn left at that epoch, or nothing.
  (if (x.state.earliestExitEpoch electra).toNat < target then exitCap + big
    else if (x.state.earliestExitEpoch electra).toNat = target then
      (x.state.exitBalanceToConsume electra).toNat else 0) +
  -- The same for the consolidation queue, with its churn at most `cap`.
  (if (x.state.earliestConsolidationEpoch electra).toNat < target then cap + big
    else if (x.state.earliestConsolidationEpoch electra).toNat = target then
      (x.state.consolidationBalanceToConsume electra).toNat else 0) +
  -- The rise of the effective balances charged at that epoch.
  tail.departureRise (· = target)

/-- The bound on the stake that leaves at an epoch is at most a term per queue, plus the rise.

Each queue adds its cap and `big`, or the churn left in it at `x`, whichever is larger. -/
theorem _root_.EthLib.Consensus.Run.departureAllowance_le {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork) (exitCap cap big target : Nat) :
    tail.departureAllowance electra exitCap cap big target ≤
      max (exitCap + big) (x.state.exitBalanceToConsume electra).toNat +
        max (cap + big) (x.state.consolidationBalanceToConsume electra).toNat +
        tail.departureRise (· = target) := by
  unfold Run.departureAllowance
  split_ifs <;> omega

/-- A run from Electra bounds the stake that leaves the active set at an epoch, Gloas included. -/
theorem stake_sdiff_getActiveValidatorIndices_le_of_rates {x y : ForkedBeaconState preset}
    -- A run from `x` to `y`.
    (tail : Run config checks x y)
    -- The run starts at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- The churn caps `exitCap` and `cap`, and a charge bound `big`.
    (exitCap cap big : Nat)
    -- Assume the end of the run has 64-bit registry positions, so each step before it does too.
    (indexable : y.state.RegistryIndexable)
    -- Assume the exit churn at the start of each step is at most `exitCap`.
    (exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap)
    -- Assume the consolidation churn where each site of the run reads it is at most `cap`.
    (rates : ∀ site ∈ tail.consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap)
    -- Assume each charge of the run is at most `big`.
    (bounded : ∀ charge ∈ tail.departureCharges, charge.amount ≤ big)
    -- The epoch `next` follows `epoch`.
    {epoch next : Epoch} (succ : next.toNat = epoch.toNat + 1)
    -- The epoch `next` is not the far future.
    (notFar : next ≠ FAR_FUTURE_EPOCH)
    (beforePq : y.fork < .pq) :
    -- At the end, the validators active at `epoch` and not at `next` weigh at most two terms.
    Models.stake (fun i => balanceAt y.state i.toNat)
        ((getActiveValidatorIndices y.state epoch).toFinset \
          (getActiveValidatorIndices y.state next).toFinset) ≤
      -- The first is the stake of those that already exit at `next` at the start of the run.
      Models.stake (fun i => balanceAt y.state i.toNat)
        (((getActiveValidatorIndices y.state epoch).toFinset \
          (getActiveValidatorIndices y.state next).toFinset).filter
            fun i => ∃ old, x.state.validators.data[i.toNat]? = some old ∧
              -- Such a validator has the exit epoch `next` at the start of the run.
              old.exitEpoch.toNat = next.toNat) +
      -- The second is the departure allowance of the run at `next`: a term per queue, and the rise.
      tail.departureAllowance electra exitCap cap big next.toNat := by
  -- Each validator of the term exits at `next`.
  have stake := tail.exitingStake_le next.toNat _ (fun i member => by
    obtain ⟨v, found, exit⟩ := exists_exitEpoch_eq_of_mem_sdiff_active_next indexable succ member
    exact ⟨v, found, exit ▸ notFar, by rw [exit]⟩) beforePq
  have charges := departure_charges_at_epoch_le tail electra next.toNat cap exitCap big
    (tail.steps_indexable indexable) exitRates rates bounded (.of_lt_pq beforePq)
  unfold Run.departureAllowance
  omega

/-- Before Gloas, a run from Electra bounds the stake that leaves the active set at an epoch. -/
theorem stake_sdiff_getActiveValidatorIndices_le_of_run {x y : ForkedBeaconState preset}
    -- A run from `x` to `y`.
    (tail : Run config checks x y)
    -- The run starts at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- The run ends at a fork before Gloas.
    (early : y.fork < .glamsterdam)
    -- The consolidation churn cap `cap` and a charge bound `big`.
    (cap big : Nat)
    -- The consolidation churn where each site of the run reads it is at most `cap`.
    (rates : ∀ site ∈ tail.consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap)
    -- Each charge of the run is at most `big`.
    (bounded : ∀ charge ∈ tail.departureCharges, charge.amount ≤ big)
    -- The epoch `next` follows `epoch`.
    {epoch next : Epoch} (succ : next.toNat = epoch.toNat + 1)
    -- The epoch `next` is not the far future.
    (notFar : next ≠ FAR_FUTURE_EPOCH) :
    -- At the end, the validators active at `epoch` and not at `next` weigh at most two terms.
    Models.stake (fun i => balanceAt y.state i.toNat)
        ((getActiveValidatorIndices y.state epoch).toFinset \
          (getActiveValidatorIndices y.state next).toFinset) ≤
      -- The first is the stake of those that already exit at `next` at the start of the run.
      Models.stake (fun i => balanceAt y.state i.toNat)
        (((getActiveValidatorIndices y.state epoch).toFinset \
          (getActiveValidatorIndices y.state next).toFinset).filter
            fun i => ∃ old, x.state.validators.data[i.toNat]? = some old ∧
              -- Such a validator has the exit epoch `next` at the start of the run.
              old.exitEpoch.toNat = next.toNat) +
      -- The second is the departure allowance at `next`, with the exit churn constant.
      tail.departureAllowance electra config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat cap
        big next.toNat :=
  -- Before Gloas the exit churn is at most its cap, and every registry position fits 64 bits.
  stake_sdiff_getActiveValidatorIndices_le_of_rates tail electra _ cap big
    (BeaconState.RegistryWithinLimit.indexable (y.state.validators.size_le early))
    (tail.exitChurn_le_of_lt_glamsterdam early) rates bounded succ notFar
    (Nat.lt_trans early (by decide))

/-- Before Gloas, a run from Electra bounds the stake behind the churn term at its end. -/
theorem churnTerm_le {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    -- The run starts at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- The run ends at a fork before Gloas.
    (early : y.fork < .glamsterdam)
    -- An epoch has at least two slots, so the current epoch is not the far future.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (cap big : Nat)
    -- The consolidation churn where each site of the run reads it is at most `cap`.
    (rates : ∀ site ∈ tail.consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap)
    -- Each charge of the run is at most `big`.
    (bounded : ∀ charge ∈ tail.departureCharges, charge.amount ≤ big) :
    -- At the end, those active in the previous epoch, not the current one, weigh at most two terms.
    Models.stake (fun i => balanceAt y.state i.toNat)
        ((getActiveValidatorIndices y.state (getPreviousEpoch y.state)).toFinset \
          (getActiveValidatorIndices y.state (getCurrentEpoch y.state)).toFinset) ≤
      -- The first term is the stake of those that already exit at the current epoch at the start.
      Models.stake (fun i => balanceAt y.state i.toNat)
        (((getActiveValidatorIndices y.state (getPreviousEpoch y.state)).toFinset \
          (getActiveValidatorIndices y.state (getCurrentEpoch y.state)).toFinset).filter
            fun i => ∃ old, x.state.validators.data[i.toNat]? = some old ∧
              -- Such a validator has the current epoch of `y` as exit epoch at the start.
              old.exitEpoch.toNat = (getCurrentEpoch y.state).toNat) +
      -- The second is the departure allowance at the current epoch, with the exit churn constant.
      tail.departureAllowance electra config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat cap
        big (getCurrentEpoch y.state).toNat := by
  have previous := getPreviousEpoch_toNat y.state
  by_cases first : (getCurrentEpoch y.state).toNat = 0
  · -- In the first epoch the previous epoch is the current one, so no validator left.
    rw [getPreviousEpoch_eq_of_genesis first, Finset.sdiff_self, Models.stake_empty]
    exact Nat.zero_le _
  · exact stake_sdiff_getActiveValidatorIndices_le_of_run tail electra early cap big rates bounded
      (by omega) (getCurrentEpoch_ne_farFuture twoSlots y.state)

end EthLib.Consensus.DirectSafety
