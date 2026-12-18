module

public import EthLib.Consensus.Proofs.DirectSafety.WeakSubjectivity
-- The proofs use the private trace bounds of the departure queues.
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Trace
-- The proofs use the private bound on the exit churn of a step.
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Frames
-- The proofs use the private indexed traces of a run.
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Sites
-- The proofs use the private injection of charges into calls.
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Window
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Batteries.Data.UInt

/-!
# The exit carry of the weak subjectivity margin

When every exit assigned at an earlier state `w` is due by `x`, the run from `w` charges the rest.

So the exit carry of the margin is at most a sum of named terms.

They are the rise of the charged effective balances and the balances left in the queues at `w`.

They add two straddling calls and one churn per queue.

Each epoch from `x` to where a queue opens adds that queue's cap above its rate.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A filter by a weaker test keeps at least the same sum. -/
private theorem sum_filter_mono {α : Type} (items : List α) (p q : α → Bool) (f : α → Nat)
    (weaker : ∀ a ∈ items, p a = true → q a = true) :
    ((items.filter p).map f).sum ≤ ((items.filter q).map f).sum := by
  induction items with
  | nil => simp
  | cons a rest ih =>
    have later := ih fun b member => weaker b (List.mem_cons_of_mem _ member)
    by_cases kept : p a = true
    · simp only [List.filter_cons, kept, weaker a List.mem_cons_self kept, ↓reduceIte,
        List.map_cons, List.sum_cons]
      omega
    · simp only [List.filter_cons, kept, Bool.false_eq_true, ↓reduceIte]
      split
      · simp only [List.map_cons, List.sum_cons]
        omega
      · exact later

/-- A call that moves the queue to a later epoch leaves at most its rate. -/
private theorem DepartureQueueCall.left_le_rate (call : DepartureQueueCall)
    (moved : call.earliest.toNat < call.epoch.toNat) : call.left.toNat ≤ call.rate.toNat := by
  obtain ⟨-, spent, last⟩ := placeInChurnQueue_spend call.computed
  rcases last with same | below
  · have reset : call.earliest < call.epoch := UInt64.lt_iff_toNat_lt.mpr moved
    simp only [← same, reset, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.add_zero] at spent
    omega
  · omega

/-- A trace ends at or after the epoch where it starts. -/
private theorem DepartureQueueTrace.final_ge {earliest epoch : Epoch} {available left : Gwei}
    {calls : List DepartureQueueCall}
    (trace : DepartureQueueTrace earliest available calls epoch left) :
    earliest.toNat ≤ epoch.toNat := by
  induction trace with
  | nil => exact Nat.le_refl _
  | cons call tail ih => exact call.epoch_mono.trans ih

/-- The calls of a trace that exit after a cut epoch fit the capacity opened after it. -/
private theorem DepartureQueueTrace.cut_le {earliest epoch : Epoch} {available left : Gwei}
    {calls : List DepartureQueueCall}
    -- The calls take the queue from `earliest` and `available` to `epoch` and `left`.
    (trace : DepartureQueueTrace earliest available calls epoch left)
    -- A cut epoch, a last epoch `high`, a cap on the rates and a bound on the counted amounts.
    (cut high cap most : Nat)
    -- The rate of each call is at most `cap`.
    (rates : ∀ call ∈ calls, call.rate.toNat ≤ cap) :
    -- Only calls that exit after `cut` and by `high`, of amount at most `most`, count.
    ((calls.filter fun c => cut < c.epoch.toNat ∧ c.epoch.toNat ≤ high ∧
        c.amount.toNat ≤ most).map (·.amount.toNat)).sum +
      -- The capacity left at the end counts when the trace ends by `high`.
      (if epoch.toNat ≤ high then left.toNat else 0) ≤
    -- A trace that starts at or before the cut adds the larger of its start capacity and `cap`.
    (if earliest.toNat ≤ cut then max available.toNat cap +
        -- At most one call crosses the cut, and it counts at most `most`.
        most
      -- A trace that starts after the cut adds its start capacity.
      else available.toNat) +
      -- Each epoch after the cut, through the earlier of the trace's end and `high`, opens `cap`.
      (min epoch.toNat high - cut) * cap := by
  induction trace with
  | nil =>
    simp only [List.filter_nil, List.map_nil, List.sum_nil, Nat.zero_add]
    split <;> split <;> omega
  | cons call tail ih =>
    have rest := ih fun c member => rates c (List.mem_cons_of_mem _ member)
    have rate := rates call List.mem_cons_self
    rename_i others final remaining
    -- The amount that the first call adds to the sum, if any.
    have head : ((List.filter (fun c => decide (cut < c.epoch.toNat ∧ c.epoch.toNat ≤ high ∧
        c.amount.toNat ≤ most)) (call :: others)).map (·.amount.toNat)).sum =
        (if cut < call.epoch.toNat ∧ call.epoch.toNat ≤ high ∧ call.amount.toNat ≤ most then
          call.amount.toNat else 0) +
        ((List.filter (fun c => decide (cut < c.epoch.toNat ∧ c.epoch.toNat ≤ high ∧
          c.amount.toNat ≤ most)) others).map (·.amount.toNat)).sum := by
      by_cases counted : cut < call.epoch.toNat ∧ call.epoch.toNat ≤ high ∧
          call.amount.toNat ≤ most
      · simp only [List.filter_cons, counted, decide_true, ↓reduceIte, List.map_cons,
          List.sum_cons, and_self]
      · simp only [List.filter_cons, counted, decide_false, Bool.false_eq_true, ↓reduceIte,
          Nat.zero_add]
    rw [head]
    by_cases before : call.earliest.toNat ≤ cut
    · rw [ite_eq_left before]
      by_cases crossed : cut < call.epoch.toNat
      · -- The first call crosses the cut, so it leaves at most its rate.
        have small := call.left_le_rate (by omega)
        rw [ite_eq_right (show ¬ call.epoch.toNat ≤ cut by omega)] at rest
        split <;> omega
      · -- The first call stays at or before the cut, so it adds nothing.
        have kept := call.left_le
        rw [ite_eq_left (show call.epoch.toNat ≤ cut by omega)] at rest
        rw [ite_eq_right (show ¬ (cut < call.epoch.toNat ∧ call.epoch.toNat ≤ high ∧
          call.amount.toNat ≤ most) by omega)]
        omega
    · -- The trace starts after the cut, so the whole trace fits the window from its start.
      rw [ite_eq_right before]
      have whole := (DepartureQueueTrace.cons call tail).window_le high cap rates
      have ordered := (DepartureQueueTrace.cons call tail).final_ge
      have filtered := sum_filter_mono (call :: others)
        (fun c => decide (cut < c.epoch.toNat ∧ c.epoch.toNat ≤ high ∧ c.amount.toNat ≤ most))
        (fun c => decide (c.epoch.toNat ≤ high)) (·.amount.toNat)
        (fun c _ chosen => by simp only [decide_eq_true_eq] at chosen ⊢; exact chosen.2.1)
      rw [head] at filtered
      simp only [departureQueuePotential] at whole
      by_cases inside : final.toNat ≤ high
      · rw [ite_eq_left inside] at whole ⊢
        rw [ite_eq_left (show call.earliest.toNat ≤ high by omega)] at whole
        have split : high - call.earliest.toNat ≤
            (min final.toNat high - cut) + (high - final.toNat) := by omega
        have scaled := Nat.mul_le_mul_right cap split
        rw [Nat.add_mul] at scaled
        omega
      · rw [ite_eq_right inside] at whole ⊢
        by_cases opened : call.earliest.toNat ≤ high
        · rw [ite_eq_left opened] at whole
          have scaled := Nat.mul_le_mul_right cap
            (show high - call.earliest.toNat ≤ min final.toNat high - cut by omega)
          omega
        · rw [ite_eq_right opened] at whole
          omega

/-- An exit after the epoch of `x` that is scheduled at `x` has a charge in the run from `w`. -/
private theorem scheduled_charge {w x : ForkedBeaconState preset}
    -- A run from `w` to `x`.
    (suffix : Run config checks w x)
    -- Every exit assigned at `w` falls at or before the epoch of `x`.
    (settled : ∀
    -- The validator `v` is at position `i` at `x`.
    (i : Nat) (v : Validator), w.state.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH → v.exitEpoch.toNat ≤ (getCurrentEpoch x.state).toNat)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    -- Its exit epoch is assigned.
    (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH)
    -- Its exit epoch is after the epoch of `x`.
    (late : (getCurrentEpoch x.state).toNat < v.exitEpoch.toNat) (beforePq : x.fork < .pq) :
    -- The run charges the exit of position `i` at the exit epoch of `v`.
    ∃ c ∈ suffix.departureCharges, c.index = i ∧ c.epoch = v.exitEpoch.toNat := by
  rcases suffix.exit_inherited_or_charged i v found assigned beforePq with
    ⟨old, initial, same⟩ | charged
  · -- An exit assigned at `w` is kept, so it falls at or before the epoch of `x`.
    have bound := settled i old initial (by rw [same]; exact assigned)
    rw [same] at bound
    omega
  · exact charged

/-- The rise of the effective balances of the exits that a run from `w` to `x` assigns.

It counts each charge whose exit epoch is after the epoch of `x` and at most `high + 1`.

The rise of a charge is the effective balance at `x` of its validator above the charged balance. -/
def chargedRise {w x : ForkedBeaconState preset} (suffix : Run config checks w x) (high : Nat) :
    Nat :=
  suffix.departureRise fun epoch => (getCurrentEpoch x.state).toNat < epoch ∧ epoch ≤ high + 1

/-- The exits scheduled at `x` are at most their charges in the run from `w` and the rise. -/
private theorem scheduled_le_charges {w x : ForkedBeaconState preset}
    -- A run from `w` to `x`.
    (suffix : Run config checks w x)
    -- Every exit assigned at `w` falls at or before the epoch of `x`.
    (settled : ∀ (i : Nat) (v : Validator), w.state.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH → v.exitEpoch.toNat ≤ (getCurrentEpoch x.state).toNat)
    -- Exits count through epoch `high + 1`.
    (high : Nat) (beforePq : x.fork < .pq) :
    -- The active stake at `x` that exits by epoch `high + 1` is at most the rise of the charges.
    scheduledExitCarry x high ≤ chargedRise suffix high +
      -- The charges of the run with an exit epoch after that of `x`, by `high + 1`, add to it.
      ((suffix.departureCharges.filter fun c =>
        (getCurrentEpoch x.state).toNat < c.epoch ∧ c.epoch ≤ high + 1).map (·.amount)).sum := by
  classical
  let vs := x.state.validators.data.toList
  let selected (v : Validator) : Bool :=
    isActiveValidator v (getCurrentEpoch x.state) && v.exitEpoch != FAR_FUTURE_EPOCH &&
      v.exitEpoch.toNat ≤ high + 1
  let weight (v : Validator) : Nat := if selected v then v.effectiveBalance.toNat else 0
  let charges := suffix.departureCharges.filter fun c =>
    (getCurrentEpoch x.state).toNat < c.epoch ∧ c.epoch ≤ high + 1
  let indices := (charges.map (·.index)).toFinset
  have unique : (charges.map (·.index)).Nodup :=
    (departureCharges_run_indices suffix).sublist
      (List.filter_sublist.map _)
  -- The carry is a sum over the positions of the registry.
  have carry : scheduledExitCarry x high = (vs.map weight).sum := by
    unfold scheduledExitCarry
    rw [Base.sum_map_ite_eq_sum_filter, List.sum_eq_foldl, List.foldl_map]
    rfl
  have positions : (vs.map weight).sum =
      ∑ i ∈ Finset.range vs.length, (vs[i]?.map weight).getD 0 := by
    rw [← funding_sum_zipIdx vs (fun v _ => weight v)]
    conv_lhs => rw [← List.zipIdx_map_fst 0 vs, List.map_map]
    rfl
  -- Each scheduled exit is charged at its position.
  have pointwise : ∀ i ∈ Finset.range vs.length, (vs[i]?.map weight).getD 0 ≤
      if i ∈ indices then effectiveAt x i else 0 := by
    intro i _
    cases read : vs[i]? with
    | none => exact Nat.zero_le _
    | some v =>
      have found : x.state.validators.data[i]? = some v := by
        simpa only [vs, Array.getElem?_toList] using read
      simp only [Option.map_some, Option.getD_some, weight]
      split
      · rename_i chosen
        simp only [selected, isActiveValidator, Bool.and_eq_true, decide_eq_true_eq,
          bne_iff_ne, ne_eq] at chosen
        obtain ⟨⟨⟨_, late⟩, assigned⟩, bounded⟩ := chosen
        have late := UInt64.lt_iff_toNat_lt.mp late
        obtain ⟨c, member, index, epoch⟩ :=
          scheduled_charge suffix settled i v found assigned late beforePq
        have inside : i ∈ indices := by
          refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, ?_, index⟩)
          refine List.mem_filter.mpr ⟨member, ?_⟩
          simp only [decide_eq_true_eq]
          omega
        simp [inside, effectiveAt, found]
      · exact Nat.zero_le _
  have chosen := Finset.sum_le_sum pointwise
  rw [Finset.sum_ite_mem] at chosen
  have within := Finset.sum_le_sum_of_subset (f := fun i => effectiveAt x i)
    (Finset.inter_subset_right (s₁ := Finset.range vs.length) (s₂ := indices))
  rw [List.sum_toFinset _ unique, List.map_map] at within
  -- Each effective balance is its charge plus its rise.
  have split : ((charges.map ((fun i => effectiveAt x i) ∘ (·.index))).sum) ≤
      (charges.map fun c => effectiveAt x c.index - c.amount).sum +
        (charges.map (·.amount)).sum := by
    rw [← List.sum_map_add]
    apply List.sum_le_sum
    intro c _
    simp only [Function.comp_apply]
    omega
  have rise : chargedRise suffix high =
      (charges.map fun c => effectiveAt x c.index - c.amount).sum := rfl
  rw [carry, positions]
  change _ ≤ chargedRise suffix high + (charges.map (·.amount)).sum
  rw [rise]
  omega

/-- The exit carry of the margin is at most the rise, the balances left at `w` and bounded terms. -/
theorem exitCarryExcess_le_of_settled {g w x : ForkedBeaconState preset}
    -- A run from `g` to `w`, and a run from `w` to `x`.
    (shared : Run config checks g w) (suffix : Run config checks w x)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The fork of `w` is Electra or later.
    (electra : .pectra ≤ w.fork)
    -- The fork of `x` is before Gloas.
    (early : x.fork < .glamsterdam)
    -- Every exit already assigned at `w` falls at or before the epoch of `x`.
    (settled : ∀ (i : Nat) (v : Validator), w.state.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH → v.exitEpoch.toNat ≤ (getCurrentEpoch x.state).toNat)
    -- The horizon, the two caps on the churn and the balance events that set the rates.
    (high exitCap consolidationCap : Nat) (events : List (BalanceEvent preset))
    -- Assume the exit churn where each step of the run starts is at most `exitCap`.
    (exitRates : ∀ {u v : ForkedBeaconState preset} (step : Step config checks u v),
      suffix.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap)
    -- Assume from Electra the consolidation churn there is at most `consolidationCap`.
    (consolidationRates : ∀ {u v : ForkedBeaconState preset} (step : Step config checks u v),
      suffix.Contains step → .pectra ≤ u.fork → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate →
          rate.toNat ≤ consolidationCap) :
    -- The exit carry of the margin, net of the rates, is at most a sum of bounded terms.
    exitCarryExcess (config := config) x high events ≤
      -- The rise of the charges of the run, which assigns every exit still scheduled at `x`.
      chargedRise suffix high +
        -- The balances left in the queues at `w`.
        (w.state.exitBalanceToConsume electra).toNat +
        (w.state.consolidationBalanceToConsume electra).toNat +
        -- One straddling call per queue, and one churn per queue.
        2 * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat + exitCap + consolidationCap +
        -- Each queue's cap above its rate, for each epoch before that queue opens at `x`.
        (driftHorizon x high - exitHorizon (config := config) x high) *
          (exitCap - activationExitRate (config := config) x high events) +
        (driftHorizon x high - consolidationHorizon (config := config) x high) *
          (consolidationCap - consolidationRate (preset := preset) (config := config)
            (activeStakeWindow (config := config) x high events)) := by
  have xElectra : .pectra ≤ x.fork := Nat.le_trans electra (fork_le_of_chainSteps suffix.chainSteps)
  -- Each consolidation site reads the churn where a step of the run starts.
  have siteRates : ∀ site ∈ suffix.consolidationSites, ∀ (_h : .pectra ≤ site.fork)
      (rate : Gwei), getConsolidationChurnLimit config site.state = .ok rate →
        rate.toNat ≤ consolidationCap := by
    intro site member siteElectra rate computed
    obtain ⟨_, _, step, contained, forks, same⟩ := consolidationSite_rate suffix early site member
    exact consolidationRates step contained (forks siteElectra) rate (same rate computed)
  obtain ⟨exits, consolidations, -, matched, exitTrace, consolidationTrace, exitCalls,
    consolidationCalls, -⟩ :=
    run_indexedTrace_sites_cap suffix electra xElectra
      (.of_lt_pq (Nat.lt_trans early (by decide)))
      consolidationCap exitCap
      (suffix.steps_indexable
        (BeaconState.RegistryWithinLimit.indexable (x.state.validators.size_le early)))
      (fun step contained => exitRates step contained) siteRates
  let e := (getCurrentEpoch x.state).toNat
  let most := preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat
  -- Each queue spends after `e` at most its start, one straddling call and its opened epochs.
  have exitBound := exitTrace.cut_le e (high + 1) exitCap most (by
    intro call member
    obtain ⟨called, present, rfl⟩ := List.mem_map.mp member
    exact exitCalls called present)
  have consolidationBound := consolidationTrace.cut_le e (high + 1) consolidationCap most (by
    intro call member
    obtain ⟨called, present, rfl⟩ := List.mem_map.mp member
    exact consolidationCalls called present)
  simp only [List.filter_map, List.map_map, Function.comp_def] at exitBound consolidationBound
  -- The charges after `e` inject into the calls after `e`, each of amount at most `most`.
  let charges := suffix.departureCharges.filter fun c => e < c.epoch ∧ c.epoch ≤ high + 1
  have unique : (charges.map (·.index)).Nodup :=
    (departureCharges_run_indices suffix).sublist
      (List.filter_sublist.map _)
  have injected := departureCharges_le_calls
    (calls := (exits ++ consolidations).filter fun called =>
      e < called.call.epoch.toNat ∧ called.call.amount.toNat ≤ most) unique (by
      intro charge member
      obtain ⟨inRun, window⟩ := List.mem_filter.mp member
      simp only [decide_eq_true_eq] at window
      obtain ⟨called, present, index, epoch, amount⟩ := matched charge inRun
      have capped := suffix.departureCharge_amount_le shared genesis caps charge inRun
      refine ⟨called, List.mem_filter.mpr ⟨present, ?_⟩, index, epoch, amount⟩
      simp only [decide_eq_true_eq]
      omega) (high + 1)
  have whole : charges.filter (fun c => c.epoch ≤ high + 1) = charges := by
    apply List.filter_eq_self.mpr
    intro c member
    have window := (List.mem_filter.mp member).2
    simp only [decide_eq_true_eq] at window ⊢
    exact window.2
  rw [whole, List.filter_filter, List.filter_append, List.map_append, List.sum_append] at injected
  have exitCounted := sum_filter_mono exits
    (fun called => decide (called.call.epoch.toNat ≤ high + 1) &&
      decide (e < called.call.epoch.toNat ∧ called.call.amount.toNat ≤ most))
    (fun called => decide (e < called.call.epoch.toNat ∧ called.call.epoch.toNat ≤ high + 1 ∧
      called.call.amount.toNat ≤ most)) (fun called => called.call.amount.toNat) (by
      intro called _ chosen
      simp only [Bool.and_eq_true, decide_eq_true_eq] at chosen ⊢
      omega)
  have consolidationCounted := sum_filter_mono consolidations
    (fun called => decide (called.call.epoch.toNat ≤ high + 1) &&
      decide (e < called.call.epoch.toNat ∧ called.call.amount.toNat ≤ most))
    (fun called => decide (e < called.call.epoch.toNat ∧ called.call.epoch.toNat ≤ high + 1 ∧
      called.call.amount.toNat ≤ most)) (fun called => called.call.amount.toNat) (by
      intro called _ chosen
      simp only [Bool.and_eq_true, decide_eq_true_eq] at chosen ⊢
      omega)
  have scheduled := scheduled_le_charges suffix settled high (Nat.lt_trans early (by decide))
  -- The queues left at `x`, from Electra.
  have carry : queueCarry x high =
      (if (x.state.earliestExitEpoch xElectra).toNat ≤ high + 1 then
        (x.state.exitBalanceToConsume xElectra).toNat else 0) +
      (if (x.state.earliestConsolidationEpoch xElectra).toNat ≤ high + 1 then
        (x.state.consolidationBalanceToConsume xElectra).toNat else 0) := by
    simp only [queueCarry, xElectra, ↓reduceDIte]
  -- The epochs that each queue opens after `e` are before it opens at `x`.
  have exitEpochs : min (x.state.earliestExitEpoch xElectra).toNat (high + 1) - e ≤
      driftHorizon x high - exitHorizon (config := config) x high := by
    simp only [driftHorizon, exitHorizon, exitQueueStart, xElectra, ↓reduceDIte, e]
    omega
  have consolidationEpochs :
      min (x.state.earliestConsolidationEpoch xElectra).toNat (high + 1) - e ≤
        driftHorizon x high - consolidationHorizon (config := config) x high := by
    simp only [driftHorizon, consolidationHorizon, consolidationQueueStart, xElectra,
      ↓reduceDIte, e]
    omega
  have exitScaled := Nat.mul_le_mul_right exitCap exitEpochs
  have consolidationScaled := Nat.mul_le_mul_right consolidationCap consolidationEpochs
  -- Each cap is its rate plus the part above it.
  have exitSplit (n : Nat) : n * exitCap ≤
      n * (exitCap - activationExitRate (config := config) x high events) +
        n * activationExitRate (config := config) x high events := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have consolidationSplit (n : Nat) : n * consolidationCap ≤
      n * (consolidationCap - consolidationRate (preset := preset) (config := config)
        (activeStakeWindow (config := config) x high events)) +
        n * consolidationRate (preset := preset) (config := config)
          (activeStakeWindow (config := config) x high events) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have exitOpened := exitSplit (driftHorizon x high - exitHorizon (config := config) x high)
  have consolidationOpened := consolidationSplit
    (driftHorizon x high - consolidationHorizon (config := config) x high)
  -- A queue that starts at or before `e` adds at most its cap and one straddling call.
  have exitStart : (if (w.state.earliestExitEpoch electra).toNat ≤ e then
      max (w.state.exitBalanceToConsume electra).toNat exitCap + most
      else (w.state.exitBalanceToConsume electra).toNat) ≤
      (w.state.exitBalanceToConsume electra).toNat + exitCap + most := by
    split <;> omega
  have consolidationStart : (if (w.state.earliestConsolidationEpoch electra).toNat ≤ e then
      max (w.state.consolidationBalanceToConsume electra).toNat consolidationCap + most
      else (w.state.consolidationBalanceToConsume electra).toNat) ≤
      (w.state.consolidationBalanceToConsume electra).toNat + consolidationCap + most := by
    split <;> omega
  have epochEq : e = (getCurrentEpoch x.state).toNat := rfl
  have mostEq : most = preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat := rfl
  have chargesEq : (charges.map (·.amount)).sum =
      ((suffix.departureCharges.filter fun c =>
        (getCurrentEpoch x.state).toNat < c.epoch ∧ c.epoch ≤ high + 1).map (·.amount)).sum := rfl
  -- The carry before the rates are taken off.
  have key : scheduledExitCarry x high + queueCarry x high ≤
      chargedRise suffix high + (w.state.exitBalanceToConsume electra).toNat +
        (w.state.consolidationBalanceToConsume electra).toNat +
        2 * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat + exitCap + consolidationCap +
        (driftHorizon x high - exitHorizon (config := config) x high) * exitCap +
        (driftHorizon x high - consolidationHorizon (config := config) x high) *
          consolidationCap := by
    omega
  unfold exitCarryExcess
  omega

/-- The bound on the exit carry of the margin, read at `x`, at `w` and from the run between them.

The balances left at `w` count zero before Electra. -/
def exitCarryBound {w x : ForkedBeaconState preset} (suffix : Run config checks w x)
    (high exitCap consolidationCap : Nat) (events : List (BalanceEvent preset)) : Nat :=
  chargedRise suffix high + Apriori.exitBalanceCarry w + Apriori.consolidationBalanceCarry w +
    2 * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat + exitCap + consolidationCap +
    (driftHorizon x high - exitHorizon (config := config) x high) *
      (exitCap - activationExitRate (config := config) x high events) +
    (driftHorizon x high - consolidationHorizon (config := config) x high) *
      (consolidationCap - consolidationRate (preset := preset) (config := config)
        (activeStakeWindow (config := config) x high events))

/-- The exit carry of the margin is at most its bound, under the same assumptions. -/
theorem exitCarryExcess_le_exitCarryBound {g w x : ForkedBeaconState preset}
    -- A run from `g` to `w`, and a run from `w` to `x`.
    (shared : Run config checks g w) (suffix : Run config checks w x)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The fork of `w` is Electra or later.
    (electra : .pectra ≤ w.fork)
    -- The fork of `x` is before Gloas.
    (early : x.fork < .glamsterdam)
    -- Every exit already assigned at `w` falls at or before the epoch of `x`.
    (settled : ∀ (i : Nat) (v : Validator), w.state.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH → v.exitEpoch.toNat ≤ (getCurrentEpoch x.state).toNat)
    -- The horizon, the two caps on the churn and the balance events that set the rates.
    (high exitCap consolidationCap : Nat) (events : List (BalanceEvent preset))
    -- The exit churn where each step of the run starts is at most `exitCap`.
    (exitRates : ∀ {u v : ForkedBeaconState preset} (step : Step config checks u v),
      suffix.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap)
    -- From Electra, the consolidation churn there is at most `consolidationCap`.
    (consolidationRates : ∀ {u v : ForkedBeaconState preset} (step : Step config checks u v),
      suffix.Contains step → .pectra ≤ u.fork → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate →
          rate.toNat ≤ consolidationCap) :
    -- The exit carry of the margin, net of the rates, is at most the bound.
    exitCarryExcess (config := config) x high events ≤
      exitCarryBound (config := config) suffix high exitCap consolidationCap events := by
  have bound := exitCarryExcess_le_of_settled shared suffix genesis caps electra early settled
    high exitCap consolidationCap events exitRates consolidationRates
  unfold exitCarryBound Apriori.exitBalanceCarry Apriori.consolidationBalanceCarry
  simp only [electra, ↓reduceDIte]
  exact bound

open Classical in
/-- From Electra, under the guard, the margin of the period holds less an excess of bounds. -/
theorem source_safety_of_weakSubjectivityPeriod_of_settled
    {g w x a b : ForkedBeaconState preset}
    -- A run from `g` to `w`, a run from `w` to `x`, and two runs from `x` to `a` and to `b`.
    (pre : Run config checks g w) (suffix : Run config checks w x)
    (left : Run config checks x a) (right : Run config checks x b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The withdrawal delay is at least two epochs.
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The preset keeps one increment within the upward band of hysteresis.
    (bands : preset.IncrementWithinUpwardBand)
    -- The earlier state `w` is from Electra.
    (electra : .pectra ≤ w.fork)
    -- The run to `a` ends before Gloas.
    (earlyA : a.fork < .glamsterdam)
    -- The run to `b` ends before Gloas.
    (earlyB : b.fork < .glamsterdam)
    -- The state `x` is at most one epoch past the finalized epoch of `b`.
    (startEpoch : (getCurrentEpoch x.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1)
    -- The run to `a` keeps enough active stake up to one epoch past the finalized epoch of `b`.
    (enoughA : EnoughStake ((pre.append suffix).append left)
      b.state.finalizedCheckpoint.epoch.toNat)
    -- The run to `b` keeps enough active stake up to one epoch past its finalized epoch.
    (enoughB : EnoughStake ((pre.append suffix).append right)
      b.state.finalizedCheckpoint.epoch.toNat)
    -- The finalized epoch of `a` is at most that of `b`.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    -- The two runs finalize conflicting checkpoints.
    (conflict : Conflict ((pre.append suffix).append left) ((pre.append suffix).append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    -- The guard of the window through two epochs past the finalized epoch of `b` holds at `x`.
    (guard : Apriori.aprioriGuardAt config x (b.state.finalizedCheckpoint.epoch.toNat + 1))
    -- Every exit already assigned at the earlier state falls at or before the epoch of `x`.
    (settled : ∀ (i : Nat) (v : Validator), w.state.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH → v.exitEpoch.toNat ≤ (getCurrentEpoch x.state).toNat)
    {exitCap consolidationCap : Nat}
    -- Assume the exit churn where each step from `w` to `x` starts is at most `exitCap`.
    (exitRates : ∀ {u v : ForkedBeaconState preset} (step : Step config checks u v),
      suffix.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap)
    -- Assume from Electra the consolidation churn there is at most `consolidationCap`.
    (consolidationRates : ∀ {u v : ForkedBeaconState preset} (step : Step config checks u v),
      suffix.Contains step → .pectra ≤ u.fork → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate →
          rate.toNat ≤ consolidationCap)
    {period total churn : UInt64}
    -- The weak subjectivity period at `x` is `period`.
    (periodOk : computeWeakSubjectivityPeriod config x.state = .ok period)
    -- The total active balance at `x` is `total`.
    (totalOk : getTotalActiveBalance x.state = .ok total)
    -- The balance churn limit at `x` is `churn`.
    (churnOk : getBalanceChurnLimit config x.state = .ok churn)
    -- From `x` to one past the finalized epoch of `b`, the epochs fit in the period less the delay.
    (within : driftHorizon x b.state.finalizedCheckpoint.epoch.toNat ≤
      period.toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    -- Two lists of balance events exist, one for each run from `x`.
    ∃ eventsA eventsB,
      -- The replay of the run to `a`, by one epoch past the finalized epoch of `b`, is `eventsA`.
      left.balanceEvents b.state.finalizedCheckpoint.epoch.toNat = .ok eventsA ∧
      -- The replay of the run to `b`, by one epoch past its finalized epoch, is `eventsB`.
      right.balanceEvents b.state.finalizedCheckpoint.epoch.toNat = .ok eventsB ∧
      -- A third of the unslashed stake, less `SAFETY_DECAY` percent of the total, is bounded.
      (100 * Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        -- The bound is the accountable stake plus two thirds of the larger excess of the runs.
        300 * Models.stake (effectiveWeight x.state)
          (accountableKeys (pre.append suffix) left right) +
          3 * SAFETY_DECAY.toNat * total.toNat +
          200 * max
            (envelopeExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
              (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat left) eventsA churn.toNat
              -- In the excess, the loss budget bounds the losses.
              (lossBudget (config := config) x (b.state.finalizedCheckpoint.epoch.toNat + 1))
              -- A bound read from `w` and the run after it bounds the exit carry.
              (exitCarryBound (config := config) suffix b.state.finalizedCheckpoint.epoch.toNat
                exitCap consolidationCap eventsA)
              -- Both runs keep the consolidation charge of the events; no bound from `x` is proved.
              (consolidationCharge x eventsA))
            (envelopeExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
              (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat right) eventsB churn.toNat
              (lossBudget (config := config) x (b.state.finalizedCheckpoint.epoch.toNat + 1))
              (exitCarryBound (config := config) suffix b.state.finalizedCheckpoint.epoch.toNat
                exitCap consolidationCap eventsB)
              (consolidationCharge x eventsB)) ∨
        -- Otherwise the hashes of the runs show evidence.
        HashEvidence (((pre.append suffix).append left).hashObjects ++
          ((pre.append suffix).append right).hashObjects)) := by
  -- The reference state is from Electra and before Gloas, as its runs are.
  have electraX : .pectra ≤ x.fork :=
    Nat.le_trans electra (fork_le_of_chainSteps suffix.chainSteps)
  have early : x.fork < .glamsterdam :=
    Nat.lt_of_le_of_lt (fork_le_of_chainSteps left.chainSteps) earlyA
  obtain ⟨eventsA, eventsB, replayedA, replayedB, bound⟩ :=
    source_safety_of_weakSubjectivityPeriod_of_guard (pre.append suffix) left right parameters
      genesis delay twoSlots caps aligned bands electraX earlyA earlyB startEpoch enoughA enoughB
      ordered conflict guard periodOk totalOk churnOk within
  refine ⟨eventsA, eventsB, replayedA, replayedB, bound.imp_left fun margin => margin.trans ?_⟩
  -- The exit carry of each run fits its bound.
  have carry (events : List (BalanceEvent preset)) :=
    exitCarryExcess_le_exitCarryBound pre suffix genesis caps electra early settled
      b.state.finalizedCheckpoint.epoch.toNat exitCap consolidationCap events exitRates
      consolidationRates
  gcongr
  · exact envelopeExcess_mono_carry _ _ _ _ _ _ (carry eventsA)
  · exact envelopeExcess_mono_carry _ _ _ _ _ _ (carry eventsB)

end EthLib.Consensus.DirectSafety
