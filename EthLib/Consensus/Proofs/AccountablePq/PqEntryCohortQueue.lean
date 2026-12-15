module

public import EthLib.Consensus.Proofs.AccountablePq.PqEntryExits
-- The proof uses the private indexed traces of the departure queues.
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Sites
-- The proof uses the private bound on the exit churn of a state.
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Frames
-- The proof uses the private injection of the charges into the queue calls.
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Window

/-!
# The departures charged at one epoch of a window

Each queue assigns an exit epoch by spending its balance to consume, one epoch of churn at a time.

A departure larger than what is left at the open epoch moves that epoch on, and lands alone there.

Every later departure at that epoch fits what is left, which is less than one churn.

A queue that opens a new epoch from the current epoch starts it with one churn.

So, per queue and per epoch, the charges other than the first fit one churn, or the carry at `x`.

Departures of at least a floor then number at most two plus the two churns over that floor.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Apriori

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A call from the open epoch `E` that also exits at `E` takes its amount from what is left. -/
private theorem DepartureQueueCall.left_add_of_open (call : DepartureQueueCall) {E : Nat}
    (opened : call.earliest.toNat = E) (exits : call.epoch.toNat = E) :
    call.left.toNat + call.amount.toNat = call.available.toNat := by
  obtain ⟨placed, spent, -⟩ := placeInChurnQueue_spend call.computed
  have placed := UInt64.le_iff_toNat_le.mp placed
  rw [UInt64.toNat_max] at placed
  have kept : ¬ call.earliest < max call.earliest call.first := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_max]
    omega
  rw [ite_eq_right kept, UInt64.toNat_max] at spent
  have zero : call.epoch.toNat - max call.earliest.toNat call.first.toNat = 0 := by omega
  rw [zero, Nat.zero_mul, Nat.add_zero] at spent
  exact spent

/-- A call from an open epoch before `E` that exits at `E` leaves at most its rate. -/
private theorem DepartureQueueCall.left_le_rate_of_later (call : DepartureQueueCall) {E : Nat}
    (opened : call.earliest.toNat < E) (exits : call.epoch.toNat = E) :
    call.left.toNat ≤ call.rate.toNat := by
  obtain ⟨-, spent, last⟩ := placeInChurnQueue_spend call.computed
  rcases last with same | below
  · have moved : call.earliest < max call.earliest call.first := by
      rw [← same, UInt64.lt_iff_toNat_lt]
      omega
    rw [ite_eq_left moved, ← same, Nat.sub_self, Nat.zero_mul, Nat.add_zero] at spent
    omega
  · exact Nat.le_of_lt below

/-- The calls of a trace that exit at `E` with at least `floor` each, counted from its start.

From the open epoch `E`, they fit what is left there.

From an earlier open epoch, the first one may be any amount, and the others fit one rate. -/
private theorem DepartureQueueTrace.count_at_le {earliest epoch : Epoch} {available left : Gwei}
    {calls : List DepartureQueueCall}
    (trace : DepartureQueueTrace earliest available calls epoch left) (cap E floor : Nat)
    (rates : ∀ call ∈ calls, call.rate.toNat ≤ cap) :
    (calls.filter fun call => decide (call.epoch.toNat = E ∧ floor ≤ call.amount.toNat)).length *
        floor ≤
      if earliest.toNat = E then available.toNat
      else if earliest.toNat < E then floor + cap else 0 := by
  induction trace with
  | nil => simp
  | cons call tail ih =>
    have rest := ih fun c member => rates c (List.mem_cons_of_mem _ member)
    have rate := rates call List.mem_cons_self
    have ordered := call.epoch_mono
    by_cases exits : call.epoch.toNat = E
    · rw [ite_eq_left exits] at rest
      by_cases large : floor ≤ call.amount.toNat
      · simp only [List.filter_cons, exits, large, and_self, decide_true, ↓reduceIte,
          List.length_cons, Nat.add_mul, Nat.one_mul]
        by_cases opened : call.earliest.toNat = E
        · have spent := call.left_add_of_open opened exits
          rw [ite_eq_left opened]
          omega
        · have below := call.left_le_rate_of_later (by omega) exits
          rw [ite_eq_right opened, ite_eq_left (by omega)]
          omega
      · have skip : ¬ (call.epoch.toNat = E ∧ floor ≤ call.amount.toNat) := fun h => large h.2
        simp only [List.filter_cons, skip, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases opened : call.earliest.toNat = E
        · have spent := call.left_add_of_open opened exits
          rw [ite_eq_left opened]
          omega
        · have below := call.left_le_rate_of_later (by omega) exits
          rw [ite_eq_right opened, ite_eq_left (by omega)]
          omega
    · have skip : ¬ (call.epoch.toNat = E ∧ floor ≤ call.amount.toNat) := fun h => exits h.1
      simp only [List.filter_cons, skip, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases before : call.epoch.toNat < E
      · rw [ite_eq_right exits, ite_eq_left before] at rest
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        exact rest
      · rw [ite_eq_right exits, ite_eq_right before] at rest
        rw [Nat.le_zero.mp rest]
        exact Nat.zero_le _

/-- The calls of a trace that exit at `E` with at least `floor` each take one `floor` and one carry.

The carry is the larger of what the trace starts with and the cap on its rates. -/
private theorem DepartureQueueTrace.count_at_le_max {earliest epoch : Epoch}
    {available left : Gwei} {calls : List DepartureQueueCall}
    (trace : DepartureQueueTrace earliest available calls epoch left) (cap E floor : Nat)
    (rates : ∀ call ∈ calls, call.rate.toNat ≤ cap) :
    (calls.filter fun call => decide (call.epoch.toNat = E ∧ floor ≤ call.amount.toNat)).length *
        floor ≤ floor + max available.toNat cap := by
  have bound := trace.count_at_le cap E floor rates
  split at bound
  · omega
  · split at bound <;> omega

/-- On a supported branch from Electra, the selected charges with one exit epoch are few.

Each selected charge is at least `floor`.

Their number is at most two, one per queue, plus both per-epoch bounds divided by `floor`.

Each per-epoch bound is the larger of the carry of its queue at `x` and its churn at the ceiling.

The unselected charges may share that epoch; they only spend the same churn. -/
theorem departureCharges_count_at_epoch_le {gloas : Bool} {g x y : ForkedBeaconState preset}
    -- A supported branch continues a run from genesis to `x`.
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    (supported : Apriori.Internal.SupportedWith gloas shared tail high)
    -- An epoch has at least two slots, and the start is from Electra.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (electra : .pectra ≤ x.fork)
    -- Each selected charge is at least a positive floor.
    (selected : DepartureCharge → Bool) {floor : Nat} (positive : 0 < floor)
    (large : ∀ c ∈ tail.departureCharges, selected c = true → floor ≤ c.amount) (epoch : Nat) :
    (tail.departureCharges.filter fun c => decide (c.epoch = epoch) && selected c).length ≤
      2 + (max (exitBalanceCarry x) (exitCapFor preset config gloas
            (stakeCeilingAtWith config gloas x high (driftHorizon x high + 1))) +
          max (consolidationBalanceCarry x) (consolidationChurnFor preset config gloas
            (stakeCeilingAtWith config gloas x high (driftHorizon x high + 1)))) / floor := by
  obtain ⟨exitRates, rates⟩ := churnRates_le_of_supported shared tail supported twoSlots electra
  have genesis := supported.1
  -- Each step starts at a reachable state, whose registry positions fit 64 bits.
  have indexable {u w : ForkedBeaconState preset} (step : Step config checks u w)
      (contained : tail.Contains step) : u.state.RegistryIndexable := by
    obtain ⟨pre, _, _⟩ := tail.contains_split step contained
    exact (run_justified_separated (shared.append pre) genesis).1.registryIndexable
  have targetElectra : .pectra ≤ y.fork :=
    Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)
  obtain ⟨exits, consolidations, -, matched, exitTrace, consolidationTrace, exitCalls,
    consolidationCalls, -⟩ :=
    run_indexedTrace_sites_cap tail electra targetElectra supported.within
      (consolidationChurnFor preset config gloas
        (stakeCeilingAtWith config gloas x high (driftHorizon x high + 1)))
      (exitCapFor preset config gloas
        (stakeCeilingAtWith config gloas x high (driftHorizon x high + 1)))
      indexable (fun step contained => exitRates step contained)
      (fun site member _ rate computed => by
        obtain ⟨_, _, step, contained, -, same⟩ := consolidationSite_rate_any_fork tail site member
        exact rates step contained rate (same rate computed))
  -- A call counts when it exits at `epoch` with at least `floor`.
  let counts : DepartureQueueCall → Bool :=
    fun call => decide (call.epoch.toNat = epoch ∧ floor ≤ call.amount.toNat)
  have exitCount := exitTrace.count_at_le_max _ epoch floor fun call member => by
    obtain ⟨called, present, rfl⟩ := List.mem_map.mp member
    exact exitCalls called present
  have consolidationCount := consolidationTrace.count_at_le_max _ epoch floor fun call member => by
    obtain ⟨called, present, rfl⟩ := List.mem_map.mp member
    exact consolidationCalls called present
  -- The selected charges at `epoch` go one to one into the counted calls.
  have unique := (departureCharges_run_indices tail).sublist
    ((List.filter_sublist (p := fun c => decide (c.epoch = epoch) && selected c)).map (·.index))
  obtain ⟨injection, injective, -⟩ := departureCharges_inject
    (calls := (exits ++ consolidations).filter fun called => counts called.call) unique
    (fun charge member => by
      obtain ⟨inside, chosen⟩ := List.mem_filter.mp member
      simp only [Bool.and_eq_true, decide_eq_true_eq] at chosen
      obtain ⟨called, present, index, exitEpoch, amount⟩ := matched charge inside
      refine ⟨called, List.mem_filter.mpr ⟨present, ?_⟩, index, exitEpoch, amount⟩
      simp only [counts, decide_eq_true_eq]
      exact ⟨exitEpoch.trans chosen.1, amount ▸ large charge inside chosen.2⟩)
  have injected := Fintype.card_le_of_injective injection injective
  simp only [Fintype.card_fin, List.filter_append, List.length_append] at injected
  have sameExits : (exits.filter fun called => counts called.call).length =
      ((exits.map (·.call)).filter counts).length := by
    rw [List.filter_map, List.length_map]
    rfl
  have sameConsolidations : (consolidations.filter fun called => counts called.call).length =
      ((consolidations.map (·.call)).filter counts).length := by
    rw [List.filter_map, List.length_map]
    rfl
  rw [← sameExits] at exitCount
  rw [← sameConsolidations] at consolidationCount
  simp only [exitBalanceCarry, consolidationBalanceCarry, electra, ↓reduceDIte]
  -- Each queue counts one `floor` beyond its carry, so the count less two fits both carries.
  have scaled := Nat.mul_le_mul_right floor injected
  rw [Nat.add_mul] at scaled
  have spare :
      ((tail.departureCharges.filter fun c => decide (c.epoch = epoch) && selected c).length -
        2) * floor ≤ max (x.state.exitBalanceToConsume electra).toNat
        (exitCapFor preset config gloas
          (stakeCeilingAtWith config gloas x high (driftHorizon x high + 1))) +
      max (x.state.consolidationBalanceToConsume electra).toNat
        (consolidationChurnFor preset config gloas
          (stakeCeilingAtWith config gloas x high (driftHorizon x high + 1))) := by
    rw [Nat.sub_mul]
    omega
  have fewer := (Nat.le_div_iff_mul_le positive).mpr spare
  omega

end EthLib.Consensus.DirectSafety
