module

public import EthLib.Consensus.Proofs.Churn
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Batteries.Data.UInt

/-!
# Departure-queue traces

A trace links each churn call to its output queue.

Its spends fit the capacity of a window of epochs, and of one epoch.

The balance queues are specified by [EIP-7251].

[EIP-7251]: https://eips.ethereum.org/EIPS/eip-7251#consensus-layer-1
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- One successful balance-queue call, including the queue before and after it. -/
structure DepartureQueueCall where
  earliest : Epoch
  available : Gwei
  first : Epoch
  rate : Gwei
  amount : Gwei
  epoch : Epoch
  left : Gwei
  computed : placeInChurnQueue { epoch := earliest, churnLeft := available } first rate amount =
      .ok { epoch := epoch, churnLeft := left }

/-- The capacity still usable through a fixed last epoch. -/
private def departureQueuePotential (high cap : Nat) (epoch : Epoch) (left : Gwei) : Nat :=
  if epoch.toNat ≤ high then left.toNat + (high - epoch.toNat) * cap else 0

/-- A call exits at or after the open queue epoch and at or after its first epoch. -/
private theorem DepartureQueueCall.epoch_ge (call : DepartureQueueCall) :
    call.earliest.toNat ≤ call.epoch.toNat ∧ call.first.toNat ≤ call.epoch.toNat := by
  have placed := UInt64.le_iff_toNat_le.mp (placeInChurnQueue_spend call.computed).1
  rw [UInt64.toNat_max] at placed
  exact ⟨by omega, by omega⟩

/-- A call cannot move the open queue epoch backwards. -/
private theorem DepartureQueueCall.epoch_mono (call : DepartureQueueCall) :
    call.earliest.toNat ≤ call.epoch.toNat := call.epoch_ge.1

/-- Spending beyond the horizon counts nothing and leaves no usable capacity inside it. -/
private theorem DepartureQueueCall.window_spend (call : DepartureQueueCall) (high cap : Nat)
    (rateBound : call.rate.toNat ≤ cap) :
    (if call.epoch.toNat ≤ high then call.amount.toNat else 0) +
      departureQueuePotential high cap call.epoch call.left ≤
        departureQueuePotential high cap call.earliest call.available := by
  have ordered := call.epoch_mono
  by_cases inside : call.epoch.toNat ≤ high
  · have before : call.earliest.toNat ≤ high := by omega
    obtain ⟨_, spent⟩ := placeInChurnQueue_window_le cap
      [{ firstEpoch := call.first, perEpochChurn := call.rate, amount := call.amount }]
      call.earliest call.available call.epoch call.left
      (by intro c member; simpa using List.mem_singleton.mp member ▸ rateBound)
      (by simpa using call.computed)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at spent
    simp only [departureQueuePotential, inside, before, ↓reduceIte]
    have distance : high - call.earliest.toNat =
        (call.epoch.toNat - call.earliest.toNat) + (high - call.epoch.toNat) := by omega
    rw [distance, Nat.add_mul]
    omega
  · simp only [departureQueuePotential, inside, ↓reduceIte, Nat.zero_add]
    exact Nat.zero_le _

/-- A concrete sequence uses each call's output queue as the next call's input queue. -/
inductive DepartureQueueTrace : Epoch → Gwei → List DepartureQueueCall → Epoch → Gwei → Prop
  | nil (epoch : Epoch) (left : Gwei) : DepartureQueueTrace epoch left [] epoch left
  | cons (call : DepartureQueueCall) {rest : List DepartureQueueCall} {epoch : Epoch}
      {left : Gwei} (tail : DepartureQueueTrace call.epoch call.left rest epoch left) :
      DepartureQueueTrace call.earliest call.available (call :: rest) epoch left

/-- Filtering calls by completion epoch preserves the queue budget through that epoch. -/
private theorem DepartureQueueTrace.window_le {earliest epoch : Epoch} {available left : Gwei}
    {calls : List DepartureQueueCall}
    (trace : DepartureQueueTrace earliest available calls epoch left) (high cap : Nat)
    (rates : ∀ call ∈ calls, call.rate.toNat ≤ cap) :
    ((calls.filter fun call => call.epoch.toNat ≤ high).map fun call => call.amount.toNat).sum +
      departureQueuePotential high cap epoch left ≤
        departureQueuePotential high cap earliest available := by
  induction trace with
  | nil => simp
  | cons call tail ih =>
    have step := call.window_spend high cap (rates call (by simp))
    have rest := ih (fun c member => rates c (List.mem_cons_of_mem _ member))
    by_cases inside : call.epoch.toNat ≤ high
    · simp only [List.filter_cons, decide_eq_true inside, ↓reduceIte,
        List.map_cons, List.sum_cons]
      rw [ite_eq_left inside] at step
      omega
    · simp only [List.filter_cons, decide_eq_false inside, Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right inside] at step
      omega

/-- Calls carry the charged registry index, or no index for partial withdrawals.

A call with no index comes from a partial withdrawal request, and carries the entry it queues.

That entry holds the amount of the call, withdrawable from the epoch of the call plus the delay.
-/
structure IndexedDepartureCall (preset : Preset) (config : Config) where
  index : Option Nat
  call : DepartureQueueCall
  entry : Option PendingPartialWithdrawal
  tagged : index = none ↔ entry.isSome
  pushed : ∀ pending, entry = some pending → pending.amount = call.amount ∧
    pending.withdrawableEpoch.toNat =
      call.epoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat

/-- Every call starts no earlier than the chosen epoch. -/
def DepartureCallsFrom (start : Nat) (calls : List (IndexedDepartureCall preset config)) :
    Prop :=
  ∀ called ∈ calls, start ≤ called.call.first.toNat

private theorem DepartureCallsFrom.mono {start later : Nat}
    {calls : List (IndexedDepartureCall preset config)}
    (firsts : DepartureCallsFrom later calls) (ordered : start ≤ later) :
    DepartureCallsFrom start calls := fun called member => ordered.trans (firsts called member)

private theorem DepartureCallsFrom.append {start : Nat}
    {first second : List (IndexedDepartureCall preset config)}
    (one : DepartureCallsFrom start first) (two : DepartureCallsFrom start second) :
    DepartureCallsFrom start (first ++ second) := by
  intro called member
  exact (List.mem_append.mp member).elim (one called) (two called)

/-- A first call that opens a fresh queue epoch spends at most the cap per epoch from `start`. -/
private theorem DepartureQueueTrace.window_le_of_reset {call : DepartureQueueCall}
    -- The calls `rest` after the first call, and the queue `epoch`, `left` they end with.
    {rest : List DepartureQueueCall} {epoch : Epoch} {left : Gwei}
    -- The calls after the first form a trace from the queue that the first call leaves.
    (tail : DepartureQueueTrace call.epoch call.left rest epoch left)
    -- A start epoch `start`, a last epoch `high` and a cap `cap` per epoch.
    (start high cap : Nat)
    -- Every call has a rate of at most `cap`.
    (rates : ∀ c ∈ call :: rest, c.rate.toNat ≤ cap)
    -- The first call opens an epoch later than the earliest open epoch of its queue.
    (reset : call.earliest < max call.earliest call.first)
    -- The epoch it opens is at or after `start`.
    (opened : start ≤ max call.earliest.toNat call.first.toNat) :
    -- The calls that exit by `high` spend at most `cap` for each epoch from `start` to `high`.
    (((call :: rest).filter fun c => c.epoch.toNat ≤ high).map fun c => c.amount.toNat).sum ≤
      (high + 1 - start) * cap := by
  have later := tail.window_le high cap (fun c member => rates c (List.mem_cons_of_mem _ member))
  by_cases inside : call.epoch.toNat ≤ high
  · obtain ⟨placed, spent, _⟩ := placeInChurnQueue_spend call.computed
    have placed := UInt64.le_iff_toNat_le.mp placed
    rw [ite_eq_left reset, UInt64.toNat_max] at spent
    rw [UInt64.toNat_max] at placed
    have one : call.left.toNat + call.amount.toNat ≤ (call.epoch.toNat + 1 - start) * cap := by
      calc
        _ = (call.epoch.toNat - max call.earliest.toNat call.first.toNat + 1) *
            call.rate.toNat := by rw [spent, Nat.add_mul, Nat.one_mul]; omega
        _ ≤ _ := Nat.mul_le_mul (by omega) (rates call (by simp))
    have distance : (call.epoch.toNat + 1 - start) + (high - call.epoch.toNat) =
        high + 1 - start := by omega
    have combined := Nat.add_le_add_right one ((high - call.epoch.toNat) * cap)
    rw [← Nat.add_mul, distance] at combined
    simp only [departureQueuePotential, inside, ↓reduceIte] at later
    simp only [List.filter_cons, decide_eq_true inside, ↓reduceIte,
      List.map_cons, List.sum_cons]
    omega
  · simp only [departureQueuePotential, inside, ↓reduceIte] at later
    simp only [List.filter_cons, decide_eq_false inside, Bool.false_eq_true, ↓reduceIte]
    omega

/-- A first-epoch bound discards capacity in idle epochs before the chosen window. -/
private theorem DepartureQueueTrace.window_le_from {earliest epoch : Epoch} {available left : Gwei}
    {calls : List DepartureQueueCall}
    -- The calls form a trace from one queue to another.
    (trace : DepartureQueueTrace earliest available calls epoch left)
    -- A start epoch `start`, a last epoch `high` and a cap `cap` per epoch.
    (start high cap : Nat)
    -- Every call has a rate of at most `cap`.
    (rates : ∀ call ∈ calls, call.rate.toNat ≤ cap)
    -- Every call has a first epoch at or after `start`.
    (firsts : ∀ call ∈ calls, start ≤ call.first.toNat) :
    -- The calls that exit by `high` spend at most a bound.
    ((calls.filter fun call => call.epoch.toNat ≤ high).map fun call => call.amount.toNat).sum ≤
      -- The bound is the churn left of the first queue, if its epoch is at most `high`.
      (if earliest.toNat ≤ high then available.toNat else 0) +
        -- It adds `cap` for each epoch to `high` from the later of `start` and `earliest`.
        (high + 1 - max start earliest.toNat) * cap := by
  cases trace with
  | nil => simp
  | cons call tail =>
    by_cases before : start ≤ call.earliest.toNat
    · have rest := tail.window_le high cap
        (fun c member => rates c (List.mem_cons_of_mem _ member))
      by_cases inside : call.epoch.toNat ≤ high
      · have initialInside := call.epoch_mono.trans inside
        have bound := (DepartureQueueTrace.cons call tail).window_le high cap rates
        have initial : departureQueuePotential high cap call.earliest call.available ≤
            (if call.earliest.toNat ≤ high then call.available.toNat else 0) +
              (high + 1 - max start call.earliest.toNat) * cap := by
          simp only [departureQueuePotential, initialInside, ↓reduceIte]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right cap (by omega)) _
        exact (Nat.le_add_right _ _).trans (bound.trans initial)
      · simp only [departureQueuePotential, inside, ↓reduceIte] at rest
        simp only [List.filter_cons, decide_eq_false inside, Bool.false_eq_true, ↓reduceIte]
        omega
    · have first := firsts call (by simp)
      have reset : call.earliest < max call.earliest call.first := by
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_max]
        omega
      rw [Nat.max_eq_left (by omega : call.earliest.toNat ≤ start)]
      exact (tail.window_le_of_reset start high cap rates reset (by omega)).trans
        (Nat.le_add_left _ _)

/-- Consecutive queue traces compose without adding capacity at their shared state. -/
theorem DepartureQueueTrace.append {a b c : Epoch} {x y z : Gwei}
    {first second : List DepartureQueueCall}
    (one : DepartureQueueTrace a x first b y) (two : DepartureQueueTrace b y second c z) :
    DepartureQueueTrace a x (first ++ second) c z := by
  induction one with
  | nil => exact two
  | cons call tail ih => exact .cons call (ih two)

private theorem DepartureQueueTrace.window_le_initialized
    {earliest epoch : Epoch} {available left : Gwei} {calls : List DepartureQueueCall}
    -- The calls form a trace from one queue to another.
    (trace : DepartureQueueTrace earliest available calls epoch left)
    -- A start epoch `start`, a last epoch `high` and a cap `cap` per epoch.
    (start high cap : Nat)
    -- The first queue opens after `start`.
    (later : start < earliest.toNat)
    -- Every call has a rate of at most `cap`.
    (rates : ∀ call ∈ calls, call.rate.toNat ≤ cap)
    -- For each call, the first queue holds at most `cap`, or opens before the call's first epoch.
    (startup : ∀ call ∈ calls, available.toNat ≤ cap ∨ earliest < call.first) :
    -- The calls that exit by `high` spend at most `cap` for each epoch from `start` to `high`.
    ((calls.filter fun call => call.epoch.toNat ≤ high).map fun call => call.amount.toNat).sum ≤
      (high + 1 - start) * cap := by
  cases trace with
  | nil => simp
  | cons call tail =>
    rcases startup call (by simp) with bounded | reset
    · have budget := (DepartureQueueTrace.cons call tail).window_le high cap rates
      have initial : departureQueuePotential high cap call.earliest call.available ≤
          (high + 1 - start) * cap := by
        unfold departureQueuePotential
        split
        · calc
            _ ≤ cap + (high - call.earliest.toNat) * cap := Nat.add_le_add_right bounded _
            _ = (1 + (high - call.earliest.toNat)) * cap := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ _ := Nat.mul_le_mul_right cap (by omega)
        · exact Nat.zero_le _
      exact (Nat.le_add_right _ _).trans (budget.trans initial)
    · exact tail.window_le_of_reset start high cap rates
        (by
          rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_max]
          exact Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp reset) (Nat.le_max_right _ _))
        (by omega)

/-- A call leaves at most the larger of the capacity it found and its rate. -/
private theorem DepartureQueueCall.left_le (call : DepartureQueueCall) :
    call.left.toNat ≤ max call.available.toNat call.rate.toNat := by
  obtain ⟨-, spent, last⟩ := placeInChurnQueue_spend call.computed
  have avail : (if call.earliest < max call.earliest call.first then call.rate
      else call.available).toNat ≤ max call.available.toNat call.rate.toNat := by
    split <;> omega
  rcases last with same | below
  · rw [same, Nat.sub_self, Nat.zero_mul, Nat.add_zero] at spent
    omega
  · omega

/-- A trace of calls with rates at most `cap` leaves at most the larger of its start and `cap`. -/
private theorem DepartureQueueTrace.left_le {earliest epoch : Epoch} {available left : Gwei}
    {calls : List DepartureQueueCall}
    (trace : DepartureQueueTrace earliest available calls epoch left) (cap : Nat)
    (rates : ∀ call ∈ calls, call.rate.toNat ≤ cap) :
    left.toNat ≤ max available.toNat cap := by
  induction trace with
  | nil => exact Nat.le_max_left _ _
  | cons call tail ih =>
    have rest := ih fun c member => rates c (List.mem_cons_of_mem _ member)
    have first := call.left_le
    have rate := rates call (List.mem_cons_self)
    omega

private theorem queue_opened_capacity (envelope : Nat → Nat) (first last rate : Nat)
    (rates : ∀ epoch, first ≤ epoch → epoch < last → rate ≤ envelope epoch) :
    (last - first) * rate ≤ ∑ epoch ∈ Finset.Ico first last, envelope epoch := by
  calc
    _ = ∑ _epoch ∈ Finset.Ico first last, rate := by simp
    _ ≤ _ := Finset.sum_le_sum fun epoch member =>
      rates epoch (Finset.mem_Ico.mp member).1 (Finset.mem_Ico.mp member).2

private theorem queue_capacity_split (envelope : Nat → Nat) (first middle last : Nat)
    (one : first ≤ middle) (two : middle ≤ last) :
    (∑ epoch ∈ Finset.Ico first middle, envelope epoch) +
      (∑ epoch ∈ Finset.Ico middle last, envelope epoch) =
      ∑ epoch ∈ Finset.Ico first last, envelope epoch := by
  rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive first middle last),
    Finset.Ico_union_Ico_eq_Ico one two]

private theorem call_opened_envelope (call : DepartureQueueCall) (envelope : Nat → Nat)
    (rates : ∀ epoch, call.first.toNat ≤ epoch → call.earliest.toNat < epoch →
      epoch ≤ call.epoch.toNat → call.rate.toNat ≤ envelope epoch) :
    call.amount.toNat + call.left.toNat ≤ call.available.toNat +
      ∑ epoch ∈ Finset.Ico (call.earliest.toNat + 1) (call.epoch.toNat + 1),
        envelope epoch := by
  obtain ⟨placed, spent, _⟩ := placeInChurnQueue_spend call.computed
  have placed := UInt64.le_iff_toNat_le.mp placed
  rw [UInt64.toNat_max] at placed
  by_cases reset : call.earliest < max call.earliest call.first
  · have opened : call.earliest.toNat < call.first.toNat := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_max] at reset
      omega
    have capacity := queue_opened_capacity envelope call.first.toNat (call.epoch.toNat + 1)
      call.rate.toNat (fun epoch lower upper => rates epoch lower (by omega) (by omega))
    have included : Finset.Ico call.first.toNat (call.epoch.toNat + 1) ⊆
        Finset.Ico (call.earliest.toNat + 1) (call.epoch.toNat + 1) := by
      intro epoch member
      simp only [Finset.mem_Ico] at member ⊢
      omega
    have enlarged := Finset.sum_le_sum_of_subset_of_nonneg (f := envelope) included
      (fun _ _ _ => Nat.zero_le _)
    rw [ite_eq_left reset, UInt64.toNat_max, Nat.max_eq_right (by omega)] at spent
    have distance : call.epoch.toNat + 1 - call.first.toNat =
        1 + (call.epoch.toNat - call.first.toNat) := by omega
    rw [distance, Nat.add_mul, Nat.one_mul] at capacity
    omega
  · have first : call.first.toNat ≤ call.earliest.toNat := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_max] at reset
      omega
    have capacity := queue_opened_capacity envelope (call.earliest.toNat + 1)
      (call.epoch.toNat + 1) call.rate.toNat
      (fun epoch lower upper => rates epoch (by omega) (by omega) (by omega))
    rw [ite_eq_right reset, UInt64.toNat_max, Nat.max_eq_left first] at spent
    have distance : call.epoch.toNat + 1 - (call.earliest.toNat + 1) =
        call.epoch.toNat - call.earliest.toNat := by omega
    rw [distance] at capacity
    omega

private def queueEnvelopePotential (envelope : Nat → Nat) (high : Nat)
    (epoch : Epoch) (left : Gwei) : Nat :=
  if epoch.toNat ≤ high then left.toNat +
    ∑ n ∈ Finset.Ico (epoch.toNat + 1) (high + 1), envelope n else 0

private theorem call_window_envelope (call : DepartureQueueCall) (envelope : Nat → Nat)
    (high : Nat)
    (rates : ∀ epoch, call.first.toNat ≤ epoch → call.earliest.toNat < epoch →
      epoch ≤ call.epoch.toNat → call.rate.toNat ≤ envelope epoch) :
    (if call.epoch.toNat ≤ high then call.amount.toNat else 0) +
      queueEnvelopePotential envelope high call.epoch call.left ≤
      queueEnvelopePotential envelope high call.earliest call.available := by
  by_cases inside : call.epoch.toNat ≤ high
  · have before := call.epoch_mono.trans inside
    have spent := call_opened_envelope call envelope rates
    have split := queue_capacity_split envelope (call.earliest.toNat + 1)
      (call.epoch.toNat + 1) (high + 1) (by have := call.epoch_mono; omega) (by omega)
    simp only [queueEnvelopePotential, inside, before, ↓reduceIte]
    omega
  · simp only [queueEnvelopePotential, inside, ↓reduceIte, Nat.zero_add]
    exact Nat.zero_le _

private theorem trace_window_envelope {earliest epoch : Epoch} {available left : Gwei}
    {calls : List DepartureQueueCall}
    -- The calls form a trace from one queue to another.
    (trace : DepartureQueueTrace earliest available calls epoch left)
    -- A capacity `envelope` for each epoch, and a last epoch `high`.
    (envelope : Nat → Nat) (high : Nat)
    -- Each call has a rate within the capacity of each epoch it opens, up to its exit epoch.
    (rates : ∀ call ∈ calls, ∀ n, call.first.toNat ≤ n → call.earliest.toNat < n →
      n ≤ call.epoch.toNat → call.rate.toNat ≤ envelope n) :
    -- The calls that exit by `high`, plus the capacity the last queue keeps through `high`.
    ((calls.filter fun call => call.epoch.toNat ≤ high).map (·.amount.toNat)).sum +
      queueEnvelopePotential envelope high epoch left ≤
      -- They are at most the capacity the first queue keeps through `high`.
      queueEnvelopePotential envelope high earliest available := by
  induction trace with
  | nil => simp
  | cons call rest ih =>
    have spent := call_window_envelope call envelope high (rates call (by simp))
    have later := ih (fun c member => rates c (List.mem_cons_of_mem _ member))
    by_cases inside : call.epoch.toNat ≤ high
    · simp only [List.filter_cons, decide_eq_true inside, ↓reduceIte,
        List.map_cons, List.sum_cons]
      rw [ite_eq_left inside] at spent
      omega
    · simp only [List.filter_cons, decide_eq_false inside, Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right inside] at spent
      omega

private theorem queue_capacity_truncate (envelope : Nat → Nat) (lower first last : Nat) :
    (∑ epoch ∈ Finset.Ico first last, if lower ≤ epoch then envelope epoch else 0) =
      ∑ epoch ∈ Finset.Ico (max lower first) last, envelope epoch := by
  have subset : Finset.Ico (max lower first) last ⊆ Finset.Ico first last := by
    intro epoch member
    simp only [Finset.mem_Ico] at member ⊢
    omega
  calc
    _ = ∑ epoch ∈ Finset.Ico (max lower first) last,
        if lower ≤ epoch then envelope epoch else 0 := by
      symm
      apply Finset.sum_subset subset
      intro epoch inside outside
      simp only [Finset.mem_Ico] at inside outside
      rw [ite_eq_right (by omega)]
    _ = _ := Finset.sum_congr rfl fun epoch member => by
      simp only [Finset.mem_Ico] at member
      rw [ite_eq_left (by omega)]

/-- Queue spending through a horizon fits the initial carry and opened capacity. -/
theorem trace_window_envelope_from {earliest epoch : Epoch} {available left : Gwei}
    {calls : List DepartureQueueCall}
    -- The calls form a trace from one queue to another.
    (trace : DepartureQueueTrace earliest available calls epoch left)
    -- A capacity `envelope` for each epoch, a lower epoch `lower` and a last epoch `high`.
    (envelope : Nat → Nat) (lower high : Nat)
    -- Every call has a first epoch at or after `lower`.
    (starts : ∀ call ∈ calls, lower ≤ call.first.toNat)
    -- Each call has a rate within the capacity of each epoch it opens, up to its exit epoch.
    (rates : ∀ call ∈ calls, ∀ n, call.first.toNat ≤ n → call.earliest.toNat < n →
      n ≤ call.epoch.toNat → call.rate.toNat ≤ envelope n) :
    -- The calls that exit by `high` spend at most a bound.
    ((calls.filter fun call => call.epoch.toNat ≤ high).map (·.amount.toNat)).sum ≤
      -- If the first queue opens by `high`, the bound is its churn left plus some capacity.
      if earliest.toNat ≤ high then available.toNat +
        -- That capacity is of each epoch after the first queue and from `lower`, through `high`.
        ∑ n ∈ Finset.Ico (max lower (earliest.toNat + 1)) (high + 1), envelope n
      -- Else the bound is 0.
      else 0 := by
  have bound := trace_window_envelope trace
    (fun n => if lower ≤ n then envelope n else 0) high (by
      intro call member n first after before
      rw [ite_eq_left ((starts call member).trans first)]
      exact rates call member n first after before)
  have spent := Nat.le_trans (Nat.le_add_right _ _) bound
  simpa only [queueEnvelopePotential, queue_capacity_truncate] using spent

/-- Every call in a trace completes at or after the starting queue epoch. -/
private theorem DepartureQueueTrace.earliest_le {earliest epoch : Epoch} {available left : Gwei}
    {calls : List DepartureQueueCall}
    (trace : DepartureQueueTrace earliest available calls epoch left) :
    ∀ call ∈ calls, earliest.toNat ≤ call.epoch.toNat := by
  induction trace with
  | nil => simp
  | cons call tail ih =>
    intro c member
    rcases List.mem_cons.mp member with rfl | later
    · exact DepartureQueueCall.epoch_mono c
    · exact Nat.le_trans (DepartureQueueCall.epoch_mono call) (ih c later)

/-! ## The spend of one epoch -/

/-- What a queue state still lets the calls landing at epoch `target` spend, in their weights.

Before `target` it is one churn `cap` and one straddling call of weight at most `big`.

At `target` it is the churn left there, and after it nothing. -/
private def epochPotential (target cap big : Nat) (earliest : Epoch) (available : Gwei) : Nat :=
  if earliest.toNat < target then cap + big
  else if earliest.toNat = target then available.toNat else 0

/-- One call spends its weight at `target` out of the potential of its input queue. -/
private theorem DepartureQueueCall.epoch_spend (call : DepartureQueueCall)
    (target cap big weight : Nat) (rate : call.rate.toNat ≤ cap)
    (light : weight ≤ call.amount.toNat) (small : weight ≤ big) :
    (if call.epoch.toNat = target then weight else 0) +
      epochPotential target cap big call.epoch call.left ≤
        epochPotential target cap big call.earliest call.available := by
  obtain ⟨placed, spent, last⟩ := placeInChurnQueue_spend call.computed
  have placed := UInt64.le_iff_toNat_le.mp placed
  rw [UInt64.toNat_max] at placed
  unfold epochPotential
  by_cases landed : call.epoch.toNat = target
  · subst landed
    by_cases opened : call.earliest.toNat < call.epoch.toNat
    · -- The queue moved to the epoch: one churn is left at most, after one straddling call.
      simp only [↓reduceIte, opened, Nat.lt_irrefl]
      rcases last with same | below
      · -- The call opened its epoch with a full churn and spends within it.
        have reset : call.earliest < max call.earliest call.first := by
          rw [← same]
          exact UInt64.lt_iff_toNat_lt.mpr opened
        rw [ite_eq_left reset, ← same, Nat.sub_self, Nat.zero_mul, Nat.add_zero] at spent
        omega
      · omega
    · -- The queue was already at the epoch: the call spends the churn left there.
      have equal : call.earliest.toNat = call.epoch.toNat := by
        have := call.epoch_ge.1
        omega
      have unopened : ¬call.earliest < max call.earliest call.first := by
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_max]
        omega
      rw [ite_eq_right unopened, UInt64.toNat_max,
        show max call.earliest.toNat call.first.toNat = call.epoch.toNat by omega,
        Nat.sub_self, Nat.zero_mul, Nat.add_zero] at spent
      simp only [↓reduceIte, Nat.lt_irrefl, equal]
      omega
  · simp only [landed, ↓reduceIte, Nat.zero_add]
    have ordered := call.epoch_ge.1
    by_cases before : call.epoch.toNat < target
    · simp only [before, ↓reduceIte, show call.earliest.toNat < target by omega, Nat.le_refl]
    · simp only [before, ↓reduceIte]
      exact Nat.zero_le _

/-- The weighted calls of a trace that land at one epoch spend at most its queue's potential. -/
theorem DepartureQueueTrace.epoch_le_weighted (target cap big : Nat) :
    -- Calls `items` with weights, and the queues `earliest`, `available` and `epoch`, `left`.
    ∀ (items : List (DepartureQueueCall × Nat)) {earliest epoch : Epoch} {available left : Gwei},
      -- The calls form a trace from the first queue to the second.
      DepartureQueueTrace earliest available (items.map (·.1)) epoch left →
      -- Each rate is at most `cap`.
      (∀ item ∈ items, item.1.rate.toNat ≤ cap ∧
        -- Each weight is at most the amount of its call.
        item.2 ≤ item.1.amount.toNat ∧
        -- Each weight is at most `big`.
        item.2 ≤ big) →
      -- The weights of the calls that exit at `target` are at most a bound.
      ((items.filter fun item => item.1.epoch.toNat = target).map (·.2)).sum ≤
        -- The bound is `cap + big` if the first queue opens before `target`.
        if earliest.toNat < target then cap + big
        -- It is the churn left of the first queue if that queue opens at `target`, and else 0.
        else if earliest.toNat = target then available.toNat else 0 := by
  intro items
  induction items with
  | nil => intro _ _ _ _ _ _; simp
  | cons item rest ih =>
    intro earliest epoch available left trace bounds
    rw [List.map_cons] at trace
    cases trace with
    | cons call tail =>
      obtain ⟨rate, light, small⟩ := bounds item (List.mem_cons_self)
      have spend := DepartureQueueCall.epoch_spend item.1 target cap big item.2 rate light small
      have later := ih tail fun other member => bounds other (List.mem_cons_of_mem _ member)
      unfold epochPotential at spend
      by_cases landed : item.1.epoch.toNat = target
      · simp only [List.filter_cons, landed, decide_true, ↓reduceIte, List.map_cons,
          List.sum_cons]
        rw [ite_eq_left landed] at spend
        omega
      · simp only [List.filter_cons, landed, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [ite_eq_right landed] at spend
        omega

end EthLib.Consensus.DirectSafety
