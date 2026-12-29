module

public import EthLib.Consensus.Proofs.Transition.PendingConsolidations
import Batteries.Data.UInt

/-!
# Proofs: consolidation requests that keep the backlog within its bound before PQ

Before PQ, the earliest consolidation epoch must stay by a deadline for the backlog to fit.

Each accepted consolidation request moves that epoch by its balance over the churn of its state.

The churn can change from one request to the next.

The requests keep the epoch by the deadline if their balances fit a lower churn per epoch.

They must fit an upper churn per epoch, so the two bounds meet when the churn stays fixed.

The requests are linked to the states only through the consolidation queue.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

/-- Remaining churn capacity from `epoch` to `deadline` at per-epoch rate `rate`. -/
private def capacity (deadline rate epoch left : Nat) : Nat :=
  left + (deadline - epoch) * rate

/-- Split remaining churn capacity across an intermediate epoch. -/
private theorem capacity_split {deadline start finish left rate : Nat}
    (ordered : start ≤ finish) (timely : finish ≤ deadline) :
    capacity deadline rate start left =
      left + (finish - start) * rate + (deadline - finish) * rate := by
  unfold capacity
  rw [show deadline - start = (finish - start) + (deadline - finish) by omega,
    Nat.add_mul, Nat.add_assoc]

/-- One placement that starts by the deadline, at a churn of at least `lower`, ends by it.

It spends at most the capacity at `lower` between its first and last epochs. -/
private theorem lowerStep {deadline lower begin available amount finish left churn : Nat}
    (ordered : begin ≤ finish) (faster : lower ≤ churn)
    (spend : left + amount = available + (finish - begin) * churn)
    (slack : finish = begin ∨ left < churn) (timely : begin ≤ deadline)
    (fits : amount ≤ capacity deadline lower begin available) :
    finish ≤ deadline ∧
      capacity deadline lower begin available ≤ amount + capacity deadline lower finish left := by
  have finishTimely : finish ≤ deadline := by
    apply Classical.byContradiction
    intro late
    have slack := slack.resolve_left (by omega)
    have epochs : deadline - begin + 1 ≤ finish - begin := by omega
    have more := Nat.mul_le_mul_right churn epochs
    rw [Nat.add_mul, Nat.one_mul] at more
    have wider := Nat.mul_le_mul_left (deadline - begin) faster
    unfold capacity at fits
    omega
  have covered := Nat.mul_le_mul_left (finish - begin) faster
  rw [capacity_split ordered finishTimely]
  unfold capacity
  exact ⟨finishTimely, by omega⟩

/-- Place one churn call in a churn queue. -/
private def placeCall (queue : ChurnQueue) (call : ChurnCall) : Except ArithError ChurnQueue :=
  placeInChurnQueue queue call.firstEpoch call.perEpochChurn call.amount

/-- The sum of the amounts of the churn calls. -/
private def demand (calls : List ChurnCall) : Nat :=
  (calls.map fun call => call.amount.toNat).sum

/-- Each nonempty suffix fits one churn `k` per epoch from its first epoch through `d`. -/
private def suffixFits (calls : List ChurnCall) (d k : Nat) : Prop :=
  ∀ previous head tail, calls = previous ++ head :: tail →
    demand (head :: tail) ≤ (d - head.firstEpoch.toNat + 1) * k

/-- The suffixes of a list with a head fit when the whole list and the tail's suffixes fit. -/
private theorem suffixFits_cons {call : ChurnCall} {calls : List ChurnCall} {d k : Nat} :
    suffixFits (call :: calls) d k ↔
      demand (call :: calls) ≤ (d - call.firstEpoch.toNat + 1) * k ∧ suffixFits calls d k := by
  constructor
  · intro fits
    exact ⟨fits [] call calls rfl, fun previous head tail eq =>
      fits (call :: previous) head tail (congrArg (call :: ·) eq)⟩
  · rintro ⟨first, rest⟩ previous head tail eq
    cases previous with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at eq
      rcases eq with ⟨rfl, rfl⟩
      exact first
    | cons pre previous =>
      exact rest previous head tail (List.cons.inj eq).2

/-- What one placement spends, in natural numbers. -/
private theorem spendCall {q out : ChurnQueue} {call : ChurnCall}
    -- Placing `call` into `q` succeeds with `out`.
    (placed : placeCall q call = .ok out) :
    -- Starting epoch and starting balance of the placement.
    let b := max q.epoch.toNat call.firstEpoch.toNat
    let a := if q.epoch.toNat < call.firstEpoch.toNat then call.perEpochChurn.toNat
      else q.churnLeft.toNat
    -- The output epoch does not precede `b`.
    b ≤ out.epoch.toNat ∧
      -- Spent demand plus remaining churn equals initial churn plus added epochs.
      out.churnLeft.toNat + call.amount.toNat =
        a + (out.epoch.toNat - b) * call.perEpochChurn.toNat ∧
      -- Either the epoch stays at `b` or remaining churn is strictly below the per-epoch rate.
      (out.epoch.toNat = b ∨ out.churnLeft.toNat < call.perEpochChurn.toNat) := by
  obtain ⟨epoch, left⟩ := q
  obtain ⟨result, rest⟩ := out
  obtain ⟨ordered, spent, slack⟩ := placeInChurnQueue_spend placed
  simp only [UInt64.max_def, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at *
  by_cases order : epoch.toNat ≤ call.firstEpoch.toNat
  · by_cases eq : epoch.toNat = call.firstEpoch.toNat
    · have same := UInt64.toNat_inj.mp eq
      simp [same] at ordered spent slack ⊢
      exact ⟨ordered, spent, slack.imp (congrArg UInt64.toNat) id⟩
    · have lt : epoch.toNat < call.firstEpoch.toNat := by omega
      simp [order, lt] at ordered spent slack ⊢
      exact ⟨ordered, spent, slack.imp (congrArg UInt64.toNat) id⟩
  · have rev : call.firstEpoch.toNat ≤ epoch.toNat := by omega
    have notLt : ¬ epoch.toNat < call.firstEpoch.toNat := by omega
    simp [order, notLt, Nat.max_eq_left rev] at ordered spent slack ⊢
    exact ⟨ordered, spent, slack.imp (congrArg UInt64.toNat) id⟩

/-- Calls at churns of at least `k` that fit by `d` at `k` per epoch end by `d`. -/
private theorem foldLower {d k : Nat} {calls : List ChurnCall} {q out : ChurnQueue}
    (folded : calls.foldlM placeCall q = .ok out)
    (opens : q.epoch.toNat ≤ d)
    (rates : ∀ call ∈ calls, call.firstEpoch.toNat ≤ d ∧ k ≤ call.perEpochChurn.toNat)
    (total : demand calls ≤ capacity d k q.epoch.toNat q.churnLeft.toNat)
    (suffix : suffixFits calls d k) : out.epoch.toNat ≤ d := by
  induction calls generalizing q with
  | nil =>
    cases Except.ok.inj folded
    exact opens
  | cons call calls ih =>
    cases placed : placeCall q call with
    | error err => simp [List.foldlM_cons, placed, bind, Except.bind] at folded
    | ok next =>
      have tailFold : calls.foldlM placeCall next = .ok out := by
        simpa [List.foldlM_cons, placed, bind, Except.bind] using folded
      have ⟨firstTimely, lower⟩ := rates call (by simp)
      have ⟨headFits, tailFits⟩ := suffixFits_cons.mp suffix
      obtain ⟨ordered, spent, slack⟩ := spendCall placed
      simp only [demand, List.map_cons, List.sum_cons] at headFits total
      by_cases reset : q.epoch.toNat < call.firstEpoch.toNat
      · have first := Nat.le_of_lt reset
        simp only [Nat.max_eq_right first, ite_eq_left reset] at ordered spent slack
        have cap : (d - call.firstEpoch.toNat + 1) * k ≤
            capacity d k call.firstEpoch.toNat call.perEpochChurn.toNat := by
          rw [Nat.add_mul, Nat.one_mul]
          unfold capacity
          omega
        have ⟨timely, balance⟩ := lowerStep ordered lower spent slack firstTimely (by omega)
        exact ih tailFold timely (fun a ha => rates a (by simp [ha])) (by
          unfold demand
          omega) tailFits
      · have first : call.firstEpoch.toNat ≤ q.epoch.toNat := by omega
        simp only [Nat.max_eq_left first, ite_eq_right reset] at ordered spent slack
        have ⟨timely, balance⟩ := lowerStep ordered lower spent slack opens (by omega)
        exact ih tailFold timely (fun a ha => rates a (by simp [ha])) (by
          unfold demand
          omega) tailFits

/-- Calls at rates up to `k`, from a queue with at most `k` left, start by the last queue epoch.

Each nonempty suffix of them fits one churn `k` per epoch from its first epoch to that epoch. -/
private theorem foldUpper {k : Nat} {calls : List ChurnCall} {q out : ChurnQueue}
    (folded : calls.foldlM placeCall q = .ok out) (left : q.churnLeft.toNat ≤ k)
    (rates : ∀ call ∈ calls, call.perEpochChurn.toNat ≤ k) :
    (∀ call ∈ calls, call.firstEpoch.toNat ≤ out.epoch.toNat) ∧
      suffixFits calls out.epoch.toNat k := by
  induction calls generalizing q with
  | nil => exact ⟨by simp, fun previous head tail eq => by simp at eq⟩
  | cons call calls ih =>
    cases placed : placeCall q call with
    | error err => simp [List.foldlM_cons, placed, bind, Except.bind] at folded
    | ok next =>
      have tailFold : calls.foldlM placeCall next = .ok out := by
        simpa [List.foldlM_cons, placed, bind, Except.bind] using folded
      have upper := rates call (by simp)
      obtain ⟨_, spent, slack⟩ := spendCall placed
      have nextLeft : next.churnLeft.toNat ≤ k := by
        rcases slack with same | less
        · rw [same, Nat.sub_self, Nat.zero_mul, Nat.add_zero] at spent
          split at spent <;> omega
        · omega
      obtain ⟨firsts, suffix⟩ := ih tailFold nextLeft (fun a ha => rates a (by simp [ha]))
      -- The queue as the call opens it places the call alike, so the window bound covers the list.
      have opened : placeInChurnQueue
          { epoch := max q.epoch call.firstEpoch
            churnLeft := if q.epoch < max q.epoch call.firstEpoch then call.perEpochChurn
              else q.churnLeft }
          call.firstEpoch call.perEpochChurn call.amount = .ok next := by
        rw [← placeInChurnQueue_normalize]
        exact placed
      obtain ⟨reached, window⟩ := placeInChurnQueue_window_le k (call :: calls)
        (max q.epoch call.firstEpoch)
        (if q.epoch < max q.epoch call.firstEpoch then call.perEpochChurn else q.churnLeft)
        out.epoch out.churnLeft rates (by
          simp only [List.foldlM_cons, opened, bind, Except.bind]
          exact tailFold)
      have available : (if q.epoch < max q.epoch call.firstEpoch then call.perEpochChurn
          else q.churnLeft).toNat ≤ k := by
        split <;> omega
      rw [UInt64.toNat_max] at reached
      rw [UInt64.toNat_max] at window
      have room := Nat.mul_le_mul_right k (show out.epoch.toNat -
          max q.epoch.toNat call.firstEpoch.toNat ≤ out.epoch.toNat - call.firstEpoch.toNat by
        omega)
      refine ⟨fun c member => ?_, suffixFits_cons.mpr ⟨?_, suffix⟩⟩
      · rcases List.mem_cons.mp member with rfl | later
        · omega
        · exact firsts c later
      · rw [Nat.add_mul, Nat.one_mul]
        unfold demand
        omega

/-- Read the consolidation churn queue of a state from Electra onward. -/
private def consolidationQueue {preset : Preset} {fork : Fork} (electra : .pectra ≤ fork)
    (state : BeaconState preset fork) : ChurnQueue :=
  { epoch := state.earliestConsolidationEpoch electra
    churnLeft := state.consolidationBalanceToConsume electra }

/-- An accepted consolidation request places its call in the consolidation churn queue. -/
private theorem placeCall_of_accepted {preset : Preset} {fork : Fork} {electra : .pectra ≤ fork}
    {config : Config} {before after : BeaconState preset fork} {request : ConsolidationRequest}
    {sourceIndex targetIndex : ValidatorIndex} {source target : Validator} {call : ChurnCall}
    -- The consolidation request meets every acceptance condition.
    (accepted : ConsolidationAccepted config before electra request sourceIndex source
      targetIndex target)
    -- Processing the request produces `after`.
    (processed : processConsolidationRequest config before electra request = .ok after)
    -- The activation exit epoch matches `call.firstEpoch`.
    (first : computeActivationExitEpoch preset (getCurrentEpoch before) = .ok call.firstEpoch)
    -- The consolidation churn limit matches `call.perEpochChurn`.
    (churn : getConsolidationChurnLimit config before = .ok call.perEpochChurn)
    -- The demanded amount is the source effective balance.
    (amount : call.amount = source.effectiveBalance) :
    -- The consolidation queue advances by placing `call`.
    placeCall (consolidationQueue electra before) call =
      .ok (consolidationQueue electra after) := by
  rw [processConsolidationRequest_eq_queueConsolidation accepted] at processed
  obtain ⟨run, rfl⟩ := queueConsolidation_steps processed
  obtain ⟨_, written⟩ := setValidator_ok run.writtenOk
  have firstEq := Except.ok.inj (first.symm.trans run.churn.firstEpochOk)
  have rateEq := Except.ok.inj (churn.symm.trans run.churn.perEpochChurnOk)
  unfold placeCall consolidationQueue
  rw [firstEq, rateEq, amount]
  change placeInChurnQueue _ _ _ _ = Except.ok
    { epoch := run.written.earliestConsolidationEpoch electra
      churnLeft := run.written.consolidationBalanceToConsume electra }
  rw [written]
  exact run.churn.placed

/-- Placements from each queue of a sequence to the next fold into one, from the first queue. -/
private theorem foldBoundaries {calls : List ChurnCall} {queue : Nat → ChurnQueue}
    (steps : ∀ i (inside : i < calls.length),
      placeCall (queue i) calls[i] = .ok (queue (i + 1))) :
    calls.foldlM placeCall (queue 0) = .ok (queue calls.length) := by
  induction calls generalizing queue with
  | nil => rfl
  | cons call calls ih =>
    have first : placeCall (queue 0) call = .ok (queue 1) := steps 0 (by simp)
    simp only [List.foldlM_cons, first, bind, Except.bind, List.length_cons]
    exact ih (queue := fun i => queue (i + 1)) (fun i hi => steps (i + 1) (by simpa using hi))

/-- Before PQ, the last earliest consolidation epoch with a consolidation backlog that fits.

It is the fork epoch of PQ plus the delay for unregistered validators, less the minimum delay. -/
def pqConsolidationDeadline (config : Config) : Nat :=
  config.PQ_FORK_EPOCH.toNat + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat -
    config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat

/-- Churn calls fit by a deadline at a churn `rate` per epoch, from a queue at `start` with `carry`.

The bounds read the rate only, not the churn of each call. -/
structure ChurnDemandFits (calls : List ChurnCall) (start carry deadline rate : Nat) : Prop where
  -- The queue opens by the deadline.
  opens : start ≤ deadline
  -- Each call may start by the deadline.
  firstEpochs : ∀ call ∈ calls, call.firstEpoch.toNat ≤ deadline
  -- The amounts fit the carry plus one churn per epoch after `start`, through the deadline.
  total : (calls.map fun call => call.amount.toNat).sum ≤ carry + (deadline - start) * rate
  -- Each nonempty suffix fits one churn per epoch from the first epoch of its head to the deadline.
  suffix : ∀ previous head tail, calls = previous ++ head :: tail →
    ((head :: tail).map fun call => call.amount.toNat).sum ≤
      (deadline - head.firstEpoch.toNat + 1) * rate

/-- From Electra, each call comes from an accepted consolidation request between two states.

Call `i` reads the state before its request, which matches state `i` on the consolidation queue.

The state after the request matches state `i + 1` there, so other steps that keep it may follow. -/
def ConsolidationRequestSteps {preset : Preset} {fork : Fork} (config : Config)
    (electra : .pectra ≤ fork) (calls : List ChurnCall) (states : Nat → BeaconState preset fork) :
    Prop :=
  ∀ i (inside : i < calls.length),
    ∃ (before after : BeaconState preset fork) (request : ConsolidationRequest)
      (sourceIndex targetIndex : ValidatorIndex) (source target : Validator),
      -- The request is accepted at `before` and leads to `after`.
      ConsolidationAccepted config before electra request sourceIndex source targetIndex target ∧
      processConsolidationRequest config before electra request = .ok after ∧
      -- The call takes the first epoch, the churn and the source balance that the request reads.
      computeActivationExitEpoch preset (getCurrentEpoch before) = .ok calls[i].firstEpoch ∧
      getConsolidationChurnLimit config before = .ok calls[i].perEpochChurn ∧
      calls[i].amount = source.effectiveBalance ∧
      -- The queue of `before` is that of state `i`.
      before.earliestConsolidationEpoch electra = (states i).earliestConsolidationEpoch electra ∧
      before.consolidationBalanceToConsume electra =
        (states i).consolidationBalanceToConsume electra ∧
      -- The queue of `after` is that of state `i + 1`.
      after.earliestConsolidationEpoch electra =
        (states (i + 1)).earliestConsolidationEpoch electra ∧
      after.consolidationBalanceToConsume electra =
        (states (i + 1)).consolidationBalanceToConsume electra

/-- Consolidation requests between the states fold their calls from the first queue to the last. -/
private theorem foldRequests {preset : Preset} {fork : Fork} {config : Config}
    {electra : .pectra ≤ fork} {calls : List ChurnCall} {states : Nat → BeaconState preset fork}
    (steps : ConsolidationRequestSteps config electra calls states) :
    calls.foldlM placeCall (consolidationQueue electra (states 0)) =
      .ok (consolidationQueue electra (states calls.length)) := by
  refine foldBoundaries (calls := calls) (queue := fun i => consolidationQueue electra (states i))
    fun i hi => ?_
  obtain ⟨_, _, _, _, _, _, _, accepted, processed, first, rate, amount,
    beforeEpoch, beforeLeft, afterEpoch, afterLeft⟩ := steps i hi
  have placed := placeCall_of_accepted accepted processed first rate amount
  unfold consolidationQueue at placed ⊢
  rw [beforeEpoch, beforeLeft, afterEpoch, afterLeft] at placed
  exact placed

/-- Consolidation requests whose calls fit by the deadline at a lower churn leave a backlog that
fits. -/
theorem consolidationBacklogBounded_of_churnDemandFits
    {preset : Preset} {fork : Fork} {config : Config} {electra : .pectra ≤ fork}
    {calls : List ChurnCall} {states : Nat → BeaconState preset fork} {lower : Nat}
    -- The minimum delay is at most the fork epoch of PQ plus the delay for unregistered validators.
    (delayFits : config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
      config.PQ_FORK_EPOCH.toNat + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- Each call comes from an accepted consolidation request between two states.
    (steps : ConsolidationRequestSteps config electra calls states)
    -- Each call has a churn of at least `lower` per epoch.
    (rates : ∀ call ∈ calls, lower ≤ call.perEpochChurn.toNat)
    -- The calls fit by the deadline at `lower` per epoch, from the queue of the first state.
    (fits : ChurnDemandFits calls ((states 0).earliestConsolidationEpoch electra).toNat
      ((states 0).consolidationBalanceToConsume electra).toNat (pqConsolidationDeadline config)
      lower) :
    -- The last state has a consolidation backlog that fits.
    ConsolidationBacklogBounded config (states calls.length) := by
  have bounded := foldLower (foldRequests steps) fits.opens
    (fun call member => ⟨fits.firstEpochs call member, rates call member⟩) fits.total fits.suffix
  intro _ _
  change ((states calls.length).earliestConsolidationEpoch electra).toNat ≤
    pqConsolidationDeadline config at bounded
  unfold pqConsolidationDeadline at bounded
  omega

/-- Before PQ, consolidation requests that leave a backlog that fits have calls that fit by the
deadline at an upper churn.

With one churn for both, and at most that churn left at the start, the two theorems meet. -/
theorem churnDemandFits_of_consolidationBacklogBounded
    {preset : Preset} {fork : Fork} {config : Config} {electra : .pectra ≤ fork}
    {calls : List ChurnCall} {states : Nat → BeaconState preset fork} {upper : Nat}
    -- The fork is before PQ.
    (prePq : fork < .pq)
    -- Each call comes from an accepted consolidation request between two states.
    (steps : ConsolidationRequestSteps config electra calls states)
    -- Each call has a churn of at most `upper` per epoch.
    (rates : ∀ call ∈ calls, call.perEpochChurn.toNat ≤ upper)
    -- The churn left in the queue of the first state is at most `upper`.
    (carry : ((states 0).consolidationBalanceToConsume electra).toNat ≤ upper)
    -- The last state has a consolidation backlog that fits.
    (bounded : ConsolidationBacklogBounded config (states calls.length)) :
    -- The calls fit by the deadline at `upper` per epoch, from the queue of the first state.
    ChurnDemandFits calls ((states 0).earliestConsolidationEpoch electra).toNat
      ((states 0).consolidationBalanceToConsume electra).toNat (pqConsolidationDeadline config)
      upper := by
  have folded := foldRequests steps
  have closes : ((states calls.length).earliestConsolidationEpoch electra).toNat ≤
      pqConsolidationDeadline config := by
    have fitted := bounded electra prePq
    unfold pqConsolidationDeadline
    omega
  obtain ⟨reached, spent⟩ := placeInChurnQueue_window_le upper calls _ _ _ _ rates folded
  obtain ⟨firsts, suffix⟩ := foldUpper folded carry rates
  have room := Nat.mul_le_mul_right upper (Nat.sub_le_sub_right closes
    ((states 0).earliestConsolidationEpoch electra).toNat)
  refine
    { opens := by
        change _ ≤ ((states calls.length).earliestConsolidationEpoch electra).toNat at reached
        omega
      firstEpochs := fun call member => (firsts call member).trans closes
      total := by
        change _ + _ ≤ ((states 0).consolidationBalanceToConsume electra).toNat +
          (((states calls.length).earliestConsolidationEpoch electra).toNat -
            ((states 0).earliestConsolidationEpoch electra).toNat) * upper at spent
        omega
      suffix := fun previous head tail eq => (suffix previous head tail eq).trans
        (Nat.mul_le_mul_right upper (Nat.add_le_add_right (Nat.sub_le_sub_right closes _) 1)) }

end EthLib.Consensus
