module

public import EthLib.Consensus.Proofs.Transition.PendingConsolidations
public import EthLib.Consensus.Proofs.Transition.Requests

/-!
# Proofs: deadline bounds for pre-PQ consolidation requests

Opening and suffix demand bounds bound pre-PQ consolidation backlog deadlines.

At a lower rate bound they suffice, and at an upper rate bound they are necessary.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base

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

/-- One queue placement step preserves timeliness and lower-bounds remaining capacity. -/
private theorem lowerStep {d k b a x e r c : Nat}
    (start : b ≤ e) (rate : k ≤ c)
    (spend : r + x = a + (e - b) * c)
    (slack : e = b ∨ r < c) (timely : b ≤ d)
    (fits : x ≤ capacity d k b a) :
    e ≤ d ∧ capacity d k b a ≤ x + capacity d k e r := by
  have endTimely : e ≤ d := by
    apply Classical.byContradiction
    intro late
    have slack := slack.resolve_left (by omega)
    have epochs : d - b + 1 ≤ e - b := by omega
    have more := Nat.mul_le_mul_right c epochs
    rw [Nat.add_mul, Nat.one_mul] at more
    have wider := Nat.mul_le_mul_left (d - b) rate
    unfold capacity at fits
    omega
  have covered := Nat.mul_le_mul_left (e - b) rate
  rw [capacity_split start endTimely]
  unfold capacity
  exact ⟨endTimely, by omega⟩

/-- One queue placement step upper-bounds spent demand plus remaining capacity. -/
private theorem upperStep {d k b a x e r c : Nat}
    (start : b ≤ e) (rate : c ≤ k)
    (spend : r + x = a + (e - b) * c)
    (timely : e ≤ d) :
    x + capacity d k e r ≤ capacity d k b a := by
  have covered := Nat.mul_le_mul_left (e - b) rate
  rw [capacity_split start timely]
  unfold capacity
  omega

/-- Place one churn call into the consolidation churn queue. -/
private def placeCall (queue : ChurnQueue) (call : ChurnCall) : Except ArithError ChurnQueue :=
  placeInChurnQueue queue call.firstEpoch call.perEpochChurn call.amount

/-- Total consolidation balance demanded by a list of churn calls. -/
private def demand (calls : List ChurnCall) : Nat :=
  (calls.map fun call => call.amount.toNat).sum

/-- Every nonempty suffix fits within the deadline at rate `k`. -/
private def suffixFits (calls : List ChurnCall) (d k : Nat) : Prop :=
  ∀ previous head tail, calls = previous ++ head :: tail →
    demand (head :: tail) ≤ (d - head.firstEpoch.toNat + 1) * k

/-- Unfold `suffixFits` on a cons list. -/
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

/-- Unpack `placeInChurnQueue_spend` in natural numbers for a single churn call. -/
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

/-- Fold lower-bound timeliness across a list of churn calls. -/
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

/-- Fold upper-bound demand necessity across a list of churn calls. -/
private theorem foldUpper {d k : Nat} {calls : List ChurnCall} {q out : ChurnQueue}
    (folded : calls.foldlM placeCall q = .ok out)
    (closes : out.epoch.toNat ≤ d) (left : q.churnLeft.toNat ≤ k)
    (rates : ∀ call ∈ calls, call.perEpochChurn.toNat ≤ k) :
    q.epoch.toNat ≤ d ∧ demand calls ≤ capacity d k q.epoch.toNat q.churnLeft.toNat ∧
      suffixFits calls d k := by
  induction calls generalizing q with
  | nil =>
    cases Except.ok.inj folded
    exact ⟨closes, Nat.zero_le _, fun previous head tail eq => by simp at eq⟩
  | cons call calls ih =>
    cases placed : placeCall q call with
    | error err => simp [List.foldlM_cons, placed, bind, Except.bind] at folded
    | ok next =>
      have tailFold : calls.foldlM placeCall next = .ok out := by
        simpa [List.foldlM_cons, placed, bind, Except.bind] using folded
      have upper := rates call (by simp)
      obtain ⟨ordered, spent, slack⟩ := spendCall placed
      have nextLeft : next.churnLeft.toNat ≤ k := by
        rcases slack with same | less
        · rw [same, Nat.sub_self, Nat.zero_mul, Nat.add_zero] at spent
          split at spent <;> omega
        · omega
      obtain ⟨timely, total, suffix⟩ :=
        ih tailFold nextLeft (fun a ha => rates a (by simp [ha]))
      have qTimely : q.epoch.toNat ≤ d :=
        Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) ordered) timely
      have firstTimely : call.firstEpoch.toNat ≤ d :=
        Nat.le_trans (Nat.le_trans (Nat.le_max_right ..) ordered) timely
      refine ⟨qTimely, ?_, suffixFits_cons.mpr ⟨?_, suffix⟩⟩
      all_goals simp only [demand, List.map_cons, List.sum_cons] at total ⊢
      · by_cases reset : q.epoch.toNat < call.firstEpoch.toNat
        · have first := Nat.le_of_lt reset
          simp only [Nat.max_eq_right first, ite_eq_left reset] at spent ordered
          have balance := upperStep ordered upper spent timely
          have room := Nat.mul_le_mul_right k
            (show d - call.firstEpoch.toNat + 1 ≤ d - q.epoch.toNat by omega)
          rw [Nat.add_mul, Nat.one_mul] at room
          unfold capacity at balance ⊢
          unfold capacity at total
          omega
        · have first : call.firstEpoch.toNat ≤ q.epoch.toNat := by omega
          simp only [Nat.max_eq_left first, ite_eq_right reset] at spent ordered
          have balance := upperStep ordered upper spent timely
          omega
      · rw [Nat.add_mul, Nat.one_mul]
        by_cases reset : q.epoch.toNat < call.firstEpoch.toNat
        · have first := Nat.le_of_lt reset
          simp only [Nat.max_eq_right first, ite_eq_left reset] at spent ordered
          have balance := upperStep ordered upper spent timely
          unfold capacity at balance total
          omega
        · have first : call.firstEpoch.toNat ≤ q.epoch.toNat := by omega
          simp only [Nat.max_eq_left first, ite_eq_right reset] at spent ordered
          have balance := upperStep ordered upper spent timely
          have room := Nat.mul_le_mul_right k
            (show d - q.epoch.toNat ≤ d - call.firstEpoch.toNat by omega)
          unfold capacity at balance total
          omega

/-- Read the consolidation churn queue of a state from Electra onward. -/
private def consolidationQueue {preset : Preset} {fork : Fork} (electra : .pectra ≤ fork)
    (state : BeaconState preset fork) : ChurnQueue :=
  { epoch := state.earliestConsolidationEpoch electra
    churnLeft := state.consolidationBalanceToConsume electra }

/-- An accepted consolidation request places its call into the consolidation churn queue. -/
private theorem request_places {preset : Preset} {fork : Fork} {electra : .pectra ≤ fork}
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

/-- Fold step-by-step queue placements into a list `foldlM`. -/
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

/-- Fold accepted consolidation requests along a sequence of boundary states. -/
private theorem foldRequests {preset : Preset} {fork : Fork} {config : Config}
    -- The fork is at Electra or later.
    {electra : .pectra ≤ fork} {calls : List ChurnCall} {states : Nat → BeaconState preset fork}
    -- Each call comes from an accepted consolidation request matching the boundary states.
    (requests : ∀ i (inside : i < calls.length),
      ∃ (before after : BeaconState preset fork) (request : ConsolidationRequest)
        (sourceIndex targetIndex : ValidatorIndex) (source target : Validator),
        ConsolidationAccepted config before electra request sourceIndex source targetIndex target ∧
        processConsolidationRequest config before electra request = .ok after ∧
        computeActivationExitEpoch preset (getCurrentEpoch before) = .ok calls[i].firstEpoch ∧
        getConsolidationChurnLimit config before = .ok calls[i].perEpochChurn ∧
        calls[i].amount = source.effectiveBalance ∧
        before.earliestConsolidationEpoch electra = (states i).earliestConsolidationEpoch electra ∧
        before.consolidationBalanceToConsume electra =
          (states i).consolidationBalanceToConsume electra ∧
        after.earliestConsolidationEpoch electra =
          (states (i + 1)).earliestConsolidationEpoch electra ∧
        after.consolidationBalanceToConsume electra =
          (states (i + 1)).consolidationBalanceToConsume electra) :
    -- Folding `placeCall` across `calls` advances the queue from `states 0` to the final state.
    calls.foldlM placeCall (consolidationQueue electra (states 0)) =
      .ok (consolidationQueue electra (states calls.length)) := by
  refine foldBoundaries (calls := calls) (queue := fun i => consolidationQueue electra (states i))
    fun i hi => ?_
  obtain ⟨_, _, _, _, _, _, _, accepted, processed, first, rate, amount,
    beforeEpoch, beforeLeft, afterEpoch, afterLeft⟩ := requests i hi
  have placed := request_places accepted processed first rate amount
  unfold consolidationQueue at placed ⊢
  rw [beforeEpoch, beforeLeft, afterEpoch, afterLeft] at placed
  exact placed

/-- Opening and suffix demand bounds at a lower churn rate certify the pre-PQ backlog bound. -/
theorem consolidationBacklogBounded_of_requestDeadlines
    {preset : Preset} {fork : Fork} {config : Config}
    -- The fork is at Electra or later.
    (electra : .pectra ≤ fork)
    -- The workload calls, boundary states, and lower bound on per-epoch churn.
    (calls : List ChurnCall) (states : Nat → BeaconState preset fork) (lower : Nat)
    -- The withdrawal delay fits inside the pre-PQ deadline.
    (delayFits : config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
      config.PQ_FORK_EPOCH.toNat + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- Each call comes from an accepted consolidation request matching the boundary states.
    (requests : ∀ i (inside : i < calls.length),
      ∃ (before after : BeaconState preset fork) (request : ConsolidationRequest)
        (sourceIndex targetIndex : ValidatorIndex) (source target : Validator),
        ConsolidationAccepted config before electra request sourceIndex source targetIndex target ∧
        processConsolidationRequest config before electra request = .ok after ∧
        computeActivationExitEpoch preset (getCurrentEpoch before) = .ok calls[i].firstEpoch ∧
        getConsolidationChurnLimit config before = .ok calls[i].perEpochChurn ∧
        calls[i].amount = source.effectiveBalance ∧
        before.earliestConsolidationEpoch electra = (states i).earliestConsolidationEpoch electra ∧
        before.consolidationBalanceToConsume electra =
          (states i).consolidationBalanceToConsume electra ∧
        after.earliestConsolidationEpoch electra =
          (states (i + 1)).earliestConsolidationEpoch electra ∧
        after.consolidationBalanceToConsume electra =
          (states (i + 1)).consolidationBalanceToConsume electra)
    -- The initial earliest consolidation epoch does not exceed the deadline.
    (opens : ((states 0).earliestConsolidationEpoch electra).toNat ≤
      config.PQ_FORK_EPOCH.toNat + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat -
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- Each request starts by the deadline with churn at least `lower`.
    (rates : ∀ call ∈ calls,
      call.firstEpoch.toNat ≤
        config.PQ_FORK_EPOCH.toNat + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat -
          config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ∧
      lower ≤ call.perEpochChurn.toNat)
    -- Total demand fits in the opening carry plus remaining capacity at rate `lower`.
    (total : (calls.map fun call => call.amount.toNat).sum ≤
      ((states 0).consolidationBalanceToConsume electra).toNat +
        (config.PQ_FORK_EPOCH.toNat + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat -
          config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat -
          ((states 0).earliestConsolidationEpoch electra).toNat) * lower)
    -- Every nonempty suffix fits in its remaining epochs at rate `lower`.
    (suffix : ∀ previous head tail, calls = previous ++ head :: tail →
      ((head :: tail).map fun call => call.amount.toNat).sum ≤
        (config.PQ_FORK_EPOCH.toNat + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat -
          config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat - head.firstEpoch.toNat + 1) * lower) :
    -- The final state satisfies the pre-PQ consolidation backlog bound.
    ConsolidationBacklogBounded config (states calls.length) := by
  have folded := foldRequests requests
  have bounded := foldLower folded opens rates total suffix
  intro witness _
  change ((states calls.length).earliestConsolidationEpoch electra).toNat ≤ _ at bounded
  omega

/-- A pre-PQ backlog bound implies opening and suffix demand bounds at an upper rate. -/
theorem requestDeadlines_of_consolidationBacklogBounded
    {preset : Preset} {fork : Fork} {config : Config}
    -- The fork is between Electra and PQ.
    (electra : .pectra ≤ fork) (prePq : fork < .pq)
    -- The workload calls, boundary states, and upper bound on per-epoch churn.
    (calls : List ChurnCall) (states : Nat → BeaconState preset fork) (upper : Nat)
    -- The withdrawal delay fits inside the pre-PQ deadline.
    (delayFits : config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
      config.PQ_FORK_EPOCH.toNat + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The initial balance to consume does not exceed `upper`.
    (carry : ((states 0).consolidationBalanceToConsume electra).toNat ≤ upper)
    -- Each call comes from an accepted consolidation request matching the boundary states.
    (requests : ∀ i (inside : i < calls.length),
      ∃ (before after : BeaconState preset fork) (request : ConsolidationRequest)
        (sourceIndex targetIndex : ValidatorIndex) (source target : Validator),
        ConsolidationAccepted config before electra request sourceIndex source targetIndex target ∧
        processConsolidationRequest config before electra request = .ok after ∧
        computeActivationExitEpoch preset (getCurrentEpoch before) = .ok calls[i].firstEpoch ∧
        getConsolidationChurnLimit config before = .ok calls[i].perEpochChurn ∧
        calls[i].amount = source.effectiveBalance ∧
        before.earliestConsolidationEpoch electra = (states i).earliestConsolidationEpoch electra ∧
        before.consolidationBalanceToConsume electra =
          (states i).consolidationBalanceToConsume electra ∧
        after.earliestConsolidationEpoch electra =
          (states (i + 1)).earliestConsolidationEpoch electra ∧
        after.consolidationBalanceToConsume electra =
          (states (i + 1)).consolidationBalanceToConsume electra)
    -- Each request has churn at most `upper`.
    (rates : ∀ call ∈ calls, call.perEpochChurn.toNat ≤ upper)
    -- The final state satisfies the pre-PQ consolidation backlog bound.
    (bounded : ConsolidationBacklogBounded config (states calls.length)) :
    -- The pre-PQ deadline epoch for earliest consolidation.
    let deadline := config.PQ_FORK_EPOCH.toNat +
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat -
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat
    -- The initial earliest consolidation epoch.
    let start := ((states 0).earliestConsolidationEpoch electra).toNat
    -- Total demand fits in the opening carry plus remaining capacity at rate `upper`,
    (calls.map fun call => call.amount.toNat).sum ≤
      ((states 0).consolidationBalanceToConsume electra).toNat + (deadline - start) * upper ∧
    -- and every nonempty suffix fits in its remaining epochs at rate `upper`.
    ∀ previous head tail, calls = previous ++ head :: tail →
      ((head :: tail).map fun call => call.amount.toNat).sum ≤
        (deadline - head.firstEpoch.toNat + 1) * upper := by
  have folded := foldRequests requests
  have closes : (consolidationQueue electra (states calls.length)).epoch.toNat ≤
      config.PQ_FORK_EPOCH.toNat + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat -
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
    have h := bounded electra prePq
    change ((states calls.length).earliestConsolidationEpoch electra).toNat ≤ _
    omega
  exact (foldUpper folded closes carry rates).2

end EthLib.Consensus
