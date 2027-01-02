module

public import EthLib.Consensus.Proofs.Transition.ConsolidationDeadlines
public import EthLib.Consensus.Proofs.Transition.DepartureQueue.Sites
-- The block trace pairs each indexed call with the request that made it.
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Sites

/-!
# Proofs: consolidation demand before PQ

The [EIP-7251] requests that queue a consolidation spend their sources' effective balances.

Their demand up to the crossing bounds the backlog at the input to the slot that reaches PQ.

[EIP-7251]: https://eips.ethereum.org/EIPS/eip-7251#consensus-layer-1
-/

@[expose] public section

namespace EthLib.Consensus

open Base DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {first last : ForkedBeaconState preset}

/-- The inputs of the accepted requests are exactly the consolidation sites, in order. -/
theorem Run.map_input_acceptedConsolidations (run : Run config checks first last) :
    (run.stepList Step.acceptedConsolidations).map (·.input) = run.consolidationSites := by
  induction run with
  | nil => rfl
  | snoc pre step ih =>
    rw [Run.stepList, List.map_append, ih, Run.consolidationSites, Step.consolidationSites]

/-- Read the first epoch, churn and source balance at the input of one request. -/
def DirectSafety.ConsolidationSite.call? (config : Config) (site : ConsolidationSite preset) :
    Option ChurnCall := do
  let s := site.input.state
  -- Use the first validator with the source key, as the request does.
  let i ← (findValidatorByPubkey s site.request.sourcePubkey).map (·.val)
  let source ← s.validators.data[i]?
  let first ← (computeActivationExitEpoch preset (getCurrentEpoch s)).toOption
  let rate ← (getConsolidationChurnLimit config s).toOption
  return { firstEpoch := first, perEpochChurn := rate, amount := source.effectiveBalance }

/-- Slots and steps from PQ on contribute no demand to the crossing. -/
def Step.prePqConsolidationCalls (step : Step config checks first last) : List ChurnCall :=
  -- The ordered pairing below proves that every recorded request supplies a call before PQ.
  if first.fork < .pq then step.acceptedConsolidations.filterMap (·.call? config) else []

/-- The calls of the accepted requests before PQ, in order, including parent payloads. -/
def Run.prePqConsolidationCalls (run : Run config checks first last) : List ChurnCall :=
  run.stepList Step.prePqConsolidationCalls

/-- The demand of one indexed call. -/
def DirectSafety.IndexedDepartureCall.churnCall (called : IndexedDepartureCall preset config) :
    ChurnCall :=
  { firstEpoch := called.call.first, perEpochChurn := called.call.rate,
    amount := called.call.amount }

/-- Reading the recorded requests recovers all the calls, including repeated amounts. -/
private theorem calls_of_matches
    {calls : List (IndexedDepartureCall preset config)} {sites : List (ConsolidationSite preset)}
    (paired : List.Forall₂ ConsolidationSite.Matches calls sites) :
    sites.filterMap (·.call? config) = calls.map (·.churnCall) := by
  induction paired with
  | nil => rfl
  | @cons called site calls sites head tail ih =>
    obtain ⟨_, _, _, source, _, _, accepted, _, first, rate, _, amount, -⟩ := head
    have read : site.call? config = some called.churnCall := by
      simp only [ConsolidationSite.call?, accepted.sourceFirst, accepted.sourceAt, first, rate,
        Except.toOption, bind, Option.bind, pure, IndexedDepartureCall.churnCall,
        amount]
    simp only [List.filterMap_cons, read, ih, List.map_cons]

/-- At a block from Gloas, the input registry positions fit in 64 bits.

Before Gloas the registry type supplies this bound. -/
def Step.BlockRegistryIndexable : Step config checks first last → Prop
  | .slot _ => True
  | .block .. => .glamsterdam ≤ first.fork → first.state.RegistryIndexable

/-- A step before PQ links the queues on either side of its accepted requests. -/
private theorem Step.consolidationTrace
    -- The step starts at or after Electra.
    (step : Step config checks first last) (electra : .pectra ≤ first.fork)
    -- No slot has crossed into PQ.
    (early : last.fork < .pq)
    -- At a block from Gloas, each input registry position fits a validator index.
    (indexable : step.BlockRegistryIndexable) :
    -- Each call matches one accepted request in order.
    ∃ calls : List (IndexedDepartureCall preset config),
      List.Forall₂ ConsolidationSite.Matches calls step.acceptedConsolidations ∧
      -- Together the calls take the input queue to the output queue.
      DepartureQueueTrace (first.state.earliestConsolidationEpoch electra)
        (first.state.consolidationBalanceToConsume electra) (calls.map (·.call))
        (last.state.earliestConsolidationEpoch (Nat.le_trans electra step.chainStep.fork_le))
        (last.state.consolidationBalanceToConsume
          (Nat.le_trans electra step.chainStep.fork_le)) := by
  cases step with
  | slot ok =>
    have target := Nat.le_trans electra (Step.slot ok).chainStep.fork_le
    obtain ⟨epoch, carry⟩ :=
      advanceSlotAcross_consolidationQueue electra target (.of_lt_pq early) ok
    refine ⟨[], .nil, ?_⟩
    rw [epoch, carry]
    exact .nil _ _
  | @block fork s t engine signed due ok =>
    have bound : s.RegistryIndexable := by
      by_cases gloas : .glamsterdam ≤ fork
      · exact indexable gloas
      · exact BeaconState.RegistryWithinLimit.indexable (s.validators.size_le
          (Nat.lt_of_not_le gloas))
    obtain ⟨applied, rfl⟩ := applySignedBlock_steps ok
    obtain ⟨sites, _, calls, block⟩ :=
      block_departure_sites electra bound applied.processedOk
    refine ⟨calls, ?_, block.consolidationTrace⟩
    simpa only [Step.acceptedConsolidations, block.recorded, Except.toOption,
      Option.getD_some] using block.matchesRequests

/-- Before PQ, the accepted requests and the indexed queue trace give the same demand. -/
theorem Run.consolidationTrace
    -- The run starts at or after Electra.
    (run : Run config checks first last) (electra : .pectra ≤ first.fork)
    -- No slot has crossed into PQ.
    (early : last.fork < .pq)
    -- At each block from Gloas, the registry positions fit a validator index.
    (indexable : ∀ {x y} (step : Step config checks x y), run.Contains step →
      step.BlockRegistryIndexable) :
    -- The requests of the run match the indexed calls one for one, in order.
    ∃ calls : List (IndexedDepartureCall preset config),
      List.Forall₂ ConsolidationSite.Matches calls (run.stepList Step.acceptedConsolidations) ∧
      -- Reading the requests gives exactly the demand of these calls.
      run.prePqConsolidationCalls = calls.map (·.churnCall) ∧
      -- The calls link the consolidation queues at the ends of the run.
      DepartureQueueTrace (first.state.earliestConsolidationEpoch electra)
        (first.state.consolidationBalanceToConsume electra) (calls.map (·.call))
        (last.state.earliestConsolidationEpoch (Nat.le_trans electra
          (fork_le_of_chainSteps run.chainSteps)))
        (last.state.consolidationBalanceToConsume (Nat.le_trans electra
          (fork_le_of_chainSteps run.chainSteps))) := by
  induction run with
  | nil => exact ⟨[], .nil, rfl, .nil _ _⟩
  | @snoc middle last pre step ih =>
    have before : middle.fork < .pq := Nat.lt_of_le_of_lt step.chainStep.fork_le early
    obtain ⟨prior, paired, demand, trace⟩ :=
      ih before (fun s member => indexable s (.earlier member step))
    obtain ⟨calls, matched, more⟩ := step.consolidationTrace
      (Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps)) early
      (indexable step (.last pre step))
    refine ⟨prior ++ calls, List.rel_append paired matched, ?_, ?_⟩
    · change pre.prePqConsolidationCalls ++ step.prePqConsolidationCalls = _
      rw [List.map_append, demand, Step.prePqConsolidationCalls, ite_eq_left before,
        calls_of_matches matched]
    · rw [List.map_append]
      exact trace.append more

/-- The queue before call `i + 1` is the queue after call `i`, even across block boundaries. -/
private theorem requestSteps_of_trace
    -- The queues before and after the calls.
    {start finish : Epoch} {carry left : Gwei}
    {calls : List (IndexedDepartureCall preset config)} {sites : List (ConsolidationSite preset)}
    -- Each call matches the request in the same position.
    (paired : List.Forall₂ ConsolidationSite.Matches calls sites)
    -- The trace links the output of each call to the input of the next.
    (trace : DepartureQueueTrace start carry (calls.map (·.call)) finish left) :
    -- The calls give accepted request steps between consecutive queues.
    ∃ queues, ConsolidationRequestSteps preset config (calls.map (·.churnCall)) queues ∧
      -- The first queue opens at `start` with `carry` left.
      { epoch := start, churnLeft := carry : ChurnQueue } = queues 0 ∧
      -- The last queue opens at `finish` with `left` left.
      { epoch := finish, churnLeft := left : ChurnQueue } = queues calls.length := by
  induction paired generalizing start carry with
  | nil =>
    cases trace
    exact ⟨fun _ => { epoch := finish, churnLeft := left }, by simp [ConsolidationRequestSteps],
      rfl, rfl⟩
  | @cons called site calls sites head tail ih =>
    simp only [List.map_cons] at trace
    cases trace with
    | cons _ rest =>
      obtain ⟨queues, steps, initial, final⟩ := ih rest
      -- Prepend the input queue and keep the tail's queue at every successor index.
      refine ⟨fun
        | 0 => { epoch := called.call.earliest, churnLeft := called.call.available }
        | i + 1 => queues i, ?_, rfl, final⟩
      intro i inside
      cases i with
      | zero =>
        obtain ⟨electra, t, i, source, j, target, accepted, processed, first, rate, _, amount,
          epoch, available, placed, left⟩ := head
        refine ⟨site.input.fork, electra, site.input.state, t, site.request, i, j, source,
          target, accepted, processed, first, rate, amount, ?_, ?_⟩
        · unfold consolidationQueue
          rw [epoch, available]
        · unfold consolidationQueue
          rw [placed, left]
          exact initial
      | succ i => exact steps i (Nat.lt_of_succ_lt_succ inside)

/-- The accepted calls of a run before PQ link its first consolidation queue to its last. -/
theorem Run.consolidationRequestSteps
    -- The run starts at or after Electra.
    (run : Run config checks first last) (electra : .pectra ≤ first.fork)
    -- No slot has crossed into PQ.
    (early : last.fork < .pq)
    -- At each block from Gloas, the registry positions fit a validator index.
    (indexable : ∀ {x y} (step : Step config checks x y), run.Contains step →
      step.BlockRegistryIndexable) :
    -- Each call comes from an accepted request and takes one queue to the next.
    ∃ queues, ConsolidationRequestSteps preset config run.prePqConsolidationCalls queues ∧
      -- The initial queue is that of the first state.
      consolidationQueue electra first.state = queues 0 ∧
      -- The final queue is that of the last state.
      consolidationQueue (Nat.le_trans electra (fork_le_of_chainSteps run.chainSteps))
        last.state = queues run.prePqConsolidationCalls.length := by
  obtain ⟨calls, paired, demand, trace⟩ := run.consolidationTrace electra early indexable
  rw [demand, List.length_map]
  exact requestSteps_of_trace paired trace

/-- Steps from PQ on cannot add to the demand before PQ. -/
private theorem Run.prePqConsolidationCalls_eq_nil (run : Run config checks first last)
    (late : .pq ≤ first.fork) : run.prePqConsolidationCalls = [] := by
  induction run with
  | nil => rfl
  | @snoc middle last pre step ih =>
    have after : ¬ middle.fork < .pq :=
      Nat.not_lt_of_le (Nat.le_trans late (fork_le_of_chainSteps pre.chainSteps))
    change pre.prePqConsolidationCalls ++ step.prePqConsolidationCalls = _
    rw [ih, Step.prePqConsolidationCalls, ite_eq_right after, List.nil_append]

/-- A slot that reaches PQ has all the pre-PQ demand in the run before it. -/
private theorem prePqConsolidationCalls_crossing {before after : ForkedBeaconState preset}
    (pre : Run config checks first before) (post : Run config checks after last)
    (ok : advanceSlotAcross config checks before = .ok after) (late : .pq ≤ after.fork) :
    ((pre.snoc (.slot ok)).append post).prePqConsolidationCalls =
      pre.prePqConsolidationCalls := by
  have empty := post.prePqConsolidationCalls_eq_nil late
  unfold Run.prePqConsolidationCalls at empty ⊢
  rw [Run.stepList_append, empty, List.append_nil, Run.stepList]
  simp [Step.prePqConsolidationCalls, Step.acceptedConsolidations]

/-- Demand that fits at a lower churn bounds the backlog before each slot that reaches PQ. -/
theorem Run.consolidationBacklogBounded_of_churnDemandFits
    -- The run starts with a consolidation queue, at or after Electra.
    (run : Run config checks first last) (electra : .pectra ≤ first.fork)
    -- Only blocks from Gloas until PQ need a bound on their input registry.
    (indexable : ∀ {x y} (step : Step config checks x y), run.Contains step →
      x.fork < .pq → step.BlockRegistryIndexable)
    -- The minimum delay fits even if the earliest consolidation epoch is zero.
    (delayFits : config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
      config.PQ_FORK_EPOCH.toNat + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The rate of every accepted call before PQ is at least `lower`.
    {lower : Nat} (rates : ∀ call ∈ run.prePqConsolidationCalls, lower ≤ call.perEpochChurn.toNat)
    -- The initial queue, each first epoch, the total and every suffix fit by the deadline.
    (fits : ChurnDemandFits run.prePqConsolidationCalls
      (first.state.earliestConsolidationEpoch electra).toNat
      (first.state.consolidationBalanceToConsume electra).toNat
      (pqConsolidationDeadline config) lower) :
    -- The backlog fits at the input of each slot step that reaches PQ.
    ∀ {before after : ForkedBeaconState preset}
      (ok : advanceSlotAcross config checks before = .ok after), run.Contains (.slot ok) →
        .pq ≤ after.fork → ConsolidationBacklogBounded config before.state := by
  intro before after ok member late
  -- After the crossing the backlog condition is vacuous.
  by_cases early : before.fork < .pq
  · obtain ⟨pre, post, rfl⟩ := run.contains_split (.slot ok) member
    rw [prePqConsolidationCalls_crossing pre post ok late] at rates fits
    obtain ⟨queues, steps, initial, final⟩ := pre.consolidationRequestSteps electra early
      (fun step inPre => indexable step
        ((Run.contains_append _ _ _).mpr (.inl (.earlier inPre _)))
        (Nat.lt_of_le_of_lt (pre.fork_le_last_of_contains inPre) early))
    refine EthLib.Consensus.consolidationBacklogBounded_of_churnDemandFits
      delayFits steps rates ?_ final
    rw [← initial]
    exact fits
  · exact fun _ beforePq => False.elim (early beforePq)

end EthLib.Consensus
