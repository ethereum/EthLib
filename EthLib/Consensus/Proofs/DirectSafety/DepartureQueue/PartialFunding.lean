module

public import EthLib.Consensus.Proofs.DirectSafety.IntervalFunding
public import EthLib.Consensus.Proofs.Transition.DepartureQueue.Window
-- The proofs use the private bounds that match departure charges to calls.
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Window
-- The proofs use the private indexed traces and the counts of partial withdrawals.
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Sites
-- The proofs use the private trace bounds and the rules for composing them.
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Trace
-- The proofs use the private queue frames, including registry coverage and the site prefix.
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Frames
import EthLib.Consensus.Proofs.Transition.BalanceCappedWithdrawals
import EthLib.Consensus.Proofs.Transition.PartialWithdrawalQueue
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.WithdrawalAmounts
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Batteries.Data.UInt

/-!
# Partial withdrawal funding

Partial withdrawal charges follow the entries consumed from their queue.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

namespace Apriori.Internal

/-- Only payments from the pending-partial pass enter the withdrawal debit account.

From Gloas the pass runs only after a full parent, and reads the queue after the builders. -/
def floorPartialDebit (i : ValidatorIndex) (event : BalanceEvent preset) : Nat :=
  if event.source = .withdrawals then
    if electra : .pectra ≤ event.before.fork then
      if gloas : .glamsterdam ≤ event.before.fork then
        -- After a parent without its payload, the withdrawals pay nothing.
        if isParentBlockFull event.before.state gloas then
          -- The queued builder withdrawals come first and take places in the payload.
          match getBuilderWithdrawals event.before.state gloas
              (event.before.state.nextWithdrawalIndex (Nat.le_trans (by decide) electra))
              #[] with
          | .ok (builders, index, _) =>
            match getPendingPartialWithdrawals event.before.state electra index builders with
            | .ok (partials, _, _) => withdrawnFrom partials i
            | .error _ => 0
          | .error _ => 0
        else 0
      else
        match getPendingPartialWithdrawals event.before.state electra
            (event.before.state.nextWithdrawalIndex (Nat.le_trans (by decide) electra)) #[] with
        | .ok (partials, _, _) => withdrawnFrom partials i
        | .error _ => 0
    else 0
  else 0

end Apriori.Internal

open Apriori.Internal (floorPartialDebit)

section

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
    {electra : .pectra ≤ fork} {start next : WithdrawalIndex} {prior partials : Array Withdrawal}
    {count : Nat} (indexable : state.RegistryIndexable)
    (computed : getPendingPartialWithdrawals state electra start prior =
      .ok (partials, next, count)) :
    (∑ i ∈ Finset.range state.validators.data.size, withdrawnFrom partials (UInt64.ofNat i)) ≤
      (((state.pendingPartialWithdrawals electra).data.toList.take count).map
        (·.amount.toNat)).sum := by
  have point := (getPendingPartialWithdrawals_taken computed).2
  apply (Finset.sum_le_sum (fun i _ => point (UInt64.ofNat i))).trans
  apply indexed_partial_amounts_le
  intro i member
  have bound : state.validators.data.size ≤ 2 ^ 64 := indexable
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

/-- From Gloas, a cost of balance events that only the withdrawals after a full parent pay.

Those withdrawals read the queued partial withdrawals after the queued builder withdrawals. -/
structure PartialCostGloas (cost : BalanceEvent preset → Nat)
    (keep : PendingPartialWithdrawal → Bool) : Prop where
  -- After a parent without its payload, a withdrawals event costs nothing.
  empty : ∀ {fork : Fork} {state finish : BeaconState preset fork} (gloas : .glamsterdam ≤ fork)
    (credit debit : Nat), isParentBlockFull state gloas = false →
    cost ⟨.withdrawals, ⟨fork, state⟩, ⟨fork, finish⟩, credit, debit⟩ = 0
  -- After a full parent, it costs at most the selected entries read after the builders.
  --
  -- That bound needs a registry whose positions fit in 64 bits.
  full : ∀ {fork : Fork} {state finish : BeaconState preset fork} (gloas : .glamsterdam ≤ fork)
    {builders partials : Array Withdrawal} {next next' : WithdrawalIndex} {count count' : Nat}
    (credit debit : Nat), state.RegistryIndexable → isParentBlockFull state gloas = true →
    getBuilderWithdrawals state gloas
      (state.nextWithdrawalIndex (Nat.le_trans (by decide) gloas)) #[] =
        .ok (builders, next, count) →
    getPendingPartialWithdrawals state (Nat.le_trans (by decide) gloas) next builders =
      .ok (partials, next', count') →
    cost ⟨.withdrawals, ⟨fork, state⟩, ⟨fork, finish⟩, credit, debit⟩ ≤
      ((((state.pendingPartialWithdrawals (Nat.le_trans (by decide) gloas)).data.toList.take
        count').filter keep).map (·.amount.toNat)).sum

/-- From Gloas, the debits of all keys are a cost that selects every queued entry. -/
theorem partialCostGloas_all :
    PartialCostGloas (preset := preset)
      (fun e => ∑ i ∈ Finset.range e.before.state.validators.data.size,
        floorPartialDebit (UInt64.ofNat i) e) (fun _ => true) where
  empty := by
    intro fork state _ gloas _ _ empty
    have electra : .pectra ≤ fork := Nat.le_trans (by decide) gloas
    simp [floorPartialDebit, electra, gloas, empty]
  full := by
    intro fork state _ gloas _ _ _ _ _ _ _ _ indexable full buildersOk partialsOk
    have electra : .pectra ≤ fork := Nat.le_trans (by decide) gloas
    simpa only [floorPartialDebit, electra, gloas, full, ↓reduceIte, ↓reduceDIte, buildersOk,
      partialsOk, List.filter_true] using partial_withdrawals_total_le indexable partialsOk

/-- From Gloas, the debit of one key is a cost that selects the queued entries of that key. -/
theorem partialCostGloas_key (v : ValidatorIndex) :
    PartialCostGloas (floorPartialDebit (preset := preset) v)
      (fun entry => decide (entry.validatorIndex = v)) where
  empty := by
    intro fork state _ gloas _ _ empty
    have electra : .pectra ≤ fork := Nat.le_trans (by decide) gloas
    simp [floorPartialDebit, electra, gloas, empty]
  full := by
    intro fork state _ gloas _ _ _ _ _ _ _ _ _ full buildersOk partialsOk
    have electra : .pectra ≤ fork := Nat.le_trans (by decide) gloas
    simpa [floorPartialDebit, electra, gloas, full, buildersOk, partialsOk] using
      (getPendingPartialWithdrawals_taken partialsOk).2 v

/-- A recorded event of another source keeps a log free of withdrawals events. -/
private theorem record_no_withdrawals {fork : Fork} {source : BalanceSource}
    {limits : BeaconState preset fork → Except TransitionError (Nat × Nat)}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    {pre post : BalanceReplay preset fork} (different : source ≠ .withdrawals)
    (held : ∀ e ∈ pre.2, e.source ≠ .withdrawals)
    (ok : recordBalance source limits action pre = .ok post) :
    ∀ e ∈ post.2, e.source ≠ .withdrawals := by
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨_, _, _, _, rfl⟩ := ok
  intro e member
  rcases List.mem_append.mp member with old | added
  · exact held e old
  · simp only [List.mem_singleton] at added
    subst added
    exact different

/-- An epoch pass records no withdrawals event. -/
private theorem epochReplayAction_no_withdrawals {fork : Fork} {k : EpochStage}
    {a b : BalanceReplay preset fork}
    (ok : epochReplayAction (config := config) (checks := checks) k a = .ok b)
    (held : ∀ e ∈ a.2, e.source ≠ .withdrawals) : ∀ e ∈ b.2, e.source ≠ .withdrawals := by
  have carried {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
      (step : carryBalance action a = .ok b) : ∀ e ∈ b.2, e.source ≠ .withdrawals := by
    simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
    obtain ⟨_, _, rfl⟩ := step
    exact held
  cases k <;> simp only [epochReplayAction] at ok
  case rewards =>
    exact replayRewards_induction (fun p => ∀ e ∈ p.2, e.source ≠ .withdrawals)
      (fun prior step => record_no_withdrawals (by decide) prior step)
      (fun source prior step => record_no_withdrawals
        (by rcases source with rfl | rfl <;> decide) prior step) held ok
  case slashings => exact record_no_withdrawals (by decide) held ok
  all_goals first
    | exact carried ok
    | (cases ok; exact held)
    | (split at ok
       · first
          | exact carried ok
          | (simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
             obtain ⟨_, _, rfl⟩ := ok
             intro e member
             rcases List.mem_append.mp member with old | added
             · exact held e old
             · simp only [List.mem_singleton] at added
               subst added
               nofun)
       · cases ok
         exact held)

/-- A slot records no withdrawals event at any fork: its epoch passes and crossings pay none. -/
theorem slot_events_no_withdrawals_any_fork {x y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks x = .ok y)
    {events : List (BalanceEvent preset)}
    (replayed : (Step.slot ok).balanceEvents = .ok events) :
    ∀ e ∈ events, e.source ≠ .withdrawals := by
  obtain ⟨advanced, cached, crossings, _, _, _, crossingOk, split⟩ :=
    Step.balanceEvents_slot_any_fork ok replayed
  rcases split with ⟨_, rfl⟩ |
    ⟨middle, _, _, recorded, recordedOk, _, _, _, _, _, _, _, shape, _⟩
  · intro e member source
    have crossed := upgradeBalanceReplay_crossing crossingOk e member
    rw [crossed] at source
    cases source
  · intro e member source
    rw [shape] at member
    rcases List.mem_append.mp member with recordedMember | crossingMember
    · exact (epochBalanceReplay_trace recordedOk).induction_on
        (fun _ a => ∀ e ∈ a.2, e.source ≠ .withdrawals) (by simp)
        (fun _ _ _ _ step prior => epochReplayAction_no_withdrawals step prior) e
        recordedMember source
    · have crossed := upgradeBalanceReplay_crossing crossingOk e crossingMember
      rw [crossed] at source
      cases source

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
    (electra : .pectra ≤ fork) (early : fork < .glamsterdam)
    (header : processBlockHeader s signed.message = .ok headed)
    (computed : getExpectedWithdrawals headed (Nat.le_trans (by decide) electra) =
      .ok expected) :
    (Step.block engine signed due applied).partialsRemoved =
      (headed.pendingPartialWithdrawals electra).data.toList.take
        expected.processedPartialWithdrawalsCount.toNat := by
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) electra
  have taken : blockPartialsTaken config checks s signed.message =
      expected.processedPartialWithdrawalsCount.toNat := by
    have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt early
    simp [blockPartialsTaken, capella, notGloas, header, computed, Except.toOption, bind,
      Except.bind, pure, Except.pure]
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
  rw [block_partial_removal electra early header expectedOk]
  refine ⟨bound, ?_⟩
  intro entry member
  have dueEntry := dueEntries entry member
  obtain ⟨_, _, rfl⟩ := processBlockHeader_eq header
  exact dueEntry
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
/-- From Gloas, the expected withdrawals read the queued builder withdrawals, then the partials.

The partial withdrawals they count are those that this second pass reads. -/
private theorem expected_partial_pass_gloas {fork : Fork} {state : BeaconState preset fork}
    (gloas : .glamsterdam ≤ fork) {expected : ExpectedWithdrawals}
    (computed : getExpectedWithdrawals state (Nat.le_trans (by decide) gloas) = .ok expected) :
    ∃ builders next count partials next',
      getBuilderWithdrawals state gloas
        (state.nextWithdrawalIndex (Nat.le_trans (by decide) gloas)) #[] =
          .ok (builders, next, count) ∧
      getPendingPartialWithdrawals state (Nat.le_trans (by decide) gloas) next builders =
        .ok (partials, next', expected.processedPartialWithdrawalsCount.toNat) := by
  obtain ⟨prior, partials, start, next, partialsOk, early | ⟨_, count, buildersOk⟩⟩ :=
    getExpectedWithdrawals_partials (Nat.le_trans (by decide) gloas) computed
  · exact absurd early.1 (Nat.not_lt_of_le gloas)
  · exact ⟨prior, start, count, partials, next, buildersOk, partialsOk⟩
/-- From Gloas, a block records one withdrawals event, after the parent payload and the header. -/
private theorem gloas_block_withdrawal_filter {fork : Fork} {s : BeaconState preset fork}
    (gloas : .glamsterdam ≤ fork) (engine : ExecutionEngine preset fork)
    (block : BeaconBlock preset fork) {post : BalanceReplay preset fork}
    (ok : gloasBlockBalanceReplay (config := config) (checks := checks)
      gloas engine s block = .ok post) :
    ∃ parented headed executed credit debit,
      processParentExecutionPayload config checks s gloas block.body = .ok parented ∧
      processBlockHeader parented block = .ok headed ∧
      processBlockExecution config checks engine headed block.body
        (Nat.le_trans (by decide) gloas) = .ok executed ∧
      post.2.filter (fun e => e.source == .withdrawals) =
        [⟨.withdrawals, ⟨fork, headed⟩, ⟨fork, executed⟩, credit, debit⟩] := by
  unfold gloasBlockBalanceReplay at ok
  obtain ⟨paid, paidOk, ok⟩ := bind_ok_iff.mp ok
  have parentedOk := parentBalanceReplay_parent paidOk
  have parentQuiet : paid.2.filter (fun e => e.source == .withdrawals) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e member
    rcases parentBalanceReplay_sources paidOk e member with absent | excess
    · cases absent
    · simp [excess]
  obtain ⟨headedPair, headerOk, ok⟩ := bind_ok_iff.mp ok
  simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at headerOk
  obtain ⟨head, header, rfl⟩ := headerOk
  obtain ⟨executed, executionOk, rest⟩ := bind_ok_iff.mp ok
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at executionOk
  obtain ⟨⟨credit, debit⟩, _, after, execution, rfl⟩ := executionOk
  refine ⟨paid.1, head, after, credit, debit, parentedOk, header, execution, ?_⟩
  have start : (paid.2 ++ [(⟨.withdrawals, ⟨fork, head⟩, ⟨fork, after⟩, credit, debit⟩ :
      BalanceEvent preset)]).filter (fun e => e.source == .withdrawals) =
        [⟨.withdrawals, ⟨fork, head⟩, ⟨fork, after⟩, credit, debit⟩] := by
    simp [List.filter_append, parentQuiet]
  simp only [bind_ok_iff] at rest
  obtain ⟨randao, randaoOk, voted, votedOk, proposed, proposedOk, attested, attestedOk,
    rewarded, rewardedOk, exited, exitOk, changed, changedOk, attended, attendedOk, final⟩ := rest
  have revealed := (carry_withdrawal_filter randaoOk).trans start
  have votedKept : voted.2.filter (fun e => e.source == .withdrawals) =
      [⟨.withdrawals, ⟨fork, head⟩, ⟨fork, after⟩, credit, debit⟩] := by
    split at votedOk
    · exact (carry_withdrawal_filter votedOk).trans revealed
    · cases votedOk
      exact revealed
  have proposedKept := foldlM_ok_invariant
    (fun pre => pre.2.filter (fun e => e.source == .withdrawals) =
      [⟨.withdrawals, ⟨fork, head⟩, ⟨fork, after⟩, credit, debit⟩])
    (fun _ _ _ prior step => (record_nonwithdrawal_filter (by decide) step).trans prior)
    votedKept proposedOk
  have attestedKept := foldlM_ok_invariant _
    (fun _ _ _ prior step => (record_nonwithdrawal_filter (by decide) step).trans prior)
    proposedKept attestedOk
  have rewardedKept := foldlM_ok_invariant _
    (fun _ _ _ prior step => (record_nonwithdrawal_filter (by decide) step).trans prior)
    attestedKept rewardedOk
  have attendedKept := (carry_withdrawal_filter attendedOk).trans
    ((carry_withdrawal_filter changedOk).trans
      ((carry_withdrawal_filter exitOk).trans rewardedKept))
  -- From PQ there is no sync aggregate, so the replay ends there.
  split at final
  · exact (record_nonwithdrawal_filter (by decide) final).trans attendedKept
  · simp only [pure, Except.pure, Except.ok.injEq] at final
    subst final
    exact attendedKept
/-- From Gloas, a block takes the front of the queue at its start, after a full parent only.

Its withdrawals event costs at most the selected entries taken, all due at its start. -/
private theorem block_partial_sum_gloas (charged : PartialCost (config := config)
      (checks := checks) cost keep) (atGloas : PartialCostGloas cost keep) {fork : Fork}
    {s finish : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    {due : upgradeDue config ⟨fork, s⟩ = false}
    {applied : applySignedBlock config checks engine s signed true = .ok finish}
    (gloas : .glamsterdam ≤ fork)
    -- The step ends before PQ.
    (beforePq : fork < .pq) (indexable : s.RegistryIndexable)
    {events : List (BalanceEvent preset)}
    (replayed : (Step.block engine signed due applied).balanceEvents = .ok events) :
    (events.map cost).sum ≤
      ((((Step.block engine signed due applied).partialsRemoved).filter keep).map
        (·.amount.toNat)).sum ∧
    ∀ entry ∈ (Step.block engine signed due applied).partialsRemoved,
      entry.withdrawableEpoch ≤ getCurrentEpoch s := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) gloas
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) gloas
  obtain ⟨parented, headed, executed, credit, debit, parentedOk, header, execution, filtered⟩ :=
    gloas_block_withdrawal_filter gloas engine signed.message
      (Step.balanceEvents_block_gloas gloas replayed)
  rw [partial_sum_filter charged, filtered]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have removed : (Step.block engine signed due applied).partialsRemoved =
      (s.pendingPartialWithdrawals electra).data.toList.take
        (blockPartialsTaken config checks s signed.message) := by
    simp only [Step.partialsRemoved, electra, ↓reduceDIte, Step.partialsTaken]
  rw [removed]
  cases full : isParentBlockFull headed gloas
  · -- After an empty parent, the block takes no entry and its withdrawals cost nothing.
    have taken : blockPartialsTaken config checks s signed.message = 0 := by
      simp [blockPartialsTaken, capella, gloas, parentedOk, header, full, Except.toOption, bind,
        Except.bind, pure, Except.pure]
    rw [taken, atGloas.empty gloas credit debit full]
    simp
  -- After a full parent, the block takes the entries that its expected withdrawals count.
  obtain ⟨expected, expectedOk, -⟩ :=
    ((blockExecution_departureQueues electra execution).resolve_right
      fun ⟨_, empty, _⟩ => by rw [full] at empty; cases empty).2
  obtain ⟨builders, next, count, partials, next', buildersOk, partialsOk⟩ :=
    expected_partial_pass_gloas gloas expectedOk
  have taken : blockPartialsTaken config checks s signed.message =
      expected.processedPartialWithdrawalsCount.toNat := by
    simp [blockPartialsTaken, capella, gloas, parentedOk, header, full, expectedOk,
      Except.toOption, bind, Except.bind, pure, Except.pure]
  -- Those entries were queued before the block: the parent payload appends only later ones.
  obtain ⟨blockRun, -⟩ := applySignedBlock_steps applied
  obtain ⟨_, _, _, witnessed⟩ := block_departure_sites electra
    beforePq indexable blockRun.processedOk
  have bound := witnessed.partialCount
  rw [taken] at bound
  obtain ⟨_, _, parentExits, _, _, _, _, parentAppended, -⟩ :=
    parentPayload_sites electra gloas beforePq indexable
      parentedOk
  obtain ⟨_, _, headedEq⟩ := processBlockHeader_eq header
  have front : (headed.pendingPartialWithdrawals electra).data.toList.take
        expected.processedPartialWithdrawalsCount.toNat =
      (s.pendingPartialWithdrawals electra).data.toList.take
        expected.processedPartialWithdrawalsCount.toNat := by
    have queue : (headed.pendingPartialWithdrawals electra).data.toList =
        (s.pendingPartialWithdrawals electra).data.toList ++ parentExits.filterMap (·.entry) := by
      rw [headedEq]
      exact parentAppended
    rw [queue, List.take_append_of_le_length (by simpa only [Array.length_toList] using bound)]
  have headedIndexable : headed.RegistryIndexable := by
    unfold BeaconState.RegistryIndexable
    rw [headedEq]
    change parented.validators.data.size ≤ _
    rw [(effectiveKept_parentPayload parentedOk).2]
    exact indexable
  have epoch : getCurrentEpoch headed = getCurrentEpoch s := by
    simp only [getCurrentEpoch, headedEq, (parentPayload_sitePrefix parentedOk).active.1]
  rw [taken, ← front]
  refine ⟨atGloas.full gloas credit debit headedIndexable full buildersOk partialsOk, ?_⟩
  intro entry member
  rw [← epoch]
  exact (getPendingPartialWithdrawals_taken partialsOk).1 entry member
/-- A computed consolidation churn limit reads a total active balance, at every fork. -/
theorem consolidationChurnLimit_total_any_fork {fork : Fork} {s : BeaconState preset fork}
    {rate : Gwei} (computed : getConsolidationChurnLimit config s = .ok rate) :
    ∃ total, getTotalActiveBalance s = .ok total := by
  by_cases gloas : .glamsterdam ≤ fork
  · simp only [getConsolidationChurnLimit, gloas, ↓reduceIte, bind_ok_iff] at computed
    obtain ⟨total, read, _⟩ := computed
    exact ⟨total, read⟩
  · simp only [getConsolidationChurnLimit, gloas, ↓reduceIte,
      getBalanceChurnLimit, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, ⟨total, read, _⟩, _⟩ := computed
    exact ⟨total, read⟩
/-- Before Gloas, a computed consolidation churn limit reads a total active balance. -/
theorem consolidationChurnLimit_total {fork : Fork} {s : BeaconState preset fork}
    {rate : Gwei} (_early : fork < .glamsterdam)
    (computed : getConsolidationChurnLimit config s = .ok rate) :
    ∃ total, getTotalActiveBalance s = .ok total :=
  consolidationChurnLimit_total_any_fork computed
/-- From Electra, a block's events cost at most the selected entries it takes, due at its start.

From Gloas the cost must also fit the withdrawals that follow a full parent. -/
private theorem block_partial_sum_any_fork (charged : PartialCost (config := config)
      (checks := checks) cost keep) {fork : Fork}
    (atGloas : .glamsterdam ≤ fork → PartialCostGloas cost keep)
    {s finish : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    {due : upgradeDue config ⟨fork, s⟩ = false}
    {applied : applySignedBlock config checks engine s signed true = .ok finish}
    (electra : .pectra ≤ fork)
    -- The step ends before PQ.
    (beforePq : fork < .pq) (indexable : s.RegistryIndexable)
    {events : List (BalanceEvent preset)}
    (replayed : (Step.block engine signed due applied).balanceEvents = .ok events) :
    (events.map cost).sum ≤
      ((((Step.block engine signed due applied).partialsRemoved).filter keep).map
        (·.amount.toNat)).sum ∧
    ∀ entry ∈ (Step.block engine signed due applied).partialsRemoved,
      entry.withdrawableEpoch ≤ getCurrentEpoch s :=
  if gloas : .glamsterdam ≤ fork then
    block_partial_sum_gloas charged (atGloas gloas) gloas beforePq indexable replayed
  else block_partial_sum charged electra (Nat.lt_of_not_le gloas) replayed
private theorem step_partial_sum (charged : PartialCost (config := config) (checks := checks)
      cost keep) {x y : ForkedBeaconState preset}
    (atGloas : .glamsterdam ≤ y.fork → PartialCostGloas cost keep)
    (step : Step config checks x y) (electra : .pectra ≤ x.fork)
    -- The step ends before PQ.
    (beforePq : y.fork < .pq)
    (indexable : x.state.RegistryIndexable) {events : List (BalanceEvent preset)}
    (replayed : step.balanceEvents = .ok events) :
    (events.map cost).sum ≤ ((step.partialsRemoved.filter keep).map (·.amount.toNat)).sum ∧
    ∀ entry ∈ step.partialsRemoved,
      entry.withdrawableEpoch ≤ getCurrentEpoch x.state := by
  cases step with
  | slot ok =>
    -- A slot records no withdrawals event, so it costs nothing and takes no entry.
    have zero : (events.map cost).sum = 0 := List.sum_eq_zero fun _ member => by
      obtain ⟨e, present, rfl⟩ := List.mem_map.mp member
      exact charged.quiet e (slot_events_no_withdrawals_any_fork ok replayed e present)
    rw [zero]
    exact ⟨Nat.zero_le _, by simp [Step.partialsRemoved, electra, Step.partialsTaken]⟩
  | block engine signed due applied =>
    exact block_partial_sum_any_fork charged atGloas electra beforePq indexable replayed
private theorem run_partial_sum (charged : PartialCost (config := config) (checks := checks)
      cost keep) {x y : ForkedBeaconState preset}
    (atGloas : .glamsterdam ≤ y.fork → PartialCostGloas cost keep)
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork)
    (beforePq : y.fork < .pq)
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    {events : List (BalanceEvent preset)}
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
    have middleGloas : .glamsterdam ≤ middle.fork → PartialCostGloas cost keep :=
      fun gloas => atGloas (Nat.le_trans gloas step.chainStep.fork_le)
    have stepIndexable := indexable step (.last _ _)
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    have first := ih middleGloas (Nat.lt_of_le_of_lt step.chainStep.fork_le beforePq)
      (fun previous member => indexable previous (.earlier member _)) priorOk
    have later := step.chainStep.currentEpoch_le
    -- The last step takes only entries due at its start, whether or not its events are counted.
    obtain ⟨stepEvents, stepOk⟩ := step.balanceEvents_ok_any_fork beforePq
    have lastDue : ∀ entry ∈ step.partialsRemoved,
        entry.withdrawableEpoch ≤ getCurrentEpoch last.state := fun entry member =>
      UInt64.le_trans
        ((step_partial_sum charged atGloas step middleElectra beforePq stepIndexable stepOk).2 entry
          member)
        later
    constructor
    · split at rest
      · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
        obtain ⟨added, addedOk, rfl⟩ := rest
        have one :=
          (step_partial_sum charged atGloas step middleElectra beforePq stepIndexable addedOk).1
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
    (atGloas : .glamsterdam ≤ y.fork → PartialCostGloas cost keep)
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork) (beforePq : y.fork < .pq)
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    {events : List (BalanceEvent preset)}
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
  have replay := run_partial_sum charged atGloas tail electra beforePq indexable replayed
  have kept := congrArg (List.filter keep) queue
  simp only [List.filter_append] at kept
  exact (Nat.add_le_add_right replay.1 _).trans (partial_queue_telescope_due _ _ _ _ cutoff kept
    (fun entry member => (UInt64.le_iff_toNat_le.mp
      (replay.2 entry (List.mem_of_mem_filter member))).trans endpoint))
/-- The debits of all keys are a cost that selects every queued entry. -/
private theorem partialCost_all :
    PartialCost (preset := preset) (config := config) (checks := checks)
      (fun e => ∑ i ∈ Finset.range e.before.state.validators.data.size,
        floorPartialDebit (UInt64.ofNat i) e) (fun _ => true) where
  quiet e source := by simp [floorPartialDebit, source]
  paid := by
    intro fork state _ electra _ _ _ _ _ early computed
    have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt early
    simpa only [floorPartialDebit, electra, notGloas, ↓reduceIte, ↓reduceDIte,
      computed, List.filter_true]
      using partial_withdrawals_total_le
        (BeaconState.RegistryWithinLimit.indexable (state.validators.bound early)) computed
  slot ok _ _ replayed := List.sum_eq_zero fun _ member => by
    obtain ⟨e, present, rfl⟩ := List.mem_map.mp member
    simp [floorPartialDebit, slot_events_no_withdrawals_any_fork ok replayed e present]
private theorem run_partial_queue_due {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork) (beforePq : y.fork < .pq)
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events)
    (cutoff : Nat) (endpoint : (getCurrentEpoch y.state).toNat ≤ cutoff)
    (added : List PendingPartialWithdrawal)
    (queue : tail.partialsRemoved ++
        (y.state.pendingPartialWithdrawals
          (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps))).data.toList =
      (x.state.pendingPartialWithdrawals electra).data.toList ++ added) :
    (events.map fun e => ∑ i ∈ Finset.range e.before.state.validators.data.size,
      floorPartialDebit (UInt64.ofNat i) e).sum ≤
      (((x.state.pendingPartialWithdrawals electra).data.toList.filter
        (fun entry => entry.withdrawableEpoch.toNat ≤ cutoff)).map (·.amount.toNat)).sum +
      ((added.filter (fun entry => entry.withdrawableEpoch.toNat ≤ cutoff)).map
        (·.amount.toNat)).sum := by
  have net := run_partial_queue_due_of partialCost_all (fun _ => partialCostGloas_all) tail
    electra beforePq indexable replayed cutoff endpoint added queue
  simp only [List.filter_true] at net
  exact Nat.le_of_add_right_le net
/-- Before Gloas, each step of a branch starts with 64-bit registry positions. -/
private theorem run_indexable_of_early {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (early : y.fork < .glamsterdam) :
    ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w), tail.Contains step →
      u.state.RegistryIndexable := fun {u _} _ contained =>
  let ⟨_, _, _, uEarly, _⟩ := Apriori.Internal.Run.contains_step_facts contained early
  BeaconState.RegistryWithinLimit.indexable (u.state.validators.bound uEarly)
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
/-- Joint departure charges and partial payments fit the two queue windows, at every fork.

The exit churn at the start of each step is at most `exitCap`. -/
theorem run_joint_partial_window_cap {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork) (beforePq : y.fork < .pq)
    {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events)
    (endpoint : (getCurrentEpoch y.state).toNat ≤ high + 1) (cap exitCap : Nat)
    -- Each step starts with 64-bit registry positions.
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    (exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei, exitChurnLimit config u.state = .ok rate →
        rate.toNat ≤ exitCap)
    (rates : ∀ {u v : ForkedBeaconState preset} (step : Step config checks u v),
      tail.Contains step → .pectra ≤ u.fork →
      ∀ total, getTotalActiveBalance u.state = .ok total → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ cap) :
    ((tail.departureCharges.filter fun charge => charge.epoch ≤ high + 1).map (·.amount)).sum +
      (events.map fun e => ∑ i ∈ Finset.range e.before.state.validators.data.size,
        floorPartialDebit (UInt64.ofNat i) e).sum ≤
      (((x.state.pendingPartialWithdrawals electra).data.toList.filter
        (fun entry => entry.withdrawableEpoch.toNat ≤ high + 1)).map (·.amount.toNat)).sum +
      (if (x.state.earliestExitEpoch electra).toNat ≤ high + 1 then
        (x.state.exitBalanceToConsume electra).toNat else 0) +
      (if (x.state.earliestConsolidationEpoch electra).toNat ≤ high + 1 then
        (x.state.consolidationBalanceToConsume electra).toNat else 0) +
      (high + 2 - max (getCurrentEpoch x.state).toNat
        (x.state.earliestExitEpoch electra).toNat) * exitCap +
      (high + 2 - max (getCurrentEpoch x.state).toNat
        (x.state.earliestConsolidationEpoch electra).toNat) * cap := by
  replace rates : ∀ site ∈ tail.consolidationSites, .pectra ≤ site.fork → ∀ rate : Gwei,
      getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap := by
    intro site member electra rate computed
    obtain ⟨_, _, step, contained, forks, same⟩ := consolidationSite_rate_any_fork tail site member
    have computed := same rate computed
    obtain ⟨total, read⟩ := consolidationChurnLimit_total_any_fork computed
    exact rates step contained (forks electra) total read rate computed
  obtain ⟨calls, matched, queues, _, budget⟩ :=
    exit_calls_le_window_electra_cap tail electra beforePq high cap exitCap indexable
      (fun step contained => exitRates step contained) rates
  have target := Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)
  have partials := run_partial_queue_due tail electra beforePq indexable replayed (high + 1)
    endpoint
    (calls.filterMap (·.entry)) (queues target).2
  rw [partials_entries_due_sum] at partials
  have charges := departure_charges_indexed (departureCharges_run_indices tail) matched (high + 1)
  have disjoint := indexed_partial_calls_disjoint calls (high + 1)
  omega
/-- Joint departure charges and partial payments fit the two queue windows. -/
theorem run_joint_partial_window
    (_slot_zero : ∀ {x y : ForkedBeaconState preset}
      (ok : advanceSlotAcross config checks x = .ok y) (_early : y.fork < .glamsterdam)
      {events : List (BalanceEvent preset)},
      (Step.slot ok).balanceEvents = .ok events →
      (events.map fun e => ∑ i ∈ Finset.range e.before.state.validators.data.size,
        floorPartialDebit (UInt64.ofNat i) e).sum = 0)
    {high : Nat} {x y : ForkedBeaconState preset}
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
        floorPartialDebit (UInt64.ofNat i) e).sum ≤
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
        (x.state.earliestConsolidationEpoch electra).toNat) * cap :=
  run_joint_partial_window_cap tail electra (Nat.lt_trans early (by decide)) replayed endpoint
    cap _
    (run_indexable_of_early tail early)
    (fun _ contained _ computed =>
      let ⟨_, _, _, uEarly, _⟩ := Apriori.Internal.Run.contains_step_facts contained early
      exitChurnLimit_le_cap uEarly computed)
    rates

end

section
variable {x : ForkedBeaconState preset}
variable {ceilingValue exitEnvelope consEnvelope : Nat → Nat}
-- The flag must be set from Gloas on.
variable (gloas : Bool)
variable (callRate : ∀ {fork : Fork} {s : BeaconState preset fork}
    (_flag : gloas = false → fork < .glamsterdam) (call : DepartureQueueCall),
    computeActivationExitEpoch preset (getCurrentEpoch s) = .ok call.first →
    exitChurnLimit config s = .ok call.rate → ∀ {total : Gwei},
    getTotalActiveBalance s = .ok total →
    total.toNat ≤ ceilingValue ((getCurrentEpoch s).toNat - (getCurrentEpoch x.state).toNat) →
    ∀ n, call.first.toNat ≤ n → call.earliest.toNat < n → n ≤ call.epoch.toNat →
    call.rate.toNat ≤ exitEnvelope (n - (getCurrentEpoch x.state).toNat))
variable (consRate : ∀ {fork : Fork} {s : BeaconState preset fork}
    (_flag : gloas = false → fork < .glamsterdam) {total rate : Gwei},
    getTotalActiveBalance s = .ok total →
    getConsolidationChurnLimit config s = .ok rate → ∀ {atEpoch : Nat},
    total.toNat ≤ ceilingValue atEpoch → rate.toNat ≤ consEnvelope (ceilingValue atEpoch))
variable (consMono : Monotone (fun atEpoch => consEnvelope (ceilingValue atEpoch)))

include callRate in
private theorem registry_fold_exit_rates
    {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) (flag : gloas = false → fork < .glamsterdam)
    (indexable : s.RegistryIndexable) {activation : Epoch}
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
    registry_fold_exit_sites electra indexable later ok
  refine ⟨calls, trace, coverage, appended, ?_, ?_⟩
  · exact (callsFrom_of_sites (s := s) (calls := calls) fun called member => by
      obtain ⟨site, _, slot, _, first⟩ := sites called member
      exact ⟨site, slot, first⟩).mono (by omega)
  intro called member
  obtain ⟨site, kept, slot, rate, first⟩ := sites called member
  obtain ⟨total, totalRead⟩ := exitChurnLimit_total_any_fork rate
  have read : getTotalActiveBalance s = .ok total :=
    (exit_site_total_eq kept).symm.trans totalRead
  have siteCeiling : total.toNat ≤ ceilingValue
      ((getCurrentEpoch site).toNat - (getCurrentEpoch x.state).toNat) := by
    simpa only [getCurrentEpoch, slot] using ceiling total read
  exact callRate flag called.call first rate totalRead siteCeiling
include callRate consRate in
private theorem block_exit_rates
    {fork : Fork} (electra : .pectra ≤ fork)
    (flag : gloas = false → fork < .glamsterdam) (beforePq : fork < .pq)
    {engine : ExecutionEngine preset fork}
    {s t : BeaconState preset fork} {block : BeaconBlock preset fork}
    (indexable : s.RegistryIndexable)
    (ok : processBlock config checks engine s block = .ok t)
    (ceiling : ∀ total, getTotalActiveBalance s = .ok total → total.toNat ≤ ceilingValue
      ((getCurrentEpoch s).toNat - (getCurrentEpoch x.state).toNat)) :
    ∃ calls cons : List (IndexedDepartureCall preset config),
      DepartureCoverage s t (calls ++ cons) ∧
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
      (t.pendingPartialWithdrawals electra).data.toList =
        (s.pendingPartialWithdrawals electra).data.toList.drop
            (blockPartialsTaken config checks s block) ++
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
  obtain ⟨_, calls, cons, witnessed⟩ := block_departure_sites electra beforePq indexable ok
  have consSites := witnessed.consolidationSources
  have sites := witnessed.exitSources
  refine ⟨calls, cons, witnessed.coverage, witnessed.exitTrace, witnessed.partials,
    witnessed.consolidationTrace, witnessed.consolidationEntries, ?_, ?_, ?_, ?_⟩
  · exact (callsFrom_of_sites (s := s) (calls := cons) fun called member => by
      obtain ⟨site, _, slot, _, first⟩ := consSites called member
      exact ⟨site, slot, first⟩).mono (by omega)
  · intro called member
    obtain ⟨site, kept, _, rate, _⟩ := consSites called member
    obtain ⟨total, totalRead⟩ := consolidationChurnLimit_total_any_fork rate
    have read : getTotalActiveBalance s = .ok total :=
      (exit_site_total_eq kept).symm.trans totalRead
    exact consRate flag totalRead rate (ceiling total read)
  · exact (callsFrom_of_sites (s := s) (calls := calls) fun called member => by
      obtain ⟨site, _, slot, _, first⟩ := sites called member
      exact ⟨site, slot, first⟩).mono (by omega)
  intro called member
  obtain ⟨site, kept, slot, rate, first⟩ := sites called member
  obtain ⟨total, totalRead⟩ := exitChurnLimit_total_any_fork rate
  have read : getTotalActiveBalance s = .ok total :=
    (exit_site_total_eq kept).symm.trans totalRead
  have siteCeiling : total.toNat ≤ ceilingValue
      ((getCurrentEpoch site).toNat - (getCurrentEpoch x.state).toNat) := by
    simpa only [getCurrentEpoch, slot] using ceiling total read
  exact callRate flag called.call first rate totalRead siteCeiling
include callRate in
private theorem registry_updates_exit_rates
    {fork : Fork} (electra : .pectra ≤ fork)
    (flag : gloas = false → fork < .glamsterdam) {s t : BeaconState preset fork}
    (indexable : s.RegistryIndexable)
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
  obtain ⟨activation, computed, entries⟩ := processRegistryUpdates_ok_of_electra electra ok
  have exactEpoch := (computeActivationExitEpoch_ok_iff.mp computed).2
  have later : (getCurrentEpoch s).toNat + preset.MAX_SEED_LOOKAHEAD.toNat <
      activation.toNat := by omega
  exact registry_fold_exit_rates gloas callRate electra flag indexable later entries ceiling
include callRate in
private theorem epoch_exit_rates
    {fork : Fork} (electra : .pectra ≤ fork)
    (flag : gloas = false → fork < .glamsterdam) {s t : BeaconState preset fork}
    (indexable : s.RegistryIndexable)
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
    epoch_registry_cut electra ok
  have totalEq : getTotalActiveBalance rewarded = getTotalActiveBalance s := by
    simp only [getTotalActiveBalance, getActiveValidatorIndicesChecked, getCurrentEpoch,
      slot, validators, getTotalBalance]
    rfl
  have rewardedCeiling : ∀ total, getTotalActiveBalance rewarded = .ok total →
      total.toNat ≤ ceilingValue
      ((getCurrentEpoch rewarded).toNat - (getCurrentEpoch x.state).toNat) := by
    intro total read
    simpa only [getCurrentEpoch, slot] using ceiling total (totalEq.symm.trans read)
  have rewardedIndexable : rewarded.RegistryIndexable := by
    unfold BeaconState.RegistryIndexable
    rw [validators]
    exact indexable
  obtain ⟨calls, queued, covered, appended, firsts, rates⟩ :=
    registry_updates_exit_rates gloas callRate electra flag rewardedIndexable entriesOk
      rewardedCeiling
  obtain ⟨trace, coverage, partials⟩ := cut calls queued covered appended
  refine ⟨calls, trace, coverage, partials, ?_, rates⟩
  simpa only [getCurrentEpoch, slot] using firsts
include callRate in
private theorem slot_exit_rates
    {fork : Fork} (electra : .pectra ≤ fork)
    (flag : gloas = false → fork < .glamsterdam) {s t : BeaconState preset fork}
    (indexable : s.RegistryIndexable)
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
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have advance := run.epochedOk
  -- The caching of the slot keeps the registry.
  have cachedIndexable : run.cached.RegistryIndexable := by
    unfold BeaconState.RegistryIndexable
    rw [cachedEq]
    exact indexable
  rw [cachedEq] at advance cachedIndexable
  obtain ⟨_, advance⟩ | ⟨_, same⟩ := epochIfLast_cases advance
  · obtain ⟨calls, trace, covered, appended, firsts, rates⟩ :=
      epoch_exit_rates gloas callRate electra flag cachedIndexable advance ceiling
    exact ⟨calls, trace, covered, appended, firsts, rates⟩
  · rw [AdvanceSlotRun.result, same]
    exact ⟨[], .nil _ _, .of_data rfl, .of_kept rfl, by simp [DepartureCallsFrom], by simp⟩
include callRate consRate in
private theorem step_exit_rates
    {u v : ForkedBeaconState preset}
    (step : Step config checks u v) (electra : .pectra ≤ u.fork)
    (flag : gloas = false → v.fork < .glamsterdam) (targetElectra : .pectra ≤ v.fork)
    (beforePq : v.fork < .pq) (indexable : u.state.RegistryIndexable)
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
  have sourceFlag : gloas = false → u.fork < .glamsterdam :=
    fun unset => Nat.lt_of_le_of_lt step.chainStep.fork_le (flag unset)
  cases step with
  | slot ok =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    obtain ⟨frame, data⟩ := upgrades_departureQueues (s := ⟨u.fork, advanced⟩)
      electra beforePq upgraded targetElectra
    obtain ⟨calls, trace, covered, appended, firsts, rates⟩ :=
      slot_exit_rates gloas callRate electra sourceFlag indexable advancedOk ceiling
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
        (slot_consolidationFrame electra advancedOk)
      have epoch := congrArg Prod.fst both
      have balance := congrArg (fun q => q.2.1) both
      change v.state.earliestConsolidationEpoch targetElectra =
        u.state.earliestConsolidationEpoch electra at epoch
      change v.state.consolidationBalanceToConsume targetElectra =
        u.state.consolidationBalanceToConsume electra at balance
      rw [epoch, balance]
      exact .nil _ _
  | block engine signed due ok =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    exact block_exit_rates gloas callRate consRate electra sourceFlag beforePq indexable
      run.processedOk
      ceiling
include callRate consRate consMono in
private theorem run_exit_rates
    (electraX : .pectra ≤ x.fork) {y : ForkedBeaconState preset}
    (tail : Run config checks x y) (flag : gloas = false → y.fork < .glamsterdam)
    (targetElectra : .pectra ≤ y.fork) (beforePq : y.fork < .pq)
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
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
      ih (fun unset => Nat.lt_of_le_of_lt step.chainStep.fork_le (flag unset)) middleElectra
        (Nat.lt_of_le_of_lt step.chainStep.fork_le beforePq)
        (fun previous member => indexable previous (.earlier member _))
        (fun previous member => ceilings previous (.earlier member _))
    obtain ⟨two, lastCons, covered, twoTrace, twoQueue, lastConsTrace, lastEntries,
      lastConsFrom, lastConsRates, twoFrom, twoRates⟩ :=
      step_exit_rates gloas callRate consRate step middleElectra flag targetElectra beforePq
        (indexable step (.last _ _)) (ceilings step (.last _ _))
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
/-- Partial debits fit the initial queue and the appended exit-call trace.

With the flag set, it holds at every fork. -/
theorem run_partial_queue_trace_any_fork (high horizon : Nat)
    (electra : .pectra ≤ x.fork) {y : ForkedBeaconState preset}
    (tail : Run config checks x y) (flag : gloas = false → y.fork < .glamsterdam)
    (beforePq : y.fork < .pq)
    -- Each step starts with 64-bit registry positions.
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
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
        floorPartialDebit (UInt64.ofNat i) e).sum ≤
        (((x.state.pendingPartialWithdrawals electra).data.toList.filter
          (fun entry => entry.withdrawableEpoch.toNat ≤ horizon)).map (·.amount.toNat)).sum +
        ((calls.filter fun called => called.index.isNone &&
          decide (called.call.epoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
            horizon)).map (·.call.amount.toNat)).sum := by
  obtain ⟨calls, _, _, trace, queue, _, _, _, _, firsts, rates⟩ :=
    run_exit_rates (consEnvelope := fun _ => 2 ^ 64) gloas callRate
      (by
        intro fork s _ total rate read computed atEpoch bound
        exact (UInt64.toNat_lt rate).le)
      monotone_const
      electra tail flag
      (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)) beforePq indexable ceilings
  have partials := run_partial_queue_due tail electra beforePq indexable replayed horizon
    endpoint
    (calls.filterMap (·.entry)) queue
  rw [partials_entries_due_sum] at partials
  exact ⟨calls, trace, firsts, rates, partials⟩

/-- A branch's partial cost plus the kept due entries it leaves is at most those it had and added.

It holds at every fork when each step starts with 64-bit registry positions.

An entry is kept when `keep` selects it.

Every entry counted is due by the cutoff. -/
theorem run_partial_queue_net_any_fork {cost : BalanceEvent preset → Nat}
    {keep : PendingPartialWithdrawal → Bool}
    (charged : PartialCost (config := config) (checks := checks) cost keep) (high cutoff : Nat)
    (electra : .pectra ≤ x.fork) {y : ForkedBeaconState preset}
    (tail : Run config checks x y) (beforePq : y.fork < .pq)
    -- From Gloas the cost must also fit the withdrawals that follow a full parent.
    (atGloas : .glamsterdam ≤ y.fork → PartialCostGloas cost keep)
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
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
      (consEnvelope := fun _ => 2 ^ 64) true
      (by intros; exact (UInt64.toNat_lt _).le)
      (by intros; exact (UInt64.toNat_lt _).le)
      monotone_const
      electra tail (fun unset => by cases unset)
      (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)) beforePq indexable
      (fun _ _ total _ => (UInt64.toNat_lt total).le)
  refine ⟨calls.filterMap (·.entry), ?_,
    run_partial_queue_due_of charged atGloas tail electra beforePq indexable replayed cutoff
      endpoint _ queue⟩
  intro entry member
  obtain ⟨called, present, found⟩ := List.mem_filterMap.mp member
  have pushed := (called.pushed entry found).2
  have spent := called.call.epoch_ge.2
  have first := firsts called present
  omega

end

section
variable {x : ForkedBeaconState preset}
variable {ceilingValue exitEnvelope : Nat → Nat}
variable (callRate : ∀ {fork : Fork} {s : BeaconState preset fork}
    (_early : fork < .glamsterdam) (call : DepartureQueueCall),
    computeActivationExitEpoch preset (getCurrentEpoch s) = .ok call.first →
    exitChurnLimit config s = .ok call.rate → ∀ {total : Gwei},
    getTotalActiveBalance s = .ok total →
    total.toNat ≤ ceilingValue ((getCurrentEpoch s).toNat - (getCurrentEpoch x.state).toNat) →
    ∀ n, call.first.toNat ≤ n → call.earliest.toNat < n → n ≤ call.epoch.toNat →
    call.rate.toNat ≤ exitEnvelope (n - (getCurrentEpoch x.state).toNat))

include callRate in
/-- Partial debits fit the initial queue and the appended exit-call trace. -/
theorem run_partial_queue_trace
    (_slot_zero : ∀ {u v : ForkedBeaconState preset}
      (ok : advanceSlotAcross config checks u = .ok v) (_early : v.fork < .glamsterdam)
      {events : List (BalanceEvent preset)}, (Step.slot ok).balanceEvents = .ok events →
      (events.map fun e => ∑ i ∈ Finset.range e.before.state.validators.data.size,
        floorPartialDebit (UInt64.ofNat i) e).sum = 0)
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
        floorPartialDebit (UInt64.ofNat i) e).sum ≤
        (((x.state.pendingPartialWithdrawals electra).data.toList.filter
          (fun entry => entry.withdrawableEpoch.toNat ≤ horizon)).map (·.amount.toNat)).sum +
        ((calls.filter fun called => called.index.isNone &&
          decide (called.call.epoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
            horizon)).map (·.call.amount.toNat)).sum :=
  run_partial_queue_trace_any_fork false (fun flag => callRate (flag rfl)) high horizon electra
    tail (fun _ => early) (Nat.lt_trans early (by decide)) (run_indexable_of_early tail early)
    replayed endpoint ceilings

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
          (·.amount.toNat)).sum :=
  run_partial_queue_net_any_fork charged high cutoff electra tail (Nat.lt_trans early (by decide))
    (fun gloas => absurd early (Nat.not_lt_of_le gloas)) (run_indexable_of_early tail early)
    replayed endpoint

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

/-- From Electra and before Gloas, the debit of one key is a cost.

It selects the queued entries of that key. -/
theorem partialCost_key (v : ValidatorIndex) :
    PartialCost (config := config) (checks := checks) (floorPartialDebit (preset := preset) v)
      (fun entry => decide (entry.validatorIndex = v)) where
  quiet e source := by simp [floorPartialDebit, source]
  paid := by
    intro fork _ _ electra _ _ _ _ _ early computed
    have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt early
    simpa [floorPartialDebit, electra, notGloas, computed] using
      (getPendingPartialWithdrawals_taken computed).2 v
  slot ok _ _ replayed := List.sum_eq_zero fun _ member => by
    obtain ⟨e, present, rfl⟩ := List.mem_map.mp member
    simp [floorPartialDebit, slot_events_no_withdrawals_any_fork ok replayed e present]

/-- A balance event pays partial withdrawals to the keys of at most one sweep. -/
private theorem withdrawals_paid_card (e : BalanceEvent preset) :
    ∃ paid : Finset ValidatorIndex,
      paid.card ≤ preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat ∧
      ∀ i : ValidatorIndex, 0 < floorPartialDebit i e → i ∈ paid := by
  -- The keys of one pass over the queued partial withdrawals fit one sweep.
  have sweep : ∀ {fork : Fork} {state : BeaconState preset fork} {electra : .pectra ≤ fork}
      {start next : WithdrawalIndex} {prior partials : Array Withdrawal} {count : Nat},
      getPendingPartialWithdrawals state electra start prior = .ok (partials, next, count) →
      ∃ paid : Finset ValidatorIndex,
        paid.card ≤ preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat ∧
        ∀ i : ValidatorIndex, 0 < withdrawnFrom partials i → i ∈ paid := by
    intro _ _ _ _ _ _ partials _ computed
    refine ⟨(partials.toList.map (·.validatorIndex)).toFinset, ?_, ?_⟩
    · calc
        _ ≤ (partials.toList.map (·.validatorIndex)).length := List.toFinset_card_le _
        _ = partials.size := by simp
        _ ≤ _ := getPendingPartialWithdrawals_size_le computed
    · intro i paid
      by_contra absent
      have apart : ∀ w ∈ partials.toList, w.validatorIndex ≠ i := fun w present same =>
        absent (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, present, same⟩))
      rw [withdrawnFrom_eq_zero apart] at paid
      exact Nat.lt_irrefl 0 paid
  have nothing : ∃ paid : Finset ValidatorIndex,
      paid.card ≤ preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat ∧
      ∀ i : ValidatorIndex, 0 < 0 → i ∈ paid := ⟨∅, by simp, fun _ zero => absurd zero (by omega)⟩
  by_cases source : e.source = .withdrawals
  swap
  · simpa [floorPartialDebit, source] using nothing
  by_cases electra : .pectra ≤ e.before.fork
  swap
  · simpa [floorPartialDebit, source, electra] using nothing
  by_cases gloas : .glamsterdam ≤ e.before.fork
  · by_cases full : isParentBlockFull e.before.state gloas = true
    swap
    · simpa [floorPartialDebit, source, electra, gloas, full] using nothing
    -- After a full parent, the partials follow the queued builder withdrawals.
    cases builders : getBuilderWithdrawals e.before.state gloas
        (e.before.state.nextWithdrawalIndex (Nat.le_trans (by decide) electra)) #[] with
    | error => simpa [floorPartialDebit, source, electra, gloas, full, builders] using nothing
    | ok result =>
      obtain ⟨prior, start, _⟩ := result
      cases computed : getPendingPartialWithdrawals e.before.state electra start prior with
      | error =>
        simpa [floorPartialDebit, source, electra, gloas, full, builders, computed] using nothing
      | ok pass =>
        obtain ⟨partials, _, _⟩ := pass
        simpa [floorPartialDebit, source, electra, gloas, full, builders, computed] using
          sweep computed
  · cases computed : getPendingPartialWithdrawals e.before.state electra
        (e.before.state.nextWithdrawalIndex (Nat.le_trans (by decide) electra)) #[] with
    | error => simpa [floorPartialDebit, source, electra, gloas, computed] using nothing
    | ok pass =>
      obtain ⟨partials, _, _⟩ := pass
      simpa [floorPartialDebit, source, electra, gloas, computed] using sweep computed

/-- From Electra, a block pays partial withdrawals to the keys of at most one sweep.

Each key it pays has an entry that the block takes, due at its start. -/
private theorem block_partial_paid {fork : Fork} {s finish : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    {due : upgradeDue config ⟨fork, s⟩ = false}
    {applied : applySignedBlock config checks engine s signed true = .ok finish}
    (electra : .pectra ≤ fork)
    -- The step ends before PQ.
    (beforePq : fork < .pq) (indexable : s.RegistryIndexable)
    {events : List (BalanceEvent preset)}
    (replayed : (Step.block engine signed due applied).balanceEvents = .ok events) :
    ∃ paid : Finset ValidatorIndex,
      paid.card ≤ preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat ∧
      ∀ e ∈ events, ∀ i : ValidatorIndex, 0 < floorPartialDebit i e → i ∈ paid ∧
        ∃ entry ∈ (Step.block engine signed due applied).partialsRemoved,
          entry.validatorIndex = i ∧ entry.withdrawableEpoch ≤ getCurrentEpoch s := by
  -- The block records one withdrawals event, before or after Gloas.
  obtain ⟨single, filtered⟩ :
      ∃ single, events.filter (fun e => e.source == .withdrawals) = [single] := by
    by_cases gloas : .glamsterdam ≤ fork
    · obtain ⟨_, _, _, _, _, _, _, _, filtered⟩ :=
        gloas_block_withdrawal_filter gloas engine signed.message
          (Step.balanceEvents_block_gloas gloas replayed)
      exact ⟨_, filtered⟩
    · obtain ⟨_, _, _, _, _, _, filtered⟩ :=
        block_withdrawal_filter (Nat.lt_of_not_le gloas) engine signed.message electra
          (Step.balanceEvents_block (Nat.lt_of_not_le gloas) replayed)
      exact ⟨_, filtered⟩
  obtain ⟨paid, card, cover⟩ := withdrawals_paid_card single
  refine ⟨paid, card, fun e member i positive => ⟨?_, ?_⟩⟩
  · have source : e.source = .withdrawals := by
      by_contra different
      simp [floorPartialDebit, different] at positive
    have selected : e ∈ events.filter (fun e => e.source == .withdrawals) :=
      List.mem_filter.mpr ⟨member, by simp [source]⟩
    rw [filtered, List.mem_singleton] at selected
    subst selected
    exact cover i positive
  · -- The key's debit fits the entries of the key that the block takes.
    have bound := block_partial_sum_any_fork (partialCost_key i)
      (fun _ => partialCostGloas_key i) electra beforePq indexable replayed
    have sumPos : 0 < (((Step.block engine signed due applied).partialsRemoved.filter
        (fun entry => decide (entry.validatorIndex = i))).map (·.amount.toNat)).sum :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le positive
        (List.le_sum_of_mem (List.mem_map_of_mem member))) bound.1
    have nonempty : (Step.block engine signed due applied).partialsRemoved.filter
        (fun entry => decide (entry.validatorIndex = i)) ≠ [] := by
      intro empty
      simp [empty] at sumPos
    obtain ⟨entry, entryMem⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨taken, same⟩ := List.mem_filter.mp entryMem
    exact ⟨entry, taken, of_decide_eq_true same, bound.2 entry taken⟩

/-- Every validator paid a partial withdrawal comes from an early removed entry or a late sweep.

It holds at every fork when each step starts with 64-bit registry positions.

The run must end before PQ. -/
private theorem run_partial_paid_split
    (high cutoff horizon : Nat) {x y : ForkedBeaconState preset}
    (electra : .pectra ≤ x.fork) (tail : Run config checks x y)
    -- The run ends before PQ.
    (beforePq : y.fork < .pq)
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    (endpoint : (getCurrentEpoch y.state).toNat ≤ horizon) :
    ∃ latePaid : Finset ValidatorIndex,
      latePaid.card ≤
        blocksFrom cutoff tail * preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat ∧
      ∀ e ∈ events, ∀ i : ValidatorIndex, 0 < floorPartialDebit i e →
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
    have middleEpoch : (getCurrentEpoch middle.state).toNat ≤ horizon :=
      (UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le).trans endpoint
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    obtain ⟨latePrior, cardPrior, coverPrior⟩ :=
      ih (Nat.lt_of_le_of_lt step.chainStep.fork_le beforePq)
        (fun previous member => indexable previous (.earlier member _)) priorOk middleEpoch
    have coverPriorLift : ∀ e ∈ prior, ∀ i : ValidatorIndex, 0 < floorPartialDebit i e →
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
        · have quiet := slot_events_no_withdrawals_any_fork ok addedOk e fresh
          simp [floorPartialDebit, quiet] at positive
      | @block fork before after engine signed due applied =>
        obtain ⟨stepPaid, stepCard, stepCover⟩ :=
          block_partial_paid middleElectra beforePq (indexable _ (.last _ _)) addedOk
        by_cases reached : cutoff ≤ (getCurrentEpoch before).toNat
        · refine ⟨latePrior ∪ stepPaid, ?_, ?_⟩
          · calc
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
            · exact .inr (Finset.mem_union_right _ (stepCover e fresh i positive).1)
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
            obtain ⟨entry, taken, same, dueStart⟩ := (stepCover e fresh i positive).2
            have dueMiddle : entry.withdrawableEpoch.toNat ≤ (getCurrentEpoch before).toNat :=
              UInt64.le_iff_toNat_le.mp dueStart
            refine ⟨entry, List.mem_append_right _ taken, ?_, ?_, same⟩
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

From the cutoff through the horizon, each slot pays at most one sweep.

It holds at every fork when each step starts with 64-bit registry positions.

The run must end before PQ. -/
theorem run_partial_paid_card_le_any_fork
    (high horizon : Nat) {x y : ForkedBeaconState preset}
    (electra : .pectra ≤ x.fork) (tail : Run config checks x y) (beforePq : y.fork < .pq)
    -- Each step starts with 64-bit registry positions.
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    (endpoint : (getCurrentEpoch y.state).toNat ≤ horizon)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) :
    let cutoff :=
      max ((getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
        (x.state.earliestExitEpoch electra).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat
    ∃ paid : Finset ValidatorIndex,
      (∀ e ∈ events, ∀ i : ValidatorIndex, 0 < floorPartialDebit i e → i ∈ paid) ∧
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
  obtain ⟨latePaid, lateCard, cover⟩ := run_partial_paid_split
    high cutoff horizon electra tail beforePq indexable replayed endpoint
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
      run_indexedTrace_sites_cap tail electra targetElectra beforePq (2 ^ 64) (2 ^ 64)
        indexable
        (fun _ _ rate _ => (UInt64.toNat_lt rate).le)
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

/-- Validators paid a pending partial withdrawal number at most early due entries plus late sweeps.

The cutoff is the start of the exit queue plus the withdrawal delay, before any new request matures.

From the cutoff through the horizon, each slot pays at most one sweep. -/
theorem run_partial_paid_card_le
    -- The slot fact of the a priori bound.
    (_slot_no_withdrawals : ∀ {u v : ForkedBeaconState preset}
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
      (∀ e ∈ events, ∀ i : ValidatorIndex, 0 < floorPartialDebit i e → i ∈ paid) ∧
      paid.card ≤
        (x.state.pendingPartialWithdrawals electra).data.toList.countP (fun w =>
          decide (w.withdrawableEpoch.toNat ≤ horizon) &&
            decide (w.withdrawableEpoch.toNat < cutoff)) +
        if cutoff ≤ horizon then
          (horizon + 1 - cutoff) * preset.SLOTS_PER_EPOCH.toNat *
            preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat
        else 0 :=
  run_partial_paid_card_le_any_fork high horizon electra tail (Nat.lt_trans early (by decide))
    (run_indexable_of_early tail early) replayed endpoint positive

end

end EthLib.Consensus.DirectSafety
