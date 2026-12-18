module

public import EthLib.Consensus.Proofs.DirectSafety.IntervalFunding
import all EthLib.Consensus.Proofs.DirectSafety.IntervalFunding

/-!
# Consolidations as transfers

A consolidation moves balance from its source to its target and issues none.

A chain of consolidations can move the same balance several times, beyond what its sources held.

The credits that reach other keys are at most the start balances and other credits of the sources.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The pending consolidations of a state of any fork, and none before Electra. -/
abbrev pendingQueue (s : ForkedBeaconState preset) : List PendingConsolidation :=
  fundingSources s.state

/-- The keys whose balance a consolidation event of the list lowers. -/
def consolidationSources : List (BalanceEvent preset) → Finset Nat
  | [] => ∅
  | event :: rest =>
    -- Only a source loses balance in a pass of pending consolidations.
    (if event.source = .consolidations then
      (Finset.range event.before.state.balances.data.size).filter fun i =>
        actualBalanceAt event.after i < actualBalanceAt event.before i
    else ∅) ∪ consolidationSources rest

/-- The credits of the consolidation events of the list, each at its credit limit. -/
def consolidationCredits (events : List (BalanceEvent preset)) : Nat :=
  (events.map fun e => if e.source = .consolidations then e.creditLimit else 0).sum

/-- The consolidation credits of two lists add up. -/
theorem consolidationCredits_append (one two : List (BalanceEvent preset)) :
    consolidationCredits (one ++ two) = consolidationCredits one + consolidationCredits two := by
  simp [consolidationCredits]

/-- A list with no consolidation event has no consolidation credit. -/
theorem consolidationCredits_eq_zero {events : List (BalanceEvent preset)}
    (none : ∀ e ∈ events, e.source ≠ .consolidations) : consolidationCredits events = 0 := by
  unfold consolidationCredits
  refine List.sum_eq_zero fun x member => ?_
  obtain ⟨e, inside, rfl⟩ := List.mem_map.mp member
  simp [none e inside]

/-- The balance that the sources of the consolidation events can pay out.

Each source counts its balance at `x` and the credits of its other events.

Those are the events other than consolidations. -/
def consolidationPool (x : ForkedBeaconState preset) (events : List (BalanceEvent preset)) :
    Nat :=
  ∑ i ∈ consolidationSources events,
    (actualBalanceAt x i +
      (events.map fun e => if e.source = .consolidations then 0 else
        actualBalanceAt e.after i - actualBalanceAt e.before i).sum)

/-- The consolidation charge of the envelope: the credits, or the pool when smaller. -/
def consolidationCharge (x : ForkedBeaconState preset) (events : List (BalanceEvent preset)) :
    Nat :=
  min (consolidationCredits events) (consolidationPool x events)

/-- More events can only add sources and credits to the pool. -/
theorem consolidationPool_le_append (x : ForkedBeaconState preset)
    (first second : List (BalanceEvent preset)) :
    consolidationPool x first ≤ consolidationPool x (first ++ second) := by
  have sources : consolidationSources (first ++ second) =
      consolidationSources first ∪ consolidationSources second := by
    induction first with
    | nil => simp [consolidationSources]
    | cons event rest ih => simp [consolidationSources, ih, Finset.union_assoc]
  unfold consolidationPool
  rw [sources]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_)
    (Finset.sum_le_sum_of_subset Finset.subset_union_left)
  simp only [List.map_append, List.sum_append]
  omega

/-- More events can only raise the consolidation charge. -/
theorem consolidationCharge_le_append (x : ForkedBeaconState preset)
    (first second : List (BalanceEvent preset)) :
    consolidationCharge x first ≤ consolidationCharge x (first ++ second) := by
  refine min_le_min ?_ (consolidationPool_le_append x first second)
  simp only [consolidationCredits, List.map_append, List.sum_append]
  omega

/-- A key is a source exactly when some consolidation event of the list lowers it. -/
private theorem mem_consolidationSources (events : List (BalanceEvent preset)) (i : Nat) :
    i ∈ consolidationSources events ↔ ∃ e ∈ events, e.source = .consolidations ∧
      i < e.before.state.balances.data.size ∧
        actualBalanceAt e.after i < actualBalanceAt e.before i := by
  induction events with
  | nil => simp [consolidationSources]
  | cons event rest ih =>
    simp only [consolidationSources, Finset.mem_union, ih, List.mem_cons]
    constructor
    · rintro (first | ⟨e, member, rest⟩)
      · split at first
        · rename_i cons
          simp only [Finset.mem_filter, Finset.mem_range] at first
          exact ⟨event, .inl rfl, cons, first⟩
        · simp at first
      · exact ⟨e, .inr member, rest⟩
    · rintro ⟨e, (rfl | member), cons, rest⟩
      · left
        simp only [cons, ↓reduceIte, Finset.mem_filter, Finset.mem_range]
        exact rest
      · exact .inr ⟨e, member, cons, rest⟩

/-- A sum over a list is monotone in its summands. -/
private theorem list_sum_le {α : Type} {f g : α → Nat} :
    ∀ {l : List α}, (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => le_refl _
  | a :: rest, each => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (each a List.mem_cons_self)
      (list_sum_le fun b member => each b (List.mem_cons_of_mem _ member))

/-- A sum over keys of a sum over a list is the sum over the list of the sums over keys. -/
private theorem sum_list_swap {α : Type} (F : α → Nat → Nat) (A : Finset Nat) :
    ∀ l : List α, ∑ i ∈ A, (l.map fun a => F a i).sum = (l.map fun a => ∑ i ∈ A, F a i).sum
  | [] => by simp
  | a :: rest => by
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, sum_list_swap F A rest]

/-- A sum over a set is at most that over another that holds each nonzero summand. -/
private theorem sum_le_of_support (f : Nat → Nat) (A B : Finset Nat)
    (inside : ∀ i ∈ A, f i ≠ 0 → i ∈ B) : ∑ i ∈ A, f i ≤ ∑ i ∈ B, f i := by
  rw [← Finset.sum_filter_ne_zero]
  refine Finset.sum_le_sum_of_subset fun i member => ?_
  rw [Finset.mem_filter] at member
  exact inside i member.1 member.2

/-- A balance that is not zero sits inside the array. -/
private theorem lt_size_of_ne_zero {s : ForkedBeaconState preset} {i : Nat}
    (nonzero : actualBalanceAt s i ≠ 0) : i < s.state.balances.data.size := by
  by_contra outside
  exact nonzero (by simp [actualBalanceAt, Array.getElem?_eq_none (Nat.le_of_not_lt outside)])

/-- From three facts, the consolidation events credit a set at most the pool of their sources. -/
theorem consolidation_credits_le_pool_of_conserved
    -- The balances start at the state `x`, and `S` is a set of keys.
    (x : ForkedBeaconState preset)
    (events : List (BalanceEvent preset)) (S : Finset Nat)
    -- Over all the events, each key loses at most its balance at `x` plus what it gains.
    (conserved : ∀ i,
      (events.map fun e => actualBalanceAt e.before i - actualBalanceAt e.after i).sum ≤
        actualBalanceAt x i +
          (events.map fun e => actualBalanceAt e.after i - actualBalanceAt e.before i).sum)
    -- Each consolidation event credits exactly what it debits.
    (transfers : ∀ e ∈ events, e.source = .consolidations → e.credits = e.debits)
    -- No consolidation event lowers the balance of a key of the set.
    (outside : ∀ e ∈ events, e.source = .consolidations →
      ∀ i ∈ S, actualBalanceAt e.before i ≤ actualBalanceAt e.after i) :
    -- Sum, over the consolidation events, the increases of the keys of `S`.
    (events.map fun e => if e.source = .consolidations then
      ∑ i ∈ S, (actualBalanceAt e.after i - actualBalanceAt e.before i) else 0).sum ≤
      -- The sum is at most the balances of the sources at `x` and their other credits.
      consolidationPool x events := by
  -- No source is a key of the set.
  have disjoint : Disjoint S (consolidationSources events) := by
    refine Finset.disjoint_left.mpr fun i inS inP => ?_
    obtain ⟨e, member, cons, -, lower⟩ := (mem_consolidationSources events i).mp inP
    have kept := outside e member cons i inS
    omega
  -- A consolidation event credits the set and the sources at most what it debits the sources.
  have perEvent : ∀ e ∈ events,
      ((if e.source = .consolidations then
          ∑ i ∈ S, (actualBalanceAt e.after i - actualBalanceAt e.before i) else 0) +
        ∑ i ∈ consolidationSources events, (if e.source = .consolidations then
          actualBalanceAt e.after i - actualBalanceAt e.before i else 0)) ≤
        ∑ i ∈ consolidationSources events, (if e.source = .consolidations then
          actualBalanceAt e.before i - actualBalanceAt e.after i else 0) := by
    intro e member
    by_cases cons : e.source = .consolidations
    · simp only [cons, ↓reduceIte]
      rw [← Finset.sum_union disjoint]
      calc
        _ ≤ e.credits := sum_le_of_support _ _ _ fun i _ nonzero =>
          Finset.mem_range.mpr (lt_size_of_ne_zero (by omega))
        _ = e.debits := transfers e member cons
        _ ≤ _ := sum_le_of_support _ _ _ fun i _ nonzero =>
          (mem_consolidationSources events i).mpr
            ⟨e, member, cons, lt_size_of_ne_zero (by omega), by omega⟩
    · simp [cons]
  -- A source loses in consolidations at most its balance at `x` plus all its credits.
  have perKey : ∀ i ∈ consolidationSources events,
      (events.map fun e => if e.source = .consolidations then
        actualBalanceAt e.before i - actualBalanceAt e.after i else 0).sum ≤
        (actualBalanceAt x i +
          (events.map fun e => if e.source = .consolidations then 0 else
            actualBalanceAt e.after i - actualBalanceAt e.before i).sum) +
        (events.map fun e => if e.source = .consolidations then
          actualBalanceAt e.after i - actualBalanceAt e.before i else 0).sum := by
    intro i _
    have total := conserved i
    have split : (events.map fun e => actualBalanceAt e.after i - actualBalanceAt e.before i).sum =
        (events.map fun e => if e.source = .consolidations then 0 else
            actualBalanceAt e.after i - actualBalanceAt e.before i).sum +
          (events.map fun e => if e.source = .consolidations then
            actualBalanceAt e.after i - actualBalanceAt e.before i else 0).sum := by
      rw [← List.sum_map_add]
      congr 1
      apply List.map_congr_left
      intro e _
      split_ifs <;> simp
    have less : (events.map fun e => if e.source = .consolidations then
        actualBalanceAt e.before i - actualBalanceAt e.after i else 0).sum ≤
        (events.map fun e => actualBalanceAt e.before i - actualBalanceAt e.after i).sum :=
      list_sum_le fun e _ => by split_ifs <;> simp
    omega
  have sumEvents := list_sum_le perEvent
  rw [List.sum_map_add, ← sum_list_swap, ← sum_list_swap] at sumEvents
  have sumKeys := Finset.sum_le_sum perKey
  rw [Finset.sum_add_distrib] at sumKeys
  unfold consolidationPool
  omega

/-- Over the events of a replay, each balance ends at its start plus its credits less its debits. -/
theorem _root_.EthLib.Consensus.Run.balanceEvents_conserved {x y : ForkedBeaconState preset}
    -- A run leads from `x` to `y`, and `high` is an epoch.
    (run : Run config checks x y) (high : Nat)
    -- The run ends by epoch `high + 1`, so the replay keeps each of its steps.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The replay of the run through `high` gives the events `events`.
    {events : List (BalanceEvent preset)} (replayed : run.balanceEvents high = .ok events)
    -- The balance is read at a position `i`.
    (i : Nat) :
    -- Add to the balance at `y` the debits at `i` over all the events.
    actualBalanceAt y i +
        (events.map fun e => actualBalanceAt e.before i - actualBalanceAt e.after i).sum =
      -- The result equals the balance at `x` plus the credits at `i` over all the events.
      actualBalanceAt x i +
        (events.map fun e => actualBalanceAt e.after i - actualBalanceAt e.before i).sum := by
  -- The events run in order from the start of the run to its end.
  --
  -- Each event starts where the one before it ends.
  have chained : ∀ {a : ForkedBeaconState preset} {list : List (BalanceEvent preset)},
      BalanceChain a y list →
      actualBalanceAt y i +
          (list.map fun e => actualBalanceAt e.before i - actualBalanceAt e.after i).sum =
        actualBalanceAt a i +
          (list.map fun e => actualBalanceAt e.after i - actualBalanceAt e.before i).sum := by
    intro a list chain
    induction list generalizing a with
    | nil => simp [chain i]
    | cons event rest ih =>
      have start := chain.1 i
      have later := ih chain.2
      simp only [List.map_cons, List.sum_cons]
      omega
  exact chained (run_balanceChain_prefixes run high endEpoch replayed).1

/-- A pass of pending consolidations keeps the size and the total of the balances. -/
private theorem pass_total {fork : Fork} (epoch : Epoch) (n : Nat) :
    ∀ (cs : List PendingConsolidation) (s t : BeaconState preset fork) (read : Nat),
      passPendingConsolidations epoch s cs = .ok (t, read) → s.balances.data.size = n →
      t.balances.data.size = n ∧
        ∑ j ∈ Finset.range n, actualBalanceAt ⟨fork, t⟩ j =
          ∑ j ∈ Finset.range n, actualBalanceAt ⟨fork, s⟩ j := by
  intro cs
  induction cs with
  | nil =>
    intro s t read ok size
    cases ok
    exact ⟨size, rfl⟩
  | cons c cs ih =>
    intro s t read ok size
    simp only [passPendingConsolidations, bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨v, found, ok⟩ := ok
    split at ok
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
      obtain ⟨⟨u, m⟩, rest, rfl, rfl⟩ := ok
      exact ih s u m rest size
    · split at ok
      · cases ok
        exact ⟨size, rfl⟩
      · simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at ok
        obtain ⟨balance, readBalance, lowered, lower, raised, raise,
          ⟨u, m⟩, rest, rfl, rfl⟩ := ok
        have size1 := (sameSizes_decreaseBalance lower).2
        have size2 := (sameSizes_increaseBalance raise).2
        have later := ih raised u m rest (by omega)
        refine ⟨later.1, later.2.trans ?_⟩
        have located : s.balances.data[c.sourceIndex.toNat]? = some balance := by
          unfold getBalance at readBalance
          split at readBalance <;> cases readBalance
          assumption
        have sourceIn : c.sourceIndex.toNat < n := by
          rw [← size]
          exact (Array.getElem?_eq_some_iff.mp located).1
        have targetIn : c.targetIndex.toNat < n := by
          obtain ⟨inside, _⟩ := increaseBalance_eq_ok_iff.mp raise
          omega
        -- The source holds at least the amount that moves.
        have cap : (balance ⊓ v.effectiveBalance).toNat ≤
            actualBalanceAt ⟨fork, s⟩ c.sourceIndex.toNat := by
          simp [actualBalanceAt, located, UInt64.toNat_min]
        let moved := (balance ⊓ v.effectiveBalance).toNat
        have raisedAt (j : Nat) : actualBalanceAt ⟨fork, raised⟩ j =
            actualBalanceAt ⟨fork, lowered⟩ j + if c.targetIndex.toNat = j then moved else 0 :=
          actualBalanceAt_increaseBalance raise j
        have loweredAt (j : Nat) : actualBalanceAt ⟨fork, lowered⟩ j +
            (if c.sourceIndex.toNat = j then moved else 0) = actualBalanceAt ⟨fork, s⟩ j := by
          rw [actualBalanceAt_decreaseBalance lower]
          split_ifs with one
          · subst one
            omega
          · omega
        have up := Finset.sum_congr rfl fun j (_ : j ∈ Finset.range n) => raisedAt j
        have down := Finset.sum_congr rfl fun j (_ : j ∈ Finset.range n) => loweredAt j
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq] at up down
        simp only [Finset.mem_range, sourceIn, targetIn, ↓reduceIte] at up down
        exact up.trans down

/-- A pass of pending consolidations credits exactly what it debits. -/
private theorem consolidations_exact {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    -- The pass of pending consolidations takes `s` to `t`.
    (ok : processPendingConsolidations s electra = .ok t)
    -- The event has any credit limit `credit` and debit limit `debit`.
    (credit debit : Nat) :
    -- Take the balance gains of the event of the pass from `s` to `t` with those limits.
    ({ source := .consolidations
       before := ⟨fork, s⟩
       after := ⟨fork, t⟩
       creditLimit := credit
       debitLimit := debit } : BalanceEvent preset).credits =
      -- They equal the balance losses of the same event.
      ({ source := .consolidations
         before := ⟨fork, s⟩
         after := ⟨fork, t⟩
         creditLimit := credit
         debitLimit := debit } : BalanceEvent preset).debits := by
  obtain ⟨-, passed, read, -, pass, -, rfl⟩ := processPendingConsolidations_eq ok
  have facts := pass_total _ s.balances.data.size _ s passed read pass rfl
  -- At each key, the credit and the start balance equal the debit and the end balance.
  have key (j : Nat) :
      (actualBalanceAt ⟨fork, passed⟩ j - actualBalanceAt ⟨fork, s⟩ j) +
          actualBalanceAt ⟨fork, s⟩ j =
        (actualBalanceAt ⟨fork, s⟩ j - actualBalanceAt ⟨fork, passed⟩ j) +
          actualBalanceAt ⟨fork, passed⟩ j := by
    omega
  have both := Finset.sum_congr rfl fun j (_ : j ∈ Finset.range s.balances.data.size) => key j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, facts.2] at both
  simp only [BalanceEvent.credits, BalanceEvent.debits, actualBalanceAt, facts.1] at both ⊢
  omega

/-- Each consolidation event of the list credits exactly what it debits. -/
private abbrev ConsolidationsExact (events : List (BalanceEvent preset)) : Prop :=
  ∀ e ∈ events, e.source = .consolidations → e.credits = e.debits

private theorem exact_append {left right : List (BalanceEvent preset)}
    (first : ConsolidationsExact left) (last : ConsolidationsExact right) :
    ConsolidationsExact (left ++ right) := by
  intro e member
  rcases List.mem_append.mp member with old | new
  · exact first e old
  · exact last e new

/-- A pass recorded under another source adds no consolidation event. -/
private theorem exact_record {fork : Fork} {source : BalanceSource}
    {limits : BeaconState preset fork → Except TransitionError (Nat × Nat)}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    {pre post : BalanceReplay preset fork} (other : source ≠ .consolidations)
    (initial : ConsolidationsExact pre.2)
    (ok : recordBalance source limits action pre = .ok post) : ConsolidationsExact post.2 := by
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨_, _, _, _, rfl⟩ := ok
  refine exact_append initial ?_
  intro e member sourceEq
  obtain rfl := List.mem_singleton.mp member
  exact absurd sourceEq other

/-- A carried pass adds no event. -/
private theorem exact_carry {fork : Fork}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    {pre post : BalanceReplay preset fork} (initial : ConsolidationsExact pre.2)
    (ok : carryBalance action pre = .ok post) : ConsolidationsExact post.2 := by
  simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨_, _, rfl⟩ := ok
  exact initial

/-- In the replay of an epoch, the pass of pending consolidations credits what it debits. -/
private theorem exact_epoch {fork : Fork} {s : BeaconState preset fork}
    {post : BalanceReplay preset fork}
    (ok : epochBalanceReplay (config := config) (checks := checks) s = .ok post) :
    ConsolidationsExact post.2 := by
  refine (epochBalanceReplay_trace ok).transport
    (fun a b : BalanceReplay preset fork => ConsolidationsExact a.2 → ConsolidationsExact b.2)
    (fun _ => id) (fun one two held => two (one held)) ?_ (fun _ member => by cases member)
  intro k member pre after step held
  cases k <;> simp only [epochReplayAction] at step
  case justification | registry => exact exact_carry held step
  case inactivity =>
    split at step
    · exact exact_carry held step
    · cases step; exact held
  case eth1Reset => exact exact_carry held step
  case rewards =>
    exact replayRewards_induction (fun p => ConsolidationsExact p.2)
      (fun prior ok => exact_record (by decide) prior ok)
      (fun penalty prior ok => exact_record (by rcases penalty with rfl | rfl <;> decide)
        prior ok) held step
  case slashings => exact exact_record (by decide) held step
  case pendingDeposits =>
    split at step
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
      obtain ⟨deposited, _, rfl⟩ := step
      refine exact_append held ?_
      intro e member sourceEq
      obtain rfl := List.mem_singleton.mp member
      cases sourceEq
    · cases step; exact held
  case pendingConsolidations =>
    split at step
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
      obtain ⟨consolidated, consolidatedOk, rfl⟩ := step
      refine exact_append held ?_
      intro e member _
      obtain rfl := List.mem_singleton.mp member
      exact consolidations_exact consolidatedOk _ _
    · cases step; exact held
  all_goals simp [EpochStage.prefixStages] at member

/-- The events of a step credit what they debit at each consolidation. -/
private theorem exact_step {x y : ForkedBeaconState preset} (step : Step config checks x y)
    {events : List (BalanceEvent preset)}
    (replayed : step.balanceEvents = .ok events) : ConsolidationsExact events := by
  cases step with
  | block engine signed due ok =>
    -- At every fork, a block records no consolidation event.
    exact fun e member source =>
      absurd source (Step.block_balanceEvents_no_consolidations replayed e member)
  | slot ok =>
    obtain ⟨advanced, cached, crossings, -, -, -, crossingOk, split⟩ :=
      Step.balanceEvents_slot_any_fork ok replayed
    -- The upgrades record only crossings.
    have crossed : ConsolidationsExact crossings := by
      intro e member sourceEq
      have crossing := upgradeBalanceReplay_crossing crossingOk e member
      rw [sourceEq] at crossing
      cases crossing
    rcases split with ⟨-, rfl⟩ | ⟨middle, -, -, recorded, recordOk, -, -, -, -, -, -, -, rfl, -⟩
    · exact crossed
    · exact exact_append (exact_epoch recordOk) crossed

/-- Each consolidation event of a replay credits exactly what it debits, at every fork. -/
theorem _root_.EthLib.Consensus.Run.consolidation_credits_eq_debits_any_fork
    {x y : ForkedBeaconState preset} (run : Run config checks x y) (high : Nat)
    {events : List (BalanceEvent preset)} (replayed : run.balanceEvents high = .ok events) :
    ∀ e ∈ events, e.source = .consolidations → e.credits = e.debits := by
  induction run generalizing events with
  | nil =>
    cases replayed
    simp
  | @snoc middle last pre step ih =>
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    have priorExact := ih priorOk
    split at rest
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
      obtain ⟨added, addedOk, rfl⟩ := rest
      exact exact_append priorExact (exact_step step addedOk)
    · cases rest
      exact priorExact

/-- Each consolidation event of a replay credits exactly what it debits. -/
theorem _root_.EthLib.Consensus.Run.consolidation_credits_eq_debits
    {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (_early : y.fork < .glamsterdam) (high : Nat) {events : List (BalanceEvent preset)}
    (replayed : run.balanceEvents high = .ok events) :
    ∀ e ∈ events, e.source = .consolidations → e.credits = e.debits :=
  run.consolidation_credits_eq_debits_any_fork high replayed

end EthLib.Consensus.DirectSafety
