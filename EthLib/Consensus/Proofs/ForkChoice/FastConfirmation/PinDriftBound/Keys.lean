module

import EthLib.Consensus.Proofs.Transition.InactivityLeakBound
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumDriftBound
import EthLib.Consensus.Proofs.Transition.SlashedFlags
import EthLib.Consensus.Proofs.Transition.LookaheadActive
import EthLib.Consensus.Proofs.DirectSafety.Apriori.BlockFold
import EthLib.Consensus.Proofs.Preset
import Mathlib.Algebra.Order.Floor.Div
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinDriftBound.EventsKept
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinDriftBound.SlashFloor
import Batteries.Data.UInt

@[expose] public section

namespace EthLib.Consensus.Models.Network

open DirectSafety.Apriori.Internal (recordBalance_single)

section

/-! ## The credits of one key along a run -/

namespace PinDrift.Internal

open Base Uint64 Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- The credit of key `i` in one replayed event. -/
def keyCredit (i : ℕ) (e : BalanceEvent preset) : ℕ :=
  actualBalanceAt e.after i - actualBalanceAt e.before i

/-- The credits to the key in one step, from the sources that count at that kind of step. -/
def stepCredit (blockP slotP : BalanceSource → Bool) (v : ℕ)
    {x y : ForkedBeaconState preset} (step : Step config checks x y) : ℕ :=
  let events := step.balanceEvents.toOption.getD []
  match step with
  | .slot _ => ((events.filter (slotP ·.source)).map (PinDrift.Internal.keyCredit v)).sum
  | .block .. => ((events.filter (blockP ·.source)).map (PinDrift.Internal.keyCredit v)).sum

/-- The credits to the key over a run.

The scan includes only steps that start by epoch `high + 1`. -/
def creditScan (blockP slotP : BalanceSource → Bool) (v high : ℕ)
    {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → ℕ
  | _, .nil => 0
  | _, .snoc (middle := m) pre step =>
    let before := PinDrift.Internal.creditScan blockP slotP v high pre
    if (getCurrentEpoch m.state).toNat ≤ high + 1 then
      before + PinDrift.Internal.stepCredit blockP slotP v step
    else before

/-- The credits that a scan reads from a run, after one more step. -/
theorem creditScan_snoc (blockP slotP : BalanceSource → Bool) (v high : ℕ)
    -- The run `pre` ends at `m`.
    {x m y : ForkedBeaconState preset} (pre : Run config checks x m)
    -- The step `step` starts at `m`.
    (step : Step config checks m y) :
    -- The scan of the run with the step added reads as follows.
    PinDrift.Internal.creditScan blockP slotP v high (pre.snoc step) =
      -- If the step starts at an epoch at most `high + 1`, it adds the step's credits to the scan.
      if (getCurrentEpoch m.state).toNat ≤ high + 1 then
        PinDrift.Internal.creditScan blockP slotP v high pre + PinDrift.Internal.stepCredit blockP
          slotP v step
      -- Otherwise it is the scan of `pre`.
      else PinDrift.Internal.creditScan blockP slotP v high pre := rfl

/-- The credits to a key in two consecutive runs add. -/
theorem creditScan_append (blockP slotP : BalanceSource → Bool) (v high : ℕ)
    {x m y : ForkedBeaconState preset} (pre : Run config checks x m)
    (post : Run config checks m y) :
    (PinDrift.Internal.creditScan blockP slotP v high (pre.append post)) =
      (PinDrift.Internal.creditScan blockP slotP v high pre) + (PinDrift.Internal.creditScan blockP
        slotP v high post) := by
  induction post with
  | nil => rfl
  | snoc post step ih =>
    change (PinDrift.Internal.creditScan blockP slotP v high ((pre.append post).snoc step)) = _
    rw [PinDrift.Internal.creditScan_snoc, PinDrift.Internal.creditScan_snoc]
    split
    · omega
    · exact ih

/-- The credits that a scan reads are 0 if each step of the run credits 0. -/
theorem creditScan_eq_zero_of_steps (blockP slotP : BalanceSource → Bool) (v high : ℕ)
    {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (zero : ∀ {m n : ForkedBeaconState preset} (step : Step config checks m n),
      tail.Contains step → PinDrift.Internal.stepCredit blockP slotP v step = 0) :
    (PinDrift.Internal.creditScan blockP slotP v high tail) = 0 := by
  induction tail with
  | nil => rfl
  | @snoc m n pre step ih =>
    have prior := ih fun inner member => zero inner (.earlier member step)
    have here := zero step (.last pre step)
    rw [PinDrift.Internal.creditScan_snoc]
    split <;> omega

/-- The credits of a list of events from one source set are at most those from a larger set. -/
private theorem sum_filter_credit_le (p q : BalanceSource → Bool)
    (sub : ∀ s, p s = true → q s = true) (v : ℕ) (L : List (BalanceEvent preset)) :
    ((L.filter (p ·.source)).map (PinDrift.Internal.keyCredit v)).sum ≤
      ((L.filter (q ·.source)).map (PinDrift.Internal.keyCredit v)).sum := by
  induction L with
  | nil => simp
  | cons e rest ih =>
    by_cases inP : p e.source = true
    · have inQ := sub _ inP
      simp only [List.filter_cons, inP, inQ, ↓reduceIte, List.map_cons, List.sum_cons]
      omega
    · by_cases inQ : q e.source = true
      · simp only [List.filter_cons, inP, inQ, Bool.false_eq_true, ↓reduceIte, List.map_cons,
          List.sum_cons]
        omega
      · simp only [List.filter_cons, inP, inQ, Bool.false_eq_true, ↓reduceIte]
        exact ih

/-- The credits of a set of keys over a run, read as a scan, fit one bound per replayed event. -/
theorem creditScan_bounds {ι : Type} (S : Finset ι) (key : ι → ℕ)
    (blockP slotP : BalanceSource → Bool) (high : ℕ) (T : BalanceEvent preset → ℕ)
    {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) {events : List (BalanceEvent preset)}
    -- The replay of `tail`, for the steps that start by epoch `high + 1`, gives `events`.
    (replayed : tail.balanceEvents high = .ok events)
    -- Each event from `blockP` or `slotP` credits the keys of `S` at most `T` of it in all.
    (each : ∀ e ∈ events, (blockP e.source = true ∨ slotP e.source = true) →
      ∑ v ∈ S, PinDrift.Internal.keyCredit (key v) e ≤ T e) :
    -- Each event counts at most once, so the scans are at most `T` over those events.
    (∑ v ∈ S, (PinDrift.Internal.creditScan blockP slotP (key v) high tail) ≤
      (events.map fun e =>
        if blockP e.source = true ∨ slotP e.source = true then T e else 0).sum) ∧
    -- For a fork `lo` and a source set `src`, the scan bounds the credits from `src` as below.
    (∀ (lo : Fork) (src : BalanceSource → Bool),
      -- A block step counts all of `src`, or from `lo` on it credits no key from `src`.
      ((∀ s, src s = true → blockP s = true) ∨
        ∀ {f : Fork} {u w : BeaconState preset f} {engine : ExecutionEngine preset f}
          {signed : SignedBeaconBlock preset f} {due : upgradeDue config ⟨f, u⟩ = false}
          {ok : applySignedBlock config checks engine u signed true = .ok w}
          {es : List (BalanceEvent preset)}, lo ≤ f →
          (Step.block engine signed due ok : Step config checks ⟨f, u⟩ ⟨f, w⟩).balanceEvents =
            .ok es → ∀ i, ((es.filter (src ·.source)).map (PinDrift.Internal.keyCredit i)).sum = 0)
              →
      -- A slot step counts all of `src`, or from `lo` on it credits no key from `src`.
      ((∀ s, src s = true → slotP s = true) ∨
        ∀ {u w : ForkedBeaconState preset} (ok : advanceSlotAcross config checks u = .ok w)
          {es : List (BalanceEvent preset)}, lo ≤ u.fork →
          (Step.slot ok : Step config checks u w).balanceEvents = .ok es →
            ∀ i, ((es.filter (src ·.source)).map (PinDrift.Internal.keyCredit i)).sum = 0) →
      -- The run starts at or after the fork `lo`.
      lo ≤ x.fork →
      -- Then the credits of each key from `src` over the events are at most its scan.
      ∀ v, ((events.filter (src ·.source)).map (PinDrift.Internal.keyCredit v)).sum ≤
        (PinDrift.Internal.creditScan blockP slotP v high tail)) := by
  induction tail generalizing events with
  | nil =>
    simp only [Run.balanceEvents, pure, Except.pure, Except.ok.injEq] at replayed
    subst replayed
    exact ⟨Nat.le_zero.mpr (Finset.sum_eq_zero fun v _ => rfl), fun _ _ _ _ _ v => by simp⟩
  | @snoc middle last pre step ih =>
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    by_cases selected : (getCurrentEpoch middle.state).toNat ≤ high + 1
    · simp only [selected, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
      obtain ⟨added, addedOk, rfl⟩ := rest
      obtain ⟨previous, previousSrc⟩ :=
        ih priorOk fun e member => each e (List.mem_append_left _ member)
      have swap (L : List (BalanceEvent preset)) : ∑ v ∈ S, (L.map (PinDrift.Internal.keyCredit (key
        v))).sum =
          (L.map fun e => ∑ v ∈ S, PinDrift.Internal.keyCredit (key v) e).sum := by
        simpa using (Multiset.sum_map_sum (m := (L : Multiset (BalanceEvent preset)))
          (s := S) (f := fun e v => PinDrift.Internal.keyCredit (key v) e)).symm
      have part (p : BalanceSource → Bool)
          (sub : ∀ s, p s = true → blockP s = true ∨ slotP s = true) :
          ∑ v ∈ S, ((added.filter fun x => p x.source).map (PinDrift.Internal.keyCredit (key
            v))).sum ≤
            (added.map fun e =>
              if blockP e.source = true ∨ slotP e.source = true then T e else 0).sum := by
        rw [swap]
        calc ((added.filter fun x => p x.source).map fun e => ∑ v ∈ S, PinDrift.Internal.keyCredit
          (key v) e).sum
            ≤ ((added.filter fun x => p x.source).map T).sum := List.sum_le_sum fun e member =>
              each e (List.mem_append_right _ (List.mem_filter.mp member).1)
                (sub _ (by simpa using (List.mem_filter.mp member).2))
          _ = (added.map fun e => if p e.source = true then T e else 0).sum := by
              simpa only [Bool.decide_eq_true] using
                (Base.sum_map_ite_eq_sum_filter (fun e => p e.source = true) T added).symm
          _ ≤ _ := List.sum_le_sum fun e _ => by
              by_cases hp : p e.source = true
              · have := sub _ hp
                simp [hp, this]
              · simp [hp]
      have step_le : ∑ v ∈ S, PinDrift.Internal.stepCredit blockP slotP (key v) step ≤
          (added.map fun e =>
            if blockP e.source = true ∨ slotP e.source = true then T e else 0).sum := by
        cases step with
        | slot ok =>
          simp only [PinDrift.Internal.stepCredit, addedOk, Except.toOption, Option.getD_some]
          exact part slotP fun _ h => Or.inr h
        | block engine signed due ok =>
          simp only [PinDrift.Internal.stepCredit, addedOk, Except.toOption, Option.getD_some]
          exact part blockP fun _ h => Or.inl h
      refine ⟨?_, fun lo src blockKind slotKind start v => ?_⟩
      · simp only [PinDrift.Internal.creditScan_snoc, selected, ↓reduceIte, Finset.sum_add_distrib,
          List.map_append, List.sum_append]
        omega
      · have prior := previousSrc lo src blockKind slotKind start v
        have stepSrc : ((added.filter (src ·.source)).map (PinDrift.Internal.keyCredit v)).sum ≤
            PinDrift.Internal.stepCredit blockP slotP v step := by
          have inRun := Nat.le_trans start (fork_le_of_chainSteps pre.chainSteps)
          cases step with
          | slot ok =>
            simp only [PinDrift.Internal.stepCredit, addedOk, Except.toOption, Option.getD_some]
            rcases slotKind with covered | quiet
            · exact sum_filter_credit_le src slotP covered v added
            · rw [quiet ok inRun addedOk v]
              exact Nat.zero_le _
          | block engine signed due ok =>
            simp only [PinDrift.Internal.stepCredit, addedOk, Except.toOption, Option.getD_some]
            rcases blockKind with covered | quiet
            · exact sum_filter_credit_le src blockP covered v added
            · rw [quiet inRun addedOk v]
              exact Nat.zero_le _
        simp only [PinDrift.Internal.creditScan_snoc, selected, ↓reduceIte, List.filter_append,
          List.map_append,
          List.sum_append]
        omega
    · simp only [selected, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at rest
      obtain rfl := rest
      obtain ⟨previous, previousSrc⟩ := ih priorOk each
      refine ⟨?_, fun lo src blockKind slotKind start v => ?_⟩
      · simp only [PinDrift.Internal.creditScan_snoc, selected, ↓reduceIte]
        exact previous
      · simp only [PinDrift.Internal.creditScan_snoc, selected, ↓reduceIte]
        exact previousSrc lo src blockKind slotKind start v

/-- The credits of a set of keys over a run, read as a scan, fit one bound per replayed event. -/
theorem creditScan_sum_le {ι : Type} (S : Finset ι) (key : ι → ℕ)
    -- A block step counts the events of `blockP`, and a slot step those of `slotP`.
    (blockP slotP : BalanceSource → Bool) (high : ℕ) (T : BalanceEvent preset → ℕ)
    {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) {events : List (BalanceEvent preset)}
    -- The run replays to `events`, from its steps that start at an epoch at most `high + 1`.
    (replayed : tail.balanceEvents high = .ok events)
    -- Each event of `blockP` or `slotP` credits the keys of `S` at most `T e` in total.
    (each : ∀ e ∈ events, (blockP e.source = true ∨ slotP e.source = true) →
      ∑ v ∈ S, PinDrift.Internal.keyCredit (key v) e ≤ T e) :
    -- The scans of the keys add to at most the bounds of those events, each counted once.
    ∑ v ∈ S, (PinDrift.Internal.creditScan blockP slotP (key v) high tail) ≤
      (events.map fun e =>
        if blockP e.source = true ∨ slotP e.source = true then T e else 0).sum :=
  (PinDrift.Internal.creditScan_bounds S key blockP slotP high T tail replayed each).1

/-- The net rise of a key in one step.

A block step counts the rise of the key's balance across it, and a slot step counts nothing. -/
def stepNet (v : ℕ) {x y : ForkedBeaconState preset} (step : Step config checks x y) : ℕ :=
  match step with
  | .block .. => actualBalanceAt y v - actualBalanceAt x v
  | .slot _ => 0

/-- The net credits to the key in the block steps of a run.

A block step counts the rise of the key's balance across the whole step.

A credit that the same step takes back counts for nothing.

The scan includes only steps that start by epoch `high + 1`. -/
def netScan (v high : ℕ) {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → ℕ
  | _, .nil => 0
  | _, .snoc (middle := m) pre step =>
    if (getCurrentEpoch m.state).toNat ≤ high + 1 then
      PinDrift.Internal.netScan v high pre + PinDrift.Internal.stepNet v step
    else PinDrift.Internal.netScan v high pre

/-- The net credits to a key in the block steps of a run, after one more step. -/
theorem netScan_snoc (v high : ℕ) {x m y : ForkedBeaconState preset}
    (pre : Run config checks x m) (step : Step config checks m y) :
    PinDrift.Internal.netScan v high (pre.snoc step) =
      if (getCurrentEpoch m.state).toNat ≤ high + 1 then
        PinDrift.Internal.netScan v high pre + PinDrift.Internal.stepNet v step
      else PinDrift.Internal.netScan v high pre := rfl

/-- A run with no step has no net credits. -/
theorem netScan_nil (v high : ℕ) {x : ForkedBeaconState preset} :
    PinDrift.Internal.netScan v high (Run.nil : Run config checks x x) = 0 := rfl

/-- A run with no step has no credits to scan. -/
theorem creditScan_nil (blockP slotP : BalanceSource → Bool) (v high : ℕ)
    {x : ForkedBeaconState preset} :
    (PinDrift.Internal.creditScan blockP slotP v high (Run.nil : Run config checks x x)) = 0 := rfl

/-- Events within their credit limits credit the slashing events at most their limits. -/
theorem slashing_credits_le_limits (events : List (BalanceEvent preset))
    (bounded : ∀ e ∈ events, e.credits ≤ e.creditLimit) :
    ((events.filter (·.source = .slashings)).map BalanceEvent.credits).sum ≤
      (events.map fun e => if e.source = .slashings then e.creditLimit else 0).sum := by
  induction events with
  | nil => simp
  | cons head rest ih =>
    have tailLe := ih fun e member => bounded e (List.mem_cons_of_mem _ member)
    have headLe := bounded head List.mem_cons_self
    by_cases source : head.source = .slashings
    · simp only [List.filter_cons, source, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
      omega
    · simp only [List.filter_cons, source, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons]
      omega

/-! ## A floor and a ceiling on one key's effective balance -/

/-- A successful update of the effective balances applies the scalar update at each index. -/
private theorem effective_update_at {f : Fork} {s t : BeaconState preset f}
    -- The update of the effective balances takes `s` to `t`.
    (ok : processEffectiveBalanceUpdates s = .ok t) {i : ℕ}
    -- The index is in the registry of `s`.
    (inside : i < s.validators.data.size) :
    -- The validator at the index in `s` is `v`.
    ∃ (v : Validator) (balance new : Gwei), s.validators.data[i]? = some v ∧
      -- The balance at the index in `s` is `balance`.
      s.balances.data[i]? = some balance ∧
      -- In `t`, the validator is `v` with the effective balance `new`.
      t.validators.data[i]? = some { v with effectiveBalance := new } ∧
      -- The scalar update of `v`, which reads `balance` and the cap of `v`, gives `new`.
      updatedEffectiveBalance preset (maxEffectiveBalanceAtFork preset f v) balance
        v.effectiveBalance = .ok new := by
  have found : ∃ v, s.validators.data[i]? = some v :=
    ⟨_, Array.getElem?_eq_getElem inside⟩
  obtain ⟨v, found⟩ := found
  obtain ⟨balance, owned⟩ := processEffectiveBalanceUpdates_owned ok found
  obtain ⟨new, read, updated⟩ := processEffectiveBalanceUpdates_effectiveBalance_eq ok found owned
  exact ⟨v, balance, new, found, owned, read, updated⟩

/-- The update of the effective balances keeps a lower bound on the effective balance of a key. -/
private theorem effective_floor_update {f : Fork} {s t : BeaconState preset f}
    -- The update of the effective balances takes `s` to `t`, and `i` is the key.
    (ok : processEffectiveBalanceUpdates s = .ok t) (i capLow low : ℕ)
    -- The key is in the registry of `s`.
    (inside : i < s.validators.data.size)
    -- The bound `low` is at most `capLow`.
    (lowCap : low ≤ capLow)
    -- If the balance leaves the band, the balance rounded down to an increment is at least `low`.
    (reach : (actualBalanceAt ⟨f, s⟩ i + preset.downwardBand < effectiveAt ⟨f, s⟩ i ∨
        effectiveAt ⟨f, s⟩ i + preset.upwardBand < actualBalanceAt ⟨f, s⟩ i) →
      low ≤ actualBalanceAt ⟨f, s⟩ i - actualBalanceAt ⟨f, s⟩ i %
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The old effective balance is at least `low`.
    (previous : low ≤ effectiveAt ⟨f, s⟩ i)
    -- The cap of the key in `t` is at least `capLow`.
    (cap : ∀ v, t.validators.data[i]? = some v →
      capLow ≤ (maxEffectiveBalanceAtFork preset f v).toNat) :
    -- The new value, the old one or the rounded balance at most the cap, is at least `low`.
    low ≤ effectiveAt ⟨f, t⟩ i := by
  obtain ⟨v, balance, new, found, owned, read, updated⟩ := effective_update_at ok inside
  have capped := cap _ read
  change capLow ≤ (maxEffectiveBalanceAtFork preset f v).toNat at capped
  simp only [actualBalanceAt, owned, Option.map_some, Option.getD_some] at reach
  simp only [effectiveAt, found, Option.map_some, Option.getD_some] at reach previous
  simp only [effectiveAt, read, Option.map_some, Option.getD_some]
  rcases updatedEffectiveBalance_split updated with ⟨rfl, -⟩ | ⟨rfl, fires⟩
  · exact previous
  · rw [UInt64.toNat_min, toNat_rounded]
    exact Nat.le_min.mpr ⟨reach fires, Nat.le_trans lowCap capped⟩

/-- One slot step keeps the lower bound, given the balance and the cap after it. -/
private theorem effective_floor_slot {f : Fork} {s t : BeaconState preset f}
    -- One slot step takes `s` to `t`.
    (ok : advanceSlot config checks s = .ok t) (i capLow low : ℕ)
    -- The key is in the registry of `s`.
    (inside : i < s.validators.data.size)
    -- The bound `low` is at most `capLow`.
    (lowCap : low ≤ capLow)
    -- If the balance in `t` leaves the band, rounded down to an increment it is at least `low`.
    (reach : (actualBalanceAt ⟨f, t⟩ i + preset.downwardBand < effectiveAt ⟨f, s⟩ i ∨
        effectiveAt ⟨f, s⟩ i + preset.upwardBand < actualBalanceAt ⟨f, t⟩ i) →
      low ≤ actualBalanceAt ⟨f, t⟩ i - actualBalanceAt ⟨f, t⟩ i %
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The old effective balance is at least `low`.
    (previous : low ≤ effectiveAt ⟨f, s⟩ i)
    -- The cap of the key in `t` is at least `capLow`.
    (cap : ∀ v, t.validators.data[i]? = some v →
      capLow ≤ (maxEffectiveBalanceAtFork preset f v).toNat) :
    -- The effective balance in `t` is at least `low`.
    low ≤ effectiveAt ⟨f, t⟩ i := by
  have life := (registryLifecycle_advanceSlot ok).size_le
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have advance := run.epochedOk
  rw [cachedEq] at advance
  -- Only the epoch transition of the slot step can change an effective balance.
  obtain ⟨_, advance⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases advance
  · obtain ⟨before, after, kept, updated, validators, balances⟩ := balanceDrift_epoch advance
    have insideTail : i < run.epoched.validators.data.size := Nat.lt_of_lt_of_le inside life
    have insideBefore : i < before.validators.data.size := by
      rw [← (sameSizes_processEffectiveBalanceUpdates updated).1]
      rw [validators] at insideTail
      exact insideTail
    have prior : low ≤ effectiveAt ⟨f, before⟩ i := by
      rw [kept i inside]
      exact previous
    have bound := effective_floor_update updated i capLow low insideBefore lowCap
      (by
        rw [kept i inside]
        have reach' := reach
        simp only [actualBalanceAt, balances] at reach' ⊢
        exact reach') prior
      (fun v read => cap v (by rw [validators]; exact read))
    simpa only [effectiveAt, validators] using bound
  · rw [AdvanceSlotRun.result, same]
    exact previous

/-- The update of the effective balances keeps an upper bound on the effective balance of a key. -/
private theorem effective_ceiling_update {f : Fork} {s t : BeaconState preset f}
    -- The update of the effective balances takes `s` to `t`.
    (ok : processEffectiveBalanceUpdates s = .ok t) (i ceil capHigh : ℕ)
    -- The key `i` is in the registry of `s`.
    (inside : i < s.validators.data.size)
    -- The cap bound is a whole number of increments.
    (alignedHigh : capHigh % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    -- The old effective balance is at most the cap bound.
    (old : effectiveAt ⟨f, s⟩ i ≤ capHigh)
    -- The smaller of the balance and `capHigh` must be at most `ceil`.
    (funded : min (actualBalanceAt ⟨f, s⟩ i) capHigh ≤ ceil)
    -- The cap must be at most `capHigh`.
    (cap : ∀ v, t.validators.data[i]? = some v →
      (maxEffectiveBalanceAtFork preset f v).toNat ≤ capHigh) :
    -- The new value is at most `ceil` plus the downward band.
    effectiveAt ⟨f, t⟩ i ≤ ceil + preset.downwardBand ∧
    -- It is also at most the old one, or the balance rounded down to an increment, at most the cap.
    effectiveAt ⟨f, t⟩ i ≤ max (effectiveAt ⟨f, s⟩ i)
      (min (ceil - ceil % preset.EFFECTIVE_BALANCE_INCREMENT.toNat) capHigh) := by
  obtain ⟨v, balance, new, found, owned, read, updated⟩ := effective_update_at ok inside
  have capped := cap _ read
  change (maxEffectiveBalanceAtFork preset f v).toNat ≤ capHigh at capped
  simp only [actualBalanceAt, owned, Option.map_some, Option.getD_some] at funded
  simp only [effectiveAt, found, Option.map_some, Option.getD_some] at old
  simp only [effectiveAt, read, found, Option.map_some, Option.getD_some]
  have add := updatedEffectiveBalance_le_add updated
  refine ⟨?_, ?_⟩
  · by_cases small : balance.toNat ≤ capHigh
    · omega
    · have newHigh : new.toNat ≤ capHigh := by
        rcases updatedEffectiveBalance_cases updated with rfl | rfl
        · exact old
        · rw [UInt64.toNat_min, toNat_rounded]
          exact Nat.le_trans (Nat.min_le_right _ _) capped
      omega
  · rcases updatedEffectiveBalance_cases updated with rfl | rfl
    · exact Nat.le_max_left _ _
    · refine Nat.le_trans ?_ (Nat.le_max_right _ _)
      rw [UInt64.toNat_min, toNat_rounded]
      by_cases small : balance.toNat ≤ capHigh
      · have funded' : balance.toNat ≤ ceil := by omega
        exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (rounded_mono _ funded'),
          Nat.le_trans (Nat.min_le_right _ _) capped⟩
      · have ceilHigh : capHigh ≤ ceil := by omega
        have r := rounded_mono preset.EFFECTIVE_BALANCE_INCREMENT.toNat ceilHigh
        rw [alignedHigh, Nat.sub_zero] at r
        exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.le_trans (Nat.min_le_right _ _) capped) r,
          Nat.le_trans (Nat.min_le_right _ _) capped⟩

/-- One slot step keeps an upper bound on the effective balance, given the balance and cap after. -/
private theorem effective_ceiling_slot {f : Fork} {s t : BeaconState preset f}
    -- One slot step takes `s` to `t`, and `i` is the key.
    (ok : advanceSlot config checks s = .ok t) (i ceil capHigh : ℕ)
    -- The key is in the registry of `s`.
    (inside : i < s.validators.data.size)
    -- The cap bound is a whole number of increments.
    (alignedHigh : capHigh % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    -- The old effective balance is at most `capHigh`.
    (old : effectiveAt ⟨f, s⟩ i ≤ capHigh)
    -- The smaller of the balance in `t` and `capHigh` is at most `ceil`.
    (funded : min (actualBalanceAt ⟨f, t⟩ i) capHigh ≤ ceil)
    -- The cap of the key in `t` is at most `capHigh`.
    (cap : ∀ v, t.validators.data[i]? = some v →
      (maxEffectiveBalanceAtFork preset f v).toNat ≤ capHigh) :
    -- The new value is at most the old one or `ceil` rounded down and capped at `capHigh`.
    effectiveAt ⟨f, t⟩ i ≤ max (effectiveAt ⟨f, s⟩ i)
      (min (ceil - ceil % preset.EFFECTIVE_BALANCE_INCREMENT.toNat) capHigh) ∧
    -- In one case, the step keeps the effective balance and the epoch.
    ((effectiveAt ⟨f, t⟩ i = effectiveAt ⟨f, s⟩ i ∧
        (getCurrentEpoch t).toNat = (getCurrentEpoch s).toNat) ∨
      -- In the other, it moves to a later epoch, and the value is at most `ceil` plus the band.
      (effectiveAt ⟨f, t⟩ i ≤ ceil + preset.downwardBand ∧
        (getCurrentEpoch s).toNat < (getCurrentEpoch t).toNat)) := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
  obtain ⟨boundary, epoch⟩ | ⟨inner, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · rw [cachedEq] at epoch
    obtain ⟨before, after, kept, updated, validators, balances⟩ := balanceDrift_epoch epoch
    have insideTail : i < run.epoched.validators.data.size := by
      have := (registryLifecycle_advanceSlot ok).size_le
      simpa using Nat.lt_of_lt_of_le inside this
    have insideBefore : i < before.validators.data.size := by
      rw [← (sameSizes_processEffectiveBalanceUpdates updated).1]
      rw [validators] at insideTail
      exact insideTail
    have bound := effective_ceiling_update updated i ceil capHigh insideBefore alignedHigh
      (by rw [kept i inside]; exact old)
      (by simpa only [actualBalanceAt, balances] using funded)
      (fun v read => cap v (by rw [validators]; exact read))
    have e := nextSlot_epoch_of_boundary run.next_toNat boundary
    refine ⟨?_, .inr ⟨?_, ?_⟩⟩
    · have := bound.2
      rw [kept i inside] at this
      simpa only [effectiveAt, validators] using this
    · simpa only [effectiveAt, validators] using bound.1
    · simp only
      omega
  · rw [AdvanceSlotRun.result, same, cachedEq]
    refine ⟨?_, .inl ⟨rfl, ?_⟩⟩
    · exact Nat.le_max_left _ _
    · simp only
      rw [nextSlot_epoch_of_inside run.next_toNat inner]

section Rewards

/-! ### One key's reward in an epoch pass -/

/-- The epoch-pass reward credits to the key in one step.

A slot step's events are those of its epoch pass and its upgrades.

So its `.rewards` events are the epoch's rewards.

A block step has none counted: its proposer credits are charged elsewhere. -/
def epochRewards (v : ℕ) {x y : ForkedBeaconState preset}
    (step : Step config checks x y) : ℕ :=
  match step with
  | .slot ok =>
    ((((Step.slot (config := config) (checks := checks) ok).balanceEvents.toOption.getD []).filter
      (·.source = .rewards)).map (PinDrift.Internal.keyCredit v)).sum
  | .block .. => 0

/-- A flag pays a key at most its base reward times the flag's weight, over the active stake. -/
private theorem flagReward_le {f : Fork}
    -- The fork is Altair or later.
    (altair : .altair ≤ f) {state : BeaconState preset f}
    -- Each position of the registry fits a 64-bit index.
    (indexable : state.RegistryIndexable) {flag : Fin PARTICIPATION_FLAG_WEIGHTS.length}
    {rewards penalties : Array Gwei}
    -- The deltas of the flag are `rewards` and `penalties`.
    (computed : getFlagIndexDeltas state altair flag = .ok { rewards, penalties })
    -- The total active balance is `total`.
    {total : Gwei} (active : getTotalActiveBalance state = .ok total) (P v : ℕ)
    -- The key `v` is in the registry.
    (inside : v < state.validators.data.size)
    -- The key is not active in the previous epoch, so it earns nothing and needs no rate.
    (rate : v.toUInt64 ∉ getActiveValidatorIndices state (getPreviousEpoch state) ∨
      -- Or the rate read in the previous epoch is at most `P` times the active increments.
      ∀ perIncrement : Gwei, getBaseRewardPerIncrement preset total = .ok perIncrement →
        perIncrement.toNat *
            ((∑ i ∈ (getActiveValidatorIndices state (getPreviousEpoch state)).toFinset,
              balanceAt state i.toNat) / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ≤
          P * (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) :
    -- The reward, times the total increments and the weight denominator, is at most this bound.
    (rewards.getD v 0).toNat *
        (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * WEIGHT_DENOMINATOR.toNat) ≤
      -- The bound is the key's increments, times the flag's weight, times `P` per total increment.
      balanceAt state v / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        PARTICIPATION_FLAG_WEIGHTS[flag].toNat *
        (P * (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) ∧
    -- A total below one increment gives a reward of 0.
    (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 →
      (rewards.getD v 0).toNat = 0) ∧
    -- A key that is not active in the previous epoch also gets a reward of 0 outright.
    (v.toUInt64 ∉ getActiveValidatorIndices state (getPreviousEpoch state) →
      (rewards.getD v 0).toNat = 0) := by
  -- The increments that set the flag in the previous epoch are at most those active then.
  obtain ⟨participating, participatingBalance, total', flaggedOk, weighed, totalOk, perKey⟩ :=
    getFlagIndexDeltas_getD indexable computed
  obtain rfl : total = total' := Except.ok.inj (active.symm.trans totalOk)
  obtain ⟨eligible, -, notEligible, eligibleCase⟩ := perKey v inside
  have zero (h : (rewards.getD v 0).toNat = 0) :
      (rewards.getD v 0).toNat *
        (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * WEIGHT_DENOMINATOR.toNat) ≤
      balanceAt state v / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        PARTICIPATION_FLAG_WEIGHTS[flag].toNat *
        (P * (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) ∧
      (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 →
        (rewards.getD v 0).toNat = 0) ∧
      (v.toUInt64 ∉ getActiveValidatorIndices state (getPreviousEpoch state) →
        (rewards.getD v 0).toNat = 0) :=
    ⟨by rw [h, Nat.zero_mul]; exact Nat.zero_le _, fun _ => h, fun _ => h⟩
  by_cases isEligible : eligible = true
  swap
  · exact zero (by simp [(notEligible (by simpa using isEligible)).1])
  obtain ⟨base, baseOk, member⟩ := eligibleCase isEligible
  by_cases present : v.toUInt64 ∈ participating
  swap
  · exact zero (by simp [(member.2 present).1])
  have rate := rate.resolve_left fun idle =>
    idle (mem_getUnslashedParticipatingIndices flaggedOk _ present).1
  obtain ⟨leak, leakOk, formula, -⟩ := member.1 present
  cases leak
  swap
  · simp only [↓reduceIte] at formula
    exact zero formula
  simp only [Bool.false_eq_true, ↓reduceIte] at formula
  have index : v.toUInt64.toNat = v := toNat_toUInt64_of_indexable indexable inside
  obtain ⟨per, perOk⟩ : ∃ per, getBaseRewardPerIncrement preset total = .ok per := by
    simp only [getBaseReward, altair, ↓reduceIte, bind_ok_iff] at baseOk
    obtain ⟨_, -, per, perOk, -⟩ := baseOk
    exact ⟨per, perOk⟩
  obtain ⟨validator, found, baseEq⟩ := getBaseReward_eq_mul_of_altair altair perOk baseOk
  rw [index] at found
  have stakeV : balanceAt state v = validator.effectiveBalance.toNat := by
    simp [balanceAt, found]
  have increments : (rewards.getD v 0).toNat *
      (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * WEIGHT_DENOMINATOR.toNat) ≤
      base.toNat * PARTICIPATION_FLAG_WEIGHTS[flag].toNat *
        (participatingBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) := by
    rw [formula]
    exact Nat.div_mul_le_self _ _
  refine ⟨?_, fun none => by rw [formula, none, Nat.zero_mul, Nat.div_zero],
    fun idle => absurd (mem_getUnslashedParticipatingIndices flaggedOk _ present).1 idle⟩
  -- A key with less than one increment has no base reward.
  by_cases small : balanceAt state v / preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0
  · have noBase : base.toNat = 0 := by rw [baseEq, ← stakeV, small, Nat.zero_mul]
    rw [noBase, Nat.zero_mul, Nat.zero_mul] at increments
    rw [small, Nat.zero_mul, Nat.zero_mul]
    exact increments
  -- The key sets the flag and is active in the previous epoch, so both stakes hold its balance.
  have stakeParticipating : balanceAt state v ≤
      ∑ i ∈ participating.toFinset, balanceAt state i.toNat := by
    have := Finset.single_le_sum (f := fun i : ValidatorIndex => balanceAt state i.toNat)
      (fun _ _ => Nat.zero_le _) (List.mem_toFinset.mpr present)
    simpa only [index] using this
  have subset : ∑ i ∈ participating.toFinset, balanceAt state i.toNat ≤
      ∑ i ∈ (getActiveValidatorIndices state (getPreviousEpoch state)).toFinset,
        balanceAt state i.toNat :=
    Finset.sum_le_sum_of_subset fun i member =>
      List.mem_toFinset.mpr (mem_getUnslashedParticipatingIndices flaggedOk i
        (List.mem_toFinset.mp member)).1
  obtain ⟨-, -, balanceEq⟩ := getTotalBalance_ok_iff_stake.mp weighed
  have positive : 0 < balanceAt state v / preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.pos_of_ne_zero small
  have incPos : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
    refine Nat.pos_of_ne_zero fun zero => ?_
    rw [zero, Nat.div_zero] at positive
    exact Nat.lt_irrefl _ positive
  have one : 1 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ balanceAt state v :=
    (Nat.le_div_iff_mul_le incPos).mp positive
  rw [Nat.one_mul] at one
  have participatingLe : participatingBalance.toNat ≤
      ∑ i ∈ (getActiveValidatorIndices state (getPreviousEpoch state)).toFinset,
        balanceAt state i.toNat := by
    rw [balanceEq]
    exact max_le (Nat.le_trans (Nat.le_trans one stakeParticipating) subset) subset
  have share : participatingBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
      (∑ i ∈ (getActiveValidatorIndices state (getPreviousEpoch state)).toFinset,
        balanceAt state i.toNat) / preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.div_le_div_right participatingLe
  have bound := rate per perOk
  calc (rewards.getD v 0).toNat *
        (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * WEIGHT_DENOMINATOR.toNat)
      ≤ base.toNat * PARTICIPATION_FLAG_WEIGHTS[flag].toNat *
        (participatingBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) := increments
    _ ≤ base.toNat * PARTICIPATION_FLAG_WEIGHTS[flag].toNat *
        ((∑ i ∈ (getActiveValidatorIndices state (getPreviousEpoch state)).toFinset,
          balanceAt state i.toNat) / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) :=
        Nat.mul_le_mul_left _ share
    _ = balanceAt state v / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        PARTICIPATION_FLAG_WEIGHTS[flag].toNat *
        (per.toNat * ((∑ i ∈ (getActiveValidatorIndices state (getPreviousEpoch state)).toFinset,
          balanceAt state i.toNat) / preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) := by
        rw [baseEq, stakeV]
        ring
    _ ≤ balanceAt state v / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        PARTICIPATION_FLAG_WEIGHTS[flag].toNat *
        (P * (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) :=
        Nat.mul_le_mul_left _ bound

/-- The three flags pay a key, in a rewards replay of a state, at most its stake times `P`.

The source, target and head weights, 14, 26 and 14 of 64, sum to 54.

The Altair beacon chain specification sets them, §Constants, Incentivization weights. -/
private theorem replayRewards_credit_le {f : Fork}
    -- The fork is Altair or later.
    (altair : .altair ≤ f)
    -- Each position of the registry of `pass` fits a 64-bit index.
    {pass : BeaconState preset f} (indexable : pass.RegistryIndexable)
    {rewarded : BalanceReplay preset f}
    -- The rewards replay of `pass` gives `rewarded`.
    (replayed : replayRewards (config := config) (pass, []) = .ok rewarded) (P v : ℕ)
    -- The key `v` is in the registry.
    (inside : v < pass.validators.data.size)
    -- The key is not active in the previous epoch, so it earns nothing and needs no rate.
    (rate : v.toUInt64 ∉ getActiveValidatorIndices pass (getPreviousEpoch pass) ∨
      -- Or the rate read in the previous epoch is at most `P` times the active increments.
      ∀ total perIncrement : Gwei, getTotalActiveBalance pass = .ok total →
        getBaseRewardPerIncrement preset total = .ok perIncrement →
        perIncrement.toNat *
            ((∑ i ∈ (getActiveValidatorIndices pass (getPreviousEpoch pass)).toFinset,
              balanceAt pass i.toNat) / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ≤
          P * (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) :
    -- The key's reward credits in the replay are 0.
    (rewarded.2.map (DirectSafety.Apriori.Internal.rewardCredit v)).sum = 0 ∨
      -- Or some total `total` makes the three facts below hold.
      ∃ total : Gwei,
        -- The credit, scaled by `64` and by the active increments, is at most the bound below.
        (rewarded.2.map (DirectSafety.Apriori.Internal.rewardCredit v)).sum *
            (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * 64) ≤
          -- The bound is the key's increments times `54`, `P` and the active increments.
          balanceAt pass v / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * 54 *
            (P * (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) ∧
        -- A state with no active increment pays nothing.
        (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 →
          (rewarded.2.map (DirectSafety.Apriori.Internal.rewardCredit v)).sum = 0) ∧
        -- A key that is not active in the previous epoch is paid nothing.
        (v.toUInt64 ∉ getActiveValidatorIndices pass (getPreviousEpoch pass) →
          (rewarded.2.map (DirectSafety.Apriori.Internal.rewardCredit v)).sum = 0) := by
  by_cases genesis : getCurrentEpoch pass = GENESIS_EPOCH
  · simp only [replayRewards, genesis, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at replayed
    subst replayed
    exact .inl rfl
  obtain ⟨source, target, head, inactivity, first, second, third, sourceOk, targetOk, headOk,
    inactivityOk, firstOk, secondOk, thirdOk, last⟩ :=
    DirectSafety.Apriori.Internal.replayRewards_passes altair genesis replayed
  obtain ⟨-, -, total, -, -, active, -⟩ := getFlagIndexDeltas_getD indexable sourceOk
  have wd : WEIGHT_DENOMINATOR.toNat = 64 := by decide
  have flagBound (flag : Fin PARTICIPATION_FLAG_WEIGHTS.length) {deltas : RewardsAndPenalties}
      (computed : getFlagIndexDeltas pass altair flag = .ok deltas) :=
    flagReward_le altair indexable (flag := flag) (rewards := deltas.rewards)
      (penalties := deltas.penalties)
      computed active P v inside (rate.imp_right fun rate per perOk => rate total per active perOk)
  have one := flagBound ⟨0, by decide⟩ sourceOk
  have two := flagBound ⟨1, by decide⟩ targetOk
  have three := flagBound ⟨2, by decide⟩ headOk
  have flows (deltas : RewardsAndPenalties) {pre post : BalanceReplay preset f}
      (src : BalanceSource) (ok : replayDeltas src deltas pre = .ok post) :=
    (DirectSafety.Apriori.Internal.replayDeltas_flows src deltas ok v).2
  have s1 := flows source .penalties firstOk
  have s2 := flows target .penalties secondOk
  have s3 := flows head .penalties thirdOk
  have s4 := flows inactivity .inactivity last
  have noReward : (inactivity.rewards.getD v 0).toNat = 0 := by
    simp [getInactivityPenaltyDeltas_rewards inactivityOk]
  simp only [List.map_nil, List.sum_nil, Nat.zero_add] at s1
  have weights : PARTICIPATION_FLAG_WEIGHTS[(⟨0, by decide⟩ : Fin 3)].toNat +
      PARTICIPATION_FLAG_WEIGHTS[(⟨1, by decide⟩ : Fin 3)].toNat +
      PARTICIPATION_FLAG_WEIGHTS[(⟨2, by decide⟩ : Fin 3)].toNat = 54 := rfl
  have sum : (rewarded.2.map (DirectSafety.Apriori.Internal.rewardCredit v)).sum ≤
      (source.rewards.getD v 0).toNat + (target.rewards.getD v 0).toNat +
          (head.rewards.getD v 0).toNat := by
    omega
  rw [wd] at one two three
  obtain ⟨b1, z1, i1⟩ := one
  obtain ⟨b2, z2, i2⟩ := two
  obtain ⟨b3, z3, i3⟩ := three
  refine .inr ⟨total, ?_, fun none => ?_, fun idle => ?_⟩
  · have scaled := Nat.mul_le_mul_right
      (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * 64) sum
    simp only [Nat.add_mul] at scaled
    rw [← weights]
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  · have := z1 none
    have := z2 none
    have := z3 none
    omega
  · have := i1 idle
    have := i2 idle
    have := i3 idle
    omega

/-- Quotients of the reward bound: the rewards of a pass are at most a rate for each increment. -/
private theorem reward_sum_le (S A K Ke P : ℕ)
    (bound : S * (A * 64) ≤ K * 54 * (P * A)) (none : A = 0 → S = 0) (small : K ≤ Ke) :
    S ≤ Ke * P * 54 / 64 := by
  by_cases zero : A = 0
  · rw [none zero]
    exact Nat.zero_le _
  have positive : 0 < A := Nat.pos_of_ne_zero zero
  have times : S * 64 * A ≤ K * 54 * P * A := by
    calc S * 64 * A = S * (A * 64) := by ring
      _ ≤ K * 54 * (P * A) := bound
      _ = K * 54 * P * A := by ring
  have cancelled : S * 64 ≤ K * 54 * P := Nat.le_of_mul_le_mul_right times positive
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 64)]
  calc S * 64 ≤ K * 54 * P := cancelled
    _ ≤ Ke * 54 * P := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ small)
    _ = Ke * P * 54 := by ring

/-- The rewards replay credits no key past the registry.

It records an increase or a decrease at an index that the registry holds, and keeps its sizes. -/
private theorem replayRewards_absent {f : Fork} {pass : BeaconState preset f}
    {rewarded : BalanceReplay preset f}
    (replayed : replayRewards (config := config) (pass, []) = .ok rewarded)
    (matched : BalancesMatch pass) {v : ℕ} (outside : pass.validators.data.size ≤ v) :
    (rewarded.2.map (DirectSafety.Apriori.Internal.rewardCredit v)).sum = 0 := by
  have final := replayRewards_induction (config := config)
    (fun pre : BalanceReplay preset f => BalancesMatch pre.1 ∧
      pre.1.validators = pass.validators ∧
        (pre.2.map (DirectSafety.Apriori.Internal.rewardCredit v)).sum = 0)
    (fun {pre post index reward} held ok => by
      obtain ⟨_, _, _, actionOk, events⟩ := recordBalance_single ok
      rw [events]
      have increased := liftAccessor_ok.mp actionOk
      have same := sameSizes_increaseBalance increased
      have registry := increaseBalance_validators increased
      obtain ⟨preMatched, preSame, preSum⟩ := held
      have preSize : pre.1.balances.data.size ≤ v := by
        unfold BalancesMatch at preMatched
        rw [preMatched, preSame]
        exact outside
      refine ⟨balancesMatch_of_sameSizes same preMatched, registry.trans preSame, ?_⟩
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, preSum, DirectSafety.Apriori.Internal.rewardCredit, ↓reduceIte,
        actualBalanceAt, Array.getElem?_eq_none preSize,
        Array.getElem?_eq_none (show post.1.balances.data.size ≤ v by rw [same.2]; exact preSize),
        Option.map_none,
        Option.getD_none, Nat.sub_self, Nat.add_zero])
    (fun {source pre post index penalty} sourceCases held ok => by
      obtain ⟨_, _, _, actionOk, events⟩ := recordBalance_single ok
      rw [events]
      have decreased := liftAccessor_ok.mp actionOk
      have same := sameSizes_decreaseBalance decreased
      have registry := decreaseBalance_validators decreased
      obtain ⟨preMatched, preSame, preSum⟩ := held
      refine ⟨balancesMatch_of_sameSizes same preMatched, registry.trans preSame, ?_⟩
      rcases sourceCases with rfl | rfl <;>
        simp [List.map_append, List.sum_append, preSum,
          DirectSafety.Apriori.Internal.rewardCredit])
    ⟨matched, rfl, rfl⟩ replayed
  exact final.2.2

open DirectSafety.Apriori.Internal in
/-- One key's rewards credit in a step is at most a rate for each epoch that the step ends. -/
theorem epochRewards_le {m n : ForkedBeaconState preset}
    -- The step `step` goes from `m` to `n`.
    (step : Step config checks m n)
    -- The start is at Altair or later.
    (altair : .altair ≤ m.fork)
    -- Each position of the registry at the start fits a 64-bit index.
    (indexable : m.state.RegistryIndexable)
    -- A key past the registry of a state with matched balances gets no reward.
    (v : ℕ) (known : v < m.state.validators.data.size ∨ BalancesMatch m.state) (E P : ℕ)
    -- A key active in the previous epoch has a stake at most `E` at the start.
    (envelope : v.toUInt64 ∉ getActiveValidatorIndices m.state (getPreviousEpoch m.state) ∨
      effectiveAt m v ≤ E)
    -- For a key active in the previous epoch, `P` bounds the rate, scaled by that epoch's share.
    (rate : v.toUInt64 ∉ getActiveValidatorIndices m.state (getPreviousEpoch m.state) ∨
      ∀ total perIncrement : Gwei, getTotalActiveBalance m.state = .ok total →
        getBaseRewardPerIncrement preset total = .ok perIncrement →
        perIncrement.toNat *
            ((∑ i ∈ (getActiveValidatorIndices m.state (getPreviousEpoch m.state)).toFinset,
              effectiveAt m i.toNat) / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ≤
          P * (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) :
    -- The key's rewards credit in the step is at most the epochs that it ends times a rate.
    PinDrift.Internal.epochRewards v step ≤ ((getCurrentEpoch n.state).toNat - (getCurrentEpoch
      m.state).toNat) *
      -- The rate is the increments of `E`, times `P` and the flag weights, over their denominator.
      (E / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * P *
        (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum / WEIGHT_DENOMINATOR.toNat) := by
  -- The step is a slot, and it ends an epoch exactly when it runs the epoch's pass.
  cases step with
  | block engine signed due ok => simp [PinDrift.Internal.epochRewards]
  | slot ok =>
    simp only [PinDrift.Internal.epochRewards]
    cases hev : (Step.slot (config := config) (checks := checks) ok).balanceEvents with
    | error err => simp [Except.toOption]
    | ok events =>
      simp only [Except.toOption, Option.getD_some]
      rw [← Base.sum_map_ite_eq_sum_filter (fun e : BalanceEvent preset => e.source = .rewards)
        (PinDrift.Internal.keyCredit v) events]
      change (events.map (DirectSafety.Apriori.Internal.rewardCredit v)).sum ≤ _
      obtain ⟨advanced, cached, crossings, -, upgrades, cachedOk, crossingOk, kind⟩ :=
        Step.balanceEvents_slot_any_fork ok hev
      have crossed := upgradeBalanceReplay_crossing crossingOk
      have crossingsQuiet : (crossings.map (rewardCredit v)).sum = 0 :=
        List.sum_eq_zero fun x member => by
          obtain ⟨e, mem, rfl⟩ := List.mem_map.mp member
          simp [rewardCredit, crossed e mem]
      rcases kind with ⟨-, eventsEq⟩ |
        ⟨middle, -, updated, recorded, recordOk, -, -, -, -, -, -, -, eventsEq, next, nextEq,
          advSlot, last, -⟩
      · subst eventsEq
        rw [crossingsQuiet]
        exact Nat.zero_le _
      subst eventsEq
      obtain ⟨just, pass, rewarded, later, justified, scored, rewardedOk, recordedEq,
        laterSources, -⟩ := epochReplay_events altair (epochBalanceReplay_trace recordOk)
      simp only at recordedEq
      subst recordedEq
      have laterQuiet : (later.map (rewardCredit v)).sum = 0 :=
        List.sum_eq_zero fun x member => by
          obtain ⟨e, mem, rfl⟩ := List.mem_map.mp member
          rcases laterSources e mem with s | s | s <;> simp [rewardCredit, s]
      simp only [List.map_append, List.sum_append, laterQuiet, crossingsQuiet, Nat.add_zero]
      -- The slot ends one epoch.
      have nSlot : n.state.slot = next := (processUpgrades_slot upgrades).trans advSlot
      have epochs : (getCurrentEpoch n.state).toNat - (getCurrentEpoch m.state).toNat = 1 := by
        have boundary := nextSlot_epoch_of_boundary nextEq last
        rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, nSlot, boundary]
        exact Nat.add_sub_cancel_left _ _
      rw [epochs, Nat.one_mul]
      -- The pass reads the registry and the epoch of the start.
      obtain ⟨-, -, -, validatorsEq, slotEq⟩ :=
        pass_kept_of_effective (config := config) (checks := checks)
          (inner := (Run.nil : Run config checks m m)) (EffectiveKept.refl m.state) rfl
          cachedOk justified scored
      -- A key past the registry gets no reward, as the replay keeps the sizes of the balances.
      by_cases inside : v < m.state.validators.data.size
      swap
      · have matched := known.resolve_left inside
        have passBalances : pass.balances = m.state.balances := by
          have first := justified.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
          have second := scored.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
          obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
          exact second.2.1.trans first.2.1
        rw [replayRewards_absent rewardedOk (by
          unfold BalancesMatch at matched ⊢
          rw [passBalances, validatorsEq]
          exact matched) (by rw [validatorsEq]; omega)]
        exact Nat.zero_le _
      have passIndexable : pass.RegistryIndexable := by
        show pass.validators.data.size ≤ 2 ^ 64
        rw [validatorsEq]
        exact indexable
      have insidePass : v < pass.validators.data.size := by
        rw [validatorsEq]
        exact inside
      have balanceAtEq (i : ℕ) : balanceAt pass i = effectiveAt m i := by
        simp [balanceAt, effectiveAt, validatorsEq]
      have totalEq : getTotalActiveBalance pass = getTotalActiveBalance m.state := by
        simp only [getTotalActiveBalance, getActiveValidatorIndicesChecked, getCurrentEpoch,
          slotEq, validatorsEq, getTotalBalance]
        rfl
      have prevEpoch : getPreviousEpoch pass = getPreviousEpoch m.state := by
        simp only [getPreviousEpoch, getCurrentEpoch, slotEq]
      have prevEq : getActiveValidatorIndices pass (getPreviousEpoch pass) =
          getActiveValidatorIndices m.state (getPreviousEpoch m.state) := by
        rw [prevEpoch]
        simp only [getActiveValidatorIndices, validatorsEq]
      have ratePass : v.toUInt64 ∉ getActiveValidatorIndices pass (getPreviousEpoch pass) ∨
          ∀ total perIncrement : Gwei, getTotalActiveBalance pass = .ok total →
            getBaseRewardPerIncrement preset total = .ok perIncrement →
            perIncrement.toNat *
                ((∑ i ∈ (getActiveValidatorIndices pass (getPreviousEpoch pass)).toFinset,
                  balanceAt pass i.toNat) / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ≤
              P * (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) := by
        rw [prevEq]
        refine rate.imp_right fun rate total perIncrement totalOk perOk => ?_
        have sums : (∑ i ∈ (getActiveValidatorIndices m.state (getPreviousEpoch m.state)).toFinset,
            balanceAt pass i.toNat) =
            ∑ i ∈ (getActiveValidatorIndices m.state (getPreviousEpoch m.state)).toFinset,
              effectiveAt m i.toNat :=
          Finset.sum_congr rfl fun i _ => balanceAtEq i.toNat
        rw [sums]
        exact rate total perIncrement (totalEq.symm.trans totalOk) perOk
      have bound := replayRewards_credit_le altair passIndexable rewardedOk P v insidePass ratePass
      have flagSum : (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum = 54 := rfl
      have wd : WEIGHT_DENOMINATOR.toNat = 64 := by decide
      rw [flagSum, wd]
      rcases bound with zero | ⟨total, scaled, none, idle⟩
      · rw [zero]
        exact Nat.zero_le _
      rcases envelope with inactive | envelope
      · rw [idle (by rw [prevEq]; exact inactive)]
        exact Nat.zero_le _
      · exact reward_sum_le _ _ _ _ P scaled none (Nat.div_le_div_right (by
          rw [balanceAtEq]
          exact envelope))

/-- A step raises the balance of a key by at most the credits of its events. -/
theorem step_balance_le_events {m n : ForkedBeaconState preset}
    (step : Step config checks m n) (i : ℕ)
    {events : List (BalanceEvent preset)} (ok : step.balanceEvents = .ok events) :
    actualBalanceAt n i ≤ actualBalanceAt m i + (events.map (PinDrift.Internal.keyCredit i)).sum :=
      by
  have run := DirectSafety.Apriori.Internal.single_balanceEvents step ok
  have cover := coverage_run (Run.nil.snoc step) (getCurrentEpoch n.state).toNat
    (Nat.le_succ _) run false i
  have ends := Run.balancePath_ends (Run.nil.snoc step)
  have rise := balance_le_pathCredits i _ m n ends.1 ends.2
  simp only [coveragePath, Bool.false_eq_true, ↓reduceIte, coverageDelta] at cover
  exact le_trans rise (Nat.add_le_add_left cover _)

/-- A step raises the balance of a key by at most its epoch rewards and its other credits.

A block step counts the rise of the key's balance across the whole step.

A slot step counts the credits of its events from the sources other than the epoch rewards. -/
theorem step_balance_le {m n : ForkedBeaconState preset} (step : Step config checks m n)
    (i : ℕ) :
    actualBalanceAt n i ≤ actualBalanceAt m i + PinDrift.Internal.epochRewards i step +
      PinDrift.Internal.stepNet i step + PinDrift.Internal.stepCredit (fun _ => false) (fun s =>
        decide (s ≠ .rewards)) i step := by
  cases step with
  | block engine signed due okb =>
    simp only [PinDrift.Internal.epochRewards, PinDrift.Internal.stepNet]
    omega
  | slot oks =>
    obtain ⟨events, ok⟩ := (Step.slot oks : Step config checks m n).balanceEvents_ok_any_fork
    have base := PinDrift.Internal.step_balance_le_events (Step.slot oks : Step config checks m n)
      i ok
    simp only [PinDrift.Internal.epochRewards, PinDrift.Internal.stepNet,
      PinDrift.Internal.stepCredit, ok, Except.toOption, Option.getD_some] at base ⊢
    have split := List.sum_map_filter_add_sum_map_filter_not
      (fun e : BalanceEvent preset => e.source = .rewards) (PinDrift.Internal.keyCredit i) events
    simp only [ne_eq] at split ⊢
    omega

/-- The bound on a key's balance below a cap along a run.

It is the start, the epoch rewards and the other credits. -/
def creditBound {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (i high E P capHigh : ℕ) : ℕ :=
  -- The start and the balance count only up to the cap.
  min (actualBalanceAt x i) capHigh +
    -- The epoch rewards are those of the epochs that the run ends.
    --
    -- They are read at the rate given by `E` and `P`.
    ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) *
      (E / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * P *
        (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum / WEIGHT_DENOMINATOR.toNat) +
    -- The other credits are the net rises of its block steps and the credits of its slot steps.
    --
    -- The slot-step credits leave out the epoch rewards.
    PinDrift.Internal.netScan i high tail +
      (PinDrift.Internal.creditScan (fun _ => false) (fun s => decide (s ≠ .rewards)) i high tail)

end Rewards

/-- The state inside a slot step has the registry and the balances of the state after its upgrades.

The upgrades from Electra keep both, and so do upgrades that leave the fork as it is. -/
private theorem mid_data {s n : ForkedBeaconState preset}
    (fits : .pectra ≤ s.fork ∨ n.fork ≤ s.fork) (beforePq : n.fork < .pq)
    (upgrades : processUpgrades config checks s = .ok n) :
    n.state.validators.data = s.state.validators.data ∧
      n.state.balances.data = s.state.balances.data := by
  rcases fits with electra | stays
  · have target : .pectra ≤ n.fork := Nat.le_trans electra (processUpgrades_fork_le upgrades)
    obtain ⟨validators, balances, -⟩ :=
      processUpgrades_retained_data electra (.inl beforePq) upgrades target
    exact ⟨validators, balances⟩
  · rw [processUpgrades_eq_of_fork_le upgrades stays]
    exact ⟨rfl, rfl⟩

/-- Before Gloas each position of the registry fits a 64-bit index. -/
theorem indexable_of_early {x : ForkedBeaconState preset} (early : x.fork < .glamsterdam) :
    x.state.RegistryIndexable :=
  BeaconState.RegistryWithinLimit.indexable (x.state.validators.size_le early)

/-- A balance ceiling, an envelope or a floor on a key's balance bounds its effective balance. -/
theorem Run.effective_floor_pair {x y : ForkedBeaconState preset}
    -- A run `tail` leads from `x` to `y`.
    (tail : Run config checks x y)
    -- Each position of the registry at the end fits a 64-bit index.
    (indexable : y.state.RegistryIndexable)
    -- The run ends before PQ.
    (beforePq : y.fork < .pq)
    -- The run starts at or after Electra, or it stays in one fork from Altair.
    (fits : .pectra ≤ x.fork ∨ (.altair ≤ x.fork ∧ y.fork ≤ x.fork))
    -- The key `i` is in the registry at the start.
    (i : ℕ) (inside : i < x.state.validators.data.size)
    (floor capLow capHigh high E P : ℕ) :
    -- First, suppose the key's balance stays at least `floor` at every state of the run.
    ((∀ z ∈ tail.balancePath, floor ≤ actualBalanceAt z i) →
      -- Suppose also that its cap stays at least `capLow`.
      (∀ z ∈ tail.balancePath, capLow ≤ PinTerms.capAt z i) →
      -- Then its effective balance at the end is at least the least of three values.
      min (effectiveAt x i)
        -- They are its starting effective balance, `capLow`, and `floor` down to a whole increment.
        (min capLow (floor - floor % preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) ≤
          effectiveAt y i) ∧
    -- Second, suppose the effective balance at the start is a whole number of increments.
    (effectiveAt x i % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 →
      -- Suppose a step that could lower it leaves a balance of at least that effective balance.
      (∀ {m n : ForkedBeaconState preset} (before : Run config checks x m)
          (step : Step config checks m n) (after : Run config checks n y),
        (before.snoc step).append after = tail →
        -- A step could lower it when the balance after it plus the downward band is below it.
        actualBalanceAt n i + preset.downwardBand < effectiveAt m i →
        effectiveAt x i ≤ actualBalanceAt n i) →
      -- Suppose also that its cap stays at least its effective balance at the start.
      (∀ z ∈ tail.balancePath, effectiveAt x i ≤ PinTerms.capAt z i) →
      -- Then the effective balance at the end is at least that at the start.
      effectiveAt x i ≤ effectiveAt y i) ∧
    -- Third, for a ceiling `ceil`, suppose the bound `capHigh` is a whole number of increments.
    (∀ ceil : ℕ, capHigh % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 →
      -- Suppose the effective balance at the start is at most `capHigh`.
      effectiveAt x i ≤ capHigh →
      -- Suppose the smaller of the balance and `capHigh` stays at most `ceil`.
      (∀ z ∈ tail.balancePath, min (actualBalanceAt z i) capHigh ≤ ceil) →
      -- Suppose also that the cap stays at most `capHigh`.
      (∀ z ∈ tail.balancePath, PinTerms.capAt z i ≤ capHigh) →
      -- Then the effective balance at the end is at most the greater of two values.
      effectiveAt y i ≤ max (effectiveAt x i)
        -- They are its effective balance at the start, and `ceil` rounded down, at most `capHigh`.
        (min (ceil - ceil % preset.EFFECTIVE_BALANCE_INCREMENT.toNat) capHigh) ∧
      -- If the run crosses an epoch boundary, it is at most `ceil` plus the downward band.
      ((getCurrentEpoch x.state).toNat < (getCurrentEpoch y.state).toNat →
        effectiveAt y i ≤ ceil + preset.downwardBand)) ∧
    -- Fourth, suppose again that `capHigh` is a whole number of increments.
    (capHigh % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 →
      -- Suppose the effective balance at the start is at most `capHigh`.
      effectiveAt x i ≤ capHigh →
      -- Suppose the cap stays at most `capHigh`, as in the third.
      (∀ z ∈ tail.balancePath, PinTerms.capAt z i ≤ capHigh) →
      -- At each step's start, the key is inactive in the previous epoch or the rate is at most `P`.
      (∀ {z w} (st : Step config checks z w), tail.Contains st →
        i.toUInt64 ∉ getActiveValidatorIndices z.state (getPreviousEpoch z.state) ∨
        ∀ total perIncrement : Gwei,
          getTotalActiveBalance z.state = .ok total →
          getBaseRewardPerIncrement preset total = .ok perIncrement →
          perIncrement.toNat * ((∑ j ∈ (getActiveValidatorIndices z.state
            (getPreviousEpoch z.state)).toFinset, effectiveAt z j.toNat) /
              preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ≤
            P * (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) →
      -- Suppose also that the run ends by the epoch `high + 1`.
      (getCurrentEpoch y.state).toNat ≤ high + 1 →
      -- Suppose also that `E` is at least the largest effective balance the bound below allows.
      max (effectiveAt x i) (min capHigh (PinDrift.Internal.creditBound tail i high E P capHigh -
        PinDrift.Internal.creditBound tail i high E P capHigh %
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) ≤ E →
      -- Then at every state the balance, capped at `capHigh`, is at most the bound below.
      ∀ z ∈ tail.balancePath, min (actualBalanceAt z i) capHigh ≤
        -- The bound is the start, the rewards at the rate of `E`, and the key's other credits.
        PinDrift.Internal.creditBound tail i high E P capHigh) := by
  -- An update acts only at an epoch's first slot; a rise ends above the old value, within the cap.
  induction tail with
  | nil => exact ⟨fun _ _ => Nat.min_le_left _ _, fun _ _ _ => Nat.le_refl _,
      fun _ _ _ _ _ => ⟨Nat.le_max_left _ _, fun h => absurd h (Nat.lt_irrefl _)⟩,
      fun _ _ _ _ _ _ z hz => by
        rw [Run.balancePath, List.mem_singleton] at hz
        subst hz
        simp [PinDrift.Internal.creditBound, PinDrift.Internal.netScan_nil,
          PinDrift.Internal.creditScan_nil]⟩
  -- A downward update rounds the balance down, to at least the start's whole-increment value.
  | @snoc middle last pre step ih =>
    have middleIndexable : middle.state.RegistryIndexable :=
      (registryGrows_of_chainSteps (.single step.chainStep)).trans indexable
    have middleBeforePq : middle.fork < .pq := Nat.lt_of_le_of_lt step.chainStep.fork_le beforePq
    have middleFits : .pectra ≤ x.fork ∨ (.altair ≤ x.fork ∧ middle.fork ≤ x.fork) :=
      fits.imp_right fun ⟨altair, stays⟩ => ⟨altair, Nat.le_trans step.chainStep.fork_le stays⟩
    obtain ⟨ihFloor, ihEnvelope, ihCeiling, ihCredit⟩ :=
      ih middleIndexable middleBeforePq middleFits
    have room : i < middle.state.validators.data.size :=
      Nat.lt_of_lt_of_le inside pre.validators_size_le
    have atMiddle : middle ∈ pre.balancePath :=
      List.mem_of_mem_getLast? (Run.balancePath_ends pre).2
    have altair : .altair ≤ middle.fork := by
      refine Nat.le_trans ?_ (fork_le_of_chainSteps pre.chainSteps)
      rcases fits with electra | ⟨altair, -⟩
      · exact Nat.le_trans (by decide) electra
      · exact altair
    have key : capHigh % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 → effectiveAt x i ≤ capHigh →
        (∀ z ∈ (pre.snoc step).balancePath, PinTerms.capAt z i ≤ capHigh) →
        (∀ {z w} (st : Step config checks z w), (pre.snoc step).Contains st →
          i.toUInt64 ∉ getActiveValidatorIndices z.state (getPreviousEpoch z.state) ∨
          ∀ total perIncrement : Gwei,
            getTotalActiveBalance z.state = .ok total →
            getBaseRewardPerIncrement preset total = .ok perIncrement →
            perIncrement.toNat * ((∑ j ∈ (getActiveValidatorIndices z.state
              (getPreviousEpoch z.state)).toFinset, effectiveAt z j.toNat) /
                preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ≤
              P * (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) →
        (getCurrentEpoch last.state).toNat ≤ high + 1 →
        max (effectiveAt x i) (min capHigh (PinDrift.Internal.creditBound (pre.snoc step) i high E P
          capHigh -
          PinDrift.Internal.creditBound (pre.snoc step) i high E P capHigh %
            preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) ≤ E →
        (∀ z ∈ step.balancePath, actualBalanceAt z i = actualBalanceAt middle i ∨
          actualBalanceAt z i = actualBalanceAt last i) →
        ∀ z ∈ (pre.snoc step).balancePath,
          min (actualBalanceAt z i) capHigh ≤ PinDrift.Internal.creditBound (pre.snoc step) i high E
            P capHigh := by
      intro alignedHigh startCap capC rate endEp closed pathCases z hz
      have xm : (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch middle.state).toNat :=
        UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
      have ml : (getCurrentEpoch middle.state).toNat ≤ (getCurrentEpoch last.state).toNat :=
        UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
      have within : (getCurrentEpoch middle.state).toNat ≤ high + 1 := by omega
      have scan := PinDrift.Internal.creditScan_snoc (fun _ => false) (fun s => decide (s ≠
        .rewards))
        i high pre step
      have net := PinDrift.Internal.netScan_snoc i high pre step
      simp only [within, ↓reduceIte] at scan net
      have tailEq : PinDrift.Internal.creditBound (pre.snoc step) i high E P capHigh =
          PinDrift.Internal.creditBound pre i high E P capHigh +
            ((getCurrentEpoch last.state).toNat - (getCurrentEpoch middle.state).toNat) *
              -- Fourth, suppose again that `capHigh` is a whole number of increments.
              (E / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * P *
                (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum / WEIGHT_DENOMINATOR.toNat) +
            (PinDrift.Internal.stepNet i step +
              PinDrift.Internal.stepCredit (fun _ => false) (fun s => decide (s ≠ .rewards)) i step)
                := by
        unfold PinDrift.Internal.creditBound
        rw [scan, net]
        generalize E / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * P *
          (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum / WEIGHT_DENOMINATOR.toNat = G
        have split : ((getCurrentEpoch last.state).toNat - (getCurrentEpoch x.state).toNat) * G =
            ((getCurrentEpoch middle.state).toNat - (getCurrentEpoch x.state).toNat) * G +
              ((getCurrentEpoch last.state).toNat - (getCurrentEpoch middle.state).toNat) * G := by
          rw [← Nat.add_mul]
          congr 1
          omega
        rw [split]
        omega
      have closedPre : max (effectiveAt x i) (min capHigh (PinDrift.Internal.creditBound pre i high
        E P capHigh -
          PinDrift.Internal.creditBound pre i high E P capHigh %
            preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) ≤ E :=
        le_trans (max_le_max le_rfl (min_le_min le_rfl (rounded_mono _ (by omega)))) closed
      have ihPre := ihCredit alignedHigh startCap
        (fun p member => capC p (List.mem_append_left _ member))
        (fun st mem => rate st (.earlier mem step)) within closedPre
      rcases List.mem_append.mp hz with old | stepMember
      · exact (ihPre z old).trans (by omega)
      · rcases pathCases z stepMember with e | e <;> rw [e]
        · exact (ihPre _ atMiddle).trans (by omega)
        · have ceilings : ∀ p ∈ pre.balancePath,
              min (actualBalanceAt p i) capHigh ≤ PinDrift.Internal.creditBound (pre.snoc step) i
                high E P capHigh :=
            fun p member => (ihPre p member).trans (by omega)
          obtain ⟨c1, -⟩ := ihCeiling (PinDrift.Internal.creditBound (pre.snoc step) i high E
            P capHigh)
            alignedHigh startCap ceilings
            (fun p member => capC p (List.mem_append_left _ member))
          rw [Nat.min_comm] at c1
          have envelope : effectiveAt middle i ≤ E := c1.trans closed
          have rewards := PinDrift.Internal.epochRewards_le step altair middleIndexable i
            (Or.inl room) E P
            (.inr envelope)
            (rate step (.last pre step))
          have stepBound := PinDrift.Internal.step_balance_le step i
          have mid := ihPre _ atMiddle
          rw [tailEq]
          omega
    cases step with
    | @block fork before after engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have kept := effectiveKept_processBlock blockRun.processedOk i room
      have epoch : (getCurrentEpoch blockRun.result).toNat = (getCurrentEpoch before).toNat := by
        simp only [getCurrentEpoch, processBlock_slot blockRun.processedOk]
      refine ⟨fun balanceFloor capFloor => ?_, fun aligned downs capFloor => ?_,
        fun ceil alignedHigh startCap balanceCeil capCeil => ?_,
        fun alignedHigh startCap capC rate endEp closed =>
          key alignedHigh startCap capC rate endEp closed
            (fun z hz => by
              rcases (show z = _ ∨ z = _ from by simpa [Step.balancePath] using hz) with
                rfl | rfl <;> simp)⟩
      · rw [kept]
        exact ihFloor (fun p member => balanceFloor p (List.mem_append_left _ member))
          (fun p member => capFloor p (List.mem_append_left _ member))
      · rw [kept]
        exact ihEnvelope aligned
          (fun r1 st r2 cut => downs r1 st (r2.snoc (Step.block engine signed due ok))
            (congrArg (fun r => Run.snoc r (Step.block engine signed due ok)) cut))
          (fun p member => capFloor p (List.mem_append_left _ member))
      · obtain ⟨c1, c3⟩ := ihCeiling ceil alignedHigh startCap
          (fun p member => balanceCeil p (List.mem_append_left _ member))
          (fun p member => capCeil p (List.mem_append_left _ member))
        simp only at epoch c3 ⊢
        rw [kept, epoch]
        exact ⟨c1, c3⟩
    | slot ok =>
      obtain ⟨next, advanced, upgraded⟩ := bind_ok_iff.mp ok
      have onPath : (⟨middle.fork, next⟩ : ForkedBeaconState preset) ∈
          (Step.slot ok).balancePath := by
        simp [Step.balancePath, advanced, Except.toOption]
      have fitsM : .pectra ≤ middle.fork ∨ last.fork ≤ middle.fork := by
        rcases fits with electra | ⟨-, stays⟩
        · exact .inl (Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps))
        · exact .inr (Nat.le_trans stays (fork_le_of_chainSteps pre.chainSteps))
      obtain ⟨vr, br⟩ := mid_data (s := ⟨middle.fork, next⟩) fitsM beforePq upgraded
      have balance : actualBalanceAt last i = actualBalanceAt ⟨middle.fork, next⟩ i := by
        simp only [actualBalanceAt, br]
      have eff : effectiveAt last i = effectiveAt ⟨middle.fork, next⟩ i := by
        simp only [effectiveAt, vr]
      have ep : getCurrentEpoch last.state = getCurrentEpoch next := by
        simp only [getCurrentEpoch, processUpgrades_slot upgraded]
      refine ⟨fun balanceFloor capFloor => ?_, fun aligned downs capFloor => ?_,
        fun ceil alignedHigh startCap balanceCeil capCeil => ?_,
        fun alignedHigh startCap capC rate endEp closed =>
          key alignedHigh startCap capC rate endEp closed
            (fun z hz => by
              simp only [Step.balancePath, advanced, Except.toOption, List.mem_cons,
                List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl | rfl
              · exact .inl rfl
              · exact .inr balance.symm
              · exact .inr rfl)⟩
      · have funded := balanceFloor _ (List.mem_append_right _ onPath)
        have capped := capFloor _ (List.mem_append_right _ onPath)
        have prior := ihFloor (fun p member => balanceFloor p (List.mem_append_left _ member))
          (fun p member => capFloor p (List.mem_append_left _ member))
        rw [eff]
        refine effective_floor_slot advanced i capLow _ room
          (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)) (fun _ => ?_) prior
          (fun v read => by simpa [PinTerms.capAt, read] using capped)
        exact (Nat.min_le_right _ _).trans ((Nat.min_le_right _ _).trans (rounded_mono _ funded))
      · have capped := capFloor _ (List.mem_append_right _ onPath)
        have prior := ihEnvelope aligned
          (fun r1 st r2 cut => downs r1 st (r2.snoc (Step.slot ok))
            (congrArg (fun r => Run.snoc r (Step.slot ok)) cut))
          (fun p member => capFloor p (List.mem_append_left _ member))
        rw [eff]
        refine effective_floor_slot advanced i (PinTerms.capAt ⟨middle.fork, next⟩ i) _ room capped
          (fun fires => ?_) prior (fun v read => by simp [PinTerms.capAt, read])
        have eta : effectiveAt (⟨middle.fork, middle.state⟩ : ForkedBeaconState preset) i =
            effectiveAt middle i := rfl
        rw [eta] at fires
        have reach : effectiveAt x i ≤ actualBalanceAt ⟨middle.fork, next⟩ i := by
          rcases fires with below | above
          · exact balance ▸ downs pre (Step.slot ok) Run.nil rfl (balance ▸ below)
          · omega
        have lift := rounded_mono preset.EFFECTIVE_BALANCE_INCREMENT.toNat reach
        rw [aligned, Nat.sub_zero] at lift
        exact lift
      · have funded := balanceCeil _ (List.mem_append_right _ onPath)
        have capped := capCeil _ (List.mem_append_right _ onPath)
        obtain ⟨c1, c3⟩ := ihCeiling ceil alignedHigh startCap
          (fun p member => balanceCeil p (List.mem_append_left _ member))
          (fun p member => capCeil p (List.mem_append_left _ member))
        have oldHigh : effectiveAt (⟨middle.fork, middle.state⟩ : ForkedBeaconState preset) i ≤
            capHigh := by
          have eta : effectiveAt (⟨middle.fork, middle.state⟩ : ForkedBeaconState preset) i =
              effectiveAt middle i := rfl
          rw [eta]
          omega
        obtain ⟨d1, d2⟩ := effective_ceiling_slot advanced i ceil capHigh room alignedHigh oldHigh
          funded (fun v read => by simpa [PinTerms.capAt, read] using capped)
        rw [eff, ep]
        have eta : effectiveAt (⟨middle.fork, middle.state⟩ : ForkedBeaconState preset) i =
            effectiveAt middle i := rfl
        rw [eta] at d1 d2
        generalize min (ceil - ceil % preset.EFFECTIVE_BALANCE_INCREMENT.toNat) capHigh = bound
          at c1 d1 ⊢
        rcases d2 with ⟨keep, same⟩ | ⟨rise, later⟩
        · exact ⟨by omega, fun h => keep ▸ c3 (by omega)⟩
        · exact ⟨by omega, fun _ => rise⟩

/-- A balance floor and a cap floor along a run give an effective-balance floor, rounded. -/
theorem Run.effective_floor_rounded {x y : ForkedBeaconState preset}
    -- The run `tail` goes from `x` to `y`.
    (tail : Run config checks x y)
    -- Each position of the registry at the end fits a 64-bit index.
    (indexable : y.state.RegistryIndexable) (beforePq : y.fork < .pq)
    -- The run starts at or after Electra, or it stays in one fork from Altair.
    (fits : .pectra ≤ x.fork ∨ (.altair ≤ x.fork ∧ y.fork ≤ x.fork))
    -- The key `i` is in the registry at the start, and `floor` and `capLow` are the floors.
    (i : ℕ) (inside : i < x.state.validators.data.size) (floor capLow : ℕ)
    -- The key's balance is at least `floor` at every state of the balance path of the run.
    (balanceFloor : ∀ z ∈ tail.balancePath, floor ≤ actualBalanceAt z i)
    -- The key's cap is at least `capLow` at every state of the balance path of the run.
    (capFloor : ∀ z ∈ tail.balancePath, capLow ≤ PinTerms.capAt z i) :
    -- The final effective balance is at least the least of the first, `capLow` and `floor` rounded.
    min (effectiveAt x i) (min capLow (floor - floor % preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) ≤
      effectiveAt y i :=
  (PinDrift.Internal.Run.effective_floor_pair tail indexable beforePq fits i inside floor capLow
    0 0 0 0).1
    balanceFloor
    capFloor

/-- A balance floor and a cap floor along a run give an effective-balance floor. -/
private theorem Run.effective_floor_of_balance_floor {x y : ForkedBeaconState preset}
    -- A run `tail` leads from `x` to `y`.
    (tail : Run config checks x y)
    -- Each position of the registry at the end fits a 64-bit index.
    (indexable : y.state.RegistryIndexable) (beforePq : y.fork < .pq)
    -- The run starts at or after Electra, or it stays in one fork from Altair.
    (fits : .pectra ≤ x.fork ∨ (.altair ≤ x.fork ∧ y.fork ≤ x.fork))
    -- The increment is positive.
    (incPos : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat) (i : ℕ)
    -- The key `i` is in the registry at the start.
    (inside : i < x.state.validators.data.size) (floor capLow : ℕ)
    -- Suppose a key's balance stays at least `floor` at every state of a run.
    (balanceFloor : ∀ z ∈ tail.balancePath, floor ≤ actualBalanceAt z i)
    -- Suppose also that its cap stays at least `capLow`.
    (capFloor : ∀ z ∈ tail.balancePath, capLow ≤ PinTerms.capAt z i) :
    -- They are its starting effective balance, `capLow`, and `floor + 1` less one increment.
    min (effectiveAt x i) (min capLow (floor + 1 - preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) ≤
      -- The effective balance at the end is at least the least of three values.
      effectiveAt y i := by
  -- The floor rounded down to an increment is at least `floor + 1 - inc`.
  have remainder := Nat.mod_lt floor incPos
  refine Nat.le_trans ?_
    (PinDrift.Internal.Run.effective_floor_rounded tail indexable beforePq fits i inside floor
      capLow balanceFloor capFloor)
  omega

/-- A balance ceiling and a cap ceiling along a run give an effective-balance ceiling. -/
theorem Run.effective_ceiling_of_balance_ceiling {x y : ForkedBeaconState preset}
    -- A run `tail` leads from `x` to `y`.
    (tail : Run config checks x y)
    -- Each position of the registry at the end fits a 64-bit index.
    (indexable : y.state.RegistryIndexable) (beforePq : y.fork < .pq)
    -- The run starts at or after Electra, or it stays in one fork from Altair.
    (fits : .pectra ≤ x.fork ∨ (.altair ≤ x.fork ∧ y.fork ≤ x.fork))
    -- The key `i` is in the registry at the start.
    (i : ℕ) (inside : i < x.state.validators.data.size) (ceil capHigh : ℕ)
    -- The bound `capHigh` is a whole number of increments.
    (alignedHigh : capHigh % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    -- The effective balance at the start is at most `capHigh`.
    (startCap : effectiveAt x i ≤ capHigh)
    -- Suppose the smaller of a key's balance and `capHigh` stays at most `ceil` along a run.
    (balanceCeil : ∀ z ∈ tail.balancePath, min (actualBalanceAt z i) capHigh ≤ ceil)
    -- Suppose also that its cap stays at most `capHigh`.
    (capCeil : ∀ z ∈ tail.balancePath, PinTerms.capAt z i ≤ capHigh) :
    -- The effective balance at the end is at most the greater of two values.
    effectiveAt y i ≤ max (effectiveAt x i)
      -- They are its effective balance at the start, and `ceil` rounded down, at most `capHigh`.
      (min (ceil - ceil % preset.EFFECTIVE_BALANCE_INCREMENT.toNat) capHigh) ∧
    -- If the run crosses an epoch boundary, it is at most `ceil` plus the downward band.
    ((getCurrentEpoch x.state).toNat < (getCurrentEpoch y.state).toNat →
      effectiveAt y i ≤ ceil + preset.downwardBand) :=
  (PinDrift.Internal.Run.effective_floor_pair tail indexable beforePq fits i inside 0 0 capHigh
    0 0 0).2.2.1
    ceil
    alignedHigh startCap balanceCeil capCeil

/-! ## The penalty rate of one key in a rewards pass -/

/-- One rewards pass debits a key at a state at a rate of at most the pin reserve's leak rate. -/
theorem passPenaltyRate_le_leak (z : ForkedBeaconState preset) (v : ℕ) (pulledTotal : ℕ)
    (scoreBound : ℕ)
    -- The preset has the facts that the pin needs.
    (facts : PinPresetFacts preset)
    -- R's total `pulledTotal` is less than `2 ^ 64`.
    (pulledFits : pulledTotal < 2 ^ 64)
    -- Effective balances are whole increments.
    (aligned : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ∣ effectiveAt z v)
    -- The state's total is at least two thirds of R's, so its root is at least the quarter's.
    (band : 2 * pulledTotal ≤ 3 * activeBalanceTotal z.state)
    -- The pass's score after its update, the score plus one bias, is at most `scoreBound`.
    (scored : (if altair : .altair ≤ z.fork then
        (((z.state.inactivityScores altair).data[v]?).map (·.toNat)).getD 0 else 0) +
      config.INACTIVITY_SCORE_BIAS.toNat ≤ scoreBound) :
    -- The name `inc` is the effective-balance increment.
    let inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    -- Use a quarter of R's active balance from 18 increments, and a fifth of an increment below.
    let quarter := if 18 * inc ≤ pulledTotal then pulledTotal / 4 else inc / 5
    -- The reserve reads the base reward per increment at the quarter.
    let perIncrement := inc * preset.BASE_REWARD_FACTOR.toNat / quarter.sqrt
    -- The rate, at the key's effective balance, is at most twice its base reward, and the leak.
    PinDrift.Internal.passPenaltyRate config z v ≤
      2 * (effectiveAt z v / inc * perIncrement) +
        -- The leak is the effective balance times `scoreBound`, over the bias and penalty quotient.
        effectiveAt z v * scoreBound /
          (config.INACTIVITY_SCORE_BIAS.toNat *
            (parameters preset z.fork).INACTIVITY_PENALTY_QUOTIENT.toNat) := by
  intro inc quarter perIncrement
  unfold PinDrift.Internal.passPenaltyRate
  let total := activeBalanceTotal z.state
  let score := if altair : .altair ≤ z.fork then
    (((z.state.inactivityScores altair).data[v]?).map (·.toNat)).getD 0 else 0
  have sizeInc : 10 ^ 8 ≤ inc := facts.incrementSize
  -- This makes the rounding of the per-increment reward lose less than its fraction.
  have roomy := Nat.le_trans (show 2 ^ 33 ≤ 2 ^ 35 by decide) facts.rewardScale
  have positive : 0 < inc := by omega
  have weights : TIMELY_SOURCE_WEIGHT.toNat + TIMELY_TARGET_WEIGHT.toNat = 40 := by decide
  have denominator : WEIGHT_DENOMINATOR.toNat = 64 := by decide
  rw [weights, denominator]
  obtain ⟨k, hk⟩ := aligned
  have hinc : inc ≤ total := le_max_left _ _
  -- the numerator of the per-increment reward, `X`, dominates the square root of the quarter
  obtain ⟨X, hX⟩ : ∃ X, inc * preset.BASE_REWARD_FACTOR.toNat = X := ⟨_, rfl⟩
  rw [hX] at roomy
  have hp : perIncrement = X / quarter.sqrt := by
    simp only [perIncrement, hX]
  have incX : inc ≤ X := by
    rw [← hX]
    exact Nat.le_mul_of_pos_right _ (PinDrift.Internal.PinPresetFacts.reward facts)
  have quarterLe : quarter ≤ X ^ 2 := by
    by_cases big : 18 * inc ≤ pulledTotal
    · have : 2 ^ 66 ≤ X ^ 2 := by
        calc 2 ^ 66 = (2 ^ 33) ^ 2 := by norm_num
          _ ≤ X ^ 2 := Nat.pow_le_pow_left roomy 2
      have : pulledTotal / 4 < 2 ^ 62 := by omega
      simp only [quarter, big, ↓reduceIte]
      omega
    · simp only [quarter, big, ↓reduceIte]
      exact Nat.le_trans (Nat.div_le_self _ _)
        (Nat.le_trans incX (Nat.le_self_pow (by decide) _))
  have quarterTotal : quarter ≤ total := by
    by_cases big : 18 * inc ≤ pulledTotal
    · simp only [quarter, big, ↓reduceIte]
      have : 2 * pulledTotal ≤ 3 * total := band
      omega
    · simp only [quarter, big, ↓reduceIte]
      exact Nat.le_trans (Nat.div_le_self _ _) hinc
  have quarterPositive : 0 < quarter.sqrt := by
    refine Nat.sqrt_pos.mpr ?_
    by_cases big : 18 * inc ≤ pulledTotal
    · simp only [quarter, big, ↓reduceIte]
      omega
    · simp only [quarter, big, ↓reduceIte]
      omega
  have quarterRoot : quarter.sqrt ≤ X := by
    have := Nat.sqrt_le_sqrt quarterLe
    rwa [Nat.sqrt_eq'] at this
  have totalRoot : quarter.sqrt ≤ total.sqrt := Nat.sqrt_le_sqrt quarterTotal
  have perOne : 1 ≤ X / quarter.sqrt := (Nat.le_div_iff_mul_le quarterPositive).mpr (by omega)
  -- The flag term is `40 / 64` of a base reward per increment for each increment.
  --
  -- The source and target weights are 14 and 26 of 64.
  --
  -- The Altair beacon chain specification sets them, §Constants, Incentivization weights.
  --
  -- The flag term fits in `2 * (increments * perIncrement)`.
  --
  -- The floor of a quotient that is at least one is at least half of it.
  have rewardRate : 40 * preset.BASE_REWARD_FACTOR.toNat * effectiveAt z v / (64 * total.sqrt) ≤
      2 * (effectiveAt z v / inc * perIncrement) := by
    have increments : effectiveAt z v / inc = k := by
      rw [hk, Nat.mul_div_cancel_left _ positive]
    have numerator : 40 * preset.BASE_REWARD_FACTOR.toNat * effectiveAt z v = 40 * (k * X) := by
      rw [hk, ← hX]
      ring
    have totalPositive : 0 < total.sqrt := Nat.lt_of_lt_of_le quarterPositive totalRoot
    rw [increments, numerator]
    calc 40 * (k * X) / (64 * total.sqrt)
        ≤ 40 * (k * X) / (40 * total.sqrt) :=
          Nat.div_le_div_left (Nat.mul_le_mul_right _ (by decide)) (by positivity)
      _ = k * X / total.sqrt := Nat.mul_div_mul_left _ _ (by decide)
      _ ≤ k * X / quarter.sqrt := Nat.div_le_div_left totalRoot quarterPositive
      _ ≤ 2 * (k * perIncrement) := by
        refine Nat.div_le_of_le_mul ?_
        have split : X < (X / quarter.sqrt + 1) * quarter.sqrt := by
          have := Nat.lt_mul_div_succ X quarterPositive
          rwa [Nat.mul_comm] at this
        have step : X ≤ 2 * perIncrement * quarter.sqrt := by
          have : (X / quarter.sqrt + 1) ≤ 2 * (X / quarter.sqrt) := by omega
          rw [hp]
          exact Nat.le_of_lt (Nat.lt_of_lt_of_le split (Nat.mul_le_mul_right _ this))
        calc k * X ≤ k * (2 * perIncrement * quarter.sqrt) := Nat.mul_le_mul_left _ step
          _ = quarter.sqrt * (2 * (k * perIncrement)) := by ring
  have scoreRate : effectiveAt z v * (score + config.INACTIVITY_SCORE_BIAS.toNat) /
        (config.INACTIVITY_SCORE_BIAS.toNat *
          (parameters preset z.fork).INACTIVITY_PENALTY_QUOTIENT.toNat) ≤
      effectiveAt z v * scoreBound /
        (config.INACTIVITY_SCORE_BIAS.toNat *
          (parameters preset z.fork).INACTIVITY_PENALTY_QUOTIENT.toNat) :=
    Nat.div_le_div_right (Nat.mul_le_mul_left _ scored)
  exact Nat.add_le_add rewardRate scoreRate

/-! ## Credits to exiting keys along a run -/

/-! ## Deposits leave the balance of an exiting key alone -/

/-- Every exiting key of the first state keeps its balance in the second state. -/
def KeepsExiting {f g : Fork} (s : BeaconState preset f) (t : BeaconState preset g) :
    Prop :=
  ∀ (i : ℕ) (v : Validator), s.validators.data[i]? = some v → v.exitEpoch.toNat < 2 ^ 64 - 1 →
    (getCurrentEpoch s).toNat < v.withdrawableEpoch.toNat →
    t.balances.data[i]? = s.balances.data[i]?

/-- Every deposit event of the list leaves the balance of an exiting key alone. -/
private def Quiet (events : List (BalanceEvent preset)) : Prop :=
  ∀ e ∈ events, e.source = .deposits → PinDrift.Internal.KeepsExiting e.before.state e.after.state

/-- The event raises no balance of the registry. -/
def Unconditional (e : BalanceEvent preset) : Prop :=
  ∀ i, actualBalanceAt e.after i ≤ actualBalanceAt e.before i

/-- The empty list of events is quiet. -/
private theorem quiet_nil : Quiet ([] : List (BalanceEvent preset)) := fun _ mem => by
  simp at mem

/-- A pass that records no event keeps the events quiet. -/
private theorem quiet_carry {f : Fork}
    {action : BeaconState preset f → Except TransitionError (BeaconState preset f)}
    {pre post : BalanceReplay preset f} (initial : Quiet pre.2)
    (ok : carryBalance action pre = .ok post) : Quiet post.2 := by
  rw [(PinDrift.Internal.carryBalance_cases ok).2]
  exact initial

/-- A recorded pass keeps the events quiet when its deposit action keeps exiting balances. -/
private theorem quiet_record {f : Fork} {source : BalanceSource}
    {limits : BeaconState preset f → Except TransitionError (Nat × Nat)}
    {action : BeaconState preset f → Except TransitionError (BeaconState preset f)}
    {pre post : BalanceReplay preset f} (initial : Quiet pre.2)
    (keeps : source = .deposits → ∀ t, action pre.1 = .ok t → PinDrift.Internal.KeepsExiting pre.1
      t)
    (ok : recordBalance source limits action pre = .ok post) : Quiet post.2 := by
  obtain ⟨credit, debit, _, actionOk, events⟩ := recordBalance_single ok
  rw [events]
  intro e member sourceEq
  rcases List.mem_append.mp member with old | new
  · exact initial e old sourceEq
  · obtain rfl := List.mem_singleton.mp new
    exact keeps sourceEq _ actionOk

/-- A new validator with no balance never raises a balance. -/
private theorem addValidatorToRegistry_zero_balance {f : Fork} {s t : BeaconState preset f}
    (altair : .altair ≤ f) {pubkey : Cryptography.Bls.BLSPubkey} {credentials : Bytes32}
    {extras : DepositExtras}
    (ok : addValidatorToRegistry s pubkey credentials 0 extras = .ok t) (i : ℕ) :
    ((t.balances.data[i]?).map (·.toNat)).getD 0 ≤
      ((s.balances.data[i]?).map (·.toNat)).getD 0 := by
  obtain ⟨run, rfl⟩ := addValidatorToRegistry_ok ok
  show ((_ : Option Gwei).map (·.toNat)).getD 0 ≤ _
  rw [run.balancesOk i, run.positionOk altair]
  split <;> simp

/-- From Electra, a block deposit raises no balance. -/
private theorem processDeposit_balance_le {f : Fork} {s t : BeaconState preset f}
    (electra : .pectra ≤ f) {before : f < .hegota} {dep : Deposit}
    (ok : processDeposit config checks before s dep = .ok t) (i : ℕ) :
    actualBalanceAt ⟨f, t⟩ i ≤ actualBalanceAt ⟨f, s⟩ i := by
  obtain ⟨-, -, next, -, applied⟩ := processDeposit_ok ok
  rcases applyDeposit_cases applied with rfl | ⟨_, middle, pending, rfl | ⟨-, added⟩, -, rfl⟩ |
      ⟨early, _⟩
  · exact Nat.le_refl _
  · exact Nat.le_refl _
  · exact addValidatorToRegistry_zero_balance (Nat.le_trans (by decide) electra) added i
  · exact absurd (Nat.lt_of_lt_of_le early electra) (Nat.lt_irrefl _)

/-- A property of the events of a block replay that each recorded event keeps. -/
private theorem blockReplay_invariant {f : Fork}
    -- The fork is before Gloas.
    (early : f < .glamsterdam)
    -- The property `P` holds for the empty list of events.
    (P : List (BalanceEvent preset) → Prop) (nil : P [])
    -- An event of neither deposits nor consolidations keeps `P`; no block records the latter.
    (ordinary : ∀ (l : List (BalanceEvent preset)) (e : BalanceEvent preset),
      e.source ≠ .deposits → e.source ≠ .consolidations → P l → P (l ++ [e]))
    -- The event of a deposit that takes `s` to `t` keeps `P`, and only deposits record that source.
    (deposit : ∀ (l : List (BalanceEvent preset)) (s t : BeaconState preset f)
      (before : f < .hegota) (dep : Deposit) (credit debit : ℕ), P l →
      processDeposit config checks before s dep = .ok t →
      P (l ++ [{ source := .deposits
                 before := ⟨f, s⟩
                 after := ⟨f, t⟩
                 creditLimit := credit
                 debitLimit := debit }]))
    -- The block applies to `s` with the execution engine `engine`.
    (engine : ExecutionEngine preset f) (s : BeaconState preset f)
    (block : BeaconBlock preset f) {post : BalanceReplay preset f}
    -- The replay of the block succeeds with the result `post`.
    (ok : blockBalanceReplay (config := config) (checks := checks)
      early engine s block = .ok post) : P post.2 := by
  have carry {pre post : BalanceReplay preset f}
      {action : BeaconState preset f → Except TransitionError (BeaconState preset f)}
      (initial : P pre.2) (ok : carryBalance action pre = .ok post) : P post.2 := by
    rw [(PinDrift.Internal.carryBalance_cases ok).2]
    exact initial
  have record {pre post : BalanceReplay preset f} {source : BalanceSource}
      {limits : BeaconState preset f → Except TransitionError (Nat × Nat)}
      {action : BeaconState preset f → Except TransitionError (BeaconState preset f)}
      (notDeposit : source ≠ .deposits) (notConsolidation : source ≠ .consolidations)
      (initial : P pre.2) (ok : recordBalance source limits action pre = .ok post) :
      -- Each operation records an event of its own source, so `P` holds for the replayed events.
      P post.2 := by
    obtain ⟨credit, debit, -, -, events⟩ := recordBalance_single ok
    rw [events]
    exact ordinary _ _ notDeposit notConsolidation initial
  unfold blockBalanceReplay at ok
  obtain ⟨headed, headedOk, rest⟩ := bind_ok_iff.mp ok
  have headedQuiet := carry nil headedOk
  -- before Bellatrix no execution payload runs, and the replay keeps its events
  by_cases bellatrix : .bellatrix ≤ f <;> simp only [bellatrix, ↓reduceDIte] at rest
  on_goal 1 =>
    obtain ⟨executed, executedOk, rest⟩ := bind_ok_iff.mp rest
    have executedQuiet := record (by decide : BalanceSource.withdrawals ≠ .deposits)
      (by decide) headedQuiet executedOk
    clear headedQuiet executedOk
    revert rest executedQuiet
    generalize executed = headed
    intro rest headedQuiet
  all_goals
    simp only [pure_bind, bind_ok_iff] at rest
    obtain ⟨randao, randaoOk, voted, votedOk, expected, _, _, _,
      proposed, proposedOk, attested, attestedOk, rewarded, rewardedOk, deposited, depositOk,
      exited, exitOk, changed, changedOk, rest⟩ := rest
    have randaoQuiet := carry headedQuiet randaoOk
    have votedQuiet := carry randaoQuiet votedOk
    have proposedQuiet := foldlM_ok_invariant (fun p => P p.2)
      (fun _ _ _ h ok => record (by decide : BalanceSource.slashings ≠ .deposits) (by decide) h ok)
      votedQuiet proposedOk
    have attestedQuiet := foldlM_ok_invariant (fun p => P p.2)
      (fun _ _ _ h ok => record (by decide : BalanceSource.slashings ≠ .deposits) (by decide) h ok)
      proposedQuiet attestedOk
    have rewardedQuiet := foldlM_ok_invariant (fun p => P p.2)
      (fun _ _ _ h ok => record (by decide : BalanceSource.rewards ≠ .deposits) (by decide) h ok)
      attestedQuiet rewardedOk
    have depositedQuiet := foldlM_ok_invariant (fun p => P p.2)
      (fun pre dep post h ok => by
        obtain ⟨credit, debit, _, actionOk, events⟩ := recordBalance_single ok
        rw [events]
        exact deposit _ _ _ _ _ _ _ h actionOk)
      rewardedQuiet depositOk
    have exitedQuiet := carry depositedQuiet exitOk
    have changedQuiet := carry exitedQuiet changedOk
    -- before Electra no execution request runs, and the replay keeps its events
    by_cases electra : .pectra ≤ f <;>
      simp only [electra, ↓reduceDIte, bind_ok_iff] at rest
    on_goal 1 =>
      obtain ⟨deposits, depositRequestOk, withdrawals, withdrawalOk,
        requested, consolidations, rest⟩ := rest
      have depositsQuiet := carry changedQuiet depositRequestOk
      have withdrawalsQuiet := carry depositsQuiet withdrawalOk
      have requestedQuiet := foldlM_ok_invariant (fun p => P p.2)
        (fun _ _ _ h ok => record (by decide : BalanceSource.excess ≠ .deposits) (by decide) h ok)
        withdrawalsQuiet consolidations
      clear changedQuiet
      revert rest requestedQuiet
      generalize requested = changed
      intro rest changedQuiet
    all_goals
      -- before Altair no sync aggregate runs, and before Gloas the block holds its sync aggregate
      have before : f < .pq := Nat.lt_trans early (by decide)
      by_cases altair : .altair ≤ f <;>
        simp only [altair, before, and_self, false_and, ↓reduceDIte] at rest
      · exact record (by decide : BalanceSource.sync ≠ .deposits) (by decide) changedQuiet rest
      · obtain rfl := Except.ok.inj rest
        exact changedQuiet

/-- From Electra, the deposit events of a block replay raise no balance. -/
theorem blockReplay_unconditional {f : Fork} (electra : .pectra ≤ f)
    (early : f < .glamsterdam)
    (engine : ExecutionEngine preset f) (s : BeaconState preset f)
    (block : BeaconBlock preset f) {post : BalanceReplay preset f}
    (ok : blockBalanceReplay (config := config) (checks := checks)
      early engine s block = .ok post) :
    ∀ e ∈ post.2, e.source = .deposits → PinDrift.Internal.Unconditional e :=
  blockReplay_invariant early
    (fun l => ∀ e ∈ l, e.source = .deposits → PinDrift.Internal.Unconditional e)
    (fun _ h => by simp at h)
    (fun l e notDeposit _ held e' member sourceEq => by
      rcases List.mem_append.mp member with old | new
      · exact held e' old sourceEq
      · exact absurd ((List.mem_singleton.mp new) ▸ sourceEq) notDeposit)
    (fun l s t _ dep credit debit held computed e' member sourceEq => by
      rcases List.mem_append.mp member with old | new
      · exact held e' old sourceEq
      · obtain rfl := List.mem_singleton.mp new
        exact fun i => processDeposit_balance_le electra computed i)
    engine s block ok

/-- No operation of a block records a consolidation event. -/
theorem blockReplay_noConsolidations {f : Fork}
    (early : f < .glamsterdam) (engine : ExecutionEngine preset f) (s : BeaconState preset f)
    (block : BeaconBlock preset f) {post : BalanceReplay preset f}
    (ok : blockBalanceReplay (config := config) (checks := checks)
      early engine s block = .ok post) : ∀ e ∈ post.2, e.source ≠ .consolidations :=
  blockReplay_invariant early (fun l => ∀ e ∈ l, e.source ≠ .consolidations)
    (fun _ h => by simp at h)
    (fun l e _ notConsolidation held e' member => by
      rcases List.mem_append.mp member with old | new
      · exact held e' old
      · exact (List.mem_singleton.mp new) ▸ notConsolidation)
    (fun l s t _ dep credit debit held _ e' member => by
      rcases List.mem_append.mp member with old | new
      · exact held e' old
      · obtain rfl := List.mem_singleton.mp new
        exact fun eq => by cases eq)
    engine s block ok

/-- From Gloas, a block replay records no deposit event and no consolidation event.

The payload of the parent records excess events, and the block's operations record other sources.
-/
private theorem gloasBlockReplay_sources {f : Fork} (gloas : .glamsterdam ≤ f)
    (engine : ExecutionEngine preset f) (s : BeaconState preset f)
    (block : BeaconBlock preset f) {post : BalanceReplay preset f}
    (ok : gloasBlockBalanceReplay (config := config) (checks := checks)
      gloas engine s block = .ok post) :
    ∀ e ∈ post.2, e.source ≠ .deposits ∧ e.source ≠ .consolidations := by
  have carry {pre post : BalanceReplay preset f}
      {action : BeaconState preset f → Except TransitionError (BeaconState preset f)}
      (initial : ∀ e ∈ pre.2, e.source ≠ .deposits ∧ e.source ≠ .consolidations)
      (ok : carryBalance action pre = .ok post) :
      ∀ e ∈ post.2, e.source ≠ .deposits ∧ e.source ≠ .consolidations := by
    rw [(PinDrift.Internal.carryBalance_cases ok).2]
    exact initial
  have record {pre post : BalanceReplay preset f} {source : BalanceSource}
      {limits : BeaconState preset f → Except TransitionError (Nat × Nat)}
      {action : BeaconState preset f → Except TransitionError (BeaconState preset f)}
      (notDeposit : source ≠ .deposits) (notConsolidation : source ≠ .consolidations)
      (initial : ∀ e ∈ pre.2, e.source ≠ .deposits ∧ e.source ≠ .consolidations)
      (ok : recordBalance source limits action pre = .ok post) :
      ∀ e ∈ post.2, e.source ≠ .deposits ∧ e.source ≠ .consolidations := by
    obtain ⟨credit, debit, -, -, events⟩ := recordBalance_single ok
    rw [events]
    intro e member
    rcases List.mem_append.mp member with old | new
    · exact initial e old
    · rw [List.mem_singleton.mp new]
      exact ⟨notDeposit, notConsolidation⟩
  unfold gloasBlockBalanceReplay at ok
  obtain ⟨paid, paidOk, rest⟩ := bind_ok_iff.mp ok
  -- The payload of the parent records only excess events.
  have paidQuiet : ∀ e ∈ paid.2, e.source ≠ .deposits ∧ e.source ≠ .consolidations :=
    fun e member => by
      rcases parentBalanceReplay_sources paidOk e member with old | excess
      · cases old
      · rw [excess]
        exact ⟨by decide, by decide⟩
  obtain ⟨headed, headedOk, rest⟩ := bind_ok_iff.mp rest
  have headedQuiet := carry paidQuiet headedOk
  obtain ⟨withdrawn, withdrawnOk, rest⟩ := bind_ok_iff.mp rest
  have withdrawnQuiet := record (by decide) (by decide) headedQuiet withdrawnOk
  obtain ⟨revealed, revealedOk, rest⟩ := bind_ok_iff.mp rest
  have revealedQuiet := carry withdrawnQuiet revealedOk
  obtain ⟨voted, votedOk, rest⟩ := bind_ok_iff.mp rest
  -- The vote on the deposit contract, before Heze, records nothing.
  have votedQuiet : ∀ e ∈ voted.2, e.source ≠ .deposits ∧ e.source ≠ .consolidations := by
    split at votedOk
    · exact carry revealedQuiet votedOk
    · cases votedOk
      exact revealedQuiet
  obtain ⟨proposerSlashed, proposerSlashedOk, rest⟩ := bind_ok_iff.mp rest
  have proposerSlashedQuiet := foldlM_ok_invariant
    (fun p => ∀ e ∈ p.2, e.source ≠ .deposits ∧ e.source ≠ .consolidations)
    (fun _ _ _ h ok => record (by decide) (by decide) h ok) votedQuiet proposerSlashedOk
  obtain ⟨attesterSlashed, attesterSlashedOk, rest⟩ := bind_ok_iff.mp rest
  have attesterSlashedQuiet := foldlM_ok_invariant
    (fun p => ∀ e ∈ p.2, e.source ≠ .deposits ∧ e.source ≠ .consolidations)
    (fun _ _ _ h ok => record (by decide) (by decide) h ok) proposerSlashedQuiet attesterSlashedOk
  obtain ⟨attested, attestedOk, rest⟩ := bind_ok_iff.mp rest
  have attestedQuiet := foldlM_ok_invariant
    (fun p => ∀ e ∈ p.2, e.source ≠ .deposits ∧ e.source ≠ .consolidations)
    (fun _ _ _ h ok => record (by decide) (by decide) h ok) attesterSlashedQuiet attestedOk
  obtain ⟨exited, exitedOk, rest⟩ := bind_ok_iff.mp rest
  have exitedQuiet := carry attestedQuiet exitedOk
  obtain ⟨changed, changedOk, rest⟩ := bind_ok_iff.mp rest
  have changedQuiet := carry exitedQuiet changedOk
  obtain ⟨present, presentOk, rest⟩ := bind_ok_iff.mp rest
  have presentQuiet := carry changedQuiet presentOk
  -- The sync aggregate, before PQ, records a sync event.
  split at rest
  · exact record (by decide) (by decide) presentQuiet rest
  · cases rest
    exact presentQuiet

/-- From Electra, the deposit events of a block step raise no balance, past Gloas too.

From Gloas a block step records no deposit event. -/
theorem blockStep_unconditional {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {signed : SignedBeaconBlock preset f}
    {due : upgradeDue config ⟨f, s⟩ = false}
    {ok : applySignedBlock config checks engine s signed true = .ok t} (electra : .pectra ≤ f)
    {events : List (BalanceEvent preset)}
    (replayed : (Step.block engine signed due ok).balanceEvents = .ok events) :
    ∀ e ∈ events, e.source = .deposits → PinDrift.Internal.Unconditional e := by
  by_cases early : f < .glamsterdam
  · exact blockReplay_unconditional electra early engine s signed.message
      (Step.balanceEvents_block early replayed)
  · exact fun e member deposit => absurd deposit (gloasBlockReplay_sources
      (Nat.le_of_not_lt early) engine s signed.message
      (Step.balanceEvents_block_gloas (Nat.le_of_not_lt early) replayed) e member).1

/-- No block step records a consolidation event, at every fork. -/
theorem blockStep_noConsolidations {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {signed : SignedBeaconBlock preset f}
    {due : upgradeDue config ⟨f, s⟩ = false}
    {ok : applySignedBlock config checks engine s signed true = .ok t}
    {events : List (BalanceEvent preset)}
    (replayed : (Step.block engine signed due ok).balanceEvents = .ok events) :
    ∀ e ∈ events, e.source ≠ .consolidations := by
  by_cases early : f < .glamsterdam
  · exact blockReplay_noConsolidations early engine s signed.message
      (Step.balanceEvents_block early replayed)
  · exact fun e member => (gloasBlockReplay_sources (Nat.le_of_not_lt early) engine s
      signed.message (Step.balanceEvents_block_gloas (Nat.le_of_not_lt early) replayed) e
      member).2

/-- The deposit events of an epoch replay leave the balance of an exiting key alone.

The pending deposits of an epoch are the only deposit events of the replay. -/
private theorem epochReplay_quiet {f : Fork} {s : BeaconState preset f}
    {post : BalanceReplay preset f}
    (ok : epochBalanceReplay (config := config) (checks := checks) s = .ok post) :
    Quiet post.2 := by
  refine (epochBalanceReplay_trace ok).transport
    (fun a b : BalanceReplay preset f => Quiet a.2 → Quiet b.2)
    (fun _ => id) (fun one two held => two (one held)) ?_ quiet_nil
  intro k member pre after step held
  cases k <;> simp only [epochReplayAction] at step
  case justification | registry => exact quiet_carry held step
  case inactivity | eth1Reset =>
    split at step
    · exact quiet_carry held step
    · cases step; exact held
  case rewards =>
    exact replayRewards_induction (fun pre => Quiet pre.2)
      (fun prior ok => quiet_record prior (fun eq => by cases eq) ok)
      (fun penalty prior ok => quiet_record prior
        (fun eq => by rcases penalty with rfl | rfl <;> cases eq) ok) held step
  case slashings => exact quiet_record held (fun eq => by cases eq) step
  case pendingDeposits =>
    split at step
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
      obtain ⟨deposited, depositedOk, rfl⟩ := step
      intro e member sourceEq
      rcases List.mem_append.mp member with old | new
      · exact held e old sourceEq
      · obtain rfl := List.mem_singleton.mp new
        intro i v found exited withdrawable
        exact PinDrift.Internal.processPendingDeposits_exited_balance depositedOk found exited
          withdrawable
    · cases step; exact held
  case pendingConsolidations =>
    split at step
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
      obtain ⟨consolidated, -, rfl⟩ := step
      intro e member sourceEq
      rcases List.mem_append.mp member with old | new
      · exact held e old sourceEq
      · obtain rfl := List.mem_singleton.mp new
        cases sourceEq
    · cases step; exact held
  all_goals simp [EpochStage.prefixStages] at member

/-- The deposit events of a slot step leave the balance of an exiting key alone. -/
private theorem slot_quiet {x y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks x = .ok y)
    {events : List (BalanceEvent preset)} (replayed : (Step.slot ok).balanceEvents = .ok events) :
    Quiet events := by
  obtain ⟨advanced, cached, crossings, -, -, -, crossingOk, split⟩ :=
    Step.balanceEvents_slot_any_fork ok replayed
  have crossed : Quiet crossings := fun e member sourceEq => by
    cases (upgradeBalanceReplay_crossing crossingOk e member).symm.trans sourceEq
  rcases split with ⟨-, rfl⟩ | ⟨middle, -, updated, recorded, recordOk, -, -, -, -, -, -, -, rfl, -⟩
  · exact crossed
  · intro e member sourceEq
    rcases List.mem_append.mp member with old | new
    · exact epochReplay_quiet recordOk e old sourceEq
    · exact crossed e new sourceEq

/-- A deposit event of a run raises no balance, or it is an epoch's deposit event of a slot step.

Then it leaves the balance of an exiting key alone. -/
def Located {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (e : BalanceEvent preset) : Prop :=
  PinDrift.Internal.Unconditional e ∨ ∃ (u w : ForkedBeaconState preset)
    (ok : advanceSlotAcross config checks u = .ok w) (es : List (BalanceEvent preset)),
    tail.Contains (Step.slot ok) ∧ (Step.slot ok : Step config checks u w).balanceEvents = .ok es ∧
      e ∈ es ∧ PinDrift.Internal.KeepsExiting e.before.state e.after.state

/-- Locate each deposit event and each consolidation event of a run. -/
theorem run_located {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    -- The run ends before PQ.
    (beforePq : y.fork < .pq)
    -- The run starts at or after Electra.
    (electra : .pectra ≤ x.fork) (high : ℕ)
    -- The run replays to `events`, from its steps that start at an epoch at most `high + 1`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    -- A deposit event raises no balance, or a slot step records it and it spares exiting keys.
    (∀ e ∈ events, e.source = .deposits → PinDrift.Internal.Located tail e) ∧
      -- A consolidation event is in the events of a slot step of the run, as no block records one.
      (∀ e ∈ events, e.source = .consolidations →
        ∃ (u w : ForkedBeaconState preset) (ok : advanceSlotAcross config checks u = .ok w)
          (es : List (BalanceEvent preset)), tail.Contains (Step.slot ok) ∧
          (Step.slot ok : Step config checks u w).balanceEvents = .ok es ∧ e ∈ es) := by
  induction tail generalizing events with
  | nil =>
    cases replayed
    exact ⟨fun e member => by simp at member, fun e member => by simp at member⟩
  | @snoc middle last pre step ih =>
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    obtain ⟨priorLocated, priorSlot⟩ := ih (Nat.lt_of_le_of_lt step.chainStep.fork_le beforePq)
      priorOk
    have lift : ∀ e, PinDrift.Internal.Located pre e → PinDrift.Internal.Located (pre.snoc step) e
      := by
      rintro e (unconditional | ⟨u, w, ok, es, contains, replayedEs, member, keeps⟩)
      · exact .inl unconditional
      · exact .inr ⟨u, w, ok, es, .earlier contains step, replayedEs, member, keeps⟩
    have liftSlot : ∀ e, (∃ (u w : ForkedBeaconState preset)
        (ok : advanceSlotAcross config checks u = .ok w) (es : List (BalanceEvent preset)),
        pre.Contains (Step.slot ok) ∧
          (Step.slot ok : Step config checks u w).balanceEvents = .ok es ∧ e ∈ es) →
        ∃ (u w : ForkedBeaconState preset) (ok : advanceSlotAcross config checks u = .ok w)
          (es : List (BalanceEvent preset)), (pre.snoc step).Contains (Step.slot ok) ∧
          (Step.slot ok : Step config checks u w).balanceEvents = .ok es ∧ e ∈ es := by
      rintro e ⟨u, w, ok, es, contains, replayedEs, member⟩
      exact ⟨u, w, ok, es, .earlier contains step, replayedEs, member⟩
    by_cases selected : (getCurrentEpoch middle.state).toNat ≤ high + 1
    · simp only [selected, ↓reduceIte, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at rest
      obtain ⟨added, addedOk, rfl⟩ := rest
      have inFork : .pectra ≤ middle.fork :=
        Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps)
      refine ⟨fun e member sourceEq => ?_, fun e member sourceEq => ?_⟩
      · rcases List.mem_append.mp member with old | new
        · exact lift e (priorLocated e old sourceEq)
        · cases step with
          | block engine signed due ok =>
            exact .inl (PinDrift.Internal.blockStep_unconditional inFork addedOk e new sourceEq)
          | slot ok =>
            exact .inr ⟨_, _, ok, added, .last pre _, addedOk, new,
              slot_quiet ok addedOk e new sourceEq⟩
      · rcases List.mem_append.mp member with old | new
        · exact liftSlot e (priorSlot e old sourceEq)
        · cases step with
          | block engine signed due ok =>
            exact absurd sourceEq (PinDrift.Internal.blockStep_noConsolidations addedOk e new)
          | slot ok => exact ⟨_, _, ok, added, .last pre _, addedOk, new⟩
    · simp only [selected, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at rest
      subst rest
      exact ⟨fun e member sourceEq => lift e (priorLocated e member sourceEq),
        fun e member sourceEq => liftSlot e (priorSlot e member sourceEq)⟩

/-! ## Consolidation credits of one pass -/

/-- The stake that a pending consolidation can move at a pass: the source's effective balance.

It counts only a source that is unslashed and can withdraw by the next epoch.

A pass reads the other sources without moving anything. -/
private def sourceBound {f : Fork} (s : BeaconState preset f) (next : Epoch)
    (c : PendingConsolidation) : ℕ :=
  match s.validators.data[c.sourceIndex.toNat]? with
  | some v => if v.slashed = false ∧ v.withdrawableEpoch ≤ next then v.effectiveBalance.toNat else 0
  | none => 0

/-- The credits of the balances at some positions, from one state to another. -/
private def creditedAt {f : Fork} (T : Finset ℕ) (s t : BeaconState preset f) : ℕ :=
  ∑ j ∈ T, (actualBalanceAt ⟨f, t⟩ j - actualBalanceAt ⟨f, s⟩ j)

/-- The credits at some positions telescope along two steps. -/
private theorem creditedAt_trans {f : Fork} (T : Finset ℕ) {a b c : BeaconState preset f} :
    creditedAt T a c ≤ creditedAt T a b + creditedAt T b c := by
  unfold creditedAt
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by omega

/-- One transfer of a pass credits at most the amount moved, and only at its target. -/
private theorem creditedAt_transfer {f : Fork} (T : Finset ℕ)
    {s lowered raised : BeaconState preset f} {source target : ValidatorIndex} {moved : Gwei}
    (lowerOk : decreaseBalance s source moved = .ok lowered)
    (raiseOk : increaseBalance lowered target moved = .ok raised) :
    creditedAt T s raised ≤ if target.toNat ∈ T then moved.toNat else 0 := by
  have sizes := (sameSizes_increaseBalance raiseOk).2.trans (sameSizes_decreaseBalance lowerOk).2
  unfold creditedAt
  have pointwise : ∀ j, actualBalanceAt ⟨f, raised⟩ j - actualBalanceAt ⟨f, s⟩ j ≤
      if target.toNat = j then moved.toNat else 0 := by
    intro j
    by_cases inside : j < s.balances.data.size
    · obtain ⟨balance, found⟩ : ∃ balance, s.balances.data[j]? = some balance :=
        ⟨_, Array.getElem?_eq_getElem inside⟩
      obtain ⟨down, downFound, downEq⟩ := balance_decreaseBalance lowerOk found
      obtain ⟨up, upFound, upEq⟩ := balance_increaseBalance raiseOk downFound
      simp only [actualBalanceAt, found, upFound, Option.map_some, Option.getD_some]
      split at downEq <;> split at upEq <;> split <;> omega
    · have missing : s.balances.data[j]? = Option.none := Array.getElem?_eq_none (by omega)
      have outside : raised.balances.data[j]? = Option.none := Array.getElem?_eq_none (by omega)
      simp [actualBalanceAt, missing, outside]
  calc ∑ j ∈ T, (actualBalanceAt ⟨f, raised⟩ j - actualBalanceAt ⟨f, s⟩ j)
      ≤ ∑ j ∈ T, if target.toNat = j then moved.toNat else 0 :=
        Finset.sum_le_sum fun j _ => pointwise j
    _ = if target.toNat ∈ T then moved.toNat else 0 := by rw [Finset.sum_ite_eq]

/-- A pass credits the targets in `T` at most the effective balances of the due sources it reads.

The sources are those of the entries whose target is in `T`.

It keeps the registry and the number of balances. -/
private theorem pass_credits_le_targets {f : Fork} (next : Epoch) (T : Finset ℕ) :
    ∀ (items : List PendingConsolidation) {s t : BeaconState preset f} {read : ℕ},
      passPendingConsolidations next s items = .ok (t, read) →
      t.validators = s.validators ∧ t.balances.data.size = s.balances.data.size ∧
        creditedAt T s t ≤
          (((items.take read).filter fun c => c.targetIndex.toNat ∈ T).map
            (sourceBound s next)).sum
  | [], s, t, read, computed => by
    simp only [passPendingConsolidations, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at computed
    obtain ⟨rfl, rfl⟩ := computed
    refine ⟨rfl, rfl, ?_⟩
    simp [creditedAt, actualBalanceAt]
  | c :: rest, s, t, read, computed => by
    simp only [passPendingConsolidations, liftAccessor, bind_ok_iff, mapError_ok_iff] at computed
    obtain ⟨source, sourceRead, computed⟩ := computed
    have found := getValidator_eq_ok_iff.mp sourceRead
    have bound : sourceBound s next c = if source.slashed = false ∧ source.withdrawableEpoch ≤ next
        then source.effectiveBalance.toNat else 0 := by
      simp [sourceBound, found]
    by_cases slashed : source.slashed = true
    · simp only [slashed, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at computed
      obtain ⟨⟨state', read'⟩, passed, rfl, rfl⟩ := computed
      obtain ⟨validators, sizes, credits⟩ := pass_credits_le_targets next T rest passed
      refine ⟨validators, sizes, ?_⟩
      by_cases inT : c.targetIndex.toNat ∈ T <;>
        simpa [bound, slashed, List.take_succ_cons, List.filter_cons, inT] using credits
    · replace slashed : source.slashed = false := by simpa using slashed
      by_cases early : next < source.withdrawableEpoch
      · simp only [slashed, early, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at computed
        obtain ⟨rfl, rfl⟩ := computed
        refine ⟨rfl, rfl, ?_⟩
        simp [creditedAt, actualBalanceAt]
      · simp only [slashed, early, Bool.false_eq_true, ↓reduceIte, bind_ok_iff,
          mapError_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
        obtain ⟨balance, -, lowered, loweredOk, raised, raisedOk,
          ⟨state', read'⟩, passed, rfl, rfl⟩ := computed
        obtain ⟨validators, sizes, credits⟩ := pass_credits_le_targets next T rest passed
        have sameValidators := (increaseBalance_validators raisedOk).trans
          (decreaseBalance_validators loweredOk)
        have step := creditedAt_transfer T loweredOk raisedOk
        have sizeStep := (sameSizes_increaseBalance raisedOk).2.trans
          (sameSizes_decreaseBalance loweredOk).2
        have moved : (min balance source.effectiveBalance).toNat ≤
            source.effectiveBalance.toNat := by
          rw [UInt64.toNat_min]; exact Nat.min_le_right _ _
        have restBound : (((rest.take read').filter fun c => c.targetIndex.toNat ∈ T).map
            (sourceBound raised next)) =
            (((rest.take read').filter fun c => c.targetIndex.toNat ∈ T).map
              (sourceBound s next)) := by
          congr 1
          funext d
          simp only [sourceBound, sameValidators]
        refine ⟨validators.trans sameValidators, sizes.trans sizeStep, ?_⟩
        have total := creditedAt_trans T (a := s) (b := raised) (c := state')
        rw [restBound] at credits
        have isDue : sourceBound s next c = source.effectiveBalance.toNat := by
          rw [bound]; simp [slashed, UInt64.not_lt.mp early]
        by_cases inT : c.targetIndex.toNat ∈ T
        · simp only [inT, ↓reduceIte] at step
          simp only [List.take_succ_cons, List.filter_cons, inT, decide_true, ↓reduceIte,
            List.map_cons, List.sum_cons, isDue]
          omega
        · simp only [inT, ↓reduceIte] at step
          simp only [List.take_succ_cons, List.filter_cons, inT, decide_false,
            Bool.false_eq_true, ↓reduceIte]
          omega

/-! ## The queue of a run from X, and the stake a pass can move -/

/-- The queue is the unread part of X's queue, then entries that are new since X.

Every new entry has a source whose exit was assigned after `e0`, the epoch of X. -/
private def Shape (L : List PendingConsolidation) (e0 : Epoch) (n : ℕ) {f : Fork}
    (z : BeaconState preset f) : Prop :=
  ∃ N : List PendingConsolidation, fundingSources z = L.drop n ++ N ∧
    ∀ c ∈ N, ∃ w, z.validators.data[c.sourceIndex.toNat]? = some w ∧
      e0 < w.exitEpoch ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH

/-- An assigned exit stays fixed, so its queue entry still has a source that exited after `e0`. -/
private theorem carry_source_exit {e0 : Epoch} {i : ℕ} {f g : Fork}
    {a : BeaconState preset f} {b : BeaconState preset g} (life : RegistryLifecycle a b)
    (source : ∃ w, a.validators.data[i]? = some w ∧
      e0 < w.exitEpoch ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    ∃ w, b.validators.data[i]? = some w ∧
      e0 < w.exitEpoch ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH := by
  obtain ⟨w, read, later, assigned⟩ := source
  obtain ⟨w', read', kept⟩ := life.validators i w read
  exact ⟨w', read', by rw [kept.exitEpoch assigned]; exact ⟨later, assigned⟩⟩

/-- A state of any fork with the same queue and a later life of its validators has the shape. -/
private theorem Shape.carry {L : List PendingConsolidation} {e0 : Epoch} {n : ℕ} {f g : Fork}
    {a : BeaconState preset f} {b : BeaconState preset g} (shape : Shape L e0 n a)
    (queue : fundingSources b = fundingSources a) (life : RegistryLifecycle a b) :
    Shape L e0 n b := by
  obtain ⟨N, eq, new⟩ := shape
  exact ⟨N, queue.trans eq, fun c member => carry_source_exit life (new c member)⟩

/-- A block that grows the queue keeps the shape. -/
private theorem Shape.grow {L : List PendingConsolidation} {e0 : Epoch} {n : ℕ} {f : Fork}
    {a b : BeaconState preset f} (electra : .pectra ≤ f) (shape : Shape L e0 n a)
    (grows : ConsolidationQueueRise.Appends a b) (life : RegistryLifecycle a b)
    (started : e0 ≤ getCurrentEpoch a) :
    Shape L e0 n b := by
  obtain ⟨N, eq, new⟩ := shape
  obtain ⟨added, queue, fresh, -⟩ := grows electra
  refine ⟨N ++ added, by rw [fundingSources_of_electra electra, queue,
    ← fundingSources_of_electra electra, eq, List.append_assoc], fun c member => ?_⟩
  rcases List.mem_append.mp member with old | recent
  · exact carry_source_exit life (new c old)
  · obtain ⟨w, read, later, assigned, -⟩ := fresh c recent
    exact ⟨w, read, UInt64.lt_of_le_of_lt started later, assigned⟩

/-- A pass that reads `r` entries moves the shape on by `r`. -/
private theorem Shape.pass {L : List PendingConsolidation} {e0 : Epoch} {n r : ℕ} {f : Fork}
    {a b : BeaconState preset f} (shape : Shape L e0 n a)
    (queue : fundingSources b = (fundingSources a).drop r) (life : RegistryLifecycle a b) :
    Shape L e0 (n + r) b := by
  obtain ⟨N, eq, new⟩ := shape
  refine ⟨N.drop (r - (L.length - n)), ?_, fun c member => ?_⟩
  · rw [queue, eq, List.drop_append, List.drop_drop]
    simp [List.length_drop]
  · exact carry_source_exit life (new c (List.mem_of_mem_drop member))

/-- The stake that X lets a pending consolidation move: the cap of its source at X.

It counts only a source that is unslashed at X and can withdraw by `high + 1`. -/
private def capBound (x : ForkedBeaconState preset) (high : ℕ) (c : PendingConsolidation) : ℕ :=
  match x.state.validators.data[c.sourceIndex.toNat]? with
  | some v =>
    if v.slashed = false ∧ v.withdrawableEpoch.toNat ≤ high + 1 then
      (maxEffectiveBalanceAtFork preset x.fork v).toNat
    else 0
  | none => 0

/-- A key that cannot switch to compounding credentials has a cap that does not rise. -/
private theorem withdrawalMax_le {f g : Fork} (hf : .pectra ≤ f) (hg : .pectra ≤ g)
    (caps : CapOrder preset) {v w : Validator}
    (frozen : hasCompoundingWithdrawalCredential w = true →
      hasCompoundingWithdrawalCredential v = true) :
    maxEffectiveBalanceAtFork preset f w ≤ maxEffectiveBalanceAtFork preset g v := by
  simp only [maxEffectiveBalanceAtFork, hf, hg, ↓reduceIte, getMaxEffectiveBalance]
  by_cases hw : hasCompoundingWithdrawalCredential w = true
  · simp [hw, frozen hw]
  · by_cases hv : hasCompoundingWithdrawalCredential v = true
    · simp only [hw, hv, Bool.false_eq_true, ↓reduceIte]
      exact caps.compounding
    · simp only [hw, hv, Bool.false_eq_true, ↓reduceIte]
      exact UInt64.le_refl _

/-- What a run from X, at a state `p` of the epoch pass, knows about the pending consolidations. -/
private structure PassFacts (x : ForkedBeaconState preset) (high : ℕ) {f : Fork}
    (p : BeaconState preset f) : Prop where
  electraX : .pectra ≤ x.fork
  electraP : .pectra ≤ f
  caps : CapOrder preset
  delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat
  within : high + 2 ≤ (getCurrentEpoch x.state).toNat +
    config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat
  life : RegistryLifecycle x.state p
  cap : Internal.CapStep config x.state p
  orderedX : PendingConsolidationsOrdered config (getCurrentEpoch x.state).toNat x.state
  keptX : ∀ (i : Nat) (v w : Validator), x.state.validators.data[i]? = some v →
    p.validators.data[i]? = some w → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      v.withdrawableEpoch ≤ w.withdrawableEpoch
  invariantP : PendingConsolidationInvariant config p
  cappedX : ∀ v ∈ x.state.validators.data,
    v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset x.fork v
  next : (getCurrentEpoch p).toNat + 1 ≤ high + 1
  nextNat : (getCurrentEpoch p + 1).toNat = (getCurrentEpoch p).toNat + 1

/-- An entry of X's queue, still queued at the pass, moves at most its cap at X. -/
private theorem old_entry_bound {x : ForkedBeaconState preset} {high : ℕ} {f : Fork}
    {p : BeaconState preset f} (facts : PassFacts (config := config) x high p)
    {c : PendingConsolidation}
    (inX : c ∈ (x.state.pendingConsolidations facts.electraX).data.toList)
    (inP : c ∈ (p.pendingConsolidations facts.electraP).data.toList) :
    sourceBound p (getCurrentEpoch p + 1) c ≤ capBound x high c := by
  obtain ⟨v, foundX, -, -, assignedX⟩ := (facts.orderedX.1 facts.electraX).2 c inX
  obtain ⟨wP, foundP', -, exitDelayP, -⟩ := (facts.invariantP facts.electraP).2 c inP
  obtain ⟨w, foundP, lifecycle⟩ := facts.life.validators _ v foundX
  obtain rfl : w = wP := Option.some.inj (foundP.symm.trans foundP')
  simp only [sourceBound, capBound, foundP, foundX]
  split
  · rename_i due
    have exitEq := lifecycle.exitEpoch assignedX
    have slashedX : v.slashed = false := by
      cases flag : v.slashed
      · rfl
      · have := ((facts.cap.withdrawal _ v w foundX foundP).1 flag assignedX).1
        rw [due.1] at this
        cases this
    have dueNat := UInt64.le_iff_toNat_le.mp due.2
    have withdrawX := UInt64.le_iff_toNat_le.mp (facts.keptX _ v w foundX foundP assignedX)
    rw [facts.nextNat] at dueNat
    have exitNat := congrArg UInt64.toNat exitEq
    have exitDelay : w.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
        w.withdrawableEpoch.toNat := exitDelayP
    have dueX : v.slashed = false ∧ v.withdrawableEpoch.toNat ≤ high + 1 :=
      ⟨slashedX, by have := facts.next; omega⟩
    simp only [dueX, and_self, ↓reduceIte]
    have capped : w.effectiveBalance ≤ maxEffectiveBalanceAtFork preset f w :=
      facts.cap.capped facts.cappedX w (Array.mem_of_getElem? foundP)
    have bounded := withdrawalMax_le facts.electraP facts.electraX facts.caps
      ((facts.cap.frozen _ v w foundX foundP assignedX).2.2)
    exact UInt64.le_iff_toNat_le.mp (UInt64.le_trans capped bounded)
  · exact Nat.zero_le _

/-- An entry that is new since X moves nothing at the pass.

Its source exits after X, so it withdraws after the run. -/
private theorem new_entry_zero {x : ForkedBeaconState preset} {high : ℕ} {f : Fork}
    {p : BeaconState preset f} (facts : PassFacts (config := config) x high p)
    {c : PendingConsolidation}
    (inP : c ∈ (p.pendingConsolidations facts.electraP).data.toList) {w : Validator}
    (foundW : p.validators.data[c.sourceIndex.toNat]? = some w)
    (fresh : getCurrentEpoch x.state < w.exitEpoch) :
    sourceBound p (getCurrentEpoch p + 1) c = 0 := by
  obtain ⟨w', found', -, exitDelay, -⟩ := (facts.invariantP facts.electraP).2 c inP
  obtain rfl : w' = w := Option.some.inj (found'.symm.trans foundW)
  have later := UInt64.lt_iff_toNat_lt.mp fresh
  simp only [sourceBound, foundW]
  split
  · rename_i due
    have dueNat := UInt64.le_iff_toNat_le.mp due.2
    rw [facts.nextNat] at dueNat
    have := facts.next
    have := facts.within
    have := facts.delay
    omega
  · rfl

/-- A pass, from a state with the shape, credits the targets in `T` at most the caps at X. -/
private theorem pass_step_targets {x : ForkedBeaconState preset} {high : ℕ} {f : Fork}
    -- The state `p` of the epoch pass has the facts that a run from X knows there.
    {p t : BeaconState preset f} {n : ℕ} (facts : PassFacts (config := config) x high p)
    -- The queue at `p` is X's queue past its first `n` entries, then entries that are new since X.
    (shape : Shape (x.state.pendingConsolidations facts.electraX).data.toList
      (getCurrentEpoch x.state) n p)
    -- The pass of the pending consolidations takes `p` to `t`.
    (computed : processPendingConsolidations p facts.electraP = .ok t) :
    -- For some count `r`, the queue at `t` has the shape past the first `n + r` entries of X's.
    ∃ r, Shape (x.state.pendingConsolidations facts.electraX).data.toList
        (getCurrentEpoch x.state) (n + r) t ∧
      -- Each validator of `p` stays at its index in `t`, with its assigned epochs unchanged.
      RegistryLifecycle p t ∧
      -- The credits to `T` are at most the caps at X of the entries read whose target is in `T`.
      ∀ T : Finset ℕ, creditedAt T p t ≤
        (((((x.state.pendingConsolidations facts.electraX).data.toList.drop n).take r).filter
          fun c => c.targetIndex.toNat ∈ T).map (capBound x high)).sum := by
  obtain ⟨-, passed, read, left, pass, suffix, out⟩ := processPendingConsolidations_eq computed
  have sameValidators := (processPendingConsolidations_kept computed).1
  have life : RegistryLifecycle p t := .of_data (congrArg (·.data) sameValidators)
  have queue : fundingSources t = (fundingSources p).drop read := by
    rw [fundingSources_of_electra facts.electraP, fundingSources_of_electra facts.electraP, out]
    simp only [suffix, Array.toList_extract, List.drop_eq_extract, Array.length_toList]
  refine ⟨read, shape.pass queue life, life, fun T => ?_⟩
  obtain ⟨-, -, credits⟩ :=
    pass_credits_le_targets (getCurrentEpoch p + 1) T _ pass
  rw [out]
  refine Nat.le_trans credits ?_
  obtain ⟨N, eq, new⟩ := shape
  rw [← fundingSources_of_electra facts.electraP, eq, List.take_append, List.filter_append,
    List.map_append, List.sum_append]
  have oldPart : (((((x.state.pendingConsolidations facts.electraX).data.toList.drop n).take
      read).filter fun c => c.targetIndex.toNat ∈ T).map
        (sourceBound p (getCurrentEpoch p + 1))).sum ≤
      (((((x.state.pendingConsolidations facts.electraX).data.toList.drop n).take
        read).filter fun c => c.targetIndex.toNat ∈ T).map (capBound x high)).sum := by
    apply List.sum_le_sum
    intro c member
    have inDrop := List.mem_of_mem_take (List.mem_of_mem_filter member)
    refine old_entry_bound facts (List.mem_of_mem_drop inDrop) ?_
    rw [← fundingSources_of_electra facts.electraP, eq]
    exact List.mem_append_left _ inDrop
  have newPart : (((N.take (read -
      ((x.state.pendingConsolidations facts.electraX).data.toList.drop n).length)).filter
        fun c => c.targetIndex.toNat ∈ T).map
        (sourceBound p (getCurrentEpoch p + 1))).sum = 0 := by
    apply List.sum_eq_zero
    intro m member
    obtain ⟨c, inTake, rfl⟩ := List.mem_map.mp member
    have inN := List.mem_of_mem_take (List.mem_of_mem_filter inTake)
    obtain ⟨w, foundW, fresh, -⟩ := new c inN
    refine new_entry_zero facts ?_ foundW fresh
    rw [← fundingSources_of_electra facts.electraP, eq]
    exact List.mem_append_right _ inN
  omega

/-- The upgrades of a step that end before PQ keep the shape of the queue. -/
private theorem upgrades_shape {L : List PendingConsolidation} {e0 : Epoch} {n : ℕ}
    {advanced last : ForkedBeaconState preset} (shape : Shape L e0 n advanced.state)
    (ok : processUpgrades config checks advanced = .ok last) (beforePq : last.fork < .pq) :
    Shape L e0 n last.state :=
  shape.carry (processUpgrades_fundingSources ok) (processUpgrades_induction_within
    (property := fun post => RegistryLifecycle advanced.state post.state)
    (fun before ok early => before.trans (registryLifecycle_upgradeNext ok early)) (.refl _) ok
    (.inl beforePq))

/-! ## The stages of an epoch -/

/-- The order of the pending consolidations of a state at its own epoch. -/
private abbrev OrderedAt {f : Fork} (config : Config) (s : BeaconState preset f) : Prop :=
  PendingConsolidationsOrdered config (getCurrentEpoch s).toNat s

/-- A stage other than the pass keeps the slot, the queue and the order, and the lifecycle. -/
private theorem stage_rel {f : Fork} {k : EpochStage}
    (notPass : k ≠ .pendingConsolidations) {a b : BeaconState preset f}
    (edge : EpochStage.Edge config checks k a b) :
    RegistryLifecycle a b ∧ b.slot = a.slot ∧ fundingSources b = fundingSources a ∧
      (OrderedAt config a → OrderedAt config b) :=
  ⟨edge.registryLifecycle, edge.slot_eq, edge.fundingSources_eq notPass,
    edge.pendingConsolidationsOrdered⟩

/-- The stages before the pass, from the cached state, keep what the pass reads. -/
private theorem prefix_rel {f : Fork} {stages : List EpochStage}
    (notPass : ∀ k ∈ stages, k ≠ .pendingConsolidations) {a b : BeaconState preset f}
    (trace : EpochTrace (EpochStage.action config checks) stages a b) :
    RegistryLifecycle a b ∧ b.slot = a.slot ∧ fundingSources b = fundingSources a ∧
      (OrderedAt config a → OrderedAt config b) := by
  apply trace.transport
    (fun a b : BeaconState preset f => RegistryLifecycle a b ∧ b.slot = a.slot ∧
      fundingSources b = fundingSources a ∧ (OrderedAt config a → OrderedAt config b))
    (fun _ => ⟨.refl _, rfl, rfl, id⟩)
    (fun one two => ⟨one.1.trans two.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1,
      two.2.2.2 ∘ one.2.2.2⟩)
  intro k member s t computed
  exact stage_rel (notPass k member) (EpochStage.action_cases.mp computed)

/-- The events that the replay of the rewards records are rewards, penalties or inactivity. -/
private theorem rewards_noConsolidations {f : Fork} {pre post : BalanceReplay preset f}
    (initial : ∀ e ∈ pre.2, e.source ≠ .consolidations)
    (ok : replayRewards (config := config) pre = .ok post) :
    ∀ e ∈ post.2, e.source ≠ .consolidations := by
  have record {pre post : BalanceReplay preset f} {source : BalanceSource}
      {limits : BeaconState preset f → Except TransitionError (Nat × Nat)}
      {action : BeaconState preset f → Except TransitionError (BeaconState preset f)}
      (notConsolidation : source ≠ .consolidations)
      (initial : ∀ e ∈ pre.2, e.source ≠ .consolidations)
      (ok : recordBalance source limits action pre = .ok post) :
      ∀ e ∈ post.2, e.source ≠ .consolidations := fun e member => by
    obtain ⟨_, _, _, _, events⟩ := recordBalance_single ok
    rcases PinDrift.Internal.mem_or_source_of_append events rfl member with old | new
    · exact initial e old
    · exact new ▸ notConsolidation
  exact replayRewards_induction (fun pre => ∀ e ∈ pre.2, e.source ≠ .consolidations)
    (fun prior ok => record (by decide) prior ok)
    (fun penalty prior ok => record (by rcases penalty with rfl | rfl <;> decide) prior ok)
    initial ok

/-- The queue of X. -/
private abbrev queueX (x : ForkedBeaconState preset) (h : .pectra ≤ x.fork) :
    List PendingConsolidation :=
  (x.state.pendingConsolidations h).data.toList

/-- A slot step moves the shape of the queue on, and credits the targets in `T` within the caps. -/
private theorem slot_step_targets {g x m last : ForkedBeaconState preset}
    -- The run `shared` goes from `g` to X, and the run `pre` from X to `m`.
    (shared : Run config checks g x) (pre : Run config checks x m)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- X is at or after Electra.
    (electra : .pectra ≤ x.fork)
    -- The epoch `high + 2` is at most the epoch of X plus the withdrawability delay.
    (high : ℕ) (within : high + 2 ≤ (getCurrentEpoch x.state).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The slot step takes `m` to `last`.
    (ok : advanceSlotAcross config checks m = .ok last)
    (beforePq : last.fork < .pq)
    -- The step ends at an epoch at most `high + 1`.
    (endEpoch : (getCurrentEpoch last.state).toNat ≤ high + 1) {n : ℕ}
    -- The queue at `m` is X's queue past its first `n` entries, then entries that are new since X.
    (shape : Shape (queueX x electra) (getCurrentEpoch x.state) n m.state) :
    -- For some count `r`, the queue at `last` has the shape past the first `n + r` entries of X's.
    ∃ r, Shape (queueX x electra) (getCurrentEpoch x.state) (n + r) last.state ∧
      -- Take the balance events of the step.
      ∀ {events : List (BalanceEvent preset)},
        (Step.slot ok : Step config checks m last).balanceEvents = .ok events →
        -- The consolidation credits to `T` are at most the caps of the read entries aimed at `T`.
        ∀ T : Finset ℕ,
          (T.sum fun i => ((events.filter (·.source = .consolidations)).map
            (PinDrift.Internal.keyCredit i)).sum) ≤
            (((((queueX x electra).drop n).take r).filter fun c => c.targetIndex.toNat ∈ T).map
              (capBound x high)).sum := by
  have mFork : .pectra ≤ m.fork := Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps)
  obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
  obtain ⟨crossings, crossingOk, -⟩ := upgradeBalanceReplay_bounded upgrades
  obtain ⟨run, afterEq⟩ := advanceSlot_steps slotOk
  have nextOk := run.liftedNextOk
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have shapeCached : Shape (queueX x electra) (getCurrentEpoch x.state) n run.cached := by
    rw [cachedEq]; exact shape
  obtain ⟨boundary, epochOk⟩ | ⟨boundary, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · obtain ⟨middle, updated, recorded, recordOk, updatedOk, -, balances, cutOk⟩ :=
      epochBalanceReplay_result_before run.cached run.epoched epochOk
    obtain ⟨reset, deposited, ⟨stages, rewardEvents, limit, rewardReplay, _⟩, depositedOk,
      consolidatedOk, recordedEq⟩ := funding_epoch_site cutOk recordOk
    have trace7 := stages.depositTrace depositedOk
    simp only [EpochStage.Edge, mFork, ↓reduceDIte] at consolidatedOk
    simp only [mFork, ↓reduceDIte] at recordedEq
    -- The facts about the run before the step.
    have mPq : m.fork < .pq := Nat.lt_of_le_of_lt (Step.slot ok).chainStep.fork_le beforePq
    have xPq : x.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps pre.chainSteps) mPq
    have lifeXM : RegistryLifecycle x.state m.state := pre.registryLifecycle (.inl mPq)
    have capXM := (Internal.CapStep.run pre caps).1
    have orderedM : OrderedAt config m.state :=
      (shared.append pre).pendingConsolidationsOrdered_of_lt_pq genesis delay mPq
    have orderedX := shared.pendingConsolidationsOrdered_of_lt_pq genesis delay
      xPq
    have cappedX := shared.effectiveBalance_capped genesis caps
    -- The cached state is the state of the step, up to its roots.
    have lifeMC : RegistryLifecycle m.state run.cached := .of_data (by rw [cachedEq])
    have slotMC : run.cached.slot = m.state.slot := by rw [cachedEq]
    have queueMC : fundingSources run.cached = fundingSources m.state := by rw [cachedEq]; rfl
    have orderedC : OrderedAt config run.cached := by rw [cachedEq]; exact orderedM
    have capMC : Internal.CapStep config m.state run.cached := by
      rw [cachedEq]; exact Internal.CapStep.data
    -- The stages up to the pass.
    obtain ⟨lifeCD, slotCD, queueCD, orderedCD⟩ := prefix_rel (by
      intro k member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact fun h => by cases h)
      trace7
    have capCD := Internal.CapStep.epochTrace trace7
    have epochD : getCurrentEpoch deposited = getCurrentEpoch m.state := by
      simp only [getCurrentEpoch, slotCD, slotMC]
    -- The epoch of the next state.
    have epochLast : (getCurrentEpoch last.state).toNat = (getCurrentEpoch m.state).toNat + 1 := by
      have advancedEpoch : getCurrentEpoch last.state = getCurrentEpoch
          run.result := by
        rw [← afterEq]
        exact congrArg (computeEpochAtSlot preset) (processUpgrades_slot upgrades)
      rw [advancedEpoch]
      have nextEpoch :=
        getCurrentEpoch_toNat run.result
      simp only at nextEpoch
      rw [nextEpoch, getCurrentEpoch_toNat m.state]
      exact nextSlot_epoch_of_boundary run.next_toNat boundary
    have nextBound : (getCurrentEpoch deposited).toNat + 1 ≤ high + 1 := by
      rw [epochD]; omega
    have nextNat :
        (getCurrentEpoch deposited + 1).toNat = (getCurrentEpoch deposited).toNat + 1 := by
      have fits := (getCurrentEpoch last.state).toNat_lt
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt]
      rw [epochD]; omega
    have facts : PassFacts (config := config) x high deposited :=
      { electraX := electra, electraP := mFork, caps := caps, delay := delay, within := within,
        life := lifeXM.trans (lifeMC.trans lifeCD), cap := capXM.trans (capMC.trans capCD),
        orderedX := orderedX,
        keptX := Run.withdrawableEpoch_mono_epoch pre electra (.inl mPq) run.cachedOk trace7,
        invariantP := (orderedCD orderedC).1, cappedX := cappedX,
        next := nextBound, nextNat := nextNat }
    have shapeD : Shape (queueX x electra) (getCurrentEpoch x.state) n deposited :=
      shapeCached.carry queueCD lifeCD
    obtain ⟨r, shapeMiddle, lifePM, credits⟩ := pass_step_targets facts shapeD consolidatedOk
    refine ⟨r, ?_, fun {events} replayed T => ?_⟩
    · obtain ⟨middle', paid, head, paidOk, rest⟩ := processEpoch_cut .payments epochOk
      rw [stagesBefore_payments] at head
      have tailTrace := EpochTrace.cons paidOk rest
      have midEq : middle' = middle := by
        have h1 : epochBeforePayments config checks run.cached = .ok middle' :=
          (epochBeforePayments_eq_run config checks run.cached).trans
            (EpochTrace.run_ok_iff.mpr head)
        rw [h1] at cutOk
        exact Except.ok.inj cutOk
      subst midEq
      obtain ⟨lifeTail, -, queueTail, -⟩ := prefix_rel
        (fun _ member => ne_of_mem_of_not_mem member (by decide)) tailTrace
      have shapeEpoched := shapeMiddle.carry queueTail lifeTail
      have shapeAdvanced : Shape (queueX x electra) (getCurrentEpoch x.state) (n + r)
          advanced := by
        rw [afterEq]
        exact shapeEpoched.carry rfl (.of_data rfl)
      exact upgrades_shape (advanced := ⟨m.fork, advanced⟩) shapeAdvanced upgrades beforePq
    · have eventsEq : events = recorded ++ crossings :=
        Except.ok.inj (replayed.symm.trans (Step.balanceEvents_epoch_slot ok
          run.cachedOk nextOk boundary recordOk slotOk crossingOk))
      have rewardsNo := rewards_noConsolidations (pre := (stages.scored, [])) (by simp) rewardReplay
      have f1 : rewardEvents.filter (fun e => decide (e.source = .consolidations)) = [] :=
        List.filter_eq_nil_iff.mpr fun e member => by simpa using rewardsNo e member
      have f2 : crossings.filter (fun e => decide (e.source = .consolidations)) = [] :=
        List.filter_eq_nil_iff.mpr fun e member => by
          simp [upgradeBalanceReplay_crossing crossingOk e member]
      rw [eventsEq, recordedEq]
      simp only [List.append_assoc, List.filter_append, f1, f2]
      simpa [List.filter_cons, creditedAt, PinDrift.Internal.keyCredit, actualBalanceAt] using
        credits T
  · refine ⟨0, ?_, fun {events} replayed T => ?_⟩
    · have shapeAdvanced : Shape (queueX x electra) (getCurrentEpoch x.state) (n + 0)
          advanced := by
        rw [afterEq, AdvanceSlotRun.result, same]
        exact shapeCached.carry rfl (.of_data rfl)
      exact upgrades_shape (advanced := ⟨m.fork, advanced⟩) shapeAdvanced upgrades beforePq
    · have eventsEq : events = crossings := by
        simpa [Step.balanceEvents, run.cachedOk, nextOk,
          boundary, slotOk, crossingOk, pure, Except.pure, bind, Except.bind] using replayed.symm
      subst eventsEq
      have none : (events.filter (·.source = .consolidations)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e member
        simp [upgradeBalanceReplay_crossing crossingOk e member]
      simp [none]

/-- A block keeps the shape of the queue: it only appends entries that are new since X. -/
private theorem block_step {f : Fork} {e0 : Epoch} {L : List PendingConsolidation} {n : ℕ}
    (electra : .pectra ≤ f)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {engine : ExecutionEngine preset f} {signed : SignedBeaconBlock preset f}
    {s t : BeaconState preset f}
    (ok : applySignedBlock config checks engine s signed true = .ok t)
    (started : e0 ≤ getCurrentEpoch s) (shape : Shape L e0 n s) : Shape L e0 n t := by
  obtain ⟨life, appends⟩ := ConsolidationQueueRise.applySignedBlock_appends delay ok
  exact shape.grow electra appends life started

/-- The consolidation credits of a run from X to the targets in `T` are within the caps. -/
private theorem run_credits_targets {g x y : ForkedBeaconState preset}
    -- The run `shared` goes to X from a genesis state `g` built from deposits.
    (shared : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- X is at or after Electra.
    (electra : .pectra ≤ x.fork) (high : ℕ)
    -- The epoch `high + 2` is at most the epoch of X plus the withdrawability delay.
    (within : high + 2 ≤ (getCurrentEpoch x.state).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The run `tail` goes from X to `y`.
    (tail : Run config checks x y)
    -- The run ends before Gloas, or at a fork at most that of X.
    (route : y.fork < .glamsterdam ∨ y.fork ≤ x.fork)
    -- The run ends before PQ.
    (beforePq : y.fork < .pq)
    -- The run ends at an epoch at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The run replays to `events`, from its steps that start at an epoch at most `high + 1`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    -- For some count `n`, the queue at `y` has the shape past the first `n` entries of X's.
    ∃ n, Shape (queueX x electra) (getCurrentEpoch x.state) n y.state ∧
      -- The consolidation credits to `T` are at most the caps of the read entries aimed at `T`.
      ∀ T : Finset ℕ,
        (T.sum fun i => ((events.filter (·.source = .consolidations)).map
          (PinDrift.Internal.keyCredit i)).sum) ≤
          ((((queueX x electra).take n).filter fun c => c.targetIndex.toNat ∈ T).map
            (capBound x high)).sum := by
  induction tail generalizing events with
  | nil =>
    cases replayed
    refine ⟨0, ⟨[], ?_, fun c member => by simp at member⟩, fun T => by simp⟩
    rw [fundingSources_of_electra electra]
    simp [queueX]
  | @snoc middle last pre step ih =>
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    have epochStep := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
    obtain ⟨n, shape, bound⟩ := ih
      (route.imp (Nat.lt_of_le_of_lt step.chainStep.fork_le) (Nat.le_trans step.chainStep.fork_le))
      (Nat.lt_of_le_of_lt step.chainStep.fork_le beforePq) (by omega) priorOk
    have inFork : .pectra ≤ middle.fork :=
      Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps)
    have started : getCurrentEpoch x.state ≤ getCurrentEpoch middle.state :=
      currentEpoch_le_of_chainSteps pre.chainSteps
    have growth : ∀ {r : ℕ} {T : Finset ℕ},
        ((((queueX x electra).take n).filter fun c => c.targetIndex.toNat ∈ T).map
          (capBound x high)).sum +
        (((((queueX x electra).drop n).take r).filter fun c => c.targetIndex.toNat ∈ T).map
          (capBound x high)).sum =
        ((((queueX x electra).take (n + r)).filter fun c => c.targetIndex.toNat ∈ T).map
          (capBound x high)).sum := by
      intro r T
      rw [List.take_add, List.filter_append, List.map_append, List.sum_append]
    have stepResult : ∃ r, Shape (queueX x electra) (getCurrentEpoch x.state) (n + r) last.state ∧
        ∀ {added : List (BalanceEvent preset)}, step.balanceEvents = .ok added → ∀ T : Finset ℕ,
          (T.sum fun i => ((added.filter (·.source = .consolidations)).map
            (PinDrift.Internal.keyCredit i)).sum) ≤
            (((((queueX x electra).drop n).take r).filter fun c => c.targetIndex.toNat ∈ T).map
              (capBound x high)).sum := by
      cases step with
      | block engine signed due ok =>
        refine ⟨0, block_step inFork (by omega) ok started shape, fun {added} addedOk T => ?_⟩
        have none : (added.filter (·.source = .consolidations)) = [] :=
          List.filter_eq_nil_iff.mpr fun e member => by
            simpa using PinDrift.Internal.blockStep_noConsolidations addedOk e member
        simp [none]
      | slot ok =>
        obtain ⟨r, shapeLast, credits⟩ := slot_step_targets shared pre genesis caps delay electra
          high within ok beforePq endEpoch shape
        exact ⟨r, shapeLast, fun {added} addedOk => credits addedOk⟩
    obtain ⟨r, shapeLast, credits⟩ := stepResult
    refine ⟨n + r, shapeLast, fun T => ?_⟩
    have bound := bound T
    by_cases selected : (getCurrentEpoch middle.state).toNat ≤ high + 1
    · simp only [selected, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
      obtain ⟨added, addedOk, rfl⟩ := rest
      have := credits addedOk T
      have growth' := growth (r := r) (T := T)
      simp only [List.filter_append, List.map_append, List.sum_append, Finset.sum_add_distrib]
      omega
    · simp only [selected, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at rest
      subst rest
      have growth' := growth (r := r) (T := T)
      omega

/-- The caps of the entries of a queue, as the caps of their sources that X lets move. -/
private theorem capBound_sum (x : ForkedBeaconState preset) (high : ℕ)
    (queue : List PendingConsolidation) :
    (queue.map (capBound x high)).sum =
      ((((queue.filterMap fun c => x.state.validators.data[c.sourceIndex.toNat]?).filter
        fun v => !v.slashed && decide (v.withdrawableEpoch.toNat ≤ high + 1)).map
          fun v => (maxEffectiveBalanceAtFork preset x.fork v).toNat).sum) := by
  induction queue with
  | nil => simp
  | cons c rest ih =>
    cases lookup : x.state.validators.data[c.sourceIndex.toNat]? with
    | none => simpa [capBound, lookup] using ih
    | some v =>
      by_cases due : v.slashed = false ∧ v.withdrawableEpoch.toNat ≤ high + 1
      · simp [capBound, lookup, due, ih]
      · have : ¬ (!v.slashed && decide (v.withdrawableEpoch.toNat ≤ high + 1)) = true := by
          simpa [Bool.not_eq_true'] using due
        simp [capBound, lookup, due, this, ih]

/-! ## Credits to exiting keys, by pass -/

/-- No deposit credits a key that is exited and not withdrawable at each deposit event of a run. -/
theorem Run.exiting_deposit_credit_zero_of_exited {x y : ForkedBeaconState preset}
    -- The run starts at or after Electra.
    (tail : Run config checks x y) (beforePq : y.fork < .pq) (electra : .pectra ≤ x.fork)
    (high : ℕ) {events : List (BalanceEvent preset)}
    -- The run replays to `events`, from its steps that start at an epoch at most `high + 1`.
    (replayed : tail.balanceEvents high = .ok events) (i : ℕ)
    -- Before each slot-step deposit, key `i` has an assigned exit and is not yet withdrawable.
    (exitedAt : ∀ {u w : ForkedBeaconState preset} (ok : advanceSlotAcross config checks u = .ok w),
      tail.Contains (Step.slot ok) → ∀ {es : List (BalanceEvent preset)},
        (Step.slot ok : Step config checks u w).balanceEvents = .ok es →
        ∀ e ∈ es, e.source = .deposits → ∃ v : Validator,
          e.before.state.validators.data[i]? = some v ∧ v.exitEpoch.toNat < 2 ^ 64 - 1 ∧
          (getCurrentEpoch e.before.state).toNat < v.withdrawableEpoch.toNat) :
    -- The deposits credit the key nothing; a block deposit raises no balance from Electra.
    ((events.filter (·.source = .deposits)).map (PinDrift.Internal.keyCredit i)).sum = 0 := by
  have located := (PinDrift.Internal.run_located tail beforePq electra high replayed).1
  apply List.sum_eq_zero
  intro n member
  obtain ⟨e, filtered, rfl⟩ := List.mem_map.mp member
  obtain ⟨inEvents, sourceEq⟩ := List.mem_filter.mp filtered
  simp only [decide_eq_true_eq] at sourceEq
  rcases located e inEvents sourceEq with unconditional | ⟨u, w, ok, es, contains, replayedEs,
      inStep, keeps⟩
  · have := unconditional i
    simp only [PinDrift.Internal.keyCredit]
    omega
  · obtain ⟨v, read, exited, held⟩ := exitedAt ok contains replayedEs e inStep sourceEq
    have same := keeps i v read exited held
    simp [PinDrift.Internal.keyCredit, actualBalanceAt, same]

/-- Deposits credit nothing to an assigned exit when the slot events keep its registry facts. -/
private theorem Run.exiting_deposit_credit_zero_of_kept {x y : ForkedBeaconState preset}
    -- A run `tail` leads from `x` to `y`.
    (tail : Run config checks x y) (beforePq : y.fork < .pq)
    -- The run starts at Electra or later.
    (electra : .pectra ≤ x.fork)
    (high : ℕ) {events : List (BalanceEvent preset)}
    -- The replay of `tail`, for the steps that start by epoch `high + 1`, gives `events`.
    (replayed : tail.balanceEvents high = .ok events)
    -- The facts below hold before each slot step's deposit event; block deposits raise no balance.
    (kept : ∀ {u w : ForkedBeaconState preset} (ok : advanceSlotAcross config checks u = .ok w),
      -- The slot step is in the run, and the event is one of its deposit events.
      tail.Contains (Step.slot ok) → ∀ {es : List (BalanceEvent preset)},
        (Step.slot ok : Step config checks u w).balanceEvents = .ok es →
        ∀ e ∈ es, e.source = .deposits →
          -- The registry lifecycle and the withdrawable-kept fact hold from the start to there.
          RegistryLifecycle x.state e.before.state ∧ WithdrawableKept x.state e.before.state ∧
          -- The epoch of the event's state precedes the run's last epoch.
          getCurrentEpoch e.before.state < getCurrentEpoch y.state)
    -- The registry at the start holds the validator `v` at the key `i`.
    (i : ℕ) (v : Validator) (found : x.state.validators.data[i]? = some v)
    -- The exit epoch is assigned, so it stays fixed and the withdrawable epoch can only rise.
    (exited : v.exitEpoch.toNat < 2 ^ 64 - 1)
    -- The key's withdrawable epoch is at least the run's end epoch.
    (held : (getCurrentEpoch y.state).toNat ≤ v.withdrawableEpoch.toNat) :
    -- The deposit credits of the key over the replayed events are 0.
    ((events.filter (·.source = .deposits)).map (PinDrift.Internal.keyCredit i)).sum = 0 :=
  PinDrift.Internal.Run.exiting_deposit_credit_zero_of_exited tail beforePq electra high replayed i
    (by
      intro u w ok contains es replayedEs e inStep sourceEq
      obtain ⟨life, withdrawal, epoch⟩ := kept ok contains replayedEs e inStep sourceEq
      obtain ⟨w, read, lifecycle⟩ := life.validators i v found
      have assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH := fun far => by
        rw [far] at exited
        exact absurd exited (Nat.lt_irrefl _)
      have sameExit := lifecycle.exitEpoch assigned
      have later := UInt64.le_iff_toNat_le.mp (withdrawal i v w found read assigned).1
      -- The event precedes the end, which the withdrawable epoch reaches.
      have now := UInt64.lt_iff_toNat_lt.mp epoch
      exact ⟨w, read, by rw [sameExit]; exact exited, by omega⟩)

/-- Deposits credit nothing to a key whose exit is assigned at the run's start. -/
theorem Run.exiting_deposit_credit_zero {x y : ForkedBeaconState preset}
    -- The run starts at a state with the state invariant.
    (holds : Invariant x.state)
    -- The run starts at or after Electra.
    (tail : Run config checks x y) (beforePq : y.fork < .pq) (electra : .pectra ≤ x.fork)
    (high : ℕ) {events : List (BalanceEvent preset)}
    -- The run replays to `events`, from its steps that start at an epoch at most `high + 1`.
    (replayed : tail.balanceEvents high = .ok events)
    -- At the start, the key `i` holds the validator `v`.
    (i : ℕ) (v : Validator) (found : x.state.validators.data[i]? = some v)
    -- The exit epoch of `v` is assigned.
    (exited : v.exitEpoch.toNat < 2 ^ 64 - 1)
    -- The withdrawable epoch of `v` is at least the run's end epoch.
    (held : (getCurrentEpoch y.state).toNat ≤ v.withdrawableEpoch.toNat) :
    -- The deposits credit the key nothing.
    ((events.filter (·.source = .deposits)).map (PinDrift.Internal.keyCredit i)).sum = 0 :=
  Run.exiting_deposit_credit_zero_of_kept tail beforePq electra high replayed
    (fun {_ _} ok contained {_} replayedEs e member source => by
      -- The contained slot ends no later in the fork order than the run.
      obtain ⟨-, post, -⟩ := Run.contains_split tail (Step.slot ok) contained
      have kept := PinDrift.Internal.Run.events_kept holds tail electra ok contained
        (Nat.lt_of_le_of_lt (fork_le_of_chainSteps post.chainSteps) beforePq)
        replayedEs e member source
      exact ⟨kept.1, kept.2.1, kept.2.2.1⟩)
    i v found exited held

/-- A step's deposits credit nothing to an input index with an assigned exit at the step's end.

That key's withdrawable epoch is at least the step's end epoch.

The step starts at or after Electra and ends before PQ. -/
private theorem Step.charge_deposit_credit_zero {a b : ForkedBeaconState preset}
    (step : Step config checks a b) (beforePq : b.fork < .pq) (electra : .pectra ≤ a.fork)
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events)
    (i : ℕ) (inside : i < a.state.validators.data.size) (w : Validator)
    (found : b.state.validators.data[i]? = some w) (exited : w.exitEpoch.toNat < 2 ^ 64 - 1)
    (held : (getCurrentEpoch b.state).toNat ≤ w.withdrawableEpoch.toNat) :
    ((events.filter (·.source = .deposits)).map (PinDrift.Internal.keyCredit i)).sum = 0 := by
  refine PinDrift.Internal.Run.exiting_deposit_credit_zero_of_exited (Run.nil.snoc step)
    beforePq electra (getCurrentEpoch b.state).toNat
    (DirectSafety.Apriori.Internal.single_balanceEvents step replayed) i ?_
  intro u w' ok contains es replayedEs e member source
  cases contains with
  | last =>
    -- The slot's deposits read the registry at its pending deposits, in the slot's input epoch.
    --
    -- The slot crosses into a later epoch, and its end keeps that input's exit fields.
    obtain ⟨kept, -, same, stay, crossed⟩ :=
      PinDrift.Internal.Step.deposit_input ok electra beforePq replayedEs e member source
    obtain ⟨v, readV⟩ : ∃ v, e.before.state.validators.data[i]? = some v :=
      ⟨_, Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le inside kept.life.size_le)⟩
    obtain ⟨w'', read, exit, wd⟩ := stay i v readV
    rw [found, Option.some.injEq] at read
    subst read
    refine ⟨v, readV, by rw [← exit]; exact exited, ?_⟩
    rw [same, ← wd]
    omega
  | earlier member _ => cases member

/-- Deposits credit nothing to an index whose key has an assigned exit after the first step. -/
theorem Run.charge_deposit_credit_zero {a b y : ForkedBeaconState preset}
    -- The run starts at a state with the state invariant.
    (holds : Invariant a.state)
    -- The run is `step` from `a` to `b`, then `post`.
    (step : Step config checks a b) (post : Run config checks b y) (beforePq : y.fork < .pq)
    -- The run starts at or after Electra.
    (electra : .pectra ≤ a.fork) (high : ℕ)
    {events : List (BalanceEvent preset)}
    -- The run replays to `events`, from steps that start by epoch `high + 1`, maybe not the first.
    (replayed : ((Run.nil.snoc step).append post).balanceEvents high = .ok events)
    -- The key `i` is in the registry of `a`.
    (i : ℕ) (inside : i < a.state.validators.data.size) (w : Validator)
    -- After the step, the key holds the validator `w`.
    (found : b.state.validators.data[i]? = some w)
    -- The exit epoch of `w` is assigned.
    (exited : w.exitEpoch.toNat < 2 ^ 64 - 1)
    -- The withdrawable epoch of `w` is at least the run's end epoch.
    (held : (getCurrentEpoch y.state).toNat ≤ w.withdrawableEpoch.toNat) :
    -- The deposits credit the key nothing.
    ((events.filter (·.source = .deposits)).map (PinDrift.Internal.keyCredit i)).sum = 0 := by
  obtain ⟨es, replayedS⟩ := step.balanceEvents_ok_any_fork
  obtain ⟨later, replayedP⟩ := post.balanceEvents_ok_any_fork high
  -- The rest of the run credits nothing, from the record at the first step's end.
  --
  -- The invariant crosses the first step.
  have second := PinDrift.Internal.Run.exiting_deposit_credit_zero
    ((Run.nil.snoc step).invariant holds) post beforePq
    (Nat.le_trans electra step.chainStep.fork_le) high replayedP i w found exited held
  by_cases counted : (getCurrentEpoch a.state).toNat ≤ high + 1
  · -- The replay keeps the first step, which credits nothing either.
    have one : (Run.nil.snoc step : Run config checks a b).balanceEvents high = .ok es := by
      simp [Run.balanceEvents, counted, replayedS, pure, Except.pure]
      rfl
    rw [DirectSafety.Apriori.Internal.balanceEvents_append _ _ high one replayedP] at replayed
    obtain rfl := Except.ok.inj replayed
    have heldB : (getCurrentEpoch b.state).toNat ≤ w.withdrawableEpoch.toNat :=
      Nat.le_trans (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps post.chainSteps))
        held
    have first := Step.charge_deposit_credit_zero step
      (Nat.lt_of_le_of_lt (fork_le_of_chainSteps post.chainSteps) beforePq) electra replayedS i
      inside w found exited heldB
    simp only [List.filter_append, List.map_append, List.sum_append]
    omega
  · -- The replay drops the first step, so only the rest of the run counts.
    have one : (Run.nil.snoc step : Run config checks a b).balanceEvents high = .ok [] := by
      simp [Run.balanceEvents, counted, pure, Except.pure]
      rfl
    rw [DirectSafety.Apriori.Internal.balanceEvents_append _ _ high one replayedP] at replayed
    obtain rfl := Except.ok.inj replayed
    simpa using second

/-- The consolidation credits to the keys in `T` along the run are within caps at X. -/
theorem Run.consolidation_credits_le_X_targets {g x y : ForkedBeaconState preset}
    -- The run `shared` goes to X from a genesis state `g` built from deposits.
    (shared : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The run `tail` goes from X to `y`, and X is at or after Electra.
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork)
    -- The run ends before Gloas, or at a fork at most that of X.
    (route : y.fork < .glamsterdam ∨ y.fork ≤ x.fork) (beforePq : y.fork < .pq)
    (high : ℕ) {events : List (BalanceEvent preset)}
    -- The run replays to `events`, from its steps that start at an epoch at most `high + 1`.
    (replayed : tail.balanceEvents high = .ok events)
    -- The run ends at an epoch at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The epoch `high + 2` is at most the epoch of X plus the withdrawability delay.
    (withinDelay : high + 2 ≤
      (getCurrentEpoch x.state).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The withdrawability delay is positive, and `T` is a set of keys.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) (T : Finset ℕ) :
    -- Each entry credits only its target, so the credits to `T` fit the entries aimed at `T`.
    (T.sum fun i => ((events.filter (·.source = .consolidations)).map (PinDrift.Internal.keyCredit
      i)).sum) ≤
      -- The bound adds the caps at X of the due sources of X's queue entries aimed at `T`.
      ((((((x.state.pendingConsolidations electra).data.toList.filter fun c =>
          c.targetIndex.toNat ∈ T).filterMap fun c =>
        x.state.validators.data[c.sourceIndex.toNat]?).filter fun v =>
          !v.slashed && decide (v.withdrawableEpoch.toNat ≤ high + 1)).map fun v =>
            (maxEffectiveBalanceAtFork preset x.fork v).toNat).sum) := by
  obtain ⟨n, -, bound⟩ := run_credits_targets shared genesis caps delay electra high withinDelay
    tail route beforePq endEpoch replayed
  rw [← capBound_sum]
  refine Nat.le_trans (bound T) ?_
  have split := List.take_append_drop n (x.state.pendingConsolidations electra).data.toList
  conv_rhs => rw [← split, List.filter_append, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

/-! ## An exit assigned along a run has a departure charge -/

/-- Along a run before PQ, a validator can gain an exit epoch only through a departure charge.

The charge is at that exit epoch. -/
theorem Run.charge_of_exit {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (beforePq : y.fork < .pq)
    (i : ℕ) (unset : ∀ v, x.state.validators.data[i]? = some v → v.exitEpoch = FAR_FUTURE_EPOCH)
    (v : Validator) (found : y.state.validators.data[i]? = some v)
    (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    ∃ c ∈ tail.departureCharges, c.index = i ∧ c.epoch = v.exitEpoch.toNat := by
  cases initial : x.state.validators.data[i]? with
  | some w =>
    exact tail.departure_charge_of_assigned i w v initial found (unset w initial) assigned
      (.inl beforePq)
  | none =>
    obtain ⟨m, n, pre, step, post, rfl, absent, arrived⟩ := Run.split_at_flip tail
      (fun z => i < z.state.validators.data.size)
      (Nat.not_lt.mpr (Array.getElem?_eq_none_iff.mp initial))
      (Array.getElem?_eq_some_iff.mp found).1
    have read := Array.getElem?_eq_getElem arrived
    have pending := (step.new_validators_unassigned
      (Nat.lt_of_le_of_lt (fork_le_of_chainSteps post.chainSteps) beforePq) i _
      (Nat.le_of_not_lt absent) read).2
    obtain ⟨c, member, index, epoch⟩ :=
      post.departure_charge_of_assigned i _ v read found pending assigned (.inl beforePq)
    exact ⟨c, by rw [Run.departureCharges_append]; exact List.mem_append_right _ member, index,
      epoch⟩

/-! ## The floor path of a new key's effective balance -/

/-! ## A potential that retains a decreasing floor -/

/-- One epoch keeps the fraction of the potential that the floor keeps, up to a rounding error. -/
private theorem chain_step (φ0 φj φj1 d0 dj dj1 e j : ℕ)
    -- The floor `φj` is positive.
    (pos : 0 < φj)
    -- The floor never rises: the next floor `φj1` is at most `φj`.
    (anti : φj1 ≤ φj)
    -- The start `φ0` of the floor is at most three halves of `φj`.
    (band : 2 * φ0 ≤ 3 * φj)
    -- After `j` epochs, `dj` is at least `d0` scaled by `φj / φ0`, less `3 e j / 2` over `φ0`.
    (ih : 2 * d0 * φj ≤ 2 * dj * φ0 + 3 * e * j)
    -- The potential `dj` keeps the fraction `φj1 / φj` of itself, less the error `e`.
    (step : dj * φj1 ≤ dj1 * φj + e) :
    -- So `dj1` is at least `d0` scaled by `φj1 / φ0`, less `3 e (j + 1) / 2` over `φ0`.
    2 * d0 * φj1 ≤ 2 * dj1 * φ0 + 3 * e * (j + 1) := by
  refine Nat.le_of_mul_le_mul_right ?_ pos
  calc 2 * d0 * φj1 * φj = (2 * d0 * φj) * φj1 := by ring
    _ ≤ (2 * dj * φ0 + 3 * e * j) * φj1 := Nat.mul_le_mul_right _ ih
    _ = 2 * φ0 * (dj * φj1) + 3 * e * j * φj1 := by ring
    _ ≤ 2 * φ0 * (dj1 * φj + e) + 3 * e * j * φj := by
        apply Nat.add_le_add
        · exact Nat.mul_le_mul_left _ step
        · exact Nat.mul_le_mul_left _ anti
    _ = 2 * dj1 * φ0 * φj + 2 * φ0 * e + 3 * e * j * φj := by ring
    _ ≤ 2 * dj1 * φ0 * φj + 3 * φj * e + 3 * e * j * φj := by
        have := Nat.mul_le_mul_right e band
        omega
    _ = (2 * dj1 * φ0 + 3 * e * (j + 1)) * φj := by ring

/-! ## One epoch of a key against the floor path -/

/-- The effective balance `EB` is within the band above the least of the balance and the cap.

The least of the balance and `K` is at most the least of the balance and the cap. -/
private theorem eb_le_min_band (b' cap K band EB : ℕ) (hcap : K ≤ cap)
    (hyst : EB ≤ b' + band) (hcapEB : EB ≤ cap) :
    EB ≤ min b' cap + band ∧ min b' K ≤ min b' cap := by
  refine ⟨?_, min_le_min_left _ hcap⟩
  rcases le_total b' cap with h | h
  · rw [min_eq_left h]
    exact hyst
  · rw [min_eq_right h]
    omega

/-- An epoch that starts at or above `K` keeps the potential, since the floor only falls. -/
private theorem big_arith (c K band X φt φt1 : ℕ) (hc : c ≤ K) (hφ : φt1 ≤ φt) :
    (c + band) * φt1 ≤ (K + band) * φt + (K + band) + X * φt := by
  have := Nat.mul_le_mul (Nat.add_le_add_right hc band) hφ
  omega

/-- One epoch of a key keeps the fraction of its potential that the floor keeps. -/
private theorem step_arith (b' b cap K band pass X φt φt1 pen EB : ℕ)
    -- The level `K` is at most the cap.
    (hcap : K ≤ cap)
    -- The epoch loses at most its pass.
    (seg : min b' cap ≤ b + pass + X)
    -- The pass is charged at the effective balance `EB`, within the band above the balance.
    (hyst : EB ≤ b' + band)
    -- That effective balance is at most the cap.
    (hcapEB : EB ≤ cap)
    -- The pass rate is at most `EB * (pen + 1) / φt`.
    (pr : pass * φt ≤ EB * (pen + 1))
    -- Here `φt = φt1 + pen` is the floor before the epoch, and `φt1` the floor after it.
    (ph : φt = φt1 + pen)
    -- The floor after the epoch is at least 1.
    (hφ : 1 ≤ φt1) :
    -- The potential before, the least of `b'` and `K` plus the downward band, is scaled by `φt1`.
    (min b' K + band) * φt1 ≤
      -- It is at most the potential after times `φt`, plus `K + band` of rounding, plus `X φt`.
      (min b K + band) * φt + (K + band) + X * φt := by
  obtain ⟨hEB, hcle⟩ := eb_le_min_band b' cap K band EB hcap hyst hcapEB
  set C := min b' cap with hC
  -- the key's balance after the epoch, scaled
  have bound : C * φt ≤ b * φt + (C + band) * (pen + 1) + X * φt := by
    have h1 : C * φt ≤ (b + pass + X) * φt := Nat.mul_le_mul_right _ seg
    have h2 : pass * φt ≤ (C + band) * (pen + 1) :=
      pr.trans (Nat.mul_le_mul_right _ hEB)
    linarith only [h1, h2]
  by_cases big : K ≤ b
  · rw [min_eq_right big]
    exact big_arith _ _ _ _ _ _ (min_le_right _ _) (by omega)
  · have small : b < K := Nat.lt_of_not_ge big
    have : min b K = b := min_eq_left small.le
    rw [this]
    -- c ≤ C, and the bound on C·φt1
    set c := min b' K with hc
    have hcK : c ≤ K := min_le_right _ _
    have key : C * φt ≤ b * φt + (C + band) * (pen + 1) + X * φt := bound
    -- (C + band) * (pen + 1) = (C + band) * pen + (C + band)
    have e1 : (C + band) * (pen + 1) = (C + band) * pen + (C + band) := by ring
    -- C * φt - (C+band) pen = C * φt1 - band * pen
    have e2 : C * φt = C * φt1 + C * pen := by rw [ph]; ring
    have lower : (C + band) * φt1 ≤ (b + band) * φt + (C + band) + X * φt := by
      rw [ph] at key ⊢
      linarith only [key]
    -- replace C by c: C could exceed K, then use the shape of the loss
    by_cases cK : C ≤ K
    · have hcC : c = C := le_antisymm hcle (le_min (min_le_left _ _) cK)
      rw [hcC]
      have : (C + band) ≤ (K + band) := by omega
      omega
    · have above : K < C := Nat.lt_of_not_ge cK
      have h3 : C * φt1 ≤ b * φt + C + band * (pen + 1) + X * φt := by
        rw [ph] at key ⊢
        linarith only [key]
      have h4 : K * φt1 + C ≤ C * φt1 + K := by
        have : K * (φt1 - 1) ≤ C * (φt1 - 1) := Nat.mul_le_mul_right _ above.le
        have e1 : K * (φt1 - 1) + K = K * φt1 := by
          have := Nat.mul_le_mul_left K hφ
          rw [Nat.mul_sub]; omega
        have e2 : C * (φt1 - 1) + C = C * φt1 := by
          have := Nat.mul_le_mul_left C hφ
          rw [Nat.mul_sub]; omega
        omega
      have h5 : (c + band) * φt1 ≤ (K + band) * φt1 := Nat.mul_le_mul_right _ (by omega)
      rw [ph] at h3 ⊢
      linarith only [h3, h4, h5]

/-- One epoch of a key, with the initial penalty of a slashing in it. -/
private theorem step_arith_slash (b' b cap K band pass X sl Q Bq φt φt1 pen EB : ℕ)
    -- The bound `K` is at most the cap.
    (hcap : K ≤ cap)
    -- The quotient `Q` is at least 2.
    (hQ : 2 ≤ Q)
    -- The charge `Bq` of a slashing satisfies `K + band ≤ Q * Bq`.
    (hB : K + band ≤ Q * Bq)
    -- The epoch loses at most its pass, the debits `X` and the slashing penalty `sl`.
    (seg : min b' cap ≤ b + pass + X + sl)
    -- The penalty is at most `EB / Q`.
    (hsl : Q * sl ≤ EB)
    -- The effective balance `EB` is at most the balance at the epoch's start plus the band.
    (hyst : EB ≤ b' + band)
    -- The effective balance `EB` is at most the cap.
    (hcapEB : EB ≤ cap)
    -- The pass is at most `EB * (pen + 1) / φt`.
    (pr : pass * φt ≤ EB * (pen + 1))
    -- Here `φt = φt1 + pen` is the floor before the epoch, and `φt1` the floor after it.
    (ph : φt = φt1 + pen)
    -- The floor after the epoch is at least `6 Q`.
    (hφ : 6 * Q ≤ φt1)
    -- The floor before the epoch is at most three halves of the floor after it.
    (hband : 2 * φt ≤ 3 * φt1) :
    -- The potential, the least of the balance and `K` plus the band, keeps the floor's fraction.
    (min b' K + band) * φt1 ≤
      -- The error is `K + band`, plus `X` and the charge `Bq` of a slashing, both times `φt`.
      (min b K + band) * φt + (K + band) + (X + (if sl = 0 then 0 else Bq)) * φt := by
  by_cases noSlash : sl = 0
  · subst noSlash
    simp only [ite_true, Nat.add_zero, Nat.add_zero] at seg ⊢
    have := step_arith b' b cap K band pass X φt φt1 pen EB hcap (by simpa using seg) hyst
      hcapEB pr ph (by omega)
    simpa using this
  · simp only [noSlash, ite_false]
    obtain ⟨hEB, hcle⟩ := eb_le_min_band b' cap K band EB hcap hyst hcapEB
    set C := min b' cap with hC
    by_cases cK : C ≤ K
    · -- the penalty is at most `Bq`, and the case is that without slashing
      have slB : sl ≤ Bq := by
        have : Q * sl ≤ Q * Bq := by omega
        exact Nat.le_of_mul_le_mul_left this (by omega)
      have := step_arith b' b cap K band pass (X + sl) φt φt1 pen EB hcap
        (by omega) hyst hcapEB pr ph (by omega)
      have h2 : (X + sl) * φt ≤ (X + Bq) * φt := Nat.mul_le_mul_right _ (by omega)
      omega
    · have above : K < C := Nat.lt_of_not_ge cK
      by_cases big : K ≤ b
      · rw [min_eq_right big]
        exact big_arith _ _ _ _ _ _ (min_le_right _ _) (by omega)
      · have small : b < K := Nat.lt_of_not_ge big
        have : min b K = b := min_eq_left small.le
        rw [this]
        have hc : min b' K ≤ K := min_le_right _ _
        obtain ⟨h, hh⟩ : ∃ h, Q * φt1 = h + Q + φt := by
          refine ⟨Q * φt1 - Q - φt, ?_⟩
          have hm1 : 2 * φt1 ≤ Q * φt1 := Nat.mul_le_mul_right φt1 hQ
          have hm2 : Q * 6 ≤ Q * φt1 := Nat.mul_le_mul_left Q (by omega)
          have : Q * φt1 ≥ Q + φt := by linarith only [hQ, hφ, hband, hm1, hm2]
          omega
        have h1 : Q * C * φt ≤ Q * b * φt + Q * (C + band) * (pen + 1) + Q * X * φt +
            (C + band) * φt := by
          have a1 : C * φt ≤ (b + pass + X + sl) * φt := Nat.mul_le_mul_right _ seg
          have a2 : pass * φt ≤ (C + band) * (pen + 1) := pr.trans (Nat.mul_le_mul_right _ hEB)
          have a3 : Q * sl ≤ C + band := hsl.trans hEB
          have a4 : Q * (sl * φt) ≤ (C + band) * φt := by
            rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ a3
          have a5 : Q * (pass * φt) ≤ Q * ((C + band) * (pen + 1)) := Nat.mul_le_mul_left _ a2
          have a6 : Q * (C * φt) ≤ Q * ((b + pass + X + sl) * φt) := Nat.mul_le_mul_left _ a1
          have a7 : Q * ((b + pass + X + sl) * φt) =
              Q * (b * φt) + Q * (pass * φt) + Q * (X * φt) + Q * (sl * φt) := by ring
          have a8 : Q * C * φt = Q * (C * φt) := by ring
          have a9 : Q * b * φt = Q * (b * φt) := by ring
          have a10 : Q * (C + band) * (pen + 1) = Q * ((C + band) * (pen + 1)) := by ring
          have a11 : Q * X * φt = Q * (X * φt) := by ring
          rw [a8, a9, a10, a11]
          omega
        have e1 : Q * C * φt = Q * C * φt1 + Q * C * pen := by rw [ph]; ring
        have e2 : Q * (C + band) * (pen + 1) =
            Q * C * pen + Q * C + Q * band * pen + Q * band := by ring
        have e3 : C * (Q * φt1) = C * h + C * Q + C * φt := by rw [hh]; ring
        have e4 : (C + band) * φt = C * φt + band * φt := by ring
        have hC : C * h ≤ Q * b * φt + Q * band * pen + Q * band + Q * X * φt + band * φt := by
          linarith [h1, e1, e2, e3, e4]
        have h2 : K * h ≤ C * h := Nat.mul_le_mul_right _ above.le
        have e5 : K * (Q * φt1) = K * h + K * Q + K * φt := by rw [hh]; ring
        have e6 : Q * band * φt = Q * band * φt1 + Q * band * pen := by rw [ph]; ring
        have h3 : Q * K * φt1 + Q * band * φt1 ≤
            Q * b * φt + Q * band * φt + Q * (K + band) + Q * X * φt + (K + band) * φt := by
          have e7 : (K + band) * φt = K * φt + band * φt := by ring
          have e8 : Q * (K + band) = Q * K + Q * band := by ring
          linarith [hC, h2, e5, e6, e7, e8]
        have h4 : (K + band) * φt ≤ Q * Bq * φt := Nat.mul_le_mul_right _ hB
        have h5 : (min b' K + band) * φt1 ≤ (K + band) * φt1 := Nat.mul_le_mul_right _ (by omega)
        have h6 : Q * ((K + band) * φt1) ≤
            Q * ((b + band) * φt + (K + band) + (X + Bq) * φt) := by
          have e9 : Q * ((K + band) * φt1) = Q * K * φt1 + Q * band * φt1 := by ring
          have e10 : Q * ((b + band) * φt + (K + band) + (X + Bq) * φt) =
              Q * b * φt + Q * band * φt + Q * (K + band) + Q * X * φt + Q * Bq * φt := by ring
          rw [e9, e10]
          omega
        have h7 := Nat.le_of_mul_le_mul_left h6 (by omega)
        omega

/-! ## The state before a new key is scheduled -/

/-- A key that is activated by the end of a run is scheduled two epochs before its activation.

The run must not cross into PQ, whose upgrade exits each unregistered validator at the fork epoch.
-/
theorem Run.start_state {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (within : PqUncrossed x.fork y.fork)
    -- The seed lookahead is at least three epochs, so activity is fixed three epochs ahead.
    (window : preset.SeedLookaheadAtLeastThree) (i : ℕ)
    -- The key is not active by the epoch after the start of the run.
    (pending : ∀ v, x.state.validators.data[i]? = some v →
      (getCurrentEpoch x.state).toNat + 1 < v.activationEpoch.toNat)
    -- At the end the key has an assigned activation epoch, at most the end's epoch.
    (activated : ∃ vy, y.state.validators.data[i]? = some vy ∧
      -- At `z` the key already holds its activation epoch `A`, so its activity up to `A` is fixed.
      vy.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ vy.activationEpoch ≤ getCurrentEpoch y.state)
    -- The key may have exited, so long as its activation is before its exit.
    (ordered : ∀ vy, y.state.validators.data[i]? = some vy →
      vy.activationEpoch.toNat < vy.exitEpoch.toNat) :
    -- Some state `z` splits the run into `pre` and `post`.
    ∃ (z : ForkedBeaconState preset) (pre : Run config checks x z) (post : Run config checks z y)
      -- At `z` the key holds the validator `v0`.
      (v0 vy : Validator), tail = pre.append post ∧ z.state.validators.data[i]? = some v0 ∧
      -- At the end the key holds the validator `vy`.
      y.state.validators.data[i]? = some vy ∧ v0.activationEpoch = vy.activationEpoch ∧
      -- The epoch of `z` is two epochs before `A`.
      (getCurrentEpoch z.state).toNat + 2 = vy.activationEpoch.toNat ∧
      -- The epoch `A` is at most the epoch of the end.
      vy.activationEpoch.toNat ≤ (getCurrentEpoch y.state).toNat := by
  obtain ⟨vy, foundY, -, activeY⟩ := activated
  have lowY := UInt64.le_iff_toNat_le.mp activeY
  have highY := ordered vy foundY
  have exitBound := vy.exitEpoch.toNat_lt
  have fixedWindow : 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := window
  -- Activity at the epoch `A` of the key, as the end state reads it.
  have activeAtA : isActiveAt y.state vy.activationEpoch i = true := by
    refine isActiveAt_eq_true_iff.mpr ⟨vy, foundY, ?_⟩
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨UInt64.le_refl _, UInt64.lt_iff_toNat_lt.mpr highY⟩
  have kept (h : ForkedBeaconState preset) (run : Run config checks h y)
      (hWithin : PqUncrossed h.fork y.fork)
      (le : vy.activationEpoch.toNat ≤ (getCurrentEpoch h.state).toNat +
        preset.MAX_SEED_LOOKAHEAD.toNat) :
      isActiveAt h.state vy.activationEpoch i = true := by
    have bound : vy.activationEpoch ≤ activityFixedEpoch h.state := by
      rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
      omega
    rw [← activeKept_of_chainSteps run.chainSteps hWithin _ bound]
    exact activeAtA
  -- The key is not active by the epoch after the start of the run.
  have later : (getCurrentEpoch x.state).toNat + 1 < vy.activationEpoch.toNat := by
    by_contra early
    have atX := kept x tail within (by omega)
    obtain ⟨vx, foundX, activeX⟩ := isActiveAt_eq_true_iff.mp atX
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activeX
    have := pending vx foundX
    have := UInt64.le_iff_toNat_le.mp activeX.1
    omega
  have startEpoch := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  obtain ⟨z, pre, post, epoch, split⟩ :=
    Run.exists_epoch_split tail (vy.activationEpoch.toNat - 2) (by omega) (by omega)
  have zWithin := (within_pq_split (fork_le_of_chainSteps pre.chainSteps)
    (fork_le_of_chainSteps post.chainSteps) within).2
  have atZ := kept z post zWithin (by omega)
  obtain ⟨v0, foundZ, activeZ⟩ := isActiveAt_eq_true_iff.mp atZ
  have assigned := Consensus.Internal.assigned_of_active activeZ
  obtain ⟨w, foundW, life⟩ := (post.registryLifecycle zWithin).validators i v0 foundZ
  have same : w = vy := Option.some.inj (foundW.symm.trans foundY)
  subst same
  exact ⟨z, pre, post, v0, w, split, foundZ, foundY, (life.activationEpoch assigned).symm,
    by omega, lowY⟩

/-! ## The pass rate against the floor path -/

section FloorPath

open DirectSafety.Apriori

/-- The base-reward part of the pass rate fits the base-reward part of the floor's penalty.

The pass reads the root of a total at least that of the floor.

The floor's penalty is read at a weight at least the floor.

The constants satisfy `a * d + b * d ≤ c * b`, which leaves room for the rounding. -/
private theorem pass_first (a b c d BRF EB φ w s T : ℕ) (hb : 0 < b) (hd : 0 < d) (hs : 0 < s)
    (sT : s ≤ T) (sφ : s ≤ φ) (hw : φ ≤ w) (hBRF : 1 ≤ BRF) (ratio : a * d + b * d ≤ c * b) :
    a * BRF * EB / (b * T) * φ ≤ EB * (c * BRF * w / (d * s)) := by
  set Q1 := a * BRF * EB / (b * T) with hQ1
  set P := c * BRF * w / (d * s) with hP
  have h1 : Q1 * (b * T) ≤ a * BRF * EB := Nat.div_mul_le_self _ _
  have h2 : c * BRF * w < (P + 1) * (d * s) := by
    have := Nat.lt_mul_div_succ (c * BRF * w) (Nat.mul_pos hd hs)
    rw [← hP] at this
    linarith
  have step1 : Q1 * φ * (b * d * s) ≤ a * d * BRF * EB * φ := by
    calc Q1 * φ * (b * d * s) = (Q1 * (b * s)) * φ * d := by ring
      _ ≤ (Q1 * (b * T)) * φ * d := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sT)
      _ ≤ (a * BRF * EB) * φ * d := by
          apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_right _ h1
      _ = a * d * BRF * EB * φ := by ring
  have step2 : b * EB * (d * s) ≤ b * d * BRF * EB * φ := by
    have : d * s ≤ d * (BRF * φ) :=
      Nat.mul_le_mul_left _ (sφ.trans (Nat.le_mul_of_pos_left _ hBRF))
    calc b * EB * (d * s) ≤ b * EB * (d * (BRF * φ)) := Nat.mul_le_mul_left _ this
      _ = b * d * BRF * EB * φ := by ring
  have step3 : (a * d + b * d) * BRF * EB * φ ≤ b * EB * (c * BRF * w) := by
    calc (a * d + b * d) * BRF * EB * φ ≤ (c * b) * BRF * EB * φ := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right
          exact ratio
      _ ≤ (c * b) * BRF * EB * w := Nat.mul_le_mul_left _ hw
      _ = b * EB * (c * BRF * w) := by ring
  have step4 : b * EB * (c * BRF * w) ≤ b * EB * (P * (d * s)) + b * EB * (d * s) := by
    have : c * BRF * w ≤ P * (d * s) + d * s := by linarith
    calc b * EB * (c * BRF * w) ≤ b * EB * (P * (d * s) + d * s) := Nat.mul_le_mul_left _ this
      _ = b * EB * (P * (d * s)) + b * EB * (d * s) := by ring
  have key : Q1 * φ * (b * d * s) ≤ EB * P * (b * d * s) := by
    have e : (a * d + b * d) * BRF * EB * φ = a * d * BRF * EB * φ + b * d * BRF * EB * φ := by ring
    have e2 : b * EB * (P * (d * s)) = EB * P * (b * d * s) := by ring
    omega
  exact Nat.le_of_mul_le_mul_right key (Nat.mul_pos (Nat.mul_pos hb hd) hs)

/-- The leak part of the pass rate fits the leak part of the floor's penalty.

The divisor of the penalty is at most the divisor of the pass.

The score of the pass is at most that of the penalty, and the rounding costs one. -/
private theorem pass_second (bias IPQ IPD EB score S' φ w : ℕ) (hIPD : 0 < IPD)
    (div : IPD ≤ bias * IPQ) (sc : score + bias ≤ S') (hw : φ ≤ w) :
    EB * (score + bias) / (bias * IPQ) * φ ≤ EB * (w * S' / IPD + 1) := by
  set Q2 := EB * (score + bias) / (bias * IPQ) with hQ2
  set R := w * S' / IPD with hR
  have h0 : Q2 ≤ EB * (score + bias) / IPD := Nat.div_le_div_left div hIPD
  have h1 : (EB * (score + bias) / IPD) * IPD ≤ EB * (score + bias) := Nat.div_mul_le_self _ _
  have h2 : w * S' < (R + 1) * IPD := by
    have := Nat.lt_mul_div_succ (w * S') hIPD
    rw [← hR] at this
    linarith
  have key : Q2 * φ * IPD ≤ EB * (R + 1) * IPD := by
    calc Q2 * φ * IPD ≤ (EB * (score + bias) / IPD) * φ * IPD :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h0)
      _ = ((EB * (score + bias) / IPD) * IPD) * φ := by ring
      _ ≤ (EB * (score + bias)) * φ := Nat.mul_le_mul_right _ h1
      _ ≤ (EB * S') * w := Nat.mul_le_mul (Nat.mul_le_mul_left _ sc) hw
      _ = EB * (w * S') := by ring
      _ ≤ EB * ((R + 1) * IPD) := Nat.mul_le_mul_left _ h2.le
      _ = EB * (R + 1) * IPD := by ring
  exact Nat.le_of_mul_le_mul_right key hIPD

/-- The floor path falls by the penalty of its epoch. -/
private theorem floor_succ {gloas : Bool} (x : ForkedBeaconState preset) (high t : ℕ) :
    stakeFloorAtWith config gloas x high (t + 1) = stakeFloorAtWith config gloas x high t -
      epochPenalty preset config (startInactivityScore config x)
        (stakeCeilingAtWith config gloas x high t + slashedUnwithdrawnStake x)
        (stakeFloorAtWith config gloas x high t) t := by
  rfl

/-- The pass rate of a key against the fall of the floor path. -/
private theorem passRate_mul_le {gloas : Bool} {x z : ForkedBeaconState preset} (high t i : ℕ)
    -- The total active balance of `z` is `total`.
    (total : Gwei) (totalOk : getTotalActiveBalance z.state = .ok total)
    -- The floor lies below the total active balance read by the pass.
    (floor : stakeFloorAtWith config gloas x high t ≤ total.toNat)
    -- It also lies below the weight of the penalty.
    (floorLe : stakeFloorAtWith config gloas x high t ≤
      stakeCeilingAtWith config gloas x high t + slashedUnwithdrawnStake x)
    -- The floor after the epoch is positive, so its fall is the penalty.
    (positive : 0 < stakeFloorAtWith config gloas x high (t + 1))
    -- The divisor of the inactivity penalty is positive.
    (divisor : 0 < inactivityPenaltyDivisor preset config)
    -- `BASE_REWARD_FACTOR` is at least 1.
    (factor : 1 ≤ preset.BASE_REWARD_FACTOR.toNat)
    -- The score of the key at the pass, plus the bias, is within that of the penalty.
    (scored : (if altair : .altair ≤ z.fork then
        (((z.state.inactivityScores altair).data[i]?).map (·.toNat)).getD 0 else 0) +
      config.INACTIVITY_SCORE_BIAS.toNat ≤
        startInactivityScore config x + config.INACTIVITY_SCORE_BIAS.toNat * (t + 1)) :
    -- The pass rate times the floor is at most the bound below.
    PinDrift.Internal.passPenaltyRate config z i * stakeFloorAtWith config gloas x high t ≤
      -- The bound is the key's effective balance times the fall of the floor, plus one.
      effectiveAt z i *
        (stakeFloorAtWith config gloas x high t - stakeFloorAtWith config gloas x high (t + 1) +
          1) := by
  have succ := floor_succ (config := config) (gloas := gloas) x high t
  have pen : stakeFloorAtWith config gloas x high t - stakeFloorAtWith config gloas x high (t + 1) =
      epochPenalty preset config (startInactivityScore config x)
        (stakeCeilingAtWith config gloas x high t + slashedUnwithdrawnStake x)
        (stakeFloorAtWith config gloas x high t) t := by omega
  rw [pen]
  have fpos : 0 < stakeFloorAtWith config gloas x high t := by omega
  have rootPos : 0 < (stakeFloorAtWith config gloas x high t).sqrt := Nat.sqrt_pos.mpr fpos
  have roots := Nat.sqrt_le_sqrt floor
  have quotient : inactivityPenaltyDivisor preset config ≤ config.INACTIVITY_SCORE_BIAS.toNat *
      (EthLib.Consensus.parameters preset z.fork).INACTIVITY_PENALTY_QUOTIENT.toNat := by
    unfold inactivityPenaltyDivisor
    apply Nat.mul_le_mul_left
    simp only [EthLib.Consensus.parameters]
    split_ifs <;> omega
  have first := pass_first (TIMELY_SOURCE_WEIGHT.toNat + TIMELY_TARGET_WEIGHT.toNat)
    WEIGHT_DENOMINATOR.toNat (3 + BASE_REWARDS_PER_EPOCH.toNat) BASE_REWARDS_PER_EPOCH.toNat
    preset.BASE_REWARD_FACTOR.toNat (effectiveAt z i) (stakeFloorAtWith config gloas x high t)
    (stakeCeilingAtWith config gloas x high t + slashedUnwithdrawnStake x)
    (stakeFloorAtWith config gloas x high t).sqrt total.toNat.sqrt (by decide) (by decide) rootPos
    roots (Nat.sqrt_le_self _) floorLe factor (by decide)
  have second := pass_second config.INACTIVITY_SCORE_BIAS.toNat
    (EthLib.Consensus.parameters preset z.fork).INACTIVITY_PENALTY_QUOTIENT.toNat
    (inactivityPenaltyDivisor preset config) (effectiveAt z i) _
    (startInactivityScore config x + config.INACTIVITY_SCORE_BIAS.toNat * (t + 1))
    (stakeFloorAtWith config gloas x high t)
    (stakeCeilingAtWith config gloas x high t + slashedUnwithdrawnStake x) divisor quotient scored
    floorLe
  unfold PinDrift.Internal.passPenaltyRate epochPenalty
  dsimp only
  rw [← getTotalActiveBalance_toNat totalOk]
  rw [add_mul]
  linarith

end FloorPath

/-! ## One epoch of a new key -/

section Epoch

open DirectSafety.Apriori DirectSafety.Apriori.Internal

/-- The pin's floor of a window from `x`; from Gloas it reads the churns of Gloas. -/
private noncomputable abbrev pinFloor (config : Config) (x : ForkedBeaconState preset) (high : ℕ) :
    ℕ → ℕ :=
  stakeFloorAtWith config (decide (.glamsterdam ≤ x.fork)) x high

/-- The pin's ceiling of a window from `x`; from Gloas it reads the churns of Gloas. -/
private noncomputable abbrev pinCeiling (config : Config) (x : ForkedBeaconState preset)
    (high : ℕ) : ℕ → ℕ :=
  stakeCeilingAtWith config (decide (.glamsterdam ≤ x.fork)) x high

/-- One epoch with no pass, and the penalty of a slashing in it. -/
private theorem same_arith (b' b cap K band X sl Q Bq EB : ℕ)
    (hcap : K ≤ cap) (hQ : 2 ≤ Q) (hB : K + band ≤ Q * Bq)
    (seg : min b' cap ≤ b + X + sl) (hsl : Q * sl ≤ EB)
    (hyst : EB ≤ b' + band) (hcapEB : EB ≤ cap) :
    min b' K ≤ b + X + (if sl = 0 then 0 else Bq) := by
  by_cases z : sl = 0
  · subst z
    simp only [ite_true] at *
    have : min b' K ≤ min b' cap := min_le_min_left _ hcap
    omega
  · simp only [z, ite_false]
    obtain ⟨hEB, hcle⟩ := eb_le_min_band b' cap K band EB hcap hyst hcapEB
    set C := min b' cap with hC
    by_cases cK : C ≤ K
    · have slB : sl ≤ Bq := by
        have : Q * sl ≤ Q * Bq := by omega
        exact Nat.le_of_mul_le_mul_left this (by omega)
      omega
    · have above : K < C := Nat.lt_of_not_ge cK
      have : min b' K = K := by
        apply min_eq_right
        have := min_le_left b' cap
        omega
      rw [this]
      have : Q * sl ≤ Q * (Bq + (C - K)) := by
        have h1 : Q * (C - K) ≥ C - K := Nat.le_mul_of_pos_left _ (by omega)
        have : Q * (Bq + (C - K)) = Q * Bq + Q * (C - K) := by ring
        omega
      have := Nat.le_of_mul_le_mul_left this (by omega)
      omega

/-- The charge for the slashing of a key: the rounded-up initial penalty of the least stake. -/
private def newBq (preset : Preset) (fork : Fork) : ℕ :=
  (preset.MAX_EFFECTIVE_BALANCE.toNat + preset.downwardBand +
    (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat - 1) /
      (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat

/-- Before PQ, the reference stake of a state reached from genesis fits the first ceiling.

Before Electra each active key holds at most the activation balance.

Before PQ the keys of the run stay distinct. -/
private theorem reference_le_ceiling_zero {g x : ForkedBeaconState preset} {high : ℕ}
    (shared : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset) (gloas : Bool) (beforePq : x.fork < .pq) :
    referenceStake x ≤ stakeCeilingAtWith config gloas x high 0 := by
  by_cases electra : .pectra ≤ x.fork
  · exact (funding_active_le x (run_justified_separated shared genesis).1.registryIndexable
      (shared.pubkeysDistinct genesis beforePq)).trans (funded_le_ceiling_initialWith electra gloas)
  have before : x.fork < .pectra := Nat.lt_of_not_le electra
  -- Before Electra the window has an epoch before the fork.
  have positive : 0 < preElectraEpochs config x high := by
    unfold preElectraEpochs
    simp only [before, ↓reduceIte]
    split_ifs <;> omega
  -- The first ceiling is the activation balance times the active and scheduled keys.
  have first : stakeCeilingAtWith config gloas x high 0 = preset.MIN_ACTIVATION_BALANCE.toNat *
      (referenceCount x + scheduledActivationCount x) := by
    simp [stakeCeilingAtWith, stakeCeilingWith, positive]
  have cap := Nat.mul_le_mul_right (referenceCount x)
    (UInt64.le_iff_toNat_le.mp caps.activation)
  have scheduled := Nat.mul_le_mul_left preset.MIN_ACTIVATION_BALANCE.toNat
    (Nat.le_add_right (referenceCount x) (scheduledActivationCount x))
  rw [first]
  exact (refStake_le_cap_count shared genesis caps before).trans (cap.trans scheduled)

/-- The standing hypotheses of the floor of a new key.

They are the guard and the facts that it reads.

They also hold the preset facts that the floor reads.

The window ends at or before the fork `top`.

It ends before Gloas when the split state is before Gloas.

From Gloas each state reached from `x` in the window, up to `top`, has at most `2^40` keys.

The split state and `top` are before PQ, whose upgrade rewrites the keys.

The split state is at or after Electra, or at or after Altair with no upgrade up to `top`. -/
private structure Ctx (config : Config) (checks : SignatureChecks) {preset : Preset}
    (g x : ForkedBeaconState preset) (high : ℕ) where
  shared : Run config checks g x
  genesis : Genesis (config := config) (checks := checks) g
  parameters : DirectSafety.Parameters preset
  caps : CapOrder preset
  aligned : MaxEffectiveBalancesAligned preset
  twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat
  top : Fork
  flag : x.fork < .glamsterdam → top < .glamsterdam
  small : ∀ {m : ForkedBeaconState preset}, Run config checks x m → m.fork ≤ top →
    (getCurrentEpoch m.state).toNat ≤ high + 1 → .glamsterdam ≤ m.fork →
      m.state.validators.data.size ≤ 2 ^ 40
  fits : .pectra ≤ x.fork ∨ (.altair ≤ x.fork ∧ top ≤ x.fork)
  beforePq : top < .pq
  startBeforePq : x.fork < .pq
  guard : pinGuardAt config x high
  delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat
  vector : 4 ≤ preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat
  big : 9 * (EthLib.Consensus.parameters preset x.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat ≤
    pinFloor config x high 0
  factor : 1 ≤ preset.BASE_REWARD_FACTOR.toNat
  quotientTwo :
    2 ≤ (EthLib.Consensus.parameters preset x.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat
  margin : 2400 * (2 * preset.MAX_EFFECTIVE_BALANCE.toNat / 3 -
      preset.MAX_EFFECTIVE_BALANCE.toNat /
        (EthLib.Consensus.parameters preset x.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat -
      preset.downwardBand - 1) + 2400 * preset.downwardBand + 2400 * newBq preset x.fork ≤
    1591 * (preset.MAX_EFFECTIVE_BALANCE.toNat + preset.downwardBand)
  room : 600 * (high + 2 - (getCurrentEpoch x.state).toNat) ≤ pinFloor config x high 0
  bands : preset.IncrementWithinUpwardBand

/-- Along the window, the floor stays within three halves of its start.

The start floor is below the stake at the start, which the funded stake covers.

The funded stake is below the first ceiling, which is below the last.

The guard asks that twice the last ceiling be at most three times the last floor. -/
private theorem Ctx.ratio {g x : ForkedBeaconState preset} {high : ℕ}
    (c : Ctx config checks g x high) {s : ℕ}
    (inside : s ≤ high + 1 - (getCurrentEpoch x.state).toNat) :
    2 * pinFloor config x high 0 ≤ 3 * pinFloor config x high s := by
  have ratio : 2 * pinCeiling config x high (high + 1 - (getCurrentEpoch x.state).toNat) ≤
      3 * pinFloor config x high (high + 1 - (getCurrentEpoch x.state).toNat) :=
    PinDrift.Internal.ratio_of_pinGuard c.guard
  have first : pinFloor config x high 0 ≤ pinCeiling config x high 0 :=
    (floor_initial_le_referenceWith _ x high).trans
      (reference_le_ceiling_zero c.shared c.genesis c.caps _ c.startBeforePq)
  have anti : pinFloor config x high (high + 1 - (getCurrentEpoch x.state).toNat) ≤
      pinFloor config x high s := PinDrift.Internal.stakeFloorAtWith_anti inside
  have mono : pinCeiling config x high 0 ≤
      pinCeiling config x high (high + 1 - (getCurrentEpoch x.state).toNat) :=
    PinDrift.Internal.stakeCeilingAtWith_mono (Nat.zero_le _)
  omega

/-- The window starts from Altair. -/
private theorem Ctx.altair {g x : ForkedBeaconState preset} {high : ℕ}
    (c : Ctx config checks g x high) : .altair ≤ x.fork :=
  c.fits.elim (Nat.le_trans (by decide)) (·.1)

/-- Every state of the window reads the slashing quotient of its split state. -/
private theorem Ctx.quotient_eq {g x m : ForkedBeaconState preset} {high : ℕ}
    (c : Ctx config checks g x high) (hm : Run config checks x m) (below : m.fork ≤ c.top) :
    (EthLib.Consensus.parameters preset m.fork).MIN_SLASHING_PENALTY_QUOTIENT =
      (EthLib.Consensus.parameters preset x.fork).MIN_SLASHING_PENALTY_QUOTIENT := by
  have xm := fork_le_of_chainSteps hm.chainSteps
  rcases c.fits with electra | ⟨-, stays⟩
  · rw [minSlashingPenaltyQuotient_of_electra (Nat.le_trans electra xm),
      minSlashingPenaltyQuotient_of_electra electra]
  · rw [Fork.ctorIdx_injective (Nat.le_antisymm (Nat.le_trans below stays) xm)]

/-- A state of the window is from Electra, or it is in the fork of every state up to `top`. -/
private theorem Ctx.fits_at {g x m n : ForkedBeaconState preset} {high : ℕ}
    (c : Ctx config checks g x high) (hm : Run config checks x m) (below : n.fork ≤ c.top) :
    .pectra ≤ m.fork ∨ (.altair ≤ m.fork ∧ n.fork ≤ m.fork) := by
  have xm := fork_le_of_chainSteps hm.chainSteps
  rcases c.fits with electra | ⟨altair, stays⟩
  · exact .inl (Nat.le_trans electra xm)
  · exact .inr ⟨Nat.le_trans altair xm, Nat.le_trans below (Nat.le_trans stays xm)⟩

/-- The split state is from Electra, or the state `n` is before Electra. -/
private theorem Ctx.regime {g x n : ForkedBeaconState preset} {high : ℕ}
    (c : Ctx config checks g x high) (below : n.fork ≤ c.top) :
    .pectra ≤ x.fork ∨ n.fork < .pectra := by
  by_cases electra : .pectra ≤ x.fork
  · exact .inl electra
  · exact .inr (Nat.lt_of_le_of_lt (Nat.le_trans below (c.fits.resolve_left electra).2)
      (Nat.lt_of_not_le electra))

/-- The debits of key `i` in a list of events: its sync debits and its partial payments. -/
private def keyDebits (i : ℕ) (events : List (BalanceEvent preset)) : ℕ :=
  (events.map (PinDrift.Internal.syncDebit i)).sum + (events.map (floorPartialDebit i.toUInt64)).sum

/-- The debits of a key add up over two lists of events. -/
private theorem keyDebits_append (i : ℕ) (a b : List (BalanceEvent preset)) :
    keyDebits i (a ++ b) = keyDebits i a + keyDebits i b := by
  simp only [keyDebits, List.map_append, List.sum_append]
  omega

/-- A slashed key is charged the rounded-up initial penalty at the minimum stake plus a band. -/
private def slashedCharge (preset : Preset) (fork : Fork) (s : ForkedBeaconState preset) (i : ℕ) :
    ℕ :=
  if ∃ w, s.state.validators.data[i]? = some w ∧ w.slashed = true then newBq preset fork else 0

/-- The potential claim at an epoch start `m`, along a run `rm` from the start `z` of the climb.

The potential of the key keeps the fraction of the floor that the floor keeps since `z`.

The potential counts the debits of the key and its slashing charge along `rm`. -/
private def EpochClaim (x z : ForkedBeaconState preset) (high i : ℕ) {m : ForkedBeaconState preset}
    (rm : Run config checks z m) : Prop :=
  ∃ events, rm.balanceEvents high = .ok events ∧
    2 * (preset.MAX_EFFECTIVE_BALANCE.toNat + preset.downwardBand) *
        pinFloor config x high
          ((getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat) ≤
      2 * (min (actualBalanceAt m i) preset.MAX_EFFECTIVE_BALANCE.toNat + preset.downwardBand +
          keyDebits i events + slashedCharge preset x.fork m i) *
        pinFloor config x high
          ((getCurrentEpoch z.state).toNat - (getCurrentEpoch x.state).toNat) +
      3 * (preset.MAX_EFFECTIVE_BALANCE.toNat + preset.downwardBand) *
        ((getCurrentEpoch m.state).toNat - (getCurrentEpoch z.state).toNat)

/-- The facts on the cap and the slashing charge that each step of the floor of a key reads. -/
private theorem Ctx.step_facts {g x m : ForkedBeaconState preset} {high : ℕ}
    -- The context `c` holds for the window from X, and the run `hm` goes from X to `m`.
    (c : Ctx config checks g x high) (hm : Run config checks x m)
    -- At `m`, the key `i` holds the validator `val`.
    {i : ℕ} {val : Validator} (found : m.state.validators.data[i]? = some val) :
    -- The slashing quotient is positive.
    0 < (EthLib.Consensus.parameters preset x.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat ∧
      -- The cap of `val` is at least `MAX_EFFECTIVE_BALANCE`.
      preset.MAX_EFFECTIVE_BALANCE.toNat ≤
        (maxEffectiveBalanceAtFork preset m.fork val).toNat ∧
      -- The cap of `val` is at least the key's effective balance at `m`.
      effectiveAt m i ≤ (maxEffectiveBalanceAtFork preset m.fork val).toNat ∧
      -- The quotient times the charge covers `MAX_EFFECTIVE_BALANCE` plus the downward band.
      preset.MAX_EFFECTIVE_BALANCE.toNat + preset.downwardBand ≤
        (EthLib.Consensus.parameters preset x.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat *
          ((preset.MAX_EFFECTIVE_BALANCE.toNat + preset.downwardBand +
            (EthLib.Consensus.parameters preset x.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat - 1) /
            (EthLib.Consensus.parameters preset x.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat) := by
  have positiveQ :
      0 < (EthLib.Consensus.parameters preset x.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat := by
    have := c.quotientTwo
    omega
  refine ⟨positiveQ,
    UInt64.le_iff_toNat_le.mp (Internal.minimum_cap c.caps val),
    ?_, le_smul_ceilDiv (β := Nat) positiveQ⟩
  have := Run.effectiveBalance_capped (c.shared.append hm) c.genesis c.caps val
      (Array.mem_of_getElem? found)
  have e : effectiveAt m i = val.effectiveBalance.toNat := by simp [effectiveAt, found]
  rw [e]
  exact UInt64.le_iff_toNat_le.mp this

/-- A step is charged `Bq` for a slashing only when the key is slashed in it. -/
private theorem charge_le (P : Prop) [Decidable P] (a Q Bq : ℕ) :
    (if (if P then a / Q else 0) = 0 then 0 else Bq) ≤ (if P then Bq else 0) := by
  by_cases h : P <;> by_cases e : a / Q = 0 <;> simp [h, e]

/-- The floor of a new key over one epoch that a slot step ends. -/
private theorem Ctx.cross {g x m n z : ForkedBeaconState preset} {high : ℕ}
    -- The context `c` holds for the window from X, and the run `hm` goes from X to `m`.
    (c : Ctx config checks g x high) (hm : Run config checks x m)
    -- The run `pre` goes from `m` to `z`, and a slot step takes `z` to `n`.
    (pre : Run config checks m z) (ok : advanceSlotAcross config checks z = .ok n)
    -- The fork of `n` is at most the top fork of the context.
    (below : n.fork ≤ c.top)
    -- The step ends at an epoch at most `high + 1`.
    (within : (getCurrentEpoch n.state).toNat ≤ high + 1)
    -- The state `z` is in the epoch of `m`.
    (same : getCurrentEpoch z.state = getCurrentEpoch m.state)
    -- The step ends in the epoch after that of `m`.
    (step : (getCurrentEpoch n.state).toNat = (getCurrentEpoch m.state).toNat + 1)
    -- At `m`, the key `i` holds the validator `val`.
    (i : ℕ) (val : Validator) (found : m.state.validators.data[i]? = some val)
    -- The activation epoch of `val` is assigned.
    (activated : val.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- At `n`, the exit epoch of the key is after the epoch of `m` plus one.
    (exit : ∀ w, n.state.validators.data[i]? = some w →
      (getCurrentEpoch m.state).toNat + 1 < w.exitEpoch.toNat)
    -- If `val` is slashed, it is withdrawable only after the epoch of `n` plus half the vector.
    (slashedCond : val.slashed = true → (getCurrentEpoch n.state).toNat +
      preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2 < val.withdrawableEpoch.toNat)
    -- The effective balance at `m` is at most the balance plus the downward band.
    (hyst : effectiveAt m i ≤ actualBalanceAt m i + preset.downwardBand)
    {events : List (BalanceEvent preset)}
    -- The run `pre` and the step replay to `events`, up to the epoch of `m` plus one.
    (replayed : (pre.snoc (Step.slot ok)).balanceEvents (getCurrentEpoch m.state).toNat =
      .ok events) :
    -- The potential at `m` is the least of the balance and `MAX_EFFECTIVE_BALANCE`, plus the band.
    (min (actualBalanceAt m i) preset.MAX_EFFECTIVE_BALANCE.toNat + preset.downwardBand) *
        -- That potential times the floor at the epoch of `n` is at most the sum below.
        pinFloor config x high
          ((getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat + 1) ≤
      -- The first term is the potential at `n`, times the floor at the epoch of `m`.
      (min (actualBalanceAt n i) preset.MAX_EFFECTIVE_BALANCE.toNat + preset.downwardBand) *
          pinFloor config x high
            ((getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat) +
        -- Add the rounding error, `MAX_EFFECTIVE_BALANCE` plus the band.
        (preset.MAX_EFFECTIVE_BALANCE.toNat + preset.downwardBand) +
        -- Add the key's sync debits, its partial payments and its slashing, once, times that floor.
        ((events.map (PinDrift.Internal.syncDebit i)).sum + (events.map (floorPartialDebit
          i.toUInt64)).sum +
          -- The slashing counts only if the key becomes slashed between `m` and `n`.
          (if val.slashed = false ∧ ∃ w, n.state.validators.data[i]? = some w ∧ w.slashed = true
            then (preset.MAX_EFFECTIVE_BALANCE.toNat + preset.downwardBand +
              (EthLib.Consensus.parameters preset x.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat -
                1) /
              (EthLib.Consensus.parameters preset x.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat
            else 0)) *
          pinFloor config x high
            ((getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat) := by
  classical
  have mz := fork_le_of_chainSteps pre.chainSteps
  have hxm := fork_le_of_chainSteps hm.chainSteps
  have zn : z.fork ≤ n.fork := (Step.slot ok).chainStep.fork_le
  have small := c.small (hm.append (pre.snoc (Step.slot ok))) below within
  have mBelow : m.fork ≤ c.top := Nat.le_trans (Nat.le_trans mz zn) below
  have shared' := c.shared.append hm
  have xm := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps hm.chainSteps)
  obtain ⟨positiveQ, capLe, capEB, hB⟩ := c.step_facts hm found
  have positiveM :
      0 < (EthLib.Consensus.parameters preset m.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat := by
    rw [c.quotient_eq hm mBelow]
    exact positiveQ
  obtain ⟨z', pre', post', -, hz', ineq⟩ := PinDrift.Internal.epochFloor shared' c.genesis c.caps
    c.delay
    positiveM (pre.snoc (Step.slot ok)) (c.fits_at hm below) small
    (.of_lt_pq (Nat.lt_of_le_of_lt below c.beforePq)) (Or.inr ⟨z, pre, ok, rfl, same, step⟩) i val
    found
    (Or.inl activated)
    (fun _ => by have := c.vector; omega) exit
    (fun slashed => by
      -- The run ends one epoch after it starts, so the end guard gives the start guard.
      have later := slashedCond slashed
      rw [step] at later
      simp only [UInt64.toNat_div, UInt64.reduceToNat]
      omega)
    (maxEffectiveBalanceAtFork preset m.fork val).toNat (Nat.min_le_right _ _) replayed
  have zForkLe : z'.fork ≤ n.fork := fork_le_of_chainSteps post'.chainSteps
  have z'Below : z'.fork ≤ c.top := Nat.le_trans zForkLe below
  have z'x : Run config checks x z' := hm.append pre'
  have z'epoch : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch m.state).toNat :=
    congrArg UInt64.toNat hz'
  have nz' := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps post'.chainSteps)
  have insideM : i < m.state.validators.data.size := (Array.getElem?_eq_some_iff.mp found).1
  have effEq : effectiveAt z' i = effectiveAt m i :=
    run_same_epoch_effective pre' hz' i insideM
  have altairX : .altair ≤ x.fork := c.altair
  have altairZ : .altair ≤ z'.fork :=
    Nat.le_trans altairX (Nat.le_trans hxm (fork_le_of_chainSteps pre'.chainSteps))
  have pass : (if getCurrentEpoch m.state < getCurrentEpoch n.state ∧
        ∃ total, getTotalActiveBalance z'.state = .ok total then
          PinDrift.Internal.passPenaltyRate config z' i else 0) *
      pinFloor config x high
        ((getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat) ≤
      effectiveAt m i * (pinFloor config x high
        ((getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat) -
          pinFloor config x high
            ((getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat + 1) + 1) := by
    by_cases h : ∃ total, getTotalActiveBalance z'.state = .ok total
    · obtain ⟨total, totalOk⟩ := h
      have lt : getCurrentEpoch m.state < getCurrentEpoch n.state :=
        UInt64.lt_iff_toNat_lt.mpr (by omega)
      rw [ite_eq_left ⟨lt, total, totalOk⟩]
      have bounds := PinDrift.Internal.total_within_guard c.shared c.genesis c.parameters c.caps
        c.aligned c.twoSlots c.guard z'x
        (fun before => Nat.lt_of_le_of_lt z'Below (c.flag before))
        (c.small z'x z'Below (by omega))
        (.of_lt_pq (Nat.lt_of_le_of_lt z'Below c.beforePq)) (by omega) totalOk
      have ixeq : ix x z' = (getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat := by
        simp only [ix]
        omega
      rw [ixeq] at bounds
      have positive : 0 < pinFloor config x high
          ((getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat + 1) :=
        c.guard.1.2.2.2.2.2.2.2.2.2.2.2.1 _ (by unfold driftHorizon; omega)
      have divisor : 0 < inactivityPenaltyDivisor preset config :=
        c.guard.1.2.2.2.2.2.2.1
      have scored : (if altair : .altair ≤ z'.fork then
          (((z'.state.inactivityScores altair).data[i]?).map (·.toNat)).getD 0 else 0) +
            config.INACTIVITY_SCORE_BIAS.toNat ≤ startInactivityScore config x +
          config.INACTIVITY_SCORE_BIAS.toNat * ((getCurrentEpoch m.state).toNat -
            (getCurrentEpoch x.state).toNat + 1) := by
        rw [dite_eq_left altairZ]
        have grow : config.INACTIVITY_SCORE_BIAS.toNat ≤ config.INACTIVITY_SCORE_BIAS.toNat *
            ((getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat + 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        cases found' : (z'.state.inactivityScores altairZ).data[i]? with
        | none =>
          simp only [Option.map_none, Option.getD_none]
          omega
        | some score =>
          have := runScores_le z'x altairX (c.regime (Nat.le_trans zForkLe below)) altairZ found'
          simp only [Option.map_some, Option.getD_some]
          have e : (getCurrentEpoch z'.state).toNat - (getCurrentEpoch x.state).toNat =
              (getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat := by omega
          rw [e] at this
          rw [Nat.mul_add, Nat.mul_one]
          omega
      have := passRate_mul_le (config := config) (x := x) (z := z') high
        ((getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat) i total totalOk
        bounds.1 (by omega) positive divisor c.factor scored
      rw [effEq] at this
      exact this
    · rw [ite_eq_right (fun h' => h h'.2)]
      simp
  rw [c.quotient_eq hm mBelow] at ineq
  set K := preset.MAX_EFFECTIVE_BALANCE.toNat with hK
  set Q := (EthLib.Consensus.parameters preset x.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat
    with hQ
  set band := preset.downwardBand with hband
  set t := (getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat with ht
  set Bq := (K + band + Q - 1) / Q with hBq
  have hanti : pinFloor config x high (t + 1) ≤ pinFloor config x high t :=
    PinDrift.Internal.stakeFloorAtWith_anti (Nat.le_succ t)
  have hzero : pinFloor config x high t ≤ pinFloor config x high 0 :=
    PinDrift.Internal.stakeFloorAtWith_anti (Nat.zero_le t)
  have nWithin := step
  have cxIn : (getCurrentEpoch x.state).toNat ≤ high + 1 := by omega
  have ratio := c.ratio (s := t + 1) (by omega)
  have roomT := c.room
  have hφ : 6 * Q ≤ pinFloor config x high (t + 1) := by
    have := c.big
    omega
  have hband' : 2 * pinFloor config x high t ≤ 3 * pinFloor config x high (t + 1) := by
    omega
  have bound := step_arith_slash (actualBalanceAt m i) (actualBalanceAt n i)
    (maxEffectiveBalanceAtFork preset m.fork val).toNat K band
    (if getCurrentEpoch m.state < getCurrentEpoch n.state ∧
        ∃ total, getTotalActiveBalance z'.state = .ok total then PinDrift.Internal.passPenaltyRate
          config z' i else 0)
    ((events.map (PinDrift.Internal.syncDebit i)).sum + (events.map (floorPartialDebit
      i.toUInt64)).sum)
    (if val.slashed = false ∧ ∃ w, n.state.validators.data[i]? = some w ∧ w.slashed = true
      then effectiveAt m i / Q else 0)
    Q Bq (pinFloor config x high t) (pinFloor config x high (t + 1))
    (pinFloor config x high t - pinFloor config x high (t + 1)) (effectiveAt m i)
    capLe c.quotientTwo hB (by omega)
    (by split <;> [exact Nat.mul_div_le _ _; simp])
    hyst capEB pass (by omega) hφ hband'
  have charge := charge_le
    (val.slashed = false ∧ ∃ w, n.state.validators.data[i]? = some w ∧ w.slashed = true)
    (effectiveAt m i) Q Bq
  have mul := Nat.mul_le_mul_right (pinFloor config x high t)
    (Nat.add_le_add_left charge ((events.map (PinDrift.Internal.syncDebit i)).sum +
      (events.map (floorPartialDebit i.toUInt64)).sum))
  linarith

/-- The floor of a new key over a run inside one epoch. -/
private theorem Ctx.inside {g x m n : ForkedBeaconState preset} {high : ℕ}
    -- The context `c` holds for the window from X; the run `hm` reaches `m`, and `seg` then `n`.
    (c : Ctx config checks g x high) (hm : Run config checks x m) (seg : Run config checks m n)
    -- The fork of `n` is at most the top fork of the context.
    (below : n.fork ≤ c.top)
    -- The run ends at an epoch at most `high + 1`.
    (within : (getCurrentEpoch n.state).toNat ≤ high + 1)
    -- The run `seg` stays in the epoch of `m`.
    (same : getCurrentEpoch n.state = getCurrentEpoch m.state)
    -- At `m`, the key `i` holds the validator `val`.
    (i : ℕ) (val : Validator) (found : m.state.validators.data[i]? = some val)
    -- The activation epoch of `val` is assigned.
    (activated : val.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- At `n`, the exit epoch of the key is after the epoch of `m` plus one.
    (exit : ∀ w, n.state.validators.data[i]? = some w →
      (getCurrentEpoch m.state).toNat + 1 < w.exitEpoch.toNat)
    -- If `val` is slashed, it is withdrawable only after the epoch of `n` plus half the vector.
    (slashedCond : val.slashed = true → (getCurrentEpoch n.state).toNat +
      preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2 < val.withdrawableEpoch.toNat)
    -- The effective balance at `m` is at most the balance plus the downward band.
    (hyst : effectiveAt m i ≤ actualBalanceAt m i + preset.downwardBand)
    {events : List (BalanceEvent preset)}
    -- The run `seg` replays to `events`, up to the epoch of `m` plus one.
    (replayed : seg.balanceEvents (getCurrentEpoch m.state).toNat = .ok events) :
    -- The least of the balance at `m` and `MAX_EFFECTIVE_BALANCE` is at most the balance at `n`.
    min (actualBalanceAt m i) preset.MAX_EFFECTIVE_BALANCE.toNat ≤ actualBalanceAt n i +
      -- Add the key's sync debits, its partial payments and its slashing, once.
      ((events.map (PinDrift.Internal.syncDebit i)).sum + (events.map (floorPartialDebit
        i.toUInt64)).sum +
        -- The slashing counts only if the key becomes slashed along the run.
        (if val.slashed = false ∧ ∃ w, n.state.validators.data[i]? = some w ∧ w.slashed = true
          then (preset.MAX_EFFECTIVE_BALANCE.toNat + preset.downwardBand +
            (EthLib.Consensus.parameters preset x.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat -
              1) / (EthLib.Consensus.parameters preset x.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat
          else 0)) := by
  classical
  have hxm := fork_le_of_chainSteps hm.chainSteps
  have mn := fork_le_of_chainSteps seg.chainSteps
  have mBelow : m.fork ≤ c.top := Nat.le_trans mn below
  have shared' := c.shared.append hm
  obtain ⟨positiveQ, capLe, capEB, hB⟩ := c.step_facts hm found
  have positiveM :
      0 < (EthLib.Consensus.parameters preset m.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat := by
    rw [c.quotient_eq hm mBelow]
    exact positiveQ
  obtain ⟨z', pre', post', -, -, ineq⟩ := PinDrift.Internal.epochFloor shared' c.genesis c.caps
    c.delay
    positiveM seg (c.fits_at hm below) (c.small (hm.append seg) below within)
    (.of_lt_pq (Nat.lt_of_le_of_lt below c.beforePq)) (Or.inl same) i val found
    (Or.inl activated) (fun _ => by have := c.vector; omega) exit
    (fun slashed => by
      -- The run stays in its starting epoch, so the end guard is the start guard.
      have later := slashedCond slashed
      rw [same] at later
      simpa only [UInt64.toNat_div, UInt64.reduceToNat] using later)
    (maxEffectiveBalanceAtFork preset m.fork val).toNat (Nat.min_le_right _ _) replayed
  rw [c.quotient_eq hm mBelow] at ineq
  have noPass : ¬ (getCurrentEpoch m.state < getCurrentEpoch n.state ∧
      ∃ total, getTotalActiveBalance z'.state = .ok total) := by
    intro h
    rw [same] at h
    exact UInt64.lt_irrefl _ h.1
  rw [ite_eq_right noPass] at ineq
  set K := preset.MAX_EFFECTIVE_BALANCE.toNat with hK
  set Q := (EthLib.Consensus.parameters preset x.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat
    with hQ
  set band := preset.downwardBand with hband
  set Bq := (K + band + Q - 1) / Q with hBq
  have bound := same_arith (actualBalanceAt m i) (actualBalanceAt n i)
    (maxEffectiveBalanceAtFork preset m.fork val).toNat K band
    ((events.map (PinDrift.Internal.syncDebit i)).sum + (events.map (floorPartialDebit
      i.toUInt64)).sum)
    (if val.slashed = false ∧ ∃ w, n.state.validators.data[i]? = some w ∧ w.slashed = true
      then effectiveAt m i / Q else 0)
    Q Bq (effectiveAt m i) capLe c.quotientTwo hB (by omega)
    (by split <;> [exact Nat.mul_div_le _ _; simp]) hyst capEB
  have charge := charge_le
    (val.slashed = false ∧ ∃ w, n.state.validators.data[i]? = some w ∧ w.slashed = true)
    (effectiveAt m i) Q Bq
  omega

/-- At a state reached from genesis within the bands of hysteresis, a key is within the band.

Its effective balance is at most its balance plus the downward band. -/
theorem hysteresis_key {g m : ForkedBeaconState preset} (run : Run config checks g m)
    (genesis : Genesis (config := config) (checks := checks) g) (hyst : Hysteresis m.state)
    {i : ℕ} {val : Validator} (found : m.state.validators.data[i]? = some val) :
    effectiveAt m i ≤ actualBalanceAt m i + preset.downwardBand := by
  have matched := (run_justified_separated run genesis).1.balancesMatch
  have lt : i < m.state.validators.data.size := (Array.getElem?_eq_some_iff.mp found).1
  have lt' : i < m.state.balances.data.size := by
    unfold BalancesMatch at matched
    omega
  have bal : m.state.balances.data[i]? = some m.state.balances.data[i] :=
    Array.getElem?_eq_getElem lt'
  have := hyst.down i val _ found bal
  simp only [effectiveAt, actualBalanceAt, found, bal, Option.map_some, Option.getD_some]
  exact this

/-- The arithmetic of the last step of the floor of a new key.

The potential keeps `2/3` of its start, less the rounding, and the rounding is below the room.

The preset fact `margin` then leaves the floor of the pin. -/
private theorem final_arith (K band Bq B S C φ0 φk J J' T : ℕ)
    (h1 : 2 * (K + band) * φk ≤ 2 * (B + band + C) * φ0 + 3 * (K + band) * J)
    (h2 : 2 * φ0 ≤ 3 * φk) (hJ : J ≤ J') (room : 400 * J' ≤ φ0) (pos : 0 < φ0)
    (hC : C ≤ S + Bq)
    (margin : 2400 * T + 2400 * band + 2400 * Bq ≤ 1591 * (K + band)) : T ≤ B + S := by
  have a1 : 6 * (K + band) * φk ≤ 6 * (B + band + C) * φ0 + 9 * (K + band) * J := by
    linarith only [h1]
  have a2 : 4 * (K + band) * φ0 ≤ 6 * (K + band) * φk := by
    have := Nat.mul_le_mul_left (2 * (K + band)) h2
    linarith only [this]
  have a3 : 9 * (K + band) * J * 400 ≤ 9 * (K + band) * φ0 := by
    have h400 : J * 400 ≤ φ0 := by omega
    have := Nat.mul_le_mul_left (9 * (K + band)) h400
    linarith only [this]
  have a4 : 1600 * (K + band) * φ0 ≤ 2400 * (B + band + C) * φ0 + 9 * (K + band) * φ0 := by
    linarith only [a1, a2, a3]
  have a5 : 1600 * (K + band) ≤ 2400 * (B + band + C) + 9 * (K + band) := by
    have := Nat.le_of_mul_le_mul_right (a := 1600 * (K + band))
      (b := 2400 * (B + band + C) + 9 * (K + band)) (c := φ0) (by linarith only [a4]) pos
    exact this
  omega

/-- A key slashed on the climb is not due its delayed penalty within the window. -/
private theorem Ctx.slashed_window {g x z m : ForkedBeaconState preset} {high : ℕ}
    -- The context `c` holds for the window from X, and the climb `rm` goes from `z` to `m`.
    (c : Ctx config checks g x high) (hz : Run config checks x z) (rm : Run config checks z m)
    (i : ℕ) (v0 val : Validator)
    -- At `z`, the key `i` holds the validator `v0`.
    (found0 : z.state.validators.data[i]? = some v0)
    -- At `m`, the key holds the validator `val`.
    (found : m.state.validators.data[i]? = some val)
    -- The key is unslashed at the start `z` of the climb, so a later slashing waits a whole vector.
    (unslashed0 : v0.slashed = false)
    -- The epoch `epoch` is at most `high + 1`.
    (epoch : ℕ) (inside : epoch ≤ high + 1) :
    -- If `val` is slashed, its withdrawable epoch is after `epoch` plus half the slashings vector.
    val.slashed = true →
      epoch + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2 < val.withdrawableEpoch.toNat := by
  intro flag
  have lower := rm.newly_slashed_withdrawableEpoch c.caps
    c.delay i v0 val found0 found unslashed0 flag
  have window := c.guard.1.2.2.2.2.2.2.2.2.2.2.1
  have xz := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps hz.chainSteps)
  unfold driftHorizon at window
  omega

/-- The slashing charge of a run adds the charge of its slashing. -/
private theorem slashedCharge_run {m n : ForkedBeaconState preset} (seg : Run config checks m n)
    (fork : Fork) (i : ℕ) (val : Validator) (found : m.state.validators.data[i]? = some val) :
    slashedCharge preset fork n i = slashedCharge preset fork m i +
      (if val.slashed = false ∧ ∃ w, n.state.validators.data[i]? = some w ∧ w.slashed = true
        then newBq preset fork else 0) := by
  classical
  unfold slashedCharge
  by_cases flag : val.slashed = true
  · obtain ⟨w', wFound', wFlag⟩ := seg.slashedPersistence i val found flag
    have : ∃ w, n.state.validators.data[i]? = some w ∧ w.slashed = true := ⟨w', wFound', wFlag⟩
    have fm : ∃ w, m.state.validators.data[i]? = some w ∧ w.slashed = true := ⟨val, found, flag⟩
    simp [this, fm, flag]
  · have flag' : val.slashed = false := by simpa using flag
    have fm : ¬ ∃ w, m.state.validators.data[i]? = some w ∧ w.slashed = true := by
      rintro ⟨w', h, hf⟩
      rw [found] at h
      cases h
      exact flag hf
    simp [fm, flag']

/-- The potential claim passes the slot step that ends an epoch. -/
private theorem Ctx.advance {g x z m p n : ForkedBeaconState preset} {high : ℕ}
    -- The context `c` holds for the window from X, and the run `rm` goes from `z` to `m`.
    (c : Ctx config checks g x high) (hz : Run config checks x z) (rm : Run config checks z m)
    -- The run `ins` goes from `m` to `p`, and a slot step takes `p` to `n`.
    (ins : Run config checks m p) (ok : advanceSlotAcross config checks p = .ok n)
    -- The fork of `n` is at most the top fork of the context.
    (below : n.fork ≤ c.top)
    -- The step ends at an epoch at most `high + 1`.
    (within : (getCurrentEpoch n.state).toNat ≤ high + 1)
    -- The state `p` is in the epoch of `m`.
    (same : getCurrentEpoch p.state = getCurrentEpoch m.state)
    -- The step ends in the epoch after that of `m`, so it crosses one epoch.
    (step : (getCurrentEpoch n.state).toNat = (getCurrentEpoch m.state).toNat + 1)
    -- At `m`, the key `i` holds the validator `val`.
    (i : ℕ) (val : Validator) (found : m.state.validators.data[i]? = some val)
    -- The activation epoch of `val` is assigned.
    (activated : val.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- At `n`, the exit epoch of the key is after the epoch of `m` plus one.
    (exit : ∀ w, n.state.validators.data[i]? = some w →
      (getCurrentEpoch m.state).toNat + 1 < w.exitEpoch.toNat)
    -- If `val` is slashed, it is withdrawable only after the epoch of `n` plus half the vector.
    (slashedCond : val.slashed = true → (getCurrentEpoch n.state).toNat +
      preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2 < val.withdrawableEpoch.toNat)
    -- The effective balance at `m` is at most the balance plus the downward band.
    (hyst : effectiveAt m i ≤ actualBalanceAt m i + preset.downwardBand)
    -- The potential claim holds along `rm`, from `z` to the epoch start `m`.
    (claim : EpochClaim (config := config) (checks := checks) x z high i rm) :
    -- The claim holds one epoch on, at the next epoch start `n`.
    EpochClaim (config := config) (checks := checks) x z high i
      (rm.append (ins.snoc (Step.slot ok))) := by
  classical
  obtain ⟨events, replay, ih⟩ := claim
  have mp := fork_le_of_chainSteps ins.chainSteps
  have pn : p.fork ≤ n.fork := (Step.slot ok).chainStep.fork_le
  have hm : Run config checks x m := hz.append rm
  have xm := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps hm.chainSteps)
  have zm := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rm.chainSteps)
  have xz := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps hz.chainSteps)
  -- the events of the segment
  obtain ⟨eseg, hseg⟩ := (ins.snoc (Step.slot ok)).balanceEvents_ok_any_fork high
  have local_ : (ins.snoc (Step.slot ok)).balanceEvents (getCurrentEpoch m.state).toNat =
      .ok eseg := by
    rw [← balanceEvents_eq_of_endpoint_le (ins.snoc (Step.slot ok)) within (by omega)]
    exact hseg
  have whole := balanceEvents_append rm (ins.snoc (Step.slot ok)) high replay hseg
  have crossed := Ctx.cross c hm ins ok below within same step i val found activated exit
    slashedCond hyst local_
  have charge := slashedCharge_run (ins.snoc (Step.slot ok)) x.fork i val found
  have cxIn : (getCurrentEpoch x.state).toNat ≤ high + 1 := by omega
  have pos : 0 < pinFloor config x high
      ((getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat) :=
    c.guard.1.2.2.2.2.2.2.2.2.2.2.2.1 _ (by unfold driftHorizon; omega)
  have hanti : pinFloor config x high
      ((getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat + 1) ≤
        pinFloor config x high
          ((getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat) :=
    PinDrift.Internal.stakeFloorAtWith_anti (Nat.le_succ _)
  have hzero : pinFloor config x high
      ((getCurrentEpoch z.state).toNat - (getCurrentEpoch x.state).toNat) ≤
        pinFloor config x high 0 := PinDrift.Internal.stakeFloorAtWith_anti (Nat.zero_le _)
  have ratio := c.ratio (s := (getCurrentEpoch m.state).toNat -
    (getCurrentEpoch x.state).toNat) (by omega)
  have band : 2 * pinFloor config x high
      ((getCurrentEpoch z.state).toNat - (getCurrentEpoch x.state).toNat) ≤
      3 * pinFloor config x high
        ((getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat) := by omega
  have e1 : (getCurrentEpoch n.state).toNat - (getCurrentEpoch x.state).toNat =
      (getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat + 1 := by omega
  refine ⟨events ++ eseg, whole, ?_⟩
  rw [e1, charge, keyDebits_append]
  have crossed' : (min (actualBalanceAt m i) preset.MAX_EFFECTIVE_BALANCE.toNat +
        preset.downwardBand) *
      pinFloor config x high
        ((getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat + 1) ≤
      (min (actualBalanceAt n i) preset.MAX_EFFECTIVE_BALANCE.toNat + preset.downwardBand) *
          pinFloor config x high
            ((getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat) +
        (preset.MAX_EFFECTIVE_BALANCE.toNat + preset.downwardBand) +
        (keyDebits i eseg + (if val.slashed = false ∧ ∃ w, n.state.validators.data[i]? = some w ∧
            w.slashed = true then newBq preset x.fork else 0)) *
          pinFloor config x high
            ((getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat) := crossed
  have mono : (keyDebits i events + slashedCharge preset x.fork m i) *
      pinFloor config x high
        ((getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat + 1) ≤
      (keyDebits i events + slashedCharge preset x.fork m i) *
        pinFloor config x high
          ((getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat) :=
    Nat.mul_le_mul_left _ hanti
  have stepIneq := chain_step (pinFloor config x high
      ((getCurrentEpoch z.state).toNat - (getCurrentEpoch x.state).toNat))
    (pinFloor config x high
      ((getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat))
    (pinFloor config x high
      ((getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat + 1))
    (preset.MAX_EFFECTIVE_BALANCE.toNat + preset.downwardBand)
    (min (actualBalanceAt m i) preset.MAX_EFFECTIVE_BALANCE.toNat + preset.downwardBand +
      keyDebits i events + slashedCharge preset x.fork m i)
    (min (actualBalanceAt n i) preset.MAX_EFFECTIVE_BALANCE.toNat + preset.downwardBand +
      (keyDebits i events + keyDebits i eseg) +
      (slashedCharge preset x.fork m i + (if val.slashed = false ∧
        ∃ w, n.state.validators.data[i]? = some w ∧ w.slashed = true then newBq preset x.fork
        else 0)))
    (preset.MAX_EFFECTIVE_BALANCE.toNat + preset.downwardBand)
    ((getCurrentEpoch m.state).toNat - (getCurrentEpoch z.state).toNat) pos hanti band ih
    (by linarith only [crossed', mono])
  have e2 : (getCurrentEpoch n.state).toNat - (getCurrentEpoch z.state).toNat =
      (getCurrentEpoch m.state).toNat - (getCurrentEpoch z.state).toNat + 1 := by omega
  rw [e2]
  exact stepIneq

/-- The potential claim carries over the slot step that ends the epoch of a climb state. -/
private theorem Ctx.inv_step {g x z y q p' m : ForkedBeaconState preset} {high : ℕ}
    -- The context `c` holds for the window from X, and the run `hz` goes from X to `z`.
    (c : Ctx config checks g x high) (hz : Run config checks x z)
    -- The fork of the end `y` of the climb is at most the top fork of the context.
    (below : y.fork ≤ c.top)
    -- The climb ends at an epoch at most `high + 1`.
    (within : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- At the start `z` of the climb, the key `i` holds the validator `v0`.
    (i : ℕ) (v0 : Validator) (found0 : z.state.validators.data[i]? = some v0)
    -- The key is unslashed at `z`.
    (unslashed0 : v0.slashed = false)
    -- The activation epoch of `v0` is assigned.
    (activated0 : v0.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- At every state that reaches `y`, the key's exit epoch is after the epoch of `y`.
    (exitLate : ∀ (n : ForkedBeaconState preset) (_rest : Run config checks n y) (w : Validator),
      n.state.validators.data[i]? = some w → (getCurrentEpoch y.state).toNat < w.exitEpoch.toNat)
    -- A slot step takes `q` to `p'`, and the run `rest` goes on to `y`.
    (ok : advanceSlotAcross config checks q = .ok p') (rest : Run config checks p' y)
    -- The run `rm` goes from `z` to `m`, and the run `ins` from `m` to `q`.
    (rm : Run config checks z m) (ins : Run config checks m q)
    -- The state `q` is in the epoch of `m`.
    (cm : getCurrentEpoch m.state = getCurrentEpoch q.state)
    -- The effective balance at `m` is at most the balance plus the downward band.
    (hyst : effectiveAt m i ≤ actualBalanceAt m i + preset.downwardBand)
    -- The potential claim holds along `rm`.
    (claim : EpochClaim (config := config) (checks := checks) x z high i rm)
    -- The step ends in the epoch after that of `q`.
    (stepQ : (getCurrentEpoch p'.state).toNat = (getCurrentEpoch q.state).toNat + 1) :
    -- The claim carries over the step, to the new epoch start `p'`.
    EpochClaim (config := config) (checks := checks) x z high i
      (rm.append (ins.snoc (Step.slot ok))) ∧
    -- The step ran the transition, so the effective balance at `p'` lies in the band of hysteresis.
    effectiveAt p' i ≤ actualBalanceAt p' i + preset.downwardBand := by
  have restEpoch := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)
  have pBelow : p'.fork ≤ c.top := Nat.le_trans (fork_le_of_chainSteps rest.chainSteps) below
  have cmN : (getCurrentEpoch m.state).toNat = (getCurrentEpoch q.state).toNat :=
    congrArg UInt64.toNat cm
  have pPq : p'.fork < .pq := Nat.lt_of_le_of_lt pBelow c.beforePq
  have mPq : m.fork < .pq :=
    Nat.lt_of_le_of_lt (Nat.le_trans (fork_le_of_chainSteps ins.chainSteps)
      (Step.slot ok).chainStep.fork_le) pPq
  obtain ⟨val, found, life⟩ :=
    (rm.registryLifecycle (.inl mPq)).validators i v0 found0
  have activated : val.activationEpoch ≠ FAR_FUTURE_EPOCH := by
    rw [life.activationEpoch activated0]
    exact activated0
  have slashedCond := c.slashed_window hz rm i v0 val found0 found unslashed0
    (getCurrentEpoch p'.state).toNat (by omega)
  have sameQ : getCurrentEpoch q.state = getCurrentEpoch m.state := cm.symm
  have stepP : (getCurrentEpoch p'.state).toNat = (getCurrentEpoch m.state).toNat + 1 := by
    omega
  have exit' : ∀ w, p'.state.validators.data[i]? = some w →
      (getCurrentEpoch m.state).toNat + 1 < w.exitEpoch.toNat := fun w hw => by
    have := exitLate p' rest w hw
    omega
  have claim' := Ctx.advance c hz rm ins ok pBelow (by omega) sameQ stepP i val found
    activated exit' slashedCond hyst claim
  obtain ⟨val', found', -⟩ := ((rm.append (ins.snoc (Step.slot ok))).registryLifecycle
    (.inl pPq)).validators i v0 found0
  have lt : getCurrentEpoch q.state < getCurrentEpoch p'.state :=
    UInt64.lt_iff_toNat_lt.mpr (by omega)
  refine ⟨claim', hysteresis_key
    (c.shared.append (hz.append (rm.append (ins.snoc (Step.slot ok))))) c.genesis ?_ found'⟩
  by_cases fixed : p'.fork ≤ q.fork
  · exact EthLib.Consensus.hysteresis_of_crossing_slot ok c.bands (.inl fixed)
      (UInt64.lt_iff_toNat_lt.mp lt)
  -- The step upgrades the fork, so the window starts from Electra.
  have xq := fork_le_of_chainSteps (hz.append (rm.append ins)).chainSteps
  have eQ : .pectra ≤ q.fork := by
    rcases c.fits with electra | ⟨-, stays⟩
    · exact Nat.le_trans electra xq
    · exact absurd (Nat.le_trans (Nat.le_trans pBelow stays) xq) fixed
  obtain ⟨next, advanced, upgraded⟩ := bind_ok_iff.mp ok
  have first : next.slot % preset.SLOTS_PER_EPOCH = 0 := by
    by_contra inside
    have same := processUpgrades_of_not_due (config := config) (checks := checks)
      (forked := ⟨q.fork, next⟩) (upgradeDue_of_not_first inside)
    exact fixed (by rw [Except.ok.inj (upgraded.symm.trans same)]; exact Nat.le_refl _)
  obtain ⟨vr, br⟩ := mid_data (s := ⟨q.fork, next⟩) (.inl eQ)
    pPq upgraded
  have eN : .pectra ≤ p'.fork := Nat.le_trans eQ (Step.slot ok).chainStep.fork_le
  exact (hysteresis_of_advanceSlot c.bands advanced first).of_data vr br (fun v => by
    simp only [maxEffectiveBalanceAtFork, eN, eQ, ite_true])

/-- The potential claim holds at the start of the epoch of every state of the climb. -/
private theorem Ctx.inv {g x z y : ForkedBeaconState preset} {high : ℕ}
    -- The context `c` holds for the window from X, and the run `hz` goes from X to `z`.
    (c : Ctx config checks g x high) (hz : Run config checks x z)
    -- The fork of the end `y` of the climb is at most the top fork of the context.
    (below : y.fork ≤ c.top)
    -- The climb ends at an epoch at most `high + 1`.
    (within : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- At the start `z` of the climb, the key `i` holds the validator `v0`.
    (i : ℕ) (v0 : Validator) (found0 : z.state.validators.data[i]? = some v0)
    -- The key is unslashed at `z`.
    (unslashed0 : v0.slashed = false)
    -- The activation epoch of `v0` is assigned.
    (activated0 : v0.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- The balance at `z` is at least `MAX_EFFECTIVE_BALANCE`.
    (bal0 : preset.MAX_EFFECTIVE_BALANCE.toNat ≤ actualBalanceAt z i)
    -- The effective balance at `z` is at most the balance plus the downward band.
    (hystZ : effectiveAt z i ≤ actualBalanceAt z i + preset.downwardBand)
    -- At every state that reaches `y`, the key's exit epoch is after the epoch of `y`.
    (exitLate : ∀ (n : ForkedBeaconState preset) (_rest : Run config checks n y) (w : Validator),
      n.state.validators.data[i]? = some w → (getCurrentEpoch y.state).toNat < w.exitEpoch.toNat)
    -- The run `rp` goes from `z` to a state `p` of the climb.
    {p : ForkedBeaconState preset} (rp : Run config checks z p) :
    -- If `p` reaches `y`, so that it comes no later than `y`, there is an epoch start `m`.
    ∀ (_rest : Run config checks p y), ∃ (m : ForkedBeaconState preset)
      (rm : Run config checks z m) (ins : Run config checks m p),
      -- The run `rp` is `rm` from `z` to `m`, then `ins` from `m` to `p`.
      rp = rm.append ins ∧
      -- The state `m` is in the epoch of `p`.
      getCurrentEpoch m.state = getCurrentEpoch p.state ∧
      -- The effective balance at `m` is at most the balance plus the downward band.
      effectiveAt m i ≤ actualBalanceAt m i + preset.downwardBand ∧
      -- The potential claim holds along `rm`.
      EpochClaim (config := config) (checks := checks) x z high i rm := by
  induction rp with
  | nil =>
    intro _
    refine ⟨z, .nil, .nil, rfl, rfl, hystZ, [], rfl, ?_⟩
    have unflagged : ¬ ∃ w, z.state.validators.data[i]? = some w ∧ w.slashed = true := by
      rintro ⟨w, h, hf⟩
      rw [found0] at h
      cases h
      rw [unslashed0] at hf
      cases hf
    have charge : slashedCharge preset x.fork z i = 0 := by simp [slashedCharge, unflagged]
    rw [charge, min_eq_right bal0]
    simp [keyDebits]
  | @snoc q p' pre step ih =>
    intro rest
    obtain ⟨m, rm, ins, eq, cm, hyst, claim⟩ := ih ((Run.nil.snoc step).append rest)
    by_cases same : getCurrentEpoch p'.state = getCurrentEpoch q.state
    · refine ⟨m, rm, ins.snoc step, ?_, cm.trans same.symm, hyst, claim⟩
      rw [eq]
      rfl
    · have bound := ChainStep.epoch_le_succ step.chainStep
      have order := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
      have differ : (getCurrentEpoch p'.state).toNat ≠ (getCurrentEpoch q.state).toNat :=
        fun h => same (UInt64.toNat_inj.mp h)
      cases step with
      | @block fork before after engine signed due ok =>
        exfalso
        apply same
        obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
        simp only [getCurrentEpoch, processBlock_slot run.processedOk]
      | slot ok =>
        obtain ⟨claim', hystP⟩ := Ctx.inv_step c hz below within i v0 found0 unslashed0 activated0
          exitLate ok rest rm ins cm hyst claim (by omega)
        refine ⟨p', rm.append (ins.snoc (Step.slot ok)), .nil, ?_, rfl, hystP, claim'⟩
        rw [eq]
        rfl

/-- The arithmetic of the climb: the potential claim gives the floor of the pin. -/
private theorem Ctx.arith {g x : ForkedBeaconState preset} {high : ℕ}
    -- The context `c` holds for the window from X, and the claim runs from epoch `cz` to `ck`.
    (c : Ctx config checks g x high) (cz ck : ℕ)
    -- The epoch `cz` is at or after the epoch of X.
    (xz : (getCurrentEpoch x.state).toNat ≤ cz)
    -- The epoch `ck` is at or after `cz`.
    (zk : cz ≤ ck)
    -- The epoch `ck` is at most `high + 1`, within the window.
    (inside : ck ≤ high + 1)
    -- The slashing charge `sc` is at most the charge for a slashing at the fork of X.
    (B kd sc : ℕ) (hsc : sc ≤ newBq preset x.fork)
    -- The potential claim holds from `cz` to `ck`, with balance `B`, debits `kd` and charge `sc`.
    (claim : 2 * (preset.MAX_EFFECTIVE_BALANCE.toNat + preset.downwardBand) *
        pinFloor config x high (ck - (getCurrentEpoch x.state).toNat) ≤
      2 * (B + preset.downwardBand + (kd + sc)) *
        pinFloor config x high (cz - (getCurrentEpoch x.state).toNat) +
      3 * (preset.MAX_EFFECTIVE_BALANCE.toNat + preset.downwardBand) * (ck - cz)) :
    -- `B + kd` is at least `2/3` of the maximum, less its initial penalty, the band and 1.
    2 * preset.MAX_EFFECTIVE_BALANCE.toNat / 3 -
        preset.MAX_EFFECTIVE_BALANCE.toNat /
          (EthLib.Consensus.parameters preset x.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat -
        preset.downwardBand - 1 ≤ B + kd := by
  have cxIn : (getCurrentEpoch x.state).toNat ≤ high + 1 := by omega
  have ratio0 := c.ratio (s := cz - (getCurrentEpoch x.state).toNat) (by omega)
  have ratioK := c.ratio (s := ck - (getCurrentEpoch x.state).toNat) (by omega)
  have hzero : pinFloor config x high (cz - (getCurrentEpoch x.state).toNat) ≤
      pinFloor config x high 0 := PinDrift.Internal.stakeFloorAtWith_anti (Nat.zero_le _)
  have roomT := c.room
  have unitJ : 1 ≤ high + 2 - (getCurrentEpoch x.state).toNat := by omega
  have phi : 2 * pinFloor config x high (cz - (getCurrentEpoch x.state).toNat) ≤
      3 * pinFloor config x high (ck - (getCurrentEpoch x.state).toNat) := by omega
  exact final_arith preset.MAX_EFFECTIVE_BALANCE.toNat preset.downwardBand (newBq preset x.fork) B
    kd (kd + sc) (pinFloor config x high (cz - (getCurrentEpoch x.state).toNat))
    (pinFloor config x high (ck - (getCurrentEpoch x.state).toNat)) (ck - cz)
    (high + 2 - (getCurrentEpoch x.state).toNat) _ claim phi (by omega) (by omega) (by omega)
    (by omega) c.margin

/-- A key's balance plus its debits stays above the floor of the pin, before the climb ends. -/
private theorem Ctx.claimAt {g x z y p : ForkedBeaconState preset} {high : ℕ}
    -- The context `c` holds for the window from X, and the run `hz` goes from X to `z`.
    (c : Ctx config checks g x high) (hz : Run config checks x z)
    -- The fork of the end `y` of the climb is at most the top fork of the context.
    (below : y.fork ≤ c.top)
    -- The climb ends at an epoch at most `high + 1`.
    (within : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- At the start `z` of the climb, the key `i` holds the validator `v0`.
    (i : ℕ) (v0 : Validator) (found0 : z.state.validators.data[i]? = some v0)
    -- The key is unslashed at `z`.
    (unslashed0 : v0.slashed = false)
    -- The activation epoch of `v0` is assigned.
    (activated0 : v0.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- The balance at `z` is at least `MAX_EFFECTIVE_BALANCE`.
    (bal0 : preset.MAX_EFFECTIVE_BALANCE.toNat ≤ actualBalanceAt z i)
    -- The effective balance at `z` is at most the balance plus the downward band.
    (hystZ : effectiveAt z i ≤ actualBalanceAt z i + preset.downwardBand)
    -- At every state that reaches `y`, the key's exit epoch is after the epoch of `y`.
    (exitLate : ∀ (n : ForkedBeaconState preset) (_rest : Run config checks n y) (w : Validator),
      n.state.validators.data[i]? = some w → (getCurrentEpoch y.state).toNat < w.exitEpoch.toNat)
    -- The run `rp` goes from `z` to `p`, and the run `rest` from `p` to `y`.
    (rp : Run config checks z p) (rest : Run config checks p y)
    -- The state `p` is in an epoch before that of `y`, so the key cannot yet have exited.
    (lt : (getCurrentEpoch p.state).toNat < (getCurrentEpoch y.state).toNat) :
    -- The run `rp` replays to `events`, from its steps that start at an epoch at most `high + 1`.
    ∃ events, rp.balanceEvents high = .ok events ∧
      -- Its balance at `p` plus debits is at least `2/3` of the maximum, less its penalty, band, 1.
      2 * preset.MAX_EFFECTIVE_BALANCE.toNat / 3 -
        preset.MAX_EFFECTIVE_BALANCE.toNat /
          (EthLib.Consensus.parameters preset x.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat -
        preset.downwardBand - 1 ≤ actualBalanceAt p i + keyDebits i events := by
  classical
  obtain ⟨m, rm, ins, eq, cm, hyst, events, replay, ih⟩ :=
    c.inv hz below within i v0 found0 unslashed0 activated0 bal0 hystZ exitLate rp rest
  have pBelow : p.fork ≤ c.top := Nat.le_trans (fork_le_of_chainSteps rest.chainSteps) below
  have mPq : m.fork < .pq :=
    Nat.lt_of_le_of_lt (Nat.le_trans (fork_le_of_chainSteps ins.chainSteps) pBelow) c.beforePq
  have hm : Run config checks x m := hz.append rm
  obtain ⟨val, found, life⟩ :=
    (rm.registryLifecycle (.inl mPq)).validators i v0 found0
  have activated : val.activationEpoch ≠ FAR_FUTURE_EPOCH := by
    rw [life.activationEpoch activated0]
    exact activated0
  have cmN : (getCurrentEpoch m.state).toNat = (getCurrentEpoch p.state).toNat :=
    congrArg UInt64.toNat cm
  have restEpoch := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)
  obtain ⟨eins, hins⟩ := ins.balanceEvents_ok_any_fork high
  have local_ : ins.balanceEvents (getCurrentEpoch m.state).toNat = .ok eins := by
    rw [← balanceEvents_eq_of_endpoint_le (high := high)
      (localHigh := (getCurrentEpoch m.state).toNat) ins (by omega) (by omega)]
    exact hins
  have exit' : ∀ w, p.state.validators.data[i]? = some w →
      (getCurrentEpoch m.state).toNat + 1 < w.exitEpoch.toNat := fun w hw => by
    have := exitLate p rest w hw
    omega
  have slashedCond :=
    c.slashed_window hz rm i v0 val found0 found unslashed0
    (getCurrentEpoch p.state).toNat (by omega)
  have inside := Ctx.inside c hm ins pBelow (by omega) cm.symm i val found activated exit'
    slashedCond hyst
    local_
  have charge := slashedCharge_run ins x.fork i val found
  have whole := balanceEvents_append rm ins high replay hins
  refine ⟨events ++ eins, by rw [eq]; exact whole, ?_⟩
  -- the arithmetic of the climb
  have xz := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps hz.chainSteps)
  have zm := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rm.chainSteps)
  have e2 : min (actualBalanceAt m i) preset.MAX_EFFECTIVE_BALANCE.toNat ≤ actualBalanceAt p i +
      (keyDebits i eins + (if val.slashed = false ∧ ∃ w, p.state.validators.data[i]? = some w ∧
        w.slashed = true then newBq preset x.fork else 0)) := by
    have := inside
    unfold keyDebits
    unfold newBq
    simpa using this
  have step : min (actualBalanceAt m i) preset.MAX_EFFECTIVE_BALANCE.toNat +
      preset.downwardBand + keyDebits i events + slashedCharge preset x.fork m i ≤
      actualBalanceAt p i + preset.downwardBand + keyDebits i (events ++ eins) +
        slashedCharge preset x.fork p i := by
    rw [keyDebits_append, charge]
    omega
  have chargeLe : slashedCharge preset x.fork p i ≤ newBq preset x.fork := by
    unfold slashedCharge
    split <;> omega
  have h1 : 2 * (preset.MAX_EFFECTIVE_BALANCE.toNat + preset.downwardBand) *
      pinFloor config x high
        ((getCurrentEpoch p.state).toNat - (getCurrentEpoch x.state).toNat) ≤
      2 * (actualBalanceAt p i + preset.downwardBand +
        (keyDebits i (events ++ eins) + slashedCharge preset x.fork p i)) *
        pinFloor config x high
          ((getCurrentEpoch z.state).toNat - (getCurrentEpoch x.state).toNat) +
      3 * (preset.MAX_EFFECTIVE_BALANCE.toNat + preset.downwardBand) *
        ((getCurrentEpoch p.state).toNat - (getCurrentEpoch z.state).toNat) := by
    rw [← cmN]
    refine ih.trans ?_
    have := Nat.mul_le_mul_right (pinFloor config x high
      ((getCurrentEpoch z.state).toNat - (getCurrentEpoch x.state).toNat))
      (Nat.mul_le_mul_left 2 step)
    have e : actualBalanceAt p i + preset.downwardBand + keyDebits i (events ++ eins) +
        slashedCharge preset x.fork p i = actualBalanceAt p i + preset.downwardBand +
          (keyDebits i (events ++ eins) + slashedCharge preset x.fork p i) := by omega
    rw [e] at this
    omega
  exact c.arith (getCurrentEpoch z.state).toNat (getCurrentEpoch p.state).toNat xz
    (by omega) (by omega) _ _ _ chargeLe h1

/-- A prefix of a list of events debits a key at most as much as the list. -/
private theorem keyDebits_le_of_prefix (i : ℕ) {a b : List (BalanceEvent preset)} (h : a <+: b) :
    keyDebits i a ≤ keyDebits i b := by
  obtain ⟨t, rfl⟩ := h
  rw [keyDebits_append]
  omega

/-- A state of the climb that precedes its end has the floor of the pin. -/
private theorem Ctx.floorRun {g x z y p w : ForkedBeaconState preset} {high : ℕ}
    -- The context `c` holds for the window from X, and the run `hz` goes from X to `z`.
    (c : Ctx config checks g x high) (hz : Run config checks x z)
    -- The fork of the end `y` of the climb is at most the top fork of the context.
    (below : y.fork ≤ c.top)
    -- The climb ends at an epoch at most `high + 1`.
    (within : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- At the start `z` of the climb, the key `i` holds the validator `v0`.
    (i : ℕ) (v0 : Validator) (found0 : z.state.validators.data[i]? = some v0)
    -- The key is unslashed at `z`.
    (unslashed0 : v0.slashed = false)
    -- The activation epoch of `v0` is assigned.
    (activated0 : v0.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- The balance at `z` is at least `MAX_EFFECTIVE_BALANCE`.
    (bal0 : preset.MAX_EFFECTIVE_BALANCE.toNat ≤ actualBalanceAt z i)
    -- The effective balance at `z` is at most the balance plus the downward band.
    (hystZ : effectiveAt z i ≤ actualBalanceAt z i + preset.downwardBand)
    -- At every state that reaches `y`, the key's exit epoch is after the epoch of `y`.
    (exitLate : ∀ (n : ForkedBeaconState preset) (_rest : Run config checks n y) (w : Validator),
      n.state.validators.data[i]? = some w → (getCurrentEpoch y.state).toNat < w.exitEpoch.toNat)
    -- The run `rp` goes from `z` to `p`; from `p`, `rest` reaches `w` and `restY` reaches `y`.
    (rp : Run config checks z p) (rest : Run config checks p w) (restY : Run config checks p y)
    -- The state `p` is in an epoch before that of `y`.
    (lt : (getCurrentEpoch p.state).toNat < (getCurrentEpoch y.state).toNat)
    -- The debits are those of the run `rp` then `rest`, which contains `p`, replayed to `Ef`.
    {Ef : List (BalanceEvent preset)} (hEf : (rp.append rest).balanceEvents high = .ok Ef) :
    -- Its balance at `p` plus debits is at least `2/3` of the maximum, less its penalty, band, 1.
    2 * preset.MAX_EFFECTIVE_BALANCE.toNat / 3 -
        preset.MAX_EFFECTIVE_BALANCE.toNat /
          (EthLib.Consensus.parameters preset x.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat -
        preset.downwardBand - 1 ≤ actualBalanceAt p i + keyDebits i Ef := by
  obtain ⟨events, replay, bound⟩ := c.claimAt hz below within i v0 found0 unslashed0 activated0
    bal0 hystZ exitLate rp restY lt
  obtain ⟨before, beforeOk, prefix_⟩ := Run.balanceEvents_prefix rp rest high Ef hEf
  rw [replay] at beforeOk
  cases beforeOk
  have := keyDebits_le_of_prefix i prefix_
  omega

/-- The end of the climb, the first state of the last epoch, has the floor of the pin too. -/
private theorem Ctx.claimEnd {g x z y zz n : ForkedBeaconState preset} {high : ℕ}
    -- The context `c` holds for the window from X, and the run `hz` goes from X to `z`.
    (c : Ctx config checks g x high) (hz : Run config checks x z)
    -- The fork of the end `y` of the climb is at most the top fork of the context.
    (below : y.fork ≤ c.top)
    -- The climb ends at an epoch at most `high + 1`.
    (within : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- At the start `z` of the climb, the key `i` holds the validator `v0`.
    (i : ℕ) (v0 : Validator) (found0 : z.state.validators.data[i]? = some v0)
    -- The key is unslashed at `z`.
    (unslashed0 : v0.slashed = false)
    -- The activation epoch of `v0` is assigned.
    (activated0 : v0.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- The balance at `z` is at least `MAX_EFFECTIVE_BALANCE`.
    (bal0 : preset.MAX_EFFECTIVE_BALANCE.toNat ≤ actualBalanceAt z i)
    -- The effective balance at `z` is at most the balance plus the downward band.
    (hystZ : effectiveAt z i ≤ actualBalanceAt z i + preset.downwardBand)
    -- At every state that reaches `y`, the key's exit epoch is after the epoch of `y`.
    (exitLate : ∀ (n : ForkedBeaconState preset) (_rest : Run config checks n y) (w : Validator),
      n.state.validators.data[i]? = some w → (getCurrentEpoch y.state).toNat < w.exitEpoch.toNat)
    -- The run `pre0` goes from `z` to `zz`, and a slot step takes `zz` to `n`.
    (pre0 : Run config checks z zz) (ok : advanceSlotAcross config checks zz = .ok n)
    -- The run `rest0` goes from `n` to `y`.
    (rest0 : Run config checks n y)
    -- The step ends in the epoch after that of `zz`.
    (stepN : (getCurrentEpoch n.state).toNat = (getCurrentEpoch zz.state).toNat + 1)
    {Ef : List (BalanceEvent preset)}
    -- The run `pre0` and the step replay to `Ef`, from steps that start by epoch `high + 1`.
    (hEf : (pre0.snoc (Step.slot ok)).balanceEvents high = .ok Ef) :
    -- Its balance at `n` plus debits is at least `2/3` of the maximum, less its penalty, band, 1.
    2 * preset.MAX_EFFECTIVE_BALANCE.toNat / 3 -
        preset.MAX_EFFECTIVE_BALANCE.toNat /
          (EthLib.Consensus.parameters preset x.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat -
        preset.downwardBand - 1 ≤ actualBalanceAt n i + keyDebits i Ef := by
  obtain ⟨m, rm, ins, eq, cm, hyst, claim⟩ := c.inv hz below within i v0 found0 unslashed0
    activated0 bal0 hystZ exitLate pre0 ((Run.nil.snoc (Step.slot ok)).append rest0)
  obtain ⟨claim', -⟩ := Ctx.inv_step c hz below within i v0 found0 unslashed0 activated0
    exitLate ok rest0 rm ins cm hyst claim stepN
  obtain ⟨events, replay, ineq⟩ := claim'
  have same : pre0.snoc (Step.slot ok) = rm.append (ins.snoc (Step.slot ok)) := by
    rw [eq]
    rfl
  rw [same, replay] at hEf
  cases hEf
  have xz := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps hz.chainSteps)
  have zk := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps
    (pre0.snoc (Step.slot ok)).chainSteps)
  have restEpoch := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest0.chainSteps)
  have chargeLe : slashedCharge preset x.fork n i ≤ newBq preset x.fork := by
    unfold slashedCharge
    split <;> omega
  have := c.arith (getCurrentEpoch z.state).toNat (getCurrentEpoch n.state).toNat xz zk
    (by omega) (min (actualBalanceAt n i) preset.MAX_EFFECTIVE_BALANCE.toNat) (keyDebits i Ef) _
    chargeLe
    (by
      have e : min (actualBalanceAt n i) preset.MAX_EFFECTIVE_BALANCE.toNat + preset.downwardBand +
          (keyDebits i Ef + slashedCharge preset x.fork n i) =
          min (actualBalanceAt n i) preset.MAX_EFFECTIVE_BALANCE.toNat + preset.downwardBand +
            keyDebits i Ef + slashedCharge preset x.fork n i := by omega
      rw [e]
      exact ineq)
  have := Nat.min_le_left (actualBalanceAt n i) preset.MAX_EFFECTIVE_BALANCE.toNat
  omega

/-- Every state on the balance path of the climb has the key, and the floor of the pin. -/
private theorem Ctx.floors {g x z y zz n : ForkedBeaconState preset} {high : ℕ}
    -- The context `c` holds for the window from X, and the run `hz` goes from X to `z`.
    (c : Ctx config checks g x high) (hz : Run config checks x z)
    -- The fork of the end `y` of the climb is at most the top fork of the context.
    (below : y.fork ≤ c.top)
    -- The climb ends at an epoch at most `high + 1`.
    (within : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- At the start `z` of the climb, the key `i` holds the validator `v0`.
    (i : ℕ) (v0 : Validator) (found0 : z.state.validators.data[i]? = some v0)
    -- The key is unslashed at `z`.
    (unslashed0 : v0.slashed = false)
    -- The activation epoch of `v0` is assigned.
    (activated0 : v0.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- The balance at `z` is at least `MAX_EFFECTIVE_BALANCE`.
    (bal0 : preset.MAX_EFFECTIVE_BALANCE.toNat ≤ actualBalanceAt z i)
    -- The effective balance at `z` is at most the balance plus the downward band.
    (hystZ : effectiveAt z i ≤ actualBalanceAt z i + preset.downwardBand)
    -- At every state that reaches `y`, the key's exit epoch is after the epoch of `y`.
    (exitLate : ∀ (n : ForkedBeaconState preset) (_rest : Run config checks n y) (w : Validator),
      n.state.validators.data[i]? = some w → (getCurrentEpoch y.state).toNat < w.exitEpoch.toNat)
    -- The run `pre0` goes from `z` to `zz`, and a slot step takes `zz` to `n`.
    (pre0 : Run config checks z zz) (ok : advanceSlotAcross config checks zz = .ok n)
    -- The run `rest0` goes from `n` to `y`.
    (rest0 : Run config checks n y)
    -- The step ends in the epoch after that of `zz`.
    (stepN : (getCurrentEpoch n.state).toNat = (getCurrentEpoch zz.state).toNat + 1)
    {Ef : List (BalanceEvent preset)}
    -- The run `pre0` and the step replay to `Ef`, from steps that start by epoch `high + 1`.
    (hEf : (pre0.snoc (Step.slot ok)).balanceEvents high = .ok Ef) :
    -- Take a state `p` on the balance path of `pre0` and the step.
    ∀ p ∈ (pre0.snoc (Step.slot ok)).balancePath,
      -- The key is in the registry at `p`.
      (∃ val, p.state.validators.data[i]? = some val) ∧
        -- Its balance at `p` plus debits is at least 2/3 of the maximum, less its penalty, band, 1.
        2 * preset.MAX_EFFECTIVE_BALANCE.toNat / 3 -
          preset.MAX_EFFECTIVE_BALANCE.toNat /
            (EthLib.Consensus.parameters preset x.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat -
          preset.downwardBand - 1 ≤ actualBalanceAt p i + keyDebits i Ef := by
  have nY := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest0.chainSteps)
  have nBelow : n.fork ≤ c.top := Nat.le_trans (fork_le_of_chainSteps rest0.chainSteps) below
  have nPq : n.fork < .pq := Nat.lt_of_le_of_lt nBelow c.beforePq
  -- a state of the run before the last step
  have runState : ∀ (p : ForkedBeaconState preset) (rp : Run config checks z p)
      (rest : Run config checks p zz), pre0 = rp.append rest →
      (∃ val, p.state.validators.data[i]? = some val) ∧
        2 * preset.MAX_EFFECTIVE_BALANCE.toNat / 3 -
          preset.MAX_EFFECTIVE_BALANCE.toNat /
            (EthLib.Consensus.parameters preset x.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat -
          preset.downwardBand - 1 ≤ actualBalanceAt p i + keyDebits i Ef := by
    intro p rp rest eq
    have pz := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)
    obtain ⟨val, found, -⟩ := (rp.registryLifecycle (.inl (Nat.lt_of_le_of_lt
      (Nat.le_trans (fork_le_of_chainSteps rest.chainSteps) (Step.slot ok).chainStep.fork_le)
        nPq))).validators i v0 found0
    refine ⟨⟨val, found⟩, ?_⟩
    refine c.floorRun hz below within i v0 found0 unslashed0 activated0 bal0 hystZ exitLate rp
      (rest.snoc (Step.slot ok)) ((rest.snoc (Step.slot ok)).append rest0) (by omega) ?_
    rw [eq] at hEf
    exact hEf
  intro p member
  simp only [Run.balancePath, List.mem_append] at member
  rcases member with member | member
  · rcases Run.mem_balancePath_split pre0 member with ⟨rp, rest, eq⟩ |
      ⟨q, n', rq, ok', rest, adv, eq, -, hp, upgrades⟩
    · exact runState p rp rest eq
    · have step := runState n' (rq.snoc (Step.slot ok')) rest eq
      have qFork : x.fork ≤ q.fork :=
        Nat.le_trans (fork_le_of_chainSteps hz.chainSteps) (fork_le_of_chainSteps rq.chainSteps)
      have data := mid_data (config := config) (checks := checks) (s := ⟨q.fork, adv⟩)
        ((c.fits_at (hz.append rq) (Nat.le_trans (Nat.le_trans
          (fork_le_of_chainSteps rest.chainSteps)
          (fork_le_of_chainSteps (Run.nil.snoc (Step.slot ok)).chainSteps)) nBelow)).imp_right
          (·.2))
        (Nat.lt_of_le_of_lt (fork_le_of_chainSteps rest.chainSteps)
          (Nat.lt_of_le_of_lt (fork_le_of_chainSteps (Run.nil.snoc (Step.slot ok)).chainSteps)
            nPq)) upgrades
      subst hp
      obtain ⟨⟨val, found⟩, bound⟩ := step
      refine ⟨⟨val, ?_⟩, ?_⟩
      · simpa [data.1] using found
      · have : actualBalanceAt ⟨q.fork, adv⟩ i = actualBalanceAt n' i := by
          simp only [actualBalanceAt, data.2]
        rw [this]
        exact bound
  · obtain ⟨adv, advOk, upgrades⟩ := bind_ok_iff.mp ok
    simp only [Step.balancePath, advOk, Except.toOption, List.mem_cons, List.not_mem_nil,
      or_false] at member
    rcases member with rfl | rfl | rfl
    · exact runState _ pre0 .nil rfl
    · have data := mid_data (config := config) (checks := checks) (s := ⟨zz.fork, adv⟩)
        ((c.fits_at (hz.append pre0) nBelow).imp_right (·.2)) nPq upgrades
      obtain ⟨val, found, -⟩ :=
        ((pre0.snoc (Step.slot ok)).registryLifecycle
          (.inl nPq)).validators i v0 found0
      refine ⟨⟨val, ?_⟩, ?_⟩
      · simpa [data.1] using found
      · have := c.claimEnd hz below within i v0 found0 unslashed0 activated0 bal0 hystZ exitLate
          pre0 ok rest0 stepN hEf
        have e : actualBalanceAt ⟨zz.fork, adv⟩ i = actualBalanceAt n i := by
          simp only [actualBalanceAt, data.2]
        rw [e]
        exact this
    · obtain ⟨val, found, -⟩ :=
        ((pre0.snoc (Step.slot ok)).registryLifecycle
          (.inl nPq)).validators i v0 found0
      exact ⟨⟨val, found⟩, c.claimEnd hz below within i v0 found0 unslashed0 activated0 bal0 hystZ
        exitLate pre0 ok rest0 stepN hEf⟩

end Epoch

/-- The last step of the floor of a new key, in naturals.

The effective balance is at least the least of three bounds.

It is therefore at least the stake of the pin, less the increment.

The debits are added back. -/
private theorem final_floor (A inc S effZ effN K : ℕ) (hA : A ≤ K) (hZ : K ≤ effZ)
    (h : min effZ (min K (A - 1 - S + 1 - inc)) ≤ effN) : A - inc ≤ effN + S := by
  rw [min_eq_right ((min_le_left _ _).trans hZ)] at h
  simp only [Nat.min_def] at h
  split_ifs at h <;> omega

/-! ## The effective balance of a new key -/

/-- A key with an activation epoch two epochs ahead holds the largest effective balance there. -/
theorem Run.funded_at_start {g x z : ForkedBeaconState preset}
    -- The run `shared` goes to X from a genesis state `g` built from deposits.
    (shared : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The two largest effective balances and the activation balance are whole increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The run `pre` goes from X to `z`.
    (pre : Run config checks x z) (beforePq : z.fork < .pq)
    -- At `z`, the key `i` holds the validator `v0`.
    (i : ℕ) {v0 : Validator} (found0 : z.state.validators.data[i]? = some v0)
    -- The activation epoch of `v0` is assigned.
    (actNeFar : v0.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- The activation epoch of `v0` is two epochs after the epoch of `z`.
    (act : (getCurrentEpoch z.state).toNat + 2 = v0.activationEpoch.toNat) :
    -- The key is funded: its balance is at least the maximum `MAX_EFFECTIVE_BALANCE`.
    v0.slashed = false ∧ preset.MAX_EFFECTIVE_BALANCE.toNat ≤ actualBalanceAt z i ∧
      -- Its effective balance is at most its balance plus the downward band.
      effectiveAt z i ≤ actualBalanceAt z i + preset.downwardBand ∧
      -- Its effective balance is at least the maximum.
      preset.MAX_EFFECTIVE_BALANCE.toNat ≤ effectiveAt z i := by
  have actBound := v0.activationEpoch.toNat_lt
  have finite : getCurrentEpoch z.state < FAR_FUTURE_EPOCH :=
    UInt64.lt_iff_toNat_lt.mpr (by
      have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      omega)
  have plusOne : (getCurrentEpoch z.state + 1).toNat = (getCurrentEpoch z.state).toNat + 1 := by
    rw [UInt64.toNat_add]
    have : (1 : UInt64).toNat = 1 := rfl
    rw [this]
    have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    exact Nat.mod_eq_of_lt (by omega)
  have lessAct : getCurrentEpoch z.state + 1 < v0.activationEpoch :=
    UInt64.lt_iff_toNat_lt.mpr (by rw [plusOne]; omega)
  -- The key is not active yet, so it has no exit.
  have noExit : v0.exitEpoch = FAR_FUTURE_EPOCH := by
    apply Classical.byContradiction
    intro assigned
    have reached := UInt64.le_iff_toNat_le.mp
      ((shared.append pre).exit_activated genesis beforePq i v0 found0 assigned)
    omega
  -- The key keeps its activation reserve, at every fork.
  obtain ⟨funded, maxLe, unslashed⟩ : ((getCurrentEpoch z.state).toNat + 1 <
        v0.activationEpoch.toNat → ∃ balance, z.state.balances.data[i]? = some balance ∧
          v0.effectiveBalance ≤ balance) ∧
      preset.MAX_EFFECTIVE_BALANCE ≤ v0.effectiveBalance ∧ v0.slashed = false := by
    by_cases electraZ : .pectra ≤ z.fork
    · exact (Internal.run_eligible_balance (shared.append pre) genesis caps aligned
        finite).2
        electraZ i v0 found0 noExit (Or.inl actNeFar)
        (UInt64.lt_iff_toNat_lt.mpr (by have := UInt64.lt_iff_toNat_lt.mp lessAct; omega))
    · obtain ⟨maxLe, funded, unslashed⟩ := Internal.run_scheduled_reserve (shared.append pre)
        genesis caps aligned finite (Nat.lt_of_not_le electraZ) i v0 found0 noExit
        (by omega) actNeFar
      exact ⟨funded, maxLe, unslashed⟩
  obtain ⟨bal, hbal, effLe⟩ := funded (by
    have := UInt64.lt_iff_toNat_lt.mp lessAct
    omega)
  refine ⟨unslashed, ?_, ?_, ?_⟩
  · have := UInt64.le_iff_toNat_le.mp (UInt64.le_trans maxLe effLe)
    simpa [actualBalanceAt, hbal] using this
  · have := UInt64.le_iff_toNat_le.mp effLe
    simp only [effectiveAt, actualBalanceAt, found0, hbal, Option.map_some, Option.getD_some]
    omega
  · have := UInt64.le_iff_toNat_le.mp maxLe
    simpa [effectiveAt, found0] using this

open DirectSafety.Apriori.Internal in
/-- A key created on the run keeps its effective balance near two thirds of the maximum. -/
theorem Run.new_key_effective_floor {g x y : ForkedBeaconState preset}
    -- A run `shared` leads from `g` to the split `x`.
    (shared : Run config checks g x)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset meets the conditions of the direct-safety proof.
    (parameters : DirectSafety.Parameters preset)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The two largest effective balances and the activation balance are whole increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (high : ℕ)
    -- Under the guard at the split, the key's effective balance at the end of the window is large.
    (guard : pinGuardAt config x high)
    -- A run `tail` leads from `x` to `y`.
    (tail : Run config checks x y)
    -- The tail ends before Gloas when `x` is before Gloas.
    (flag : x.fork < .glamsterdam → y.fork < .glamsterdam)
    -- From Gloas a state of the window up to the fork of `y` has at most `2^40` keys.
    (small : ∀ {m : ForkedBeaconState preset}, Run config checks x m → m.fork ≤ y.fork →
      (getCurrentEpoch m.state).toNat ≤ high + 1 → .glamsterdam ≤ m.fork →
        m.state.validators.data.size ≤ 2 ^ 40)
    -- The tail starts from Electra, or it stays in the fork of `x` from Altair.
    (fits : .pectra ≤ x.fork ∨ (.altair ≤ x.fork ∧ y.fork ≤ x.fork))
    -- The tail ends before PQ, whose upgrade rewrites the keys and exits unregistered validators.
    (beforePq : y.fork < .pq)
    -- The epoch of `y` is at most `high + 1`.
    (within : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The seed lookahead is at least three epochs.
    (window : preset.SeedLookaheadAtLeastThree)
    -- The minimum withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The increment is positive and at most the upward band.
    (bands : preset.IncrementWithinUpwardBand)
    -- The preset has the facts that the pin needs.
    (facts : PinPresetFacts preset)
    (i : ℕ)
    -- At the split the key is absent, or not active by the epoch after the split.
    (pending : ∀ v, x.state.validators.data[i]? = some v →
      (getCurrentEpoch x.state).toNat + 1 < v.activationEpoch.toNat)
    -- The key is active at the end.
    (active : isActiveAt y.state (getCurrentEpoch y.state) i = true)
    -- The replay of `tail`, for the steps that start by epoch `high + 1`, gives `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    -- Two thirds of `MAX_EFFECTIVE_BALANCE`, less the losses below, is at most the right side.
    2 * preset.MAX_EFFECTIVE_BALANCE.toNat / 3 -
        -- The initial slashing penalty is lost, at the slashing quotient of the fork of `x`.
        preset.MAX_EFFECTIVE_BALANCE.toNat /
          (EthLib.Consensus.parameters preset x.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat -
        -- The downward band and an increment are lost too.
        preset.downwardBand - preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
      -- The right side is the effective balance at the end, its sync debits and partial payments.
      effectiveAt y i + (events.map (PinDrift.Internal.syncDebit i)).sum +
        (events.map (floorPartialDebit i.toUInt64)).sum := by
  -- The potential, the least of balance and maximum plus the band, follows the floor path.
  classical
  obtain ⟨wa, foundA, activeA⟩ := isActiveAt_eq_true_iff.mp active
  have assignedA := Consensus.Internal.assigned_of_active activeA
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activeA
  have exitGt := UInt64.lt_iff_toNat_lt.mp activeA.2
  have lowA := UInt64.le_iff_toNat_le.mp activeA.1
  obtain ⟨z, pre, post, v0, vy, split, found0, foundY, sameAct, actEq, actLe⟩ :=
    PinDrift.Internal.Run.start_state tail (.inl beforePq) window i pending
      ⟨wa, foundA, assignedA, activeA.1⟩ fun vy found => by
      obtain rfl := Option.some.inj (found.symm.trans foundA)
      omega
  obtain rfl := Option.some.inj (foundY.symm.trans foundA)
  have farToNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have exitBound := vy.exitEpoch.toNat_lt
  have xz := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
  have zy := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps post.chainSteps)
  have actNeFar : v0.activationEpoch ≠ FAR_FUTURE_EPOCH := by
    intro h
    rw [sameAct] at h
    have := congrArg UInt64.toNat h
    omega
  have actZ : (getCurrentEpoch z.state).toNat + 2 = v0.activationEpoch.toNat := by
    rw [sameAct]
    exact actEq
  obtain ⟨unslashed, bal0, hystZ, effZ⟩ :=
    PinDrift.Internal.Run.funded_at_start shared genesis caps aligned pre
      (Nat.lt_of_le_of_lt (fork_le_of_chainSteps post.chainSteps) beforePq) i found0 actNeFar actZ
  have exitLate : ∀ (n : ForkedBeaconState preset) (_rest : Run config checks n y)
      (w : Validator), n.state.validators.data[i]? = some w →
      (getCurrentEpoch y.state).toNat < w.exitEpoch.toNat := by
    intro n rest w found
    obtain ⟨later, foundL, life⟩ :=
      (rest.registryLifecycle (.inl beforePq)).validators i w found
    have same : later = vy := Option.some.inj (foundL.symm.trans foundY)
    subst same
    by_cases assigned : w.exitEpoch = FAR_FUTURE_EPOCH
    · rw [assigned, farToNat]
      omega
    · rw [← life.exitEpoch assigned]
      exact exitGt
  have xBeforePq : x.fork < .pq :=
    Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) beforePq
  obtain ⟨room, big⟩ := PinDrift.Internal.first_floor_of_guard shared genesis caps aligned
    guard (shared.not_legacyKeyCollision_of_lt_pq xBeforePq) facts
  let c : Ctx config checks g x high :=
    { shared := shared, genesis := genesis, parameters := parameters, caps := caps,
      aligned := aligned, twoSlots := twoSlots, top := y.fork, flag := flag, small := small,
      fits := fits, beforePq := beforePq, startBeforePq := xBeforePq, guard := guard,
      delay := delay, vector := facts.vector, big := big, factor :=
        (PinDrift.Internal.PinPresetFacts.reward facts),
      quotientTwo := facts.quotient x.fork, margin := facts.margin x.fork, room := room,
      bands := bands }
  -- the last epoch starts with a slot step
  obtain ⟨zz, n, pre0, ok, rest0, splitPost, hzz, hn⟩ :=
    Run.cross_split post ((getCurrentEpoch y.state).toNat - 1) (by omega) (by omega)
  have nY := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest0.chainSteps)
  have nPq : n.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps rest0.chainSteps) beforePq
  have nIndexable : n.state.RegistryIndexable :=
    (run_justified_separated (shared.append (pre.append (pre0.snoc (Step.slot ok)))) genesis).1
      |>.registryIndexable
  obtain ⟨Ef, hEf⟩ := (pre0.snoc (Step.slot ok)).balanceEvents_ok_any_fork high
  have floors := c.floors pre (show y.fork ≤ y.fork from Nat.le_refl _) within i v0 found0
    unslashed actNeFar bal0 hystZ exitLate pre0 ok rest0 (by omega) hEf
  -- the debits of the climb are debits of the run
  have tailEq : tail = (pre.append (pre0.snoc (Step.slot ok))).append rest0 := by
    rw [split, splitPost, Run.append_assoc]
  obtain ⟨ePre, hePre⟩ := pre.balanceEvents_ok_any_fork high
  have whole := balanceEvents_append pre (pre0.snoc (Step.slot ok)) high hePre hEf
  rw [tailEq] at replayed
  obtain ⟨before, beforeOk, isPrefix⟩ := Run.balanceEvents_prefix
    (pre.append (pre0.snoc (Step.slot ok))) rest0 high events replayed
  rw [whole] at beforeOk
  cases beforeOk
  have debits : keyDebits i Ef ≤ keyDebits i events := by
    have := keyDebits_le_of_prefix i isPrefix
    rw [keyDebits_append] at this
    omega
  -- the balance floor along the climb, and the effective balance by hysteresis
  have nIn : i < z.state.validators.data.size := (Array.getElem?_eq_some_iff.mp found0).1
  have hBal := Run.effective_floor_of_balance_floor (pre0.snoc (Step.slot ok)) nIndexable nPq
    (c.fits_at pre (fork_le_of_chainSteps rest0.chainSteps))
    (Nat.lt_of_lt_of_le (by norm_num) facts.incrementSize) i nIn
    (2 * preset.MAX_EFFECTIVE_BALANCE.toNat / 3 -
        preset.MAX_EFFECTIVE_BALANCE.toNat /
          (EthLib.Consensus.parameters preset x.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat -
        preset.downwardBand - 1 - keyDebits i events) preset.MAX_EFFECTIVE_BALANCE.toNat
    (fun p member => by
      have := (floors p member).2
      omega)
    (fun p member => by
      obtain ⟨⟨val, found⟩, -⟩ := floors p member
      have := UInt64.le_iff_toNat_le.mp
        (Internal.minimum_cap caps (h := p.fork) val)
      simpa [PinTerms.capAt, found] using this)
  have sameEff : effectiveAt y i = effectiveAt n i := by
    have inside : i < n.state.validators.data.size := by
      obtain ⟨val, found, -⟩ :=
        ((pre0.snoc (Step.slot ok)).registryLifecycle
          (.inl nPq)).validators i v0 found0
      exact (Array.getElem?_eq_some_iff.mp found).1
    exact run_same_epoch_effective rest0 (UInt64.toNat_inj.mp (by omega)) i inside
  rw [sameEff]
  have kd : keyDebits i events = (events.map (PinDrift.Internal.syncDebit i)).sum +
      (events.map (floorPartialDebit i.toUInt64)).sum := rfl
  have fin := final_floor
    (2 * preset.MAX_EFFECTIVE_BALANCE.toNat / 3 -
        preset.MAX_EFFECTIVE_BALANCE.toNat /
          (EthLib.Consensus.parameters preset x.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat -
        preset.downwardBand) preset.EFFECTIVE_BALANCE_INCREMENT.toNat (keyDebits i events)
    (effectiveAt z i) (effectiveAt n i) preset.MAX_EFFECTIVE_BALANCE.toNat
    ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans (by omega))) effZ hBal
  omega

end PinDrift.Internal

end

end EthLib.Consensus.Models.Network
