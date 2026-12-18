module

import EthLib.Consensus.Proofs.Transition.InactivityLeakBound
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumDriftBound
import EthLib.Consensus.Proofs.Transition.SlashedFlags
import EthLib.Consensus.Proofs.Transition.LookaheadActive
import Mathlib.Data.Nat.ModEq
import EthLib.Consensus.Proofs.DirectSafety.Apriori.BlockFold
import Mathlib.Algebra.Order.Floor.Div
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinDriftBound.ActiveRise

/-! The pin reserve: the previous-epoch keys' rise and the reserve's assembly. -/

@[expose] public section

namespace EthLib.Consensus.Models.Network
namespace PinDrift

open Base Uint64 Models DirectSafety
open DirectSafety.Apriori.Internal (recordBalance_single)

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

section Terms
variable {g : ForkedBeaconState preset} {split fin pulled anc counted : BeaconState preset fork}
  {V : Finset ValidatorIndex}

namespace Internal

/-- The charge of a charged previous-only key: the run splits at the step that starts its exit. -/
private theorem previousOnlyKeys_charge_site
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- C's run goes from the split to the counted state.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) {v : ValidatorIndex}
    -- The key `v` is a previous-only key: outside `V`, counted in C's quorum but not active at C.
    (member : v ∈ previousOnlyKeys counted V)
    -- C's run has a departure charge of `v`.
    (charged : ∃ c ∈ tailC.departureCharges, c.index =
        v.toNat)
      :
    -- C's run has a prefix `pre` to `a`, a step from `a` to `b`, and a rest `post`.
    ∃ (a b : ForkedBeaconState preset) (pre : Run config checks ⟨fork, split⟩ a)
      (step : Step config checks a b) (post : Run config checks b ⟨fork, counted⟩),
      -- The three parts make up C's run.
      (pre.snoc step).append post = tailC ∧
        -- The step has a departure charge of `v`, so it starts the exit of `v`.
        step.departureCharges.any (·.index == v.toNat) = true ∧
        -- At `a`, the exit epoch of `v` is still the far future epoch.
        (∀ w, a.state.validators.data[v.toNat]? = some w → w.exitEpoch = FAR_FUTURE_EPOCH) ∧
        -- The key `v` is a position of the registry at `a`.
        v.toNat < a.state.validators.data.size ∧
        -- From Electra, the price of its charge due by C's epoch is its effective balance at `a`.
        Internal.exitQ tailC v.toNat = if .pectra ≤ fork then effectiveAt a v.toNat
          -- Before Electra, that price is the cap, the maximum effective balance.
          else preset.MAX_EFFECTIVE_BALANCE.toNat := by
  obtain ⟨c, cMember, cIndex⟩ := charged
  obtain ⟨a, b, pre, step, post, site, vv, w, found, foundB, unset, set, amount, epoch⟩ :=
    tailC.departure_charge_site c cMember
  rw [cIndex] at found foundB
  -- the key exits at C's epoch, so the charge counts
  obtain ⟨wc, foundC, life⟩ :=
    (post.registryLifecycle (.inl (h.beforePq))).validators v.toNat w foundB
  have exitSame := life.exitEpoch set
  obtain ⟨u, foundU, activeBefore, notNow⟩ := previousOnlyKeys_previous_only h member
  have exitC := ((previous_only_iff_exit counted u).mp ⟨activeBefore, notNow⟩).2
  have same : u = wc := Option.some.inj (foundU.symm.trans foundC)
  have counts : c.epoch ≤ (getCurrentEpoch counted).toNat := by
    have exitNat := congrArg UInt64.toNat exitSame
    subst same
    omega
  have exitQEq : Internal.exitQ tailC v.toNat = Internal.chargePrice preset fork c := by
    rcases Internal.exitQ_cases tailC v.toNat with ⟨none, -⟩ | ⟨d, dMember, dIndex, -, dQ⟩
    · exact absurd counts (none c cMember cIndex)
    · rw [dQ, Internal.charge_unique tailC dMember cMember (dIndex.trans cIndex.symm)]
  obtain ⟨d, dMember, dIndex, -⟩ :=
    (Run.nil.snoc step).departure_charge_of_assigned v.toNat vv w found foundB unset set
      (.inl (Nat.lt_of_le_of_lt (fork_le_of_chainSteps post.chainSteps)
        (h.beforePq)))
  refine ⟨a, b, pre, step, post, site, ?_, fun x hx => ?_, ?_, ?_⟩
  · refine List.any_eq_true.mpr ⟨d, ?_, by simpa using dIndex⟩
    simpa [Run.departureCharges] using dMember
  · exact (Option.some.inj (found.symm.trans hx)) ▸ unset
  · exact (Array.getElem?_eq_some_iff.mp found).1
  · simp only [exitQEq, Internal.chargePrice, amount, effectiveAt, found, Option.map_some,
      Option.getD_some]

/-- Within one epoch, a key's balance rises at most by its block credits.

A slot step inside the epoch keeps the balances.

A block step counts the net rise of the balance across it. -/
private theorem same_epoch_balance_le (i high : ℕ) {c a : ForkedBeaconState preset}
    (r : Run config checks c a)
    (same : getCurrentEpoch a.state = getCurrentEpoch c.state)
    (endEpoch : (getCurrentEpoch a.state).toNat ≤ high + 1) :
    actualBalanceAt a i ≤ actualBalanceAt c i + Internal.netScan i high r +
      (Internal.creditScan (fun _ => false) (fun s => decide (s ≠ .rewards)) i high r) := by
  refine Run.induction_of_same_epoch (fun z r' => (getCurrentEpoch z.state).toNat ≤ high + 1 →
      actualBalanceAt z i ≤ actualBalanceAt c i + Internal.netScan i high r' +
        (Internal.creditScan (fun _ => false) (fun s => decide (s ≠ .rewards)) i high r'))
    (fun _ => by simp [Internal.netScan_nil, Internal.creditScan_nil]) ?_ ?_ r same endEpoch
  · intro f s t engine signed due ok pre' prior within
    have epoch : (getCurrentEpoch t).toNat = (getCurrentEpoch s).toNat := by
      obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
      simp only [getCurrentEpoch, processBlock_slot run.processedOk]
    have before := prior (by simp only at within ⊢; omega)
    have net := Internal.netScan_snoc i high pre' (Step.block engine signed due ok)
    have credit := Internal.creditScan_snoc (fun _ => false) (fun s => decide (s ≠ .rewards)) i high
      pre' (Step.block engine signed due ok)
    simp only at within net credit
    simp only [show (getCurrentEpoch s).toNat ≤ high + 1 by omega, ↓reduceIte] at net credit
    rw [net, credit]
    simp only [Internal.stepNet]
    omega
  · intro middle last cached next pre' ok lastEq cachedOk kept prior within
    subst lastEq
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    have net := Internal.netScan_snoc i high pre' (Step.slot ok)
    have credit := Internal.creditScan_snoc (fun _ => false) (fun s => decide (s ≠ .rewards)) i high
      pre' (Step.slot ok)
    simp only at within kept
    rw [kept] at within
    have before := prior within
    simp only [within, ↓reduceIte] at net credit
    rw [net, credit]
    simp only [Internal.stepNet, actualBalanceAt] at before ⊢
    omega

/-- A slot step that stays in its epoch records no balance event.

It is no epoch's last slot, so no epoch pass runs.

From Electra, the upgrades record no crossing. -/
private theorem slot_events_nil {u w : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks u = .ok w) (electra : .pectra ≤ u.fork)
    (same : getCurrentEpoch w.state = getCurrentEpoch u.state)
    {events : List (BalanceEvent preset)}
    (replayed : (Step.slot ok : Step config checks u w).balanceEvents = .ok events) :
    events = [] := by
  obtain ⟨advanced, _, crossings, -, upgrades, -, crossingOk, branch⟩ :=
    Step.balanceEvents_slot_any_fork ok replayed
  have noCrossings : crossings = [] :=
    DirectSafety.Apriori.Internal.upgradeBalanceReplay_electra_nil
      (u := ⟨u.fork, advanced⟩) electra crossingOk
  rcases branch with ⟨_, eventsEq⟩ | ⟨middle, -, updated, recorded, -, -, -, -, -, -,
      -, _, -, next, nextNat, nextSlot, nextMod, -⟩
  · rw [eventsEq, noCrossings]
  · exfalso
    have mod0 := congrArg UInt64.toNat nextMod
    rw [UInt64.toNat_mod] at mod0
    have sameNat := congrArg UInt64.toNat same
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat,
      (processUpgrades_slot upgrades).trans nextSlot, nextNat, Nat.succ_div] at sameNat
    rw [nextNat] at mod0
    have dvd := Nat.dvd_of_mod_eq_zero mod0
    simp only [dvd, ↓reduceIte] at sameNat
    omega

/-- Within one epoch before PQ, a key has no consolidation credit and no deposit credit. -/
private theorem same_epoch_no_epoch_credits (v : ValidatorIndex) (high : ℕ)
    -- Two states `c` and `a`.
    {c a : ForkedBeaconState preset}
    -- The run `r` leads from `c` to `a`.
    (r : Run config checks c a)
    -- The fork at `c` is Electra or later.
    (electra : .pectra ≤ c.fork) (beforePq : a.fork < .pq)
    -- The run ends in the epoch where it starts.
    (same : getCurrentEpoch a.state = getCurrentEpoch c.state) :
    -- The consolidation credits of `v` in the steps of `r` that start by epoch `high + 1` are 0.
    (Internal.creditScan (fun s => decide (s = .consolidations)) (fun s => decide (s =
      .consolidations))
        v.toNat high r) = 0 ∧
      -- Its deposit credits in the slot steps of `r` that start by epoch `high + 1` are 0.
      (Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) v.toNat high r) = 0 :=
        by
  -- A block step records no consolidation, and a deposit of a block credits no balance.
  --
  -- A slot step inside the epoch records no event.
  --
  -- Each consolidation and deposit event of the run lies in a slot step that crosses an epoch.
  --
  -- So the run has none.
  obtain ⟨events, replayed⟩ := r.balanceEvents_ok_any_fork high
  obtain ⟨deposits, consolidations⟩ :=
    Internal.run_located r beforePq electra high replayed
  -- a slot step of the run starts and ends in the epoch of the run, so it records no event
  have quiet : ∀ (u w : ForkedBeaconState preset) (ok : advanceSlotAcross config checks u = .ok w)
      (es : List (BalanceEvent preset)), r.Contains (Step.slot ok) →
      (Step.slot ok : Step config checks u w).balanceEvents = .ok es → es = [] := by
    intro u w ok es contained replayedEs
    obtain ⟨p1, p2, rfl⟩ := r.contains_split (Step.slot ok) contained
    have uElectra : .pectra ≤ u.fork := Nat.le_trans electra (fork_le_of_chainSteps p1.chainSteps)
    have lo := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps p1.chainSteps)
    have mid := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps
      (Run.nil.snoc (Step.slot ok) : Run config checks u w).chainSteps)
    have hi := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps p2.chainSteps)
    have sameNat := congrArg UInt64.toNat same
    exact slot_events_nil ok uElectra (UInt64.toNat_inj.mp (by omega)) replayedEs
  refine ⟨Nat.le_zero.mp ((Internal.scan_le_events _ _ (· = .consolidations) (by intro s; simp) r
    high v
    replayed).trans (le_of_eq (List.sum_eq_zero fun n member => ?_))),
    Nat.le_zero.mp ((Internal.scan_le_events _ _ (· = .deposits) (by intro s; simp) r high v
    replayed).trans (le_of_eq (List.sum_eq_zero fun n member => ?_)))⟩
  · obtain ⟨e, filtered, rfl⟩ := List.mem_map.mp member
    obtain ⟨inEvents, sourceEq⟩ := List.mem_filter.mp filtered
    obtain ⟨u, w, ok, es, contained, replayedEs, inStep⟩ :=
      consolidations e inEvents (of_decide_eq_true sourceEq)
    simp [quiet u w ok es contained replayedEs] at inStep
  · obtain ⟨e, filtered, rfl⟩ := List.mem_map.mp member
    obtain ⟨inEvents, sourceEq⟩ := List.mem_filter.mp filtered
    rcases deposits e inEvents (of_decide_eq_true sourceEq) with unconditional |
      ⟨u, w, ok, es, contained, replayedEs, inStep, -⟩
    · have := unconditional v.toNat
      simp only [Internal.keyCredit]
      omega
    · simp [quiet u w ok es contained replayedEs] at inStep

/-- A key charged at a step is in the registry at any state of the epoch that it started.

The step must end before PQ.

Its upgrade charges each validator without a PQ registration whose exit is unset.

That includes one that is not active, such as one that a block deposit of that epoch created. -/
private theorem charge_start_at
    -- A run `rest` leads from `n` to the step's start `a`.
    (highC : ℕ) {n a b : ForkedBeaconState preset} (rest : Run config checks n a)
    -- A step leads from `a` to `b`, and `i` is a key.
    (step : Step config checks a b) (i : ℕ)
    -- The fork of `a` is Altair or later.
    (aAltair : .altair ≤ a.fork)
    -- The fork of `b` is before PQ.
    (bEarly : b.fork < .pq)
    -- The epoch of `a` is less than the far future epoch.
    (below : getCurrentEpoch a.state < FAR_FUTURE_EPOCH)
    -- The states `n` and `a` are in the same epoch.
    (same : getCurrentEpoch n.state = getCurrentEpoch a.state)
    -- The state `n` has the bands of hysteresis.
    (hyst : Hysteresis n.state)
    -- The epoch of `a` is at most `highC + 1`.
    (endEpoch : (getCurrentEpoch a.state).toNat ≤ highC + 1)
    -- The step has a departure charge of the key `i`.
    (charged : step.departureCharges.any (·.index == i) = true) :
    -- The key is in the registry at `n`.
    i < n.state.validators.data.size ∧
      -- The effective balance stays the same from `n` to the charge.
      effectiveAt n i = effectiveAt a i ∧
      -- At `n` the smaller of balance and cap is at most the effective balance plus the band.
      min (actualBalanceAt n i) (PinTerms.capAt n i) ≤ effectiveAt n i + preset.upwardBand ∧
      -- Below the cap at `n`, the balance there is at most the effective balance plus the band.
      (effectiveAt n i < PinTerms.capAt n i →
        actualBalanceAt n i ≤ effectiveAt n i + preset.upwardBand) ∧
      -- Over `rest` the balance rises at most by net block credits and non-reward slot credits.
      actualBalanceAt a i ≤ actualBalanceAt n i + Internal.netScan i highC rest +
        (Internal.creditScan (fun _ => false) (fun s => decide (s ≠ .rewards)) i highC rest) := by
  -- the key is active at the charge, so it is in the registry at the start of the epoch
  obtain ⟨v, w, found, later, unset, assigned⟩ := Internal.charge_exits step charged
  have far := unset v found
  have activated := step.chainStep.exit_assigned_activated aAltair (.inl bEarly)
    found later far assigned
  have activeA : isActiveAt a.state (getCurrentEpoch a.state) i = true := by
    refine isActiveAt_eq_true_iff.mpr ⟨v, found, ?_⟩
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, far]
    exact ⟨activated, below⟩
  have activeN : isActiveAt n.state (getCurrentEpoch a.state) i = true := by
    rw [← activeKept_of_chainSteps rest.chainSteps (rest.within_of_same_epoch same.symm) _
      (same ▸ getCurrentEpoch_le_activityFixedEpoch n.state)]
    exact activeA
  obtain ⟨vn, foundN, -⟩ := isActiveAt_eq_true_iff.mp activeN
  have insideN : i < n.state.validators.data.size := (Array.getElem?_eq_some_iff.mp foundN).1
  have up : effectiveAt n i < PinTerms.capAt n i →
      actualBalanceAt n i ≤ effectiveAt n i + preset.upwardBand := by
    intro lt
    cases bal : n.state.balances.data[i]? with
    | none => simp [actualBalanceAt, bal]
    | some balance =>
      simp only [effectiveAt, PinTerms.capAt, foundN, Option.map_some, Option.getD_some] at lt
      simpa [actualBalanceAt, effectiveAt, bal, foundN] using
        hyst.up i vn balance foundN bal (UInt64.lt_iff_toNat_lt.mpr lt)
  refine ⟨insideN, (DirectSafety.run_same_epoch_effective rest same.symm i insideN).symm,
    ?_, up, same_epoch_balance_le i highC rest same.symm endEpoch⟩
  by_cases lt : effectiveAt n i < PinTerms.capAt n i
  · exact (Nat.min_le_left _ _).trans (up lt)
  · exact (Nat.min_le_right _ _).trans (by omega)

/-- The start-of-epoch half of the charge arm, for a charge after the split's epoch. -/
private theorem charge_epoch_start
    -- The increment is positive and at most the upward band.
    (bands : preset.IncrementWithinUpwardBand)
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The state `a` is at the fork `fork`.
    (highC : ℕ) {a b : ForkedBeaconState preset} (aFork : a.fork = fork)
    -- The fork of `b` is before PQ.
    (bEarly : b.fork < .pq)
    -- A run `pre` leads from the split to `a`, and a step from `a` to `b`.
    (pre : Run config checks ⟨fork, split⟩ a) (step : Step config checks a b) (i : ℕ)
    -- The epoch of `a` is less than the far future epoch.
    (below : getCurrentEpoch a.state < FAR_FUTURE_EPOCH)
    -- The epoch of the split is before the epoch of `a`.
    (started : (getCurrentEpoch split).toNat < (getCurrentEpoch a.state).toNat)
    -- The epoch of `a` is at most `highC + 1`.
    (endEpoch : (getCurrentEpoch a.state).toNat ≤ highC + 1)
    -- The step has a departure charge of the key `i`.
    (charged : step.departureCharges.any (·.index == i) = true) :
    -- A state `c` cuts `pre` into a run `before` to `c` and a run `r` from `c` to `a`.
    ∃ (c : ForkedBeaconState preset) (before : Run config checks ⟨fork, split⟩ c)
      (r : Run config checks c a),
      -- The two runs make up `pre`.
      before.append r = pre ∧
      -- The key is in the registry at `c`.
      i < c.state.validators.data.size ∧
      -- The states `c` and `a` are in the same epoch.
      getCurrentEpoch c.state = getCurrentEpoch a.state ∧
      -- The effective balance stays the same from `c` to the charge.
      effectiveAt c i = effectiveAt a i ∧
      -- At `c` the smaller of balance and cap is at most the effective balance plus the band.
      min (actualBalanceAt c i) (PinTerms.capAt c i) ≤ effectiveAt c i + preset.upwardBand ∧
      -- Below the cap at `c`, the balance there is at most the effective balance plus the band.
      (effectiveAt c i < PinTerms.capAt c i →
        actualBalanceAt c i ≤ effectiveAt c i + preset.upwardBand) ∧
      -- Over `r` the balance rises at most by net block credits and non-reward slot credits.
      actualBalanceAt a i ≤ actualBalanceAt c i + Internal.netScan i highC r +
        (Internal.creditScan (fun _ => false) (fun s => decide (s ≠ .rewards)) i highC r) := by
  have aElectra : .pectra ≤ a.fork := by rw [aFork]; exact electra
  obtain ⟨z, n, pre0, ok, rest, cut, hz, hn⟩ :=
    Run.cross_split pre ((getCurrentEpoch a.state).toNat - 1) (by simp only; omega) (by omega)
  have same : getCurrentEpoch n.state = getCurrentEpoch a.state := UInt64.toNat_inj.mp (by omega)
  have back : n.fork ≤ z.fork := Nat.le_trans (fork_le_of_chainSteps rest.chainSteps)
    (aFork ▸ fork_le_of_chainSteps pre0.chainSteps)
  -- the bands of hysteresis at the start of the epoch
  have hyst := EthLib.Consensus.hysteresis_of_crossing_slot ok bands (.inl back)
    (by omega)
  obtain ⟨insideN, effEq, floor, up, rise⟩ := charge_start_at highC rest step i
    (Nat.le_trans (by decide) aElectra) bEarly below same hyst endEpoch charged
  exact ⟨n, pre0.snoc (Step.slot ok), rest, cut.symm, insideN, same, effEq, floor, up, rise⟩

/-- The switch case of the start of the epoch. -/
private theorem charge_flip
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    (highC : ℕ) {c a : ForkedBeaconState preset}
    -- A run `toC` leads from `g` to `c`, and a run `r` from `c` to `a`.
    (toC : Run config checks g c) (r : Run config checks c a) (i : ℕ)
    -- The key `i` is in the registry at `c`.
    (inside : i < c.state.validators.data.size)
    -- The states `c` and `a` are in the same epoch.
    (same : getCurrentEpoch c.state = getCurrentEpoch a.state)
    -- The state `a` is at the fork `fork`.
    (sameFork : a.fork = fork)
    -- The state `c` is at the fork `fork`.
    (cFork : c.fork = fork)
    -- The epoch of `a` is at most `highC + 1`.
    (endEpoch : (getCurrentEpoch a.state).toNat ≤ highC + 1)
    -- The key's cap differs at `c` and at `a`, so it switches to compounding in the epoch.
    (flipped : PinTerms.capAt c i ≠ PinTerms.capAt a i)
    -- At `c` the key's effective balance is at least its cap.
    (atCap : ¬ effectiveAt c i < PinTerms.capAt c i) :
    -- At `a` the smaller of balance and cap is at most the sum of three terms.
    min (actualBalanceAt a i) (PinTerms.capAt a i) ≤ effectiveAt c i + Internal.grossScan i highC r
      +
      -- One is the slot credits over `r` from sources other than rewards.
      (Internal.creditScan (fun _ => false) (fun s => decide (s ≠ .rewards)) i highC r) := by
  -- A switching key at its cap keeps at most the old cap; the rest goes to the pending deposits.
  classical
  -- The switching step's net rise can be zero while it credits the key, so credits count gross.
  have sameC : fork = c.fork := cFork.symm
  obtain ⟨cf, cs⟩ := c
  obtain ⟨af, as⟩ := a
  simp only at sameC sameFork endEpoch same
  have sameA : fork = af := sameFork.symm
  subst sameC sameA
  -- the caps: the key's cap is the activation balance at C and the largest balance after
  have insideA : i < as.validators.data.size :=
    Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps r.chainSteps)
  have capMono := Internal.cap_le_cap_of_run h.caps r i
  -- a cap rises only from Electra
  have electra := Internal.electra_of_cap_rise r i inside (Nat.lt_of_le_of_ne capMono flipped)
  obtain ⟨kindC, -, -⟩ := Internal.capAt_kind (z := cs) h electra i inside
  obtain ⟨kindA, -, -⟩ := Internal.capAt_kind (z := as) h electra i insideA
  have minMax := UInt64.le_iff_toNat_le.mp h.caps.compounding
  have capC : PinTerms.capAt (⟨fork, cs⟩ : ForkedBeaconState preset) i =
      preset.MIN_ACTIVATION_BALANCE.toNat := by omega
  have capA : PinTerms.capAt (⟨fork, as⟩ : ForkedBeaconState preset) i =
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat := by omega
  have strict : preset.MIN_ACTIVATION_BALANCE.toNat <
      PinTerms.capAt (⟨fork, as⟩ : ForkedBeaconState preset) i := by omega
  have effC : preset.MIN_ACTIVATION_BALANCE.toNat ≤
      effectiveAt (⟨fork, cs⟩ : ForkedBeaconState preset) i := by omega
  -- the run splits at the step that makes the key compound
  obtain ⟨m, n, pre, step, post, cut, flatM, largeN, balN, sameEpoch⟩ :=
    Internal.Run.flip_split r h.beforePq electra
      (Run.invariant (Genesis.invariant h.genesis) toC) i (by omega) strict
  have balSwitch := balN.trans (Nat.add_le_add_right (Nat.min_le_right _ _) _)
  obtain ⟨mf, ms⟩ := m
  obtain ⟨nf, ns⟩ := n
  have sameM : fork = mf :=
    (Internal.fork_eq_of_run pre ((Run.nil.snoc step).append post) (Nat.le_refl _)).symm
  have sameN : fork = nf := (Internal.fork_eq_of_run (pre.snoc step) post (Nat.le_refl _)).symm
  subst sameM sameN
  have epochPre := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
  have epochStep := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
  have epochPost := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps post.chainSteps)
  have sameNat := congrArg UInt64.toNat same
  simp only at epochPre epochStep epochPost sameNat sameEpoch
  have epochsEq : (getCurrentEpoch ns).toNat = (getCurrentEpoch as).toNat := by omega
  -- the credits of the step that switches are gross, since it is a block step
  have gross : Internal.stepCredit (fun _ => true) (fun _ => true) i step ≤
      Internal.stepCredit (fun s => decide (s = .rewards ∨ s = .slashings ∨ s = .sync)) (fun _ =>
        false) i
        step := by
    cases step with
    | slot ok =>
      exact absurd rfl (Internal.step_flip_not_slot (Step.slot ok) electra
        (h.beforePq) i
        (Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps pre.chainSteps))
        (by omega) largeN ok)
    | block engine signed due ok =>
      have gross := Internal.block_credit_le_gross (due := due) (ok := ok) (toC.append pre)
        h.genesis i
      -- from Electra a block deposit credits nothing
      rwa [Internal.step_topUp_of_electra _ electra, Nat.add_zero] at gross
  -- after the switch the balance rises by the credits alone
  have after := same_epoch_balance_le i highC post (UInt64.toNat_inj.mp epochsEq.symm)
    endEpoch
  obtain ⟨eventsPost, replayedPost⟩ := post.balanceEvents_ok_any_fork highC
  have net := (Internal.credits_le_sources (toC.append (pre.snoc step)) h.genesis post
    (.of_lt_pq h.beforePq) i highC replayedPost).2.1
  rw [Internal.topUpScan_of_electra post electra, Nat.add_zero] at net
  subst cut
  have grossAll := Internal.grossScan_append i highC (pre.snoc step) post
  -- One is the gross block credits over `r`, whatever a step takes back.
  have grossStep := Internal.grossScan_snoc i highC pre step
  have creditAll := Internal.creditScan_append (fun _ => false) (fun s => decide (s ≠ .rewards)) i
    highC
    (pre.snoc step) post
  have within :
      (getCurrentEpoch (⟨fork, ms⟩ : ForkedBeaconState preset).state).toNat ≤ highC + 1 := by
    show (getCurrentEpoch ms).toNat ≤ highC + 1
    omega
  simp only [within, ↓reduceIte] at grossStep
  rw [grossAll, grossStep, creditAll]
  rw [capA]
  omega

/-- The exact rise fold: after a run with the key's charge, its balance rises by the steps after. -/
private theorem rise_fold (i high : ℕ) {x m : ForkedBeaconState preset}
    -- The run `pre` leads from `x` to `m`.
    (pre : Run config checks x m)
    -- The run `pre` has a departure charge of the key `i`.
    (seen : (Internal.riseScan i high pre).1 = true) :
    -- Take a run `t` from `m` to a state `y`.
    ∀ {y : ForkedBeaconState preset} (t : Run config checks m y),
      -- Assume that the epoch at `y` is at most `high + 1`.
      (getCurrentEpoch y.state).toNat ≤ high + 1 →
      -- The run `pre` then `t` has the charge too.
      (Internal.riseScan i high (pre.append t)).1 = true ∧
      -- The cumulative rewards do not decrease along the run.
      (Internal.riseScan i high pre).2 ≤ (Internal.riseScan i high (pre.append t)).2 ∧
      -- The balance at `y` plus the rewards of `pre` is at most that at `m` plus three terms.
      actualBalanceAt y i + (Internal.riseScan i high pre).2 ≤ actualBalanceAt m i +
        -- The first term is the epoch rewards of `pre` then `t`, from the first charge of `i` on.
        (Internal.riseScan i high (pre.append t)).2 +
        -- The second term is the net block credits of `i` on `t`.
        Internal.netScan i high t +
        -- The third term is its credits in the slot steps of `t`, other than the rewards.
        (Internal.creditScan (fun _ => false) (fun s => decide (s ≠ .rewards)) i high t) := by
  intro y t
  induction t with
  | nil =>
    intro _
    refine ⟨seen, Nat.le_refl _, ?_⟩
    show actualBalanceAt m i + (Internal.riseScan i high pre).2 ≤
      actualBalanceAt m i + (Internal.riseScan i high pre).2 + 0 + 0
    omega
  | @snoc n y t step ih =>
    intro endEpoch
    have ny := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
    obtain ⟨flag, mono, fold⟩ := ih (by omega)
    have within : (getCurrentEpoch n.state).toNat ≤ high + 1 := by omega
    have bound := Internal.step_balance_le step i
    have net := Internal.netScan_snoc i high t step
    have credit := Internal.creditScan_snoc (fun _ => false) (fun s => decide (s ≠ .rewards)) i high
      t step
    simp only [within, ↓reduceIte] at net credit
    change (Internal.riseScan i high ((pre.append t).snoc step)).1 = true ∧
      (Internal.riseScan i high pre).2 ≤ (Internal.riseScan i high ((pre.append t).snoc step)).2 ∧
      actualBalanceAt y i + (Internal.riseScan i high pre).2 ≤ actualBalanceAt m i +
        (Internal.riseScan i high ((pre.append t).snoc step)).2 + Internal.netScan i high (t.snoc
          step) +
        (Internal.creditScan (fun _ => false) (fun s => decide (s ≠ .rewards)) i high (t.snoc step))
    simp only [Internal.riseScan, flag, Bool.true_or, true_or, true_and, within, ↓reduceIte]
    rw [net, credit]
    exact ⟨by omega, by omega⟩

/-- A key with an assigned exit has no larger cap at the end of a run than at its start.

Compounding needs an unset exit, so the run cannot switch the key to it. -/
private theorem capAt_le_of_exit {x z : ForkedBeaconState preset} (r : Run config checks x z)
    (caps : CapOrder preset) (electraX : .pectra ≤ x.fork) (electraZ : .pectra ≤ z.fork)
    (i : ℕ) {w : Validator}
    (found : x.state.validators.data[i]? = some w) (assigned : w.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    PinTerms.capAt z i ≤ PinTerms.capAt x i := by
  obtain ⟨wz, foundZ, kept⟩ := r.compounding_of_exit_assigned caps
    i w found assigned
  rw [Internal.capAt_of_found electraZ foundZ, Internal.capAt_of_found electraX found]
  have order := UInt64.le_iff_toNat_le.mp caps.compounding
  cases hz : hasCompoundingWithdrawalCredential wz <;>
    cases hb : hasCompoundingWithdrawalCredential w <;> simp_all

/-- The exact rise of a charged key's balance after its charge. -/
private theorem charge_rise_fold
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    {xs : BeaconState preset fork}
    -- The state `y` is at the fork `fork`.
    (highC : ℕ) {y : ForkedBeaconState preset} (yFork : y.fork = fork)
    -- The epoch of `y` is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch y.state).toNat ≤ highC + 1)
    -- A run `pre` leads from `xs` to `a`.
    {a b : ForkedBeaconState preset} (pre : Run config checks ⟨fork, xs⟩ a)
    -- A step leads from `a` to `b`, and a run `post` from `b` to `y`.
    (step : Step config checks a b) (post : Run config checks b y) (i : ℕ)
    -- The step has a departure charge of the key `i`.
    (charged : step.departureCharges.any (·.index == i) = true) :
    -- On the path of the step and `post`, the key's cap is at most its cap at `b`.
    (∀ z ∈ ((Run.nil.snoc step).append post).balancePath,
      PinTerms.capAt z i ≤ PinTerms.capAt b i) ∧
    -- On the path of `post`, the key's cap is at most its cap at `b`.
    (∀ z ∈ post.balancePath, PinTerms.capAt z i ≤ PinTerms.capAt b i) ∧
    -- From `a` the balance rises at most by the epoch rewards from the charge on and later credits.
    (∀ z ∈ ((Run.nil.snoc step).append post).balancePath, actualBalanceAt z i ≤
      actualBalanceAt a i + (Internal.riseScan i highC ((pre.snoc step).append post)).2 +
        Internal.netScan i highC ((Run.nil.snoc step).append post) +
        (Internal.creditScan (fun _ => false) (fun s => decide (s ≠ .rewards)) i highC
          ((Run.nil.snoc step).append post))) ∧
    -- From `b` it rises at most by the same rewards and the credits of `post`.
    ∀ z ∈ post.balancePath, actualBalanceAt z i ≤
      actualBalanceAt b i + (Internal.riseScan i highC ((pre.snoc step).append post)).2 +
        Internal.netScan i highC post +
        (Internal.creditScan (fun _ => false) (fun s => decide (s ≠ .rewards)) i highC post) := by
  -- One payload can switch the key to compounding, then exit it, so the cap is read after it.
  have yBack : y.fork ≤ fork := by rw [yFork]; exact Nat.le_refl _
  have aFork : a.fork = fork := Internal.fork_eq_of_run pre ((Run.nil.snoc step).append post) yBack
  have bFork : b.fork = fork := Internal.fork_eq_of_run (pre.snoc step) post yBack
  have stepPath : ∀ p ∈ step.balancePath, p = a ∨ p = b := by
    cases step with
    | block => intro p hp; simpa [Step.balancePath] using hp
    | slot ok =>
      obtain ⟨next, advanced, upgraded⟩ := bind_ok_iff.mp ok
      have same := EthLib.Consensus.processUpgrades_eq_of_fork_le upgraded (by
        change b.fork ≤ a.fork
        rw [bFork, aFork]; exact Nat.le_refl _)
      subst same
      intro p hp
      simpa [Step.balancePath, advanced, Except.toOption] using hp
  have bCounted := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps post.chainSteps)
  have ab := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
  have within : (getCurrentEpoch a.state).toNat ≤ highC + 1 := by omega
  -- the charge: the key's exit is set at `b`
  obtain ⟨charge, member, index⟩ := List.any_eq_true.mp charged
  obtain ⟨w, foundB, assigned, -⟩ := (Run.nil.snoc step).departure_charge_exit charge
    (by simpa [Run.departureCharges] using member)
    (.inl (by rw [bFork]; exact h.beforePq))
  rw [beq_iff_eq.mp index] at foundB
  -- a state of the path of `post` splits it
  have splitPost : ∀ z ∈ post.balancePath, ∃ (r1 : Run config checks b z)
      (r2 : Run config checks z y), r1.append r2 = post := fun z hz => by
    obtain ⟨r1, r2, eq⟩ := Internal.balancePath_endpoint post (Run.nil : Run config checks y y)
      (by rw [bFork]; exact yBack) hz
    exact ⟨r1, r2, eq⟩
  -- the cap: compounding needs an unset exit, so the cap is fixed from `b`
  have capPost : ∀ z ∈ post.balancePath, PinTerms.capAt z i ≤ PinTerms.capAt b i := by
    intro z hz
    obtain ⟨r1, r2, -⟩ := splitPost z hz
    have zFork : z.fork = fork := Internal.fork_eq_of_run ((pre.snoc step).append r1) r2 yBack
    exact capAt_le_of_exit r1 h.caps (by rw [bFork]; exact electra)
      (by rw [zFork]; exact electra) i
      foundB assigned
  -- the fold from `b`, through the charged prefix
  have seen : (Internal.riseScan i highC (pre.snoc step)).1 = true := by
    simp [Internal.riseScan, charged]
  have riseStep : (Internal.riseScan i highC (pre.snoc step)).2 =
      (Internal.riseScan i highC pre).2 + Internal.epochRewards i step := by
    simp [Internal.riseScan, charged, within]
  have stepBound := Internal.step_balance_le step i
  have netStep : Internal.netScan i highC ((Run.nil.snoc step).append post) =
      Internal.stepNet i step + Internal.netScan i highC post := by
    rw [Internal.netScan_append, Internal.netScan_snoc, Internal.netScan_nil]
    simp [within]
  have creditStep : (Internal.creditScan (fun _ => false) (fun s => decide (s ≠ .rewards)) i highC
      ((Run.nil.snoc step).append post)) =
      Internal.stepCredit (fun _ => false) (fun s => decide (s ≠ .rewards)) i step +
        (Internal.creditScan (fun _ => false) (fun s => decide (s ≠ .rewards)) i highC post) := by
    rw [Internal.creditScan_append, Internal.creditScan_snoc, Internal.creditScan_nil]
    simp [within]
  have fromB : ∀ z ∈ post.balancePath, actualBalanceAt z i + (Internal.riseScan i highC (pre.snoc
    step)).2 ≤
      actualBalanceAt b i + (Internal.riseScan i highC ((pre.snoc step).append post)).2 +
        Internal.netScan i highC post +
        (Internal.creditScan (fun _ => false) (fun s => decide (s ≠ .rewards)) i highC post) := by
    intro z hz
    obtain ⟨r1, r2, eq⟩ := splitPost z hz
    have zCounted := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps r2.chainSteps)
    obtain ⟨flag, -, fold⟩ := rise_fold i highC (pre.snoc step) seen r1 (by omega)
    obtain ⟨-, mono, -⟩ := rise_fold i highC ((pre.snoc step).append r1) flag r2 endEpochC
    rw [← Run.append_assoc, eq] at mono
    have net := Internal.netScan_append i highC r1 r2
    have credit := Internal.creditScan_append (fun _ => false) (fun s => decide (s ≠ .rewards)) i
      highC r1 r2
    rw [eq] at net credit
    omega
  refine ⟨fun z hz => ?_, capPost, fun z hz => ?_, fun z hz => ?_⟩
  · rw [Run.balancePath_append] at hz
    rcases List.mem_append.mp hz with head | tail
    · simp only [Run.balancePath, List.mem_append, List.mem_singleton] at head
      have capA := Internal.cap_le_cap_of_run h.caps (Run.nil.snoc step) i
      rcases head with rfl | onStep
      · exact capA
      · rcases stepPath z onStep with rfl | rfl
        · exact capA
        · exact Nat.le_refl _
    · exact capPost z (List.mem_of_mem_tail tail)
  · have riseLe := (rise_fold i highC (pre.snoc step) seen post endEpochC).2.1
    rw [Run.balancePath_append] at hz
    rcases List.mem_append.mp hz with head | tail
    · simp only [Run.balancePath, List.mem_append, List.mem_singleton] at head
      rcases head with rfl | onStep
      · omega
      · rcases stepPath z onStep with rfl | rfl
        · omega
        · rw [netStep, creditStep]
          omega
    · have := fromB z (List.mem_of_mem_tail tail)
      rw [netStep, creditStep]
      omega
  · have := fromB z hz
    omega

/-- Proposer, consolidation, whistleblower and sync credits bound a charged key's credits to `y`. -/
private theorem charge_credits_to
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- A run `toX` leads from `g` to `xs`.
    {xs : BeaconState preset fork} (toX : Run config checks g ⟨fork, xs⟩)
    -- The state `y` is at the fork `fork`.
    {y : ForkedBeaconState preset} (yFork : y.fork = fork)
    -- A run `tailY` leads from `xs` to `y`, with a horizon `highC`.
    (tailY : Run config checks ⟨fork, xs⟩ y) (highC : ℕ)
    -- The epoch of `y` is at most `highC + 1`.
    (endEpochY : (getCurrentEpoch y.state).toNat ≤ highC + 1)
    -- The replay of `tailY`, for the steps that start by epoch `highC + 1`, gives `eventsY`.
    {eventsY : List (BalanceEvent preset)} (replayedY : tailY.balanceEvents highC = .ok eventsY)
    {v : ValidatorIndex}
    -- A run `pre` leads from `xs` to `a`.
    {a b c : ForkedBeaconState preset} (pre : Run config checks ⟨fork, xs⟩ a)
    -- A step leads from `a` to `b`, and a run `post` from `b` to `y`.
    (step : Step config checks a b) (post : Run config checks b y)
    -- The run `pre`, the step and `post` make up `tailY`.
    (site : (pre.snoc step).append post = tailY)
    -- The step has a departure charge of the key `v`.
    (charged : step.departureCharges.any (·.index == v.toNat) = true)
    -- A run `before` leads from `xs` to `c`, and a run `r` from `c` to `a`.
    (before : Run config checks ⟨fork, xs⟩ c) (r : Run config checks c a)
    -- The runs `before` and `r` make up `pre`.
    (cut : before.append r = pre)
    -- The states `c` and `a` are in the same epoch.
    (same : getCurrentEpoch c.state = getCurrentEpoch a.state)
    -- The key is not yet withdrawable at `y`, so its deposits from the charge on are postponed.
    (held : ∀ w, b.state.validators.data[v.toNat]? = some w →
      (getCurrentEpoch y.state).toNat < w.withdrawableEpoch.toNat) :
    -- The credits before the charge are the gross ones, which bound the net ones.
    (Internal.grossScan v.toNat highC r + (Internal.creditScan (fun _ => false) (fun s => decide (s
      ≠ .rewards))
        v.toNat highC r) +
      -- The first bound adds the credits of the run from the charge on, read net.
      (Internal.netScan v.toNat highC ((Run.nil.snoc step).append post) +
        (Internal.creditScan (fun _ => false) (fun s => decide (s ≠ .rewards)) v.toNat highC
          ((Run.nil.snoc step).append post))) ≤
      -- The sum is at most the proposer, consolidation, whistleblower and sync credits on `tailY`.
      Internal.propC tailY highC v.toNat + Internal.whistC tailY highC v.toNat + Internal.syncCr
        eventsY v.toNat) ∧
    -- A second bound needs a block charge step, since a slot step's credits hold epoch rewards.
    ((∀ ok, step ≠ Step.slot ok) →
      -- It takes the credits before the charge, read gross.
      Internal.grossScan v.toNat highC r + (Internal.creditScan (fun _ => false) (fun s => decide (s
        ≠ .rewards))
        v.toNat highC r) +
        -- It adds the whole credits of the charge step.
        Internal.stepCredit (fun _ => true) (fun _ => true) v.toNat step +
      -- It adds the credits of `post`, read net.
      (Internal.netScan v.toNat highC post +
        (Internal.creditScan (fun _ => false) (fun s => decide (s ≠ .rewards)) v.toNat highC post))
          ≤
      -- That sum is at most the proposer, consolidation, whistleblower and sync credits on `tailY`.
      Internal.propC tailY highC v.toNat + Internal.whistC tailY highC v.toNat + Internal.syncCr
        eventsY v.toNat) := by
  subst site
  subst cut
  have yBack : y.fork ≤ fork := by rw [yFork]; exact Nat.le_refl _
  have cFork : c.fork = fork :=
    Internal.fork_eq_of_run before (r.append ((Run.nil.snoc step).append post)) yBack
  have aFork : a.fork = fork :=
    Internal.fork_eq_of_run (before.append r) ((Run.nil.snoc step).append post) yBack
  have yEarly : y.fork < .pq := by rw [yFork]; exact h.beforePq
  have aEarly : a.fork < .pq := by rw [aFork]; exact h.beforePq
  have bFork : b.fork = fork := Internal.fork_eq_of_run ((before.append r).snoc step) post yBack
  have cElectra : .pectra ≤ c.fork := by rw [cFork]; exact electra
  have aElectra : .pectra ≤ a.fork := by rw [aFork]; exact electra
  have aEpoch : (getCurrentEpoch a.state).toNat ≤ highC + 1 :=
    Nat.le_trans (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps
      ((Run.nil.snoc step).append post).chainSteps)) endEpochY
  obtain ⟨e0, h0⟩ := before.balanceEvents_ok_any_fork highC
  obtain ⟨er, hr⟩ := r.balanceEvents_ok_any_fork highC
  obtain ⟨es, hs⟩ := step.balanceEvents_ok_any_fork
  obtain ⟨ep, hp⟩ := post.balanceEvents_ok_any_fork highC
  have one : (Run.nil.snoc step : Run config checks a b).balanceEvents highC = .ok es := by
    simp [Run.balanceEvents, aEpoch, hs, pure, Except.pure]
    rfl
  have hR := DirectSafety.Apriori.Internal.balanceEvents_append _ post highC one hp
  have hX := DirectSafety.Apriori.Internal.balanceEvents_append r _ highC hr hR
  have eqX := (r.snoc_append_eq step post).symm
  have eqTail : ((before.append r).snoc step).append post =
      before.append (r.append ((Run.nil.snoc step).append post)) :=
    ((before.append r).snoc_append_eq step post).trans (Run.append_assoc before r _).symm
  rw [eqTail, DirectSafety.Apriori.Internal.balanceEvents_append _ _ highC h0 hX] at replayedY
  obtain rfl := Except.ok.inj replayedY
  rw [eqTail]
  -- the key has no deposit credit from the epoch's start to C
  obtain ⟨_, w, foundA, foundB, -, set⟩ := Internal.charge_exits step charged
  have inside : v.toNat < a.state.validators.data.size := (Array.getElem?_eq_some_iff.mp foundA).1
  have exited := Internal.exitEpoch_toNat_lt_of_ne_far set
  have depR : (Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) v.toNat highC
    r) =
      0 := by
    refine Nat.le_zero.mp
      ((Internal.scan_le_events (fun _ => false) (fun s => decide (s = .deposits)) (· = .deposits)
        (by intro s; simp) r highC v hr).trans (Nat.le_of_eq ?_))
    refine Internal.Run.exiting_deposit_credit_zero_of_exited r aEarly
      cElectra highC hr v.toNat ?_
    intro u' w' ok contains es' replayedEs e inStep sourceEq
    exfalso
    obtain ⟨pre', post', -⟩ := Run.contains_split r (Step.slot ok) contains
    have electraU : .pectra ≤ u'.fork :=
      Nat.le_trans (by rw [cFork]; exact electra)
        (fork_le_of_chainSteps pre'.chainSteps)
    have strict :=
      (Internal.Step.deposit_input ok electraU
        (Nat.lt_of_le_of_lt (fork_le_of_chainSteps post'.chainSteps) aEarly) replayedEs e inStep
        sourceEq).2.2.2.2
    have e1 := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre'.chainSteps)
    have e2 := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps post'.chainSteps)
    have eq := congrArg UInt64.toNat same
    omega
  have depR' : (Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) v.toNat highC
      ((Run.nil.snoc step).append post)) = 0 := by
    refine Nat.le_zero.mp
      ((Internal.scan_le_events (fun _ => false) (fun s => decide (s = .deposits)) (· = .deposits)
        (by intro s; simp) _ highC v hR).trans (Nat.le_of_eq ?_))
    exact Internal.Run.charge_deposit_credit_zero
      ((toX.append (before.append r)).invariant h.genesis.invariant) step post
      yEarly (by rw [aFork]; exact electra) highC hR
      v.toNat inside w foundB exited (held w foundB).le
  -- the credits of the run from the epoch's start, by source
  have gross := Internal.credits_le_sources (toX.append before) h.genesis
    (r.append ((Run.nil.snoc step).append post)) (.of_lt_pq yEarly)
    v.toNat highC hX
  rw [Internal.topUpScan_of_electra _ cElectra, Nat.add_zero] at gross
  have netR := (Internal.credits_le_sources (toX.append (before.append r)) h.genesis
    ((Run.nil.snoc step).append post) (.of_lt_pq yEarly) v.toNat
    highC hR).2.1
  rw [Internal.topUpScan_of_electra _ aElectra, Nat.add_zero] at netR
  have split := Internal.credC_split (r.append ((Run.nil.snoc step).append post)) highC v.toNat
  have splitN := Internal.credN_split (r.append ((Run.nil.snoc step).append post)) highC v.toNat
  have splitP := Internal.propC_split (r.append ((Run.nil.snoc step).append post)) highC v.toNat
  have topUp := Internal.topUpC_of_electra (r.append ((Run.nil.snoc step).append post)) cElectra
    highC v.toNat
  simp only [List.map_append, List.sum_append] at gross
  unfold Internal.propC Internal.whistC Internal.syncCr
  simp only [List.map_append, List.sum_append]
  unfold Internal.propC at splitP
  unfold Internal.whistC at gross
  simp only [Internal.creditScan_append, Internal.grossScan_append,
    Internal.netScan_append] at gross netR split splitN splitP
  simp only [Internal.creditScan_append, Internal.netScan_append] at depR' ⊢
  refine ⟨by omega, fun notSlot => ?_⟩
  have flip := (Internal.flip_credits_le_sources (toX.append before) h.genesis r step
    post (.of_lt_pq yEarly) notSlot cElectra v.toNat highC aEpoch
    (events := er ++ (es ++ ep))
    (by rw [← eqX]; exact hX)).2
  rw [← eqX] at flip
  unfold Internal.whistC at flip
  simp only [List.map_append, List.sum_append, Internal.creditScan_append] at flip
  omega

/-- After its charge, a key's effective balance at `y` is at most its value at `a` plus gains. -/
private theorem charge_effective_bound_of
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The fork is Electra or later: before it, a block deposit can top the key up after its charge.
    (electra : .pectra ≤ fork)
    -- The run starts at any state `xs`, reached by a run from genesis.
    {xs : BeaconState preset fork} (toX : Run config checks g ⟨fork, xs⟩)
    -- The state `y` is at the fork `fork`.
    {y : ForkedBeaconState preset} (yFork : y.fork = fork)
    -- A run `tailY` leads from `xs` to `y`, with a horizon `highC`.
    (tailY : Run config checks ⟨fork, xs⟩ y) (highC : ℕ)
    -- The epoch of `y` is at most `highC + 1`.
    (endEpochY : (getCurrentEpoch y.state).toNat ≤ highC + 1)
    -- The replay of `tailY`, for the steps that start by epoch `highC + 1`, gives `eventsY`.
    {eventsY : List (BalanceEvent preset)} (replayedY : tailY.balanceEvents highC = .ok eventsY)
    {v : ValidatorIndex} {a b : ForkedBeaconState preset}
    -- A run `pre` leads from `xs` to `a`, and a step from `a` to `b`.
    (pre : Run config checks ⟨fork, xs⟩ a) (step : Step config checks a b)
    -- A run `post` leads from `b` to `y`, and with `pre` and the step it makes up `tailY`.
    (post : Run config checks b y) (site : (pre.snoc step).append post = tailY)
    -- The step has a departure charge of the key `v`.
    (hcharge : step.departureCharges.any (·.index == v.toNat) = true)
    -- The epoch's start is given as data: a state `c` that cuts `pre` into `before` and `r`.
    (start : ∃ (c : ForkedBeaconState preset) (before : Run config checks ⟨fork, xs⟩ c)
      (r : Run config checks c a), before.append r = pre ∧
      -- The states `c` and `a` are in the same epoch.
      v.toNat < c.state.validators.data.size ∧ getCurrentEpoch c.state = getCurrentEpoch a.state ∧
      -- The effective balance stays the same from `c` to the charge.
      effectiveAt c v.toNat = effectiveAt a v.toNat ∧
      -- At `c` the smaller of balance and cap is at most the effective balance plus the band.
      min (actualBalanceAt c v.toNat) (PinTerms.capAt c v.toNat) ≤
        effectiveAt c v.toNat + preset.upwardBand ∧
      -- Below the cap at `c`, the balance there is at most the effective balance plus the band.
      (effectiveAt c v.toNat < PinTerms.capAt c v.toNat →
        actualBalanceAt c v.toNat ≤ effectiveAt c v.toNat + preset.upwardBand) ∧
      -- Over `r` the balance rises at most by net block credits and non-reward slot credits.
      actualBalanceAt a v.toNat ≤ actualBalanceAt c v.toNat + Internal.netScan v.toNat highC r +
        (Internal.creditScan (fun _ => false) (fun s => decide (s ≠ .rewards)) v.toNat highC r))
    -- The key is not yet withdrawable at `y`.
    (held : ∀ w, b.state.validators.data[v.toNat]? = some w →
      (getCurrentEpoch y.state).toNat < w.withdrawableEpoch.toNat) :
    -- The effective balance at `y` is at most the one at `a` plus the upward band and two terms.
    effectiveAt y v.toNat ≤ effectiveAt a v.toNat + preset.upwardBand +
      -- It adds the key's proposer, consolidation, whistleblower and sync credits on `tailY`.
      (Internal.propC tailY highC v.toNat + Internal.whistC tailY highC v.toNat + Internal.syncCr
        eventsY v.toNat) +
      -- It also adds the exact epoch rewards of the steps from the charge on.
      (Internal.riseScan v.toNat highC tailY).2 := by
  obtain ⟨_, -, foundA0, -, -, -⟩ := Internal.charge_exits step hcharge
  have hin : v.toNat < a.state.validators.data.size := (Array.getElem?_eq_some_iff.mp foundA0).1
  subst site
  have yBack : y.fork ≤ fork := by rw [yFork]; exact Nat.le_refl _
  have yIndexable : y.state.RegistryIndexable :=
    (run_justified_separated (toX.append ((pre.snoc step).append post)) h.genesis).1
      |>.registryIndexable
  have yBeforePq : y.fork < .pq := by rw [yFork]; exact h.beforePq
  have aFork : a.fork = fork := Internal.fork_eq_of_run pre ((Run.nil.snoc step).append post) yBack
  have bFork : b.fork = fork := Internal.fork_eq_of_run (pre.snoc step) post yBack
  have aEpoch : (getCurrentEpoch a.state).toNat ≤ highC + 1 :=
    Nat.le_trans (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps
      ((Run.nil.snoc step).append post).chainSteps)) endEpochY
  obtain ⟨c, before, r, cut, hc, same, effEq, -, hystLt, scanR⟩ := start
  subst cut
  have cFork : c.fork = fork := Internal.fork_eq_of_run before
    (r.append ((Run.nil.snoc step).append post)) yBack
  obtain ⟨er, hr⟩ := r.balanceEvents_ok_any_fork highC
  have netLe := (Internal.credits_le_sources (toX.append before) h.genesis r
    (.of_lt_pq (aFork ▸ h.beforePq)) v.toNat highC hr).2.1
  rw [Internal.topUpScan_of_electra r (cFork ▸ electra), Nat.add_zero] at netLe
  have start : min (actualBalanceAt a v.toNat) (PinTerms.capAt a v.toNat) ≤
      effectiveAt a v.toNat + preset.upwardBand + (Internal.grossScan v.toNat highC r +
        (Internal.creditScan (fun _ => false) (fun s => decide (s ≠ .rewards)) v.toNat highC r)) :=
          by
    by_cases capEq : PinTerms.capAt c v.toNat = PinTerms.capAt a v.toNat
    · omega
    · by_cases lt : effectiveAt c v.toNat < PinTerms.capAt c v.toNat
      · have := hystLt lt
        omega
      · have := charge_flip h highC (toX.append before) r v.toNat hc same
          aFork cFork aEpoch capEq lt
        omega
  obtain ⟨capAll, capPost, ceilings, ceilingsPost⟩ :=
    charge_rise_fold h electra highC yFork endEpochY _ step post v.toNat hcharge
  obtain ⟨creditsAll, creditsStep⟩ := charge_credits_to h electra toX yFork _ highC endEpochY
      replayedY _
    step post rfl hcharge before r rfl same held
  set TC : Run config checks ⟨fork, xs⟩ y := ((before.append r).snoc step).append post with hTC
  obtain ⟨_, foundA⟩ : ∃ w, a.state.validators.data[v.toNat]? = some w :=
    ⟨_, Array.getElem?_eq_getElem hin⟩
  have final : effectiveAt y v.toNat ≤
      effectiveAt a v.toNat + preset.upwardBand + (Internal.propC TC
        highC v.toNat + Internal.whistC TC highC v.toNat +
        Internal.syncCr eventsY v.toNat) +
      (Internal.riseScan v.toNat highC TC).2 := by
    by_cases capEq : PinTerms.capAt b v.toNat = PinTerms.capAt a v.toNat
    · -- no switch at the charge step: the rise is read from `a`
      have capped := DirectSafety.Apriori.Internal.effectiveAt_le_withdrawalMax
        (toX.append (before.append r)) h.genesis h.caps foundA
      have startCap : effectiveAt a v.toNat ≤ PinTerms.capAt a v.toNat := by
        simpa [PinTerms.capAt, foundA] using capped
      have alignedCap := Internal.capAt_aligned h.aligned (z := a) v.toNat
      have ceil := Internal.Run.effective_ceiling_of_balance_ceiling
        ((Run.nil.snoc step).append post) yIndexable yBeforePq
        (.inl (aFork ▸ electra)) v.toNat hin
        (effectiveAt a v.toNat + preset.upwardBand + (Internal.propC TC
          highC v.toNat + Internal.whistC TC highC v.toNat +
          Internal.syncCr eventsY v.toNat) +
          (Internal.riseScan v.toNat highC TC).2)
        _ alignedCap startCap
        (fun z member => by have := ceilings z member; omega)
        (fun z member => by have := capAll z member; omega)
      have := ceil.1
      omega
    · -- the charge step switches the key: the rise is read from `b`
      -- The key is in the registry at `c`.
      have insideB : v.toNat < b.state.validators.data.size :=
        Nat.lt_of_lt_of_le hin
          (Run.nil.snoc step : Run config checks a b).validators_size_le
      obtain ⟨_, foundB⟩ : ∃ w, b.state.validators.data[v.toNat]? = some w :=
        ⟨_, Array.getElem?_eq_getElem insideB⟩
      have capMono := Internal.cap_le_cap_of_run h.caps (Run.nil.snoc step : Run config checks a b)
        v.toNat
      obtain ⟨capAmin, large⟩ : PinTerms.capAt a v.toNat = preset.MIN_ACTIVATION_BALANCE.toNat ∧
          preset.MIN_ACTIVATION_BALANCE.toNat < PinTerms.capAt b v.toNat := by
        have ca := Internal.capAt_of_found (aFork ▸ electra) foundA
        have cb := Internal.capAt_of_found (bFork ▸ electra) foundB
        have order := UInt64.le_iff_toNat_le.mp h.caps.compounding
        split at ca <;> split at cb <;> omega
      have flat : ¬preset.MIN_ACTIVATION_BALANCE.toNat < PinTerms.capAt a v.toNat := by omega
      have epochEq := Internal.step_flip_epoch step (aFork ▸ electra)
        (bFork ▸ h.beforePq) v.toNat hin flat large
      have creditsFlip := creditsStep (Internal.step_flip_not_slot step
        (aFork ▸ electra) (bFork ▸ h.beforePq) v.toNat hin flat large)
      have effB := run_same_epoch_effective (Run.nil.snoc step : Run config checks a b)
        (UInt64.toNat_inj.mp (by omega)) v.toNat hin
      have bound := Internal.step_flip_min step
        ((toX.append (before.append r)).invariant h.genesis.invariant).registryIndexable
        (aFork ▸ electra) (bFork ▸ h.beforePq)
        ((toX.append (before.append r)).invariant h.genesis.invariant).balancesMatch
        v.toNat flat large
      have capped := DirectSafety.Apriori.Internal.effectiveAt_le_withdrawalMax
        (toX.append ((before.append r).snoc step)) h.genesis h.caps foundB
      have startCap : effectiveAt b v.toNat ≤ PinTerms.capAt b v.toNat := by
        simpa [PinTerms.capAt, foundB] using capped
      have alignedCap := Internal.capAt_aligned h.aligned (z := b) v.toNat
      have ceil := Internal.Run.effective_ceiling_of_balance_ceiling post
        yIndexable yBeforePq
        (.inl (bFork ▸ electra)) v.toNat insideB
        (effectiveAt a v.toNat + preset.upwardBand + (Internal.propC TC
          highC v.toNat + Internal.whistC TC highC v.toNat +
          Internal.syncCr eventsY v.toNat) +
          (Internal.riseScan v.toNat highC TC).2)
        _ alignedCap startCap
        (fun z member => by have := ceilingsPost z member; omega) capPost
      have := ceil.1
      omega
  exact final

/-- After its charge, a key's effective balance at `y` is at most its value at `a` plus gains. -/
private theorem charge_effective_bound
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The state `y` is at the fork `fork`.
    {y : ForkedBeaconState preset} (yFork : y.fork = fork)
    -- A run `tailY` leads from the split to `y`, with a horizon `highC`.
    (tailY : Run config checks ⟨fork, split⟩ y) (highC : ℕ)
    -- The epoch of `y` is at most `highC + 1`.
    (endEpochY : (getCurrentEpoch y.state).toNat ≤ highC + 1)
    -- The replay of `tailY`, for the steps that start by epoch `highC + 1`, gives `eventsY`.
    {eventsY : List (BalanceEvent preset)} (replayedY : tailY.balanceEvents highC = .ok eventsY)
    {v : ValidatorIndex} {a b : ForkedBeaconState preset}
    -- A run `pre` leads from the split to `a`, and a step from `a` to `b`.
    (pre : Run config checks ⟨fork, split⟩ a) (step : Step config checks a b)
    -- A run `post` leads from `b` to `y`, and with `pre` and the step it makes up `tailY`.
    (post : Run config checks b y) (site : (pre.snoc step).append post = tailY)
    -- The step has a departure charge of the key `v`.
    (hcharge : step.departureCharges.any (·.index == v.toNat) = true)
    -- The charge is in an epoch after the split's.
    (started : (getCurrentEpoch split).toNat < (getCurrentEpoch a.state).toNat)
    -- The key is not yet withdrawable at `y`.
    (held : ∀ w, b.state.validators.data[v.toNat]? = some w →
      (getCurrentEpoch y.state).toNat < w.withdrawableEpoch.toNat) :
    -- The effective balance at `y` is at most the one at `a` plus the upward band and two terms.
    effectiveAt y v.toNat ≤ effectiveAt a v.toNat + preset.upwardBand +
      -- It adds the key's proposer, consolidation, whistleblower and sync credits on `tailY`.
      (Internal.propC tailY highC v.toNat + Internal.whistC tailY highC v.toNat + Internal.syncCr
        eventsY v.toNat) +
      -- It also adds the exact epoch rewards of the steps from the charge on.
      (Internal.riseScan v.toNat highC tailY).2 := by
  obtain ⟨shared⟩ := h.toFin
  obtain ⟨fromFin⟩ := h.fromFin
  have afterCharge := (Run.nil.snoc step).append post
  have aFork := Internal.fork_eq_of_run pre afterCharge (by rw [yFork]; exact Nat.le_refl _)
  have below : getCurrentEpoch a.state < FAR_FUTURE_EPOCH := UInt64.lt_iff_toNat_lt.mpr (by
    have := getCurrentEpoch_succ_lt_farFuture h.twoSlots a.state; omega)
  have epochLe := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps afterCharge.chainSteps)
  exact charge_effective_bound_of h electra (shared.append fromFin) yFork tailY highC endEpochY
      replayedY
    pre step post site hcharge
    (charge_epoch_start h.bands electra highC aFork
      (Nat.lt_of_le_of_lt (fork_le_of_chainSteps post.chainSteps)
        (by rw [yFork]; exact h.beforePq)) pre step v.toNat below started
      (epochLe.trans endEpochY) hcharge) held

/-- A charged previous-only key is not withdrawable at C, in the state after its charge step. -/
private theorem previousOnlyKeys_charged_held
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The key `v` is a previous-only key: outside `V`, counted in C's quorum but not active at C.
    {v : ValidatorIndex} (member : v ∈ previousOnlyKeys counted V)
    -- A run `pre` leads from the split to `a`.
    {a b : ForkedBeaconState preset} (pre : Run config checks ⟨fork, split⟩ a)
    -- A step leads from `a` to `b`, and a run `post` from `b` to the counted state.
    (step : Step config checks a b) (post : Run config checks b ⟨fork, counted⟩)
    -- The step has a departure charge of `v`.
    (charged : step.departureCharges.any (·.index == v.toNat) = true) :
    -- Each record of `v` at `b` has a withdrawable epoch later than the epoch of C.
    ∀ w, b.state.validators.data[v.toNat]? = some w →
      (getCurrentEpoch counted).toNat < w.withdrawableEpoch.toNat := by
  -- A previous-only key exits at C's epoch, so it is not withdrawable at C.
  obtain ⟨shared⟩ := h.toFin
  obtain ⟨fromFin⟩ := h.fromFin
  obtain ⟨_, w0, -, foundB0, -, set⟩ := Internal.charge_exits step charged
  intro w foundB
  obtain rfl : w = w0 := Option.some.inj (foundB.symm.trans foundB0)
  obtain ⟨u, foundU, activeBefore, notNow⟩ := previousOnlyKeys_previous_only h member
  have exitU := ((previous_only_iff_exit counted u).mp ⟨activeBefore, notNow⟩).2
  have kept := Run.registryKept
    ((shared.append (fromFin.append (pre.snoc step))).invariant h.genesis.invariant) post
    (.inl (h.beforePq))
  obtain ⟨x, foundX, life⟩ := kept.life.validators v.toNat w foundB
  obtain rfl : x = u := Option.some.inj (foundX.symm.trans foundU)
  have exitX := congrArg UInt64.toNat (life.exitEpoch set)
  obtain ⟨-, wdEq⟩ := kept.withdrawable v.toNat w x foundB foundX set
  have wdSame : x.withdrawableEpoch = w.withdrawableEpoch := by
    rcases wdEq with slashed | same
    · exact absurd slashed (by simp [previousOnlyKeys_unslashed member x foundU])
    · exact same
  have delayed := (shared.append (fromFin.append
    ((pre.snoc step).append post))).exit_withdrawable_delay h.genesis
        (absurd · (Nat.not_le_of_lt (h.beforePq))) v.toNat x foundU
    (by rw [life.exitEpoch set]; exact set)
  rw [← wdSame]
  have := (Internal.Setting.delay h)
  omega

/-- A key with no charge on a run has not started its rise on it. -/
private theorem riseScan_of_none (v high : ℕ) {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (uncharged : ∀ c ∈ run.departureCharges, c.index ≠ v) :
    Internal.riseScan v high run = (false, 0) := by
  induction run with
  | nil => rfl
  | snoc pre step ih =>
    have before := ih fun c member => uncharged c (by simp [Run.departureCharges, member])
    have notCharged : step.departureCharges.any (·.index == v) = false := by
      refine Bool.eq_false_iff.mpr fun any => ?_
      obtain ⟨c, member, index⟩ := List.any_eq_true.mp any
      exact uncharged c (by simp [Run.departureCharges, member]) (beq_iff_eq.mp index)
    simp [Internal.riseScan, before, notCharged]

/-- A run after a run with no charge of the key reads the same rise as it does alone. -/
private theorem riseScan_append_of_none (v high : ℕ) {x m y : ForkedBeaconState preset}
    (pre : Run config checks x m) (post : Run config checks m y)
    (uncharged : ∀ c ∈ pre.departureCharges, c.index ≠ v) :
    Internal.riseScan v high (pre.append post) = Internal.riseScan v high post := by
  induction post with
  | nil => exact riseScan_of_none v high pre uncharged
  | snoc post step ih => simp only [Run.append, Internal.riseScan, ih]

/-- An assigned exit stays set, so an unset key has no charge on a prefix of the run. -/
private theorem no_prefix_charge_of_unset {x m y : ForkedBeaconState preset}
    (pre : Run config checks x m) (post : Run config checks m y) (i : ℕ)
    (unset : ∀ w, y.state.validators.data[i]? = some w → w.exitEpoch = FAR_FUTURE_EPOCH) :
    ∀ c ∈ pre.departureCharges, c.index ≠ i := by
  intro c member index
  obtain ⟨w, found, assigned⟩ := (pre.append post).departure_charge_assigned c
    (by simp [Run.departureCharges_append, member])
  exact assigned (unset w (index ▸ found))

/-- The credits and the rise of the shared run `pre` add to those of the run `rest` after it. -/
private theorem prefix_append_credits (v : ValidatorIndex) (highC : ℕ)
    -- The run `pre` leads from a state `t` to the split.
    {t : BeaconState preset fork} (pre : Run config checks ⟨fork, t⟩ ⟨fork, split⟩)
    -- The run `rest` leads from the split to a state `m`.
    {m : ForkedBeaconState preset} (rest : Run config checks ⟨fork, split⟩ m)
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork) (beforePq : fork < .pq)
    -- The split is in the epoch of `t`, so the run `pre` is inside one epoch.
    (sameEpoch : getCurrentEpoch split = getCurrentEpoch t)
    -- The key `v` has no departure charge on `pre`.
    (noneBefore : ∀ c ∈ pre.departureCharges, c.index ≠ v.toNat) :
    -- Its proposer and consolidation credits are the proposer ones on `pre` plus both on `rest`.
    Internal.propC (pre.append rest) highC v.toNat = Internal.propN pre highC v.toNat +
      Internal.propC rest highC v.toNat ∧
      -- Its whistleblower credits are those on `pre` plus those on `rest`.
      Internal.whistC (pre.append rest) highC v.toNat =
        Internal.whistC pre highC v.toNat + Internal.whistC rest highC v.toNat ∧
      -- Its rise reads the same on `pre` then `rest` as on `rest` alone.
      Internal.riseScan v.toNat highC (pre.append rest) = Internal.riseScan v.toNat highC rest := by
  -- The run `pre` is inside one epoch, so it holds no consolidation or deposit credit.
  have noCons := (same_epoch_no_epoch_credits v highC pre electra beforePq sameEpoch).1
  have propPre := Internal.propC_split pre highC v.toNat
  have propSplit : Internal.propC (pre.append rest) highC v.toNat =
      Internal.propC pre highC v.toNat + Internal.propC rest highC v.toNat :=
        Internal.creditScan_append _ _ _ _ pre rest
  exact ⟨by omega, Internal.creditScan_append _ _ _ _ pre rest,
    riseScan_append_of_none v.toNat highC pre rest noneBefore⟩

/-- The data at the start of the split's epoch that bounds a key charged in that epoch. -/
private theorem split_epoch_start_data
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The first state `t` of the split's epoch is on the shared run.
    (highC : ℕ) {t : BeaconState preset fork} (toT : Run config checks g ⟨fork, t⟩)
    -- A run `pre` leads from `t` to the split.
    (pre : Run config checks ⟨fork, t⟩ ⟨fork, split⟩)
    -- The split and `t` are in the same epoch.
    (sameEpoch : getCurrentEpoch split = getCurrentEpoch t)
    -- Every step of `toT` starts in an epoch before the epoch of `t`.
    (earlier : ∀ {u w : ForkedBeaconState preset}
    -- A step leads from `p` to `q`, and a run `rest` from `q` to the counted state.
    (step : Step config checks u w),
      -- The states `c` and `p` are in the same epoch.
      toT.Contains step → (getCurrentEpoch u.state).toNat < (getCurrentEpoch t).toNat)
    -- A run `cf` leads from the split to `p`.
    {p q : ForkedBeaconState preset} (cf : Run config checks ⟨fork, split⟩ p)
    (step : Step config checks p q) (rest : Run config checks q ⟨fork, counted⟩)
    -- The epoch of the counted state is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1) {v : ValidatorIndex}
    -- The key's charge step starts in the split's epoch.
    (inSplitEpoch : ¬ (getCurrentEpoch split).toNat < (getCurrentEpoch p.state).toNat)
    -- The step has a departure charge of the key `v`.
    (charged : step.departureCharges.any (·.index == v.toNat) = true) :
    -- A state `c` cuts the run from `t` to the charge into a run `before` and a run `r`.
    ∃ (c : ForkedBeaconState preset) (before : Run config checks ⟨fork, t⟩ c)
      -- The two runs make up `pre` and the front of C's run.
      (r : Run config checks c p), before.append r = pre.append cf ∧
      -- The key is in the registry at `c`.
      v.toNat < c.state.validators.data.size ∧ getCurrentEpoch c.state = getCurrentEpoch p.state ∧
      -- The effective balance stays the same from `c` to the charge.
      effectiveAt c v.toNat = effectiveAt p v.toNat ∧
      -- At `c` the smaller of balance and cap is at most the effective balance plus the band.
      min (actualBalanceAt c v.toNat) (PinTerms.capAt c v.toNat) ≤
        effectiveAt c v.toNat + preset.upwardBand ∧
      -- Below the cap at `c`, the balance there is at most the effective balance plus the band.
      (effectiveAt c v.toNat < PinTerms.capAt c v.toNat →
        actualBalanceAt c v.toNat ≤ effectiveAt c v.toNat + preset.upwardBand) ∧
      -- Over `r` the balance rises at most by net block credits and non-reward slot credits.
      actualBalanceAt p v.toNat ≤ actualBalanceAt c v.toNat + Internal.netScan v.toNat highC r +
        (Internal.creditScan (fun _ => false) (fun s => decide (s ≠ .rewards)) v.toNat highC r) :=
          by
  have pElectra : .pectra ≤ p.fork := Nat.le_trans electra (fork_le_of_chainSteps cf.chainSteps)
  have pEpoch : (getCurrentEpoch p.state).toNat ≤ highC + 1 :=
    Nat.le_trans (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps
      ((Run.nil.snoc step).append rest).chainSteps)) endEpochC
  have splitLe := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps cf.chainSteps)
  have sameNat := congrArg UInt64.toNat sameEpoch
  have sameT : getCurrentEpoch (⟨fork, t⟩ : ForkedBeaconState preset).state =
      getCurrentEpoch p.state := UInt64.toNat_inj.mp (by simp only at splitLe sameNat ⊢; omega)
  have hystT : Hysteresis t := by
    cases toT with
    | nil => exact absurd (Nat.lt_of_le_of_lt h.altair h.genesis.before) (by decide)
    | snoc before last =>
      have crossing := earlier last (.last before last)
      have ok := DirectSafety.Apriori.Internal.slot_of_crossing last crossing
      apply hysteresis_of_run_slot h.genesis h.bands h.caps h.facts.activation before ok
      exact nextSlot_boundary_of_crossing (advanceSlotAcross_cases ok).1
        (by simpa only [getCurrentEpoch_toNat] using crossing)
  have below : getCurrentEpoch p.state < FAR_FUTURE_EPOCH := UInt64.lt_iff_toNat_lt.mpr (by
    have := getCurrentEpoch_succ_lt_farFuture h.twoSlots p.state; omega)
  obtain ⟨insideT, effEq, floor, up, rise⟩ := charge_start_at highC (pre.append cf) step
    v.toNat (Nat.le_trans (by decide) pElectra)
    (Nat.lt_of_le_of_lt (fork_le_of_chainSteps rest.chainSteps) (h.beforePq))
    below sameT hystT pEpoch charged
  exact ⟨⟨fork, t⟩, Run.nil, pre.append cf, Run.nil_append _, insideT, sameT, effEq, floor, up,
    rise⟩

/-- Two splits of a run at steps that charge the same key start at the same state.

One split is a prefix of the other.

If the first step comes first, the exit it assigns stays assigned.

So the second step cannot charge it. -/
private theorem charge_site_start {x y p q cp cq : ForkedBeaconState preset}
    {tail : Run config checks x y} (front : Run config checks x p) (step : Step config checks p q)
    (post : Run config checks q y) (site : (front.snoc step).append post = tail)
    (cfront : Run config checks x cp) (cstep : Step config checks cp cq)
    (cpost : Run config checks cq y) (csite : (cfront.snoc cstep).append cpost = tail) {i : ℕ}
    (charges : step.departureCharges.any (·.index == i) = true)
    (cCharges : cstep.departureCharges.any (·.index == i) = true) : p = cp := by
  obtain ⟨-, w, -, foundQ, unset, assigned⟩ := Internal.charge_exits step charges
  obtain ⟨-, cw, -, foundCq, cUnset, cAssigned⟩ := Internal.charge_exits cstep cCharges
  rcases Run.prefix_total (cfront.snoc cstep) cpost (front.snoc step) post csite site with
    ⟨r, extended⟩ | ⟨r, extended⟩
  · rcases Run.prefix_snoc (cfront.snoc cstep) r front step extended with
      ⟨rfl, same⟩ | ⟨r', earlier⟩
    · cases eq_of_heq same
      rfl
    · obtain ⟨later, foundLater, -, exit⟩ := r'.loweredLifecycle.validators i cw foundCq
      exact absurd (unset later foundLater) (exit cAssigned).1
  · rcases Run.prefix_snoc (front.snoc step) r cfront cstep extended with
      ⟨rfl, same⟩ | ⟨r', earlier⟩
    · cases eq_of_heq same
      rfl
    · obtain ⟨later, foundLater, -, exit⟩ := r'.loweredLifecycle.validators i w foundQ
      exact absurd (cUnset later foundLater) (exit assigned).1

/-- The effective balance at its slashing of a charged key of the split's registry. -/
private theorem registry_charge_of
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- A run `fromFin` leads from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- R's run goes from the split to the pulled state.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    {eventsF events : List (BalanceEvent preset)} (high : ℕ)
    -- This run is the shared run from a state `t` of the split's epoch, or the empty run.
    {t : BeaconState preset fork} (pre : Run config checks ⟨fork, t⟩ ⟨fork, split⟩)
    -- The split and `t` are in the same epoch.
    (sameEpoch : getCurrentEpoch split = getCurrentEpoch t)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of the counted state is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The replay of `tailC`, for the steps that start by epoch `highC + 1`, gives `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    {eventsP : List (BalanceEvent preset)}
    -- A step leads from `a` to `b`.
    {a b : ForkedBeaconState preset} (step : Step config checks a b)
    -- The step is one of `tailC`.
    (member : tailC.Contains step)
    -- The key `v` is in the registry of the split.
    (v : ValidatorIndex) (inside : v.toNat < split.validators.data.size)
    -- The key is unslashed at `a` and slashed at `b`, so C's branch slashes it there.
    (flag : (!(a.state.validators.data[v.toNat]?.map (·.slashed)).getD false &&
      (b.state.validators.data[v.toNat]?.map (·.slashed)).getD false) = true)
    -- C's run has a departure charge of `v`.
    (charged : (tailC.departureCharges.any fun c => c.index == v.toNat) = true)
    -- This gives the bound at the charge, from the charge step and the run to it.
    (bound : ∀ {front : Run config checks ⟨fork, split⟩ a}
        {post : Run config checks b ⟨fork, counted⟩} {p q : ForkedBeaconState preset}
        {eventsY : List (BalanceEvent preset)}
        (cf : Run config checks ⟨fork, split⟩ p) (step' : Step config checks p q)
        (post' : Run config checks q a),
        (cf.snoc step').append post' = front →
        (cf.snoc step').append ((post'.snoc step).append post) = tailC →
        step'.departureCharges.any (·.index == v.toNat) = true →
        a.fork = fork → (getCurrentEpoch a.state).toNat ≤ highC + 1 →
        front.balanceEvents highC = .ok eventsY →
        (∀ w, q.state.validators.data[v.toNat]? = some w →
          (getCurrentEpoch a.state).toNat < w.withdrawableEpoch.toNat) →
        effectiveAt a v.toNat ≤ effectiveAt p v.toNat + preset.upwardBand +
          (Internal.propC (pre.append front) highC v.toNat + Internal.whistC (pre.append front)
            highC v.toNat +
            Internal.syncCr (eventsP ++ eventsY) v.toNat) + (Internal.riseScan v.toNat highC
              (pre.append front)).2) :
    -- One is the price of the key's charge on `tailC`, plus its rise after that charge.
    effectiveAt a v.toNat ≤ Internal.chargeAmt tailC v.toNat + Internal.riseQ tailC highC v.toNat +
      -- One is its proposer, whistleblower and sync credits on `pre`, without consolidations.
      (Internal.propN pre highC v.toNat + Internal.whistC pre highC v.toNat + Internal.syncCr
        -- At `a`, before the slashing, the key's effective balance is at most a sum of three terms.
        eventsP v.toNat) +
      -- One is its credit slack on C's branch.
      Internal.whistleSlack (pinTerms config pulled anc fin) tailC (fromFin.append tail) highC high
        eventsC eventsF events fin v.toNat := by
  -- If the slashing step assigns the exit, that step is the charge.
  --
  -- If an earlier step assigned it, the balance before the slashing is bounded by the charge step.
  --
  -- The key is not withdrawable at the slashing, since it is still slashable there.
  --
  -- The credits are at most the slack's credits, at eleven tenths.
  classical
  obtain ⟨shared⟩ := h.toFin
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at flag
  obtain ⟨flagA, flagB⟩ := flag
  obtain ⟨front, post, cut, aEpoch⟩ :=
    DirectSafety.Apriori.Internal.Run.contains_step_split_epoch member
  have aEarly : a.fork < .pq := Nat.lt_of_le_of_lt
    (Nat.le_trans step.chainStep.fork_le (fork_le_of_chainSteps post.chainSteps)) h.beforePq
  have insideA : v.toNat < a.state.validators.data.size :=
    Nat.lt_of_lt_of_le inside front.validators_size_le
  have insideB : v.toNat < b.state.validators.data.size :=
    Nat.lt_of_lt_of_le insideA (Run.nil.snoc step : Run config checks a b).validators_size_le
  obtain ⟨old, foundA⟩ : ∃ w, a.state.validators.data[v.toNat]? = some w :=
    ⟨_, Array.getElem?_eq_getElem insideA⟩
  obtain ⟨new, foundB⟩ : ∃ w, b.state.validators.data[v.toNat]? = some w :=
    ⟨_, Array.getElem?_eq_getElem insideB⟩
  have cleanA : old.slashed = false := by simpa [foundA] using flagA
  have markedB : new.slashed = true := by simpa [foundB] using flagB
  by_cases unset : old.exitEpoch = FAR_FUTURE_EPOCH
  · -- the slashing assigns the exit, so it is the charge
    have := Internal.slash_exit_charge h fromFin tailC step member v.toNat old new foundA foundB
      unset
      markedB
    omega
  -- an earlier step assigned the exit
  subst cut
  have aFork : a.fork = fork :=
    Internal.fork_eq_of_run front ((Run.nil.snoc step).append post) (Nat.le_refl _)
  have aEpoch' : (getCurrentEpoch a.state).toNat ≤ (getCurrentEpoch counted).toNat := aEpoch
  have unsetSplit : ∀ w, (⟨fork, split⟩ : ForkedBeaconState preset).state.validators.data[
      v.toNat]? = some w → w.exitEpoch = FAR_FUTURE_EPOCH := by
    intro w0 found0
    by_contra assigned0
    obtain ⟨c, cMember, cIndex⟩ := List.any_eq_true.mp charged
    have cIndex' : c.index = v.toNat := by simpa using cIndex
    obtain ⟨p', q', pre', step', post', -, vv, ww, foundP, -, unsetP, -, -, -⟩ :=
      ((front.snoc step).append post).departure_charge_site c cMember
    rw [cIndex'] at foundP
    obtain ⟨x, foundX, life⟩ := (pre'.registryLifecycle (.inl (Nat.lt_of_le_of_lt
      (fork_le_of_chainSteps ((Run.nil.snoc step').append post').chainSteps)
      (h.beforePq)))).validators v.toNat w0 found0
    obtain rfl : x = vv := Option.some.inj (foundX.symm.trans foundP)
    exact assigned0 (by rw [← life.exitEpoch assigned0]; exact unsetP)
  obtain ⟨c0, c0Member, c0Index, -⟩ :=
    Internal.Run.charge_of_exit front
        aEarly v.toNat unsetSplit old foundA unset
  obtain ⟨p, q, cf, step', post', cut', vv, ww, foundP, foundQ, unsetP, setQ, amount, -⟩ :=
    front.departure_charge_site c0 c0Member
  rw [c0Index] at foundP foundQ
  have inRun : c0 ∈ ((front.snoc step).append post).departureCharges := by
    rw [Run.departureCharges_append]
    simp [Run.departureCharges, c0Member]
  have chargeEq : Internal.chargeAmt ((front.snoc step).append post) v.toNat = c0.amount := by
    unfold Internal.chargeAmt
    rw [Internal.find_charge inRun (by simp [c0Index])
      (fun d inD hd =>
        Internal.charge_unique ((front.snoc step).append post) inD inRun (by simpa [c0Index] using
          hd))]
    exact Internal.chargePrice_of_electra electra c0
  have amountEq : c0.amount = effectiveAt p v.toNat := by simp [amount, effectiveAt, foundP]
  -- the charge step
  obtain ⟨d, dMember, dIndex, -⟩ :=
    (Run.nil.snoc step').departure_charge_of_assigned v.toNat vv ww foundP foundQ unsetP setQ
      (.inl (Nat.lt_of_le_of_lt (fork_le_of_chainSteps ((post'.snoc step).append post).chainSteps)
        (h.beforePq)))
  have hcharge : step'.departureCharges.any (·.index == v.toNat) = true :=
    List.any_eq_true.mpr ⟨d, by simpa [Run.departureCharges] using dMember, by simpa using dIndex⟩
  have site : (cf.snoc step').append ((post'.snoc step).append post) =
      (front.snoc step).append post := by
    rw [← cut']
    exact Run.append_assoc _ _ _
  -- the key is not withdrawable at the slashing
  have held : ∀ w, q.state.validators.data[v.toNat]? = some w →
      (getCurrentEpoch a.state).toNat < w.withdrawableEpoch.toNat := by
    intro w foundW
    have eqW : w = ww := Option.some.inj (foundW.symm.trans foundQ)
    have lateA : (getCurrentEpoch a.state).toNat < old.withdrawableEpoch.toNat :=
      Internal.newly_slashed_unwithdrawable h.genesis h.caps (shared.append (fromFin.append front))
        step
        foundA foundB cleanA markedB
    have kept := Run.registryKept
      ((shared.append (fromFin.append (cf.snoc step'))).invariant h.genesis.invariant) post'
      (.inl (by rw [aFork]; exact h.beforePq))
    obtain ⟨-, wdEq⟩ := kept.withdrawable v.toNat ww old foundQ foundA setQ
    have same : old.withdrawableEpoch = ww.withdrawableEpoch :=
      wdEq.resolve_left (by simp [cleanA])
    rw [eqW, ← same]
    exact lateA
  obtain ⟨eventsY, replayedY⟩ := front.balanceEvents_ok_any_fork highC
  have whole := bound cf step' post' cut' site hcharge aFork (by omega) replayedY held
  -- the credits of `pre` are its proposer, whistleblower and sync credits
  have noneBefore := no_prefix_charge_of_unset pre Run.nil v.toNat unsetSplit
  obtain ⟨propSplit, whistSplit, riseSame⟩ := prefix_append_credits v highC pre front electra
    (h.beforePq) sameEpoch noneBefore
  rw [riseSame] at whole
  -- the rise of the whole run is at least the rise before the slashing
  obtain ⟨seenC, riseMono, -⟩ := rise_fold v.toNat highC (front.snoc step)
    ((Internal.riseScan_fst _ _ _).mpr ⟨c0, by simp [Run.departureCharges, c0Member], c0Index⟩) post
    endEpochC
  have riseSnoc : (Internal.riseScan v.toNat highC front).2 ≤
      (Internal.riseScan v.toNat highC (front.snoc step)).2 := by
    simp only [Internal.riseScan]
    split_ifs <;> omega
  have rise := Internal.riseQ_eq_of_seen _ _ _ seenC
  -- the credits before the slashing are at most those of the run
  have propLe := Internal.creditScan_prefix_le (fun s => decide (s = .rewards ∨ s =
      .consolidations))
    (fun s => decide (s = .consolidations)) v.toNat highC front step post
  have whistLe := Internal.creditScan_prefix_le (fun s => decide (s = .slashings)) (fun _ => false)
    v.toNat highC front step post
  have parts := (Internal.credit_parts_le ((front.snoc step).append post) highC v replayedC).2
  have syncSplit : Internal.syncCr (eventsP ++ eventsY) v.toNat =
      Internal.syncCr eventsP v.toNat + Internal.syncCr eventsY v.toNat := by
    simp only [Internal.syncCr, List.map_append, List.sum_append]
  have syncLe := Internal.syncCr_prefix_le front step post highC replayedY replayedC v.toNat
  unfold Internal.whistleSlack Internal.whistleSlackBase
  simp only [Internal.propC, Internal.whistC] at whole propSplit whistSplit parts ⊢
  omega

/-- The effective balance at its slashing of a charged key of the split's registry. -/
private theorem registry_charge
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The run `fromFin` goes from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- R's run goes from the split to the pulled state.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    -- Two lists of events and an epoch bound `high`, which only the slack reads.
    {eventsF events : List (BalanceEvent preset)} (high : ℕ)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of the counted state is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- A step leads from `a` to `b`.
    {a b : ForkedBeaconState preset} (step : Step config checks a b)
    -- The step is a step of C's run.
    (member : tailC.Contains step)
    -- The key `i` is a position of the split's registry.
    (i : ℕ) (inside : i < split.validators.data.size)
    -- The step slashes `i`: it is unslashed at `a` and slashed at `b`.
    (flag : (!(a.state.validators.data[i]?.map (·.slashed)).getD false &&
      (b.state.validators.data[i]?.map (·.slashed)).getD false) = true)
    -- C's run has a departure charge of `i`.
    (charged : (tailC.departureCharges.any fun c => c.index == i) = true)
    -- A run `cfront` leads from the split to `cp`.
    {cp cq : ForkedBeaconState preset} (cfront : Run config checks ⟨fork, split⟩ cp)
    -- A step `cstep` leads from `cp` to `cq`, and a run `cpost` from `cq` to C.
    (cstep : Step config checks cp cq) (cpost : Run config checks cq ⟨fork, counted⟩)
    -- These three parts make up C's run.
    (csite : (cfront.snoc cstep).append cpost = tailC)
    -- The step `cstep` has a departure charge of `i`.
    (charge : cstep.departureCharges.any (·.index == i) = true)
    -- The step `cstep` starts in an epoch after the split's.
    (started : (getCurrentEpoch split).toNat < (getCurrentEpoch cp.state).toNat) :
    -- The effective balance of `i` at `a` fits three terms that leave out the shared prefix.
    effectiveAt a i ≤
      -- The first is the price of its charge: its effective balance before its exit is assigned.
      Internal.chargeAmt tailC i +
      -- The second is its rise on C's run: an upward band and its epoch rewards since the charge.
      Internal.riseQ tailC highC i +
      -- The third is the slack for the credits and rewards of `i` on C's branch.
      Internal.whistleSlack (pinTerms config pulled anc fin) tailC (fromFin.append tail) highC high
        eventsC eventsF events fin i := by
  obtain ⟨v, rfl⟩ := Uint64.exists_toNat_eq
    (inside.trans_le h.splitIndexable)
  have core := registry_charge_of h electra fromFin tail high
      (Run.nil : Run config checks ⟨fork, split⟩ _)
    rfl tailC highC endEpochC replayedC (eventsP := []) step member v inside flag charged
    (eventsF := eventsF) (events := events) (by
      intro front post p q eventsY cf step' post' cut' site hcharge aFork aEpoch replayedY held
      have sameStart := charge_site_start cf step' _ site cfront cstep cpost csite hcharge charge
      have later : (getCurrentEpoch split).toNat < (getCurrentEpoch p.state).toNat := by
        rw [sameStart]
        exact started
      have := charge_effective_bound h electra (y := a) aFork front highC aEpoch replayedY cf step'
          post'
        cut' hcharge later held
      simpa only [Run.nil_append, List.nil_append] using this)
  simp only [Internal.propN, Internal.whistC, Internal.creditScan_nil, Internal.syncCr,
    List.map_nil, List.sum_nil,
    Nat.add_zero] at core
  exact core

/-- The effective balance at its slashing of a charged key whose charge is in the split's epoch. -/
private theorem registry_charge_split_epoch
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The run `fromFin` goes from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- R's run goes from the split to the pulled state.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    -- Two lists of events and an epoch bound `high`, which only the slack reads.
    {eventsF events : List (BalanceEvent preset)} (high : ℕ)
    -- The epoch's start `t` is on the shared run, before the split.
    {t : BeaconState preset fork} (toT : Run config checks g ⟨fork, t⟩)
    -- The key's credits from `t` come through the shared suffix `pre`, and then through C's run.
    (pre : Run config checks ⟨fork, t⟩ ⟨fork, split⟩)
    -- The split and `t` share an epoch, so `pre` has only proposer, whistleblower and sync credits.
    (sameEpoch : getCurrentEpoch split = getCurrentEpoch t)
    -- Every step of `toT` starts before the epoch of `t`, so `t` has the bands of hysteresis.
    (earlier : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      toT.Contains step → (getCurrentEpoch u.state).toNat < (getCurrentEpoch t).toNat)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of the counted state is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- The balance events of `pre`, for steps starting by epoch `highC + 1`, are `eventsP`.
    {eventsP : List (BalanceEvent preset)} (replayedP : pre.balanceEvents highC = .ok eventsP)
    -- A step leads from `a` to `b`.
    {a b : ForkedBeaconState preset} (step : Step config checks a b)
    -- The step is a step of C's run.
    (member : tailC.Contains step)
    -- The key `i` is a position of the split's registry.
    (i : ℕ) (inside : i < split.validators.data.size)
    -- The step slashes `i`: it is unslashed at `a` and slashed at `b`.
    (flag : (!(a.state.validators.data[i]?.map (·.slashed)).getD false &&
      (b.state.validators.data[i]?.map (·.slashed)).getD false) = true)
    -- C's run has a departure charge of `i`.
    (charged : (tailC.departureCharges.any fun c => c.index == i) = true)
    -- A run `cfront` leads from the split to `cp`.
    {cp cq : ForkedBeaconState preset} (cfront : Run config checks ⟨fork, split⟩ cp)
    -- A step `cstep` leads from `cp` to `cq`, and a run `cpost` from `cq` to C.
    (cstep : Step config checks cp cq) (cpost : Run config checks cq ⟨fork, counted⟩)
    -- These three parts make up C's run.
    (csite : (cfront.snoc cstep).append cpost = tailC)
    -- The step `cstep` has a departure charge of `i`.
    (charge : cstep.departureCharges.any (·.index == i) = true)
    -- The step `cstep` starts in the split's epoch.
    (inSplitEpoch : ¬ (getCurrentEpoch split).toNat < (getCurrentEpoch cp.state).toNat) :
    -- The effective balance of `i` at `a` is at most the sum of four terms.
    effectiveAt a i ≤
      -- The first is the price of its charge: its effective balance before its exit is assigned.
      Internal.chargeAmt tailC i +
      -- The second is its rise on C's run: an upward band and its epoch rewards since the charge.
      Internal.riseQ tailC highC i +
      -- The third is its proposer, whistleblower and sync credits on `pre`, from the epoch's start.
      (Internal.propN pre highC i + Internal.whistC pre highC i + Internal.syncCr eventsP i) +
      -- The fourth is the slack for the credits and rewards of `i` on C's branch.
      Internal.whistleSlack (pinTerms config pulled anc fin) tailC (fromFin.append tail) highC high
        eventsC eventsF events fin i := by
  obtain ⟨v, rfl⟩ := Uint64.exists_toNat_eq
    (inside.trans_le h.splitIndexable)
  refine registry_charge_of h electra fromFin tail high pre sameEpoch tailC highC endEpochC
      replayedC step
    member v inside flag charged ?_
  intro front post p q eventsY cf step' post' cut' site hcharge aFork aEpoch replayedY held
  have sameStart := charge_site_start cf step' _ site cfront cstep cpost csite hcharge charge
  have notStarted : ¬ (getCurrentEpoch split).toNat < (getCurrentEpoch p.state).toNat := by
    rw [sameStart]
    exact inSplitEpoch
  have start := split_epoch_start_data h electra highC toT pre sameEpoch earlier cf step'
    ((post'.snoc step).append post) endEpochC notStarted hcharge
  exact charge_effective_bound_of h electra toT (y := a) aFork (pre.append front) highC aEpoch
    (DirectSafety.Apriori.Internal.balanceEvents_append pre front highC replayedP replayedY)
    (pre.append cf) step' post'
    (by rw [← cut']; exact (Run.append_assoc pre (cf.snoc step') post').symm) hcharge
    start held

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- The registry keys of the split are bounded at each slashing step on C's branch. -/
theorem registry_bounds
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- R's run goes from the split to the pulled state, with the replay horizon `high`.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩) (high : ℕ)
    -- The epoch of the pulled state is at most `high + 1`.
    (endEpoch : (getCurrentEpoch pulled).toNat ≤ high + 1)
    -- The balance events of R's run, for steps starting by epoch `high + 1`, are `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- The run `fromFin` goes from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- The balance events of that run, for steps starting by epoch `high + 1`, are `eventsF`.
    {eventsF : List (BalanceEvent preset)} (replayedF : fromFin.balanceEvents high = .ok eventsF)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of the counted state is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- The run `toB` goes from `g` to a state `b`.
    {b : BeaconState preset fork} (toB : Run config checks g ⟨fork, b⟩)
    -- The run `pre` goes from `b` to the split.
    (pre : Run config checks ⟨fork, b⟩ ⟨fork, split⟩)
    -- The split is in the epoch of `b`.
    (sameEpoch : getCurrentEpoch split = getCurrentEpoch b)
    -- Each step of `toB` starts before the epoch of `b`.
    (earlier : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      toB.Contains step → (getCurrentEpoch u.state).toNat < (getCurrentEpoch b).toNat)
    -- The balance events of `pre`, for steps starting by epoch `highC + 1`, are `eventsP`.
    {eventsP : List (BalanceEvent preset)} (replayedP : pre.balanceEvents highC = .ok eventsP) :
    -- Take any step, from a state `a` to a state `b`.
    (∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      -- Assume that the step is in C's run, and take a key `i` of the split's registry.
      tailC.Contains step → ∀ i, i < split.validators.data.size →
        -- Assume that `i` is unslashed at the split.
        (split.validators.data[i]?.map (·.slashed)).getD false = false →
        -- Assume that the step slashes `i`: it is unslashed at `a` and slashed at `b`.
        (!(a.state.validators.data[i]?.map (·.slashed)).getD false &&
          (b.state.validators.data[i]?.map (·.slashed)).getD false) = true →
          -- Then its effective balance at `a` is at most its whistleblower stake bound.
          effectiveAt a i ≤ Internal.whistleEnv (pinTerms config pulled anc fin) pulled anc fin i +
            -- Add the allowance for its credits and rounding.
            Internal.whistleSlack (pinTerms config pulled anc fin) tailC (fromFin.append tail) highC
              high
              eventsC eventsF events fin i) ∧
    -- Take any step, from a state `a` to a state `b`.
    (∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      -- Assume that the step is in C's run, and take a key `i` of the split's registry.
      tailC.Contains step → ∀ i, i < split.validators.data.size →
        -- Assume that `i` is unslashed at the split.
        (split.validators.data[i]?.map (·.slashed)).getD false = false →
        -- Assume that the step slashes `i`: it is unslashed at `a` and slashed at `b`.
        (!(a.state.validators.data[i]?.map (·.slashed)).getD false &&
          (b.state.validators.data[i]?.map (·.slashed)).getD false) = true →
        -- Assume that C's run charges `i` to depart.
        (tailC.departureCharges.any fun c => c.index == i) = true →
          -- Then its effective balance at `a` is at most its charge price plus its rise on C's run.
          effectiveAt a i ≤ Internal.chargeAmt tailC i + Internal.riseQ tailC highC i +
            -- Add its proposer, whistleblower and sync credits on `pre`, in the split's epoch.
            (Internal.propN pre highC i + Internal.whistC pre highC i + Internal.syncCr eventsP i) +
            -- Add the allowance for its credits and rounding.
            Internal.whistleSlack (pinTerms config pulled anc fin) tailC (fromFin.append tail) highC
              high
              eventsC eventsF events fin i) := by
  classical
  have start := Internal.finalized_start (config := config) (checks := checks) (pulled := pulled)
    (anc := anc) (fin := fin)
  obtain ⟨toPulled⟩ := h.toPulled
  have grows : split.validators.data.size ≤ pulled.validators.data.size :=
    registryGrows_of_chainSteps toPulled.chainSteps
  refine ⟨fun {a b} step member i inside unslashed flag => ?_,
    fun {a b} step member i inside unslashed flag charged => ?_⟩
  · by_cases beyond : fin.validators.data.size ≤ i
    · -- A key created after the finalized state.
      by_cases kept : (pinTerms config pulled anc fin).keptArm i = true
      · obtain ⟨v, rfl⟩ := Uint64.exists_toNat_eq
          (inside.trans_le h.splitIndexable)
        obtain ⟨c, toC, fromC, cutC, insideC, -, before, floorStart, -⟩ :=
          Internal.created_first_state h fromFin beyond inside
        exact Internal.registry_frozen h tail high endEpoch replayed fromFin replayedF
            tailC highC
          endEpochC replayedC step member v.toNat toC fromC cutC insideC before (.inr floorStart)
          unslashed flag
          (fun w found _ => Internal.late_of_exitAfterFin h v.toNat (Internal.created_exitAfterFin
              h
              beyond)
            w found)
          kept
      · exact Internal.registry_headroom (config := config) h tailC step member i kept _
    · have inFin : i < fin.validators.data.size := Nat.lt_of_not_le beyond
      obtain ⟨w, found⟩ : ∃ w, pulled.validators.data[i]? = some w :=
        ⟨_, Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le inside grows)⟩
      by_cases exited : w.exitEpoch.toNat + 1 ≤ (getCurrentEpoch fin).toNat
      · by_cases slashedR : (pinTerms config pulled anc fin).slashedRB i = true
        · by_cases kept : (pinTerms config pulled anc fin).keptArm i = true
          · refine Internal.registry_frozen h tail high endEpoch replayed fromFin replayedF
              tailC
                highC
              endEpochC replayedC step member i Run.nil fromFin (Run.nil_append fromFin) inFin
              (start i).1 (.inl (start i).2) unslashed
                  flag
              (fun w' found' unslashedR => ?_) kept
            -- R slashes the key, so it is not unslashed there
            rw [Internal.slashedRB_eq] at slashedR
            have := (of_decide_eq_true slashedR).1
            simp [found'] at this
            rw [this] at unslashedR
            exact absurd unslashedR (by decide)
          · exact Internal.registry_headroom (config := config) h tailC step member i kept _
        · exact Internal.registry_exited h fromFin tail high endEpoch replayedF tailC highC
              endEpochC
            replayedC step member i inside
            (fun w' found' => by
              obtain rfl := Option.some.inj (found.symm.trans found')
              exact exited) flag slashedR
      · -- A finalized key that exits at or after the finalized epoch.
        by_cases kept : (pinTerms config pulled anc fin).keptArm i = true
        · exact Internal.registry_frozen h tail high endEpoch replayed fromFin replayedF
            tailC highC
            endEpochC replayedC step member i Run.nil fromFin (Run.nil_append fromFin) inFin
            (start i).1 (.inl (start i).2) unslashed flag
            (fun w' found' _ => Internal.late_of_exitAfterFin h i
              (fun w'' found'' => by
                obtain rfl := Option.some.inj (found.symm.trans found'')
                omega) w' found') kept
        · exact Internal.registry_headroom (config := config) h tailC step member i kept _
  · by_cases e : .pectra ≤ fork
    swap
    · -- before Electra the charge costs the cap, which bounds the key's effective balance
      obtain ⟨c, chargeMember, chargeIndex⟩ := List.any_eq_true.mp charged
      have priced := Internal.chargeAmt_of_pre tailC e ⟨c, chargeMember, by simpa using chargeIndex⟩
      obtain ⟨shared⟩ := h.toFin
      obtain ⟨front, post, -, -⟩ :=
        DirectSafety.Apriori.Internal.Run.contains_step_split_epoch member
      have aFork : a.fork ≤ fork :=
        Nat.le_trans step.chainStep.fork_le (fork_le_of_chainSteps post.chainSteps)
      have capped := Internal.effectiveAt_le_cap_pre ((shared.append fromFin).append front)
        h.genesis h.caps (fun later => e (Nat.le_trans later aFork)) i
      omega
    -- the charge of the key on C's run, found from the exit that the step assigns
    obtain ⟨c, chargeMember, chargeIndex⟩ := List.any_eq_true.mp charged
    have indexEq : c.index = i := by simpa using chargeIndex
    obtain ⟨cp, cq, cfront, cstep, cpost, csite, u, w, foundU, foundW, unset, assigned, -, -⟩ :=
      tailC.departure_charge_site c chargeMember
    have charge : cstep.departureCharges.any (·.index == i) = true := by
      rw [← indexEq]
      exact Internal.step_charges_of_exits cstep foundU foundW unset assigned
    by_cases started : (getCurrentEpoch split).toNat < (getCurrentEpoch cp.state).toNat
    · have bound := registry_charge (eventsF := eventsF) (events := events) h e fromFin tail
        high
        tailC highC endEpochC replayedC step member i inside flag charged cfront cstep cpost
        csite charge started
      omega
    · exact registry_charge_split_epoch h e fromFin tail high toB pre sameEpoch earlier tailC
        highC
        endEpochC replayedC replayedP step member i inside flag charged cfront cstep cpost csite
        charge started

/-- A charged previous-only key whose charge is in the split's epoch. -/
private theorem previousOnlyKeys_charged_split_epoch
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- R's run goes from the split to the pulled state.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    {events : List (BalanceEvent preset)}
    -- The run `fromFin` goes from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- The epoch's start `b` is on the shared run, before the split.
    {b : BeaconState preset fork} (toB : Run config checks g ⟨fork, b⟩)
    -- The key's credits from `b` come through the shared suffix `pre`, then through C's run.
    (pre : Run config checks ⟨fork, b⟩ ⟨fork, split⟩)
    -- The split and `b` are in the same epoch.
    (sameEpoch : getCurrentEpoch split = getCurrentEpoch b)
    -- Every step of `toB` starts before the epoch of `b`, so `b` has the bands of hysteresis.
    (earlier : ∀ {u w : ForkedBeaconState preset}
    -- A step leads from `a` to `c`, and a run `post` from `c` to the counted state.
    (step : Step config checks u w),
      toB.Contains step → (getCurrentEpoch u.state).toNat < (getCurrentEpoch b).toNat)
    {eventsF : List (BalanceEvent preset)}
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of the counted state is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- The balance events of `pre`, for steps starting by epoch `highC + 1`, are `eventsP`.
    {eventsP : List (BalanceEvent preset)} (replayedP : pre.balanceEvents highC = .ok eventsP)
    -- The key `v` is a previous-only key: outside `V`, counted in C's quorum but not active at C.
    {v : ValidatorIndex} (member : v ∈ previousOnlyKeys counted V)
    -- A run `front` leads from the split to `a`.
    {a c : ForkedBeaconState preset} (front : Run config checks ⟨fork, split⟩ a)
    (step : Step config checks a c) (post : Run config checks c ⟨fork, counted⟩)
    -- These three parts make up C's run.
    (site : (front.snoc step).append post = tailC)
    -- The step has a departure charge of `v`.
    (charged : step.departureCharges.any (·.index == v.toNat) = true)
    -- The step starts in the split's epoch.
    (inSplitEpoch : ¬ (getCurrentEpoch split).toNat < (getCurrentEpoch a.state).toNat)
    -- The price of the key's charge due by C's epoch is its effective balance at `a`.
    (hexit : Internal.exitQ tailC v.toNat = effectiveAt a v.toNat) :
    -- It adds the price of its charge due by C's epoch and its rise on C's run after the charge.
    countedBalance counted v ≤ Internal.exitQ tailC v.toNat + Internal.riseQ tailC highC v.toNat +
      -- It adds its proposer, whistleblower and sync credits on `pre`, from the epoch's start.
      ((Internal.propN pre highC v.toNat + Internal.whistC pre highC v.toNat + Internal.syncCr
        eventsP v.toNat +
          -- It adds its proposer and consolidation credits on C's run.
          Internal.propC tailC highC v.toNat +
          -- It adds the terms of its rise that the third window adds.
          Internal.keyExtra (pinTerms config pulled anc fin) (fromFin.append tail) tailC highC
            eventsC events eventsF v.toNat (Internal.propC tailC highC v.toNat)) +
        -- It adds its whistleblower credits on C's run.
        Internal.whistC tailC highC v.toNat +
        -- It adds its sync credits and debits on R's run and on C's run.
        (Internal.syncF events v.toNat + Internal.syncF eventsC v.toNat) +
        -- It adds its drop if R's branch slashes it, and the rounding slack of its C-side credits.
        Internal.slashR (pinTerms config pulled anc fin) v.toNat + Internal.bandC tailC highC
          v.toNat +
        -- It adds the rounding slack of its R-branch sync debits and of its due consolidations.
        Internal.bandR (eventsF ++ events) v.toNat + Internal.bandX fin highC v.toNat) := by
  subst site
  obtain ⟨-, -, -, -, unset, -⟩ := Internal.charge_exits step charged
  have charges : ∃ c ∈ ((front.snoc step).append post).departureCharges, c.index = v.toNat := by
    obtain ⟨charge, member, index⟩ := List.any_eq_true.mp charged
    exact ⟨charge, by simp [Run.departureCharges_append, Run.departureCharges, member],
      beq_iff_eq.mp index⟩
  have start := split_epoch_start_data h electra highC toB pre sameEpoch earlier front step post
      endEpochC
    inSplitEpoch charged
  -- the whole run from `b`: the shared part `pre`, then C's run from the split
  have whole := charge_effective_bound_of h electra toB (y := ⟨fork, counted⟩) rfl
    (pre.append ((front.snoc step).append post)) highC endEpochC
    (DirectSafety.Apriori.Internal.balanceEvents_append pre _ highC replayedP replayedC)
    (pre.append front) step post (Run.append_assoc pre (front.snoc step) post).symm charged
    start (previousOnlyKeys_charged_held h member front step post charged)
  -- the credits of `pre` are its proposer, whistleblower and sync credits
  have noneBefore := no_prefix_charge_of_unset pre front v.toNat unset
  obtain ⟨propSplit, whistSplit, riseSame⟩ := prefix_append_credits v highC pre
    ((front.snoc step).append post) electra (h.beforePq) sameEpoch noneBefore
  have rise := Internal.riseQ_eq_of_seen _ _ _ ((Internal.riseScan_fst v.toNat highC _).mpr charges)
  have syncLe : Internal.syncCr eventsC v.toNat ≤ Internal.syncF eventsC v.toNat := by
    have := Internal.syncF_eq eventsC v.toNat
    unfold Internal.syncCr
    omega
  have syncSplit : Internal.syncCr (eventsP ++ eventsC) v.toNat =
      Internal.syncCr eventsP v.toNat + Internal.syncCr eventsC v.toNat := by
    simp only [Internal.syncCr, List.map_append, List.sum_append]
  have eCeq : countedBalance counted v = effectiveAt (⟨fork, counted⟩ : ForkedBeaconState preset)
    v.toNat :=
    rfl
  rw [riseSame] at whole
  omega

/-- A previous-only key whose exit R reads: no charge on C's run. -/
private theorem previousOnlyKeys_uncharged_key
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- R's run goes from the split to the pulled state, with the replay horizon `high`.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩) (high : ℕ)
    -- The epoch of the pulled state is at most `high + 1`.
    (endEpoch : (getCurrentEpoch pulled).toNat ≤ high + 1)
    -- The balance events of R's run, for steps starting by epoch `high + 1`, are `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- The run `fromFin` goes from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- The balance events of that run, for steps starting by epoch `high + 1`, are `eventsF`.
    {eventsF : List (BalanceEvent preset)} (replayedF : fromFin.balanceEvents high = .ok eventsF)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of the counted state is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- The key `v` is a previous-only key: outside `V`, counted in C's quorum but not active at C.
    {v : ValidatorIndex} (member : v ∈ previousOnlyKeys counted V)
    -- C's run has no departure charge of `v`.
    (uncharged : ¬ ∃ c ∈ tailC.departureCharges, c.index = v.toNat) :
    -- The balance of `v` at C is at most its exiting balance at R plus its rise in the pin.
    countedBalance counted v ≤ exitingBalance pulled v + (pinTerms config pulled anc fin).rise
        v.toNat +
      -- Add its proposer and consolidation credits on C's run.
      ((Internal.propC tailC highC v.toNat +
          -- Add the extra terms of its rise: sync debits, flow gain, unit and induced leak.
          Internal.keyExtra (pinTerms config pulled anc fin) (fromFin.append tail) tailC highC
            eventsC events eventsF v.toNat (Internal.propC tailC highC v.toNat)) +
        -- Add its whistleblower credits on C's run.
        Internal.whistC tailC highC v.toNat +
        -- Add its sync credits and debits on R's run and on C's run.
        (Internal.syncF events v.toNat + Internal.syncF eventsC v.toNat) +
        -- Add its drop if R's branch slashes it after the finalized epoch.
        Internal.slashR (pinTerms config pulled anc fin) v.toNat + Internal.bandC tailC highC
          v.toNat +
        -- Add its rounding slack for a sync debit on the runs from the finalized state to R.
        Internal.bandR (eventsF ++ events) v.toNat + Internal.bandX fin highC v.toNat) := by
  -- Its exit is assigned at the split.
  obtain ⟨shared⟩ := h.toFin
  obtain ⟨u, foundU, activeBefore, notNow⟩ := previousOnlyKeys_previous_only h member
  have exitU := ((previous_only_iff_exit counted u).mp ⟨activeBefore, notNow⟩).2
  have notFar := getCurrentEpoch_ne_farFuture h.twoSlots counted
  have assignedU : u.exitEpoch ≠ FAR_FUTURE_EPOCH := fun far =>
    notFar (UInt64.toNat_inj.mp (by rw [← exitU, far]))
  -- every exit is a charge, so the key's exit was assigned before the split
  have insideSplit : v.toNat < split.validators.data.size := by
    by_contra out
    obtain ⟨c, listed, index, -⟩ := Internal.Run.charge_of_exit tailC
        h.beforePq v.toNat
      (fun w hw => absurd (Array.getElem?_eq_some_iff.mp hw).1 out) u foundU assignedU
    exact uncharged ⟨c, listed, index⟩
  -- Before Electra a block deposit can top it up, and the cap that R's charge reads bounds it.
  by_cases electra : .pectra ≤ fork
  swap
  · -- before Electra the key's effective balance is at most the cap that R's charge reads
    obtain ⟨w, foundW⟩ : ∃ w, pulled.validators.data[v.toNat]? = some w :=
      ⟨_, Array.getElem?_eq_getElem
        (Nat.lt_of_lt_of_le insideSplit (tail.registryLifecycle (PqUncrossed.refl _)).size_le)⟩
    have cap := capAt_of_found_pre (z := ⟨fork, pulled⟩) (Nat.lt_of_not_le electra) foundW
    have capped := effectiveAt_le_cap_pre (shared.append (fromFin.append tailC)) h.genesis h.caps
      electra v.toNat
    have read : PinTerms.capAt ⟨fork, pulled⟩ v.toNat ≤ exitingBalance pulled v := by
      unfold exitingBalance
      simp only [electra, ↓reduceIte]
      exact le_max_right _ _
    have eCeq : countedBalance counted v =
        effectiveAt (⟨fork, counted⟩ : ForkedBeaconState preset) v.toNat := rfl
    omega
  -- From Electra its deposits on C's run are postponed, so only proposer credits count.
  have exitEq : exitingBalance pulled v = pulledBalance pulled v := by
    unfold exitingBalance
    simp only [electra, ↓reduceIte]
  rw [exitEq]
  obtain ⟨v0, found0⟩ : ∃ w, split.validators.data[v.toNat]? = some w :=
    ⟨_, Array.getElem?_eq_getElem insideSplit⟩
  have assigned0 : v0.exitEpoch ≠ FAR_FUTURE_EPOCH := fun far => by
    obtain ⟨c, listed, index, -⟩ := Internal.Run.charge_of_exit tailC
        h.beforePq v.toNat
      (fun w hw => by
        obtain rfl := Option.some.inj (found0.symm.trans hw)
        exact far) u foundU assignedU
    exact uncharged ⟨c, listed, index⟩
  obtain ⟨x, foundX, life⟩ :=
    (tailC.registryLifecycle (.inl (h.beforePq))).validators v.toNat v0 found0
  obtain rfl : x = u := Option.some.inj (foundX.symm.trans foundU)
  have exit0 := congrArg UInt64.toNat (life.exitEpoch assigned0)
  have delayed := (shared.append fromFin).exit_withdrawable_delay h.genesis
      (absurd · (Nat.not_le_of_lt (h.beforePq))) v.toNat v0 found0
    assigned0
  have held : (getCurrentEpoch counted).toNat < v0.withdrawableEpoch.toNat := by
    have := (Internal.Setting.delay h)
    omega
  have exited := Internal.exitEpoch_toNat_lt_of_ne_far assigned0
  have dep : (Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) v.toNat highC
    tailC) =
      0 := by
    refine Nat.le_zero.mp
      ((Internal.scan_le_events (fun _ => false) (fun s => decide (s = .deposits)) (· = .deposits)
        (by intro s; simp) tailC highC v replayedC).trans (Nat.le_of_eq ?_))
    exact Internal.Run.exiting_deposit_credit_zero
      ((shared.append fromFin).invariant h.genesis.invariant) tailC
      (h.beforePq) electra highC replayedC v.toNat v0 found0 exited held.le
  have credEq : Internal.credC tailC highC v.toNat = Internal.propC tailC highC v.toNat := by
    have split := Internal.credC_split tailC highC v.toNat
    have splitN := Internal.credN_split tailC highC v.toNat
    have splitP := Internal.propC_split tailC highC v.toNat
    have topUp := Internal.topUpC_of_electra tailC electra highC v.toNat
    omega
  have core := Internal.key_core h tail high endEpoch replayed fromFin replayedF tailC highC
      endEpochC
    replayedC v.toNat (Nat.lt_of_lt_of_le insideSplit tail.validators_size_le)
    (by rw [UInt64.ofNat_toNat]; exact (Finset.mem_filter.mp member).1)
  unfold Internal.keyCeiling at core
  rw [credEq] at core
  simp only [countedBalance, pulledBalance]
  omega

/-- The other keys that are previous-epoch-only in C, and their exits. -/
theorem previousOnlyCost_le
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- R's run goes from the split to the pulled state, with the replay horizon `high`.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩) (high : ℕ)
    -- The epoch of the pulled state is at most `high + 1`.
    (endEpoch : (getCurrentEpoch pulled).toNat ≤ high + 1)
    -- The balance events of R's run, for steps starting by epoch `high + 1`, are `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- The run `fromFin` goes from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- A run `toB` leads from `g` to `b`.
    {b : BeaconState preset fork} (toB : Run config checks g ⟨fork, b⟩)
    -- This run is the shared run from the start of the split's epoch.
    (pre : Run config checks ⟨fork, b⟩ ⟨fork, split⟩)
    -- The split and `b` are in the same epoch.
    (sameEpoch : getCurrentEpoch split = getCurrentEpoch b)
    -- Every step of `toB` starts before the epoch of `b`.
    (earlier : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      toB.Contains step → (getCurrentEpoch u.state).toNat < (getCurrentEpoch b).toNat)
    -- The balance events of `fromFin`, for steps starting by epoch `high + 1`, are `eventsF`.
    {eventsF : List (BalanceEvent preset)} (replayedF : fromFin.balanceEvents high = .ok eventsF)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of the counted state is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- The balance events of `pre`, for steps starting by epoch `highC + 1`, are `eventsP`.
    {eventsP : List (BalanceEvent preset)} (replayedP : pre.balanceEvents highC = .ok eventsP) :
    -- The stake at C of the previous-only keys is at most the sum of three sums over them.
    previousOnlyCost pulled counted V ≤ ((∑ v ∈ (previousOnlyKeys counted V) with
        -- The first sum is over the keys with no charge on C's run, whose exits predate the split.
        ¬ ∃ c ∈ tailC.departureCharges, c.index = v.toNat,
        -- Each adds R's exit read: its balance at R from Electra, and at least its cap before.
        (exitingBalance pulled v +
          -- Each also adds its rise.
          (pinTerms config pulled anc fin).rise v.toNat)) +
      -- A key with a departure charge on C's run is at its charge plus its rise after that.
      (∑ v ∈ (previousOnlyKeys counted V) with ∃ c ∈ tailC.departureCharges, c.index = v.toNat,
        (Internal.exitQ tailC v.toNat + Internal.riseQ tailC highC v.toNat)) +
      -- Both kinds of key add C's proposer credits and sync seats, in a sum over all those keys.
      (∑ v ∈ (previousOnlyKeys counted V),
        -- Each key adds its proposer and whistleblower credits on `pre`, which a charge may miss.
        ((Internal.propN pre highC v.toNat + Internal.whistC pre highC v.toNat +
          -- It adds its sync credits on `pre`.
          Internal.syncCr eventsP v.toNat +
          -- It adds its proposer and consolidation credits on C's run.
          Internal.propC tailC highC v.toNat +
          -- It adds the terms of its rise that the third window adds.
          Internal.keyExtra (pinTerms config pulled anc fin) (fromFin.append tail) tailC highC
            eventsC events eventsF v.toNat (Internal.propC tailC highC v.toNat)) +
        -- It adds its whistleblower credits on C's run.
        Internal.whistC tailC highC v.toNat +
        -- It adds its sync credits and debits on R's run and on C's run.
        (Internal.syncF events v.toNat + Internal.syncF eventsC v.toNat) +
        -- It adds its drop if R's branch slashes it, and the rounding slack of its C-side credits.
        Internal.slashR (pinTerms config pulled anc fin) v.toNat + Internal.bandC tailC highC
          v.toNat +
        -- It adds the rounding slack of its R-branch sync debits and of its due consolidations.
        Internal.bandR (eventsF ++ events) v.toNat + Internal.bandX fin highC v.toNat)) : ℕ) := by
  -- From Electra deposits are postponed, and before Electra the cap covers a deposit.
  set T : ValidatorIndex → ℕ := fun v => (Internal.propN pre highC v.toNat + Internal.whistC pre
    highC v.toNat +
          Internal.syncCr eventsP v.toNat + Internal.propC tailC highC v.toNat +
          Internal.keyExtra (pinTerms config pulled anc fin) (fromFin.append tail) tailC highC
            eventsC events eventsF v.toNat (Internal.propC tailC highC v.toNat)) +
        Internal.whistC tailC highC v.toNat +
        (Internal.syncF events v.toNat + Internal.syncF eventsC v.toNat) +
        Internal.slashR (pinTerms config pulled anc fin) v.toNat + Internal.bandC tailC highC
          v.toNat +
        Internal.bandR (eventsF ++ events) v.toNat + Internal.bandX fin highC v.toNat with hT
  -- a charged key: its charge, the start of its epoch, and its exact rise after the charge
  have charged : ∀ v ∈ previousOnlyKeys counted V,
      (∃ c ∈ tailC.departureCharges, c.index = v.toNat) →
      countedBalance counted v ≤
        Internal.exitQ tailC v.toNat + Internal.riseQ tailC highC v.toNat + T v := by
    intro v member ch
    obtain ⟨a, c, front, step, post, site, hcharge, -, -, hexit⟩ :=
      previousOnlyKeys_charge_site h tailC member ch
    subst site
    have eCeq : countedBalance counted v = effectiveAt (⟨fork, counted⟩ : ForkedBeaconState preset)
      v.toNat :=
      rfl
    by_cases e : .pectra ≤ fork
    swap
    · -- before Electra the charge costs the cap, which bounds the key's effective balance
      obtain ⟨shared⟩ := h.toFin
      have capped := Internal.effectiveAt_le_cap_pre
        (shared.append (fromFin.append ((front.snoc step).append post))) h.genesis h.caps e v.toNat
      simp only [e, ↓reduceIte] at hexit
      omega
    simp only [e, ↓reduceIte] at hexit
    by_cases started : (getCurrentEpoch split).toNat < (getCurrentEpoch a.state).toNat
    swap
    · exact previousOnlyKeys_charged_split_epoch h e tail fromFin toB pre sameEpoch earlier _
        highC
          endEpochC
        replayedC replayedP member front step post rfl hcharge started hexit
    have bound := charge_effective_bound h e (y := ⟨fork, counted⟩) rfl _ highC endEpochC
        replayedC
      front step post rfl hcharge started (previousOnlyKeys_charged_held h member front step post
          hcharge)
    have rise := Internal.riseQ_eq_of_seen _ _ _ ((Internal.riseScan_fst v.toNat highC _).mpr ch)
    have sync := Internal.syncF_eq eventsC v.toNat
    unfold Internal.syncCr at bound
    have slack : Internal.propC ((front.snoc step).append post) highC v.toNat +
        Internal.whistC ((front.snoc step).append post) highC v.toNat + Internal.syncF eventsC
          v.toNat ≤ T v := by
      simp only [hT]
      omega
    omega
  have eq : previousOnlyCost pulled counted V =
      ∑ v ∈ previousOnlyKeys counted V, (countedBalance counted v : ℤ) := by
    unfold previousOnlyCost
    rw [← Finset.sum_filter]
    congr 1
    ext v
    simp only [previousOnlyKeys]
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [costKeys, countedActiveVoters, pulledActiveVoters, countedQuorum, Finset.mem_union]
    tauto
  rw [eq, ← Nat.cast_sum]
  refine Nat.cast_le.mpr ?_
  show _ ≤ _ + _ + ∑ v ∈ previousOnlyKeys counted V, T v
  have splitE := Finset.sum_filter_add_sum_filter_not (previousOnlyKeys counted V)
    (fun v => ∃ c ∈ tailC.departureCharges, c.index = v.toNat) (countedBalance counted)
  have splitT := Finset.sum_filter_add_sum_filter_not (previousOnlyKeys counted V)
    (fun v => ∃ c ∈ tailC.departureCharges, c.index = v.toNat) T
  have onCharged :
      ∑ v ∈ (previousOnlyKeys counted V) with ∃ c ∈ tailC.departureCharges, c.index = v.toNat,
        countedBalance counted v ≤
      ∑ v ∈ (previousOnlyKeys counted V) with ∃ c ∈ tailC.departureCharges, c.index = v.toNat,
        (Internal.exitQ tailC v.toNat + Internal.riseQ tailC highC v.toNat) +
      ∑ v ∈ (previousOnlyKeys counted V) with ∃ c ∈ tailC.departureCharges, c.index = v.toNat,
        T v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v hv => charged v (Finset.mem_filter.mp hv).1
      (Finset.mem_filter.mp hv).2
  have onUncharged :
      ∑ v ∈ (previousOnlyKeys counted V) with ¬ ∃ c ∈ tailC.departureCharges, c.index = v.toNat,
        countedBalance counted v ≤
      ∑ v ∈ (previousOnlyKeys counted V) with ¬ ∃ c ∈ tailC.departureCharges, c.index = v.toNat,
        (exitingBalance pulled v + (pinTerms config pulled anc fin).rise v.toNat) +
      ∑ v ∈ (previousOnlyKeys counted V) with ¬ ∃ c ∈ tailC.departureCharges, c.index = v.toNat,
        T v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    obtain ⟨member, none⟩ := Finset.mem_filter.mp hv
    have key := previousOnlyKeys_uncharged_key h tail high endEpoch replayed fromFin
        replayedF tailC
        highC
      endEpochC replayedC member none
    simp only [hT]
    omega
  omega

/-- The cap takes over exactly when the weighted gain bound exceeds it. -/
private theorem gainHigh_eq_true_iff : (pinTerms config pulled anc fin).gainHigh = true ↔
    ¬ 11 * (pinTerms config pulled anc fin).depth *
      ((pinTerms config pulled anc fin).gainRateMax + 1) ≤
        preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat := by
  change (!decide (11 * (pinTerms config pulled anc fin).depth *
    ((pinTerms config pulled anc fin).gainRateMax + 1) ≤
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat)) = true ↔ _
  simp

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- A joined key beyond R's registry rises by its credits and their gains, when the rate is low. -/
private theorem beyond_key
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- R's run goes from the split to the pulled state, with the replay horizon `high`.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩) (high : ℕ)
    -- The epoch of the pulled state is at most `high + 1`.
    (endEpoch : (getCurrentEpoch pulled).toNat ≤ high + 1)
    -- A list of events.
    {events : List (BalanceEvent preset)}
    -- The run `fromFin` goes from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- The balance events of that run, for steps starting by epoch `high + 1`, are `eventsF`.
    {eventsF : List (BalanceEvent preset)} (replayedF : fromFin.balanceEvents high = .ok eventsF)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of the counted state is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- Eleven times the depth times one more than the largest gain rate is at most the Electra cap.
    (low : 11 * (pinTerms config pulled anc fin).depth *
      ((pinTerms config pulled anc fin).gainRateMax + 1) ≤
        preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat)
    -- The key `v` is a joined key: active and counted at C but not active at R.
    {v : ValidatorIndex} (member : v ∈ joinedKeys pulled counted)
    -- The key `v` is beyond R's registry.
    (created : pulled.validators.data.size ≤ v.toNat) :
    -- The balance of `v` at C is at most the sum of the terms below.
    balanceAt counted v.toNat ≤
      -- The first term is its proposer, deposit and consolidation credits on C's run.
      (((Internal.credC tailC highC v.toNat +
          -- Add the extra terms of its rise: sync debits, flow gain, unit and induced leak.
          Internal.keyExtra (pinTerms config pulled anc fin) (fromFin.append tail) tailC highC
            eventsC events eventsF v.toNat) +
          -- Add its whistleblower credits on C's run.
          Internal.whistC tailC highC v.toNat) +
        -- Add its sync credits and debits over `events` and over C's run.
        (Internal.syncF events v.toNat + Internal.syncF eventsC v.toNat) +
        -- Add its drop if R's branch slashes it after the finalized epoch.
        (Internal.slashR (pinTerms config pulled anc fin) v.toNat +
          -- Add its rounding slack for a credit on C's run.
          Internal.bandC tailC highC v.toNat +
          -- Add its rounding slack for a sync debit over the events of `fromFin` and `events`.
          Internal.bandR (eventsF ++ events) v.toNat)) +
      -- Add an upward band for each due consolidation entry of the finalized state to `v`.
      Internal.bandX fin highC v.toNat := by
  -- The key is not in R's registry, so its flow gain is charged when the largest rate is low.
  classical
  obtain ⟨toPulled⟩ := h.toPulled
  have grows : split.validators.data.size ≤ pulled.validators.data.size :=
    registryGrows_of_chainSteps toPulled.chainSteps
  have activated :=
    Internal.activated_of_activeVoters h.countedIndexable (Finset.mem_filter.mp member).1
  have absent := Nat.le_trans grows created
  -- the key is beyond R's registry, so its flow gain is charged while the rate is low
  have notPosition : v.toNat ∉ (pinTerms config pulled anc fin).positions := by
    show v.toNat ∉ Finset.range pulled.validators.data.size
    rw [Finset.mem_range]
    omega
  -- The low rate bounds how much the credits can compound.
  have lowGain : (pinTerms config pulled anc fin).gainHigh = false :=
    Bool.eq_false_iff.mpr fun high => gainHigh_eq_true_iff.mp high low
  exact Internal.created_key_ceiling h tail fromFin tailC highC endEpochC replayedC
      activated absent
    (Internal.key_of_lowGain h lowGain) (Or.inr ⟨notPosition, lowGain⟩)
    (Internal.created_band h fromFin high endEpoch replayedF tailC highC endEpochC replayedC
        activated
      absent)

/-- The units of all created slashed keys hold the units of the active ones. -/
theorem budget_csUnits
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- Two lists of events.
    {events eventsF : List (BalanceEvent preset)}
    -- The run `fromFin` goes from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of the counted state is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC) :
    -- At a high gain rate the left side is 0.
    (if (pinTerms config pulled anc fin).gainHigh = true then 0 else
      -- At a low gain rate it is one gain unit per created slashed key active at C, for its stake.
      ((createdSlashed counted split).filter fun v =>
        isActiveAt counted (getCurrentEpoch counted) v.toNat = true).card *
          (pinTerms config pulled anc fin).unitGain) ≤
      -- The left side is at most the sum of the units of all created slashed keys.
      ∑ v ∈ createdSlashed counted split,
        Internal.unitK (pinTerms config pulled anc fin) tailC highC eventsC events eventsF v.toNat
          := by
  -- The reserve already counts a rounding unit for the deposit that creates the key.
  split_ifs
  · exact Nat.zero_le _
  obtain ⟨_, replayedF⟩ := fromFin.balanceEvents_ok_any_fork (getCurrentEpoch pulled).toNat
  rw [Internal.sum_unitK _ tailC highC eventsC events eventsF _ fun v => Internal.credC tailC highC
      v.toNat,
    Nat.mul_comm]
  refine Nat.mul_le_mul_left _ (Finset.card_le_card fun v member => ?_)
  obtain ⟨inCS, active⟩ := Finset.mem_filter.mp member
  refine Finset.mem_filter.mpr ⟨inCS, ?_⟩
  obtain ⟨-, absent, -⟩ := Finset.mem_filter.mp inCS
  obtain ⟨w, found, live⟩ := isActiveAt_eq_true_iff.mp active
  -- The key comes from a deposit of C's run, so its flows are positive and its unit is one.
  have deposit := Internal.created_deposit h fromFin replayedF tailC highC endEpochC
      replayedC
    ⟨w, found, Consensus.Internal.assigned_of_active live, activationLe_of_active live⟩ absent
  -- A block deposit before Electra is a top-up, which the cut keeps positive.
  have capPos := Internal.maxEffectiveBalance_pos h
  have cSplit := Internal.credC_split tailC highC v.toNat
  have nSplit := Internal.credN_split tailC highC v.toNat
  have topUp : Internal.topUpC tailC highC v.toNat =
      min (Internal.topUpScan tailC highC v.toNat) preset.MAX_EFFECTIVE_BALANCE.toNat := rfl
  unfold Internal.flowCredit
  omega

/-- Joined keys beyond R's registry and the active created slashed keys fit the deposit recipients.

Each is created after the split and activated by C, so a deposit of C's run credits it.

The two sets are apart, since joined keys are unslashed at C and created slashed keys slashed.

C's run spans at most `depthFin` epochs, from the finalized state's to the epoch after R's.

Its deposits credit at most the deposit recipients of each. -/
private theorem created_slots_le (h : Setting config checks g split fin pulled anc counted V) :
    ((joinedKeys pulled counted).filter fun v => pulled.validators.data.size ≤ v.toNat).card +
      ((createdSlashed counted split).filter fun v =>
        isActiveAt counted (getCurrentEpoch counted) v.toNat = true).card ≤
      (pinTerms config pulled anc fin).depthFin *
        (pinTerms config pulled anc fin).depositRecipients := by
  classical
  obtain ⟨fromFin⟩ := h.fromFin
  obtain ⟨toPulled⟩ := h.toPulled
  obtain ⟨tailC⟩ := h.toCounted
  have grows : split.validators.data.size ≤ pulled.validators.data.size :=
    registryGrows_of_chainSteps toPulled.chainSteps
  obtain ⟨eventsF, replayedF⟩ := fromFin.balanceEvents_ok_any_fork (getCurrentEpoch pulled).toNat
  obtain ⟨eventsC, replayedC⟩ := tailC.balanceEvents_ok_any_fork (getCurrentEpoch counted).toNat
  have deposit : ∀ v : ValidatorIndex, (∃ w, counted.validators.data[v.toNat]? = some w ∧
      w.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ w.activationEpoch ≤ getCurrentEpoch counted) →
      split.validators.data.size ≤ v.toNat →
        0 < (Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) v.toNat
          (getCurrentEpoch counted).toNat tailC) +
            Internal.topUpScan tailC (getCurrentEpoch counted).toNat v.toNat :=
    fun v activated absent => Internal.created_deposit h fromFin replayedF tailC
      (getCurrentEpoch counted).toNat (Nat.le_succ _) replayedC activated absent
  have apart := (createdSlashed_disjoint h).1
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun v inK6 inCS =>
    Finset.disjoint_left.mp apart (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mp inK6).1)) (Finset.mem_filter.mp inCS).1)]
  have image : ((((joinedKeys pulled counted).filter fun v => pulled.validators.data.size ≤
    v.toNat) ∪
      ((createdSlashed counted split).filter fun v =>
        isActiveAt counted (getCurrentEpoch counted) v.toNat = true)).image
          fun v : ValidatorIndex => v.toNat).card = (((joinedKeys pulled counted).filter fun v =>
            pulled.validators.data.size ≤ v.toNat) ∪ ((createdSlashed counted split).filter fun v =>
              isActiveAt counted (getCurrentEpoch counted) v.toNat = true)).card :=
    Finset.card_image_of_injOn fun a _ b _ same => UInt64.toNat_inj.mp same
  rw [← image]
  refine Internal.deposit_scan_card_le h tailC (getCurrentEpoch counted).toNat _ fun i hi => ?_
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
  rcases Finset.mem_union.mp hv with inK6 | inCS
  · obtain ⟨member, beyond⟩ := Finset.mem_filter.mp inK6
    exact deposit v
      (Internal.activated_of_activeVoters h.countedIndexable (Finset.mem_filter.mp member).1)
      (Nat.le_trans grows beyond)
  · obtain ⟨member, active⟩ := Finset.mem_filter.mp inCS
    obtain ⟨w, found, isActive⟩ := isActiveAt_eq_true_iff.mp active
    exact deposit v
      ⟨w, found, Consensus.Internal.assigned_of_active isActive, activationLe_of_active isActive⟩
      (Finset.mem_filter.mp member).2.1

/-- The created slashed keys active at C fit the deposit recipients that the keys beyond R leave.

At a high gain rate each deposit recipient is charged at the largest cap of the fork.

The joined keys outside R's registry share that budget without counting any recipient twice.

Each key created after R's registry came through a deposit of the window. -/
theorem budget_capSlots (h : Setting config checks g split fin pulled anc counted V) :
    Internal.capUse config pulled anc fin counted +
      (if (pinTerms config pulled anc fin).gainHigh = true then
        ((createdSlashed counted split).filter fun v =>
          isActiveAt counted (getCurrentEpoch counted) v.toNat = true).card *
            drawCap preset fork else 0) ≤
      (pinTerms config pulled anc fin).creditCap := by
  classical
  by_cases high : (pinTerms config pulled anc fin).gainHigh = true
  · -- The cap budget is the deposit recipients of the window at the largest cap, at every fork.
    have cap : (pinTerms config pulled anc fin).creditCap =
        (pinTerms config pulled anc fin).depthFin *
          (pinTerms config pulled anc fin).depositRecipients * drawCap preset fork := by
      have low := gainHigh_eq_true_iff.mp high
      show (if 11 * (pinTerms config pulled anc fin).depth *
          ((pinTerms config pulled anc fin).gainRateMax + 1) ≤
            preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat then 0 else
              if .pectra ≤ fork then (pinTerms config pulled anc fin).depthFin *
                preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
                  preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat
              else (pinTerms config pulled anc fin).depthFin * preset.SLOTS_PER_EPOCH.toNat *
                preset.MAX_DEPOSITS.toNat * preset.MAX_EFFECTIVE_BALANCE.toNat) = _
      rw [ite_eq_right_of_eq_false _ _ (eq_false low), Internal.depositRecipients_eq]
      unfold drawCap
      by_cases electra : .pectra ≤ fork
      · simp only [electra, ↓reduceIte]
      · simp only [electra, ↓reduceIte]
        ring
    unfold Internal.capUse
    rw [ite_eq_left high, ite_eq_left high, cap, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (created_slots_le h)
  · unfold Internal.capUse
    rw [ite_eq_right high, ite_eq_right high]
    exact Nat.zero_le _

/-- A key beyond the split's registry that C slashes has a positive deposit credit on C's run. -/
private theorem whist_created
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The run `fromFin` goes from the finalized state to the split, with an epoch bound `high`.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩) (high : ℕ)
    -- The epoch of the pulled state is at most `high + 1`.
    (endEpoch : (getCurrentEpoch pulled).toNat ≤ high + 1)
    -- The balance events of `fromFin`, for steps starting by epoch `high + 1`, are `eventsF`.
    {eventsF : List (BalanceEvent preset)} (replayedF : fromFin.balanceEvents high = .ok eventsF)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of the counted state is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC) :
    -- Take a key `i` unslashed at the split, slashed at C, and beyond the split's registry.
    ∀ i ∈ (Internal.slashedOnC split counted).filter (fun i => ¬ i < split.validators.data.size),
      -- Its deposit credits in the slot steps of C's run, plus its block top-ups, are positive.
      0 < (Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) i highC tailC) +
        Internal.topUpScan tailC highC i := by
  -- Its exit is assigned on C's run, so the run holds its departure charge.
  classical
  intro i member
  obtain ⟨toFin⟩ := h.toFin
  obtain ⟨inSlashed, outside⟩ := Finset.mem_filter.mp member
  simp only [Internal.slashedOnC, Finset.mem_filter, Finset.mem_range] at inSlashed
  obtain ⟨insideC, -, flagC⟩ := inSlashed
  have foundC : counted.validators.data[i]? = some counted.validators.data[i] :=
    Array.getElem?_eq_some_iff.mpr ⟨insideC, rfl⟩
  have slashedW : counted.validators.data[i].slashed = true := by simpa [foundC] using flagC
  have exitAssigned := run_slashed_exit_assigned ((toFin.append fromFin).append tailC) h.genesis
    h.caps (Internal.Setting.delay h) i _ foundC slashedW
  have unset : ∀ v, (⟨fork, split⟩ : ForkedBeaconState preset).state.validators.data[i]? =
      some v → v.exitEpoch = FAR_FUTURE_EPOCH := fun v found => by
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt outside)] at found
    cases found
  obtain ⟨c, cMember, cIndex, -⟩ := Internal.Run.charge_of_exit tailC
      h.beforePq i unset _
    foundC exitAssigned
  -- The charge's step activates the key, and the activation is at most C's epoch.
  obtain ⟨a, b, pre, step, post, -, vv, ww, found, foundB, -, set, activated, -, -⟩ :=
    Internal.charge_activated (x := ⟨fork, split⟩) h.altair tailC
      (.inl (h.beforePq)) c (tailC.departure_charge_site c cMember)
  rw [cIndex] at found foundB
  obtain ⟨wc, foundWc, lifeB⟩ :=
    (post.registryLifecycle (.inl (h.beforePq))).validators i ww foundB
  have sameWc : wc = counted.validators.data[i] :=
    Option.some.inj (foundWc.symm.trans foundC)
  have finite : (getCurrentEpoch a.state).toNat < FAR_FUTURE_EPOCH.toNat := by
    have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    have two := h.twoSlots
    have slotLt := a.state.slot.toNat_lt
    rw [getCurrentEpoch_toNat, farNat]
    calc a.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ a.state.slot.toNat / 2 :=
          Nat.div_le_div_left two (by norm_num)
      _ < 2 ^ 64 - 1 := by omega
  have notFar : vv.activationEpoch ≠ FAR_FUTURE_EPOCH := fun same =>
    absurd (UInt64.le_iff_toNat_le.mp (same ▸ activated)) (Nat.not_le.mpr finite)
  obtain ⟨u, foundU, keptStep⟩ := (RegistryLifecycle.chainStep step.chainStep
    (.inl (Nat.lt_of_le_of_lt (fork_le_of_chainSteps post.chainSteps)
      (h.beforePq)))).validators i vv found
  have sameU : u = ww := Option.some.inj (foundU.symm.trans foundB)
  have actEq : counted.validators.data[i].activationEpoch = vv.activationEpoch := by
    rw [← sameWc, lifeB.activationEpoch (by rw [← sameU, keptStep.activationEpoch notFar]; exact
      notFar), ← sameU, keptStep.activationEpoch notFar]
  have epochLe : (getCurrentEpoch a.state).toNat ≤ (getCurrentEpoch counted).toNat :=
    Nat.le_trans (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps
      (Relation.ReflTransGen.single step.chainStep)))
      (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps post.chainSteps))
  have within := h.countedIndexable
  have same : (UInt64.ofNat i).toNat = i :=
    UInt64.toNat_ofNat_of_lt' (insideC.trans_le within)
  have replayedF' := Internal.replay_at_pulled pulled fromFin high endEpoch (Internal.Setting.called
      h)
    replayedF
  have actLe : counted.validators.data[i].activationEpoch ≤ getCurrentEpoch counted := by
    rw [actEq]
    exact UInt64.le_iff_toNat_le.mpr (Nat.le_trans (UInt64.le_iff_toNat_le.mp activated) epochLe)
  -- A created key active at C has a deposit on C's branch, which can be a block one before Electra.
  have := Internal.created_deposit h fromFin replayedF' tailC highC endEpochC replayedC
    (v := UInt64.ofNat i)
    ⟨counted.validators.data[i], by rw [same]; exact foundC, by rw [actEq]; exact notFar, actLe⟩
    (by rw [same]; exact Nat.le_of_not_lt outside)
  rwa [same] at this

/-- The seat bands of the registry keys that C slashes fit the seat term of the base. -/
private theorem whist_seat
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The run `fromFin` goes from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- R's run goes from the split to the pulled state, with the replay horizon `high`.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩) (high : ℕ)
    -- The balance events of R's run, for steps starting by epoch `high + 1`, are `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- The balance events of `fromFin`, for steps starting by epoch `high + 1`, are `eventsF`.
    {eventsF : List (BalanceEvent preset)} (replayedF : fromFin.balanceEvents high = .ok eventsF)
    -- A set `T` of keys.
    (T : Finset ℕ) :
    -- Over `T`, each key adds its rounding slack for a sync debit on `fromFin` or R's run.
    ∑ i ∈ T, (Internal.bandR (eventsF ++ events) i +
      -- A key whose exit epoch at R is at most the epoch of `fin` may add more.
      if (pinTerms config pulled anc fin).exitBeforeFin i = true then
        -- It adds an upward band if it has a sync credit on `fromFin`.
        (if 0 < Internal.syncCr eventsF i then preset.upwardBand else 0) else 0) ≤
      -- The bound is twice a product: first the epochs from `fin` to R's next in periods, plus 2.
      2 * (((pinTerms config pulled anc fin).depthFin /
          max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat + 2) *
        -- Each period has a committee of seats.
        preset.SYNC_COMMITTEE_SIZE.toNat *
          -- Each seat counts one increment plus the downward band.
          (preset.EFFECTIVE_BALANCE_INCREMENT.toNat + preset.downwardBand)) := by
  -- A key with a band holds a seat on the run from the finalized state to R.
  classical
  obtain ⟨toFin⟩ := h.toFin
  have finSplit : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch split).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps fromFin.chainSteps)
  have called := UInt64.le_iff_toNat_le.mp (Internal.Setting.called h)
  generalize hP : max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat = P
  have periods : (getCurrentEpoch pulled).toNat / P =
      (getCurrentEpoch fin).toNat / P +
        ((getCurrentEpoch pulled).toNat / P - (getCurrentEpoch fin).toNat / P) := by
    have := Nat.div_le_div_right (c := P) (Nat.le_trans finSplit called)
    omega
  have replayedR : (fromFin.append tail).balanceEvents high = .ok (eventsF ++ events) :=
    DirectSafety.Apriori.Internal.balanceEvents_append fromFin tail high replayedF replayed
  obtain ⟨Ls, B, S, D, -, cardS, -, hBS, -, -, hProposer, hDebit, -⟩ :=
    Internal.credited_pieces_seated h.genesis h.parameters.lookahead (y := ⟨fork, pulled⟩)
      (h.beforePq) (Internal.Setting.delay h) high
      ((getCurrentEpoch pulled).toNat /
          max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat -
        (getCurrentEpoch fin).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat)
      toFin (fromFin.append tail) h.altair
      (by rw [hP]; exact periods)
  rw [hP] at cardS
  -- the keys with a band hold a seat of the run
  obtain ⟨term, hterm⟩ : ∃ term : ℕ → ℕ, ∀ i, term i = Internal.bandR (eventsF ++ events) i +
      if (pinTerms config pulled anc fin).exitBeforeFin i = true then
        (if 0 < Internal.syncCr eventsF i then preset.upwardBand else 0) else 0 := ⟨_, fun _ => rfl⟩
  have seated : ∀ i, term i ≠ 0 → i ∈ S := by
    intro i nonzero
    rw [hterm] at nonzero
    by_cases debit : 0 < ((eventsF ++ events).map (Internal.syncDebit i)).sum
    · exact (hDebit _ replayedR i debit).1
    · simp only [Internal.bandR_eq, debit, ↓reduceIte, Nat.zero_add] at nonzero
      by_cases exited : (pinTerms config pulled anc fin).exitBeforeFin i = true
      · simp only [exited, ↓reduceIte] at nonzero
        have credit : 0 < Internal.syncCr eventsF i := by
          by_contra none
          simp [none] at nonzero
        -- Its shared credit is gross on that run, and an exited key proposes nothing on it.
        have gross := Internal.syncCr_gross_shared fromFin tail high replayedF i credit
        rcases hBS i gross with proposer | seat
        · exfalso
          obtain ⟨u, run, p, uEarly, found, same⟩ := hProposer i proposer
          obtain ⟨w, foundW, exit⟩ : ∃ w, pulled.validators.data[i]? = some w ∧
              w.exitEpoch.toNat ≤ (getCurrentEpoch fin).toNat := by
            have flag : ((pulled.validators.data[i]?).any fun v =>
                decide (v.exitEpoch.toNat ≤ (getCurrentEpoch fin).toNat)) = true := exited
            cases found : pulled.validators.data[i]? with
            | none => simp [found] at flag
            | some w =>
              rw [found] at flag
              exact ⟨w, rfl, of_decide_eq_true (by simpa using flag)⟩
          exact Internal.exited_not_proposer h foundW exit u run p
            uEarly found same
        · exact seat
      · simp only [exited] at nonzero
        exact absurd rfl nonzero
  have perKey : ∀ i, term i ≤ 2 * (preset.EFFECTIVE_BALANCE_INCREMENT.toNat +
      preset.downwardBand) := by
    intro i
    have up := h.facts.upward
    rw [hterm, Internal.bandR_eq]
    split_ifs <;> omega
  have cover : ∑ i ∈ T, term i ≤
      (T.filter fun i => term i ≠ 0).card * (2 * (preset.EFFECTIVE_BALANCE_INCREMENT.toNat +
        preset.downwardBand)) := by
    rw [← Finset.sum_filter_ne_zero]
    exact (Finset.sum_le_card_nsmul _ _ _ fun i _ => perKey i).trans (by rw [smul_eq_mul])
  have count : (T.filter fun i => term i ≠ 0).card ≤ preset.SYNC_COMMITTEE_SIZE.toNat *
      ((pinTerms config pulled anc fin).depthFin / P + 2) := by
    refine (Finset.card_le_card fun i member => seated i (Finset.mem_filter.mp member).2).trans
      (cardS.trans (Nat.mul_le_mul_left _ ?_))
    have := Nat.add_div_le_div_add_div_add_one
      ((getCurrentEpoch pulled).toNat - (getCurrentEpoch fin).toNat) (getCurrentEpoch fin).toNat P
    have back : (getCurrentEpoch pulled).toNat - (getCurrentEpoch fin).toNat +
        (getCurrentEpoch fin).toNat = (getCurrentEpoch pulled).toNat := by omega
    rw [back] at this
    have wide := Nat.div_le_div_right (c := P)
      (show (getCurrentEpoch pulled).toNat - (getCurrentEpoch fin).toNat ≤
        (pinTerms config pulled anc fin).depthFin from by
          show _ ≤ (getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat
          omega)
    omega
  rw [show ∑ i ∈ T, (Internal.bandR (eventsF ++ events) i +
      if (pinTerms config pulled anc fin).exitBeforeFin i = true then
        (if 0 < Internal.syncCr eventsF i then preset.upwardBand else 0) else 0) = ∑ i ∈ T, term i
          from
    Finset.sum_congr rfl fun i _ => (hterm i).symm]
  calc ∑ i ∈ T, term i ≤ _ := cover
    _ ≤ 2 * (((pinTerms config pulled anc fin).depthFin / P + 2) *
        preset.SYNC_COMMITTEE_SIZE.toNat *
          (preset.EFFECTIVE_BALANCE_INCREMENT.toNat + preset.downwardBand)) := by
      have := Nat.mul_le_mul_right (2 * (preset.EFFECTIVE_BALANCE_INCREMENT.toNat +
        preset.downwardBand)) count
      calc _ ≤ _ := this
        _ = _ := by ring

/-- The reward budget covers the rounding units and induced leak of keys that C newly slashes. -/
private theorem whist_units
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The run `fromFin` goes from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- R's run goes from the split to the pulled state, with the replay horizon `high`.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩) (high : ℕ)
    -- The epoch of the pulled state is at most `high + 1`.
    (endEpoch : (getCurrentEpoch pulled).toNat ≤ high + 1)
    -- The balance events of R's run, for steps starting by epoch `high + 1`, are `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- The balance events of `fromFin`, for steps starting by epoch `high + 1`, are `eventsF`.
    {eventsF : List (BalanceEvent preset)} (replayedF : fromFin.balanceEvents high = .ok eventsF)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of the counted state is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- A set `T` of keys.
    (T : Finset ℕ)
    -- Each key of `T` is in the split's registry, unslashed at the split and slashed at C.
    (sub : T ⊆ (Internal.slashedOnC split counted).filter
      (fun i => i < split.validators.data.size)) :
    -- Over `T`, each key counts once: it adds its gain unit if its flow credit is positive.
    ∑ i ∈ T, (Internal.unitK (pinTerms config pulled anc fin) tailC highC eventsC events eventsF i +
      -- It adds the leak that its sync debits on `fromFin` and R's run induce.
      Internal.inducedR (pinTerms config pulled anc fin) (fromFin.append tail) i +
      -- A key that R slashes adds one gain unit per slashing increment.
      (if 0 < Internal.slashW (pinTerms config pulled anc fin) i then
        (pinTerms config pulled anc fin).slashUnits * (pinTerms config pulled anc fin).unitGain
          else 0)) ≤
      -- The bound is the credit units plus the sync leak.
      (pinTerms config pulled anc fin).creditUnits + (pinTerms config pulled anc fin).syncLeak +
        -- Add one gain unit per counted consolidation of the finalized state.
        (pinTerms config pulled anc fin).unitGain *
          ((pinTerms config pulled anc fin).consolidationsXCount +
            -- Add two gain units per slashing increment of the keys that R slashes.
            2 * (pinTerms config pulled anc fin).slashedR) +
        -- Add the leak of one increment per slashing increment of the keys that R slashes.
        (pinTerms config pulled anc fin).slashedR *
          (pinTerms config pulled anc fin).slashLeak := by
  classical
  obtain ⟨toPulled⟩ := h.toPulled
  have units :=
      (Internal.budget_units h tail high replayed fromFin replayedF tailC highC endEpochC
    replayedC).2
  have leak := (Internal.budget_syncLeak h tail high endEpoch replayed fromFin replayedF).2
  have grows : split.validators.data.size ≤ pulled.validators.data.size :=
    registryGrows_of_chainSteps toPulled.chainSteps
  have within := h.pulledIndexable
  have insideT : ∀ i ∈ T, i < split.validators.data.size := fun i member =>
    (Finset.mem_filter.mp (sub member)).2
  have small : ∀ i ∈ T, i < 2 ^ 64 := fun i member =>
    ((insideT i member).trans_le grows).trans_le within
  have inSC : T.image UInt64.ofNat ⊆ newlySlashed pulled counted split := by
    intro v member
    obtain ⟨i, mem, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨slashedOn, inside⟩ := Finset.mem_filter.mp (sub mem)
    simp only [Internal.slashedOnC, Finset.mem_filter, Finset.mem_range] at slashedOn
    obtain ⟨insideC, cleanSplit, slashedC⟩ := slashedOn
    simp only [newlySlashed, Finset.mem_filter, Finset.mem_image, Finset.mem_range,
      UInt64.toNat_ofNat_of_lt' (small i mem)]
    refine ⟨⟨i, Nat.lt_of_lt_of_le inside grows, rfl⟩, ?_, ?_⟩
    · have found : counted.validators.data[i]? = some counted.validators.data[i] :=
        Array.getElem?_eq_some_iff.mpr ⟨insideC, rfl⟩
      rw [found] at slashedC
      simp only [slashedFlagAt, found]
      simpa using slashedC
    · have found : split.validators.data[i]? = some split.validators.data[i] :=
        Array.getElem?_eq_some_iff.mpr ⟨inside, rfl⟩
      rw [found] at cleanSplit
      simp only [slashedFlagAt, found]
      simpa using cleanSplit
  have conv := Internal.sum_image_ofNat T small
  have sumSC : ∀ f : ℕ → ℕ, ∑ i ∈ T, f i ≤ ∑ v ∈ newlySlashed pulled counted split, f v.toNat := fun
    f => by
    rw [← conv f]
    exact Finset.sum_le_sum_of_subset inSC
  -- the units of the increments that R's slashing of each key drops
  have second : ∑ i ∈ T, (if 0 < Internal.slashW (pinTerms config pulled anc fin) i then
      (pinTerms config pulled anc fin).slashUnits * (pinTerms config pulled anc fin).unitGain
        else 0) ≤
      (pinTerms config pulled anc fin).unitGain * (pinTerms config pulled anc fin).slashedR := by
    rw [← conv (fun i => if 0 < Internal.slashW (pinTerms config pulled anc fin) i then
      (pinTerms config pulled anc fin).slashUnits * (pinTerms config pulled anc fin).unitGain
        else 0)]
    have pointwise : ∀ v ∈ T.image UInt64.ofNat,
        (if 0 < Internal.slashW (pinTerms config pulled anc fin) v.toNat then
          (pinTerms config pulled anc fin).slashUnits * (pinTerms config pulled anc fin).unitGain
            else 0) ≤
        if (pinTerms config pulled anc fin).slashedRB v.toNat = true then
          (pinTerms config pulled anc fin).slashUnits * (pinTerms config pulled anc fin).unitGain
            else 0 := fun v _ => by
      by_cases pos : 0 < Internal.slashW (pinTerms config pulled anc fin) v.toNat
      · have flag : (pinTerms config pulled anc fin).slashedRB v.toNat = true := by
          by_contra no
          simp [Internal.slashW, no] at pos
        simp [pos, flag]
      · simp [pos]
    refine (Finset.sum_le_sum pointwise).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    -- Each slashed key counts its slashing units in the branch's slashing count.
    obtain ⟨S, hS⟩ : ∃ S, S = (T.image UInt64.ofNat).filter
        (fun v => (pinTerms config pulled anc fin).slashedRB v.toNat = true) := ⟨_, rfl⟩
    rw [← hS]
    have charged := Internal.slashR_le config pulled anc fin S
    have each : ∑ v ∈ S, Internal.slashR (pinTerms config pulled anc fin) v.toNat =
        S.card * ((pinTerms config pulled anc fin).slashUnits *
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat) := by
      refine Finset.sum_const_nat fun v member => ?_
      rw [hS] at member
      simp [Internal.slashR, (Finset.mem_filter.mp member).2]
    rw [each] at charged
    have incPos := h.bands.1
    have units : S.card * (pinTerms config pulled anc fin).slashUnits ≤
        (pinTerms config pulled anc fin).slashedR := by
      refine Nat.le_of_mul_le_mul_left ?_ incPos
      calc preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
            (S.card * (pinTerms config pulled anc fin).slashUnits)
          = S.card * ((pinTerms config pulled anc fin).slashUnits *
            preset.EFFECTIVE_BALANCE_INCREMENT.toNat) := by ring
        _ ≤ _ := charged
    calc S.card * ((pinTerms config pulled anc fin).slashUnits *
          (pinTerms config pulled anc fin).unitGain)
        = (pinTerms config pulled anc fin).unitGain *
          (S.card * (pinTerms config pulled anc fin).slashUnits) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ units
  simp only [Finset.sum_add_distrib]
  have u := sumSC (fun i => Internal.unitK (pinTerms config pulled anc fin) tailC highC eventsC
    events
    eventsF i)
  have l := sumSC (fun i => Internal.inducedR (pinTerms config pulled anc fin) (fromFin.append tail)
    i)
  have expand : (pinTerms config pulled anc fin).unitGain *
      ((pinTerms config pulled anc fin).consolidationsXCount +
        2 * (pinTerms config pulled anc fin).slashedR) =
      (pinTerms config pulled anc fin).unitGain *
        ((pinTerms config pulled anc fin).consolidationsXCount +
          (pinTerms config pulled anc fin).slashedR) +
      (pinTerms config pulled anc fin).unitGain * (pinTerms config pulled anc fin).slashedR := by
    ring
  omega

/-- The slack of the keys and the extra terms fit twice the credit, band and unit totals. -/
private theorem whist_slack_arith (S Yp Y X0 Wc u SB SU slotsInc B F cu sl e1 e2 : ℕ)
    (hs : S ≤ 2 * ((11 * Yp + 9) / 10) + 2 * Wc + u + SB + SU) (hY : Yp + X0 ≤ Y)
    (hu : u ≤ 2 * slotsInc) (hB : slotsInc ≤ B) (hSB : SB ≤ 2 * F) (hSU : SU ≤ cu + sl + e1 + e2) :
    S + X0 ≤ 2 * ((11 * Y + 9) / 10) + 2 * (B + F + cu + sl + e1 + e2) + 2 * Wc := by
  have rise : (11 * Yp + 9) / 10 + X0 ≤ (11 * Y + 9) / 10 := by omega
  omega

/-- The reserve's whistleblower budget bounds the credits to any set of keys on C's branch. -/
private theorem flow_whist
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- R's run goes from the split to the pulled state, with the replay horizon `high`.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩) (high : ℕ)
    -- The epoch of the pulled state is at most `high + 1`.
    (endEpoch : (getCurrentEpoch pulled).toNat ≤ high + 1)
    -- The balance events of R's run, for steps starting by epoch `high + 1`, are `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- The run `fromFin` goes from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- The balance events of that run, for steps starting by epoch `high + 1`, are `eventsF`.
    {eventsF : List (BalanceEvent preset)} (replayedF : fromFin.balanceEvents high = .ok eventsF)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of the counted state is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- The horizon `high` is at most the epoch of the pulled state.
    (highLeR : high ≤ (getCurrentEpoch pulled).toNat)
    -- The horizon `highC` is at most the epoch of the pulled state.
    (highLe : highC ≤ (getCurrentEpoch pulled).toNat)
    -- The run `pre` goes from a state `b` to the split, and `eventsP` is a list of events.
    {b : BeaconState preset fork} (pre : Run config checks ⟨fork, b⟩ ⟨fork, split⟩)
    {eventsP : List (BalanceEvent preset)}
    -- A split's registry key that a step of C's run slashes fits its stake bound and its slack.
    (registry : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tailC.Contains step → ∀ i, i < split.validators.data.size →
        (split.validators.data[i]?.map (·.slashed)).getD false = false →
        (!(a.state.validators.data[i]?.map (·.slashed)).getD false &&
          (b.state.validators.data[i]?.map (·.slashed)).getD false) = true →
          effectiveAt a i ≤ Internal.whistleEnv (pinTerms config pulled anc fin) pulled anc fin i +
            Internal.whistleSlack (pinTerms config pulled anc fin) tailC (fromFin.append tail) highC
              high
              eventsC eventsF events fin i)
    -- If C's run also charges it, it fits its charge, rise, credits on `pre` and slack.
    (registryCharge : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tailC.Contains step → ∀ i, i < split.validators.data.size →
        (split.validators.data[i]?.map (·.slashed)).getD false = false →
        (!(a.state.validators.data[i]?.map (·.slashed)).getD false &&
          (b.state.validators.data[i]?.map (·.slashed)).getD false) = true →
        (tailC.departureCharges.any fun c => c.index == i) = true →
          effectiveAt a i ≤ Internal.chargeAmt tailC i + Internal.riseQ tailC highC i +
            (Internal.propN pre highC i + Internal.whistC pre highC i + Internal.syncCr eventsP i) +
            Internal.whistleSlack (pinTerms config pulled anc fin) tailC (fromFin.append tail) highC
              high
              eventsC eventsF events fin i) :
    -- Some budget `WB` gives the pin's gain on its other credits, as follows.
    ∃ WB : ℕ, (pinTerms config pulled anc fin).otherGain =
        -- Take 3 times `WB` plus the envelope at R's total per seat of each slot counted below.
        (3 * (WB + (((pinTerms config pulled anc fin).depth +
          -- The slots are those of the depth and of the epochs from `fin` to R's next.
          ((getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat)) *
            preset.SLOTS_PER_EPOCH.toNat * preset.SYNC_COMMITTEE_SIZE.toNat *
              PinTerms.syncEnvelope preset
                ((getTotalActiveBalance pulled).toOption.getD 0).toNat +
            -- Add the proposer shares of the sync rewards over the depth.
            (pinTerms config pulled anc fin).depth *
              (pinTerms config pulled anc fin).syncProposer))) /
          -- Count that in whole increments, at the base reward per increment.
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat * (pinTerms config pulled anc fin).perIncrement *
            -- Weight it by the participation flags, over the weight denominator.
            (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum / WEIGHT_DENOMINATOR.toNat ∧
      -- The whistleblower credits of any set of keys on C's run are at most `WB`.
      ∀ keys : Finset ValidatorIndex, ∑ v ∈ keys, Internal.whistC tailC highC v.toNat ≤ WB := by
  -- The base reads each key of R's registry at its bound, once more for each slashing increment.
  classical
  -- It reads each deposited or created key at the largest cap of the fork.
  have count := Internal.whist_count h tailC highC replayedC
    (whist_created h fromFin high endEpoch replayedF tailC highC endEpochC replayedC)
  set t := pinTerms config pulled anc fin with ht
  have hdf : t.depthFin = (getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat := rfl
  have inc_pos := h.bands.1
  set inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat with hinc
  set M := drawCap preset fork with hM
  set MPD := t.depositRecipients with hMPD
  set SCS := preset.SYNC_COMMITTEE_SIZE.toNat with hSCS
  set slots := preset.SLOTS_PER_EPOCH.toNat with hslots
  set P := max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat with hP
  set env := PinTerms.syncEnvelope preset
    ((getTotalActiveBalance pulled).toOption.getD 0).toNat
    with henv
  set W := (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat with hW
  -- The reserve includes both the balance at the slashing and the slack in that bound.
  set Sx := ∑ i ∈ t.positions, max (max (max (t.ebUp i) (balanceAt pulled i + t.rise i)) (t.bF i))
    (PinTerms.exitedCap anc pulled i) with hSx
  -- The deposits charged at the cap are the deposit recipients of the window at the fork's cap.
  set D0 := if .pectra ≤ fork then t.depthFin * preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat else
    t.depthFin * slots * preset.MAX_DEPOSITS.toNat * preset.MAX_EFFECTIVE_BALANCE.toNat with hD0
  have hD0e : D0 = t.depthFin * MPD * M := by
    rw [hD0, hMPD, hM, ht, Internal.depositRecipients_eq]
    unfold drawCap
    by_cases electra : .pectra ≤ fork
    · simp only [electra, ↓reduceIte]
    · simp only [electra, ↓reduceIte]
      ring
  set Y := D0 + t.consolidationsX + t.depth * t.proposerCredit +
    t.depthFin * t.syncProposer + t.depth * slots * SCS * env + t.depthFin * slots * SCS * env
    with hY
  set F := (t.depthFin / P + 2) * SCS * (inc + preset.downwardBand) with hF
  set e1 := t.unitGain * (t.consolidationsXCount + 2 * t.slashedR) with he1
  set e2 := t.slashedR * t.slashLeak with he2
  obtain ⟨L, hX⟩ : ∃ L : ℕ, t.otherGain = (3 * ((t.slashUnits + 1) * (Sx + (11 * Y + 9) / 10 +
        (t.depth * slots + (t.depth / P + 2) * SCS + t.depth * t.depositRecipients + L) * inc +
          F + t.creditUnits + t.syncLeak + e1 + e2) / (W - 2) +
      (t.depth + ((getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat)) * slots * SCS *
        env + t.depth * t.syncProposer)) / inc * t.perIncrement *
          (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum / WEIGHT_DENOMINATOR.toNat :=
    ⟨_, rfl⟩
  set slots' := t.depth * slots + (t.depth / P + 2) * SCS + t.depth * MPD with hslots'
  refine ⟨(t.slashUnits + 1) * (Sx + (11 * Y + 9) / 10 + (slots' + L) * inc + F + t.creditUnits +
    t.syncLeak + e1 + e2) / (W - 2), ?_, fun keys => ?_⟩
  · rw [hX, Nat.add_assoc _ ((t.depth + _) * _ * _ * _)]
  -- the slack of the registry keys that C slashes and no deposit credits
  set T1 := (Internal.slashedOnC split counted).filter (fun i => i < split.validators.data.size)
      with hT1
  have subT : T1.filter (fun i => ¬ 0 < Internal.depPreAt tailC highC eventsC i) ⊆
      (Internal.slashedOnC split counted).filter (fun i => i < split.validators.data.size) := by
    rw [← hT1]
    exact Finset.filter_subset _ _
  have slackT := Internal.slack_le h fromFin tail high endEpoch replayed replayedF highLeR
      tailC
      highC
    endEpochC replayedC highLe (T1.filter (fun i => ¬ 0 < Internal.depPreAt tailC highC eventsC i))
    (fun i member => by
      have inT1 := (Finset.mem_filter.mp member).1
      rw [hT1] at inT1
      exact (Finset.mem_filter.mp inT1).2)
    (fun i member => Nat.eq_zero_of_not_pos (Finset.mem_filter.mp member).2) _ _
    (whist_seat h fromFin tail high replayed replayedF _)
    (whist_units h fromFin tail high endEpoch replayed replayedF tailC highC endEpochC
        replayedC _
      subT)
  have ub : preset.upwardBand * slots' ≤ 2 * (slots' * inc) := by
    have up := h.facts.upward
    have quarter := h.facts.quarterBand
    have le : preset.upwardBand ≤ 2 * inc := by omega
    calc preset.upwardBand * slots' ≤ 2 * inc * slots' := Nat.mul_le_mul_right _ le
      _ = 2 * (slots' * inc) := by ring
  have hB : slots' * inc ≤ (slots' + L) * inc := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hM' : t.depthFin * MPD * M = M * (t.depthFin * MPD) := by ring
  have hYY : (t.consolidationsX + t.depth * t.proposerCredit + t.depth * slots * SCS * env +
      t.depthFin * slots * SCS * env + t.depthFin * t.syncProposer) +
        M * (t.depthFin * MPD) ≤ Y := by
    rw [hY, hD0e, hM']
    omega
  have slack := whist_slack_arith _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ slackT hYY ub hB le_rfl le_rfl
  exact
      (Internal.flow_whist_of h fromFin tail high tailC highC endEpochC replayedC pre
          registry
    registryCharge Sx Y ((slots' + L) * inc + F + t.creditUnits + t.syncLeak + e1 + e2) hSx count
    slack keys).trans
    (le_of_eq (by congr 2; omega))

/-- The low-rate credit budget covers the weighted gains from the counted keys' flows. -/
theorem flow_split_of
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- R's run goes from the split to the pulled state, with the replay horizon `high`.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩) (high : ℕ)
    -- The epoch of the pulled state is at most `high + 1`.
    (endEpoch : (getCurrentEpoch pulled).toNat ≤ high + 1)
    -- The balance events of R's run, for steps starting by epoch `high + 1`, are `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- The run `fromFin` goes from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- The balance events of `fromFin`, for steps starting by epoch `high + 1`, are `eventsF`.
    {eventsF : List (BalanceEvent preset)} (replayedF : fromFin.balanceEvents high = .ok eventsF)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of the counted state is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- The horizon `high` is at most the epoch of the pulled state.
    (highLeR : high ≤ (getCurrentEpoch pulled).toNat)
    -- The horizon `highC` is at most the epoch of the pulled state.
    (highLe : highC ≤ (getCurrentEpoch pulled).toNat)
    -- A run `pre` leads from `b` to the split.
    {b : BeaconState preset fork} (pre : Run config checks ⟨fork, b⟩ ⟨fork, split⟩)
    {eventsP : List (BalanceEvent preset)}
    -- A key of the split's registry that C's run slashes is bounded at its slashing step.
    (registry : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tailC.Contains step → ∀ i, i < split.validators.data.size →
        (split.validators.data[i]?.map (·.slashed)).getD false = false →
        (!(a.state.validators.data[i]?.map (·.slashed)).getD false &&
          (b.state.validators.data[i]?.map (·.slashed)).getD false) = true →
          effectiveAt a i ≤ Internal.whistleEnv (pinTerms config pulled anc fin) pulled anc fin i +
            Internal.whistleSlack (pinTerms config pulled anc fin) tailC (fromFin.append tail) highC
              high
              eventsC eventsF events fin i)
    -- If C's run also charges such a key, a bound through its charge holds there too.
    (registryCharge : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tailC.Contains step → ∀ i, i < split.validators.data.size →
        (split.validators.data[i]?.map (·.slashed)).getD false = false →
        (!(a.state.validators.data[i]?.map (·.slashed)).getD false &&
          (b.state.validators.data[i]?.map (·.slashed)).getD false) = true →
        (tailC.departureCharges.any fun c => c.index == i) = true →
          effectiveAt a i ≤ Internal.chargeAmt tailC i + Internal.riseQ tailC highC i +
            (Internal.propN pre highC i + Internal.whistC pre highC i + Internal.syncCr eventsP i) +
            Internal.whistleSlack (pinTerms config pulled anc fin) tailC (fromFin.append tail) highC
              high
              eventsC eventsF events fin i) :
    -- The bound is scaled by ten, so the tenth of the keys' credits below is exact.
    10 * ((∑ v ∈ (stayingKeys pulled counted V),
        -- The left side holds the flow gains of the staying keys.
        Internal.flowK (pinTerms config pulled anc fin) tailC highC eventsC events eventsF v.toNat)
          +
      -- It holds thrice the previous-only keys' gains, read on proposer and consolidation credits.
      3 * (∑ v ∈ (previousOnlyKeys counted V),
          Internal.flowK (pinTerms config pulled anc fin) tailC highC eventsC events eventsF v.toNat
            (Internal.propC tailC highC v.toNat)) +
      -- It holds the flow gains of the joined keys.
      (∑ v ∈ (joinedKeys pulled counted),
          Internal.flowK (pinTerms config pulled anc fin) tailC highC eventsC events eventsF
            v.toNat)) ≤
      -- The low-rate credit budget covers them.
      10 * ((pinTerms config pulled anc fin).creditLow +
        -- The budget also takes the surplus of the slash charge over R's slashed keys.
        3 * ((pinTerms config pulled anc fin).slashedR *
          (2 * (pinTerms config pulled anc fin).depthFin *
            (pinTerms config pulled anc fin).flagRate))) +
        -- A tenth of the staying keys' proposer and deposit credits adds, outside the factor ten.
        (((∑ v ∈ (stayingKeys pulled counted V), Internal.credN tailC highC v.toNat) +
          -- So does a tenth of the joined keys' proposer and deposit credits.
          (∑ v ∈ (joinedKeys pulled counted), Internal.credN tailC highC v.toNat) +
          -- So does a tenth of the previous-only keys' proposer credits.
          (∑ v ∈ (previousOnlyKeys counted V), Internal.propN tailC highC v.toNat)) +
          -- Those proposer credits add twice more, three tenths in all.
          2 * (∑ v ∈ (previousOnlyKeys counted V), Internal.propN tailC highC v.toNat)) := by
  -- One floor of all of a key's flows bounds its gain, and each split by kind costs one step.
  classical
  have incPos := h.bands.1
  obtain ⟨d45, d46, d56, -, -, -⟩ := Internal.classes_disjoint h
  have called := UInt64.le_iff_toNat_le.mp (Internal.Setting.called h)
  have near := h.near
  -- The consolidations are read at the pulled epoch, where `budget_consolidations_base` holds.
  have whole : (∑ v ∈ (stayingKeys pulled counted V), Internal.consAmt eventsC v.toNat) +
      (∑ v ∈ (joinedKeys pulled counted), Internal.consAmt eventsC v.toNat) +
      3 * (∑ v ∈ (previousOnlyKeys counted V), Internal.consAmt eventsC v.toNat) ≤
      3 * (pinTerms config pulled anc fin).consolidationsX := by
    have finSplit : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch split).toNat :=
      UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps fromFin.chainSteps)
    obtain ⟨onF, onR⟩ := Internal.replays_at_pulled tail high endEpoch replayed fromFin replayedF
    have onC := (DirectSafety.Apriori.Internal.balanceEvents_eq_of_endpoint_le tailC
      (high := highC) (localHigh := (getCurrentEpoch pulled).toNat) endEpochC
      (by simp only; omega)).symm.trans replayedC
    exact
        (Internal.budget_consolidations_base h fromFin tail _ (by omega) onR onF le_rfl
            tailC _
        (by
      omega)
      onC le_rfl).2
  set t := pinTerms config pulled anc fin with ht
  obtain ⟨B, hOther, hB⟩ : ∃ B : ℕ,
      t.otherGain = (3 * B) / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        t.perIncrement * (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum / WEIGHT_DENOMINATOR.toNat ∧
      ∀ keys : Finset ValidatorIndex, ∑ v ∈ keys, (Internal.whistC tailC highC v.toNat +
        (Internal.syncCr eventsC v.toNat + Internal.syncD events v.toNat + Internal.syncD eventsF
          v.toNat)) ≤ B := by
    obtain ⟨WB, hOther, hWhist⟩ := flow_whist h tail high endEpoch replayed fromFin
        replayedF tailC
      highC endEpochC replayedC highLeR highLe pre registry registryCharge
    refine ⟨WB + _, hOther, fun keys => ?_⟩
    rw [Finset.sum_add_distrib]
    exact Nat.add_le_add (hWhist keys)
      ((voters_sum_le (fun i => Internal.syncCr eventsC i + Internal.syncD events i + Internal.syncD
        eventsF i)
        fun v member => Finset.mem_image_of_mem _ member).trans
        (Internal.flow_sync h tail high replayed fromFin replayedF tailC highC replayedC _))
  -- The credits of each class split by kind: the credit part, the consolidations, the rest.
  have split4 : ∀ (S : Finset ValidatorIndex) (r cr : ℕ → ℕ),
      (∀ v ∈ S, Internal.flowCredit t tailC highC eventsC events eventsF v.toNat (cr v.toNat) ≤
        r v.toNat + Internal.consAmt eventsC v.toNat +
          (Internal.whistC tailC highC v.toNat + (Internal.syncCr eventsC v.toNat + Internal.syncD
            events v.toNat +
            Internal.syncD eventsF v.toNat)) + Internal.slashW t v.toNat) →
      ∑ v ∈ S, Internal.flowCredit t tailC highC eventsC events eventsF v.toNat (cr v.toNat) ≤
        ∑ v ∈ S, r v.toNat + ∑ v ∈ S, Internal.consAmt eventsC v.toNat +
          ∑ v ∈ S, (Internal.whistC tailC highC v.toNat + (Internal.syncCr eventsC v.toNat +
            Internal.syncD events v.toNat +
            Internal.syncD eventsF v.toNat)) + ∑ v ∈ S, Internal.slashW t v.toNat := by
    intro S r cr each
    refine (Finset.sum_le_sum each).trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib]
  have z4 := split4 (stayingKeys pulled counted V) (fun i => Internal.credN tailC highC i)
      (fun i => Internal.credC tailC highC i) fun v _ => by
    have := (Internal.credit_parts_le tailC highC v replayedC).1
    unfold Internal.flowCredit
    omega
  have z5 := split4 (previousOnlyKeys counted V) (fun i => Internal.propN tailC highC i)
      (fun i => Internal.propC tailC highC i) fun v _ => by
    have := (Internal.credit_parts_le tailC highC v replayedC).2
    unfold Internal.flowCredit
    omega
  have z6 := split4 (joinedKeys pulled counted) (fun i => Internal.credN tailC highC i)
      (fun i => Internal.credC tailC highC i) fun v _ => by
    have := (Internal.credit_parts_le tailC highC v replayedC).1
    unfold Internal.flowCredit
    omega
  -- The other flows and the slashed keys fit their bases, once over the three classes.
  have others : ∑ v ∈ stayingKeys pulled counted V ∪ previousOnlyKeys counted V ∪ joinedKeys pulled
    counted,
      (Internal.whistC tailC highC v.toNat + (Internal.syncCr eventsC v.toNat + Internal.syncD
        events v.toNat +
        Internal.syncD eventsF v.toNat)) ≤ B :=
    hB _
  have slashed : ∑ v ∈ stayingKeys pulled counted V ∪ previousOnlyKeys counted V ∪ joinedKeys pulled
    counted, Internal.slashW t v.toNat ≤
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * t.slashedR :=
    Internal.flow_slash h (stayingKeys pulled counted V ∪ previousOnlyKeys counted V ∪ joinedKeys
        pulled
        counted)
  have weightOther := Internal.weighted_le (fun v : ValidatorIndex => Internal.whistC tailC highC
    v.toNat +
    (Internal.syncCr eventsC v.toNat + Internal.syncD events v.toNat + Internal.syncD eventsF
      v.toNat)) d45 d46 d56
  have weightSlash := Internal.weighted_le (fun v : ValidatorIndex => Internal.slashW t v.toNat) d45
    d46 d56
  have lin := Internal.flow_lin t tailC highC eventsC events eventsF (stayingKeys pulled counted V)
    (previousOnlyKeys counted V)
    (joinedKeys pulled counted) (fun i => Internal.credC tailC highC i) (fun i => Internal.propC
      tailC highC i)
    (fun i => Internal.credC tailC highC i)
  beta_reduce at z4 z5 z6 weightOther weightSlash lin
  have aligned : t.consolidationsX % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 :=
    Internal.consolidationsX_aligned h
  have key : 0 < (∑ v ∈ stayingKeys pulled counted V, Internal.flowK t tailC highC eventsC events
    eventsF v.toNat) +
      3 * (∑ v ∈ previousOnlyKeys counted V,
        Internal.flowK t tailC highC eventsC events eventsF v.toNat (Internal.propC tailC highC
          v.toNat)) +
      (∑ v ∈ joinedKeys pulled counted, Internal.flowK t tailC highC eventsC events eventsF
        v.toNat) →
      11 * min t.depth t.depthFin *
          (t.perIncrement * (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum) <
        WEIGHT_DENOMINATOR.toNat * preset.EFFECTIVE_BALANCE_INCREMENT.toNat := fun pos => by
    obtain ⟨i, c, found⟩ := Internal.flow_pos t tailC highC eventsC events eventsF _ _ _
      (fun i => Internal.credC tailC highC i) (fun i => Internal.propC tailC highC i)
      (fun i => Internal.credC tailC highC i) pos
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 11 (min_le_left _ _)))
      (Internal.flow_key h tailC highC eventsC events eventsF i c found)
  have rate : 0 < (∑ v ∈ stayingKeys pulled counted V, Internal.flowK t tailC highC eventsC events
    eventsF v.toNat) +
      3 * (∑ v ∈ previousOnlyKeys counted V,
        Internal.flowK t tailC highC eventsC events eventsF v.toNat (Internal.propC tailC highC
          v.toNat)) +
      (∑ v ∈ joinedKeys pulled counted, Internal.flowK t tailC highC eventsC events eventsF
        v.toNat) →
      2 ≤ t.perIncrement * (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum /
        WEIGHT_DENOMINATOR.toNat := fun _ => Internal.flow_rate h
  have close := Internal.flow_close preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      WEIGHT_DENOMINATOR.toNat
    (t.perIncrement * (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum) (min t.depth t.depthFin)
    t.depth
    (t.consolidationsX / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) (3 * B)
    ((∑ v ∈ stayingKeys pulled counted V, Internal.credN tailC highC v.toNat) +
      (∑ v ∈ joinedKeys pulled counted, Internal.credN tailC highC v.toNat) +
      3 * (∑ v ∈ previousOnlyKeys counted V, Internal.propN tailC highC v.toNat))
    ((∑ v ∈ stayingKeys pulled counted V, Internal.consAmt eventsC v.toNat) +
      (∑ v ∈ joinedKeys pulled counted, Internal.consAmt eventsC v.toNat) +
      3 * (∑ v ∈ previousOnlyKeys counted V, Internal.consAmt eventsC v.toNat))
    ((∑ v ∈ stayingKeys pulled counted V, (Internal.whistC tailC highC v.toNat + (Internal.syncCr
      eventsC v.toNat +
        Internal.syncD events v.toNat + Internal.syncD eventsF v.toNat))) +
      (∑ v ∈ joinedKeys pulled counted, (Internal.whistC tailC highC v.toNat + (Internal.syncCr
        eventsC v.toNat +
        Internal.syncD events v.toNat + Internal.syncD eventsF v.toNat))) +
      3 * (∑ v ∈ previousOnlyKeys counted V, (Internal.whistC tailC highC v.toNat + (Internal.syncCr
        eventsC v.toNat +
        Internal.syncD events v.toNat + Internal.syncD eventsF v.toNat))))
    ((∑ v ∈ stayingKeys pulled counted V, Internal.slashW t v.toNat) + (∑ v ∈ joinedKeys pulled
      counted, Internal.slashW t v.toNat) +
      3 * (∑ v ∈ previousOnlyKeys counted V, Internal.slashW t v.toNat))
    t.slashedR t.depthFin _ incPos (by decide) key rate (min_le_right _ _) (min_le_left _ _)
    (by
      have := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero aligned)
      omega)
    (by omega)
    (by omega)
    (lin.trans (Nat.mul_le_mul_left _ (by omega)))
  have creditLow : t.creditLow = (33 * t.depth * (t.consolidationsX /
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat * t.perIncrement *
          (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum / WEIGHT_DENOMINATOR.toNat) +
      11 * t.depth * t.otherGain +
      30 * t.depth * (t.perIncrement * (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum /
        WEIGHT_DENOMINATOR.toNat + 1) + 9) / 10 := rfl
  rw [hOther] at creditLow
  rw [Nat.mul_assoc (t.consolidationsX / preset.EFFECTIVE_BALANCE_INCREMENT.toNat),
    Nat.mul_assoc (3 * B / preset.EFFECTIVE_BALANCE_INCREMENT.toNat)] at creditLow
  have rateEq : t.flagRate = t.perIncrement * (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum /
      WEIGHT_DENOMINATOR.toNat := rfl
  rw [rateEq, creditLow]
  linarith

/-- The joined keys beyond R's registry are paid by the credits. -/
private theorem beyond_keys
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- R's run goes from the split to the pulled state, with the replay horizon `high`.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩) (high : ℕ)
    -- The epoch of the pulled state is at most `high + 1`.
    (endEpoch : (getCurrentEpoch pulled).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    -- The run `fromFin` goes from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- The balance events of `fromFin`, for steps starting by epoch `high + 1`, are `eventsF`.
    {eventsF : List (BalanceEvent preset)} (replayedF : fromFin.balanceEvents high = .ok eventsF)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of the counted state is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC) :
    -- The stake at C of the joined keys beyond R's registry is at most two terms.
    ∑ v ∈ (joinedKeys pulled counted) with pulled.validators.data.size ≤ v.toNat, countedBalance
      counted v ≤
      -- These keys joined the registry on C's branch, so their stake is the credits reaching them.
      (∑ v ∈ (joinedKeys pulled counted) with pulled.validators.data.size ≤ v.toNat,
        -- Each adds its credits on C's run and the terms of its rise that the third window adds.
        (((Internal.credC tailC highC v.toNat +
            Internal.keyExtra (pinTerms config pulled anc fin) (fromFin.append tail) tailC highC
              eventsC events eventsF v.toNat) +
            -- It adds its whistleblower credits on C's run.
            Internal.whistC tailC highC v.toNat) +
          -- It adds its sync credits and debits on R's run and on C's run.
          (Internal.syncF events v.toNat + Internal.syncF eventsC v.toNat) +
          -- It adds its drop if R's branch slashes it, and the rounding slacks of both branches.
          (Internal.slashR (pinTerms config pulled anc fin) v.toNat + Internal.bandC tailC highC
            v.toNat +
            Internal.bandR (eventsF ++ events) v.toNat) +
          -- It adds the bands of its due consolidations at the finalized state.
          Internal.bandX fin highC v.toNat)) +
        -- They add the cap share: a cap per key at a high gain rate; credits pay at a low rate.
        Internal.capUse config pulled anc fin counted := by
  classical
  by_cases low : 11 * (pinTerms config pulled anc fin).depth *
      ((pinTerms config pulled anc fin).gainRateMax + 1) ≤
        preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat
  · refine Nat.le_trans (Finset.sum_le_sum fun v member => ?_) (Nat.le_add_right _ _)
    obtain ⟨inK6, beyond⟩ := Finset.mem_filter.mp member
    exact beyond_key h tail high endEpoch fromFin replayedF tailC highC endEpochC replayedC
        low
      inK6 beyond
  · -- Each key is at most the cap, and `capUse` is that cap for each key, at a high rate.
    obtain ⟨shared⟩ := h.toFin
    have capped (v : ValidatorIndex) : countedBalance counted v ≤ drawCap preset fork :=
      Internal.effectiveAt_le_drawCap (shared.append (fromFin.append tailC)) h.genesis h.caps
        v.toNat
    have highGain : (pinTerms config pulled anc fin).gainHigh = true :=
      gainHigh_eq_true_iff.mpr low
    have total := Finset.sum_le_card_nsmul
      ((joinedKeys pulled counted).filter fun v => pulled.validators.data.size ≤ v.toNat)
        (countedBalance counted)
      (drawCap preset fork) fun v _ => capped v
    rw [smul_eq_mul] at total
    unfold Internal.capUse
    rw [ite_eq_left highGain]
    exact Nat.le_trans total (Nat.le_add_left _ _)

/-- The keys counted in C and not active at R. -/
theorem joinedCost_le
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- R's run goes from the split to the pulled state, with the replay horizon `high`.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩) (high : ℕ)
    -- The epoch of the pulled state is at most `high + 1`.
    (endEpoch : (getCurrentEpoch pulled).toNat ≤ high + 1)
    -- The balance events of R's run, for steps starting by epoch `high + 1`, are `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- The run `fromFin` goes from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- The balance events of `fromFin`, for steps starting by epoch `high + 1`, are `eventsF`.
    {eventsF : List (BalanceEvent preset)} (replayedF : fromFin.balanceEvents high = .ok eventsF)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of the counted state is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC) :
    -- The stake at C of the joined keys is at most the stake joining at R's next epoch plus terms.
    joinedCost pulled counted ≤ (((pinTerms config pulled anc fin).joining +
      -- A joined key that joins the active set at R's next epoch adds its rise.
      (∑ v ∈ (joinedKeys pulled counted) with
        (isActiveAt pulled (getCurrentEpoch pulled) v.toNat = false ∧
          isActiveAt pulled (getCurrentEpoch pulled + 1) v.toNat = true),
        (pinTerms config pulled anc fin).rise v.toNat) +
      -- A late joined key adds three times its balance at R, and its rise.
      (∑ v ∈ (joinedKeys pulled counted) with (pinTerms config pulled anc fin).lateB v.toNat =
        true,
        (3 * pulledBalance pulled v + (pinTerms config pulled anc fin).rise v.toNat)) +
      -- A key whose exit started on R's branch after the split is inactive at R and active in C.
      (∑ v ∈ (joinedKeys pulled counted) with (pinTerms config pulled anc fin).exitedRB v.toNat =
        true,
        -- R's branch charges that exit; its stake in C is at most its stake at R and its rise.
        (pulledBalance pulled v + (pinTerms config pulled anc fin).rise v.toNat)) +
      -- The same bound applies to keys whose scheduled exits R can see.
      (∑ v ∈ (joinedKeys pulled counted) with (pinTerms config pulled anc fin).exitingB v.toNat =
        true,
        (pulledBalance pulled v + (pinTerms config pulled anc fin).rise v.toNat)) +
      -- Every joined key adds its C-run credits, third-window terms and whistleblower credits.
      (∑ v ∈ (joinedKeys pulled counted), ((Internal.credC tailC highC v.toNat +
          Internal.keyExtra (pinTerms config pulled anc fin) (fromFin.append tail) tailC highC
            eventsC events eventsF v.toNat) +
        Internal.whistC tailC highC v.toNat)) +
      -- Every joined key adds its sync credits and debits on R's run and on C's run.
      (∑ v ∈ (joinedKeys pulled counted), (Internal.syncF events v.toNat + Internal.syncF eventsC
        v.toNat)) +
      -- Every joined key adds its drop if R's branch slashes it, and the rounding slacks.
      (∑ v ∈ (joinedKeys pulled counted),
        (Internal.slashR (pinTerms config pulled anc fin) v.toNat + Internal.bandC tailC highC
          v.toNat +
          Internal.bandR (eventsF ++ events) v.toNat)) +
      -- A joined key not yet eligible at R, with no activation epoch, adds its stake at R and rise.
      (∑ v ∈ (joinedKeys pulled counted) with (pinTerms config pulled anc fin).pendingRB v.toNat =
        true,
        (pulledBalance pulled v + (pinTerms config pulled anc fin).rise v.toNat)) +
      -- Every joined key adds the bands of its due consolidations at the finalized state.
      (∑ v ∈ (joinedKeys pulled counted), Internal.bandX fin highC v.toNat) +
      -- The joined keys outside R's registry add their share of the cap budget.
      Internal.capUse config pulled anc fin counted) : ℕ) := by
  classical
  -- The joined cost is the stake in C of the joined keys.
  have cJ_eq : joinedCost pulled counted = ((∑ v ∈ joinedKeys pulled counted, countedBalance counted
    v : ℕ) : ℤ) := by
    unfold joinedCost
    push_cast
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v
    simp only [Finset.mem_filter, joinedKeys, costKeys, Finset.mem_union]
    tauto
  rw [cJ_eq, Nat.cast_le]
  -- The keys at or beyond R's registry are paid by `creditGain` and the credits.
  have beyond := beyond_keys (events := events) h tail high endEpoch fromFin replayedF
      tailC highC
    endEpochC replayedC
  -- The keys inside R's registry rise by `key_core`, and R's record puts each in a class.
  have core : ∀ v ∈ joinedKeys pulled counted, v.toNat < pulled.validators.data.size →
      countedBalance counted v ≤ (pulledBalance pulled v + (pinTerms config pulled anc fin).rise
          v.toNat
        +
          Internal.bandX fin highC v.toNat) +
        (((Internal.credC tailC highC v.toNat +
            Internal.keyExtra (pinTerms config pulled anc fin) (fromFin.append tail) tailC highC
              eventsC events eventsF v.toNat) +
            Internal.whistC tailC highC v.toNat) +
          (Internal.syncF events v.toNat + Internal.syncF eventsC v.toNat) +
          (Internal.slashR (pinTerms config pulled anc fin) v.toNat + Internal.bandC tailC highC
            v.toNat +
            Internal.bandR (eventsF ++ events) v.toNat)) := by
    intro v hv hin
    have := Internal.key_core (config := config) h tail high endEpoch replayed fromFin
        replayedF
        tailC highC
      endEpochC replayedC v.toNat hin
      (by rw [UInt64.ofNat_toNat]; exact (Finset.mem_filter.mp hv).2.1)
    unfold countedBalance pulledBalance
    unfold Internal.keyCeiling at this
    omega
  have classes : ∀ v ∈ joinedKeys pulled counted, v.toNat < pulled.validators.data.size →
      pulledBalance pulled v + (pinTerms config pulled anc fin).rise v.toNat ≤
        ((if (isActiveAt pulled (getCurrentEpoch pulled) v.toNat = false ∧
              isActiveAt pulled (getCurrentEpoch pulled + 1) v.toNat = true) then
            pulledBalance pulled v + (pinTerms config pulled anc fin).rise v.toNat else 0) +
          (if (pinTerms config pulled anc fin).lateB v.toNat = true then
            3 * pulledBalance pulled v + (pinTerms config pulled anc fin).rise v.toNat else 0) +
          (if (pinTerms config pulled anc fin).exitedRB v.toNat = true then
            pulledBalance pulled v + (pinTerms config pulled anc fin).rise v.toNat else 0) +
          (if (pinTerms config pulled anc fin).exitingB v.toNat = true then
            pulledBalance pulled v + (pinTerms config pulled anc fin).rise v.toNat else 0) +
          (if (pinTerms config pulled anc fin).pendingRB v.toNat = true then
            pulledBalance pulled v + (pinTerms config pulled anc fin).rise v.toNat else 0)) := by
    intro v hK hin
    obtain ⟨w, found⟩ : ∃ w, pulled.validators.data[v.toNat]? = some w :=
      ⟨_, Array.getElem?_eq_getElem hin⟩
    rcases joinedKeys_class h hK found with c | c | c | c | c
    · rw [ite_eq_left c]; omega
    · rw [ite_eq_left c]; omega
    · rw [ite_eq_left c]; omega
    · rw [ite_eq_left c]; omega
    · rw [ite_eq_left c]; omega
  -- Sum the classes over the keys inside R's registry.
  set inside := (joinedKeys pulled counted).filter (fun v => v.toNat < pulled.validators.data.size)
    with hInside
  have partition := Finset.sum_filter_add_sum_filter_not (joinedKeys pulled counted)
    (fun v => v.toNat < pulled.validators.data.size) (countedBalance counted)
  have notInside : (joinedKeys pulled counted).filter (fun v => ¬ v.toNat <
    pulled.validators.data.size) =
      (joinedKeys pulled counted).filter (fun v => pulled.validators.data.size ≤ v.toNat) := by
    refine Finset.filter_congr fun v _ => ?_
    omega
  rw [notInside, ← hInside] at partition
  have insideSum : ∑ v ∈ inside, countedBalance counted v ≤
      ∑ v ∈ inside, (((pulledBalance pulled v + (pinTerms config pulled anc fin).rise v.toNat +
          Internal.bandX fin highC v.toNat) +
        (((Internal.credC tailC highC v.toNat +
            Internal.keyExtra (pinTerms config pulled anc fin) (fromFin.append tail) tailC highC
              eventsC events eventsF v.toNat) +
            Internal.whistC tailC highC v.toNat) +
          (Internal.syncF events v.toNat + Internal.syncF eventsC v.toNat) +
          (Internal.slashR (pinTerms config pulled anc fin) v.toNat + Internal.bandC tailC highC
            v.toNat +
            Internal.bandR (eventsF ++ events) v.toNat)))) :=
    Finset.sum_le_sum fun v hv =>
      core v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2
  rw [Finset.sum_add_distrib] at insideSum
  -- The consolidation bands of the inside keys are within those of the joined keys.
  have bandSplit : ∑ v ∈ inside, (pulledBalance pulled v + (pinTerms config pulled anc fin).rise
    v.toNat +
        Internal.bandX fin highC v.toNat) =
      ∑ v ∈ inside, (pulledBalance pulled v + (pinTerms config pulled anc fin).rise v.toNat) +
        ∑ v ∈ inside, Internal.bandX fin highC v.toNat := Finset.sum_add_distrib
  have bandAll : ∑ v ∈ joinedKeys pulled counted, Internal.bandX fin highC v.toNat =
      ∑ v ∈ inside, Internal.bandX fin highC v.toNat +
        ∑ v ∈ (joinedKeys pulled counted) with pulled.validators.data.size ≤ v.toNat,
          Internal.bandX fin highC v.toNat := by
    have split := Finset.sum_filter_add_sum_filter_not (joinedKeys pulled counted)
      (fun v => v.toNat < pulled.validators.data.size) (fun v => Internal.bandX fin highC v.toNat)
    rw [notInside] at split
    exact split.symm
  have classSum : ∑ v ∈ inside, (pulledBalance pulled v + (pinTerms config pulled anc fin).rise
    v.toNat) ≤
      (∑ v ∈ inside with (isActiveAt pulled (getCurrentEpoch pulled) v.toNat = false ∧
          isActiveAt pulled (getCurrentEpoch pulled + 1) v.toNat = true),
        (pulledBalance pulled v + (pinTerms config pulled anc fin).rise v.toNat)) +
      (∑ v ∈ inside with (pinTerms config pulled anc fin).lateB v.toNat = true,
        (3 * pulledBalance pulled v + (pinTerms config pulled anc fin).rise v.toNat)) +
      (∑ v ∈ inside with (pinTerms config pulled anc fin).exitedRB v.toNat = true,
        (pulledBalance pulled v + (pinTerms config pulled anc fin).rise v.toNat)) +
      (∑ v ∈ inside with (pinTerms config pulled anc fin).exitingB v.toNat = true,
        (pulledBalance pulled v + (pinTerms config pulled anc fin).rise v.toNat)) +
      (∑ v ∈ inside with (pinTerms config pulled anc fin).pendingRB v.toNat = true,
        (pulledBalance pulled v + (pinTerms config pulled anc fin).rise v.toNat)) := by
    refine Nat.le_trans (Finset.sum_le_sum fun v hv =>
      classes v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2) (Nat.le_of_eq ?_)
    simp only [Finset.sum_filter]
    simp only [Finset.sum_add_distrib]
  -- Each class of inside keys is within the matching class of joined keys.
  have restrict : ∀ (p : ValidatorIndex → Prop) [DecidablePred p] (f : ValidatorIndex → ℕ),
      ∑ v ∈ inside with p v, f v ≤ ∑ v ∈ (joinedKeys pulled counted) with p v, f v := fun p _ f =>
    Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  have joinStake : ∑ v ∈ inside with (isActiveAt pulled (getCurrentEpoch pulled) v.toNat = false ∧
        isActiveAt pulled (getCurrentEpoch pulled + 1) v.toNat = true), pulledBalance pulled v ≤
      (pinTerms config pulled anc fin).joining := by
    show _ ≤ joiningStake pulled
    unfold joiningStake
    refine voters_sum_le (fun i => balanceAt pulled i) fun v hv => ?_
    obtain ⟨hi, hj⟩ := Finset.mem_filter.mp hv
    obtain ⟨-, hin⟩ := Finset.mem_filter.mp hi
    exact Internal.mem_positions_filter config pulled anc fin (Array.getElem?_eq_getElem hin) hj
  have joinRise : ∑ v ∈ inside with (isActiveAt pulled (getCurrentEpoch pulled) v.toNat = false ∧
        isActiveAt pulled (getCurrentEpoch pulled + 1) v.toNat = true),
        (pinTerms config pulled anc fin).rise v.toNat ≤
      ∑ v ∈ (joinedKeys pulled counted) with (isActiveAt pulled (getCurrentEpoch pulled) v.toNat =
        false ∧
        isActiveAt pulled (getCurrentEpoch pulled + 1) v.toNat = true),
        (pinTerms config pulled anc fin).rise v.toNat :=
    restrict (fun v => isActiveAt pulled (getCurrentEpoch pulled) v.toNat = false ∧
        isActiveAt pulled (getCurrentEpoch pulled + 1) v.toNat = true)
      (fun v => (pinTerms config pulled anc fin).rise v.toNat)
  have joinSplit : ∑ v ∈ inside with (isActiveAt pulled (getCurrentEpoch pulled) v.toNat = false ∧
        isActiveAt pulled (getCurrentEpoch pulled + 1) v.toNat = true),
        (pulledBalance pulled v + (pinTerms config pulled anc fin).rise v.toNat) =
      (∑ v ∈ inside with (isActiveAt pulled (getCurrentEpoch pulled) v.toNat = false ∧
        isActiveAt pulled (getCurrentEpoch pulled + 1) v.toNat = true), pulledBalance pulled v) +
      ∑ v ∈ inside with (isActiveAt pulled (getCurrentEpoch pulled) v.toNat = false ∧
        isActiveAt pulled (getCurrentEpoch pulled + 1) v.toNat = true),
        (pinTerms config pulled anc fin).rise v.toNat := Finset.sum_add_distrib
  have late := restrict (fun v => (pinTerms config pulled anc fin).lateB v.toNat = true)
    (fun v => 3 * pulledBalance pulled v + (pinTerms config pulled anc fin).rise v.toNat)
  have exited := restrict (fun v => (pinTerms config pulled anc fin).exitedRB v.toNat = true)
    (fun v => pulledBalance pulled v + (pinTerms config pulled anc fin).rise v.toNat)
  have exiting := restrict (fun v => (pinTerms config pulled anc fin).exitingB v.toNat = true)
    (fun v => pulledBalance pulled v + (pinTerms config pulled anc fin).rise v.toNat)
  have pending := restrict (fun v => (pinTerms config pulled anc fin).pendingRB v.toNat = true)
    (fun v => pulledBalance pulled v + (pinTerms config pulled anc fin).rise v.toNat)
  -- The credits, sync flows and slash bands over the joined keys split at R's registry.
  have bounds := Finset.sum_filter_add_sum_filter_not (joinedKeys pulled counted)
    (fun v => v.toNat < pulled.validators.data.size)
    (fun v => (((Internal.credC tailC highC v.toNat +
        Internal.keyExtra (pinTerms config pulled anc fin) (fromFin.append tail) tailC highC
          eventsC events eventsF v.toNat) +
            Internal.whistC tailC highC v.toNat) +
          (Internal.syncF events v.toNat + Internal.syncF eventsC v.toNat) +
          (Internal.slashR (pinTerms config pulled anc fin) v.toNat + Internal.bandC tailC highC
            v.toNat +
            Internal.bandR (eventsF ++ events) v.toNat)))
  rw [notInside, ← hInside] at bounds
  have boundSplit : ∑ v ∈ joinedKeys pulled counted,
      (((Internal.credC tailC highC v.toNat +
          Internal.keyExtra (pinTerms config pulled anc fin) (fromFin.append tail) tailC highC
            eventsC events eventsF v.toNat) +
            Internal.whistC tailC highC v.toNat) +
          (Internal.syncF events v.toNat + Internal.syncF eventsC v.toNat) +
          (Internal.slashR (pinTerms config pulled anc fin) v.toNat + Internal.bandC tailC highC
            v.toNat +
            Internal.bandR (eventsF ++ events) v.toNat)) =
      (∑ v ∈ joinedKeys pulled counted, ((Internal.credC tailC highC v.toNat +
          Internal.keyExtra (pinTerms config pulled anc fin) (fromFin.append tail) tailC highC
            eventsC events eventsF v.toNat) +
        Internal.whistC tailC highC v.toNat)) +
      (∑ v ∈ joinedKeys pulled counted, (Internal.syncF events v.toNat + Internal.syncF eventsC
        v.toNat)) +
      ∑ v ∈ joinedKeys pulled counted, (Internal.slashR (pinTerms config pulled anc fin) v.toNat +
        Internal.bandC tailC highC v.toNat + Internal.bandR (eventsF ++ events) v.toNat) := by
    simp only [Finset.sum_add_distrib]
  rw [Finset.sum_add_distrib] at beyond
  omega

end Internal

end Terms

end PinDrift
end EthLib.Consensus.Models.Network
