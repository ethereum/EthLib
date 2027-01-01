module

public import EthLib.Consensus.Proofs.DirectSafety.Fields
import EthLib.Consensus.Proofs.AccountablePq.PqEntryScore
import EthLib.Consensus.Proofs.LivenessPqLate
import EthLib.Consensus.Proofs.Transition.EpochReads
import EthLib.Consensus.Proofs.Transition.FfgSlotSteps

/-!
# Proofs: quorum streaks that advance Casper FFG finality

A quorum streak is a run of consecutive epochs whose target quorums pass.

On a run from genesis, the finalized epoch exceeds a cutoff exactly when a streak starts above it.

Two epochs are enough when the first passes at the end of its own epoch.

Otherwise three are needed, and they may pass at any timing.

The rules: Phase 0 beacon chain specification, §Epoch processing, Justification and finalization.

Each rule is `k`-finalization with `k = 1` or `k = 2`, as in [Gasper] Definition 4.9.

[Gasper]: https://arxiv.org/abs/2003.03052v3
-/

public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {g last : ForkedBeaconState preset} {run : Run config checks g last}

/-- A quorum call runs at its target epoch when current, or one epoch later when previous. -/
private theorem currentEpoch_of_call (q : QuorumCall run) :
    (getCurrentEpoch q.before.state).toNat =
      q.target.epoch.toNat + (if q.current then 0 else 1) := by
  have late := UInt64.lt_iff_toNat_lt.mp q.later
  rw [toNat_genesisEpoch_add_one] at late
  rw [← (frame_processSlot q.cachedOk).epochs.1, q.targetEpoch]
  cases q.current <;> simp [getPreviousEpoch_toNat]
  omega

/-- The post-slot state preserves the four justification and finalization fields from weighing. -/
private theorem fields_after_call (q : QuorumCall run) :
    q.after.state.previousJustifiedCheckpoint = q.weighed.previousJustifiedCheckpoint ∧
    q.after.state.currentJustifiedCheckpoint = q.weighed.currentJustifiedCheckpoint ∧
    q.after.state.justificationBits = q.weighed.justificationBits ∧
    q.after.state.finalizedCheckpoint = q.weighed.finalizedCheckpoint := by
  obtain ⟨_, _, cache, weigh, -, fields⟩ :=
    advanceSlotAcross_justification_steps q.advanced q.boundary
  cases q.cachedOk.symm.trans cache
  cases q.weighedOk.symm.trans weigh
  exact fields

/-- A passing quorum call justifies at least its target: bit 0 when current, bit 1 when previous. -/
private theorem call_justifies (q : QuorumCall run) :
    ∃ total previous current : Gwei,
      weighJustificationAndFinalization q.cached total previous current = .ok q.weighed ∧
      q.target.epoch ≤ q.weighed.currentJustifiedCheckpoint.epoch ∧
      (q.current = true → q.weighed.justificationBits.bits[0] = true) ∧
      (q.current = false → q.weighed.justificationBits.bits[1] = true) := by
  rcases processJustificationAndFinalization_reads q.weighedOk with ⟨early, -⟩ |
    ⟨-, p, c, t, u, v, prev, curr, active, pu, cv, weigh⟩
  · exact absurd early (UInt64.not_le.mpr q.later)
  obtain ⟨_, part, _, _, totalOk, partOk, twice, triple, passed⟩ := q.passes
  have counted := q.counted
  rw [active] at totalOk
  cases totalOk
  have enough : 2 * t.toNat ≤ 3 * part.toNat := by
    have low := (Uint64.mulChecked_ok_iff.mp twice).2
    have high := (Uint64.mulChecked_ok_iff.mp triple).2
    rw [UInt64.le_iff_toNat_le, low, high] at passed
    simpa [Nat.mul_comm] using passed
  refine ⟨t, u, v, weigh, ?_⟩
  rw [q.targetEpoch] at counted ⊢
  cases timing : q.current
  · simp only [timing, Bool.false_eq_true, ↓reduceIte, prev, Except.ok.injEq] at counted
    cases (pu.symm.trans (counted.symm ▸ partOk))
    obtain ⟨bit, eq⟩ := weighJustificationAndFinalization_previousPassed weigh enough
    refine ⟨?_, by simp, fun _ => bit⟩
    rcases eq with eq | eq
    · exact UInt64.le_of_eq eq.symm
    · exact eq.symm ▸ getPreviousEpoch_le q.cached
  · simp only [timing, ↓reduceIte, curr, Except.ok.injEq] at counted
    cases (cv.symm.trans (counted.symm ▸ partOk))
    obtain ⟨bit, eq, -⟩ := weighJustificationAndFinalization_currentPassed weigh enough
    exact ⟨UInt64.le_of_eq eq.symm, fun _ => bit, by simp⟩

variable {fork : Base.Fork} {s w : BeaconState preset fork} {t p c : Gwei}

/-- Weighing shifts justification bit 0 into bit 1. -/
private theorem bit1_of_bit0 (weigh : weighJustificationAndFinalization s t p c = .ok w)
    (bit : s.justificationBits.bits[0] = true) : w.justificationBits.bits[1] = true := by
  simp only [weighJustificationAndFinalization, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at weigh
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := weigh
  simp [shiftJustificationBits, bit]

/-- Across one epoch after epoch 1, a set bit 0 moves to bit 1 and a set bit 1 moves to bit 2. -/
private theorem bits_shift_of_next {x y : ForkedBeaconState preset}
    (path : Run config checks x y)
    (next : (getCurrentEpoch y.state).toNat = (getCurrentEpoch x.state).toNat + 1)
    (late : 1 < (getCurrentEpoch x.state).toNat) :
    (x.state.justificationBits.bits[0] = true → y.state.justificationBits.bits[1] = true) ∧
    (x.state.justificationBits.bits[1] = true → y.state.justificationBits.bits[2] = true) := by
  obtain ⟨a, b, pre, step, post, ea, eb⟩ := path.split_next next
  have cross : (getCurrentEpoch a.state).toNat < (getCurrentEpoch b.state).toNat := by
    rw [ea, eb, next]
    exact Nat.lt_succ_self _
  have slot := (advanceSlotAcross_cases step).1
  have boundary := nextSlot_boundary_of_crossing (preset := preset) slot
    (by simpa only [getCurrentEpoch_toNat] using cross)
  obtain ⟨cached, _, ok, epoch, -, -, -, -, -, bits, -, -, kept, -⟩ :=
    advanceSlotAcross_justification step (by
      simpa only [UInt64.toNat_mod, slot, UInt64.reduceToNat] using congrArg UInt64.toNat boundary)
  rw [← (pre.justification_of_same_epoch ea).2, (post.justification_of_same_epoch eb.symm).2,
    kept, ← bits]
  rcases processJustificationAndFinalization_reads ok with ⟨early, -⟩ |
    ⟨-, _, _, _, _, _, -, -, -, -, -, weigh⟩
  · rw [UInt64.le_iff_toNat_le, epoch, ea, toNat_genesisEpoch_add_one] at early
    omega
  exact ⟨bit1_of_bit0 weigh, fun h => (weighJustificationAndFinalization_shifts weigh).2.1.trans h⟩

/-- From two epochs past a passing quorum call's target, its bit and justification carry over. -/
private theorem bits_after_call
    -- The run starts at genesis.
    (genesis : Genesis config checks g)
    -- Any passing quorum call in the run.
    (q : QuorumCall run)
    {z : ForkedBeaconState preset} {pre : Run config checks g z} {post : Run config checks z last}
    -- The split selects an intermediate state on the same run.
    (split : run = pre.append post)
    -- At least two epochs have elapsed since the target epoch.
    (low : q.target.epoch.toNat + 2 ≤ (getCurrentEpoch z.state).toNat) :
    -- Two epochs after the target, justification bit 1 is set.
    ((getCurrentEpoch z.state).toNat = q.target.epoch.toNat + 2 →
      z.state.justificationBits.bits[1] = true) ∧
    -- Three epochs after the target, justification bit 2 is set.
    ((getCurrentEpoch z.state).toNat = q.target.epoch.toNat + 3 →
      z.state.justificationBits.bits[2] = true) ∧
    -- If the call was current, or from three epochs on, previous justified reaches the target.
    (q.current = true ∨ q.target.epoch.toNat + 2 < (getCurrentEpoch z.state).toNat →
      q.target.epoch ≤ z.state.previousJustifiedCheckpoint.epoch) := by
  subst run
  have date := currentEpoch_of_call q
  have after := advanceSlotAcross_epoch_of_lastSlot q.advanced q.boundary
  have bound := q.currentEpoch_le
  rw [(frame_processSlot q.cachedOk).epochs.1] at bound
  rcases (pre.contains_append post _).mp q.member with member | member
  · obtain ⟨start, tail, -⟩ := pre.contains_split _ member
    obtain ⟨_, _, _, -, justified, current, previous⟩ := call_justifies q
    obtain ⟨-, kept, bits, -⟩ := fields_after_call q
    obtain ⟨x, first, rest, ex, -⟩ := tail.exists_epoch_split (q.target.epoch.toNat + 2)
      (by omega) low
    have one : x.state.justificationBits.bits[1] = true := by
      cases timing : q.current
      · simp [timing] at date
        rw [(first.justification_of_same_epoch (UInt64.toNat_inj.mp (by omega))).2, bits]
        exact previous timing
      · simp [timing] at date
        have late := UInt64.lt_iff_toNat_lt.mp q.later
        rw [toNat_genesisEpoch_add_one, (frame_processSlot q.cachedOk).epochs.1] at late
        exact (bits_shift_of_next first (by omega) (by omega)).1 (by rw [bits, current timing])
    refine ⟨fun same => ?_, fun next => ?_, fun lift => ?_⟩
    · rw [(rest.justification_of_same_epoch (UInt64.toNat_inj.mp (by omega))).2]
      exact one
    · exact (bits_shift_of_next rest (by omega) (by omega)).2 one
    · have later : getCurrentEpoch q.after.state < getCurrentEpoch z.state := by
        apply UInt64.lt_iff_toNat_lt.mpr
        rcases lift with timing | more
        · simp [timing] at date
          omega
        · omega
      have holds := (start.snoc (.slot q.advanced)).invariant genesis.invariant
      rw [← kept] at justified
      exact UInt64.le_trans justified
        ((previousJustified_of_chainSteps holds tail.chainSteps).2.1 later)
  · have order := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps
      (Run.reach_of_contains member))
    omega

/-- A state one epoch past a call's target holds its source as previous justified. -/
private theorem split_at_source
    -- The run starts at genesis.
    (genesis : Genesis config checks g)
    -- Any passing quorum call in the run.
    (q : QuorumCall run) :
    -- Some state splits the run, after a current call or before a previous one.
    ∃ (z : ForkedBeaconState preset) (pre : Run config checks g z)
        (post : Run config checks z last),
      run = pre.append post ∧
      -- That state is one epoch past the target of the call.
      (getCurrentEpoch z.state).toNat = q.target.epoch.toNat + 1 ∧
      -- Its previous justified checkpoint is the source of the call.
      z.state.previousJustifiedCheckpoint = q.source ∧
      -- The source epoch is below the target epoch.
      q.source.epoch < q.target.epoch ∧
      -- Bit 1, with bit 2 when the gap is two, finalizes the source by the last state.
      (z.state.justificationBits.bits[1] = true →
        (q.source.epoch.toNat + 1 = q.target.epoch.toNat ∨
          z.state.justificationBits.bits[2] = true ∧
            q.source.epoch.toNat + 2 = q.target.epoch.toNat) →
        q.source.epoch ≤ last.state.finalizedCheckpoint.epoch) := by
  obtain ⟨pre, post, split⟩ := run.contains_split _ q.member
  obtain ⟨holds, -, -⟩ := run_justified_separated pre genesis
  have frame := frame_processSlot q.cachedOk
  have inv := frame.invariant holds
  have lt := q.source_epoch_lt_target genesis
  have after := advanceSlotAcross_epoch_of_lastSlot q.advanced q.boundary
  have date := currentEpoch_of_call q
  obtain ⟨_, _, _, weigh, -, current, previous⟩ := call_justifies q
  obtain ⟨rotated, two, three⟩ := weighJustificationAndFinalization_shifts weigh
  obtain ⟨prev, -, bits, final⟩ := fields_after_call q
  have mono := post.finalizedEpoch_le ((pre.snoc (.slot q.advanced)).invariant genesis.invariant)
  rw [final] at mono
  cases timing : q.current
  · simp [timing] at date
    refine ⟨q.before, pre, _, split.trans (pre.snoc_append_eq _ post), by omega, ?_, lt, ?_⟩
    · simpa [QuorumCall.source, timing] using frame.previousJustified.symm
    intro one gap
    simp only [QuorumCall.source, timing, Bool.false_eq_true, ↓reduceIte] at gap ⊢
    rw [← frame.justificationBits] at one gap
    have hit := weighJustificationAndFinalization_finalizesPrevious weigh (previous timing)
      (two.trans one) (by
        rw [frame.epochs.1, date]
        rcases gap with gap | ⟨bit, gap⟩
        · exact .inl (by omega)
        · exact .inr ⟨three.trans bit, by omega⟩)
    rcases hit with hit | hit
    · rwa [hit] at mono
    · rw [hit] at mono
      exact UInt64.le_trans inv.ordered.2 mono
  · simp [timing] at date
    refine ⟨q.after, pre.snoc (.slot q.advanced), post, split, by omega, ?_, lt, ?_⟩
    · simpa [QuorumCall.source, timing] using prev.trans rotated
    intro one gap
    simp only [QuorumCall.source, timing, ↓reduceIte, bits] at one gap ⊢
    rwa [weighJustificationAndFinalization_finalizesCurrentJustified weigh (current timing) one
      (by rwa [frame.epochs.1, date])] at mono

/-- A timely pair or any consecutive triple of passing target quorums advances finality. -/
private theorem lt_finalizedEpoch_of_streak (genesis : Genesis config checks g)
    (b q : QuorumCall run)
    (next : q.target.epoch.toNat = b.target.epoch.toNat + 1) {cut : Nat}
    (start : (cut < b.target.epoch.toNat ∧ b.current = true) ∨
      ∃ a : QuorumCall run, cut < a.target.epoch.toNat ∧
        b.target.epoch.toNat = a.target.epoch.toNat + 1) :
    cut < last.state.finalizedCheckpoint.epoch.toNat := by
  obtain ⟨z, pre, post, split, date, source, lt, finish⟩ := split_at_source genesis q
  obtain ⟨one, -, lift⟩ := bits_after_call genesis b split (by omega)
  have rule := finish (one (by omega))
  rw [source] at lift
  rw [UInt64.lt_iff_toNat_lt] at lt
  rcases start with ⟨high, timely⟩ | ⟨a, high, step⟩
  · have le := UInt64.le_iff_toNat_le.mp (lift (.inl timely))
    exact (high.trans_le le).trans_le (UInt64.le_iff_toNat_le.mp (rule (.inl (by omega))))
  · obtain ⟨-, two, bound⟩ := bits_after_call genesis a split (by omega)
    rw [source] at bound
    have le := UInt64.le_iff_toNat_le.mp (bound (.inr (by omega)))
    refine (high.trans_le le).trans_le (UInt64.le_iff_toNat_le.mp (rule ?_))
    by_cases close : q.source.epoch.toNat + 1 = q.target.epoch.toNat
    · exact .inl close
    · exact .inr ⟨two (by omega), by omega⟩

/-- A gap of one between source and target forces the source to have passed in its own epoch. -/
private theorem timely_call_of_gap_one (genesis : Genesis config checks g) (a q : QuorumCall run)
    (same : a.target = q.source) (gap : q.target.epoch.toNat = q.source.epoch.toNat + 1) :
    ∃ b : QuorumCall run, b.target = q.source ∧ b.current = true := by
  -- Justification runs only from epoch 2, so a target is never the genesis epoch.
  have positive : 0 < q.source.epoch.toNat := by
    have late := UInt64.lt_iff_toNat_lt.mp a.later
    have bound := a.currentEpoch_le
    rw [toNat_genesisEpoch_add_one] at late
    rw [same] at bound
    omega
  obtain ⟨z, pre, post, split, date, source, -, -⟩ := split_at_source genesis q
  have first := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps
    (Run.reach_of_contains a.member))
  have bound := a.currentEpoch_le
  rw [(frame_processSlot a.cachedOk).epochs.1, same] at bound
  obtain ⟨x, initial, rest, ex, parts⟩ :=
    pre.exists_epoch_split q.target.epoch.toNat (by omega) (by omega)
  have rotated := (justified_frame_of_chainSteps rest.chainSteps).2 (by omega) (by
    rw [UInt64.lt_iff_toNat_lt, toNat_genesisEpoch_add_one]
    omega)
  rcases justified_fields initial genesis q.source (.inr (source.symm.trans rotated)) with
    zero | history
  · rw [zero] at positive
    exact absurd positive (Nat.lt_irrefl 0)
  obtain ⟨b, target⟩ := history.some.exists_call_target
  obtain ⟨-, tail, -⟩ := initial.contains_split _ b.member
  have le := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  have after := advanceSlotAcross_epoch_of_lastSlot b.advanced b.boundary
  have before := currentEpoch_of_call b
  rw [target] at before
  have timely : b.current = true := by
    by_contra late
    simp [late] at before
    omega
  have member : run.Contains (.slot b.advanced) := by
    rw [split, parts, Run.contains_append, Run.contains_append]
    exact .inl (.inl b.member)
  exact ⟨{ b with toEpochCall := { b.toEpochCall with member := member } }, target, timely⟩

/-- On a run from genesis, finality passes a cutoff exactly when a quorum streak starts above it. -/
theorem lt_finalizedEpoch_iff_quorumStreak {preset : Preset} {config : Config}
    {checks : SignatureChecks} {g last : ForkedBeaconState preset}
    -- The run starts at a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- Any validated consensus run from that genesis state.
    (run : Run config checks g last)
    -- Any epoch cutoff.
    (cut : Nat) :
    -- The final state's finalized epoch strictly exceeds the cutoff.
    cut < last.state.finalizedCheckpoint.epoch.toNat ↔
      -- Two targets pass the quorum test.
      ∃ a b : QuorumCall run,
        -- The first target is above the cutoff.
        cut < a.target.epoch.toNat ∧
        -- The second target is the epoch after the first.
        b.target.epoch.toNat = a.target.epoch.toNat + 1 ∧
        -- Either the first passes in its own epoch or a third consecutive target passes.
        (a.current = true ∨ ∃ c : QuorumCall run,
          c.target.epoch.toNat = b.target.epoch.toNat + 1) := by
  constructor
  · intro high
    rcases finalized_field run genesis with zero | ⟨call, finalized⟩
    · rw [zero] at high
      exact absurd high (Nat.not_lt_zero cut)
    obtain ⟨q, source, gap, history, between⟩ :=
      finalization_rule_quorums run genesis call last.state.finalizedCheckpoint finalized.2
    rcases history with zero | history
    · rw [zero] at high
      exact absurd high (Nat.not_lt_zero cut)
    obtain ⟨a, target⟩ := history.some.exists_call_target
    rcases gap with one | two
    · obtain ⟨b, eq, timely⟩ := timely_call_of_gap_one genesis a q (target.trans source.symm)
        (by rwa [source])
      exact ⟨b, q, by rwa [eq, source], by rwa [eq, source], .inl timely⟩
    · obtain ⟨mid, date, h⟩ := between two
      obtain ⟨b, eq⟩ := h.some.exists_call_target
      exact ⟨a, b, by rwa [target], by rwa [eq, target], .inr ⟨q, by rw [eq, date]; omega⟩⟩
  · rintro ⟨a, b, high, next, timely | ⟨c, step⟩⟩
    · exact lt_finalizedEpoch_of_streak genesis a b next (.inl ⟨high, timely⟩)
    · exact lt_finalizedEpoch_of_streak genesis b c step (.inr ⟨a, high, next⟩)

end EthLib.Consensus.DirectSafety
