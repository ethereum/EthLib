module

public import EthLib.Consensus.LightClient.Sync
import EthLib.Base.Proofs.MapM
import EthLib.Consensus.Proofs.LightClient.Sync
import EthLib.Consensus.Proofs.Time

/-!
# Proofs: light client store convergence after shared updates

Two light clients may start from different bootstraps and earlier histories.

After two shared period advances, both stores agree on six fields and accept the same continuations.

A third period advance makes the entire stores equal.

Forced updates and fork upgrades are outside this theorem.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib EthLib.Base

variable {p : Preset} {f : Fork} {c : Config} {v : SignatureChecks} {g : Root}
variable {s t a b : LightClientStore p f} {u : LightClientUpdate p f} {n m : Slot} {k : Nat}

private abbrev headerPeriod (h : LightClientHeader p f) : Nat :=
  (computeSyncCommitteePeriodAtSlot p h.beacon.slot).toNat

private abbrev finalizedPeriod (r : LightClientStore p f) : Nat :=
  headerPeriod r.finalizedHeader

private abbrev optimisticPeriod (r : LightClientStore p f) : Nat :=
  headerPeriod r.optimisticHeader

private abbrev deliverStep (c : Config) (v : SignatureChecks) (g : Root)
    (r : LightClientStore p f) (x : LightClientUpdate p f × Slot) :
    Except LightClientError (LightClientStore p f) :=
  processLightClientUpdate c v r x.1 x.2 g

/-- Slot order implies sync committee period order. -/
private theorem period_mono {h j : LightClientHeader p f}
    (le : h.beacon.slot ≤ j.beacon.slot) : headerPeriod h ≤ headerPeriod j :=
  UInt64.le_iff_toNat_le.mp (computeSyncCommitteePeriodAtSlot_le_of_le le)

/-- Each replacement header lies no later than the next period of the input store. -/
private theorem step_period_bounds (h : processLightClientUpdate c v s u n g = .ok a) :
    finalizedPeriod a ≤ finalizedPeriod s + 1 ∧
      optimisticPeriod a ≤ max (optimisticPeriod s) (finalizedPeriod s + 1) := by
  obtain ⟨_, _, _, _, signed, earlier, _, window, _⟩ :=
    validateLightClientUpdate_eq_ok_iff.mp (processLightClientUpdate_eq_ok_iff.mp h).1
  have lo := period_mono (h := u.finalizedHeader) (j := u.attestedHeader) earlier
  have hi : headerPeriod u.attestedHeader ≤ finalizedPeriod s + 1 := by
    have upper := UInt64.le_iff_toNat_le.mp
      (computeSyncCommitteePeriodAtSlot_le_of_le (preset := p) (UInt64.le_of_lt signed))
    rcases window with eq | ⟨_, eq⟩ <;> rw [eq] at upper <;>
      exact Nat.le_trans upper (by simp [finalizedPeriod, headerPeriod])
  constructor
  · unfold finalizedPeriod at *
    rw [processLightClientUpdate_finalizedHeader h]
    split <;> omega
  · unfold optimisticPeriod
    rw [processLightClientUpdate_optimisticHeader h]
    split <;> try split
    all_goals omega

/-- From bootstrap the optimistic period is the finalized period or its successor. -/
private theorem periods_from_bootstrap {r : Root} {boot : LightClientBootstrap p f}
    {xs : List (LightClientUpdate p f × Slot)}
    (start : initializeLightClientStore c r boot = .ok s)
    (run : xs.foldlM (deliverStep c v g) s = .ok t) :
    finalizedPeriod t ≤ optimisticPeriod t ∧ optimisticPeriod t ≤ finalizedPeriod t + 1 := by
  refine foldlM_ok_invariant (fun q : LightClientStore p f =>
    q.finalizedHeader.beacon.slot ≤ q.optimisticHeader.beacon.slot ∧
      optimisticPeriod q ≤ finalizedPeriod q + 1) ?_ ?_ run |>.imp (fun h => period_mono h) id
  · intro x y z hx h
    have hl : finalizedPeriod x ≤ finalizedPeriod z :=
      period_mono (processLightClientUpdate_finalizedSlot_le h)
    refine ⟨processLightClientUpdate_slot_order h hx.1,
      Nat.le_trans (step_period_bounds h).2 ?_⟩
    omega
  · obtain ⟨e1, e2⟩ := initializeLightClientStore_headers start
    simp [finalizedPeriod, optimisticPeriod, e1, e2]

/-- Fields that agree from the first rotation past both starting periods. -/
private abbrev FieldsJoined (x y : LightClientStore p f) : Prop :=
  x.finalizedHeader = y.finalizedHeader ∧ x.nextSyncCommittee = y.nextSyncCommittee ∧
    x.currentMaxActiveParticipants = y.currentMaxActiveParticipants ∧
    x.bestValidUpdate = y.bestValidUpdate

/-- A rotation replaces four fields and shifts two others from the preceding period. -/
private theorem fields_of_period_rotation (h : processLightClientUpdate c v s u n g = .ok a)
    (move : finalizedPeriod s < finalizedPeriod a) :
    a.finalizedHeader = u.finalizedHeader ∧ a.nextSyncCommittee = u.nextSyncCommittee ∧
      a.currentMaxActiveParticipants = 0 ∧ a.bestValidUpdate = none ∧
      a.currentSyncCommittee = s.nextSyncCommittee ∧
      a.previousMaxActiveParticipants =
        max s.currentMaxActiveParticipants u.syncAggregate.participants.toUInt64 := by
  have inc := Nat.le_antisymm (step_period_bounds h).1 move
  have head := processLightClientUpdate_finalizedHeader h
  split at head
  · rename_i q
    obtain ⟨_, unknown, eq⟩ := processLightClientUpdate_eq_ok_iff.mp h
    -- Without a known next committee the applied header must be in the input period.
    have learned : s.isNextSyncCommitteeKnown = true :=
      Classical.byContradiction fun bad => by
        have same := unknown ⟨q.1, .inl q.2⟩ (by simpa using bad)
        simp [finalizedPeriod, headerPeriod, head, same] at move
    unfold finalizedPeriod headerPeriod at inc
    rw [head] at inc
    rw [eq]
    simp only [q.1, q.2, learned, inc, true_or, and_true, true_and, or_true, ↓reduceIte]
  · simp [finalizedPeriod, head] at move

/-- If one client passes both input periods, the same update moves the other as well. -/
private theorem period_cross_together (h : processLightClientUpdate c v s u n g = .ok a)
    (j : processLightClientUpdate c v t u m g = .ok b)
    (lt : finalizedPeriod t < finalizedPeriod a)
    (move : finalizedPeriod s < finalizedPeriod a) :
    finalizedPeriod a = finalizedPeriod b := by
  have e := processLightClientUpdate_finalizedHeader h
  split at e
  · rename_i q
    have later : u.finalizedHeader.beacon.slot > t.finalizedHeader.beacon.slot :=
      Classical.byContradiction fun bad => by
        have le : headerPeriod u.finalizedHeader ≤ finalizedPeriod t :=
          period_mono (UInt64.not_lt.mp bad)
        exact (Nat.not_le_of_lt lt) (by simpa only [finalizedPeriod, e] using le)
    simp [finalizedPeriod, e, processLightClientUpdate_finalizedHeader j, q.1, later]
  · simp [finalizedPeriod, e] at move

/-- Disagreement between optimistic headers stays at or below period `k + 2`. -/
private abbrev OptimisticNear (k : Nat) (x y : LightClientHeader p f) : Prop :=
  x = y ∨ headerPeriod x ≤ k + 2 ∧ headerPeriod y ≤ k + 2

/-- If only one client takes a candidate, the other header is at least as recent. -/
private theorem optimisticNear_replace {x y z : LightClientHeader p f} {P : Prop} [Decidable P]
    (h : OptimisticNear k x y) :
    OptimisticNear k (if P ∧ z.beacon.slot > x.beacon.slot then z else x)
      (if P ∧ z.beacon.slot > y.beacon.slot then z else y) := by
  rcases h with rfl | ⟨l, r⟩
  · exact .inl rfl
  split <;> split
  · exact .inl rfl
  · rename_i yes no
    exact .inr ⟨Nat.le_trans (period_mono (UInt64.not_lt.mp fun gt => no ⟨yes.1, gt⟩)) r, r⟩
  · rename_i no yes
    exact .inr ⟨l, Nat.le_trans (period_mono (UInt64.not_lt.mp fun gt => no ⟨yes.1, gt⟩)) l⟩
  · exact .inr ⟨l, r⟩

/-- Two stores agree on all non-optimistic fields and differ optimistically only through `k + 2`. -/
private abbrev StoresCoupled (k : Nat) (x y : LightClientStore p f) : Prop :=
  x = { y with optimisticHeader := x.optimisticHeader } ∧
    OptimisticNear k x.optimisticHeader y.optimisticHeader

/-- The two optimistic replacements use the same participation tests once the counts agree. -/
private theorem storesCoupled_step (h : processLightClientUpdate c v s u n g = .ok a)
    (j : processLightClientUpdate c v t u m g = .ok b) (pair : StoresCoupled k s t) :
    StoresCoupled k a b := by
  obtain ⟨eq, old⟩ := pair
  rw [eq] at h
  constructor
  · obtain ⟨_, _, rfl⟩ := processLightClientUpdate_eq_ok_iff.mp h
    obtain ⟨_, _, rfl⟩ := processLightClientUpdate_eq_ok_iff.mp j
    rfl
  · rw [processLightClientUpdate_optimisticHeader h, processLightClientUpdate_optimisticHeader j]
    simp only [← and_assoc]
    exact optimisticNear_replace (optimisticNear_replace old)

/-- Before coupling, both periods are at most `k` or four fields agree through `k + 1`. -/
private abbrev ConvergenceStage (k : Nat) (x y : LightClientStore p f) : Prop :=
  StoresCoupled k x y ∨
    ((finalizedPeriod x ≤ k ∧ finalizedPeriod y ≤ k) ∨
      FieldsJoined x y ∧ finalizedPeriod x ≤ k + 1) ∧
      optimisticPeriod x ≤ k + 2 ∧ optimisticPeriod y ≤ k + 2

/-- One shared update advances the convergence stage of both stores. -/
private theorem convergenceStage_step (h : processLightClientUpdate c v s u n g = .ok a)
    (j : processLightClientUpdate c v t u m g = .ok b) (tr : ConvergenceStage k s t) :
    ConvergenceStage k a b := by
  rcases tr with pair | ⟨stage, lo, ro⟩
  · exact .inl (storesCoupled_step h j pair)
  have limits : finalizedPeriod s ≤ k + 1 ∧ finalizedPeriod t ≤ k + 1 := by
    rcases stage with both | ⟨joined, le⟩
    · omega
    · exact ⟨le, by
        rwa [show finalizedPeriod t = finalizedPeriod s from congrArg headerPeriod joined.1.symm]⟩
  have ax : optimisticPeriod a ≤ k + 2 := Nat.le_trans (step_period_bounds h).2 (by omega)
  have bx : optimisticPeriod b ≤ k + 2 := Nat.le_trans (step_period_bounds j).2 (by omega)
  rcases stage with ⟨l, r⟩ | ⟨⟨e1, e2, e3, e4⟩, bound⟩
  · right
    refine ⟨?_, ax, bx⟩
    by_cases early : finalizedPeriod a ≤ k ∧ finalizedPeriod b ≤ k
    · exact .inl early
    -- The first update past k rotates both stores, even with different receipt slots.
    have both : finalizedPeriod s < finalizedPeriod a ∧ finalizedPeriod t < finalizedPeriod b := by
      by_cases over : k < finalizedPeriod a
      · have := period_cross_together h j (by omega) (by omega)
        omega
      · have := period_cross_together j h (by omega) (by omega)
        omega
    obtain ⟨af, an, am, ab, _⟩ := fields_of_period_rotation h both.1
    obtain ⟨bf, bn, bm, bb, _⟩ := fields_of_period_rotation j both.2
    exact .inr ⟨⟨af.trans bf.symm, an.trans bn.symm, am.trans bm.symm, ab.trans bb.symm⟩,
      Nat.le_trans (step_period_bounds h).1 (by omega)⟩
  · have joined : FieldsJoined a b := by
      obtain ⟨_, _, rfl⟩ := processLightClientUpdate_eq_ok_iff.mp h
      obtain ⟨_, _, rfl⟩ := processLightClientUpdate_eq_ok_iff.mp j
      simp [FieldsJoined, LightClientStore.isNextSyncCommitteeKnown, e1, e2, e3, e4]
    by_cases early : finalizedPeriod a ≤ k + 1
    · exact .inr ⟨.inr ⟨joined, early⟩, ax, bx⟩
    -- The second rotation promotes the common next committee and shifts the common count.
    have same : finalizedPeriod a = finalizedPeriod b := congrArg headerPeriod joined.1
    obtain ⟨_, _, _, _, ac, ap⟩ := fields_of_period_rotation h (by omega)
    obtain ⟨_, _, _, _, bc, bp⟩ := fields_of_period_rotation j (by omega)
    refine .inl ⟨?_, .inr ⟨ax, bx⟩⟩
    obtain ⟨af, an, am, ab⟩ := joined
    cases a
    cases b
    simp only [LightClientStore.mk.injEq] at *
    exact ⟨af, by rw [ac, bc, e2], an, ab, trivial, by rw [ap, bp, e3], am⟩

/-- Pair the receipts by their updates, without equating their clock readings. -/
private theorem convergenceStage_foldlM {xs ys : List (LightClientUpdate p f × Slot)}
    (same : xs.map Prod.fst = ys.map Prod.fst)
    (h : xs.foldlM (deliverStep c v g) s = .ok a)
    (j : ys.foldlM (deliverStep c v g) t = .ok b)
    (tr : ConvergenceStage k s t) : ConvergenceStage k a b := by
  induction xs generalizing s t ys with
  | nil =>
    cases ys with
    | cons => simp at same
    | nil =>
      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h j
      rwa [← h, ← j]
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at same
      rw [List.foldlM_cons, bind_ok_iff] at h j
      obtain ⟨_, hl, hr⟩ := h
      obtain ⟨_, jl, jr⟩ := j
      unfold deliverStep at hl
      rw [same.1] at hl
      exact ih same.2 hr jr (convergenceStage_step hl jl tr)

/-- A coupled peer can process the entire continuation at the same receipt slots. -/
private theorem storesCoupled_follow {xs : List (LightClientUpdate p f × Slot)}
    (h : xs.foldlM (deliverStep c v g) s = .ok a) (tr : StoresCoupled k s t) :
    ∃ out, xs.foldlM (deliverStep c v g) t = .ok out ∧ StoresCoupled k a out := by
  induction xs generalizing s t with
  | nil =>
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    exact ⟨t, rfl, h ▸ tr⟩
  | cons x xs ih =>
    rw [List.foldlM_cons, bind_ok_iff] at h
    obtain ⟨_, hl, hr⟩ := h
    -- Validation does not read the optimistic header.
    have ok := (processLightClientUpdate_eq_ok_iff.mp hl).1
    rw [tr.1] at ok
    have valid : validateLightClientUpdate c v t x.1 x.2 g = .ok () := ok
    rw [← map_processLightClientUpdate_eq_validateLightClientUpdate, map_ok_iff] at valid
    obtain ⟨middle, jl, _⟩ := valid
    obtain ⟨out, rest, pair⟩ := ih hr (storesCoupled_step hl jl tr)
    refine ⟨out, ?_, pair⟩
    rw [List.foldlM_cons, bind_ok_iff]
    exact ⟨middle, jl, rest⟩

/-- Two shared period advances suffice to transfer every successful continuation.

A third advance makes the whole stores equal. -/
theorem lightClientStore_converge_of_shared_updates {p : Preset} {f : Fork}
    (c : Config) (v : SignatureChecks) (g r1 r2 : Root)
    (b1 b2 : LightClientBootstrap p f) (i1 i2 s1 s2 t1 t2 out : LightClientStore p f)
    (xs ys shared1 shared2 tail : List (LightClientUpdate p f × Slot))
    -- The first client starts from its trusted bootstrap root.
    (start1 : initializeLightClientStore c r1 b1 = .ok i1)
    -- The second client starts from its own trusted bootstrap root.
    (start2 : initializeLightClientStore c r2 b2 = .ok i2)
    -- The first client processes its own earlier history of updates.
    (left : xs.foldlM (fun st x => processLightClientUpdate c v st x.1 x.2 g) i1 = .ok s1)
    -- The second client processes its own earlier history of updates.
    (right : ys.foldlM (fun st x => processLightClientUpdate c v st x.1 x.2 g) i2 = .ok s2)
    -- The shared updates agree in order, though their delivery slots may differ.
    (sameLog : shared1.map Prod.fst = shared2.map Prod.fst)
    -- The first client accepts the shared sequence of updates.
    (both1 : shared1.foldlM (fun st x => processLightClientUpdate c v st x.1 x.2 g) s1 = .ok t1)
    -- The second client accepts the shared sequence of updates.
    (both2 : shared2.foldlM (fun st x => processLightClientUpdate c v st x.1 x.2 g) s2 = .ok t2)
    -- The first client advances at least two periods past both starting periods.
    (moved : max (computeSyncCommitteePeriodAtSlot p s1.finalizedHeader.beacon.slot).toNat
      (computeSyncCommitteePeriodAtSlot p s2.finalizedHeader.beacon.slot).toNat + 2 ≤
      (computeSyncCommitteePeriodAtSlot p t1.finalizedHeader.beacon.slot).toNat)
    -- The first client accepts a continuation at some delivery slots.
    (later : tail.foldlM (fun st x => processLightClientUpdate c v st x.1 x.2 g) t1 = .ok out) :
    -- The second client accepts the continuation at the same delivery slots.
    ∃ peer, tail.foldlM (fun st x => processLightClientUpdate c v st x.1 x.2 g) t2 = .ok peer ∧
      -- Only the optimistic header can differ.
      out = { peer with optimisticHeader := out.optimisticHeader } ∧
      -- Even that difference disappears by the third period advance.
      (max (computeSyncCommitteePeriodAtSlot p s1.finalizedHeader.beacon.slot).toNat
        (computeSyncCommitteePeriodAtSlot p s2.finalizedHeader.beacon.slot).toNat + 3 ≤
        (computeSyncCommitteePeriodAtSlot p out.finalizedHeader.beacon.slot).toNat →
        out = peer) := by
  let base := max (finalizedPeriod s1) (finalizedPeriod s2)
  have l := (periods_from_bootstrap start1 left).2
  have r := (periods_from_bootstrap start2 right).2
  have init : ConvergenceStage base s1 s2 :=
    .inr ⟨.inl ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩, by omega, by omega⟩
  have pair : StoresCoupled base t1 t2 := by
    rcases convergenceStage_foldlM sameLog both1 both2 init with good | ⟨stage, _⟩
    · exact good
    · change base + 2 ≤ finalizedPeriod t1 at moved
      rcases stage with h | h <;> omega
  obtain ⟨peer, processed, eq, bound⟩ := storesCoupled_follow later pair
  refine ⟨peer, processed, eq, fun far => ?_⟩
  -- The optimistic slot cannot lag behind the finalized slot on the full run.
  have full : (xs ++ shared1 ++ tail).foldlM (deliverStep c v g) i1 = .ok out := by
    rw [List.foldlM_append, List.foldlM_append, left]
    change (shared1.foldlM (deliverStep c v g) s1 >>= _) = _
    rw [both1]
    exact later
  have ord := (periods_from_bootstrap start1 full).1
  change base + 3 ≤ finalizedPeriod out at far
  rcases bound with same | ⟨low, _⟩
  · rw [same] at eq
    exact eq
  · change optimisticPeriod out ≤ base + 2 at low
    omega

end EthLib.Consensus
