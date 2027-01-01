module

public import EthLib.Consensus.LightClient.Sync
public import EthLib.Consensus.Proofs.LightClient.Redelivery
import EthLib.Base.Proofs.MapM
import EthLib.Consensus.Proofs.LightClient.Sync
import EthLib.Consensus.Proofs.Time

/-!
# Proofs: light client store convergence after shared updates

Two light clients may start from different stores, then both accept the same updates.

Two sync committee periods past the later start, only the optimistic headers can differ.

The second client then accepts every continuation that the first accepts.

From bootstraps, the stores are equal once the first optimistic header is three periods past.

The shared updates contain no forced update, and no run crosses a fork upgrade.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib EthLib.Base

variable {p : Preset} {f : Fork} {c : Config} {v : SignatureChecks} {g : Root}
variable {s t a b : LightClientStore p f} {u : LightClientUpdate p f} {n m : Slot} {k o : Nat}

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

/-- A replacement header lies at most one period past the finalized period of the input store. -/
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

/-- A forced update keeps the optimistic period at most one past the finalized period. -/
private theorem force_period_bound (h : processLightClientStoreForceUpdate s n = .ok a)
    (near : optimisticPeriod s ≤ finalizedPeriod s + 1) :
    optimisticPeriod a ≤ finalizedPeriod a + 1 := by
  have grow := period_mono (processLightClientStoreForceUpdate_finalizedSlot_le h)
  obtain ⟨-, -, forced, kept⟩ := processLightClientStoreForceUpdate_eq_ok_iff.mp h
  cases held : s.bestValidUpdate with
  | none => obtain rfl := kept (.inl held); exact near
  | some best =>
    by_cases due : s.finalizedHeader.beacon.slot.toNat + p.UPDATE_TIMEOUT.toNat < n.toNat
    · obtain ⟨applied, applying, rfl⟩ := forced best held due
      obtain ⟨-, -, -, rfl⟩ := applyLightClientUpdate_eq_ok_iff.mp applying
      -- The optimistic header either stays or becomes the new finalized header.
      generalize (if s.finalizedHeader.beacon.slot < best.finalizedHeader.beacon.slot then
        best.finalizedHeader else best.attestedHeader) = z at grow ⊢
      dsimp only [optimisticPeriod, finalizedPeriod] at grow near ⊢
      by_cases newer : s.finalizedHeader.beacon.slot < z.beacon.slot
      · have up := period_mono (UInt64.le_of_lt newer)
        by_cases ahead : s.optimisticHeader.beacon.slot < z.beacon.slot
        · simp [newer, ahead]
        · simp only [newer, ahead, and_false, ↓reduceIte]
          omega
      · simp [newer, near]
    · obtain rfl := kept (.inr (Nat.le_of_not_lt due))
      exact near

/-- From a bootstrap, the optimistic period is at most one past the finalized period. -/
private theorem optimisticPeriod_le_of_bootstrap {r : Root} {boot : LightClientBootstrap p f}
    {history : List (LightClientHistoryStep p f)}
    (start : initializeLightClientStore c r boot = .ok s)
    (run : history.foldlM (processLightClientHistoryStep c v g) s = .ok t) :
    optimisticPeriod t ≤ finalizedPeriod t + 1 := by
  refine foldlM_ok_invariant (fun q : LightClientStore p f =>
    optimisticPeriod q ≤ finalizedPeriod q + 1) ?_ ?_ run
  · intro x step z near h
    cases step with
    | forceUpdate slot => exact force_period_bound h near
    | receiveUpdate update slot =>
      have grow : finalizedPeriod x ≤ finalizedPeriod z :=
        period_mono (processLightClientUpdate_finalizedSlot_le h)
      exact Nat.le_trans (step_period_bounds h).2 (by omega)
  · obtain ⟨e1, e2⟩ := initializeLightClientStore_headers start
    simp [finalizedPeriod, optimisticPeriod, e1, e2]

/-- Fields that agree from the first rotation past both starting periods. -/
private abbrev FieldsJoined (x y : LightClientStore p f) : Prop :=
  x.finalizedHeader = y.finalizedHeader ∧ x.nextSyncCommittee = y.nextSyncCommittee ∧
    x.currentMaxActiveParticipants = y.currentMaxActiveParticipants ∧
    x.bestValidUpdate = y.bestValidUpdate

/-- A rotation replaces four fields, promotes the next committee and folds in the current count. -/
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

/-- If one client passes both input periods, the same update moves the other to the same period. -/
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

/-- Disagreement between optimistic headers stays at or below period `o`. -/
private abbrev OptimisticNear (o : Nat) (x y : LightClientHeader p f) : Prop :=
  x = y ∨ headerPeriod x ≤ o ∧ headerPeriod y ≤ o

/-- The same conditional replacement of two near headers keeps them near. -/
private theorem optimisticNear_replace {x y z : LightClientHeader p f} {P : Prop} [Decidable P]
    (h : OptimisticNear o x y) :
    OptimisticNear o (if P ∧ z.beacon.slot > x.beacon.slot then z else x)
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

/-- Two stores agree on all non-optimistic fields and differ optimistically only through `o`. -/
private abbrev StoresCoupled (o : Nat) (x y : LightClientStore p f) : Prop :=
  x = { y with optimisticHeader := x.optimisticHeader } ∧
    OptimisticNear o x.optimisticHeader y.optimisticHeader

/-- One shared update, even at different current slots, keeps two stores coupled. -/
private theorem storesCoupled_step (h : processLightClientUpdate c v s u n g = .ok a)
    (j : processLightClientUpdate c v t u m g = .ok b) (pair : StoresCoupled o s t) :
    StoresCoupled o a b := by
  obtain ⟨eq, old⟩ := pair
  rw [eq] at h
  constructor
  · obtain ⟨_, _, rfl⟩ := processLightClientUpdate_eq_ok_iff.mp h
    obtain ⟨_, _, rfl⟩ := processLightClientUpdate_eq_ok_iff.mp j
    rfl
  · rw [processLightClientUpdate_optimisticHeader h, processLightClientUpdate_optimisticHeader j]
    simp only [← and_assoc]
    exact optimisticNear_replace (optimisticNear_replace old)

/-- Either the stores are coupled, or both optimistic periods are at most `o`.

In the second case, both finalized periods are at most `k`, or four fields agree through `k + 1`. -/
private abbrev ConvergenceStage (k o : Nat) (x y : LightClientStore p f) : Prop :=
  StoresCoupled o x y ∨
    ((finalizedPeriod x ≤ k ∧ finalizedPeriod y ≤ k) ∨
      FieldsJoined x y ∧ finalizedPeriod x ≤ k + 1) ∧
      optimisticPeriod x ≤ o ∧ optimisticPeriod y ≤ o

/-- One shared update advances the convergence stage of both stores. -/
private theorem convergenceStage_step (room : k + 2 ≤ o)
    (h : processLightClientUpdate c v s u n g = .ok a)
    (j : processLightClientUpdate c v t u m g = .ok b) (tr : ConvergenceStage k o s t) :
    ConvergenceStage k o a b := by
  rcases tr with pair | ⟨stage, lo, ro⟩
  · exact .inl (storesCoupled_step h j pair)
  have limits : finalizedPeriod s ≤ k + 1 ∧ finalizedPeriod t ≤ k + 1 := by
    rcases stage with both | ⟨joined, le⟩
    · omega
    · exact ⟨le, by
        rwa [show finalizedPeriod t = finalizedPeriod s from congrArg headerPeriod joined.1.symm]⟩
  have ax : optimisticPeriod a ≤ o := Nat.le_trans (step_period_bounds h).2 (by omega)
  have bx : optimisticPeriod b ≤ o := Nat.le_trans (step_period_bounds j).2 (by omega)
  rcases stage with ⟨l, r⟩ | ⟨⟨e1, e2, e3, e4⟩, bound⟩
  · right
    refine ⟨?_, ax, bx⟩
    by_cases early : finalizedPeriod a ≤ k ∧ finalizedPeriod b ≤ k
    · exact .inl early
    -- The first update past period `k` rotates both stores, even at different current slots.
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
    simp only [af, an, am, ab, ac, bc, ap, bp, e2, e3, and_self]

/-- Runs of the same updates, even at different current slots, keep the convergence stage. -/
private theorem convergenceStage_foldlM (room : k + 2 ≤ o)
    {xs ys : List (LightClientUpdate p f × Slot)}
    (same : xs.map Prod.fst = ys.map Prod.fst)
    (h : xs.foldlM (deliverStep c v g) s = .ok a)
    (j : ys.foldlM (deliverStep c v g) t = .ok b)
    (tr : ConvergenceStage k o s t) : ConvergenceStage k o a b := by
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
      exact ih same.2 hr jr (convergenceStage_step room hl jl tr)

/-- A coupled peer can process the entire continuation at the same current slots. -/
private theorem storesCoupled_follow {xs : List (LightClientUpdate p f × Slot)}
    (h : xs.foldlM (deliverStep c v g) s = .ok a) (tr : StoresCoupled o s t) :
    ∃ out, xs.foldlM (deliverStep c v g) t = .ok out ∧ StoresCoupled o a out := by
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

/-- Two periods past the later start, a second store follows the first up to the optimistic header.

With an empty continuation, this holds for the two stores right after the shared updates. -/
theorem lightClientStore_eq_except_optimisticHeader_of_shared_updates {p : Preset} {f : Fork}
    {c : Config} {v : SignatureChecks} {g : Root} {s1 s2 t1 t2 out : LightClientStore p f}
    {shared1 shared2 tail : List (LightClientUpdate p f × Slot)}
    -- The shared updates agree in order, though their current slots may differ.
    (sameUpdates : shared1.map Prod.fst = shared2.map Prod.fst)
    -- The first client, from an arbitrary store, accepts every shared update.
    (sharedOk1 : shared1.foldlM (fun st x => processLightClientUpdate c v st x.1 x.2 g) s1 =
      .ok t1)
    -- The second client, from an arbitrary store, accepts every shared update.
    (sharedOk2 : shared2.foldlM (fun st x => processLightClientUpdate c v st x.1 x.2 g) s2 =
      .ok t2)
    -- The first finalized header ends at least two periods past the later finalized start.
    (advanced : max (computeSyncCommitteePeriodAtSlot p s1.finalizedHeader.beacon.slot).toNat
      (computeSyncCommitteePeriodAtSlot p s2.finalizedHeader.beacon.slot).toNat + 2 ≤
      (computeSyncCommitteePeriodAtSlot p t1.finalizedHeader.beacon.slot).toNat)
    -- The first client then processes a continuation at some current slots.
    (continuationOk1 :
      tail.foldlM (fun st x => processLightClientUpdate c v st x.1 x.2 g) t1 = .ok out) :
    -- The second client processes the continuation at the same current slots.
    ∃ peer, tail.foldlM (fun st x => processLightClientUpdate c v st x.1 x.2 g) t2 = .ok peer ∧
      -- The two results differ at most in the optimistic header.
      out = { peer with optimisticHeader := out.optimisticHeader } := by
  let base := max (finalizedPeriod s1) (finalizedPeriod s2)
  -- The optimistic bound is loose enough to hold for any two starting stores.
  let room := max (base + 2) (max (optimisticPeriod s1) (optimisticPeriod s2))
  have init : ConvergenceStage base room s1 s2 :=
    .inr ⟨.inl ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩, by omega, by omega⟩
  have pair : StoresCoupled room t1 t2 := by
    rcases convergenceStage_foldlM (by omega) sameUpdates sharedOk1 sharedOk2 init with
      good | ⟨stage, _⟩
    · exact good
    · change base + 2 ≤ finalizedPeriod t1 at advanced
      rcases stage with h | h <;> omega
  obtain ⟨peer, processed, eq, _⟩ := storesCoupled_follow continuationOk1 pair
  exact ⟨peer, processed, eq⟩

/-- Clients from bootstraps end equal once the first optimistic header is three periods past. -/
theorem lightClientStore_eq_of_shared_updates {p : Preset} {f : Fork}
    {c : Config} {v : SignatureChecks} {g r1 r2 : Root} {b1 b2 : LightClientBootstrap p f}
    {i1 i2 s1 s2 t1 t2 : LightClientStore p f}
    {history1 history2 : List (LightClientHistoryStep p f)}
    {shared1 shared2 : List (LightClientUpdate p f × Slot)}
    -- The first client starts from its trusted bootstrap root.
    (startOk1 : initializeLightClientStore c r1 b1 = .ok i1)
    -- The second client starts from its own trusted bootstrap root.
    (startOk2 : initializeLightClientStore c r2 b2 = .ok i2)
    -- The first client runs its own history of updates and forced updates.
    (historyOk1 : history1.foldlM (processLightClientHistoryStep c v g) i1 = .ok s1)
    -- The second client runs its own history of updates and forced updates.
    (historyOk2 : history2.foldlM (processLightClientHistoryStep c v g) i2 = .ok s2)
    -- The shared updates agree in order, though their current slots may differ.
    (sameUpdates : shared1.map Prod.fst = shared2.map Prod.fst)
    -- The first client accepts every shared update.
    (sharedOk1 : shared1.foldlM (fun st x => processLightClientUpdate c v st x.1 x.2 g) s1 =
      .ok t1)
    -- The second client accepts every shared update.
    (sharedOk2 : shared2.foldlM (fun st x => processLightClientUpdate c v st x.1 x.2 g) s2 =
      .ok t2)
    -- The first optimistic header ends at least three periods past the later finalized start.
    (advanced : max (computeSyncCommitteePeriodAtSlot p s1.finalizedHeader.beacon.slot).toNat
      (computeSyncCommitteePeriodAtSlot p s2.finalizedHeader.beacon.slot).toNat + 3 ≤
      (computeSyncCommitteePeriodAtSlot p t1.optimisticHeader.beacon.slot).toNat) :
    -- The two stores are equal, optimistic header included.
    t1 = t2 := by
  let base := max (finalizedPeriod s1) (finalizedPeriod s2)
  have l := optimisticPeriod_le_of_bootstrap startOk1 historyOk1
  have r := optimisticPeriod_le_of_bootstrap startOk2 historyOk2
  have init : ConvergenceStage base (base + 2) s1 s2 :=
    .inr ⟨.inl ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩, by omega, by omega⟩
  change base + 3 ≤ optimisticPeriod t1 at advanced
  -- The optimistic headers can differ only while both are at most two periods past.
  rcases convergenceStage_foldlM (Nat.le_refl _) sameUpdates sharedOk1 sharedOk2 init with
    ⟨eq, same | ⟨low, _⟩⟩ | ⟨_, low, _⟩
  · rw [same] at eq
    exact eq
  · change optimisticPeriod t1 ≤ base + 2 at low
    omega
  · omega

end EthLib.Consensus
