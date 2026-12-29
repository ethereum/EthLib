module

public import EthLib.Consensus.Proofs.LightClient.Sync
import EthLib.Consensus.Proofs.LightClient.Accountable
import EthLib.Consensus.Proofs.Time

/-!
# Proofs: one light client update per sync committee period

A processed update teaches a light client at most one new sync committee.

So a run of processed updates from a bootstrap has at least one update per period that it learns.

One update per learned period, taken from the run itself, already reaches every learned committee.

An update that a store of the run accepts is accepted at the replay store of its signature period.

That store checks it against the same committee.

When the store of the run moves its finalized header, the replay store moves to the same header.

Forced updates are outside these theorems: they can learn a committee with fewer than two thirds.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

/-- The latest sync committee period for which a light client store holds a signing committee. -/
def LightClientStore.knownPeriodHorizon {preset : Preset} {fork : Fork}
    (store : LightClientStore preset fork) : Nat :=
  (computeSyncCommitteePeriodAtSlot preset store.finalizedHeader.beacon.slot).toNat +
    store.isNextSyncCommitteeKnown.toNat

/-- Whether an update finalized in a period, with two thirds, carries the next committee. -/
def LightClientUpdate.learnsCommitteeAt {preset : Preset} {fork : Fork}
    (update : LightClientUpdate preset fork) (period : Nat) : Prop :=
  -- The finalized header is in the period, so the committee it carries is that of the next one.
  (computeSyncCommitteePeriodAtSlot preset update.finalizedHeader.beacon.slot).toNat = period ∧
    update.isFinalityUpdate = true ∧
    update.nextSyncCommittee ≠ SyncCommittee.empty preset ∧
    preset.SYNC_COMMITTEE_SIZE.toNat * 2 ≤ update.syncAggregate.participants * 3

open LightClientStore (knownPeriodHorizon)
open LightClientUpdate (learnsCommitteeAt)

section Helpers

variable {p : Preset} {f : Fork} {cfg : Config} {checks : SignatureChecks} {g : Root}
variable {s t a : LightClientStore p f} {v : LightClientUpdate p f} {c : Slot}

-- The sync committee period of a slot, and the period of the finalized header of a store.
private abbrev periodOf (p : Preset) (x : Slot) := (computeSyncCommitteePeriodAtSlot p x).toNat
private abbrev storePeriod (s : LightClientStore p f) := periodOf p s.finalizedHeader.beacon.slot

-- The committee that a store holds for a period: the current one in its own period, else the next.
private def committeeAt (s : LightClientStore p f) (k : Nat) :=
  if k = storePeriod s then s.currentSyncCommittee else s.nextSyncCommittee

private theorem periodOf_mono {x y : Slot} (h : x ≤ y) : periodOf p x ≤ periodOf p y :=
  UInt64.le_iff_toNat_le.mp (computeSyncCommitteePeriodAtSlot_le_of_le h)

-- An accepted update orders the periods of the store, of its headers and of its signature slot.
private theorem update_periods (h : processLightClientUpdate cfg checks s v c g = .ok t) :
    storePeriod s ≤ periodOf p v.attestedHeader.beacon.slot ∧
    periodOf p v.finalizedHeader.beacon.slot ≤ periodOf p v.attestedHeader.beacon.slot ∧
    periodOf p v.attestedHeader.beacon.slot ≤ periodOf p v.signatureSlot ∧
    periodOf p v.signatureSlot ≤ knownPeriodHorizon s := by
  obtain ⟨_, _, _, _, signed, fin, _, sig, rel, _⟩ :=
    validateLightClientUpdate_eq_ok_iff.mp (processLightClientUpdate_eq_ok_iff.mp h).1
  refine ⟨?_, periodOf_mono fin, periodOf_mono (UInt64.le_of_lt signed), ?_⟩
  · rcases rel with newer | first
    · exact periodOf_mono (UInt64.le_of_lt newer)
    · exact Nat.le_of_eq (UInt64.toNat_inj.mpr first.2.2.symm)
  · rcases sig with same | ⟨known, next⟩
    · exact Nat.le_trans (Nat.le_of_eq (UInt64.toNat_inj.mpr same)) (Nat.le_add_right _ _)
    · simp only [knownPeriodHorizon, known, Bool.toNat_true, periodOf, next, Nat.le_refl]

-- Either the committee fields stay put, or the committee of the old horizon becomes current.
private theorem update_committees (h : processLightClientUpdate cfg checks s v c g = .ok t) :
    (storePeriod t = storePeriod s ∧ t.currentSyncCommittee = s.currentSyncCommittee ∧
      t.nextSyncCommittee = s.nextSyncCommittee ∧ ¬learnsCommitteeAt v (knownPeriodHorizon s)) ∨
    (storePeriod t = knownPeriodHorizon s ∧
      t.currentSyncCommittee = committeeAt s (knownPeriodHorizon s) ∧
      t.nextSyncCommittee = v.nextSyncCommittee ∧
      (v.nextSyncCommittee ≠ SyncCommittee.empty p →
        learnsCommitteeAt v (knownPeriodHorizon s))) := by
  obtain ⟨valid, fit, fields⟩ := processLightClientUpdate_eq_ok_iff.mp h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, empty, _⟩ := validateLightClientUpdate_eq_ok_iff.mp valid
  obtain ⟨_, fa, aq, qs⟩ := update_periods h
  let x := v.finalizedHeader.beacon.slot
  let act := p.SYNC_COMMITTEE_SIZE.toNat * 2 ≤ v.syncAggregate.participants * 3 ∧
    (s.finalizedHeader.beacon.slot < x ∨ s.isNextSyncCommitteeKnown = false ∧
      v.isSyncCommitteeUpdate = true ∧ v.isFinalityUpdate = true ∧
      computeSyncCommitteePeriodAtSlot p x =
        computeSyncCommitteePeriodAtSlot p v.attestedHeader.beacon.slot)
  let turn := act ∧ s.isNextSyncCommitteeKnown = true ∧ periodOf p x = storePeriod s + 1
  let write := act ∧ s.isNextSyncCommitteeKnown = false ∨ turn
  have cur : t.currentSyncCommittee =
      if turn then s.nextSyncCommittee else s.currentSyncCommittee :=
    congrArg LightClientStore.currentSyncCommittee fields
  have nxt : t.nextSyncCommittee = if write then v.nextSyncCommittee else s.nextSyncCommittee :=
    congrArg LightClientStore.nextSyncCommittee fields
  have hit : write ↔ act ∧ periodOf p x = knownPeriodHorizon s := by
    cases known : s.isNextSyncCommitteeKnown
    · simp only [known, and_true, Bool.false_eq_true, false_and, and_false, or_false,
        knownPeriodHorizon, Bool.toNat_false, Nat.add_zero, iff_self_and, write, turn]
      exact fun yes => UInt64.toNat_inj.mpr (fit yes known)
    · simp [write, turn, knownPeriodHorizon, known]
  have lower : storePeriod s ≤ storePeriod t :=
    periodOf_mono (processLightClientUpdate_finalizedSlot_le h)
  have upper : periodOf p x ≤ knownPeriodHorizon s := Nat.le_trans fa (Nat.le_trans aq qs)
  have moved (yes : act) : storePeriod t = periodOf p x ∧ v.isFinalityUpdate = true := by
    rcases yes.2 with later | learn
    · have ne := (processLightClientUpdate_finalizedHeader_ne_iff h).mpr ⟨yes.1, later⟩
      refine ⟨?_, processLightClientUpdate_isFinalityUpdate h ne⟩
      rw [storePeriod, processLightClientUpdate_finalizedHeader h, ite_eq_left ⟨yes.1, later⟩]
    · have same : periodOf p x = storePeriod s := UInt64.toNat_inj.mpr (fit yes learn.1)
      refine ⟨?_, learn.2.2.1⟩
      rw [storePeriod, processLightClientUpdate_finalizedHeader h]
      split <;> first | rfl | exact same.symm
  by_cases hw : write
  · obtain ⟨yes, top⟩ := hit.mp hw
    obtain ⟨toX, final⟩ := moved yes
    refine Or.inr ⟨toX.trans top, ?_, nxt.trans (ite_eq_left hw), fun ne => ⟨top, final, ne, yes.1⟩⟩
    rw [cur, committeeAt]
    rcases Bool.eq_false_or_eq_true s.isNextSyncCommitteeKnown with known | known <;>
      simp [turn, yes, known, top, knownPeriodHorizon]
  have noTurn : ¬turn := fun r => hw (.inr r)
  refine Or.inl ⟨?_, cur.trans (ite_eq_right noTurn), nxt.trans (ite_eq_right hw), ?_⟩
  · by_cases yes : act
    · have neq : periodOf p x ≠ knownPeriodHorizon s := fun eq => hw (hit.mpr ⟨yes, eq⟩)
      have toX := (moved yes).1
      have le : knownPeriodHorizon s ≤ storePeriod s + 1 := by
        cases e : s.isNextSyncCommitteeKnown <;> simp [knownPeriodHorizon, e]
      omega
    · rw [storePeriod, processLightClientUpdate_finalizedHeader h,
        ite_eq_right (fun m => yes ⟨m.1, .inl m.2⟩)]
  · rintro ⟨top, final, ne, votes⟩
    refine hw (hit.mpr ⟨⟨votes, ?_⟩, top⟩)
    cases known : s.isNextSyncCommitteeKnown
    · have branch : v.isSyncCommitteeUpdate = true := by simpa using mt empty ne
      have htop : periodOf p v.finalizedHeader.beacon.slot = s.knownPeriodHorizon := top
      have same : periodOf p x = periodOf p v.attestedHeader.beacon.slot :=
        Nat.le_antisymm fa (by
          change periodOf p v.attestedHeader.beacon.slot ≤ periodOf p v.finalizedHeader.beacon.slot
          omega)
      exact .inr ⟨rfl, branch, final, UInt64.toNat_inj.mp same⟩
    · apply Or.inl
      refine UInt64.not_le.mp fun old => ?_
      have le : periodOf p v.finalizedHeader.beacon.slot ≤ storePeriod s := periodOf_mono old
      simp only [knownPeriodHorizon, known, Bool.toNat_true, periodOf, storePeriod] at top le ⊢
      omega

-- An accepted update raises the horizon by at most one, exactly when it learns the committee there.
private theorem update_horizon (h : processLightClientUpdate cfg checks s v c g = .ok t) :
    knownPeriodHorizon s ≤ knownPeriodHorizon t ∧ knownPeriodHorizon t ≤ knownPeriodHorizon s + 1 ∧
    (∀ k, storePeriod t ≤ k → k ≤ knownPeriodHorizon s → committeeAt t k = committeeAt s k) ∧
    (knownPeriodHorizon s < knownPeriodHorizon t ↔ learnsCommitteeAt v (knownPeriodHorizon s)) ∧
    (knownPeriodHorizon s < knownPeriodHorizon t →
      committeeAt t (knownPeriodHorizon s + 1) = v.nextSyncCommittee) := by
  rcases update_committees h with ⟨same, cur, nxt, no⟩ | ⟨top, cur, nxt, yes⟩
  · have eq : knownPeriodHorizon t = knownPeriodHorizon s := by
      simp [knownPeriodHorizon, same, LightClientStore.isNextSyncCommitteeKnown, nxt]
    simp [eq, no, committeeAt, same, cur, nxt]
  have overlap (k) (l : storePeriod t ≤ k) (r : k ≤ knownPeriodHorizon s) :
      committeeAt t k = committeeAt s k := by
    rw [committeeAt, top, show k = knownPeriodHorizon s by omega, ite_eq_left rfl, cur]
  have known : t.isNextSyncCommitteeKnown = true ↔ learnsCommitteeAt v (knownPeriodHorizon s) := by
    simp only [LightClientStore.isNextSyncCommitteeKnown, nxt, bne_iff_ne]
    exact ⟨yes, fun q => q.2.2.1⟩
  rw [← known]
  refine ⟨?_, ?_, overlap, ?_, ?_⟩ <;>
    cases e : t.isNextSyncCommitteeKnown <;> simp [knownPeriodHorizon, top, e, committeeAt, nxt]

-- A store stands in for another at a period: that horizon, no later finalized slot, one committee.
private def agreesAt (a s : LightClientStore p f) (q : Nat) :=
  knownPeriodHorizon a = q ∧ a.finalizedHeader.beacon.slot ≤ s.finalizedHeader.beacon.slot ∧
    committeeAt a q = committeeAt s q

-- A store that stands in at the signature period accepts the update as the original store does.
private theorem update_replays (h : processLightClientUpdate cfg checks s v c g = .ok t)
    -- Replay has reached the signature period without passing the original finalized slot.
    (rep : agreesAt a s (periodOf p v.signatureSlot)) :
    -- The same committee accepts the update and replay preserves strict advances.
    a.signatureCommittee v = s.signatureCommittee v ∧
    ∃ r, processLightClientUpdate cfg checks a v c g = .ok r ∧
      r.finalizedHeader.beacon.slot ≤ t.finalizedHeader.beacon.slot ∧
      (s.finalizedHeader.beacon.slot < t.finalizedHeader.beacon.slot →
        r.finalizedHeader = t.finalizedHeader ∧
        a.finalizedHeader.beacon.slot < r.finalizedHeader.beacon.slot) := by
  obtain ⟨top, le, keys⟩ := rep
  have eq : a.signatureCommittee v = s.signatureCommittee v := by
    delta LightClientStore.signatureCommittee
    simpa only [committeeAt, storePeriod, periodOf, UInt64.toNat_inj] using keys
  obtain ⟨floor, _, _, bound⟩ := update_periods h
  have lows : storePeriod a ≤ storePeriod s := periodOf_mono le
  have pass : validateLightClientUpdate cfg checks a v c g = .ok () := by
    obtain ⟨fork, bits, hdr, time, sign, fin, _, _, rel, check, zero, branch, root, hash, ok⟩ :=
      validateLightClientUpdate_eq_ok_iff.mp (processLightClientUpdate_eq_ok_iff.mp h).1
    refine validateLightClientUpdate_eq_ok_iff.mpr ⟨fork, bits, hdr, time, sign, fin, ?_, ?_, ?_,
      check, zero, ?_, root, hash, by rw [eq, ok]⟩
    · intro known
      simp only [knownPeriodHorizon, known, Bool.toNat_true] at top
      exact top.symm ▸ UInt64.toNat_lt (computeSyncCommitteePeriodAtSlot p v.signatureSlot)
    · cases known : a.isNextSyncCommitteeKnown <;>
        simp only [knownPeriodHorizon, known, Bool.toNat_true, Bool.toNat_false,
          Nat.add_zero] at top
      · exact .inl (UInt64.toNat_inj.mp top.symm)
      · exact .inr ⟨rfl, top.symm⟩
    · rcases rel with fresh | ⟨none, carries, _⟩
      · exact .inl (UInt64.lt_of_le_of_lt le fresh)
      by_cases later : a.finalizedHeader.beacon.slot < v.attestedHeader.beacon.slot
      · exact .inl later
      have back : periodOf p v.attestedHeader.beacon.slot ≤ storePeriod a :=
        periodOf_mono (UInt64.not_lt.mp later)
      have sameA := Nat.le_antisymm back (Nat.le_trans lows floor)
      refine .inr ⟨?_, carries, UInt64.toNat_inj.mp sameA⟩
      simp only [knownPeriodHorizon, none, Bool.toNat_false, Nat.add_zero] at bound
      cases known : a.isNextSyncCommitteeKnown <;>
        simp only [knownPeriodHorizon, known, Bool.toNat_false, Nat.add_zero, Bool.toNat_true,
          Bool.true_eq_false] at top ⊢
      have hge : (computeSyncCommitteePeriodAtSlot p s.finalizedHeader.beacon.slot).toNat ≤
          (computeSyncCommitteePeriodAtSlot p a.finalizedHeader.beacon.slot).toNat :=
        Nat.le_trans floor back
      change (computeSyncCommitteePeriodAtSlot p v.signatureSlot).toNat ≤ _ at bound
      change _ = (computeSyncCommitteePeriodAtSlot p v.signatureSlot).toNat at top
      omega
    · intro carries
      refine ⟨?_, (branch carries).2⟩
      intro known same
      have att : periodOf p v.attestedHeader.beacon.slot = storePeriod a :=
        UInt64.toNat_inj.mpr same
      have equal : storePeriod a = storePeriod s := by omega
      have q : periodOf p v.signatureSlot = storePeriod s + 1 := by
        simpa [knownPeriodHorizon, known, equal] using top.symm
      have next : s.isNextSyncCommitteeKnown = true := by
        cases e : s.isNextSyncCommitteeKnown <;>
          simp only [knownPeriodHorizon, e, Bool.toNat_false, Nat.add_zero, Bool.false_eq_true,
            Bool.toNat_true] at bound ⊢
        have hq : (computeSyncCommitteePeriodAtSlot p v.signatureSlot).toNat =
            (computeSyncCommitteePeriodAtSlot p s.finalizedHeader.beacon.slot).toNat + 1 := q
        change (computeSyncCommitteePeriodAtSlot p v.signatureSlot).toNat ≤ _ at bound
        omega
      simp only [committeeAt, q, equal, Nat.succ_ne_self, ↓reduceIte] at keys
      exact ((branch carries).1 next (UInt64.toNat_inj.mp (att.trans equal))).trans keys.symm
  rw [← map_processLightClientUpdate_eq_validateLightClientUpdate, Base.map_ok_iff] at pass
  obtain ⟨r, hr, _⟩ := pass
  refine ⟨eq, r, hr, ?_⟩
  rw [processLightClientUpdate_finalizedHeader h, processLightClientUpdate_finalizedHeader hr]
  simp only [gt_iff_lt, ge_iff_le, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at le ⊢
  split <;> split <;> simp only [Std.le_refl, true_and, Nat.lt_irrefl, IsEmpty.forall_iff,
    and_true, and_false, imp_false, Nat.not_lt] <;> omega

-- A bootstrap store does not know its next committee, so its horizon is its own period.
private theorem initializeLightClientStore_knownPeriodHorizon {root : Root}
    {boot : LightClientBootstrap p f} (init : initializeLightClientStore cfg root boot = .ok s) :
    knownPeriodHorizon s = periodOf p boot.header.beacon.slot := by
  obtain ⟨-, -, -, -, -, -, -, rfl⟩ := initializeLightClientStore_eq_ok_iff.mp init
  simp [knownPeriodHorizon, LightClientStore.isNextSyncCommitteeKnown]

-- A monotone sequence has, for each `k` from its start, a last index at which it is at most `k`.
private theorem exists_crossing (F : Nat → Nat) (n : Nat) (inc : ∀ i < n, F i ≤ F (i + 1)) :
    ∃ crossing : Nat → Nat, ∀ k, F 0 ≤ k → ∀ i ≤ n, crossing k < i ↔ k < F i := by
  apply Classical.axiomOfChoice (r := fun k j : Nat => F 0 ≤ k → ∀ i ≤ n, j < i ↔ k < F i)
  intro k
  suffices ∃ j ≤ n, F 0 ≤ k → ∀ i ≤ n, j < i ↔ k < F i from this.imp fun _ h => h.2
  induction n with
  | zero => exact ⟨0, Nat.le_refl _, fun h i hi => by simp [Nat.eq_zero_of_le_zero hi, h]⟩
  | succ n ih =>
    obtain ⟨j, hj, cut⟩ := ih fun i h => inc i (by omega)
    refine ⟨if k < F (n + 1) then j else n + 1, by split <;> omega, fun l i hi => ?_⟩
    by_cases last : i = n + 1
    · subst i
      split <;> omega
    have here := cut l i (by omega)
    have prev := cut l n (Nat.le_refl _)
    have := inc n (by omega)
    split <;> omega

end Helpers

/-- After a number of processed updates, the period horizon has grown by at most that number. -/
theorem knownPeriodHorizon_le_add_steps
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks} {genesis : Root}
    (stores : Nat → LightClientStore preset fork) (steps : Nat)
    -- Every step succeeds for some update and clock slot.
    (run : ∀ j < steps, ∃ update clock,
      processLightClientUpdate config checks (stores j) update clock genesis =
        .ok (stores (j + 1))) :
    -- After `steps` updates, the horizon has grown by at most `steps`.
    (stores steps).knownPeriodHorizon ≤ (stores 0).knownPeriodHorizon + steps := by
  induction steps with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    obtain ⟨u, c, h⟩ := run m (Nat.lt_succ_self m)
    exact Nat.le_trans (update_horizon h).2.1
      (Nat.succ_le_succ (ih fun j hj => run j (Nat.lt_succ_of_lt hj)))

/-- The horizon passes `k` exactly when an earlier update finalized in `k` brought a committee. -/
theorem lt_knownPeriodHorizon_iff
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {trusted genesis : Root} {boot : LightClientBootstrap preset fork}
    (stores : Nat → LightClientStore preset fork)
    (updates : Nat → LightClientUpdate preset fork)
    (clocks : Nat → Slot) (n : Nat)
    -- The bootstrap initializes the first store.
    (init : initializeLightClientStore config trusted boot = .ok (stores 0))
    -- Each update succeeds at its own clock slot.
    (run : ∀ i < n, processLightClientUpdate config checks (stores i) (updates i) (clocks i)
      genesis = .ok (stores (i + 1)))
    -- The step index lies within the run.
    {i k : Nat} (hi : i ≤ n)
    -- The period is at or after the bootstrap period.
    (hk : (computeSyncCommitteePeriodAtSlot preset boot.header.beacon.slot).toNat ≤ k) :
    -- The horizon at step `i` is above `k` exactly when an earlier update finalized in `k`,
    -- with two thirds, carried the next committee.
    k < (stores i).knownPeriodHorizon ↔ ∃ j < i, (updates j).learnsCommitteeAt k := by
  have start := initializeLightClientStore_knownPeriodHorizon init
  induction i with
  | zero => simp [start, Nat.not_lt_of_ge hk]
  | succ i ih =>
    have h := run i hi
    obtain ⟨up, _, _, gain, _⟩ := update_horizon h
    specialize ih (Nat.le_of_lt hi)
    constructor
    · intro passed
      by_cases old : k < (stores i).knownPeriodHorizon
      · exact (ih.mp old).imp fun _ w => ⟨Nat.lt_succ_of_lt w.1, w.2⟩
      have eq : k = (stores i).knownPeriodHorizon := by omega
      exact ⟨i, Nat.lt_succ_self _, eq.symm ▸ gain.mp (by omega)⟩
    · rintro ⟨j, hj, yes⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
      · exact Nat.lt_of_lt_of_le (ih.mpr ⟨j, lt, yes⟩) up
      obtain ⟨_, fa, aq, qs⟩ := update_periods h
      have eq : periodOf preset (updates j).finalizedHeader.beacon.slot = k :=
        yes.1
      have rise : k = (stores j).knownPeriodHorizon →
          (stores j).knownPeriodHorizon < (stores (j + 1)).knownPeriodHorizon :=
        fun e => gain.mpr (e ▸ yes)
      omega

/-- From a bootstrap, one update per learned period replays every update that the run accepts. -/
theorem exists_lightClient_replay_one_update_per_period
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {trusted genesis : Root} {boot : LightClientBootstrap preset fork}
    (stores : Nat → LightClientStore preset fork)
    (updates : Nat → LightClientUpdate preset fork)
    (clocks : Nat → Slot) (n : Nat)
    -- The bootstrap initializes the first store.
    (init : initializeLightClientStore config trusted boot = .ok (stores 0))
    -- Each update succeeds at its own clock slot.
    (run : ∀ i < n, processLightClientUpdate config checks (stores i) (updates i) (clocks i)
      genesis = .ok (stores (i + 1))) :
    -- Let `b` be the bootstrap sync committee period.
    let b := (computeSyncCommitteePeriodAtSlot preset boot.header.beacon.slot).toNat
    -- There are a step `crossing k` of the run for each period `k`, and a replay store per period.
    --
    -- The replay store of the bootstrap period is the bootstrap store.
    ∃ (crossing : Nat → Nat) (replay : Nat → LightClientStore preset fork), replay b = stores 0 ∧
      -- For each period `k` from the bootstrap period up to below the final horizon:
      (∀ k, b ≤ k → k < (stores n).knownPeriodHorizon →
        -- the step `crossing k` is the one where the horizon of the run passes `k`;
        (∀ i ≤ n, crossing k < i ↔ k < (stores i).knownPeriodHorizon) ∧
        -- its update and clock take the replay store of `k` to that of `k + 1`;
        processLightClientUpdate config checks (replay k) (updates (crossing k))
          (clocks (crossing k)) genesis = .ok (replay (k + 1)) ∧
        -- and the replay store of `k + 1` has horizon `k + 1`.
        (replay (k + 1)).knownPeriodHorizon = k + 1) ∧
      -- An update that the store at step `i` accepts, with signature period `q`:
      ∀ i ≤ n, ∀ update clock next,
        processLightClientUpdate config checks (stores i) update clock genesis = .ok next →
        let q := (computeSyncCommitteePeriodAtSlot preset update.signatureSlot).toNat
        -- has `q` between the bootstrap period and the horizon of that store;
        b ≤ q ∧ q ≤ (stores i).knownPeriodHorizon ∧
        -- the replay store of `q` has horizon `q` and the same signing committee for it;
        (replay q).knownPeriodHorizon = q ∧
        (replay q).signatureCommittee update = (stores i).signatureCommittee update ∧
        -- and that replay store accepts it at the same clock.
        ∃ replayNext,
          processLightClientUpdate config checks (replay q) update clock genesis = .ok replayNext ∧
          -- When the run's store moves its finalized header, the replay moves to the same header.
          ((stores i).finalizedHeader.beacon.slot < next.finalizedHeader.beacon.slot →
            replayNext.finalizedHeader = next.finalizedHeader ∧
            (replay q).finalizedHeader.beacon.slot < replayNext.finalizedHeader.beacon.slot) := by
  let b := (computeSyncCommitteePeriodAtSlot preset boot.header.beacon.slot).toNat
  have base : storePeriod (stores 0) = b := by
    rw [storePeriod, (initializeLightClientStore_headers init).1]
  have start : knownPeriodHorizon (stores 0) = b :=
    initializeLightClientStore_knownPeriodHorizon init
  obtain ⟨crossing, cut⟩ := exists_crossing (fun i => knownPeriodHorizon (stores i)) n
    fun i l => (update_horizon (run i l)).1
  rw [start] at cut
  let replayCall k a :=
    processLightClientUpdate config checks a (updates (crossing k)) (clocks (crossing k)) genesis
  let replay (k : Nat) := Nat.rec (motive := fun _ => LightClientStore preset fork) (stores 0)
    (fun i a => (replayCall (b + i) a).toOption.getD a) (k - b)
  have replayStart : replay b = stores 0 := by
    simp only [replay, Nat.sub_self]
    rfl
  have replayAdvance (i) (hi : i < n) (k) (bk : b ≤ k)
      (atTop : knownPeriodHorizon (stores i) = k)
      (gain : k < knownPeriodHorizon (stores (i + 1))) (rep : agreesAt (replay k) (stores i) k) :
      replayCall k (replay k) = .ok (replay (k + 1)) ∧
        agreesAt (replay (k + 1)) (stores (i + 1)) (k + 1) := by
    have here := cut k bk i (by omega)
    have after := (cut k bk (i + 1) hi).mpr gain
    have index : crossing k = i := by omega
    have h := run i hi
    obtain ⟨_, _, _, iff, keys⟩ := update_horizon h
    rw [atTop] at iff keys
    have yes := iff.mp gain
    obtain ⟨_, fa, aq, qs⟩ := update_periods h
    have eq : periodOf preset (updates i).finalizedHeader.beacon.slot = k := yes.1
    have sig : periodOf preset (updates i).signatureSlot = k := by omega
    obtain ⟨_, r, hr, le, _⟩ := update_replays h (a := replay k) (sig.symm ▸ rep)
    have done : replayCall k (replay k) = .ok r := by simpa only [replayCall, index] using hr
    have next : replay (k + 1) = r := by
      change replay k.succ = r
      simp only [replay, Nat.succ_sub bk, Nat.add_sub_of_le bk]
      change (replayCall k (replay k)).toOption.getD (replay k) = r
      rw [done]
      rfl
    obtain ⟨_, bound, _, add, same⟩ := update_horizon hr
    rw [rep.1] at bound add same
    have grows := add.mpr yes
    rw [next]
    exact ⟨done, Nat.le_antisymm bound grows, le, (same grows).trans (keys gain).symm⟩
  have replayAgrees (i) (hi : i ≤ n) : b ≤ storePeriod (stores i) ∧
      ∀ q, storePeriod (stores i) ≤ q → q ≤ knownPeriodHorizon (stores i) →
        agreesAt (replay q) (stores i) q := by
    induction i with
    | zero =>
      refine ⟨Nat.le_of_eq base.symm, fun q l r => ?_⟩
      rw [show q = b by omega, replayStart]
      exact ⟨start, UInt64.le_refl _, rfl⟩
    | succ i ih =>
      obtain ⟨floor, old⟩ := ih (by omega)
      have le := processLightClientUpdate_finalizedSlot_le (run i hi)
      have lowLe : storePeriod (stores i) ≤ storePeriod (stores (i + 1)) := periodOf_mono le
      obtain ⟨_, cap, overlap, _⟩ := update_horizon (run i hi)
      refine ⟨Nat.le_trans floor lowLe, fun q l r => ?_⟩
      by_cases kept : q ≤ knownPeriodHorizon (stores i)
      · obtain ⟨top, slot, keyEq⟩ := old q (by omega) kept
        exact ⟨top, UInt64.le_trans slot le, keyEq.trans (overlap q l kept).symm⟩
      have bound : storePeriod (stores i) ≤ knownPeriodHorizon (stores i) := Nat.le_add_right _ _
      rw [show q = knownPeriodHorizon (stores i) + 1 by omega]
      exact (replayAdvance i hi _ (by omega) rfl (by omega)
        (old _ bound (Nat.le_refl _))).2
  refine ⟨crossing, replay, replayStart, ?_, ?_⟩
  · intro k bk lt
    have j := (cut k bk n (Nat.le_refl _)).mpr lt
    have before := cut k bk (crossing k) (by omega)
    have after := (cut k bk (crossing k + 1) j).mp (Nat.lt_succ_self _)
    have cap := (update_horizon (run (crossing k) j)).2.1
    have atTop : knownPeriodHorizon (stores (crossing k)) = k := by omega
    have le : storePeriod (stores (crossing k)) ≤ knownPeriodHorizon (stores (crossing k)) :=
      Nat.le_add_right _ _
    have rep := (replayAgrees (crossing k) (by omega)).2 k (by omega) (by omega)
    obtain ⟨done, post⟩ := replayAdvance _ j k bk atTop after rep
    exact ⟨cut k bk, done, post.1⟩
  · intro i hi v c t h
    obtain ⟨l, _, r, bound⟩ := update_periods h
    obtain ⟨floor, all⟩ := replayAgrees i hi
    have rep := all _ (Nat.le_trans l r) bound
    obtain ⟨eq, out, ok, _, moved⟩ := update_replays h rep
    exact ⟨Nat.le_trans floor (Nat.le_trans l r), bound, rep.1, eq, out, ok, moved⟩

end EthLib.Consensus
