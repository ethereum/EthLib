module

public import EthLib.Consensus.Proofs.LightClient.Sync
import EthLib.Consensus.Proofs.LightClient.Accountable
import EthLib.Consensus.Proofs.Time

/-!
# Proofs: shortest light client replay per sync committee period

Every run of light client updates has a shortest replay with one update per learned period.

The replay keeps every query's signing committee and preserves every strict finality advance.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

/-- The latest sync committee period for which a light client store holds a signing committee. -/
def LightClientStore.knownPeriodHorizon {preset : Preset} {fork : Fork}
    (store : LightClientStore preset fork) : Nat :=
  (computeSyncCommitteePeriodAtSlot preset store.finalizedHeader.beacon.slot).toNat +
    store.isNextSyncCommitteeKnown.toNat

/-- Whether an update learnsCommitteeAt a new sync committee at period `k`. -/
def LightClientUpdate.learnsCommitteeAt {preset : Preset} {fork : Fork}
    (update : LightClientUpdate preset fork) (k : Nat) : Prop :=
  (computeSyncCommitteePeriodAtSlot preset update.finalizedHeader.beacon.slot).toNat = k ∧
    update.isFinalityUpdate = true ∧
    update.nextSyncCommittee ≠ SyncCommittee.empty preset ∧
    preset.SYNC_COMMITTEE_SIZE.toNat * 2 ≤ update.syncAggregate.participants * 3

open LightClientStore (knownPeriodHorizon)
open LightClientUpdate (learnsCommitteeAt)

section Helpers

variable {p : Preset} {f : Fork} {cfg : Config} {checks : SignatureChecks} {g : Root}
variable {s t a : LightClientStore p f} {v : LightClientUpdate p f} {c : Slot}

private abbrev period (p : Preset) (x : Slot) := (computeSyncCommitteePeriodAtSlot p x).toNat
private abbrev low (s : LightClientStore p f) := period p s.finalizedHeader.beacon.slot

private def key (s : LightClientStore p f) (k : Nat) :=
  if k = low s then s.currentSyncCommittee else s.nextSyncCommittee


private theorem mono {x y : Slot} (h : x ≤ y) : period p x ≤ period p y :=
  UInt64.le_iff_toNat_le.mp (computeSyncCommitteePeriodAtSlot_le_of_le h)

private theorem window (h : processLightClientUpdate cfg checks s v c g = .ok t) :
    low s ≤ period p v.attestedHeader.beacon.slot ∧
    period p v.finalizedHeader.beacon.slot ≤ period p v.attestedHeader.beacon.slot ∧
    period p v.attestedHeader.beacon.slot ≤ period p v.signatureSlot ∧
    period p v.signatureSlot ≤ knownPeriodHorizon s := by
  obtain ⟨_, _, _, _, signed, fin, _, sig, rel, _⟩ :=
    validateLightClientUpdate_eq_ok_iff.mp (processLightClientUpdate_eq_ok_iff.mp h).1
  refine ⟨?_, mono fin, mono (UInt64.le_of_lt signed), ?_⟩
  · rcases rel with newer | first
    · exact mono (UInt64.le_of_lt newer)
    · exact Nat.le_of_eq (UInt64.toNat_inj.mpr first.2.2.symm)
  · rcases sig with same | ⟨known, next⟩
    · exact Nat.le_trans (Nat.le_of_eq (UInt64.toNat_inj.mpr same)) (Nat.le_add_right _ _)
    · simp only [knownPeriodHorizon, known, Bool.toNat_true, period, next, Nat.le_refl]

-- Either the committee fields stay put, or the old top becomes current.
private theorem effect (h : processLightClientUpdate cfg checks s v c g = .ok t) :
    (low t = low s ∧ t.currentSyncCommittee = s.currentSyncCommittee ∧
      t.nextSyncCommittee = s.nextSyncCommittee ∧ ¬learnsCommitteeAt v (knownPeriodHorizon s)) ∨
    (low t = knownPeriodHorizon s ∧ t.currentSyncCommittee = key s (knownPeriodHorizon s) ∧
      t.nextSyncCommittee = v.nextSyncCommittee ∧
      (v.nextSyncCommittee ≠ SyncCommittee.empty p →
        learnsCommitteeAt v (knownPeriodHorizon s))) := by
  obtain ⟨valid, fit, fields⟩ := processLightClientUpdate_eq_ok_iff.mp h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, empty, _⟩ := validateLightClientUpdate_eq_ok_iff.mp valid
  obtain ⟨_, fa, aq, qs⟩ := window h
  let x := v.finalizedHeader.beacon.slot
  let act := p.SYNC_COMMITTEE_SIZE.toNat * 2 ≤ v.syncAggregate.participants * 3 ∧
    (s.finalizedHeader.beacon.slot < x ∨ s.isNextSyncCommitteeKnown = false ∧
      v.isSyncCommitteeUpdate = true ∧ v.isFinalityUpdate = true ∧
      computeSyncCommitteePeriodAtSlot p x =
        computeSyncCommitteePeriodAtSlot p v.attestedHeader.beacon.slot)
  let turn := act ∧ s.isNextSyncCommitteeKnown = true ∧ period p x = low s + 1
  let write := act ∧ s.isNextSyncCommitteeKnown = false ∨ turn
  have cur : t.currentSyncCommittee =
      if turn then s.nextSyncCommittee else s.currentSyncCommittee :=
    congrArg LightClientStore.currentSyncCommittee fields
  have nxt : t.nextSyncCommittee = if write then v.nextSyncCommittee else s.nextSyncCommittee :=
    congrArg LightClientStore.nextSyncCommittee fields
  have hit : write ↔ act ∧ period p x = knownPeriodHorizon s := by
    cases known : s.isNextSyncCommitteeKnown
    · simp [write, turn, knownPeriodHorizon, known]
      exact fun yes => UInt64.toNat_inj.mpr (fit yes known)
    · simp [write, turn, knownPeriodHorizon, known]
  have lower : low s ≤ low t := mono (processLightClientUpdate_finalizedSlot_le h)
  have upper : period p x ≤ knownPeriodHorizon s := Nat.le_trans fa (Nat.le_trans aq qs)
  have moved (yes : act) : low t = period p x ∧ v.isFinalityUpdate = true := by
    rcases yes.2 with later | learn
    · have ne := (processLightClientUpdate_finalizedHeader_ne_iff h).mpr ⟨yes.1, later⟩
      refine ⟨?_, processLightClientUpdate_isFinalityUpdate h ne⟩
      rw [low, processLightClientUpdate_finalizedHeader h, ite_eq_left ⟨yes.1, later⟩]
    · have same : period p x = low s := UInt64.toNat_inj.mpr (fit yes learn.1)
      refine ⟨?_, learn.2.2.1⟩
      rw [low, processLightClientUpdate_finalizedHeader h]
      split <;> first | rfl | exact same.symm
  by_cases hw : write
  · obtain ⟨yes, top⟩ := hit.mp hw
    obtain ⟨toX, final⟩ := moved yes
    refine Or.inr ⟨toX.trans top, ?_, nxt.trans (ite_eq_left hw), fun ne => ⟨top, final, ne, yes.1⟩⟩
    rw [cur, key]
    rcases Bool.eq_false_or_eq_true s.isNextSyncCommitteeKnown with known | known <;>
      simp [turn, yes, known, top, knownPeriodHorizon]
  have noTurn : ¬turn := fun r => hw (.inr r)
  refine Or.inl ⟨?_, cur.trans (ite_eq_right noTurn), nxt.trans (ite_eq_right hw), ?_⟩
  · by_cases yes : act
    · have neq : period p x ≠ knownPeriodHorizon s := fun eq => hw (hit.mpr ⟨yes, eq⟩)
      have toX := (moved yes).1
      have le : knownPeriodHorizon s ≤ low s + 1 := by
        cases e : s.isNextSyncCommitteeKnown <;> simp [knownPeriodHorizon, e]
      omega
    · rw [low, processLightClientUpdate_finalizedHeader h,
        ite_eq_right (fun m => yes ⟨m.1, .inl m.2⟩)]
  · rintro ⟨top, final, ne, votes⟩
    refine hw (hit.mpr ⟨⟨votes, ?_⟩, top⟩)
    cases known : s.isNextSyncCommitteeKnown
    · have branch : v.isSyncCommitteeUpdate = true := by simpa using mt empty ne
      have htop : period p v.finalizedHeader.beacon.slot = s.knownPeriodHorizon := top
      have same : period p x = period p v.attestedHeader.beacon.slot :=
        Nat.le_antisymm fa (by
          change period p v.attestedHeader.beacon.slot ≤ period p v.finalizedHeader.beacon.slot
          omega)
      exact .inr ⟨rfl, branch, final, UInt64.toNat_inj.mp same⟩
    · apply Or.inl
      refine UInt64.not_le.mp fun old => ?_
      have le : period p v.finalizedHeader.beacon.slot ≤ low s := mono old
      simp [knownPeriodHorizon, known, low, period] at top le ⊢
      omega

private theorem step (h : processLightClientUpdate cfg checks s v c g = .ok t) :
    knownPeriodHorizon s ≤ knownPeriodHorizon t ∧ knownPeriodHorizon t ≤ knownPeriodHorizon s + 1 ∧
    (∀ k, low t ≤ k → k ≤ knownPeriodHorizon s → key t k = key s k) ∧
    (knownPeriodHorizon s < knownPeriodHorizon t ↔ learnsCommitteeAt v (knownPeriodHorizon s)) ∧
    (knownPeriodHorizon s < knownPeriodHorizon t →
      key t (knownPeriodHorizon s + 1) = v.nextSyncCommittee) := by
  rcases effect h with ⟨same, cur, nxt, no⟩ | ⟨top, cur, nxt, yes⟩
  · have eq : knownPeriodHorizon t = knownPeriodHorizon s := by
      simp [knownPeriodHorizon, same, LightClientStore.isNextSyncCommitteeKnown, nxt]
    simp [eq, no, key, same, cur, nxt]
  have overlap (k) (l : low t ≤ k) (r : k ≤ knownPeriodHorizon s) : key t k = key s k := by
    rw [key, top, show k = knownPeriodHorizon s by omega, ite_eq_left rfl, cur]
  have known : t.isNextSyncCommitteeKnown = true ↔ learnsCommitteeAt v (knownPeriodHorizon s) := by
    simp only [LightClientStore.isNextSyncCommitteeKnown, nxt, bne_iff_ne]
    exact ⟨yes, fun q => q.2.2.1⟩
  rw [← known]
  refine ⟨?_, ?_, overlap, ?_, ?_⟩ <;>
    cases e : t.isNextSyncCommitteeKnown <;> simp [knownPeriodHorizon, top, e, key, nxt]

private def represents (a s : LightClientStore p f) (q : Nat) :=
  knownPeriodHorizon a = q ∧ a.finalizedHeader.beacon.slot ≤ s.finalizedHeader.beacon.slot ∧
    key a q = key s q

private theorem transfer (h : processLightClientUpdate cfg checks s v c g = .ok t)
    -- Replay has reached the signature period without passing the original finalized slot.
    (rep : represents a s (period p v.signatureSlot)) :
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
    simpa only [key, low, period, UInt64.toNat_inj] using keys
  obtain ⟨floor, _, _, bound⟩ := window h
  have lows : low a ≤ low s := mono le
  have pass : validateLightClientUpdate cfg checks a v c g = .ok () := by
    obtain ⟨fork, bits, hdr, time, sign, fin, _, _, rel, check, zero, branch, root, hash, ok⟩ :=
      validateLightClientUpdate_eq_ok_iff.mp (processLightClientUpdate_eq_ok_iff.mp h).1
    refine validateLightClientUpdate_eq_ok_iff.mpr ⟨fork, bits, hdr, time, sign, fin, ?_, ?_, ?_,
      check, zero, ?_, root, hash, by rw [eq, ok]⟩
    · intro known
      simp [knownPeriodHorizon, known] at top
      exact top.symm ▸ UInt64.toNat_lt (computeSyncCommitteePeriodAtSlot p v.signatureSlot)
    · cases known : a.isNextSyncCommitteeKnown <;> simp [knownPeriodHorizon, known] at top
      · exact .inl (UInt64.toNat_inj.mp top.symm)
      · exact .inr ⟨rfl, top.symm⟩
    · rcases rel with fresh | ⟨none, carries, _⟩
      · exact .inl (UInt64.lt_of_le_of_lt le fresh)
      by_cases later : a.finalizedHeader.beacon.slot < v.attestedHeader.beacon.slot
      · exact .inl later
      have back : period p v.attestedHeader.beacon.slot ≤ low a := mono (UInt64.not_lt.mp later)
      have sameA := Nat.le_antisymm back (Nat.le_trans lows floor)
      refine .inr ⟨?_, carries, UInt64.toNat_inj.mp sameA⟩
      simp [knownPeriodHorizon, none] at bound
      cases known : a.isNextSyncCommitteeKnown <;>
        simp [knownPeriodHorizon, known] at top ⊢
      have hge : (computeSyncCommitteePeriodAtSlot p s.finalizedHeader.beacon.slot).toNat ≤
          (computeSyncCommitteePeriodAtSlot p a.finalizedHeader.beacon.slot).toNat :=
        Nat.le_trans floor back
      change (computeSyncCommitteePeriodAtSlot p v.signatureSlot).toNat ≤ _ at bound
      change _ = (computeSyncCommitteePeriodAtSlot p v.signatureSlot).toNat at top
      omega
    · intro carries
      refine ⟨?_, (branch carries).2⟩
      intro known same
      have att : period p v.attestedHeader.beacon.slot = low a := UInt64.toNat_inj.mpr same
      have equal : low a = low s := by omega
      have q : period p v.signatureSlot = low s + 1 := by
        simpa [knownPeriodHorizon, known, equal] using top.symm
      have next : s.isNextSyncCommitteeKnown = true := by
        cases e : s.isNextSyncCommitteeKnown <;>
          simp [knownPeriodHorizon, e] at bound ⊢
        have hq : (computeSyncCommitteePeriodAtSlot p v.signatureSlot).toNat =
            (computeSyncCommitteePeriodAtSlot p s.finalizedHeader.beacon.slot).toNat + 1 := q
        change (computeSyncCommitteePeriodAtSlot p v.signatureSlot).toNat ≤ _ at bound
        omega
      simp [key, q, equal] at keys
      exact ((branch carries).1 next (UInt64.toNat_inj.mp (att.trans equal))).trans keys.symm
  rw [← map_processLightClientUpdate_eq_validateLightClientUpdate, Base.map_ok_iff] at pass
  obtain ⟨r, hr, _⟩ := pass
  refine ⟨eq, r, hr, ?_⟩
  rw [processLightClientUpdate_finalizedHeader h, processLightClientUpdate_finalizedHeader hr]
  simp only [gt_iff_lt, ge_iff_le, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at le ⊢
  split <;> split <;> simp <;> omega

private theorem initial {root : Root} {boot : LightClientBootstrap p f}
    (h : initializeLightClientStore cfg root boot = .ok s) : knownPeriodHorizon s = low s := by
  delta initializeLightClientStore at h
  simp only [Base.bind_ok_iff, pure, Except.pure, Except.ok.injEq] at h
  repeat' obtain ⟨_, _, h⟩ := h
  simp [knownPeriodHorizon, LightClientStore.isNextSyncCommitteeKnown, low, period]

-- The cut is the last prefix that has not passed k.
private theorem cuts (F : Nat → Nat) (n : Nat) (inc : ∀ i < n, F i ≤ F (i + 1)) :
    ∃ J : Nat → Nat, ∀ k, F 0 ≤ k → ∀ i ≤ n, J k < i ↔ k < F i := by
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

/-- Initializing a light client store sets its period horizon to the bootstrap slot's period. -/
theorem initializeLightClientStore_knownPeriodHorizon
    {preset : Preset} {fork : Fork} {config : Config} {trusted : Root}
    {boot : LightClientBootstrap preset fork} {store : LightClientStore preset fork}
    -- The bootstrap initializes the store.
    (init : initializeLightClientStore config trusted boot = .ok store) :
    -- The store's horizon equals the bootstrap header's sync committee period.
    store.knownPeriodHorizon =
      (computeSyncCommitteePeriodAtSlot preset boot.header.beacon.slot).toNat :=
  (initial init).trans (by rw [low, (initializeLightClientStore_headers init).1])

/-- No sequence of light client updates raises the period horizon by more than one per call. -/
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
    exact Nat.le_trans (step h).2.1 (Nat.succ_le_succ (ih fun j hj => run j (Nat.lt_succ_of_lt hj)))

/-- Along a light client run, the horizon passes period `k` iff an earlier update learned it. -/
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
    -- The horizon at step `i` is strictly above `k` iff some earlier update learned period `k`.
    k < (stores i).knownPeriodHorizon ↔ ∃ j < i, (updates j).learnsCommitteeAt k := by
  have start := initializeLightClientStore_knownPeriodHorizon init
  induction i with
  | zero => simp [start, Nat.not_lt_of_ge hk]
  | succ i ih =>
    have h := run i hi
    obtain ⟨up, _, _, gain, _⟩ := step h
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
      obtain ⟨_, fa, aq, qs⟩ := window h
      have eq : period preset (updates j).finalizedHeader.beacon.slot = k :=
        yes.1
      have rise : k = (stores j).knownPeriodHorizon →
          (stores j).knownPeriodHorizon < (stores (j + 1)).knownPeriodHorizon :=
        fun e => gain.mpr (e ▸ yes)
      omega

/-- One update per learned period gives a shortest replay preserving strict finality advances. -/
theorem exists_shortest_lightClient_replay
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
    -- There exist first-crossing indices `J` and replay stores `R` starting from the bootstrap.
    ∃ (J : Nat → Nat) (R : Nat → LightClientStore preset fork), R b = stores 0 ∧
      -- Each period crossing up to the final horizon is realized by one replay update.
      (∀ k, b ≤ k → k < (stores n).knownPeriodHorizon →
        J k < n ∧ (∀ i ≤ n, J k < i ↔ k < (stores i).knownPeriodHorizon) ∧
        processLightClientUpdate config checks (R k) (updates (J k)) (clocks (J k)) genesis =
          .ok (R (k + 1)) ∧ (R (k + 1)).knownPeriodHorizon = k + 1) ∧
      -- Every query accepted at step `i` transfers to `R q`, preserving strict finality advances.
      ∀ i ≤ n, ∀ update clock next,
        processLightClientUpdate config checks (stores i) update clock genesis = .ok next →
        let q := (computeSyncCommitteePeriodAtSlot preset update.signatureSlot).toNat
        b ≤ q ∧ q ≤ (stores i).knownPeriodHorizon ∧ (R q).knownPeriodHorizon = q ∧
        (R q).signatureCommittee update = (stores i).signatureCommittee update ∧
        ∃ replayNext,
          processLightClientUpdate config checks (R q) update clock genesis = .ok replayNext ∧
          ((stores i).finalizedHeader.beacon.slot < next.finalizedHeader.beacon.slot →
            replayNext.finalizedHeader = next.finalizedHeader ∧
            (R q).finalizedHeader.beacon.slot < replayNext.finalizedHeader.beacon.slot) := by
  let b := (computeSyncCommitteePeriodAtSlot preset boot.header.beacon.slot).toNat
  have base : low (stores 0) = b := by rw [low, (initializeLightClientStore_headers init).1]
  have start : knownPeriodHorizon (stores 0) = b :=
    initializeLightClientStore_knownPeriodHorizon init
  obtain ⟨J, cut⟩ := cuts (fun i => knownPeriodHorizon (stores i)) n fun i l => (step (run i l)).1
  rw [start] at cut
  let call k a :=
    processLightClientUpdate config checks a (updates (J k)) (clocks (J k)) genesis
  let R (k : Nat) := Nat.rec (motive := fun _ => LightClientStore preset fork) (stores 0)
    (fun i a => (call (b + i) a).toOption.getD a) (k - b)
  have first : R b = stores 0 := by
    simp only [R, Nat.sub_self]
    rfl
  have advance (i) (hi : i < n) (k) (bk : b ≤ k) (atTop : knownPeriodHorizon (stores i) = k)
      (gain : k < knownPeriodHorizon (stores (i + 1))) (rep : represents (R k) (stores i) k) :
      call k (R k) = .ok (R (k + 1)) ∧ represents (R (k + 1)) (stores (i + 1)) (k + 1) := by
    have here := cut k bk i (by omega)
    have after := (cut k bk (i + 1) hi).mpr gain
    have index : J k = i := by omega
    have h := run i hi
    obtain ⟨_, _, _, iff, keys⟩ := step h
    rw [atTop] at iff keys
    have yes := iff.mp gain
    obtain ⟨_, fa, aq, qs⟩ := window h
    have eq : period preset (updates i).finalizedHeader.beacon.slot = k := yes.1
    have sig : period preset (updates i).signatureSlot = k := by omega
    obtain ⟨_, r, hr, le, _⟩ := transfer h (a := R k) (sig.symm ▸ rep)
    have done : call k (R k) = .ok r := by simpa only [call, index] using hr
    have next : R (k + 1) = r := by
      change R k.succ = r
      simp only [R, Nat.succ_sub bk, Nat.add_sub_of_le bk]
      change (call k (R k)).toOption.getD (R k) = r
      rw [done]
      rfl
    obtain ⟨_, bound, _, add, same⟩ := step hr
    rw [rep.1] at bound add same
    have grows := add.mpr yes
    rw [next]
    exact ⟨done, Nat.le_antisymm bound grows, le, (same grows).trans (keys gain).symm⟩
  have live (i) (hi : i ≤ n) : b ≤ low (stores i) ∧
      ∀ q, low (stores i) ≤ q → q ≤ knownPeriodHorizon (stores i) →
        represents (R q) (stores i) q := by
    induction i with
    | zero =>
      refine ⟨Nat.le_of_eq base.symm, fun q l r => ?_⟩
      rw [show q = b by omega, first]
      exact ⟨start, UInt64.le_refl _, rfl⟩
    | succ i ih =>
      obtain ⟨floor, old⟩ := ih (by omega)
      have le := processLightClientUpdate_finalizedSlot_le (run i hi)
      have lowLe : low (stores i) ≤ low (stores (i + 1)) := mono le
      obtain ⟨_, cap, overlap, _⟩ := step (run i hi)
      refine ⟨Nat.le_trans floor lowLe, fun q l r => ?_⟩
      by_cases kept : q ≤ knownPeriodHorizon (stores i)
      · obtain ⟨top, slot, keyEq⟩ := old q (by omega) kept
        exact ⟨top, UInt64.le_trans slot le, keyEq.trans (overlap q l kept).symm⟩
      have bound : low (stores i) ≤ knownPeriodHorizon (stores i) := Nat.le_add_right _ _
      rw [show q = knownPeriodHorizon (stores i) + 1 by omega]
      exact (advance i hi _ (by omega) rfl (by omega)
        (old _ bound (Nat.le_refl _))).2
  refine ⟨J, R, first, ?_, ?_⟩
  · intro k bk lt
    have j := (cut k bk n (Nat.le_refl _)).mpr lt
    have before := cut k bk (J k) (by omega)
    have after := (cut k bk (J k + 1) j).mp (Nat.lt_succ_self _)
    have cap := (step (run (J k) j)).2.1
    have atTop : knownPeriodHorizon (stores (J k)) = k := by omega
    have le : low (stores (J k)) ≤ knownPeriodHorizon (stores (J k)) := Nat.le_add_right _ _
    have rep := (live (J k) (by omega)).2 k (by omega) (by omega)
    obtain ⟨done, post⟩ := advance _ j k bk atTop after rep
    exact ⟨j, cut k bk, done, post.1⟩
  · intro i hi v c t h
    obtain ⟨l, _, r, bound⟩ := window h
    obtain ⟨floor, all⟩ := live i hi
    have rep := all _ (Nat.le_trans l r) bound
    obtain ⟨eq, out, ok, _, moved⟩ := transfer h rep
    exact ⟨Nat.le_trans floor (Nat.le_trans l r), bound, rep.1, eq, out, ok, moved⟩

end EthLib.Consensus
