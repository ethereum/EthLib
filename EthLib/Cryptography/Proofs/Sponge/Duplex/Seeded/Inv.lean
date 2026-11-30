module

public import EthLib.Cryptography.Proofs.Sponge.Duplex.Seeded.Table

/-!
# Proofs: the invariant of the simulator against a table of challenges

Without a repeated capacity, the records of the simulator describe the derivations.

Each programmed answer carries its challenge from the table.

Each branch state of a programmed first answer is answered with its challenge, or would be.

A fresh answer that repeats no capacity keeps this.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace EthLib.Cryptography.Sponge.SeededDuplex

open OracleComp OracleSpec

variable {Msg Dg St Root Z W Cp : Type} {n : ℕ}
  [DecidableEq St] [DecidableEq Root] [DecidableEq Cp]
  (D : SeededDuplex Msg Dg St Root Z W Cp n)

/-! ## The records after a step -/

/-- The recorded answers after a fresh answer: the new one, and the old ones elsewhere. -/
theorem answer_record (s : SeedState Dg St Root n) (x y : St) (lbl : Option (Root × Fin n))
    (x' : St) : (s.record D x y lbl).answer x' = if x' = x then some y else s.answer x' := by
  by_cases h : x' = x
  · subst h
    simp [SeedState.answer, SeedState.record]
  · simp only [SeedState.answer, SeedState.record, h, ↓reduceIte]
    rw [List.find?_cons_of_neg (by simpa [eq_comm] using h)]

/-- A fresh answer adds one entry in front of the log. -/
@[simp]
theorem log_record (s : SeedState Dg St Root n) (x y : St) (lbl : Option (Root × Fin n)) :
    (s.record D x y lbl).log = (x, y, lbl) :: s.log := rfl

/-- A fresh answer keeps the hash of the label. -/
@[simp]
theorem iv_record (s : SeedState Dg St Root n) (x y : St) (lbl : Option (Root × Fin n)) :
    (s.record D x y lbl).iv = s.iv := rfl

/-- After a fresh answer, the flag is up if it was, or if the answer repeats a capacity. -/
@[simp]
theorem bad_record (s : SeedState Dg St Root n) (x y : St) (lbl : Option (Root × Fin n)) :
    (s.record D x y lbl).bad = (s.bad || decide (D.cap y ∈ insert (D.cap x) (D.forb s))) := rfl

/-- A fresh answer announces new branch states only when it is a programmed first answer. -/
theorem lab_record (s : SeedState Dg St Root n) (x y : St) (lbl : Option (Root × Fin n)) :
    (s.record D x y lbl).lab = s.lab ∨ ∃ r j, lbl = some (r, j) ∧ j.val = 0 ∧
      (s.record D x y lbl).lab = D.children r y ++ s.lab := by
  rcases lbl with _ | ⟨r, j⟩
  · exact Or.inl rfl
  · by_cases hj : j.val = 0
    · exact Or.inr ⟨r, j, rfl, hj, by simp [SeedState.record, hj]⟩
    · exact Or.inl (by simp [SeedState.record, hj])

/-- A branch state of a programmed first answer is announced with its challenge. -/
theorem labOf_record_branch (s : SeedState Dg St Root n) (x y : St) (r : Root) (j k : Fin n)
    (hj : j.val = 0) (hk : k.val ≠ 0) :
    (s.record D x y (some (r, j))).labOf (D.next k y) = some (r, k) := by
  have e : (s.record D x y (some (r, j))).lab = D.children r y ++ s.lab := by
    simp [SeedState.record, hj]
  have hmem : (D.next k y, (r, k)) ∈ D.children r y := (D.mem_children).mpr ⟨k, hk, rfl⟩
  simp only [SeedState.labOf, e, List.find?_append]
  obtain ⟨p, hp⟩ : ∃ p, (D.children r y).find? (fun p => decide (p.1 = D.next k y)) = some p :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨_, hmem, by simp⟩)
  obtain ⟨k', hk', rfl⟩ := (D.mem_children).mp (List.mem_of_find?_eq_some hp)
  have h1 := List.find?_some hp
  simp only [decide_eq_true_eq] at h1
  rw [D.next_inj k' k y hk' hk h1] at hp
  rw [hp]
  rfl

/-- Away from the branch states of the answer `y`, a step keeps the announced challenges. -/
theorem labOf_record_ne (s : SeedState Dg St Root n) (x y : St) (P : Option (Root × Fin n))
    {x' : St} (hne : ∀ k : Fin n, x' ≠ D.next k y) :
    (s.record D x y P).labOf x' = s.labOf x' := by
  rcases D.lab_record s x y P with h | ⟨r, j, -, -, h⟩
  · simp only [SeedState.labOf, h]
  · simp only [SeedState.labOf, h, List.find?_append]
    have hnone : (D.children r y).find? (fun p => decide (p.1 = x')) = none := by
      rw [List.find?_eq_none]
      intro p hp hpx
      obtain ⟨k, -, rfl⟩ := (D.mem_children).mp hp
      exact hne k (of_decide_eq_true hpx).symm
    rw [hnone]
    rfl

/-- The capacity of an answered state was seen. -/
theorem mem_forb_of_key {s : SeedState Dg St Root n} {e} (he : e ∈ s.log) :
    D.cap e.1 ∈ D.forb s := by
  simp only [forb, List.mem_toFinset, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl ⟨e, he, rfl⟩)

/-- The capacity of a recorded answer was seen. -/
theorem mem_forb_of_val {s : SeedState Dg St Root n} {e} (he : e ∈ s.log) :
    D.cap e.2.1 ∈ D.forb s := by
  simp only [forb, List.mem_toFinset, List.mem_append, List.mem_map]
  exact Or.inl (Or.inr ⟨e, he, rfl⟩)

/-- Once the label is hashed, the capacity of the first states was seen. -/
theorem mem_forb_of_iv {s : SeedState Dg St Root n} {d : Dg} (h : s.iv = some d) :
    D.capInit d ∈ D.forb s := by
  simp [forb, h]

omit [DecidableEq Cp] in
/-- A recorded answer comes from an entry of the log. -/
theorem answer_eq_some {s : SeedState Dg St Root n} {x y : St} (h : s.answer x = some y) :
    ∃ e ∈ s.log, e.1 = x ∧ e.2.1 = y := by
  simp only [SeedState.answer, Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨e, List.mem_of_find?_eq_some he, by simpa using List.find?_some he, rfl⟩

omit [DecidableEq Cp] in
/-- A state without an answer is in no entry of the log. -/
theorem answer_eq_none {s : SeedState Dg St Root n} {x : St} (h : s.answer x = none) :
    ∀ e ∈ s.log, e.1 ≠ x := by
  simp only [SeedState.answer, Option.map_eq_none_iff, List.find?_eq_none] at h
  exact fun e he hx => h e he (by simpa using hx)

/-- A challenge and a rest make a state that carries that challenge. -/
@[simp]
theorem out_build (z : Z) (w : W) : D.out (D.build (z, w)) = z := by
  simp [out]

/-! ## The invariant -/

/-- A state is answered with challenge `L`, or would carry `L` while it is fresh. -/
def NextOK (s : SeedState Dg St Root n) (x : St) (L : Root × Fin n) : Prop :=
  (s.answer x = none → D.efflab s x = some L) ∧ ∀ e ∈ s.log, e.1 = x → e.2.2 = some L

/-- **The invariant of the simulator** for the hash `iv` of the label and the table `g`. -/
structure Inv (g : Root × Fin n → Z) (iv : Dg) (s : SeedState Dg St Root n) : Prop where
  /-- The answered states are distinct. -/
  nodup : (s.log.map (·.1)).Nodup
  /-- The hash of the label is `iv`. -/
  ivEq : s.iv = some iv
  /-- A programmed answer carries the challenge of the table. -/
  out : ∀ e ∈ s.log, ∀ r j, e.2.2 = some (r, j) → D.out e.2.1 = g (r, j)
  /-- A programmed answer is at the state of its challenge. -/
  place : ∀ e ∈ s.log, ∀ r (j : Fin n), e.2.2 = some (r, j) →
    (j.val = 0 → e.1 = D.first r iv) ∧
    (j.val ≠ 0 → ∃ e' ∈ s.log, e'.2.2 = some (r, ⟨0, D.n_pos⟩) ∧ e.1 = D.next j e'.2.1)
  /-- An announced branch state comes from a programmed first answer. -/
  lab : ∀ p ∈ s.lab, p.2.2.val ≠ 0 ∧
    ∃ e' ∈ s.log, e'.2.2 = some (p.2.1, ⟨0, D.n_pos⟩) ∧ p.1 = D.next p.2.2 e'.2.1
  /-- The branch states of a programmed first answer are described. -/
  nxt : ∀ e ∈ s.log, ∀ r, e.2.2 = some (r, ⟨0, D.n_pos⟩) → ∀ j : Fin n, j.val ≠ 0 →
    D.NextOK s (D.next j e.2.1) (r, j)
  /-- The first states are described. -/
  fst : ∀ r, D.NextOK s (D.first r iv) (r, ⟨0, D.n_pos⟩)
  /-- Two programmed answers with one challenge are one. -/
  uniq : ∀ e ∈ s.log, ∀ e' ∈ s.log, e.2.2 = e'.2.2 → e.2.2 ≠ none → e = e'

variable {D}

omit [DecidableEq Cp] in
/-- An answered state has an answer. -/
theorem answer_ne_none_of_mem {s : SeedState Dg St Root n} {e} (he : e ∈ s.log) :
    s.answer e.1 ≠ none := fun h => answer_eq_none h e he rfl

omit [DecidableEq St] [DecidableEq Root] [DecidableEq Cp] in
/-- A challenge is used when an entry of the log carries it. -/
theorem mem_used_iff {s : SeedState Dg St Root n} {L : Root × Fin n} :
    L ∈ s.used ↔ ∃ e ∈ s.log, e.2.2 = some L := by
  simp [SeedState.used, List.mem_filterMap]

/-- A used first challenge: its first state is answered. -/
theorem Inv.used_zero {g : Root × Fin n → Z} {iv : Dg} {s : SeedState Dg St Root n}
    (hI : D.Inv g iv s) (r : Root) (hu : (r, ⟨0, D.n_pos⟩) ∈ s.used) :
    s.answer (D.first r iv) ≠ none := by
  obtain ⟨e, he, hl⟩ := mem_used_iff.mp hu
  rw [← (hI.place e he r _ hl).1 rfl]
  exact answer_ne_none_of_mem he

/-- A used branch challenge: its branch state is answered. -/
theorem Inv.used_branch {g : Root × Fin n → Z} {iv : Dg} {s : SeedState Dg St Root n}
    (hI : D.Inv g iv s) {e} (he : e ∈ s.log) {r : Root} (hl : e.2.2 = some (r, ⟨0, D.n_pos⟩))
    {j : Fin n} (hj : j.val ≠ 0) (hu : (r, j) ∈ s.used) : s.answer (D.next j e.2.1) ≠ none := by
  obtain ⟨e'', he'', hl''⟩ := mem_used_iff.mp hu
  obtain ⟨e', he', hl', hx⟩ := (hI.place e'' he'' r _ hl'').2 hj
  obtain rfl : e' = e := hI.uniq e' he' e he (by rw [hl', hl]) (by simp [hl'])
  rw [← hx]
  exact answer_ne_none_of_mem he''

/-- A fresh state with an unused challenge is programmed with it. -/
theorem progLbl_of {s : SeedState Dg St Root n} {x : St} {L : Root × Fin n}
    (h : D.efflab s x = some L) (hu : L ∉ s.used) : D.progLbl s x = some L := by
  simp [progLbl, h, hu]

/-- A programmed challenge is unused. -/
theorem progLbl_not_used {s : SeedState Dg St Root n} {x : St} {L : Root × Fin n}
    (h : D.progLbl s x = some L) : L ∉ s.used := by
  unfold progLbl at h
  split at h
  · split_ifs at h with hu
    cases h
    exact hu
  · cases h

/-- A programmed challenge is the challenge that the state would carry. -/
theorem progLbl_efflab {s : SeedState Dg St Root n} {x : St} {L : Root × Fin n}
    (h : D.progLbl s x = some L) : D.efflab s x = some L := by
  unfold progLbl at h
  split at h
  · next L' hL' =>
    split_ifs at h
    cases h
    exact hL'
  · cases h

omit [DecidableEq Cp] in
/-- The challenge that a fresh state would carry is its root's first, or an announced one. -/
theorem efflab_spec {s : SeedState Dg St Root n} {x : St} {r : Root} {j : Fin n}
    (h : D.efflab s x = some (r, j)) :
    (∃ d, s.iv = some d ∧ D.first r d = x ∧ j.val = 0) ∨
      (∃ p ∈ s.lab, p.1 = x ∧ p.2 = (r, j)) := by
  unfold efflab at h
  have hlab : s.labOf x = some (r, j) → ∃ p ∈ s.lab, p.1 = x ∧ p.2 = (r, j) := fun hl => by
    simp only [SeedState.labOf, Option.map_eq_some_iff] at hl
    obtain ⟨p, hp, hpe⟩ := hl
    exact ⟨p, List.mem_of_find?_eq_some hp, by simpa using List.find?_some hp, hpe⟩
  rcases hiv : s.iv with _ | d
  · simp only [hiv] at h
    exact Or.inr (hlab h)
  · simp only [hiv] at h
    rcases hd : D.dec d x with _ | r'
    · simp only [hd] at h
      exact Or.inr (hlab h)
    · simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inl ⟨d, rfl, (D.dec_iff d x r').mp hd, rfl⟩

/-! ## A fresh answer that repeats no capacity keeps the invariant -/

section Step

variable {g : Root × Fin n → Z} {iv : Dg} {s : SeedState Dg St Root n} {x y : St}

/-- A capacity outside the seen ones differs from each of them. -/
theorem not_mem_insert_forb (hcol : D.cap y ∉ insert (D.cap x) (D.forb s)) :
    D.cap y ≠ D.cap x ∧ (∀ e ∈ s.log, D.cap y ≠ D.cap e.1) ∧
      (∀ e ∈ s.log, D.cap y ≠ D.cap e.2.1) ∧
      (∀ d, s.iv = some d → D.cap y ≠ D.capInit d) := by
  simp only [Finset.mem_insert, not_or] at hcol
  exact ⟨hcol.1, fun e he h => hcol.2 (h ▸ D.mem_forb_of_key he),
    fun e he h => hcol.2 (h ▸ D.mem_forb_of_val he),
    fun d hd h => hcol.2 (h ▸ D.mem_forb_of_iv hd)⟩

omit [DecidableEq Cp] in
/-- A state with the capacity of the fresh answer is not answered. -/
theorem answer_of_cap (hk : ∀ e ∈ s.log, D.cap y ≠ D.cap e.1) {x' : St}
    (hx' : D.cap x' = D.cap y) : s.answer x' = none := by
  simp only [SeedState.answer, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq]
  intro e he hex
  exact hk e he (hex ▸ hx').symm

/-- A state whose announced challenge a step keeps would carry the same challenge after it. -/
theorem efflab_record_of (P : Option (Root × Fin n)) {x' : St}
    (hl : (s.record D x y P).labOf x' = s.labOf x') :
    D.efflab (s.record D x y P) x' = D.efflab s x' := by
  simp only [efflab, iv_record, hl]

/-- A described state, not a branch state of the answer, stays described after a fresh answer. -/
theorem nextOK_record (hx : s.answer x = none) {x' : St} {L : Root × Fin n}
    (hok : D.NextOK s x' L) (hne : ∀ k : Fin n, x' ≠ D.next k y)
    (hprog : x' = x → D.progLbl s x = some L) :
    D.NextOK (s.record D x y (D.progLbl s x)) x' L := by
  by_cases hxx : x' = x
  · subst hxx
    refine ⟨fun h => by simp [answer_record] at h, fun e he hk => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact hprog rfl
    · exact absurd hk (answer_eq_none hx e he)
  · refine ⟨fun ha => ?_, fun e he hk => ?_⟩
    · simp only [answer_record, hxx, ↓reduceIte] at ha
      rw [efflab_record_of _ (D.labOf_record_ne s x y _ hne)]
      exact hok.1 ha
    · rcases List.mem_cons.mp he with rfl | he
      · exact absurd hk.symm hxx
      · exact hok.2 e he hk

/-- **A fresh answer that repeats no capacity keeps the invariant.** -/
theorem inv_record (hI : D.Inv g iv s) (hx : s.answer x = none)
    (hy : ∀ r j, D.progLbl s x = some (r, j) → D.out y = g (r, j))
    (hcol : D.cap y ∉ insert (D.cap x) (D.forb s)) :
    D.Inv g iv (s.record D x y (D.progLbl s x)) := by
  obtain ⟨hcx, hck, hcv, hc0⟩ := not_mem_insert_forb hcol
  have hc0 := hc0 iv hI.ivEq
  -- A state with another capacity than the answer's is no branch state of it.
  have hbr : ∀ {x' : St}, D.cap x' ≠ D.cap y → ∀ k : Fin n, x' ≠ D.next k y :=
    fun h k h' => h (by rw [h', cap, cap, D.cap_next])
  constructor
  · simp only [log_record, List.map_cons, List.nodup_cons]
    exact ⟨fun h => by
      obtain ⟨e, he, hex⟩ := List.mem_map.mp h
      exact answer_eq_none hx e he hex, hI.nodup⟩
  · exact hI.ivEq
  · intro e he r j hl
    rcases List.mem_cons.mp he with rfl | he
    · exact hy r j hl
    · exact hI.out e he r j hl
  · intro e he r j hl
    rcases List.mem_cons.mp he with rfl | he
    · -- The new entry: its challenge is the one the state would carry.
      rcases efflab_spec (progLbl_efflab hl) with ⟨d, hd, hfd, hj⟩ | ⟨p, hp, hpx, hpl⟩
      · rw [hI.ivEq] at hd
        cases hd
        exact ⟨fun _ => hfd.symm, fun hj' => absurd hj hj'⟩
      · obtain ⟨hp0, e', he', hl', hx'⟩ := hI.lab p hp
        rw [hpl] at hp0 hl' hx'
        exact ⟨fun hj => absurd hj hp0, fun _ => ⟨e', List.mem_cons_of_mem _ he', hl', hpx ▸ hx'⟩⟩
    · obtain ⟨h1, h2⟩ := hI.place e he r j hl
      exact ⟨h1, fun hj => by
        obtain ⟨e', he', hl', hx'⟩ := h2 hj
        exact ⟨e', List.mem_cons_of_mem _ he', hl', hx'⟩⟩
  · intro p hp
    have hold : p ∈ s.lab → p.2.2.val ≠ 0 ∧ ∃ e' ∈ (s.record D x y (D.progLbl s x)).log,
        e'.2.2 = some (p.2.1, ⟨0, D.n_pos⟩) ∧ p.1 = D.next p.2.2 e'.2.1 := fun hp => by
      obtain ⟨h0, e', he', hl', hx'⟩ := hI.lab p hp
      exact ⟨h0, e', List.mem_cons_of_mem _ he', hl', hx'⟩
    rcases D.lab_record s x y (D.progLbl s x) with h | ⟨r0, j0, hP, hj0, h⟩
    · rw [h] at hp
      exact hold hp
    · rw [h] at hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨k, hk, rfl⟩ := (D.mem_children).mp hp
        obtain rfl : j0 = ⟨0, D.n_pos⟩ := Fin.ext hj0
        exact ⟨hk, (x, y, D.progLbl s x), List.mem_cons_self, by rw [hP], rfl⟩
      · exact hold hp
  · intro e he r hl j hj
    rcases List.mem_cons.mp he with rfl | he
    · simp only at hl ⊢
      have hny : D.next j y ≠ x := fun h' => hcx (by rw [← h', cap, cap, D.cap_next])
      have hans : s.answer (D.next j y) = none := answer_of_cap hck (D.cap_next j y)
      have hans' : (s.record D x y (D.progLbl s x)).answer (D.next j y) = none := by
        simp only [answer_record, hny, ↓reduceIte, hans]
      refine ⟨fun _ => ?_, fun e2 he2 hk => absurd hans'
        (by rw [← hk]; exact answer_ne_none_of_mem he2)⟩
      have hd : D.dec iv (D.next j y) = none := by
        rcases hdd : D.dec iv (D.next j y) with _ | r'
        · rfl
        · have := (D.dec_iff _ _ _).mp hdd
          exact absurd (by rw [cap, ← D.cap_next j y, ← this, D.cap_first]) hc0
      unfold efflab
      rw [iv_record, hI.ivEq]
      simp only [hd]
      rw [hl, D.labOf_record_branch s x y r _ j rfl hj]
    · have hok := hI.nxt e he r hl j hj
      have hus := hI.used_branch he hl hj
      exact nextOK_record hx hok
        (hbr fun h' => hcv e he (by rw [← h', cap, cap, D.cap_next]))
        fun hxx => by
          subst hxx
          exact progLbl_of (hok.1 hx) fun hu => hus hu hx
  · intro r
    exact nextOK_record hx (hI.fst r)
      (hbr fun h' => hc0 (by rw [← h', cap, D.cap_first]))
      fun hxx => by
        subst hxx
        exact progLbl_of ((hI.fst r).1 hx) fun hu => hI.used_zero r hu hx
  · intro e he e' he' hll hn
    rcases List.mem_cons.mp he with rfl | he <;> rcases List.mem_cons.mp he' with rfl | he'
    · rfl
    · obtain ⟨L, hL⟩ := Option.ne_none_iff_exists'.mp hn
      exact absurd (mem_used_iff.mpr ⟨e', he', hll ▸ hL⟩) (progLbl_not_used hL)
    · obtain ⟨L, hL⟩ := Option.ne_none_iff_exists'.mp hn
      exact absurd (mem_used_iff.mpr ⟨e, he, hL⟩) (progLbl_not_used (hll.symm.trans hL))
    · exact hI.uniq e he e' he' hll hn

end Step

end EthLib.Cryptography.Sponge.SeededDuplex
