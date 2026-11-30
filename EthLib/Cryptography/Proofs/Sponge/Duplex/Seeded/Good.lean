module

public import EthLib.Cryptography.Proofs.Sponge.Duplex.Seeded.Inv

/-!
# Proofs: good states of the table world, and the challenges they derive

A state of the table world is good when the simulator keeps its invariant and the label is hashed.

A step that repeats no capacity keeps a good state good.

From a good state, until the flag rises, a root derives the table's challenges.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace EthLib.Cryptography.Sponge.SeededDuplex

open OracleComp OracleSpec

variable {Msg Dg St Root Z W Cp : Type} {n : ℕ}
  [DecidableEq Msg] [DecidableEq St] [DecidableEq Root] [DecidableEq Cp]
  [SampleableType Dg] [SampleableType St] [SampleableType Z] [SampleableType W]
  (D : SeededDuplex Msg Dg St Root Z W Cp n)

/-- **A good state** of the table world: the invariant holds, and the label hashes to `iv`. -/
structure Good (g : Root × Fin n → Z) (iv : Dg)
    (s : SeedState Dg St Root n × (Msg →ₒ Dg).QueryCache) : Prop where
  /-- The simulator keeps its invariant. -/
  inv : D.Inv g iv s.1
  /-- The label hashes to `iv`. -/
  label : s.2 D.label = some iv

variable {D}

/-- A step of the table world that leaves the flag down keeps a good state good. -/
theorem good_step {g : Root × Fin n → Z} {iv : Dg} (t : (DuplexRomSpec Msg Dg St).Domain)
    {s : SeedState Dg St Root n × (Msg →ₒ Dg).QueryCache} (hG : D.Good g iv s) {z}
    (hz : z ∈ support ((D.tableImpl g t).run s)) (hb : z.2.1.bad = false) :
    D.Good g iv z.2 := by
  obtain ⟨s, c⟩ := s
  rcases t with k | m | x
  · rw [D.tableImpl_coin g k s c hz]
    exact hG
  · obtain ⟨hv, h⟩ := D.tableImpl_hash g m s c hz
    rw [randomOracle.run_eq] at hv
    rcases hcm : c m with _ | u
    · simp only [hcm, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
        Prod.mk.injEq] at hv
      obtain ⟨u, -, -, hu⟩ := hv
      have hl : c D.label = some iv := hG.label
      have hm : m ≠ D.label := fun hm => by
        rw [hm, hl] at hcm
        cases hcm
      simp only [hm, ↓reduceIte] at h
      refine ⟨h ▸ hG.inv, ?_⟩
      rw [hu, QueryCache.cacheQuery_of_ne _ _ (Ne.symm hm)]
      exact hG.label
    · simp only [hcm, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hv
      obtain ⟨hz1, hz2⟩ := hv
      have hs : z.2.1 = s := by
        rw [h]
        split_ifs with hm
        · subst hm
          rw [hG.label] at hcm
          cases hcm
          rw [hz1, ← hG.inv.ivEq]
        · rfl
      exact ⟨hs ▸ hG.inv, hz2 ▸ hG.label⟩
  · rcases D.tableImpl_call g x s c hz with ⟨-, h⟩ | ⟨hx, h, hy⟩
    · rw [h]
      exact hG
    · rw [h] at hb ⊢
      have hcol : D.cap z.1 ∉ insert (D.cap x) (D.forb s) := fun hm => by
        simp [bad_record, hm] at hb
      refine ⟨inv_record hG.inv hx (fun r j hl => ?_) hcol, hG.label⟩
      obtain ⟨w, hw⟩ := hy r j hl
      rw [hw, out_build]

/-- Along a run of the table world, a raised flag stays up. -/
theorem bad_of_mem_support_run (g : Root × Fin n → Z) {α : Type}
    (X : OracleComp (DuplexRomSpec Msg Dg St) α)
    (s : SeedState Dg St Root n × (Msg →ₒ Dg).QueryCache) (hb : s.1.bad = true) {z}
    (hz : z ∈ support ((simulateQ (D.tableImpl g) X).run s)) : z.2.1.bad = true :=
  simulateQ_run_preserves_inv_of_query (D.tableImpl g) (fun s => s.1.bad = true)
    (fun t s h _ hz => D.tableImpl_bad_mono g t s.1 s.2 h hz) X s hb z hz

/-- The state after the label is hashed first, with the hash `iv`, is good. -/
theorem good_init (g : Root × Fin n → Z) (iv : Dg) :
    D.Good g iv ({ (SeedState.init : SeedState Dg St Root n) with iv := some iv },
      (∅ : (Msg →ₒ Dg).QueryCache).cacheQuery D.label iv) := by
  refine ⟨⟨by simp [SeedState.init], rfl, by simp [SeedState.init], by simp [SeedState.init],
    by simp [SeedState.init], by simp [SeedState.init], fun r => ⟨fun _ => ?_, by
      simp [SeedState.init]⟩, by simp [SeedState.init]⟩, by simp⟩
  simp [efflab, (D.dec_iff iv _ r).mpr rfl]

/-- **A run that hashes the label first ends with the flag up or in a good state.** -/
theorem bad_or_good_of_mem_support (g : Root × Fin n → Z) {β : Type}
    (B : OracleComp (DuplexRomSpec Msg Dg St) β) {w}
    (hw : w ∈ support ((simulateQ (D.tableImpl g)
      (duplexHashQuery D.label >>= fun _ => B)).run (SeedState.init, ∅))) :
    w.2.1.bad = true ∨ ∃ iv, Good D g iv w.2 := by
  rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hw
  obtain ⟨w₀, hw₀, hw⟩ := hw
  rw [D.tableImpl_hash_run, randomOracle.run_eq] at hw₀
  simp only [QueryCache.empty_apply, map_bind, map_pure, support_bind, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff, ↓reduceIte] at hw₀
  obtain ⟨iv, -, rfl⟩ := hw₀
  refine simulateQ_run_preserves_inv_of_query (D.tableImpl g)
    (fun s => s.1.bad = true ∨ ∃ iv, D.Good g iv s) (fun t s h z hz => ?_) B _
    (Or.inr ⟨iv, good_init g iv⟩) w hw
  rcases h with hb | ⟨iv', hG⟩
  · exact Or.inl (D.tableImpl_bad_mono g t s.1 s.2 hb hz)
  · cases hzb : z.2.1.bad
    · exact Or.inr ⟨iv', good_step t hG hz hzb⟩
    · exact Or.inl rfl

/-! ## The challenges of a root, from a good state -/

/-- A duplexing call at a described state answers with an entry that carries its challenge. -/
theorem call_label {g : Root × Fin n → Z} {iv : Dg} (x : St) (L : Root × Fin n)
    {s : SeedState Dg St Root n} {c : (Msg →ₒ Dg).QueryCache} (hG : D.Good g iv (s, c))
    (hok : D.NextOK s x L) (hfp : s.answer x = none → D.progLbl s x = some L) {z}
    (hz : z ∈ support ((D.tableImpl g (.inr (.inr x))).run (s, c))) (hb : z.2.1.bad = false) :
    D.Good g iv z.2 ∧ z.2.2 = c ∧ ∃ e ∈ z.2.1.log, e.2.1 = z.1 ∧ e.2.2 = some L := by
  refine ⟨good_step _ hG hz hb, ?_⟩
  rcases D.tableImpl_call g x s c hz with ⟨ha, h⟩ | ⟨ha, h, -⟩
  · rw [h]
    obtain ⟨e, he, hk, hv⟩ := answer_eq_some ha
    exact ⟨rfl, e, he, hv, hok.2 e he hk⟩
  · rw [h]
    exact ⟨rfl, (x, z.1, D.progLbl s x), List.mem_cons_self, rfl, hfp ha⟩

/-- A duplexing call of the table world keeps the entries of the log. -/
theorem log_mono_call (g : Root × Fin n → Z) (x : St) (s : SeedState Dg St Root n)
    (c : (Msg →ₒ Dg).QueryCache) {z} (hz : z ∈ support ((D.tableImpl g (.inr (.inr x))).run (s, c)))
    {e} (he : e ∈ s.log) : e ∈ z.2.1.log := by
  rcases D.tableImpl_call g x s c hz with ⟨-, h⟩ | ⟨-, h, -⟩
  · rw [h]
    exact he
  · rw [h, log_record]
    exact List.mem_cons_of_mem _ he

/-- A run of the table world that ends with the flag down starts with it down. -/
theorem bad_eq_false_of_mem_support_run {g : Root × Fin n → Z} {α : Type}
    (X : OracleComp (DuplexRomSpec Msg Dg St) α) {w z}
    (hz : z ∈ support ((simulateQ (D.tableImpl g) X).run w)) (hb : z.2.1.bad = false) :
    w.1.bad = false := by
  cases h : w.1.bad
  · rfl
  · simp [bad_of_mem_support_run g X w h hz] at hb

/-- **The branches of a root**, until the flag rises, derive the table's challenges. -/
theorem branches_eq_map {g : Root × Fin n → Z} {iv : Dg} (r : Root)
    (e₀ : St × St × Option (Root × Fin n)) (hl : e₀.2.2 = some (r, ⟨0, D.n_pos⟩)) :
    ∀ (js : List (Fin n)), (∀ j ∈ js, j.val ≠ 0) → ∀ (s : SeedState Dg St Root n)
      (c : (Msg →ₒ Dg).QueryCache), D.Good g iv (s, c) → e₀ ∈ s.log →
      ∀ z ∈ support ((simulateQ (D.tableImpl g) (js.mapM fun j =>
          D.out <$> duplexCallQuery (Msg := Msg) (Dg := Dg) (D.next j e₀.2.1))).run (s, c)),
        z.2.1.bad = false → z.2.2 = c ∧ z.1 = js.map fun j => g (r, j) := by
  intro js
  induction js with
  | nil =>
    intro _ s c _ _ z hz _
    simp only [List.mapM_nil, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨rfl, rfl⟩
  | cons j js ih =>
    intro hjs s c hG he₀ z hz hb
    have hj := hjs j List.mem_cons_self
    simp only [List.mapM_cons, simulateQ_bind, simulateQ_map, simulateQ_spec_query,
      simulateQ_pure, StateT.run_bind, StateT.run_map, StateT.run_pure, support_bind,
      support_map, Set.mem_iUnion, Set.mem_image, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨_, ⟨w₁, hw₁, rfl⟩, w₂, hw₂, rfl⟩ := hz
    have hb₁ := bad_eq_false_of_mem_support_run _ hw₂ hb
    have hok := hG.inv.nxt e₀ he₀ r hl j hj
    obtain ⟨hG₁, hc₁, e₁, he₁, he₁y, he₁l⟩ := call_label _ _ hG hok
      (fun ha => progLbl_of (hok.1 ha) fun hu => hG.inv.used_branch he₀ hl hj hu ha) hw₁ hb₁
    obtain ⟨hc₂, hz₂⟩ := ih (fun j' hj' => hjs j' (List.mem_cons_of_mem _ hj')) w₁.2.1 w₁.2.2
      hG₁ (log_mono_call g _ s c hw₁ he₀) w₂ hw₂ hb
    refine ⟨hc₂.trans hc₁, ?_⟩
    simp only [List.map_cons, hz₂]
    rw [← he₁y, hG₁.inv.out e₁ he₁ r j he₁l]

omit [DecidableEq Msg] [DecidableEq St] [DecidableEq Root] [DecidableEq Cp] [SampleableType Dg]
  [SampleableType St] [SampleableType Z] [SampleableType W] in
/-- The first entry of a table row, then the branch entries, make the whole row. -/
theorem cons_map_branchIdx (f : Fin n → Z) (h : 0 < n) :
    f ⟨0, h⟩ :: (branchIdx n).map f = List.ofFn f := by
  cases n with
  | zero => exact absurd h (Nat.lt_irrefl 0)
  | succ k =>
    rw [List.ofFn_eq_map, branchIdx, List.finRange_succ, List.tail_cons, List.map_cons]
    rfl

/-- **From a good state, until the flag rises, a root derives the table's challenges.**

The hash cache stays. -/
theorem challenges_eq_ofFn_of_good {g : Root × Fin n → Z} {iv : Dg}
    {s : SeedState Dg St Root n × (Msg →ₒ Dg).QueryCache} (hG : Good D g iv s) {r : Root} {z}
    (hz : z ∈ support ((simulateQ (D.tableImpl g) (D.challenges r)).run s))
    (hb : z.2.1.bad = false) :
    z.1 = List.ofFn (fun j => g (r, j)) ∧ z.2.2 = s.2 := by
  obtain ⟨s, c⟩ := s
  simp only [challenges, simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind,
    StateT.run_pure, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨w₀, hw₀, w₂, hw₂, w₃, hw₃, rfl⟩ := hz
  -- The label is hashed already, so the first step changes nothing.
  have hl : c D.label = some iv := hG.label
  rw [D.tableImpl_hash_run, randomOracle.run_eq, hl] at hw₀
  simp only [map_pure, support_pure, Set.mem_singleton_iff, ↓reduceIte] at hw₀
  have hs : ({ s with iv := some iv } : SeedState Dg St Root n) = s := by
    have hiv : s.iv = some iv := hG.inv.ivEq
    cases s
    cases hiv
    rfl
  subst hw₀
  simp only [hs] at hw₂
  have hb₂ := bad_eq_false_of_mem_support_run _ hw₃ hb
  have hok := hG.inv.fst r
  obtain ⟨hG₂, hc₂, e₂, he₂, he₂y, he₂l⟩ := call_label _ _ hG hok
    (fun ha => progLbl_of (hok.1 ha) fun hu => hG.inv.used_zero r hu ha) hw₂ hb₂
  rw [← he₂y] at hw₃
  obtain ⟨hc₃, hz₃⟩ := branches_eq_map r e₂ he₂l (branchIdx n) branchIdx_ne_zero w₂.2.1 w₂.2.2
    hG₂ he₂ w₃ hw₃ hb
  refine ⟨?_, hc₃.trans hc₂⟩
  rw [hz₃, ← cons_map_branchIdx _ D.n_pos, ← he₂y, hG₂.inv.out e₂ he₂ r _ he₂l]

end EthLib.Cryptography.Sponge.SeededDuplex
