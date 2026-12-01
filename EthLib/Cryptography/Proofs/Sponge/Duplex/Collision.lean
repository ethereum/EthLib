module

public import EthLib.Cryptography.Proofs.Sponge.Duplex.Shadow

/-!
# Proofs: the two worlds disagree on a duplexing call only after a capacity collision

A duplexing call of the discipline absorbs a block into the initial state or a new answer.

A disagreement then needs two of these states with one capacity.

Each new answer has a uniform capacity, so the chance is at most `N^2 / |C|` for a cost `N`.
-/

@[expose] public section

namespace EthLib.Cryptography.Sponge.Duplex

open OracleComp OracleSpec ENNReal LazyPermutation Indifferentiability Indiff

variable {Dg E C Msg : Type}

/-! ## Capacity collisions -/

section Collision

variable (iv : SpongeState Dg E C)

/-- The capacities of the initial state and of the new answers. -/
def capsOf (b : Book (SpongeState Dg E C)) : List C := ((iv :: b.dF) ++ b.dI).map Prod.snd

/-- **A capacity collision** among the initial state and the new answers. -/
def CapCollision (b : Book (SpongeState Dg E C)) : Prop := ¬ (capsOf iv b).Nodup

variable {iv}

/-- More new answers keep a collision. -/
theorem capCollision_mono {b b' : Book (SpongeState Dg E C)} (hF : b.dF.Sublist b'.dF)
    (hI : b.dI.Sublist b'.dI) (h : CapCollision iv b) : CapCollision iv b' := fun h' =>
  h (h'.sublist (((hF.cons_cons iv).append hI).map Prod.snd))

/-- A forward state and an inverse answer with one capacity collide. -/
theorem capCollision_of_cross {b : Book (SpongeState Dg E C)} {u v : SpongeState Dg E C}
    (hu : u = iv ∨ u ∈ b.dF) (hv : v ∈ b.dI) (h : u.2 = v.2) : CapCollision iv b := by
  intro hn
  simp only [capsOf, List.map_append] at hn
  have hdis := (List.nodup_append.mp hn).2.2
  have hu' : u.2 ∈ (iv :: b.dF).map Prod.snd := List.mem_map.mpr ⟨u, by
    rcases hu with rfl | hu
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ hu, rfl⟩
  exact hdis _ hu' _ (List.mem_map.mpr ⟨v, hv, rfl⟩) h

/-- Two distinct forward states with one capacity collide. -/
theorem capCollision_of_ne {b : Book (SpongeState Dg E C)} {u v : SpongeState Dg E C}
    (hu : u = iv ∨ u ∈ b.dF) (hv : v = iv ∨ v ∈ b.dF) (hne : u ≠ v) (h : u.2 = v.2) :
    CapCollision iv b := by
  intro hn
  simp only [capsOf, List.map_append] at hn
  have hn' := (List.nodup_append.mp hn).1
  have hmem : ∀ {w}, (w = iv ∨ w ∈ b.dF) → w ∈ iv :: b.dF := fun hw => by
    rcases hw with rfl | hw
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ hw
  exact hne (List.inj_on_of_nodup_map hn' (hmem hu) (hmem hv) h)

/-- A new forward answer collides only at a capacity already there. -/
theorem cap_mem_of_capCollision_dF {b : Book (SpongeState Dg E C)} (a : SpongeState Dg E C)
    (hb : ¬ CapCollision iv b) (h : CapCollision iv { b with dF := a :: b.dF }) :
    a.2 ∈ capsOf iv b := by
  by_contra ha
  apply h
  have hp : (capsOf iv { b with dF := a :: b.dF }).Perm (a.2 :: capsOf iv b) := by
    simp only [capsOf, List.cons_append, List.map_cons]
    exact List.Perm.swap _ _ _
  exact hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨ha, not_not.mp hb⟩)

/-- A new inverse answer collides only at a capacity already there. -/
theorem cap_mem_of_capCollision_dI {b : Book (SpongeState Dg E C)} (a : SpongeState Dg E C)
    (hb : ¬ CapCollision iv b) (h : CapCollision iv { b with dI := a :: b.dI }) :
    a.2 ∈ capsOf iv b := by
  by_contra ha
  apply h
  have hp : (capsOf iv { b with dI := a :: b.dI }).Perm (a.2 :: capsOf iv b) := by
    simp only [capsOf, List.map_append, List.map_cons]
    exact List.perm_middle
  exact hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨ha, not_not.mp hb⟩)

end Collision

/-! ## The invariant of the shadow world -/

section Invariant

variable [DecidableEq Msg] [SampleableType Dg] [SampleableType E] [SampleableType C]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [XorOp Dg] [XorOp E]
  (P : Padding Msg (Dg × E)) (iv : SpongeState Dg E C)

/-- The structure of a state of the shadow world, for the new answers `dF` and `dI`. -/
structure SStruct (blocks : Dg × E → Prop) (s : FState Msg Dg E C)
    (dF dI : List (SpongeState Dg E C)) : Prop where
  /-- The oracle of duplexing calls has answered only at recorded states. -/
  fdom : FDom s
  /-- Its answers are new forward answers. -/
  cv : ∀ x y, s.2 (.inr x) = some y → y ∈ dF
  /-- A rooted state is the initial state or a new forward answer. -/
  chains : ∀ p ∈ s.1.chains, p.1 = iv ∨ p.1 ∈ dF
  /-- A pair is the oracle's, starts at a new inverse answer, or extends a base state.

  The base state is the initial state or a new forward answer, and the block is not a call's. -/
  edges : ∀ p ∈ s.1.edges, s.2 (.inr p.1) = some p.2 ∨ p.1 ∈ dI ∨
    ∃ r, (r = iv ∨ r ∈ dF) ∧ r.2 = p.1.2 ∧ ¬ blocks (blockTo r p.1)

/-- **The invariant of the shadow world**: its structure, and a raised flag explained. -/
structure SInv (blocks : Dg × E → Prop) (s : FState Msg Dg E C × Book (SpongeState Dg E C)) :
    Prop where
  /-- The structure of the state, for the new answers of the book. -/
  st : SStruct iv blocks s.1 s.2.dF s.2.dI
  /-- The duplexing answers are new forward answers. -/
  hist : ∀ y ∈ s.2.hist, y ∈ s.2.dF
  /-- A raised flag follows a collision or a call that breaks the discipline. -/
  flag : s.2.flag → CapCollision iv s.2 ∨ s.2.viol

variable {P iv}

omit [DecidableEq Msg] [SampleableType Dg] [SampleableType E] [SampleableType C] [DecidableEq Dg]
  [DecidableEq E] [DecidableEq C] in
/-- More new answers keep the structure. -/
theorem SStruct.mono {blocks : Dg × E → Prop} {s : FState Msg Dg E C}
    {dF dI dF' dI' : List (SpongeState Dg E C)} (h : SStruct iv blocks s dF dI) (hF : dF ⊆ dF')
    (hI : dI ⊆ dI') : SStruct iv blocks s dF' dI' := by
  refine ⟨h.fdom, fun x y hxy => hF (h.cv x y hxy), fun p hp => ?_, fun p hp => ?_⟩
  · rcases h.chains p hp with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (hF h1)
  · rcases h.edges p hp with h1 | h1 | ⟨r, hr, h2, h3⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl (hI h1))
    · refine Or.inr (Or.inr ⟨r, ?_, h2, h3⟩)
      rcases hr with hr | hr
      · exact Or.inl hr
      · exact Or.inr (hF hr)

omit [SampleableType Dg] [SampleableType E] [SampleableType C] in
/-- A recorded forward query keeps the state, or adds one pair and perhaps a rooted state. -/
theorem recordFwd_cases (σ : SimState Dg E C) (x y : SpongeState Dg E C) :
    σ.recordFwd x y = σ ∨ (σ.edges.lookup x = none ∧
      (σ.recordFwd x y).edges = (x, y) :: σ.edges ∧
      ∀ p ∈ (σ.recordFwd x y).chains, p ∈ σ.chains ∨ p.1 = y) := by
  rw [SimState.recordFwd_eq]
  split
  · exact Or.inl rfl
  · next hy =>
    right
    refine ⟨hy, ?_, ?_⟩
    · split <;> rfl
    · split
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact Or.inr rfl
        · exact Or.inl hp
      · exact fun p hp => Or.inl hp

/-- A duplexing call keeps the structure, with its answer among the new forward answers. -/
theorem SStruct.fStep {blocks : Dg × E → Prop} {σ : SimState Dg E C}
    {c : HCache Msg Dg (SpongeState Dg E C)} {dF dI dF' dI' : List (SpongeState Dg E C)}
    (h : SStruct iv blocks (σ, c) dF dI) (x : SpongeState Dg E C) {w}
    (hw : w ∈ support
      (((DuplexOracleSpec Msg Dg (SpongeState Dg E C)).randomOracle (.inr x)).run c))
    (hnew : c (.inr x) = none → w.1 ∈ dF') (hF : dF ⊆ dF') (hI : dI ⊆ dI') :
    w.1 ∈ dF' ∧ SStruct iv blocks (σ.recordFwd x w.1, w.2) dF' dI' := by
  obtain ⟨hle, hwx, hother⟩ := caches_of_mem_support_randomOracle_run _ _ hw
  have hw1 : w.1 ∈ dF' := by
    rcases hc : c (.inr x) with _ | v
    · exact hnew hc
    · have := hle hc
      rw [hwx] at this
      cases this
      exact hF (h.cv x _ hc)
  have h' := h.mono hF hI
  refine ⟨hw1, fDom_fStep (s := (σ, c)) (x := x) (z := (w.1, (σ.recordFwd x w.1, w.2))) h.fdom ?_,
    fun x' y hxy => ?_, ?_, ?_⟩
  · simp only [Duplex.fStep, support_map, Set.mem_image]
    exact ⟨w, hw, rfl⟩
  · by_cases hx : x' = x
    · subst hx
      rw [hwx] at hxy
      cases hxy
      exact hw1
    · rw [hother (.inr x') (by simpa using hx)] at hxy
      exact h'.cv x' y hxy
  · intro p hp
    rcases recordFwd_cases σ x w.1 with hr | ⟨-, -, hch⟩
    · rw [hr] at hp
      exact h'.chains p hp
    · rcases hch p hp with hp | hp
      · exact h'.chains p hp
      · exact Or.inr (hp ▸ hw1)
  · intro p hp
    rcases recordFwd_cases σ x w.1 with hr | ⟨-, hed, -⟩
    · rw [hr] at hp
      rcases h'.edges p hp with h1 | h1
      · exact Or.inl (hle h1)
      · exact Or.inr h1
    · rw [hed] at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Or.inl hwx
      · rcases h'.edges p hp with h1 | h1
        · exact Or.inl (hle h1)
        · exact Or.inr h1

omit [DecidableEq Msg] [SampleableType Dg] [SampleableType E] [DecidableEq Dg] [DecidableEq E]
  [XorOp Dg] [XorOp E] in
/-- The last block of a padding is no block of a duplexing call. -/
theorem not_blocks_of_unpad {blocks : Dg × E → Prop}
    (hblocks : P.LastBlockNotIn blocks) {β : List (Dg × E)} {B : Dg × E}
    (h : (P.unpad (β ++ [B])).isSome = true) : ¬ blocks B := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp h
  exact hblocks m β B ((P.unpad_eq_some_iff _ _).mp hm)

omit [DecidableEq Msg] [SampleableType Dg] [SampleableType E] [SampleableType C] [DecidableEq Dg]
  [DecidableEq E] in
/-- A forward query that ends a padded path keeps the structure. -/
theorem SStruct.rootedFinal {blocks : Dg × E → Prop}
    (hblocks : P.LastBlockNotIn blocks) {σ : SimState Dg E C}
    {c c' : HCache Msg Dg (SpongeState Dg E C)} {dF dI : List (SpongeState Dg E C)}
    (h : SStruct iv blocks (σ, c) dF dI) {x r : SpongeState Dg E C} {β : List (Dg × E)}
    (hch : chainOf σ.chains x = some (r, β))
    (hm : (P.unpad (β ++ [blockTo r x])).isSome = true)
    (hinr : ∀ x', c' (.inr x') = c (.inr x')) (a : SpongeState Dg E C) :
    SStruct iv blocks (σ.recordRooted x a (β ++ [blockTo r x]), c') (a :: dF) dI := by
  have h' := h.mono (List.subset_cons_self a dF) (fun _ h => h)
  refine ⟨fun x' hx' => ?_, fun x' y hxy => h'.cv x' y (by rwa [← hinr x']), fun p hp => ?_,
    fun p hp => ?_⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (h.fdom x' (by rwa [← hinr x']))
    exact List.mem_map.mpr ⟨e, List.mem_cons_of_mem _ he, rfl⟩
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact Or.inr List.mem_cons_self
    · exact h'.chains p hp
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact Or.inr (Or.inr ⟨r, h'.chains _ (mem_of_chainOf_eq_some hch),
        cap_eq_of_chainOf_eq_some hch, not_blocks_of_unpad hblocks hm⟩)
    · rcases h'.edges p hp with h1 | h1
      · exact Or.inl (by rw [hinr]; exact h1)
      · exact Or.inr h1

omit [DecidableEq Msg] [SampleableType Dg] [SampleableType E] [SampleableType C] in
/-- **A disagreement at a call of the discipline needs a capacity collision.** -/
theorem capCollision_of_disagree [Zero Dg] [Zero E] [LawfulXor Dg] [LawfulXor E]
    {blocks : Dg × E → Prop}
    (hblocks : P.LastBlockNotIn blocks) {s : FState Msg Dg E C}
    {b : Book (SpongeState Dg E C)} (h : SStruct iv blocks s b.dF b.dI)
    (hH : ∀ y ∈ b.hist, y ∈ b.dF) {x : SpongeState Dg E C}
    (hok : IsDuplexCall iv blocks b.hist x) (hd : Disagree P s x) : CapCollision iv b := by
  -- The call absorbs a block of the discipline into a base state.
  obtain ⟨base, hbase, hcap, hnf⟩ : ∃ base, (base = iv ∨ base ∈ b.dF) ∧ base.2 = x.2 ∧
      blocks (blockTo base x) := by
    obtain ⟨y, hy, B, hB, rfl⟩ := hok
    refine ⟨y, ?_, rfl, by rwa [blockTo_absorb]⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Or.inl rfl
    · exact Or.inr (hH y hy)
  have key : ∀ r, (r = iv ∨ r ∈ b.dF) → r.2 = x.2 → ¬ blocks (blockTo r x) → CapCollision iv b :=
    fun r hr hrx hrnf =>
      capCollision_of_ne hr hbase (fun hrb => hrnf (hrb ▸ hnf)) (hrx.trans hcap.symm)
  obtain ⟨σ, c⟩ := s
  simp only [Disagree] at hd
  rcases hy : σ.edges.lookup x with _ | y
  · simp only [hy, Duplex.RootedFinal] at hd
    rcases hd with hd | hd
    · rcases hch : chainOf σ.chains x with _ | ⟨r, β⟩
      · simp [hch] at hd
      · simp only [hch] at hd
        exact key r (h.chains _ (mem_of_chainOf_eq_some hch)) (cap_eq_of_chainOf_eq_some hch)
          (not_blocks_of_unpad hblocks hd)
    · exact absurd (h.fdom x hd) (notMem_map_fst_of_lookup_eq_none hy)
  · simp only [hy] at hd
    rcases h.edges _ (mem_of_lookup_eq_some hy) with h1 | h1 | ⟨r, hr, hrx, hrnf⟩
    · exact absurd h1 hd
    · exact capCollision_of_cross hbase h1 hcap
    · exact key r hr hrx hrnf

omit [SampleableType Dg] [SampleableType E] [SampleableType C] [DecidableEq Dg] [DecidableEq E]
  [DecidableEq C] [XorOp Dg] [XorOp E] in
/-- A raised flag stays explained once the new answers grow, when the step raises nothing. -/
theorem flag_mono {b b' : Book (SpongeState Dg E C)} (hF : b.dF.Sublist b'.dF)
    (hI : b.dI.Sublist b'.dI) (hflag : b'.flag → b.flag) (hviol : b.viol → b'.viol)
    (h : b.flag → CapCollision iv b ∨ b.viol) : b'.flag → CapCollision iv b' ∨ b'.viol := fun hf =>
  (h (hflag hf)).imp (capCollision_mono hF hI) hviol

/-- **Every step of the shadow world keeps its invariant.** -/
theorem sInv_step [Zero Dg] [Zero E] [LawfulXor Dg] [LawfulXor E] {blocks : Dg × E → Prop}
    (hblocks : P.LastBlockNotIn blocks)
    (t : (DuplexGameSpec (SpongeState Dg E C) Msg Dg).Domain)
    (s : FState Msg Dg E C × Book (SpongeState Dg E C)) (hs : SInv iv blocks s) {z}
    (hz : z ∈ support (((augShadow P (IsDuplexCall iv blocks)) t).run s)) :
    SInv iv blocks z.2 := by
  obtain ⟨⟨σ, c⟩, b⟩ := s
  obtain ⟨a, ⟨σ', c'⟩, b'⟩ := z
  rw [augShadow, QueryImpl.mem_support_extendState_run_iff] at hz
  obtain ⟨hw, hb⟩ := hz
  simp only at hw hb
  subst hb
  rcases t with ((n | x | y) | m) | x
  · rw [foldRom_shadow_inl, foldRom_coin_run] at hw
    simp only [support_map, Set.mem_image, Prod.mk.injEq] at hw
    obtain ⟨u, -, -, rfl, rfl⟩ := hw
    exact hs
  · rw [foldRom_shadow_inl, foldRom_fwd_run] at hw
    unfold fwdStep at hw
    split at hw
    · next y' hy =>
      simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hw
      obtain ⟨-, rfl, rfl⟩ := hw
      simpa [bookUpd, hy] using hs
    · next hy =>
      -- A new state: the oracle of duplexing calls has not answered there.
      have hc : c (.inr x) = none := by
        by_contra hc
        exact notMem_map_fst_of_lookup_eq_none hy (hs.st.fdom x hc)
      have hb : bookUpd P (IsDuplexCall iv blocks) (.inl (.inl (.inr (.inl x)))) (σ, c) a b =
          { b with dF := a :: b.dF } := by
        simp [bookUpd, hy, hc]
      rw [hb]
      have hflag := fun h => flag_mono (iv := iv) (b := b) (b' := { b with dF := a :: b.dF })
        (List.sublist_cons_self _ _) (List.Sublist.refl _) id id h
      split at hw
      · next r β hch =>
        split at hw
        · next m' hm =>
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff,
            Prod.mk.injEq] at hw
          obtain ⟨w, hw, ec, -, rfl, rfl, rfl⟩ := hw
          obtain ⟨-, -, hother⟩ := caches_of_mem_support_randomOracle_run _ _ hw
          exact ⟨hs.st.rootedFinal hblocks hch (by simp [hm]) (fun x' => hother _ (by simp)) _,
            fun y hy' => List.mem_cons_of_mem _ (hs.hist y hy'), hflag hs.flag⟩
        · simp only [Duplex.fStep, support_map, Set.mem_image, Prod.mk.injEq] at hw
          obtain ⟨w, hw, rfl, rfl, rfl⟩ := hw
          exact ⟨(hs.st.fStep x hw (fun _ => List.mem_cons_self) (List.subset_cons_self _ _)
            fun _ h => h).2, fun y hy' => List.mem_cons_of_mem _ (hs.hist y hy'), hflag hs.flag⟩
      · simp only [Duplex.fStep, support_map, Set.mem_image, Prod.mk.injEq] at hw
        obtain ⟨w, hw, rfl, rfl, rfl⟩ := hw
        exact ⟨(hs.st.fStep x hw (fun _ => List.mem_cons_self) (List.subset_cons_self _ _)
          fun _ h => h).2, fun y hy' => List.mem_cons_of_mem _ (hs.hist y hy'), hflag hs.flag⟩
  · rw [foldRom_shadow_inl, foldRom_inv_run] at hw
    unfold invStep at hw
    split at hw
    · next x' hx =>
      simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hw
      obtain ⟨-, rfl, rfl⟩ := hw
      simpa [bookUpd, hx] using hs
    · next hx =>
      simp only [support_map, Set.mem_image, Prod.mk.injEq] at hw
      obtain ⟨a', -, rfl, rfl, rfl⟩ := hw
      rw [SimState.recordInv_of_lookup_eq_none hx]
      have hb : bookUpd P (IsDuplexCall iv blocks) (.inl (.inl (.inr (.inr y)))) (σ, c) a' b =
          { b with dI := a' :: b.dI } := by
        simp [bookUpd, hx]
      rw [hb]
      have h' := hs.st.mono (dF' := b.dF) (fun _ h => h) (List.subset_cons_self a' b.dI)
      refine ⟨⟨fun x' hx' => ?_, h'.cv, h'.chains, fun p hp => ?_⟩, hs.hist,
        flag_mono (iv := iv) (b := b) (b' := { b with dI := a' :: b.dI }) (List.Sublist.refl _)
          (List.sublist_cons_self _ _) id id hs.flag⟩
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hs.st.fdom x' hx')
        exact List.mem_map.mpr ⟨e, List.mem_cons_of_mem _ he, rfl⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact Or.inr (Or.inl List.mem_cons_self)
        · exact h'.edges p hp
  · rw [foldRom_shadow_inl, foldRom_hash_run] at hw
    simp only [support_map, Set.mem_image, Prod.mk.injEq] at hw
    obtain ⟨w, hw, rfl, rfl, rfl⟩ := hw
    obtain ⟨-, -, hother⟩ := caches_of_mem_support_randomOracle_run _ _ hw
    have hinr : ∀ x', w.2 (.inr x') = c (.inr x') := fun x' => hother _ (by simp)
    refine ⟨⟨fun x' hx' => hs.st.fdom x' (by rwa [← hinr x']),
      fun x' y hxy => hs.st.cv x' y (by rwa [← hinr x']), hs.st.chains, fun p hp => ?_⟩,
      hs.hist, hs.flag⟩
    rcases hs.st.edges p hp with h1 | h1
    · exact Or.inl (by rw [hinr]; exact h1)
    · exact Or.inr h1
  · rw [foldRom_shadow_call_run] at hw
    simp only [Duplex.fStep, support_map, Set.mem_image, Prod.mk.injEq] at hw
    obtain ⟨w, hw, rfl, rfl, rfl⟩ := hw
    simp only [bookUpd]
    set dF' := if c (.inr x) = none then w.1 :: b.dF else b.dF with hdF'
    have hsub : b.dF.Sublist dF' := by
      rw [hdF']
      split_ifs
      · exact List.sublist_cons_self _ _
      · exact List.Sublist.refl _
    obtain ⟨hw1, hst⟩ := hs.st.fStep x hw (fun hc => by simp [hdF', hc]) hsub.subset
      fun _ h => h
    refine ⟨hst, fun y hy' => ?_, fun hf => ?_⟩
    · rcases List.mem_cons.mp hy' with rfl | hy'
      · exact hw1
      · exact hsub.subset (hs.hist y hy')
    · rcases hf with hf | hd
      · exact (hs.flag hf).imp (capCollision_mono hsub (List.Sublist.refl _)) Or.inl
      · by_cases hok : IsDuplexCall iv blocks b.hist x
        · exact Or.inl (capCollision_mono hsub (List.Sublist.refl _)
            (capCollision_of_disagree hblocks hs.st hs.hist hok hd))
        · exact Or.inr (Or.inr hok)

end Invariant

/-! ## Calls that break the discipline -/

section Discipline

variable [DecidableEq Msg] [SampleableType Dg] [SampleableType E] [SampleableType C]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [XorOp Dg] [XorOp E]
  (P : Padding Msg (Dg × E))

omit [DecidableEq Msg] [SampleableType Dg] [SampleableType E] [SampleableType C] in
/-- A step of the game itself leaves the duplexing answers and the flag of the discipline. -/
theorem bookUpd_inl (ok : List (SpongeState Dg E C) → SpongeState Dg E C → Prop)
    (t : (GameSpec (SpongeState Dg E C) Msg Dg).Domain) (s : FState Msg Dg E C) (a)
    (b : Book (SpongeState Dg E C)) :
    (bookUpd P ok (.inl t) s a b).hist = b.hist ∧ (bookUpd P ok (.inl t) s a b).viol = b.viol := by
  rcases t with (n | x | y) | m
  · exact ⟨rfl, rfl⟩
  · simp [bookUpd]
  · simp [bookUpd]
  · exact ⟨rfl, rfl⟩

/-- **Under the duplex discipline, no call breaks it.** -/
theorem not_viol_of_duplexCalls {ok : List (SpongeState Dg E C) → SpongeState Dg E C → Prop}
    {α : Type} (game : OracleComp (DuplexGameSpec (SpongeState Dg E C) Msg Dg) α) :
    ∀ hist, DuplexCalls ok game hist → ∀ (s : FState Msg Dg E C) (b : Book (SpongeState Dg E C)),
      b.hist = hist → ¬ b.viol →
        ∀ z ∈ support ((simulateQ (augShadow P ok) game).run (s, b)), ¬ z.2.2.viol := by
  induction game using OracleComp.inductionOn with
  | pure a =>
    intro hist _ s b _ hv z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hv
  | query_bind t k ih =>
    intro hist hD s b hb hv z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨us, hus, hz⟩ := hz
    rw [augShadow, QueryImpl.mem_support_extendState_run_iff] at hus
    obtain ⟨-, hus⟩ := hus
    obtain ⟨u, s', b'⟩ := us
    simp only at hus hz
    subst hus
    rcases t with t | x
    · -- A step of the game itself: the discipline continues from the same history.
      have hk : ∀ u, DuplexCalls ok (k u) hist := by
        rcases t with (n | q) | m
        · exact hD
        · rcases hist with _ | ⟨h, hist⟩
          · exact hD
          · exact hD.elim
        · exact hD
      obtain ⟨h1, h2⟩ := bookUpd_inl P ok t s u b
      exact ih u hist (hk u) s' _ (h1.trans hb) (h2 ▸ hv) z hz
    · obtain ⟨hok, hk⟩ := hD
      refine ih u (u :: hist) (hk u) s' _ (by simp [bookUpd, hb]) ?_ z hz
      simp only [bookUpd, not_or, not_not]
      exact ⟨hv, hb ▸ hok⟩

end Discipline

end EthLib.Cryptography.Sponge.Duplex
