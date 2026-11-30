module

public import EthLib.Cryptography.Proofs.Sponge.Duplex.Collision

/-!
# Proofs: the two worlds disagree with chance at most `N^2 / |C|`

Each new answer of the shadow world has a uniform capacity.

It meets one of at most `N` capacities with chance at most `N / |C|`.

A game makes at most `N` new answers.
-/

@[expose] public section

namespace EthLib.Cryptography.Sponge.Duplex

open OracleComp OracleSpec ENNReal LazyPermutation Indifferentiability Indiff

variable {Dg E C Msg : Type} [DecidableEq Msg] [SampleableType Dg] [SampleableType E]
  [SampleableType C] [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [XorOp Dg] [XorOp E]
  [Fintype C] (P : Padding Msg (Dg × E)) (iv : SpongeState Dg E C)

/-! ## The size of a book -/

/-- The number of new answers in a book. -/
def bookSize (b : Book (SpongeState Dg E C)) : ℕ := b.dF.length + b.dI.length

omit [DecidableEq Msg] [SampleableType Dg] [SampleableType E] [SampleableType C] [Fintype C] in
/-- A step adds at most its cost to the new answers. -/
theorem bookSize_bookUpd (hashCost : Msg → ℕ)
    (ok : List (SpongeState Dg E C) → SpongeState Dg E C → Prop)
    (t : (DuplexGameSpec (SpongeState Dg E C) Msg Dg).Domain) (s : FState Msg Dg E C) (a)
    (b : Book (SpongeState Dg E C)) :
    bookSize (bookUpd P ok t s a b) ≤ bookSize b + duplexQueryCost hashCost t := by
  rcases t with ((n | x | y) | m) | x
  · exact Nat.le_add_right _ _
  · simp only [bookUpd, bookSize, duplexQueryCost, queryCost]
    split_ifs
    all_goals (try simp only [List.length_cons])
    all_goals omega
  · simp only [bookUpd, bookSize, duplexQueryCost, queryCost]
    split_ifs
    all_goals (try simp only [List.length_cons])
    all_goals omega
  · exact Nat.le_add_right _ _
  · simp only [bookUpd, bookSize, duplexQueryCost]
    split_ifs
    all_goals (try simp only [List.length_cons])
    all_goals omega

omit [DecidableEq Msg] [SampleableType Dg] [SampleableType E] [SampleableType C] [DecidableEq Dg]
  [DecidableEq E] [DecidableEq C] [XorOp Dg] [XorOp E] [Fintype C] in
/-- The capacities of a book are one more than its new answers. -/
theorem length_capsOf (b : Book (SpongeState Dg E C)) :
    (capsOf iv b).length = bookSize b + 1 := by
  simp [capsOf, bookSize]

/-! ## One step -/

/-- A duplexing call gives a new answer with its capacity in `L` with chance at most `|L| / |C|`. -/
theorem prEvent_fStep_le (x : SpongeState Dg E C) (s : FState Msg Dg E C) (L : List C)
    (g : SpongeState Dg E C × FState Msg Dg E C → Prop)
    (hg : ∀ z, g z → s.2 (.inr x) = none ∧ z.1.2 ∈ L) :
    Pr{let z ← fStep x s}[g z] ≤ L.length / (Fintype.card C : ℝ≥0∞) := by
  rcases hc : s.2 (.inr x) with _ | v
  · have h : fStep x s = (fun u => (u, (s.1.recordFwd x u, s.2.cacheQuery (.inr x) u))) <$>
        ($ᵗ (SpongeState Dg E C)) := by
      simp [fStep, hc, map_eq_bind_pure_comp]
    rw [h, prEvent_map]
    exact (prEvent_mono_of_support _ _ (fun u => u.2 ∈ L) fun u _ hu => (hg _ hu).2).trans
      (prEvent_cap_mem_le L)
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z _ h => absurd (hg z h).1 (by simp [hc])]
    exact zero_le

/-- **A step makes a collision with chance at most its cost times `N / |C|`.** -/
theorem prEvent_capCollision_step (hashCost : Msg → ℕ)
    (ok : List (SpongeState Dg E C) → SpongeState Dg E C → Prop) (N : ℕ)
    (t : (DuplexGameSpec (SpongeState Dg E C) Msg Dg).Domain)
    (s : FState Msg Dg E C × Book (SpongeState Dg E C)) (hb : ¬ CapCollision iv s.2)
    (hN : bookSize s.2 + duplexQueryCost hashCost t ≤ N) :
    Pr{let z ← ((augShadow P ok) t).run s}[CapCollision iv z.2.2] ≤
      duplexQueryCost hashCost t * (N / (Fintype.card C : ℝ≥0∞)) := by
  obtain ⟨⟨σ, c⟩, b⟩ := s
  simp only [augShadow, QueryImpl.extendState_apply, bind_pure_comp, prEvent_map]
  simp only at hb hN
  have hL : bookSize b + 1 ≤ N →
      ((capsOf iv b).length : ℝ≥0∞) / (Fintype.card C) ≤ N / (Fintype.card C : ℝ≥0∞) :=
    fun h => by
      gcongr
      rw [length_capsOf]
      exact_mod_cast h
  rcases t with ((n | x | y) | m) | x
  · exact (prEvent_eq_zero_of_forall_mem_support _ _ fun z _ h => hb h).trans_le zero_le
  · simp only [duplexQueryCost, queryCost, Nat.cast_one, one_mul] at hN ⊢
    rw [foldRom_shadow_inl, foldRom_fwd_run]
    unfold fwdStep
    split
    · next y hy =>
      rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => ?_]
      · exact zero_le
      · simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact hb (by simpa [bookUpd, hy] using h)
    · next hy =>
      split
      · next r β hch =>
        split
        · next m' hm =>
          have hrf : RootedFinal P σ x := by simp [RootedFinal, hch, hm]
          refine (prEvent_bind_le_of_forall_le _ _ _ fun w => ?_).trans (hL hN)
          rw [bind_pure_comp, prEvent_map]
          refine (prEvent_mono_of_support _ _ (fun ec => ec.2 ∈ capsOf iv b)
            fun ec _ h => ?_).trans (prEvent_snd_mem_le _)
          simp only [bookUpd, hy, hrf, true_or, and_self, ite_true] at h
          exact cap_mem_of_capCollision_dF _ hb h
        · next hm =>
          have hrf : ¬ RootedFinal P σ x := by simp [RootedFinal, hch, hm]
          refine (prEvent_fStep_le x (σ, c) _ _ fun z h => ?_).trans (hL hN)
          simp only [bookUpd, hy, hrf, false_or, true_and] at h
          split_ifs at h with hc
          · exact ⟨hc, cap_mem_of_capCollision_dF _ hb h⟩
          · exact absurd h hb
      · next hch =>
        have hrf : ¬ RootedFinal P σ x := by simp [RootedFinal, hch]
        refine (prEvent_fStep_le x (σ, c) _ _ fun z h => ?_).trans (hL hN)
        simp only [bookUpd, hy, hrf, false_or, true_and] at h
        split_ifs at h with hc
        · exact ⟨hc, cap_mem_of_capCollision_dF _ hb h⟩
        · exact absurd h hb
  · simp only [duplexQueryCost, queryCost, Nat.cast_one, one_mul] at hN ⊢
    rw [foldRom_shadow_inl, foldRom_inv_run]
    unfold invStep
    split
    · next x' hx =>
      rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => ?_]
      · exact zero_le
      · simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact hb (by simpa [bookUpd, hx] using h)
    · next hx =>
      rw [prEvent_map]
      refine (prEvent_mono_of_support _ _ (fun a => a.2 ∈ capsOf iv b) fun a _ h => ?_).trans
        ((prEvent_cap_mem_le _).trans (hL hN))
      simp only [bookUpd, hx, ite_true] at h
      exact cap_mem_of_capCollision_dI _ hb h
  · exact (prEvent_eq_zero_of_forall_mem_support _ _ fun z _ h => hb h).trans_le zero_le
  · simp only [duplexQueryCost, Nat.cast_one, one_mul] at hN ⊢
    rw [foldRom_shadow_call_run]
    refine (prEvent_fStep_le x (σ, c) _ _ fun z h => ?_).trans (hL hN)
    simp only [bookUpd] at h
    split_ifs at h with hc
    · exact ⟨hc, cap_mem_of_capCollision_dF (b := b) _ hb (by simpa [CapCollision, capsOf] using h)⟩
    · exact (hb (by simpa [CapCollision, capsOf] using h)).elim

/-! ## A whole run -/

omit [DecidableEq Msg] [SampleableType Dg] [SampleableType E] [SampleableType C] [DecidableEq Dg]
  [DecidableEq E] [DecidableEq C] [XorOp Dg] [XorOp E] [Fintype C] in
/-- The empty book has no collision. -/
theorem not_capCollision_init : ¬ CapCollision iv (Book.init : Book (SpongeState Dg E C)) := by
  simp [CapCollision, capsOf, Book.init]

/-- **A game of cost `N` makes a capacity collision with chance at most `N^2 / |C|`.** -/
theorem prEvent_capCollision_le (hashCost : Msg → ℕ)
    (ok : List (SpongeState Dg E C) → SpongeState Dg E C → Prop) {α : Type}
    {game : OracleComp (DuplexGameSpec (SpongeState Dg E C) Msg Dg) α} {N : ℕ}
    (hN : WithinDuplexCost hashCost game N) :
    Pr{let z ← (simulateQ (augShadow P ok) game).run ((SimState.init iv, ∅), Book.init)}[
      CapCollision iv z.2.2] ≤
      N * (N / (Fintype.card C : ℝ≥0∞)) := by
  refine prEvent_bad_le_of_isQueryBound (impl := augShadow P ok)
    (fun b (s : FState Msg Dg E C × Book (SpongeState Dg E C)) => bookSize s.2 + b ≤ N)
    (fun s => CapCollision iv s.2)
    (fun b => (b : ℝ≥0∞) * (N / (Fintype.card C : ℝ≥0∞))) (fun t b s hc hs _ z hz _ => ?_)
    (fun t b s hc hs hbad => ?_) hN (by simp [bookSize, Book.init]) (not_capCollision_init iv)
  · -- A step adds at most its cost to the book, and the budget drops by the cost.
    rw [augShadow, QueryImpl.mem_support_extendState_run_iff] at hz
    have h := bookSize_bookUpd P hashCost ok t s.1 z.1 s.2
    rw [← hz.2] at h
    change bookSize s.2 + b ≤ N at hs
    change duplexQueryCost hashCost t ≤ b at hc
    change bookSize z.2.2 + (b - duplexQueryCost hashCost t) ≤ N
    omega
  · change bookSize s.2 + b ≤ N at hs
    change duplexQueryCost hashCost t ≤ b at hc
    refine (add_le_add (prEvent_capCollision_step P iv hashCost ok N t s hbad (by omega))
      le_rfl).trans
      (le_of_eq ?_)
    rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hc]

omit [DecidableEq Msg] [SampleableType Dg] [SampleableType E] [SampleableType C] [DecidableEq Dg]
  [DecidableEq E] [DecidableEq C] [XorOp Dg] [XorOp E] [Fintype C] in
/-- The invariant holds at the start. -/
theorem sInv_init [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [XorOp Dg] [XorOp E]
    (blocks : Dg × E → Prop) :
    SInv iv blocks (((SimState.init iv : SimState Dg E C),
      (∅ : HCache Msg Dg (SpongeState Dg E C))), Book.init) := by
  refine ⟨⟨fun x hx => absurd rfl hx, fun x y h => by simp at h, fun p hp => ?_,
    fun p hp => by simp [SimState.init] at hp⟩, fun y hy => by simp [Book.init] at hy,
    fun h => h.elim⟩
  simp only [SimState.init, List.mem_singleton] at hp
  subst hp
  exact Or.inl rfl

/-- **The two worlds disagree with chance at most `N^2 / |C|`**, under the duplex discipline. -/
theorem prEvent_flag_le [Zero Dg] [Zero E] [LawfulXor Dg] [LawfulXor E] (hashCost : Msg → ℕ)
    {blocks : Dg × E → Prop} (hblocks : P.LastBlockNotIn blocks) {α : Type}
    {game : OracleComp (DuplexGameSpec (SpongeState Dg E C) Msg Dg) α} {N : ℕ}
    (hN : WithinDuplexCost hashCost game N) (hD : DuplexCalls (IsDuplexCall iv blocks) game []) :
    Pr{let z ← (simulateQ (augShadow P (IsDuplexCall iv blocks)) game).run
        ((SimState.init iv, ∅), Book.init)}[z.2.2.flag] ≤
      N * (N / (Fintype.card C : ℝ≥0∞)) := by
  refine (prEvent_mono_of_support _ _ _ fun z hz hf => ?_).trans
    (prEvent_capCollision_le P iv hashCost _ hN)
  have hI := simulateQ_run_preserves_inv_of_query (augShadow P (IsDuplexCall iv blocks))
    (SInv iv blocks) (fun t s hs z hz => sInv_step hblocks t s hs hz) game _ (sInv_init iv blocks)
    z hz
  exact (hI.flag hf).resolve_right
    (not_viol_of_duplexCalls P game [] hD _ _ rfl (fun h => h) z hz)

end EthLib.Cryptography.Sponge.Duplex
