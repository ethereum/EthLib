module

public import EthLib.Cryptography.Proofs.BadOnBudget
public import EthLib.Cryptography.Proofs.Sponge.Commute
public import EthLib.Cryptography.Proofs.Sponge.Fresh
public import EthLib.Cryptography.Proofs.Sponge.Proj
import EthLib.Base.Proofs.List

/-!
# Proofs: a collision in the visible game is unlikely

A visible collision needs a new draw of the simulator to hit one of the visible capacities.

A hidden collision needs a value of a hidden path to hit a visible capacity or another hidden one.

The values of the hidden paths are drawn in the end phase, after the game.

Together they occur with chance at most `(N^2 + N) / |C|` for a game of cost `N`.
-/

@[expose] public section

namespace EthLib.Cryptography.Sponge.Indiff

open OracleComp OracleSpec ENNReal LazyPermutation Indifferentiability

/-! ## Collisions among the answers of the oracle on paths -/

variable {Dg E C Msg : Type}

section Coll

variable [DecidableEq Dg] [DecidableEq E] [DecidableEq Msg]
  [SampleableType Dg] [SampleableType E] [SampleableType C] [Fintype C]
  (P : Padding Msg (Dg × E))

/-- A capacity collision among the answers of the oracle on paths at the paths of `H`.

An answer at a path of `H` has a capacity in `K`, or the capacity of an answer at another path. -/
def Coll (H : Finset (List (Dg × E))) (K : List C) (c : ACache Msg Dg E C) : Prop :=
  ∃ β ∈ H, ∃ t, c (.inr β) = some t ∧
    (t.2 ∈ K ∨ ∃ γ ∈ H, γ ≠ β ∧ ∃ t', c (.inr γ) = some t' ∧ t'.2 = t.2)

/-- The capacities of the cached answers of the oracle on paths at the paths of `H`. -/
noncomputable def collCaps (H : Finset (List (Dg × E))) (c : ACache Msg Dg E C) : List C :=
  H.toList.filterMap fun γ => (c (.inr γ)).map Prod.snd

omit [DecidableEq Dg] [DecidableEq E] [DecidableEq Msg] [SampleableType Dg] [SampleableType E]
  [SampleableType C] [Fintype C] in
/-- At most one cached capacity per path of `H`. -/
theorem length_collCaps_le (H : Finset (List (Dg × E))) (c : ACache Msg Dg E C) :
    (collCaps H c).length ≤ H.card := by
  unfold collCaps
  exact (List.length_filterMap_le _ _).trans (by simp)

omit [SampleableType Dg] [SampleableType E] [SampleableType C] [Fintype C] in
/-- A collision after a new answer is an old one, or a capacity of the answer already present. -/
theorem coll_cacheQuery {H : Finset (List (Dg × E))} {K : List C} {c : ACache Msg Dg E C}
    {β : List (Dg × E)} (hβ : c (.inr β) = none) (t : SpongeState Dg E C)
    (h : Coll H K (c.cacheQuery (.inr β) t)) :
    Coll H K c ∨ t.2 ∈ K ++ collCaps H c := by
  obtain ⟨γ, hγ, t₀, ht₀, hcol⟩ := h
  by_cases hγβ : γ = β
  · subst hγβ
    rw [QueryCache.cacheQuery_self] at ht₀
    obtain rfl := Option.some.inj ht₀
    right
    rcases hcol with h | ⟨δ, hδ, hne, t', ht', heq⟩
    · exact List.mem_append_left _ h
    · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using hne)] at ht'
      refine List.mem_append_right _ ?_
      rw [← heq]
      simp only [collCaps, List.mem_filterMap, Finset.mem_toList, Option.map_eq_some_iff]
      exact ⟨δ, hδ, t', ht', rfl⟩
  · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using hγβ)] at ht₀
    rcases hcol with h | ⟨δ, hδ, hne, t', ht', heq⟩
    · exact Or.inl ⟨γ, hγ, t₀, ht₀, Or.inl h⟩
    · by_cases hδβ : δ = β
      · subst hδβ
        rw [QueryCache.cacheQuery_self] at ht'
        obtain rfl := Option.some.inj ht'
        right
        refine List.mem_append_right _ ?_
        rw [heq]
        simp only [collCaps, List.mem_filterMap, Finset.mem_toList, Option.map_eq_some_iff]
        exact ⟨γ, hγ, t₀, ht₀, rfl⟩
      · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using hδβ)] at ht'
        exact Or.inl ⟨γ, hγ, t₀, ht₀, Or.inr ⟨δ, hδ, hne, t', ht', heq⟩⟩

omit [DecidableEq Dg] [DecidableEq E] [DecidableEq Msg] [SampleableType Dg] [SampleableType E]
  [SampleableType C] [Fintype C] in
/-- A collision reads only the answers of the oracle on paths. -/
theorem coll_congr {H : Finset (List (Dg × E))} {K : List C} {c c' : ACache Msg Dg E C}
    (h : ∀ β, c' (.inr β) = c (.inr β)) : Coll H K c' ↔ Coll H K c := by
  simp only [Coll, h]

omit [DecidableEq Dg] [DecidableEq E] [DecidableEq Msg] [SampleableType Dg] [SampleableType E] in
/-- The second part of a uniform pair lands in a list with chance at most its length over `|C|`. -/
theorem prEvent_snd_mem_le [DecidableEq C] {X : Type} [SampleableType X] (L : List C) :
    Pr{let t ← $ᵗ (X × C)}[t.2 ∈ L] ≤ L.length / (Fintype.card C : ℝ≥0∞) :=
  SampleableType.prEvent_uniformSample_prod_le_of_forall_fst (fun t : X × C => t.2 ∈ L)
    fun _ => by
      simpa [List.mem_iff_get, eq_comm] using
        SampleableType.prEvent_uniformSample_exists_eq_le L.get

omit [DecidableEq Dg] [DecidableEq E] [DecidableEq Msg] in
/-- The capacity of a uniform state lands in a list with chance at most its length over `|C|`. -/
theorem prEvent_cap_mem_le [DecidableEq C] (L : List C) :
    Pr{let t ← $ᵗ (SpongeState Dg E C)}[t.2 ∈ L] ≤ L.length / (Fintype.card C : ℝ≥0∞) :=
  prEvent_snd_mem_le L

/-- **From a cache without a collision, a path value rarely makes one.**

It does so with chance at most `(|K| + |H|) / |C|`. -/
theorem prEvent_coll_pathValue [DecidableEq C] (H : Finset (List (Dg × E))) (K : List C)
    (β : List (Dg × E)) (c : ACache Msg Dg E C) (hc : ¬Coll H K c) :
    Pr{let z ← (simulateQ (ASpec Msg Dg E C).romImpl (pathValue P β)).run c}[Coll H K z.2] ≤
      (K.length + H.card) / (Fintype.card C : ℝ≥0∞) := by
  -- The hash part of the value leaves the answers of the oracle on paths alone.
  have hro : ∀ m, ∀ w ∈ support (((ASpec Msg Dg E C).randomOracle (.inl m)).run c),
      ¬Coll H K w.2 ∧ ∀ β, w.2 (.inr β) = c (.inr β) := by
    intro m w hw
    obtain ⟨-, -, hagree⟩ := caches_of_mem_support_randomOracle_run _ c hw
    have h : ∀ β, w.2 (.inr β) = c (.inr β) := fun β => hagree _ (by simp)
    exact ⟨(coll_congr h).not.mpr hc, h⟩
  -- The answer of the oracle on paths at `β`.
  have hT : ∀ c' : ACache Msg Dg E C, ¬Coll H K c' →
      Pr{let z ← ((ASpec Msg Dg E C).randomOracle (.inr β)).run c'}[Coll H K z.2] ≤
        (K.length + H.card) / (Fintype.card C : ℝ≥0∞) := by
    intro c' hc'
    rw [randomOracle.run_eq]
    rcases h : c' (.inr β) with _ | t
    · simp only [bind_pure_comp, prEvent_map]
      calc Pr{let t ← $ᵗ (SpongeState Dg E C)}[Coll H K (c'.cacheQuery (.inr β) t)]
          ≤ Pr{let t ← $ᵗ (SpongeState Dg E C)}[t.2 ∈ K ++ collCaps H c'] :=
            prEvent_mono _ _ _ fun t ht => (coll_cacheQuery h t ht).resolve_left hc'
        _ ≤ (K ++ collCaps H c').length / (Fintype.card C : ℝ≥0∞) := prEvent_cap_mem_le _
        _ ≤ (K.length + H.card) / (Fintype.card C : ℝ≥0∞) := by
            gcongr
            rw [List.length_append]
            exact_mod_cast Nat.add_le_add_left (length_collCaps_le H c') _
    · simp [hc']
  unfold pathValue
  split
  · next m hm =>
    simp only [simulateQ_bind, StateT.run_bind, run_queryRight, simulateQ_pure, StateT.run_pure]
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun w hw => ?_
    simp only [bind_pure_comp, prEvent_map]
    exact hT w.2 (hro m w hw).1
  · rw [run_queryRight]
    exact hT c hc

/-- From a cache without a collision, the queries of path values rarely make one.

They do so with chance at most `(|K| + |H|) / |C|` a block. -/
theorem prEvent_coll_skel [DecidableEq C] (H : Finset (List (Dg × E))) (K : List C)
    (pre bs : List (Dg × E)) (c : ACache Msg Dg E C) (hc : ¬Coll H K c) :
    Pr{let z ← (simulateQ (ASpec Msg Dg E C).romImpl (skel (C := C) P pre bs)).run c}[
      Coll H K z.2] ≤ bs.length * ((K.length + H.card) / (Fintype.card C : ℝ≥0∞)) := by
  induction bs generalizing pre c with
  | nil => simp [skel, hc]
  | cons B bs ih =>
    simp only [skel, simulateQ_bind, StateT.run_bind]
    refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun w => Coll H K w.2) _
      (ε := bs.length * ((K.length + H.card) / (Fintype.card C : ℝ≥0∞)))
      fun w _ hw => ?_).trans ?_
    · rw [drawSt_run, bind_map_left]
      exact prEvent_bind_le_of_forall_le _ _ _ fun u => ih _ w.2 hw
    · rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_one_mul, add_comm]
      gcongr
      exact prEvent_coll_pathValue P H K _ c hc

/-- From a cache without a collision, the end phase rarely makes one.

It does so with chance at most `(|K| + |H|) / |C|` a hashed block. -/
theorem prEvent_coll_endPhase [DecidableEq C] (H : Finset (List (Dg × E))) (K : List C)
    (ms : List Msg) (c : ACache Msg Dg E C) (hc : ¬Coll H K c) :
    Pr{let z ← (simulateQ (ASpec Msg Dg E C).romImpl (endPhase (C := C) P ms)).run c}[
      Coll H K z.2] ≤
      (ms.map fun m => (P.pad m).length).sum *
        ((K.length + H.card) / (Fintype.card C : ℝ≥0∞)) := by
  induction ms generalizing c with
  | nil => simp [endPhase, hc]
  | cons m ms ih =>
    simp only [endPhase, simulateQ_bind, StateT.run_bind]
    refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun w => Coll H K w.2) _
      (ε := (ms.map fun m => (P.pad m).length).sum *
        ((K.length + H.card) / (Fintype.card C : ℝ≥0∞)))
      fun w _ hw => ih w.2 hw).trans ?_
    rw [List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
    gcongr
    simpa using prEvent_coll_skel P H K [] (P.pad m) c hc

end Coll

/-! ## The visible game without the queries of path values -/

section Visible

variable [XorOp Dg] [XorOp E] [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [SampleableType Dg] [SampleableType E] [SampleableType C] [Fintype C]
  (P : Padding Msg (Dg × E)) (iv : SpongeState Dg E C)

/-- The visible game without the queries of path values, with the cache in its state. -/
noncomputable abbrev visF : QueryImpl (GameSpec (SpongeState Dg E C) Msg Dg)
    (StateT (VState Dg E C Msg × ACache Msg Dg E C) ProbComp) :=
  ((ASpec Msg Dg E C).romImpl.mapStateTBase (visImpl P iv false)).flattenStateT

omit [DecidableEq Msg] [Fintype C] in
/-- The hashed messages, the number of pairs and the flag after a visible step. -/
theorem visImpl_false_support (t : (GameSpec (SpongeState Dg E C) Msg Dg).Domain)
    (vs : VState Dg E C Msg) {z} (hz : z ∈ support ((visImpl P iv false t).run vs)) :
    z.2.2.1 = (match t with | .inr m => m :: vs.2.1 | _ => vs.2.1) ∧
    z.2.1.edges.length ≤ vs.1.edges.length + (match t with | .inl (.inr _) => 1 | _ => 0) ∧
    (z.2.2.2 = true → vs.2.2 = false → ∃ q, t = .inl (.inr q)) := by
  rcases t with (n | x | y) | m
  · simp [visImpl] at hz
    obtain ⟨u, rfl⟩ := hz
    exact ⟨rfl, by simp, fun h h' => by simp_all⟩
  · simp only [visImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨u, -, r, hr, rfl⟩ := hz
    refine ⟨rfl, ?_, fun _ _ => ⟨_, rfl⟩⟩
    unfold visFwd at hr
    split at hr
    · simp only [support_pure, Set.mem_singleton_iff] at hr
      subst hr
      simp
    · split at hr
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
        obtain ⟨v, -, rfl⟩ := hr
        simp
      · simp only [support_pure, Set.mem_singleton_iff] at hr
        subst hr
        simp
  · simp only [visImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    refine ⟨rfl, ?_, fun _ _ => ⟨_, rfl⟩⟩
    simp only [visInv]
    split <;> simp
  · simp only [visImpl, StateT.run_mk, Bool.false_eq_true, ↓reduceIte,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨d, -, rfl⟩ := hz
    exact ⟨rfl, by simp, fun h h' => by simp_all⟩

omit [Fintype C] in
/-- The outcomes of a folded visible step come from the unfolded step. -/
theorem visF_support (t : (GameSpec (SpongeState Dg E C) Msg Dg).Domain)
    (s : VState Dg E C Msg × ACache Msg Dg E C) {z} (hz : z ∈ support ((visF P iv t).run s)) :
    ∃ w ∈ support ((simulateQ (ASpec Msg Dg E C).romImpl
      ((visImpl P iv false t).run s.1)).run s.2), z = (w.1.1, (w.1.2, w.2)) := by
  rw [QueryImpl.flattenStateT_mapStateTBase_apply_run] at hz
  simp only [support_map, Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact ⟨w, hw, rfl⟩

omit [DecidableEq Msg] [Fintype C] in
/-- A raised flag stays raised along a visible step. -/
theorem visImpl_false_flag (t : (GameSpec (SpongeState Dg E C) Msg Dg).Domain)
    (vs : VState Dg E C Msg) {z} (hz : z ∈ support ((visImpl P iv false t).run vs))
    (h : vs.2.2 = true) : z.2.2.2 = true := by
  rcases t with (n | x | y) | m
  · simp [visImpl] at hz
    obtain ⟨u, rfl⟩ := hz
    exact h
  · simp only [visImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨u, -, r, -, rfl⟩ := hz
    simp [h]
  · simp only [visImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    simp [h]
  · simp only [visImpl, StateT.run_mk, Bool.false_eq_true, ↓reduceIte,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨d, -, rfl⟩ := hz
    exact h

omit [Fintype C] in
/-- The hashed messages and the flag after a folded visible step. -/
theorem visF_hashed_flag (t : (GameSpec (SpongeState Dg E C) Msg Dg).Domain)
    (s : VState Dg E C Msg × ACache Msg Dg E C) {z} (hz : z ∈ support ((visF P iv t).run s)) :
    z.2.1.2.1 = (match t with | .inr m => m :: s.1.2.1 | _ => s.1.2.1) ∧
    (z.2.1.2.2 = true → s.1.2.2 = false → ∃ q, t = .inl (.inr q)) ∧
    (s.1.2.2 = true → z.2.1.2.2 = true) := by
  obtain ⟨w, hw, rfl⟩ := visF_support P iv t s hz
  have hw' := fst_mem_support_of_mem_support_run_romImpl hw
  obtain ⟨h1, -, h3⟩ := visImpl_false_support P iv t s.1 hw'
  refine ⟨?_, h3, visImpl_false_flag P iv t s.1 hw'⟩
  rcases t with (n | q) | m <;> exact h1

/-- The size of a visible state: its pairs and the blocks of its hashed messages. -/
def vsize (vs : VState Dg E C Msg) : ℕ :=
  vs.1.edges.length + (vs.2.1.map fun m => (P.pad m).length).sum

omit [Fintype C] in
/-- A visible step raises the size by at most its cost. -/
theorem vsize_visF (t : (GameSpec (SpongeState Dg E C) Msg Dg).Domain)
    (s : VState Dg E C Msg × ACache Msg Dg E C) {z} (hz : z ∈ support ((visF P iv t).run s)) :
    vsize P z.2.1 ≤ vsize P s.1 + queryCost (fun m => (P.pad m).length) t := by
  obtain ⟨w, hw, rfl⟩ := visF_support P iv t s hz
  obtain ⟨h1, h2, -⟩ :=
    visImpl_false_support P iv t s.1 (fst_mem_support_of_mem_support_run_romImpl hw)
  rcases t with (n | q) | m
  · simp only [vsize, queryCost] at h1 h2 ⊢
    rw [h1]
    omega
  · simp only [vsize, queryCost] at h1 h2 ⊢
    rw [h1]
    omega
  · simp only [vsize, queryCost] at h1 h2 ⊢
    rw [h1, List.map_cons, List.sum_cons]
    omega

omit [XorOp Dg] [XorOp E] [DecidableEq C] [Fintype C] in
/-- A new path value meets an event of its rate rest and capacity at most as a uniform state. -/
theorem prEvent_pathValue_le (β : List (Dg × E)) (c : ACache Msg Dg E C) (h : c (.inr β) = none)
    (q : E × C → Prop) {ε : ℝ≥0∞}
    (hq : Pr{let t ← $ᵗ (SpongeState Dg E C)}[q (t.1.2, t.2)] ≤ ε) :
    Pr{let w ← (simulateQ (ASpec Msg Dg E C).romImpl (pathValue P β)).run c}[
      q (w.1.1.2, w.1.2)] ≤ ε := by
  rcases hm : P.unpad β with _ | m
  · rw [pathValue_run_fresh_none P hm c h, bind_pure_comp, prEvent_map]
    exact hq
  · rw [pathValue_run_fresh_some P hm c h]
    refine prEvent_bind_le_of_forall_le _ _ _ fun w => ?_
    rw [bind_pure_comp, prEvent_map]
    exact hq

omit [XorOp Dg] [XorOp E] in
/-- The capacity of a new path value lands in a list with chance at most its length over `|C|`. -/
theorem prEvent_pathValue_cap_le (β : List (Dg × E)) (c : ACache Msg Dg E C) (h : c (.inr β) = none)
    (L : List C) :
    Pr{let w ← (simulateQ (ASpec Msg Dg E C).romImpl (pathValue P β)).run c}[w.1.2 ∈ L] ≤
      L.length / (Fintype.card C : ℝ≥0∞) :=
  prEvent_pathValue_le P β c h (fun ec => ec.2 ∈ L) (prEvent_cap_mem_le L)

omit [Fintype C] in
/-- The step of the simulator at a new rooted state asks the value of its path. -/
theorem visFwd_run_rooted {σ : SimState Dg E C} {x s : SpongeState Dg E C} {β : List (Dg × E)}
    -- `x` has no pair yet, and `s` with the path `β` is the first rooted state of its capacity.
    (hy : σ.edges.lookup x = none) (hch : chainOf σ.chains x = some (s, β))
    (u : SpongeState Dg E C) (c : ACache Msg Dg E C) :
    -- The forward step at `x`, run with the random oracle on the cache `c`,
    (simulateQ (ASpec Msg Dg E C).romImpl (visFwd P x u σ)).run c =
      -- answers `w.1`, records the pair `(x, w.1)` and `w.1` as rooted, and reports its path.
      (fun w => ((w.1,
          ({ edges := (x, w.1) :: σ.edges
             chains := (w.1, β ++ [blockTo s x]) :: σ.chains } : SimState Dg E C),
          some (β ++ [blockTo s x], w.1)), w.2)) <$>
        -- `w` is the oracle's answer to the path `β` and the block of `x`, with the new cache.
        (simulateQ (ASpec Msg Dg E C).romImpl (pathValue P (β ++ [blockTo s x]))).run c := by
  simp only [visFwd, hy, hch]
  rw [simulateQ_bind, StateT.run_bind]
  simp [map_eq_bind_pure_comp]

omit [Fintype C] in
/-- The run of a visible forward step without the queries of path values. -/
theorem visImpl_false_fwd_run (x : SpongeState Dg E C) (vs : VState Dg E C Msg)
    (c : ACache Msg Dg E C) :
    (simulateQ (ASpec Msg Dg E C).romImpl
      ((visImpl P iv false (.inl (.inr (.inl x)))).run vs)).run c =
      ($ᵗ (SpongeState Dg E C)) >>= fun u => (fun w => ((w.1.1, (w.1.2.1, vs.2.1, vs.2.2 ||
        ((vs.1.edges.lookup x).isNone && decide (w.1.1.2 ∈ knownC iv vs.1)))), w.2)) <$>
        (simulateQ (ASpec Msg Dg E C).romImpl (visFwd P x u vs.1)).run c := by
  simp only [visImpl, StateT.run_mk]
  rw [simulateQ_bind, StateT.run_bind, drawSt_run]
  simp

omit [Fintype C] in
/-- The run of a visible inverse step. -/
theorem visImpl_false_inv_run (y : SpongeState Dg E C) (vs : VState Dg E C Msg)
    (c : ACache Msg Dg E C) :
    (simulateQ (ASpec Msg Dg E C).romImpl
      ((visImpl P iv false (.inl (.inr (.inr y)))).run vs)).run c =
      (fun u => (((visInv y u vs.1).1, ((visInv y u vs.1).2, vs.2.1, vs.2.2 ||
        (((vs.1.edges.map Prod.swap).lookup y).isNone && decide (u.2 ∈ knownC iv vs.1)))), c)) <$>
        ($ᵗ (SpongeState Dg E C)) := by
  simp only [visImpl, StateT.run_mk]
  rw [simulateQ_bind, StateT.run_bind, drawSt_run]
  simp

end Visible

/-- The visible capacities: two per pair and that of the initial state. -/
theorem length_knownC (iv : SpongeState Dg E C) (σ : SimState Dg E C) :
    (knownC iv σ).length = 2 * σ.edges.length + 1 := by
  rw [knownC, List.length_cons]
  exact congrArg (· + 1) (EthLib.Base.length_flatMap_eq_mul fun _ _ => rfl)

/-! ## The hidden paths -/

section Hidden

variable [DecidableEq Dg] [DecidableEq E] (P : Padding Msg (Dg × E)) (iv : SpongeState Dg E C)

omit [DecidableEq Dg] [DecidableEq E] in
/-- The prefixes of a list after the empty one are its nonempty prefixes. -/
theorem mem_tail_inits {bs β : List (Dg × E)} : β ∈ bs.inits.tail ↔ β ≠ [] ∧ β <+: bs := by
  cases bs with
  | nil => simp
  | cons B bs =>
    rw [List.inits_cons, List.tail_cons]
    cases β with
    | nil => simp
    | cons B' β => simp [List.mem_inits, List.cons_prefix_cons, and_comm, eq_comm]

/-- The hidden paths of a visible state. -/
def hiddenSet (vs : VState Dg E C Msg) : Finset (List (Dg × E)) :=
  ((vs.2.1.flatMap fun m => (P.pad m).inits.tail).filter fun β => β ∉ vPaths vs.1).toFinset

/-- The hidden paths of a visible state are the paths that are hidden. -/
theorem mem_hiddenSet {vs : VState Dg E C Msg} {β : List (Dg × E)} :
    β ∈ hiddenSet P vs ↔ Hidden P vs β := by
  simp [hiddenSet, Hidden, HPath, mem_tail_inits]

/-- There are at most as many hidden paths as hashed blocks. -/
theorem card_hiddenSet_le (vs : VState Dg E C Msg) :
    (hiddenSet P vs).card ≤ (vs.2.1.map fun m => (P.pad m).length).sum := by
  unfold hiddenSet
  refine (List.toFinset_card_le _).trans ((List.length_filter_le _ _).trans (le_of_eq ?_))
  simp [List.length_flatMap]

omit [DecidableEq Dg] [DecidableEq E] in
/-- The capacity of a cached path value is that of the answer of the oracle on paths. -/
theorem cachedPathValue_cap {c : ACache Msg Dg E C} {β : List (Dg × E)} {v : SpongeState Dg E C}
    (h : cachedPathValue P c β = some v) : ∃ t, c (.inr β) = some t ∧ t.2 = v.2 := by
  unfold cachedPathValue at h
  split at h
  · obtain ⟨d, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨t, ht, rfl⟩
  · exact ⟨v, h, rfl⟩

/-- A hidden collision is a collision among the answers at hidden paths. -/
theorem coll_of_hiddenCollision {vs : VState Dg E C Msg} {c : ACache Msg Dg E C}
    (h : HiddenCollision P iv vs c) :
    Coll (hiddenSet P vs) (knownC iv vs.1) c := by
  obtain ⟨β, v, hβ, hv, h⟩ := h
  obtain ⟨t, ht, htv⟩ := cachedPathValue_cap P hv
  refine ⟨β, (mem_hiddenSet P).mpr hβ, t, ht, ?_⟩
  rcases h with h | ⟨γ, w, hγ, hne, hw, hwv⟩
  · exact Or.inl (htv ▸ h)
  · obtain ⟨t', ht', htw⟩ := cachedPathValue_cap P hw
    exact Or.inr ⟨γ, (mem_hiddenSet P).mpr hγ, hne, t', ht', by rw [htw, hwv, htv]⟩

/-- Before the end phase, no hidden path has an answer of the oracle on paths. -/
theorem hidden_none_of_vStruct [XorOp Dg] [XorOp E] {vs : VState Dg E C Msg}
    {c : ACache Msg Dg E C} (hV : VStruct P iv vs.1 c) :
    ∀ γ ∈ hiddenSet P vs, c (.inr γ) = none := by
  intro γ hγ
  by_contra h
  exact ((mem_hiddenSet P).mp hγ).2 (hV.tFresh γ h)

/-- No hidden path has an answer of the oracle on paths before the end phase. -/
theorem not_coll_of_vStruct [XorOp Dg] [XorOp E] {vs : VState Dg E C Msg}
    {c : ACache Msg Dg E C}
    (hV : VStruct P iv vs.1 c) (K : List C) : ¬Coll (hiddenSet P vs) K c := by
  rintro ⟨β, hβ, t, ht, -⟩
  simp [hidden_none_of_vStruct P iv hV β hβ] at ht

end Hidden

/-! ## The collision bound -/

section Bound

variable [XorOp Dg] [XorOp E] [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [SampleableType Dg] [SampleableType E] [SampleableType C] [Fintype C]
  [Zero Dg] [Zero E] [LawfulXor Dg] [LawfulXor E]
  (P : Padding Msg (Dg × E)) (iv : SpongeState Dg E C)

omit [Fintype C] in
/-- The bookkeeping of the simulator holds along the visible game. -/
theorem vStruct_visF (t : (GameSpec (SpongeState Dg E C) Msg Dg).Domain)
    (s : VState Dg E C Msg × ACache Msg Dg E C) (hs : VStruct P iv s.1.1 s.2) {z}
    (hz : z ∈ support ((visF P iv t).run s)) : VStruct P iv z.2.1.1 z.2.2 := by
  obtain ⟨w, hw, rfl⟩ := visF_support P iv t s hz
  have h := visImpl_false_proj P iv t s.1
  have hw' : ((w.1.1, w.1.2.1), w.2) ∈ support ((simulateQ (ASpec Msg Dg E C).romImpl
      ((idealTImpl P t).run s.1.1)).run s.2) := by
    rw [← h, simulateQ_map, StateT.run_map, support_map]
    exact ⟨w, hw, rfl⟩
  exact vStruct_idealT t hs hw'

/-- **A visible collision, one step at a time.**

A visible step raises the flag with chance at most its cost times the visible capacities over `|C|`.
-/
theorem prEvent_visF_bad_le (t : (GameSpec (SpongeState Dg E C) Msg Dg).Domain)
    (s : VState Dg E C Msg × ACache Msg Dg E C) (hV : VStruct P iv s.1.1 s.2)
    (hb : ¬s.1.2.2 = true) :
    Pr{let z ← (visF P iv t).run s}[z.2.1.2.2 = true] ≤
      queryCost (fun m => (P.pad m).length) t *
        ((knownC iv s.1.1).length / (Fintype.card C : ℝ≥0∞)) := by
  rcases t with (n | q) | m
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => ?_]
    · exact zero_le
    · obtain ⟨w, hw, rfl⟩ := visF_support P iv _ s hz
      obtain ⟨-, -, h3⟩ := visImpl_false_support P iv _ s.1
        (fst_mem_support_of_mem_support_run_romImpl hw)
      obtain ⟨q, hq⟩ := h3 h (by simpa using hb)
      simp at hq
  · simp only [queryCost, Nat.cast_one, one_mul]
    simp only [Bool.not_eq_true] at hb
    rw [QueryImpl.flattenStateT_mapStateTBase_apply_run, prEvent_map]
    rcases q with x | y
    · rw [visImpl_false_fwd_run]
      rcases hy : s.1.1.edges.lookup x with _ | y
      · rcases hch : chainOf s.1.1.chains x with _ | ⟨σ₀, β⟩
        · simp only [visFwd, hy, hch, simulateQ_pure, StateT.run_pure, map_pure, bind_pure_comp,
            prEvent_map]
          refine (prEvent_mono _ _ _ fun u hu => ?_).trans (prEvent_cap_mem_le (knownC iv s.1.1))
          simpa [hb] using hu
        · simp only [visFwd_run_rooted P hy hch, Functor.map_map]
          refine prEvent_bind_le_of_forall_le _ _ _ fun u => ?_
          rw [prEvent_map]
          refine (prEvent_mono _ _ _ fun w hw => ?_).trans (prEvent_pathValue_cap_le P _ s.2
            (by by_contra h'; exact rootedPath_notMem hV hy hch (hV.tFresh _ h')) _)
          simpa [hb] using hw
      · simp only [visFwd, hy, simulateQ_pure, StateT.run_pure, map_pure]
        rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => ?_]
        · exact zero_le
        · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
          obtain ⟨u, -, rfl⟩ := hz
          simp [hb] at h
    · rw [visImpl_false_inv_run, prEvent_map]
      refine (prEvent_mono _ _ _ fun u hu => ?_).trans (prEvent_cap_mem_le (knownC iv s.1.1))
      simp only [hb, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hu
      exact hu.2
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => ?_]
    · exact zero_le
    · obtain ⟨w, hw, rfl⟩ := visF_support P iv _ s hz
      obtain ⟨-, -, h3⟩ := visImpl_false_support P iv _ s.1
        (fst_mem_support_of_mem_support_run_romImpl hw)
      obtain ⟨q, hq⟩ := h3 h (by simpa using hb)
      simp at hq

/-- The hidden capacities of `h` paths against `e ≤ p` pairs fit in what the potential leaves.

The potential of `p` paid calls leaves `N^2 + N - p^2`, and `p + h ≤ N`. -/
theorem endPhase_count_le {N e p h : ℕ} (he : e ≤ p) (hp : p + h ≤ N) :
    h * (2 * e + 1 + h) + p * p ≤ N * N + N := by
  nlinarith [Nat.mul_le_mul hp hp, Nat.mul_le_mul_left h he]

/-- A visible step of a game of cost `N` spends the potential of the budget it pays. -/
theorem visF_step_le
    -- The cost `N` of the game, the budget `b` left, and the query `t`.
    (N b : ℕ) (t : (GameSpec (SpongeState Dg E C) Msg Dg).Domain)
    -- The visible state with its cache.
    (s : VState Dg E C Msg × ACache Msg Dg E C)
    -- The bookkeeping of the simulator over path values holds at `s`.
    (hV : VStruct P iv s.1.1 s.2)
    -- The size of the visible state plus `b` is at most `N`.
    (hle : vsize P s.1 + b ≤ N)
    -- The cost of `t` is at most `b`.
    (hc : queryCost (fun m => (P.pad m).length) t ≤ b)
    -- The collision flag of `s` is down.
    (hbad : ¬s.1.2.2 = true) :
    -- The expected charge after the step is at most this, with `1` if the flag is raised.
    ∑' z, Pr{let y ← (visF P iv t).run s}[y = z] * (if z.2.1.2.2 = true then 1 else
      -- Otherwise the charge is the potential of `b` less the cost of `t`, at the new state.
      ((N * N + N - (N - (b - queryCost (fun m => (P.pad m).length) t) -
        (z.2.1.2.1.map fun m => (P.pad m).length).sum) *
        (N - (b - queryCost (fun m => (P.pad m).length) t) -
        (z.2.1.2.1.map fun m => (P.pad m).length).sum) : ℕ) : ℝ≥0∞) /
        (Fintype.card C : ℝ≥0∞)) ≤
      -- The bound is the potential of the budget `b` at `s`.
      ((N * N + N - (N - b - (s.1.2.1.map fun m => (P.pad m).length).sum) *
        (N - b - (s.1.2.1.map fun m => (P.pad m).length).sum) : ℕ) : ℝ≥0∞) /
        (Fintype.card C : ℝ≥0∞) := by
  set p := N - b - (s.1.2.1.map fun m => (P.pad m).length).sum with hp
  simp only [vsize] at hle
  have he : s.1.1.edges.length ≤ p := by omega
  rcases t with (n | q) | m
  -- A coin keeps the hashed messages and the flag.
  · refine (tsum_ite_le_prEvent_add _
      (fun z : _ × (VState Dg E C Msg × ACache Msg Dg E C) => z.2.1.2.2 = true) _
      (((N * N + N - p * p : ℕ) : ℝ≥0∞) / (Fintype.card C : ℝ≥0∞)) fun z hz _ => ?_).trans ?_
    · obtain ⟨h1, -, -⟩ := visF_hashed_flag P iv _ s hz
      simp only at h1
      simp [h1, queryCost, hp]
    · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hb => ?_, zero_add]
      obtain ⟨-, h3, -⟩ := visF_hashed_flag P iv _ s hz
      obtain ⟨q, hq⟩ := h3 hb (by simpa using hbad)
      simp at hq
  -- A permutation call keeps the hashed messages and spends one unit on the visible capacities.
  · simp only [queryCost] at hc
    have hp1 : p + 1 ≤ N := by omega
    refine (tsum_ite_le_prEvent_add _
      (fun z : _ × (VState Dg E C Msg × ACache Msg Dg E C) => z.2.1.2.2 = true) _
      (((N * N + N - (p + 1) * (p + 1) : ℕ) : ℝ≥0∞) / (Fintype.card C : ℝ≥0∞))
      fun z hz _ => ?_).trans ?_
    · obtain ⟨h1, -, -⟩ := visF_hashed_flag P iv _ s hz
      simp only at h1
      have : N - (b - 1) - (z.2.1.2.1.map fun m => (P.pad m).length).sum = p + 1 := by
        rw [h1]
        omega
      simp only [queryCost, this, le_refl]
    · refine (add_le_add (prEvent_visF_bad_le P iv _ s hV hbad) le_rfl).trans ?_
      rw [length_knownC]
      simp only [queryCost, Nat.cast_one, one_mul]
      rw [ENNReal.div_add_div_same, ← Nat.cast_add]
      gcongr
      have h2 : (p + 1) * (p + 1) = p * p + 2 * p + 1 := by ring
      have h3 : (p + 1) * (p + 1) ≤ N * N := Nat.mul_le_mul hp1 hp1
      omega
  -- A hash call never raises the flag, and its blocks move from the budget to the hashed ones.
  · refine (tsum_ite_le_prEvent_add _
      (fun z : _ × (VState Dg E C Msg × ACache Msg Dg E C) => z.2.1.2.2 = true) _
      (((N * N + N - p * p : ℕ) : ℝ≥0∞) / (Fintype.card C : ℝ≥0∞)) fun z hz _ => ?_).trans ?_
    · obtain ⟨h1, -, -⟩ := visF_hashed_flag P iv _ s hz
      simp only at h1
      simp only [queryCost] at hc ⊢
      have : N - (b - (P.pad m).length) - (z.2.1.2.1.map fun m => (P.pad m).length).sum = p := by
        rw [h1, List.map_cons, List.sum_cons]
        omega
      simp only [this, le_refl]
    · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hb => ?_, zero_add]
      obtain ⟨-, h3, -⟩ := visF_hashed_flag P iv _ s hz
      obtain ⟨q, hq⟩ := h3 hb (by simpa using hbad)
      simp at hq

/-- **The collision bound.**

Run the visible game without the queries of path values, then the end phase.

A game of cost `N` makes a visible or a hidden collision there.

It does so with chance at most `(N^2 + N) / |C|`. -/
theorem prEvent_visRun_le {α : Type} (oa : OracleComp (GameSpec (SpongeState Dg E C) Msg Dg) α)
    {N : ℕ} (hN : WithinCost (fun m => (P.pad m).length) oa N) :
    Pr{let z ← (simulateQ (ASpec Msg Dg E C).romImpl
        (visRun P iv false oa (SimState.init iv, [], false))).run ∅}[
      z.1.2.2.2 = true ∨ HiddenCollision P iv z.1.2 z.2] ≤
      ((N * N + N : ℕ) : ℝ≥0∞) / (Fintype.card C : ℝ≥0∞) := by
  set vs₀ : VState Dg E C Msg := (SimState.init iv, [], false)
  have hfold := simulateQ_mapStateTBase_run_eq_map_flattenStateT (ASpec Msg Dg E C).romImpl
    (visImpl P iv false) oa vs₀ (∅ : ACache Msg Dg E C)
  simp only [visRun, simulateQ_bind, StateT.run_bind]
  rw [hfold, bind_map_left]
  have hinit : VStruct P iv vs₀.1 (∅ : ACache Msg Dg E C) := vStruct_init
  rw [prEvent_bind_eq_tsum]
  -- The potential of a budget `b` reads the permutation calls already paid.
  --
  -- They are `N - b` less the hashed blocks.
  --
  -- A raised flag is charged one, and a run that ends without it its hidden capacities.
  refine (tsum_le_tsum fun z => ?_).trans ((tsum_le_of_isQueryBound
    (fun b s => VStruct P iv s.1.1 s.2 ∧ vsize P s.1 + b ≤ N) (fun s => s.1.2.2 = true)
    (fun b s => ((N * N + N - (N - b - (s.1.2.1.map fun m => (P.pad m).length).sum) *
      (N - b - (s.1.2.1.map fun m => (P.pad m).length).sum) : ℕ) : ℝ≥0∞) /
      (Fintype.card C : ℝ≥0∞))
    (fun s => (((s.1.2.1.map fun m => (P.pad m).length).sum *
      (2 * s.1.1.edges.length + 1 + (s.1.2.1.map fun m => (P.pad m).length).sum) : ℕ) :
      ℝ≥0∞) / (Fintype.card C : ℝ≥0∞))
    (fun t s hs z hz => (visF_hashed_flag P iv t s hz).2.2 hs)
    (fun t b s hc hs _ z hz _ => ⟨vStruct_visF P iv t s hs.1 hz, by
      have := vsize_visF P iv t s hz
      have := hs.2
      omega⟩)
    (fun t b s hc hs hbad => visF_step_le P iv N b t s hs.1 hs.2 hc hbad)
    (fun b s hs _ => ?_) hN (s := (vs₀, ∅)) ⟨hinit, by simp [vsize, vs₀, SimState.init]⟩
    (by simp [vs₀])).trans ?_)
  · -- An unreachable end of the visible run weighs nothing.
    by_cases hz : z ∈ support ((simulateQ (visF P iv) oa).run (vs₀, ∅))
    swap
    · simp [prEvent_eq_zero_of_not_mem_support _ hz]
    gcongr
    split_ifs with hzb
    · exact prEvent_le_one _
    -- The hidden collisions of the end phase.
    have hV := simulateQ_run_preserves_inv_of_query (visF P iv)
      (fun s => VStruct P iv s.1.1 s.2) (fun t s hs z hz => vStruct_visF P iv t s hs hz) oa _
      hinit z hz
    simp only [simulateQ_pure, StateT.run_pure, bind_pure_comp, prEvent_map]
    refine (prEvent_mono _ _ _ fun w hw => ?_).trans
      ((prEvent_coll_endPhase P (hiddenSet P z.2.1) (knownC iv z.2.1.1) z.2.1.2.1 z.2.2
        (not_coll_of_vStruct P iv hV _)).trans ?_)
    · rcases hw with hw | hw
      · exact absurd hw hzb
      · exact coll_of_hiddenCollision P iv hw
    · rw [mul_div_assoc']
      gcongr
      have h1 := card_hiddenSet_le P z.2.1
      rw [length_knownC]
      set h := (z.2.1.2.1.map fun m => (P.pad m).length).sum
      calc (h : ℝ≥0∞) * ((2 * z.2.1.1.edges.length + 1 : ℕ) + (hiddenSet P z.2.1).card)
          ≤ (h : ℝ≥0∞) * ((2 * z.2.1.1.edges.length + 1 : ℕ) + h) := by gcongr
        _ = ((h * (2 * z.2.1.1.edges.length + 1 + h) : ℕ) : ℝ≥0∞) := by push_cast; ring
  · -- The hidden capacities fit in what the potential leaves.
    gcongr
    have h := hs.2
    simp only [vsize] at h
    have := endPhase_count_le (N := N)
      (e := s.1.1.edges.length) (h := (s.1.2.1.map fun m => (P.pad m).length).sum)
      (p := N - b - (s.1.2.1.map fun m => (P.pad m).length).sum) (by omega) (by omega)
    omega
  · simp [vs₀]

end Bound
