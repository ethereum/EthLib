module

public import EthLib.Cryptography.Proofs.Sponge.Potential
public import EthLib.Cryptography.Proofs.Sponge.TightInv
public import EthLib.Cryptography.Proofs.Sponge.Agree

/-!
# Proofs: the collision bound of the tight sponge bound

The visible run and its end phase rarely break the simulator or make a hidden value hit a used one.

For a game of cost `N`, the chance is at most the potential of `N` draws plus `C(N, 2) / |E x C|`.
-/

@[expose] public section

namespace EthLib.Cryptography.Sponge.Indiff

open OracleComp OracleSpec ENNReal LazyPermutation Indifferentiability

/-! ## The weighted step -/

section Weighted

/-- An average of 1 and `c` is at most `c + x (1 - c)`, with weights `x` and `y`, `x + y <= 1`. -/
private theorem add_mul_le_add_mul_tsub {x y c : ℝ≥0∞} (hxy : x + y ≤ 1) (hc : c ≤ 1) :
    x + y * c ≤ c + x * (1 - c) := by
  have hx1 : x ≤ 1 := le_trans le_self_add hxy
  have hy : y ≤ 1 - x := ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top one_ne_top hx1) hxy
  have e1 : (1 - x) + x = 1 := tsub_add_cancel_of_le hx1
  have e2 : c + (1 - c) = 1 := add_tsub_cancel_of_le hc
  calc x + y * c ≤ x + (1 - x) * c := by gcongr
    _ = x * (c + (1 - c)) + (1 - x) * c := by rw [e2, mul_one]
    _ = ((1 - x) + x) * c + x * (1 - c) := by ring
    _ = c + x * (1 - c) := by rw [e1, one_mul]

/-- **The weighted step.**

A draw goes bad with chance at most `pc + ps`, and a good draw is followed by at most `c + w`.

Its cost is at most `c + pc (1 - c) + ps + w`, so the product potential `c` keeps its saving. -/
theorem tsum_mul_ite_le_of_prEvent_le {β : Type} (oa : ProbComp β) (bad : β → Prop)
    [DecidablePred bad]
    (f : β → ℝ≥0∞) {c w pc ps : ℝ≥0∞} (hc : c ≤ 1)
    (hf : ∀ z ∈ support oa, ¬ bad z → f z ≤ c + w)
    (hp : Pr{let z ← oa}[bad z] ≤ pc + ps) :
    ∑' z, Pr{let y ← oa}[y = z] * (if bad z then 1 else f z) ≤ c + pc * (1 - c) + ps + w := by
  have hx : Pr{let z ← oa}[bad z] = ∑' z, if bad z then Pr{let y ← oa}[y = z] else 0 :=
    prEvent_eq_tsum_ite oa bad
  have hy : Pr{let z ← oa}[¬ bad z] = ∑' z, if ¬ bad z then Pr{let y ← oa}[y = z] else 0 :=
    prEvent_eq_tsum_ite oa (fun z => ¬ bad z)
  have hxy : Pr{let z ← oa}[bad z] + Pr{let z ← oa}[¬ bad z] ≤ 1 := by
    rw [hx, hy, ← tsum_add]
    refine le_trans (le_of_eq (tsum_congr fun z => ?_)) (tsum_prEvent_le_one oa)
    by_cases h : bad z <;> simp [h]
  have hy1 : Pr{let z ← oa}[¬ bad z] ≤ 1 := le_trans le_add_self hxy
  have h1 : ∑' z, Pr{let y ← oa}[y = z] * (if bad z then 1 else f z) ≤
      Pr{let z ← oa}[bad z] + Pr{let z ← oa}[¬ bad z] * (c + w) := by
    rw [hx, hy, ← ENNReal.tsum_mul_right, ← tsum_add]
    refine tsum_le_tsum fun z => ?_
    by_cases hz : z ∈ support oa
    · by_cases h : bad z
      · simp [h]
      · simp only [h, ite_false, not_false_eq_true, ite_true, zero_add]
        exact mul_le_mul' le_rfl (hf z hz h)
    · simp [prEvent_eq_zero_of_not_mem_support _ hz]
  calc _ ≤ _ := h1
    _ ≤ Pr{let z ← oa}[bad z] + Pr{let z ← oa}[¬ bad z] * c + w := by
        rw [mul_add, ← add_assoc]
        exact add_le_add le_rfl (mul_le_of_le_one_left' hy1)
    _ ≤ c + Pr{let z ← oa}[bad z] * (1 - c) + w :=
        add_le_add (add_mul_le_add_mul_tsub hxy hc) le_rfl
    _ ≤ c + (pc + ps) * (1 - c) + w := add_le_add (add_le_add le_rfl (mul_le_mul' hp le_rfl)) le_rfl
    _ ≤ c + pc * (1 - c) + ps + w := by
        rw [add_mul]
        have : ps * (1 - c) ≤ ps := mul_le_of_le_one_right' tsub_le_self
        calc c + (pc * (1 - c) + ps * (1 - c)) + w ≤ c + (pc * (1 - c) + ps) + w :=
              add_le_add (add_le_add le_rfl (add_le_add le_rfl this)) le_rfl
          _ = c + pc * (1 - c) + ps + w := by ring

end Weighted

/-! ## A uniform state, or a fresh path value, rarely hits a list of states -/

section Rest

variable {Dg E C Msg : Type} [SampleableType Dg] [SampleableType E] [SampleableType C]

/-- A uniform state's rate rest and capacity hit a list `L` with chance at most `|L| / |E x C|`. -/
theorem prEvent_rest_mem_le [Fintype E] [Fintype C] [DecidableEq E] [DecidableEq C]
    (L : List (E × C)) :
    Pr{let t ← $ᵗ (SpongeState Dg E C)}[(t.1.2, t.2) ∈ L] ≤
      L.length / (Fintype.card (E × C) : ℝ≥0∞) := by
  have h := (uniform_rest_evalDistEq (Dg := Dg)
    (fun ec : E × C => (pure ec : ProbComp (E × C)))).prEvent_eq (fun ec => ec ∈ L)
  rw [bind_pure] at h
  have h2 : Pr{let t ← $ᵗ (SpongeState Dg E C)}[(t.1.2, t.2) ∈ L] =
      Pr{let z ← ($ᵗ (SpongeState Dg E C)) >>= fun t => (pure (t.1.2, t.2) : ProbComp (E × C))}[
        z ∈ L] := by
    rw [bind_pure_comp, prEvent_map]
  rw [h2, h]
  simpa [List.mem_iff_get, eq_comm] using SampleableType.prEvent_uniformSample_exists_eq_le L.get

variable [DecidableEq Dg] [DecidableEq E] [DecidableEq Msg]

/-- An unanswered path value hits a list `L` with chance at most `|L| / |E x C|`.

The oracle on paths has not answered the path.

It compares the rate rest and the capacity of the value with the list. -/
theorem prEvent_pathValue_rest_le [Fintype E] [Fintype C] [DecidableEq C]
    (P : Padding Msg (Dg × E)) (β : List (Dg × E)) (c : ACache Msg Dg E C)
    (h : c (.inr β) = none) (L : List (E × C)) :
    Pr{let w ← (simulateQ (ASpec Msg Dg E C).romImpl (pathValue P β)).run c}[
      (w.1.1.2, w.1.2) ∈ L] ≤ L.length / (Fintype.card (E × C) : ℝ≥0∞) := by
  rcases hm : P.unpad β with _ | m
  · rw [pathValue_run_fresh_none P hm c h, bind_pure_comp, prEvent_map]
    exact prEvent_rest_mem_le L
  · rw [pathValue_run_fresh_some P hm c h]
    refine prEvent_bind_le_of_forall_le _ _ _ fun w => ?_
    rw [bind_pure_comp, prEvent_map]
    exact prEvent_rest_mem_le L

end Rest

/-! ## The end phase, with the product potential

The `j`-th draw of the end phase avoids the used capacities and the `j - 1` earlier draws.
-/

section EndPhase

/-- A change of the predicate at one element of a list without duplicates adds at most one. -/
private theorem countP_le_countP_add_one {α : Type} {l : List α} {p q : α → Bool} {a : α}
    (hl : l.Nodup)
    (h : ∀ x, x ≠ a → p x = q x) : l.countP p ≤ l.countP q + 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx, hl'⟩ := List.nodup_cons.mp hl
    rw [List.countP_cons, List.countP_cons]
    by_cases hxa : x = a
    · subst hxa
      have hpq : l.countP p = l.countP q :=
        List.countP_congr fun y hy => by rw [h y fun h' => hx (h' ▸ hy)]
      rw [hpq]
      split_ifs <;> omega
    · have := ih hl'
      rw [h x hxa]
      split_ifs <;> omega

variable {Dg E C Msg : Type}

/-- A state collision at a path of `H`: an answer whose rate rest and capacity are in `L`. -/
def StateCollision (H : Finset (List (Dg × E))) (L : List (E × C)) (c : ACache Msg Dg E C) : Prop :=
  ∃ β ∈ H, ∃ t, c (.inr β) = some t ∧ (t.1.2, t.2) ∈ L

/-- A bad cache of the end phase: a capacity collision, or a state collision. -/
def EndBad (H : Finset (List (Dg × E))) (K : List C) (L : List (E × C))
    (c : ACache Msg Dg E C) : Prop :=
  Coll H K c ∨ StateCollision H L c

/-- A bad cache reads only the answers of the oracle on paths. -/
theorem endBad_congr {H : Finset (List (Dg × E))} {K : List C} {L : List (E × C)}
    {c c' : ACache Msg Dg E C} (h : ∀ β, c' (.inr β) = c (.inr β)) :
    EndBad H K L c' ↔ EndBad H K L c := by
  unfold EndBad StateCollision
  rw [coll_congr h]
  simp only [h]

/-- One more answer of the oracle on paths adds at most one capacity. -/
theorem length_collCaps_update {H : Finset (List (Dg × E))} {c c' : ACache Msg Dg E C}
    {β : List (Dg × E)} (h : ∀ γ, γ ≠ β → c' (.inr γ) = c (.inr γ)) :
    (collCaps H c').length ≤ (collCaps H c).length + 1 := by
  delta collCaps
  rw [List.length_filterMap_eq_countP, List.length_filterMap_eq_countP]
  exact countP_le_countP_add_one (Finset.nodup_toList H) fun γ hγ => by rw [h γ hγ]

/-- With no answer at a path of `H`, there are no capacities of `H`. -/
theorem collCaps_eq_nil {H : Finset (List (Dg × E))} {c : ACache Msg Dg E C}
    (h : ∀ γ ∈ H, c (.inr γ) = none) : collCaps H c = [] := by
  delta collCaps
  rw [List.filterMap_eq_nil_iff]
  intro γ hγ
  rw [h γ (Finset.mem_toList.mp hγ)]
  rfl

/-- With no answer at a path of `H`, the cache is not bad. -/
theorem not_endBad_of_none {H : Finset (List (Dg × E))} {K : List C} {L : List (E × C)}
    {c : ACache Msg Dg E C} (h : ∀ γ ∈ H, c (.inr γ) = none) : ¬ EndBad H K L c := by
  rintro (⟨β, hβ, t, ht, -⟩ | ⟨β, hβ, t, ht, -⟩) <;> simp [h β hβ] at ht

variable [DecidableEq Dg] [DecidableEq E] [DecidableEq Msg]

/-- A new answer at `β` makes a bad cache only by a capacity of `K` or of `H`, or a state of `L`. -/
theorem endBad_cacheQuery {H : Finset (List (Dg × E))} {K : List C} {L : List (E × C)}
    {c : ACache Msg Dg E C} {β : List (Dg × E)} (hβ : c (.inr β) = none)
    (t : SpongeState Dg E C) (h : EndBad H K L (c.cacheQuery (.inr β) t)) :
    EndBad H K L c ∨ t.2 ∈ K ++ collCaps H c ∨ (t.1.2, t.2) ∈ L := by
  rcases h with h | ⟨γ, hγ, t0, ht0, hL⟩
  · rcases coll_cacheQuery hβ t h with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
  · by_cases hγβ : γ = β
    · subst hγβ
      rw [QueryCache.cacheQuery_self] at ht0
      obtain rfl := Option.some.inj ht0
      exact Or.inr (Or.inr hL)
    · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using hγβ)] at ht0
      exact Or.inl (Or.inr ⟨γ, hγ, t0, ht0, hL⟩)

omit [DecidableEq Dg] [DecidableEq E] [DecidableEq Msg] in
/-- A cached path value reads the answer of the oracle on paths for its rate rest and capacity. -/
theorem cachedPathValue_rest {P : Padding Msg (Dg × E)} {c : ACache Msg Dg E C}
    {β : List (Dg × E)} {v : SpongeState Dg E C} (h : cachedPathValue P c β = some v) :
    ∃ t, c (.inr β) = some t ∧ t.1.2 = v.1.2 ∧ t.2 = v.2 := by
  rcases hm : P.unpad β with _ | m
  · have h' : c (.inr β) = some v := by
      delta cachedPathValue at h
      rw [hm] at h
      exact h
    exact ⟨v, h', rfl, rfl⟩
  · delta cachedPathValue at h
    rw [hm] at h
    obtain ⟨d, -, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h2
    exact ⟨t, ht, rfl, rfl⟩

section Pot

variable [SampleableType Dg] [SampleableType E] [SampleableType C] [Fintype E] [Fintype C]
  [DecidableEq C]

/-- The potential of the end phase with `n` draws left. -/
noncomputable def endPot (H : Finset (List (Dg × E))) (K : List C) (L : List (E × C))
    (c : ACache Msg Dg E C) (n : ℕ) : ℝ≥0∞ :=
  capPot (Fintype.card C) (K.length + (collCaps H c).length) n +
    n * (L.length / (Fintype.card (E × C) : ℝ≥0∞))

/-- A chance at most `a + b` and at most 1 is at most `min a 1 + b`. -/
private theorem le_min_add_of_le {x a b : ℝ≥0∞} (h : x ≤ a + b) (h1 : x ≤ 1) : x ≤ min a 1 + b := by
  rcases le_total a 1 with ha | ha
  · rw [min_eq_left ha]; exact h
  · rw [min_eq_right ha]; exact h1.trans le_self_add

open Classical in
/-- **One draw of the end phase** is charged to the potential of one more draw. -/
theorem endPot_pathValue_step (P : Padding Msg (Dg × E)) (H : Finset (List (Dg × E))) (K : List C)
    (L : List (E × C)) (β : List (Dg × E)) (n : ℕ) (c : ACache Msg Dg E C) (hc : ¬ EndBad H K L c)
    (f : SpongeState Dg E C × ACache Msg Dg E C → ℝ≥0∞)
    (hf : ∀ w ∈ support ((simulateQ (ASpec Msg Dg E C).romImpl (pathValue P β)).run c),
      ¬ EndBad H K L w.2 → f w ≤ endPot H K L w.2 n) :
    ∑' w, Pr{let y ← (simulateQ (ASpec Msg Dg E C).romImpl (pathValue P β)).run c}[y = w] *
      (if EndBad H K L w.2 then 1 else f w) ≤ endPot H K L c (n + 1) := by
  classical
  have hC0 : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  set k := K.length + (collCaps H c).length with hk
  set D := (Fintype.card (E × C) : ℝ≥0∞) with hD
  -- The frame of a draw: the other answers of the oracle on paths stay.
  have hframe : ∀ w ∈ support ((simulateQ (ASpec Msg Dg E C).romImpl (pathValue P β)).run c),
      ∀ γ, γ ≠ β → w.2 (.inr γ) = c (.inr γ) := fun w hw γ hγ =>
    (pathValue_support P β c hw).2.2 (.inr γ) (show ¬ (γ = β) from hγ)
  have hstep := tsum_mul_ite_le_of_prEvent_le
    ((simulateQ (ASpec Msg Dg E C).romImpl (pathValue P β)).run c)
    (fun w => EndBad H K L w.2) f (c := capPot (Fintype.card C) (k + 1) n)
    (w := n * (L.length / D)) (pc := min ((k : ℝ≥0∞) / Fintype.card C) 1)
    (ps := L.length / D) (capPot_le_one _ _ _) (fun w hw hb => ?_) ?_
  · refine hstep.trans ?_
    have hpc : min ((k : ℝ≥0∞) / Fintype.card C) 1 ≤ ENNReal.ofReal ((k : ℝ) / Fintype.card C) := by
      rw [ENNReal.ofReal_div_of_pos hC0, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      exact min_le_left _ _
    have h1 := capPot_step hC0 k n hpc (min_le_right _ _)
    unfold endPot
    rw [← hk]
    calc capPot (Fintype.card C) (k + 1) n + min ((k : ℝ≥0∞) / Fintype.card C) 1 *
          (1 - capPot (Fintype.card C) (k + 1) n) + L.length / D + n * (L.length / D)
        ≤ capPot (Fintype.card C) k (n + 1) + L.length / D + n * (L.length / D) := by
          gcongr
      _ = capPot (Fintype.card C) k (n + 1) + ((n + 1 : ℕ) : ℝ≥0∞) * (L.length / D) := by
          push_cast
          ring
  · -- A good outcome: one more capacity at most.
    refine (hf w hw hb).trans ?_
    unfold endPot
    have hlen := length_collCaps_update (H := H) (hframe w hw)
    gcongr
    exact capPot_mono_left hC0 (by omega) n
  · -- The chance of a bad outcome.
    refine le_min_add_of_le ?_ (prEvent_le_one _)
    rcases hβ : c (.inr β) with _ | t0
    · -- A fresh draw.
      have himp : ∀ w ∈ support ((simulateQ (ASpec Msg Dg E C).romImpl (pathValue P β)).run c),
          EndBad H K L w.2 → w.1.2 ∈ K ++ collCaps H c ∨ (w.1.1.2, w.1.2) ∈ L := by
        intro w hw hb
        obtain ⟨t, ht, ht1, ht2⟩ := cachedPathValue_rest (pathValue_support P β c hw).2.1
        have hagree : ∀ γ, w.2 (.inr γ) = (c.cacheQuery (.inr β) t) (.inr γ) := by
          intro γ
          by_cases hγ : γ = β
          · subst hγ
            rw [QueryCache.cacheQuery_self, ht]
          · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using hγ), hframe w hw γ hγ]
        rcases endBad_cacheQuery hβ t ((endBad_congr hagree).mp hb) with h | h | h
        · exact absurd h hc
        · exact Or.inl (ht2 ▸ h)
        · exact Or.inr (by rw [← ht1, ← ht2]; exact h)
      calc Pr{let w ← (simulateQ (ASpec Msg Dg E C).romImpl (pathValue P β)).run c}[
            EndBad H K L w.2]
          ≤ Pr{let w ← (simulateQ (ASpec Msg Dg E C).romImpl (pathValue P β)).run c}[
              w.1.2 ∈ K ++ collCaps H c ∨ (w.1.1.2, w.1.2) ∈ L] :=
            prEvent_mono_of_support _ _ _ himp
        _ ≤ Pr{let w ← (simulateQ (ASpec Msg Dg E C).romImpl (pathValue P β)).run c}[
              w.1.2 ∈ K ++ collCaps H c] +
            Pr{let w ← (simulateQ (ASpec Msg Dg E C).romImpl (pathValue P β)).run c}[
              (w.1.1.2, w.1.2) ∈ L] := prEvent_or_le _ _ _
        _ ≤ (K ++ collCaps H c).length / (Fintype.card C : ℝ≥0∞) + L.length / D :=
            add_le_add (prEvent_pathValue_cap_le P β c hβ _) (prEvent_pathValue_rest_le P β c hβ L)
        _ = (k : ℝ≥0∞) / Fintype.card C + L.length / D := by
            rw [List.length_append, hk]
    · -- A cached answer: nothing changes.
      have hnone : ∀ w ∈ support ((simulateQ (ASpec Msg Dg E C).romImpl (pathValue P β)).run c),
          ¬ EndBad H K L w.2 := by
        intro w hw hb
        have hagree : ∀ γ, w.2 (.inr γ) = c (.inr γ) := by
          intro γ
          by_cases hγ : γ = β
          · subst hγ
            rw [hβ]
            exact (pathValue_support P γ c hw).1 hβ
          · exact hframe w hw γ hγ
        exact hc ((endBad_congr hagree).mp hb)
      rw [prEvent_eq_zero_of_forall_mem_support _ _ hnone]
      exact bot_le

open Classical in
/-- **The blocks of one hashed message, then the rest**, are charged one draw a block. -/
theorem endPot_skel_bind (P : Padding Msg (Dg × E)) (H : Finset (List (Dg × E))) (K : List C)
    (L : List (E × C)) (n : ℕ) (k : OracleComp (unifSpec + ASpec Msg Dg E C) Unit)
    (hk : ∀ c', ¬ EndBad H K L c' →
      Pr{let z ← (simulateQ (ASpec Msg Dg E C).romImpl k).run c'}[EndBad H K L z.2] ≤
        endPot H K L c' n) :
    ∀ (bs pre : List (Dg × E)) (c : ACache Msg Dg E C), ¬ EndBad H K L c →
      Pr{let z ← (simulateQ (ASpec Msg Dg E C).romImpl (skel (C := C) P pre bs)).run c >>=
          fun w => (simulateQ (ASpec Msg Dg E C).romImpl k).run w.2}[EndBad H K L z.2] ≤
        endPot H K L c (n + bs.length) := by
  intro bs
  induction bs with
  | nil =>
    intro pre c hc
    simp only [skel, simulateQ_pure, StateT.run_pure, pure_bind, List.length_nil, Nat.add_zero]
    exact hk c hc
  | cons B bs ih =>
    intro pre c hc
    simp only [skel, simulateQ_bind, StateT.run_bind, bind_assoc]
    rw [prEvent_bind_eq_tsum, List.length_cons, ← Nat.add_assoc]
    refine le_trans ?_ (endPot_pathValue_step P H K L (pre ++ [B]) (n + bs.length) c hc
      (fun w => endPot H K L w.2 (n + bs.length)) (fun w _ _ => le_rfl))
    refine tsum_le_tsum fun w => mul_le_mul' le_rfl ?_
    by_cases hb : EndBad H K L w.2
    · simp only [hb, ite_true]
      exact prEvent_le_one _
    · simp only [hb, ite_false]
      rw [drawSt_run, bind_map_left]
      exact prEvent_bind_le_of_forall_le _ _ _ fun u => ih (pre ++ [B]) w.2 hb

/-- **The end phase** is charged one draw for each hashed block. -/
theorem endPot_endPhase (P : Padding Msg (Dg × E)) (H : Finset (List (Dg × E))) (K : List C)
    (L : List (E × C)) :
    ∀ (ms : List Msg) (c : ACache Msg Dg E C), ¬ EndBad H K L c →
      Pr{let z ← (simulateQ (ASpec Msg Dg E C).romImpl (endPhase (C := C) P ms)).run c}[
        EndBad H K L z.2] ≤ endPot H K L c (ms.map fun m => (P.pad m).length).sum := by
  intro ms
  induction ms with
  | nil =>
    intro c hc
    simp only [endPhase, simulateQ_pure, StateT.run_pure]
    rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_]
    · positivity
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hc
  | cons m ms ih =>
    intro c hc
    have := endPot_skel_bind P H K L _ (endPhase P ms) ih (P.pad m) [] c hc
    simp only [endPhase, simulateQ_bind, StateT.run_bind]
    rw [List.map_cons, List.sum_cons, Nat.add_comm]
    exact this

end Pot

end EndPhase

section Consistency

variable {Dg E C Msg : Type}

/-- The rate rests and capacities of the answers of the simulator. -/
def ansRest (σ : SimState Dg E C) : List (E × C) := σ.edges.map fun e => (e.2.1.2, e.2.2)

/-- The rate rests and capacities of the queries of the simulator. -/
def keyRest (σ : SimState Dg E C) : List (E × C) := σ.edges.map fun e => (e.1.1.2, e.1.2)

/-- There is one answer for each pair. -/
theorem length_ansRest (σ : SimState Dg E C) : (ansRest σ).length = σ.edges.length := by
  simp [ansRest]

/-- There is one query for each pair. -/
theorem length_keyRest (σ : SimState Dg E C) : (keyRest σ).length = σ.edges.length := by
  simp [keyRest]

/-- A recorded answer gives its rate rest and capacity. -/
theorem mem_ansRest {σ : SimState Dg E C} {v : SpongeState Dg E C}
    (h : v ∈ σ.edges.map Prod.snd) : (v.1.2, v.2) ∈ ansRest σ := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
  exact List.mem_map.mpr ⟨e, he, rfl⟩

/-- A recorded query gives its rate rest and capacity. -/
theorem mem_keyRest {σ : SimState Dg E C} {u : SpongeState Dg E C}
    (h : u ∈ σ.edges.map Prod.fst) : (u.1.2, u.2) ∈ keyRest σ := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
  exact List.mem_map.mpr ⟨e, he, rfl⟩

variable [XorOp Dg] [XorOp E] [DecidableEq Dg] [DecidableEq E] [DecidableEq C]

/-- A new forward query that is not rooted breaks consistency only at an answer. -/
theorem mem_answers_of_not_visCons_record {σ : SimState Dg E C} (hV : VisCons σ)
    {x u : SpongeState Dg E C} (hy : σ.edges.lookup x = none) (hch : chainOf σ.chains x = none)
    (h : ¬ VisCons (σ.record x u)) : u ∈ σ.edges.map Prod.snd := by
  by_contra hu
  exact h (visCons_cons hV (notMem_map_fst_of_lookup_eq_none hy) hu (Or.inl rfl)
    (Or.inr (cap_ne_of_chainOf_eq_none hch)) (fun _ _ p hp hpo => absurd hp hpo))

/-- A new inverse query breaks consistency only at a query or a rooted capacity. -/
theorem mem_of_not_visCons_record_inv {σ : SimState Dg E C} (hV : VisCons σ)
    {y u : SpongeState Dg E C}
    (hx : (σ.edges.map Prod.swap).lookup y = none) (h : ¬ VisCons (σ.record u y)) :
    u ∈ σ.edges.map Prod.fst ∨ u.2 ∈ σ.chains.map (fun p => p.1.2) := by
  by_contra hu
  push Not at hu
  refine h (visCons_cons hV hu.1 (notMem_map_snd_of_lookup_swap_eq_none hx) (Or.inl rfl)
    (Or.inr fun p hp hpu => hu.2 (List.mem_map.mpr ⟨p, hp, hpu⟩))
    (fun _ _ p hp hpo => absurd hp hpo))

section Lawful

variable [Zero Dg] [Zero E] [LawfulXor Dg] [LawfulXor E]

/-- A new rooted answer breaks consistency only at a used capacity or at an answer.

The used capacity is that of a rooted state, or the query capacity of a pair that is not rooted. -/
theorem mem_of_not_visCons_recordRooted {σ : SimState Dg E C} (hV : VisCons σ)
    {x s v : SpongeState Dg E C}
    {β : List (Dg × E)} (hy : σ.edges.lookup x = none) (hch : chainOf σ.chains x = some (s, β))
    (h : ¬ VisCons (σ.recordRooted x v (β ++ [blockTo s x]))) :
    v.2 ∈ σ.chains.map (fun p => p.1.2) ∨
      (∃ e ∈ σ.edges, ¬ RootedEdge σ e ∧ e.1.2 = v.2) ∨ v ∈ σ.edges.map Prod.snd := by
  by_contra hv
  push Not at hv
  obtain ⟨hcap, hun, hans⟩ := hv
  have hsβ := mem_of_chainOf_eq_some hch
  have hxB : absorb s (blockTo s x) = x := absorb_blockTo (cap_eq_of_chainOf_eq_some hch)
  refine h (visCons_cons hV (notMem_map_fst_of_lookup_eq_none hy) hans
    (Or.inr ⟨β ++ [blockTo s x], rfl, hcap⟩)
    (Or.inl ⟨s, β, blockTo s x, List.mem_cons_of_mem _ hsβ, List.mem_cons_self, hxB.symm⟩)
    (fun e he p hp hpo => ?_))
  rcases List.mem_cons.mp hp with rfl | hp
  · by_cases hr : RootedEdge σ e
    · obtain ⟨s', β', B', hs', -, hx'⟩ := hr
      have : e.1.2 = s'.2 := by rw [hx']; rfl
      intro hve
      exact hcap (List.mem_map.mpr ⟨(s', β'), hs', by rw [← this]; exact hve.symm⟩)
    · exact fun hve => hun e he hr hve.symm
  · exact absurd hp hpo

/-! ## Consistency only breaks once -/

/-- Consistency after a new rooted pair of the simulator gives consistency before it. -/
theorem VisCons.of_visFwd_rooted {P : Padding Msg (Dg × E)} {iv : SpongeState Dg E C}
    {σ : SimState Dg E C} {c : ACache Msg Dg E C} (hS : VStruct P iv σ c)
    {x s v : SpongeState Dg E C} {β : List (Dg × E)} (hy : σ.edges.lookup x = none)
    (hch : chainOf σ.chains x = some (s, β))
    (h : VisCons (σ.recordRooted x v (β ++ [blockTo s x]))) : VisCons σ :=
  VisCons.of_recordRooted h hS.chainEdge (rootedPath_notMem hS hy hch)

end Lawful

/-! ## A hidden collision is a bad cache of the end phase -/

omit [DecidableEq C] in
/-- **A hidden collision at a used capacity is a bad cache of the end phase.**

The capacities are one for each pair and that of the initial state.

The states are the answers of the recorded pairs. -/
theorem endBad_of_usedCollision {P : Padding Msg (Dg × E)} {iv : SpongeState Dg E C}
    {vs : VState Dg E C Msg} {c c' : ACache Msg Dg E C} (hS : VStruct P iv vs.1 c)
    (h : UsedCollision P vs c') :
    EndBad (hiddenSet P vs) (pairC iv vs.1) (ansRest vs.1) c' := by
  obtain ⟨β, v, hβ, hv, h⟩ := h
  obtain ⟨t, ht, ht1, ht2⟩ := cachedPathValue_rest hv
  have hβH : β ∈ hiddenSet P vs := (mem_hiddenSet P).mpr hβ
  rcases h with h | h | ⟨γ, w, hγ, hne, hw, hwv⟩
  · refine Or.inl ⟨β, hβH, t, ht, Or.inl ?_⟩
    rw [ht2]
    exact mem_pairC_of_mem_usedC hS.chainVal hS.chainEdge h
  · refine Or.inr ⟨β, hβH, t, ht, ?_⟩
    rw [ht1, ht2]
    exact mem_ansRest h
  · obtain ⟨t', ht', -, ht2'⟩ := cachedPathValue_rest hw
    exact Or.inl ⟨β, hβH, t, ht, Or.inr ⟨γ, (mem_hiddenSet P).mpr hγ, hne, t', ht',
      by rw [ht2', hwv, ht2]⟩⟩

end Consistency

section VisibleStep

variable {Dg E C Msg : Type} [XorOp Dg] [XorOp E] [DecidableEq Dg] [DecidableEq E] [DecidableEq C]

/-! ## The steps of the simulator, case by case -/

/-- A recorded forward query keeps the simulator. -/
theorem visFwd_recorded [SampleableType Dg] [SampleableType E] [SampleableType C]
    (P : Padding Msg (Dg × E)) {σ : SimState Dg E C} {x y : SpongeState Dg E C}
    (hy : σ.edges.lookup x = some y) (u : SpongeState Dg E C) :
    visFwd P x u σ = pure (y, σ, none) := by
  delta visFwd
  rw [hy]

/-- A new forward query that is not rooted records the uniform answer. -/
theorem visFwd_unrooted [SampleableType Dg] [SampleableType E] [SampleableType C]
    (P : Padding Msg (Dg × E)) {σ : SimState Dg E C} {x : SpongeState Dg E C}
    (hy : σ.edges.lookup x = none) (hch : chainOf σ.chains x = none) (u : SpongeState Dg E C) :
    visFwd P x u σ = pure (u, σ.record x u, none) := by
  delta visFwd
  rw [hy, hch]

omit [XorOp Dg] [XorOp E] in
/-- A new inverse query records the uniform answer. -/
theorem visInv_snd_new {σ : SimState Dg E C} {y : SpongeState Dg E C}
    (hx : (σ.edges.map Prod.swap).lookup y = none) (u : SpongeState Dg E C) :
    (visInv y u σ).2 = σ.record u y := by
  delta visInv
  rw [hx]

omit [XorOp Dg] [XorOp E] in
/-- A recorded inverse query keeps the simulator. -/
theorem visInv_snd_recorded {σ : SimState Dg E C} {x y : SpongeState Dg E C}
    (hx : (σ.edges.map Prod.swap).lookup y = some x) (u : SpongeState Dg E C) :
    (visInv y u σ).2 = σ := by
  delta visInv
  rw [hx]

variable [DecidableEq Msg] [SampleableType Dg] [SampleableType E] [SampleableType C]
  [Fintype E] [Fintype C]
  (P : Padding Msg (Dg × E)) (iv : SpongeState Dg E C)

omit [Fintype E] [Fintype C] in
/-- The simulator state after a visible step is the state after the step of the simulator. -/
theorem prEvent_visF_eq_idealT (t : (GameSpec (SpongeState Dg E C) Msg Dg).Domain)
    (s : VState Dg E C Msg × ACache Msg Dg E C) (p : SimState Dg E C → Prop) :
    Pr{let z ← (visF P iv t).run s}[p z.2.1.1] =
      Pr{let w ← (simulateQ (ASpec Msg Dg E C).romImpl ((idealTImpl P t).run s.1.1)).run s.2}[
        p w.1.2] := by
  rw [QueryImpl.flattenStateT_mapStateTBase_apply_run, prEvent_map, ← visImpl_false_proj P iv t s.1,
    simulateQ_map, StateT.run_map, prEvent_map]
  rfl

variable [Zero Dg] [Zero E] [LawfulXor Dg] [LawfulXor E]

/-- **A forward query breaks consistency with chance at most `(e + 1) / |C| + e / |E x C|`.** -/
theorem prEvent_idealT_fwd_notVisCons_le (x : SpongeState Dg E C) {σ : SimState Dg E C}
    {c : ACache Msg Dg E C} (hS : VStruct P iv σ c) (hV : VisCons σ) :
    Pr{let w ← (simulateQ (ASpec Msg Dg E C).romImpl
        ((idealTImpl P (.inl (.inr (.inl x)))).run σ)).run c}[¬ VisCons w.1.2] ≤
      (σ.edges.length + 1 : ℕ) / (Fintype.card C : ℝ≥0∞) +
        σ.edges.length / (Fintype.card (E × C) : ℝ≥0∞) := by
  rw [idealT_fwd_run]
  rcases hy : σ.edges.lookup x with _ | y
  · rcases hch : chainOf σ.chains x with _ | ⟨s, β⟩
    · -- A new state that is not rooted: an answer collision only.
      simp only [visFwd_unrooted P hy hch, simulateQ_pure, StateT.run_pure, map_pure]
      rw [bind_pure_comp, prEvent_map]
      calc Pr{let u ← $ᵗ (SpongeState Dg E C)}[¬ VisCons (σ.record x u)]
          ≤ Pr{let u ← $ᵗ (SpongeState Dg E C)}[(u.1.2, u.2) ∈ ansRest σ] :=
            prEvent_mono _ _ _ fun u hu =>
              mem_ansRest (mem_answers_of_not_visCons_record hV hy hch hu)
        _ ≤ (ansRest σ).length / (Fintype.card (E × C) : ℝ≥0∞) := prEvent_rest_mem_le _
        _ ≤ _ := by rw [length_ansRest]; exact le_add_self
    · -- A new rooted state: one of the capacities of the pairs, or an answer.
      refine prEvent_bind_le_of_forall_le _ _ _ fun u => ?_
      rw [prEvent_map, visFwd_run_rooted P hy hch u c, prEvent_map]
      have hfresh : c (.inr (β ++ [blockTo s x])) = none := by
        by_contra h'
        exact rootedPath_notMem hS hy hch (hS.tFresh _ h')
      calc Pr{let w ← (simulateQ (ASpec Msg Dg E C).romImpl
            (pathValue P (β ++ [blockTo s x]))).run c}[
            ¬ VisCons (σ.recordRooted x w.1 (β ++ [blockTo s x]))]
          ≤ Pr{let w ← (simulateQ (ASpec Msg Dg E C).romImpl
              (pathValue P (β ++ [blockTo s x]))).run c}[
              w.1.2 ∈ pairC iv σ ∨ (w.1.1.2, w.1.2) ∈ ansRest σ] := by
            refine prEvent_mono _ _ _ fun w hw => ?_
            rcases mem_of_not_visCons_recordRooted hV hy hch hw with h | ⟨e, he, hr, hev⟩ | h
            · obtain ⟨p, hp, hpv⟩ := List.mem_map.mp h
              exact Or.inl (hpv ▸ chain_cap_mem_pairC hS.chainVal hS.chainEdge hp)
            · exact Or.inl (hev ▸ mem_pairC_of_unrooted he hr)
            · exact Or.inr (mem_ansRest h)
        _ ≤ _ := prEvent_or_le _ _ _
        _ ≤ (pairC iv σ).length / (Fintype.card C : ℝ≥0∞) +
            (ansRest σ).length / (Fintype.card (E × C) : ℝ≥0∞) :=
            add_le_add (prEvent_pathValue_cap_le P _ c hfresh _)
              (prEvent_pathValue_rest_le P _ c hfresh _)
        _ = _ := by rw [length_pairC, length_ansRest]
  · -- A recorded query: nothing changes.
    refine prEvent_bind_le_of_forall_le _ _ _ fun u => ?_
    rw [prEvent_map, visFwd_recorded P hy u, simulateQ_pure, StateT.run_pure,
      prEvent_eq_zero_of_forall_mem_support _ _ fun w hw hb => ?_]
    · positivity
    · simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact hb hV

omit [Zero Dg] [Zero E] [LawfulXor Dg] [LawfulXor E] in
/-- **An inverse query breaks consistency with chance at most `(e + 1) / |C| + e / |E x C|`.** -/
theorem prEvent_idealT_inv_notVisCons_le (y : SpongeState Dg E C) {σ : SimState Dg E C}
    {c : ACache Msg Dg E C} (hS : VStruct P iv σ c) (hV : VisCons σ) :
    Pr{let w ← (simulateQ (ASpec Msg Dg E C).romImpl
        ((idealTImpl P (.inl (.inr (.inr y)))).run σ)).run c}[¬ VisCons w.1.2] ≤
      (σ.edges.length + 1 : ℕ) / (Fintype.card C : ℝ≥0∞) +
        σ.edges.length / (Fintype.card (E × C) : ℝ≥0∞) := by
  rw [idealT_inv_run, prEvent_map]
  rcases hx : (σ.edges.map Prod.swap).lookup y with _ | x
  · calc Pr{let u ← $ᵗ (SpongeState Dg E C)}[¬ VisCons (visInv y u σ, c).1.2]
        ≤ Pr{let u ← $ᵗ (SpongeState Dg E C)}[u.2 ∈ pairC iv σ ∨ (u.1.2, u.2) ∈ keyRest σ] := by
          refine prEvent_mono _ _ _ fun u hu => ?_
          simp only [visInv_snd_new hx u] at hu
          rcases mem_of_not_visCons_record_inv hV hx hu with h | h
          · exact Or.inr (mem_keyRest h)
          · obtain ⟨p, hp, hpu⟩ := List.mem_map.mp h
            exact Or.inl (hpu ▸ chain_cap_mem_pairC hS.chainVal hS.chainEdge hp)
      _ ≤ _ := prEvent_or_le _ _ _
      _ ≤ (pairC iv σ).length / (Fintype.card C : ℝ≥0∞) +
          (keyRest σ).length / (Fintype.card (E × C) : ℝ≥0∞) :=
          add_le_add (prEvent_cap_mem_le _) (prEvent_rest_mem_le _)
      _ = _ := by rw [length_pairC, length_keyRest]
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => ?_]
    · positivity
    · simp only [visInv_snd_recorded hx u] at hu
      exact hu hV

end VisibleStep

section VisiblePotential

variable {Dg E C Msg : Type} [XorOp Dg] [XorOp E] [DecidableEq Dg] [DecidableEq E] [DecidableEq C]
  [DecidableEq Msg] [SampleableType Dg] [SampleableType E] [SampleableType C]
  [Fintype E] [Fintype C] [Zero Dg] [Zero E] [LawfulXor Dg] [LawfulXor E]
  (P : Padding Msg (Dg × E)) (iv : SpongeState Dg E C)

/-! ## The bad states and the potential -/

/-- A bad visible state: the bookkeeping holds, and the simulator is not consistent. -/
def VisBad (s : VState Dg E C Msg × ACache Msg Dg E C) : Prop :=
  VStruct P iv s.1.1 s.2 ∧ ¬ VisCons s.1.1

/-- The hashed blocks of a visible state. -/
def hashedBlocks (vs : VState Dg E C Msg) : ℕ := (vs.2.1.map fun m => (P.pad m).length).sum

/-- The potential of a budget `b`, for `e` pairs and `h` hashed blocks.

It is the potential of `b + h` draws from `e + 1` on, plus `((b + h) e + C(b + h, 2)) / |E x C|`. -/
noncomputable def visPot (b : ℕ) (s : VState Dg E C Msg × ACache Msg Dg E C) : ℝ≥0∞ :=
  capPot (Fintype.card C) (s.1.1.edges.length + 1) (b + hashedBlocks P s.1) +
    (((b + hashedBlocks P s.1) * s.1.1.edges.length + (b + hashedBlocks P s.1).choose 2 : ℕ) :
      ℝ≥0∞) /
      (Fintype.card (E × C) : ℝ≥0∞)

/-- The charge of a good end: the end phase. -/
noncomputable def visEnd (s : VState Dg E C Msg × ACache Msg Dg E C) : ℝ≥0∞ :=
  capPot (Fintype.card C) (s.1.1.edges.length + 1) (hashedBlocks P s.1) +
    (hashedBlocks P s.1 : ℝ≥0∞) * (s.1.1.edges.length / (Fintype.card (E × C) : ℝ≥0∞))

omit [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg] [SampleableType Dg]
  [SampleableType E] [SampleableType C] [Fintype E] [Fintype C] [Zero Dg] [Zero E] [LawfulXor Dg]
  [LawfulXor E] in
/-- The first state of the simulator is consistent. -/
theorem visCons_init : VisCons (SimState.init iv : SimState Dg E C) :=
  ⟨by simp [SimState.init], by simp [SimState.init], by simp [SimState.init],
    by simp [SimState.init]⟩

omit [Fintype E] [Fintype C] [Zero Dg] [Zero E] [LawfulXor Dg] [LawfulXor E] in
/-- An outcome of a visible step projects onto an outcome of the simulator step. -/
theorem mem_support_idealT_of_visF (t : (GameSpec (SpongeState Dg E C) Msg Dg).Domain)
    (s : VState Dg E C Msg × ACache Msg Dg E C) {z} (hz : z ∈ support ((visF P iv t).run s)) :
    ((z.1, z.2.1.1), z.2.2) ∈ support ((simulateQ (ASpec Msg Dg E C).romImpl
      ((idealTImpl P t).run s.1.1)).run s.2) := by
  obtain ⟨w, hw, rfl⟩ := visF_support P iv t s hz
  have h := visImpl_false_proj P iv t s.1
  rw [← h, simulateQ_map, StateT.run_map, support_map]
  exact ⟨w, hw, rfl⟩

omit [Fintype E] [Fintype C] in
/-- Consistency after a step of the simulator gives consistency before it. -/
theorem visCons_of_idealT (t : (GameSpec (SpongeState Dg E C) Msg Dg).Domain)
    {σ : SimState Dg E C} {c : ACache Msg Dg E C} (hS : VStruct P iv σ c) {w}
    (hw : w ∈ support ((simulateQ (ASpec Msg Dg E C).romImpl ((idealTImpl P t).run σ)).run c))
    (h : VisCons w.1.2) : VisCons σ := by
  rcases t with (n | x | y) | m
  · rw [idealT_coin_run] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨u, -, rfl⟩ := hw
    exact h
  · rw [idealT_fwd_run] at hw
    simp only [mem_support_bind_iff, support_map, Set.mem_image] at hw
    obtain ⟨u, -, r, hr, rfl⟩ := hw
    rcases visFwd_support P x u σ c hr with ⟨y, hy, hrz⟩ | ⟨s, β, hy, hch, hv, hrz⟩ |
        ⟨hy, hch, hrz⟩
    · rw [hrz] at h
      exact h
    · rw [hrz] at h
      exact VisCons.of_visFwd_rooted hS hy hch h
    · rw [hrz] at h
      exact VisCons.of_record h
  · rw [idealT_inv_run] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨u, -, rfl⟩ := hw
    rcases hx : (σ.edges.map Prod.swap).lookup y with _ | x
    · rw [visInv_snd_new hx u] at h
      exact VisCons.of_record h
    · rw [visInv_snd_recorded hx u] at h
      exact h
  · rw [idealT_hash_run] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨w', -, rfl⟩ := hw
    exact h

/-! ## One step charged to the potential -/

omit [Fintype E] [Fintype C] [Zero Dg] [Zero E] [LawfulXor Dg] [LawfulXor E] in
/-- A coin keeps the simulator. -/
theorem visF_coin_sim (n : ℕ) (s : VState Dg E C Msg × ACache Msg Dg E C) {z}
    (hz : z ∈ support ((visF P iv (.inl (.inl n))).run s)) : z.2.1.1 = s.1.1 := by
  have h := mem_support_idealT_of_visF P iv _ s hz
  rw [idealT_coin_run] at h
  simp only [support_map, Set.mem_image] at h
  obtain ⟨u, -, hu⟩ := h
  exact (congrArg (fun w => w.1.2) hu).symm

omit [Fintype E] [Fintype C] [Zero Dg] [Zero E] [LawfulXor Dg] [LawfulXor E] in
/-- A hash query keeps the simulator. -/
theorem visF_hash_sim (m : Msg) (s : VState Dg E C Msg × ACache Msg Dg E C) {z}
    (hz : z ∈ support ((visF P iv (.inr m)).run s)) : z.2.1.1 = s.1.1 := by
  have h := mem_support_idealT_of_visF P iv _ s hz
  rw [idealT_hash_run] at h
  simp only [support_map, Set.mem_image] at h
  obtain ⟨w, -, hw⟩ := h
  exact (congrArg (fun w => w.1.2) hw).symm

omit [Fintype E] [Fintype C] [Zero Dg] [Zero E] [LawfulXor Dg] [LawfulXor E] in
/-- A permutation query adds at most one pair. -/
theorem visF_perm_edges (q : SpongeState Dg E C ⊕ SpongeState Dg E C)
    (s : VState Dg E C Msg × ACache Msg Dg E C) {z}
    (hz : z ∈ support ((visF P iv (.inl (.inr q))).run s)) :
    z.2.1.1.edges.length ≤ s.1.1.edges.length + 1 := by
  obtain ⟨w, hw, rfl⟩ := visF_support P iv _ s hz
  obtain ⟨-, h2, -⟩ :=
    visImpl_false_support P iv _ s.1 (fst_mem_support_of_mem_support_run_romImpl hw)
  exact h2

omit [XorOp Dg] [XorOp E] [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [SampleableType Dg] [SampleableType E] [SampleableType C] [Zero Dg] [Zero E] [LawfulXor Dg]
  [LawfulXor E] in
/-- After a permutation query, the potential of state collisions plus its charge is the old one. -/
theorem statePot_succ (n e : ℕ) :
    ((e : ℝ≥0∞) / (Fintype.card (E × C) : ℝ≥0∞)) +
      ((n * (e + 1) + n.choose 2 : ℕ) : ℝ≥0∞) / (Fintype.card (E × C) : ℝ≥0∞) =
      (((n + 1) * e + (n + 1).choose 2 : ℕ) : ℝ≥0∞) / (Fintype.card (E × C) : ℝ≥0∞) := by
  rw [ENNReal.div_add_div_same, ← Nat.cast_add]
  congr 2
  rw [Nat.choose_succ_succ, Nat.choose_one_right]
  ring

open Classical in
/-- **A visible step is charged to the potential.** -/
theorem visPot_step (t : (GameSpec (SpongeState Dg E C) Msg Dg).Domain) (b : ℕ)
    (s : VState Dg E C Msg × ACache Msg Dg E C) (hS : VStruct P iv s.1.1 s.2) (hV : VisCons s.1.1)
    (hc : queryCost (fun m => (P.pad m).length) t ≤ b) :
    ∑' z, Pr{let y ← (visF P iv t).run s}[y = z] *
      (if VisBad P iv z.2 then 1 else
        visPot P (b - queryCost (fun m => (P.pad m).length) t) z.2) ≤ visPot P b s := by
  have hC0 : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  rcases t with (n | q) | m
  · -- A coin changes nothing.
    simp only [queryCost, Nat.sub_zero]
    have hstep := tsum_mul_ite_le_of_prEvent_le ((visF P iv (.inl (.inl n))).run s)
      (fun z => VisBad P iv z.2)
      (fun z => visPot P b z.2)
      (c := capPot (Fintype.card C) (s.1.1.edges.length + 1) (b + hashedBlocks P s.1))
      (w := (((b + hashedBlocks P s.1) * s.1.1.edges.length + (b + hashedBlocks P s.1).choose 2 :
        ℕ) : ℝ≥0∞) /
        (Fintype.card (E × C) : ℝ≥0∞)) (pc := 0) (ps := 0) (capPot_le_one _ _ _)
      (fun z hz _ => le_of_eq ?_) ?_
    · refine hstep.trans (le_of_eq ?_)
      simp [visPot]
    · have h1 := visF_coin_sim P iv n s hz
      have h2 : z.2.1.2.1 = s.1.2.1 := (visF_hashed_flag P iv _ s hz).1
      simp only [visPot, hashedBlocks, h1, h2]
    · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hb => ?_]
      · positivity
      · exact hb.2 (visF_coin_sim P iv n s hz ▸ hV)
  · -- A permutation query.
    simp only [queryCost] at hc ⊢
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    set e := s.1.1.edges.length with he
    set h := hashedBlocks P s.1 with hh
    have hstep := tsum_mul_ite_le_of_prEvent_le ((visF P iv (.inl (.inr q))).run s)
      (fun z => VisBad P iv z.2)
      (fun z => visPot P (b + 1 - 1) z.2)
      (c := capPot (Fintype.card C) (e + 1 + 1) (b + h))
      (w := (((b + h) * (e + 1) + (b + h).choose 2 : ℕ) : ℝ≥0∞) / (Fintype.card (E × C) : ℝ≥0∞))
      (pc := min (((e + 1 : ℕ) : ℝ≥0∞) / Fintype.card C) 1)
      (ps := (e : ℝ≥0∞) / (Fintype.card (E × C) : ℝ≥0∞)) (capPot_le_one _ _ _)
      (fun z hz _ => ?_) ?_
    · refine hstep.trans ?_
      have hpc : min (((e + 1 : ℕ) : ℝ≥0∞) / Fintype.card C) 1 ≤
          ENNReal.ofReal (((e + 1 : ℕ) : ℝ) / Fintype.card C) := by
        rw [ENNReal.ofReal_div_of_pos hC0, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
        exact min_le_left _ _
      have h1 := capPot_step hC0 (e + 1) (b + h) hpc (min_le_right _ _)
      unfold visPot
      rw [← he, ← hh, add_assoc, statePot_succ, show b + 1 + h = b + h + 1 by omega]
      calc capPot (Fintype.card C) (e + 1 + 1) (b + h) +
            min (((e + 1 : ℕ) : ℝ≥0∞) / Fintype.card C) 1 *
              (1 - capPot (Fintype.card C) (e + 1 + 1) (b + h)) +
            (((b + h + 1) * e + (b + h + 1).choose 2 : ℕ) : ℝ≥0∞) / (Fintype.card (E × C) : ℝ≥0∞)
          ≤ capPot (Fintype.card C) (e + 1) (b + h + 1) +
            (((b + h + 1) * e + (b + h + 1).choose 2 : ℕ) : ℝ≥0∞) /
              (Fintype.card (E × C) : ℝ≥0∞) := by gcongr
        _ = _ := rfl
    · -- A good outcome: one more pair at most, the same hashed blocks.
      have hE := visF_perm_edges P iv q s hz
      have h2 : z.2.1.2.1 = s.1.2.1 := (visF_hashed_flag P iv _ s hz).1
      unfold visPot
      rw [show hashedBlocks P z.2.1 = h by rw [hh]; simp only [hashedBlocks, h2],
        Nat.add_sub_cancel]
      gcongr
      exact capPot_mono_left hC0 (by omega) _
    · -- A bad outcome breaks consistency.
      refine le_min_add_of_le ?_ (prEvent_le_one _)
      calc Pr{let z ← (visF P iv (.inl (.inr q))).run s}[VisBad P iv z.2]
          ≤ Pr{let z ← (visF P iv (.inl (.inr q))).run s}[¬ VisCons z.2.1.1] :=
            prEvent_mono _ _ _ fun z hb => hb.2
        _ = Pr{let w ← (simulateQ (ASpec Msg Dg E C).romImpl
              ((idealTImpl P (.inl (.inr q))).run s.1.1)).run s.2}[¬ VisCons w.1.2] :=
            prEvent_visF_eq_idealT P iv _ s (fun σ => ¬ VisCons σ)
        _ ≤ _ := by
            rcases q with x | y
            · exact prEvent_idealT_fwd_notVisCons_le P iv x hS hV
            · exact prEvent_idealT_inv_notVisCons_le P iv y hS hV
  · -- A hash query moves blocks from the budget to the hashed ones.
    simp only [queryCost] at hc ⊢
    have hstep := tsum_mul_ite_le_of_prEvent_le ((visF P iv (.inr m)).run s)
      (fun z => VisBad P iv z.2)
      (fun z => visPot P (b - (P.pad m).length) z.2)
      (c := capPot (Fintype.card C) (s.1.1.edges.length + 1) (b + hashedBlocks P s.1))
      (w := (((b + hashedBlocks P s.1) * s.1.1.edges.length + (b + hashedBlocks P s.1).choose 2 :
        ℕ) : ℝ≥0∞) /
        (Fintype.card (E × C) : ℝ≥0∞)) (pc := 0) (ps := 0) (capPot_le_one _ _ _)
      (fun z hz _ => le_of_eq ?_) ?_
    · refine hstep.trans (le_of_eq ?_)
      simp [visPot]
    · have h1 := visF_hash_sim P iv m s hz
      have h2 : z.2.1.2.1 = m :: s.1.2.1 := (visF_hashed_flag P iv _ s hz).1
      have h3 : b - (P.pad m).length + hashedBlocks P z.2.1 = b + hashedBlocks P s.1 := by
        simp only [hashedBlocks, h2, List.map_cons, List.sum_cons]
        omega
      simp only [visPot, h1, h3]
    · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hb => ?_]
      · positivity
      · exact hb.2 (visF_hash_sim P iv m s hz ▸ hV)

end VisiblePotential

section VisibleRun

variable {Dg E C Msg : Type} [XorOp Dg] [XorOp E] [DecidableEq Dg] [DecidableEq E] [DecidableEq C]
  [DecidableEq Msg] [SampleableType Dg] [SampleableType E] [SampleableType C]
  [Fintype E] [Fintype C] [Zero Dg] [Zero E] [LawfulXor Dg] [LawfulXor E]
  (P : Padding Msg (Dg × E)) (iv : SpongeState Dg E C)

omit [XorOp Dg] [XorOp E] [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [SampleableType Dg] [SampleableType E] [Zero Dg] [Zero E] [LawfulXor Dg]
  [LawfulXor E] in
/-- A good end is charged at most the potential of any budget. -/
theorem visEnd_le_visPot (b : ℕ) (s : VState Dg E C Msg × ACache Msg Dg E C) :
    visEnd P s ≤ visPot P b s := by
  have hC0 : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  unfold visEnd visPot
  gcongr
  · exact capPot_mono_right hC0 _ (by omega)
  · rw [← mul_div_assoc, ← Nat.cast_mul]
    gcongr
    calc hashedBlocks P s.1 * s.1.1.edges.length ≤ (b + hashedBlocks P s.1) * s.1.1.edges.length :=
          Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := Nat.le_add_right _ _

omit [DecidableEq C] [DecidableEq Msg] [SampleableType Dg] [SampleableType E] [SampleableType C]
  [Fintype E] [Fintype C] [Zero Dg] [Zero E] [LawfulXor Dg] [LawfulXor E] in
/-- Before the end phase, no hidden path has an answer of the oracle on paths. -/
theorem hidden_none_of_vStruct {vs : VState Dg E C Msg} {c : ACache Msg Dg E C}
    (hV : VStruct P iv vs.1 c) : ∀ γ ∈ hiddenSet P vs, c (.inr γ) = none := by
  intro γ hγ
  by_contra h
  exact ((mem_hiddenSet P).mp hγ).2 (hV.tFresh γ h)

open Classical in
/-- **The collision bound of the tight sponge bound.**

Run the visible game without the queries of path values, then the end phase.

A game of cost `N` rarely breaks the simulator, or makes a hidden value hit a used capacity.

The chance is at most the potential of `N` draws from 1 on, plus `C(N, 2) / |E x C|`. -/
theorem prEvent_visRun_le_tight {α : Type}
    (oa : OracleComp (GameSpec (SpongeState Dg E C) Msg Dg) α)
    {N : ℕ} (hN : WithinCost (fun m => (P.pad m).length) oa N) :
    Pr{let z ← (simulateQ (ASpec Msg Dg E C).romImpl
        (visRun P iv false oa (SimState.init iv, [], false))).run ∅}[
      ¬ VisCons z.1.2.1 ∨ UsedCollision P z.1.2 z.2] ≤
      capPot (Fintype.card C) 1 N +
        ((N.choose 2 : ℕ) : ℝ≥0∞) / (Fintype.card (E × C) : ℝ≥0∞) := by
  set vs0 : VState Dg E C Msg := (SimState.init iv, [], false)
  have hfold := simulateQ_mapStateTBase_run_eq_map_flattenStateT (ASpec Msg Dg E C).romImpl
    (visImpl P iv false) oa vs0 (∅ : ACache Msg Dg E C)
  simp only [visRun, simulateQ_bind, StateT.run_bind]
  rw [hfold, bind_map_left]
  have hinit : VStruct P iv vs0.1 (∅ : ACache Msg Dg E C) := vStruct_init
  rw [prEvent_bind_eq_tsum]
  refine (tsum_le_tsum fun z => ?_).trans ((tsum_le_of_isQueryBound
    (fun b s => VStruct P iv s.1.1 s.2 ∧ vsize P s.1 + b ≤ N) (VisBad P iv)
    (visPot P) (visEnd P)
    (fun t s hs z hz => ⟨vStruct_visF P iv t s hs.1 hz, fun hV =>
      hs.2 (visCons_of_idealT P iv t hs.1 (mem_support_idealT_of_visF P iv t s hz) hV)⟩)
    (fun t b s hc hs _ z hz _ => ⟨vStruct_visF P iv t s hs.1 hz, by
      have := vsize_visF P iv t s hz
      have := hs.2
      omega⟩)
    (fun t b s hc hs hbad => visPot_step P iv t b s hs.1
      (by by_contra h; exact hbad ⟨hs.1, h⟩) hc)
    (fun b s _ _ => visEnd_le_visPot P b s)
    hN (s := (vs0, ∅)) ⟨hinit, by simp [vsize, vs0, SimState.init]⟩
    (fun h => h.2 (visCons_init iv))).trans ?_)
  · -- An unreachable end of the visible run weighs nothing.
    by_cases hz : z ∈ support ((simulateQ (visF P iv) oa).run (vs0, ∅))
    swap
    · simp [prEvent_eq_zero_of_not_mem_support _ hz]
    gcongr
    split_ifs with hzb
    · exact prEvent_le_one _
    have hV := simulateQ_run_preserves_inv_of_query (visF P iv)
      (fun s => VStruct P iv s.1.1 s.2) (fun t s hs z hz => vStruct_visF P iv t s hs hz) oa _
      hinit z hz
    have hcons : VisCons z.2.1.1 := by
      by_contra h
      exact hzb ⟨hV, h⟩
    simp only [simulateQ_pure, StateT.run_pure, bind_pure_comp, prEvent_map]
    have hnone := hidden_none_of_vStruct P iv hV
    refine (prEvent_mono _ _ _ fun w hw => ?_).trans
      ((endPot_endPhase P (hiddenSet P z.2.1) (pairC iv z.2.1.1) (ansRest z.2.1.1) z.2.1.2.1 z.2.2
        (not_endBad_of_none hnone)).trans (le_of_eq ?_))
    · rcases hw with hw | hw
      · exact absurd hcons hw
      · exact endBad_of_usedCollision hV hw
    · unfold endPot visEnd hashedBlocks
      rw [collCaps_eq_nil hnone, length_pairC, length_ansRest]
      simp
  · simp [visPot, hashedBlocks, vs0, SimState.init]

end VisibleRun

end EthLib.Cryptography.Sponge.Indiff
