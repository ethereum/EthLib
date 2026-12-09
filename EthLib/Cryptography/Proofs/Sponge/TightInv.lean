module

public import EthLib.Cryptography.Proofs.Sponge.InvMain

/-!
# Proofs: the invariant of the combined game for the tight bound

Both views agree while the simulator is consistent and no hidden collision hits a used capacity.

There is at most one used capacity for each pair of the simulator, and that of the initial state.
-/

@[expose] public section

namespace EthLib.Cryptography.Sponge.Indiff

open OracleComp OracleSpec LazyPermutation Indifferentiability

/-! ## One capacity for each pair -/

section Count

variable {Dg E C Msg : Type} [XorOp Dg] [XorOp E]

/-- One capacity for each recorded pair, after the capacity of the initial state.

A rooted pair gives the capacity of its answer, and another pair the capacity of its query. -/
noncomputable def pairC (iv : SpongeState Dg E C) (σ : SimState Dg E C) : List C := by
  classical
  exact iv.2 :: σ.edges.map fun e => if RootedEdge σ e then e.2.2 else e.1.2

/-- The list has one capacity more than the simulator has pairs. -/
theorem length_pairC (iv : SpongeState Dg E C) (σ : SimState Dg E C) :
    (pairC iv σ).length = σ.edges.length + 1 := by
  simp [pairC]

/-- The capacity of the initial state is in the list. -/
theorem iv_mem_pairC (iv : SpongeState Dg E C) (σ : SimState Dg E C) : iv.2 ∈ pairC iv σ := by
  simp [pairC]

/-- A rooted pair puts the capacity of its answer in the list. -/
theorem mem_pairC_of_rooted {iv : SpongeState Dg E C} {σ : SimState Dg E C}
    {e : SpongeState Dg E C × SpongeState Dg E C} (he : e ∈ σ.edges) (hr : RootedEdge σ e) :
    e.2.2 ∈ pairC iv σ := by
  classical
  unfold pairC
  refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, ?_⟩)
  simp [hr]

/-- A pair that is not rooted puts the capacity of its query in the list. -/
theorem mem_pairC_of_unrooted {iv : SpongeState Dg E C} {σ : SimState Dg E C}
    {e : SpongeState Dg E C × SpongeState Dg E C} (he : e ∈ σ.edges) (hr : ¬ RootedEdge σ e) :
    e.1.2 ∈ pairC iv σ := by
  classical
  unfold pairC
  refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, ?_⟩)
  simp [hr]

/-- **The capacity of a rooted state is in the list.**

The hypotheses are two facts of every run: the values and the parents of the rooted states. -/
theorem chain_cap_mem_pairC {P : Padding Msg (Dg × E)} {iv : SpongeState Dg E C}
    {σ : SimState Dg E C} {c : ACache Msg Dg E C}
    (hval : ∀ p ∈ σ.chains, svC P iv c p.2 = some p.1)
    (hedge : ∀ p ∈ σ.chains, p.2 ≠ [] → ∃ q ∈ σ.chains, ∃ B,
      p.2 = q.2 ++ [B] ∧ (absorb q.1 B, p.1) ∈ σ.edges)
    {p : SpongeState Dg E C × List (Dg × E)} (hp : p ∈ σ.chains) : p.1.2 ∈ pairC iv σ := by
  by_cases hnil : p.2 = []
  · have h := hval p hp
    rw [hnil] at h
    have hiv : p.1 = iv := by simpa [svC] using h.symm
    rw [hiv]
    exact iv_mem_pairC iv σ
  · obtain ⟨q, hq, B, h1, h2⟩ := hedge p hp hnil
    have hr : RootedEdge σ (absorb q.1 B, p.1) := ⟨q.1, q.2, B, hq, by rw [← h1]; exact hp, rfl⟩
    exact mem_pairC_of_rooted h2 hr

/-- **The capacity of a recorded query is in the list.** -/
theorem fst_mem_pairC {P : Padding Msg (Dg × E)} {iv : SpongeState Dg E C}
    {σ : SimState Dg E C} {c : ACache Msg Dg E C}
    (hval : ∀ p ∈ σ.chains, svC P iv c p.2 = some p.1)
    (hedge : ∀ p ∈ σ.chains, p.2 ≠ [] → ∃ q ∈ σ.chains, ∃ B,
      p.2 = q.2 ++ [B] ∧ (absorb q.1 B, p.1) ∈ σ.edges)
    {e : SpongeState Dg E C × SpongeState Dg E C} (he : e ∈ σ.edges) : e.1.2 ∈ pairC iv σ := by
  by_cases hr : RootedEdge σ e
  · obtain ⟨s, β, B, hs, -, hx⟩ := hr
    have hcap : e.1.2 = s.2 := by rw [hx]; rfl
    rw [hcap]
    exact chain_cap_mem_pairC hval hedge hs
  · exact mem_pairC_of_unrooted he hr

/-- **The used capacities are in the list**, so they are among `e + 1` capacities for `e` pairs. -/
theorem mem_pairC_of_mem_usedC {P : Padding Msg (Dg × E)} {iv : SpongeState Dg E C}
    {σ : SimState Dg E C} {c : ACache Msg Dg E C}
    (hval : ∀ p ∈ σ.chains, svC P iv c p.2 = some p.1)
    (hedge : ∀ p ∈ σ.chains, p.2 ≠ [] → ∃ q ∈ σ.chains, ∃ B,
      p.2 = q.2 ++ [B] ∧ (absorb q.1 B, p.1) ∈ σ.edges)
    {k : C} (hk : k ∈ usedC σ) : k ∈ pairC iv σ := by
  rcases List.mem_append.mp hk with h | h
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    exact chain_cap_mem_pairC hval hedge hp
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact fst_mem_pairC hval hedge he

end Count

variable {Dg E C Msg : Type} {P : Padding Msg (Dg × E)} {iv : SpongeState Dg E C}

/-! ## Facts that read only part of the state -/

/-- Recording a pair keeps the used capacities. -/
theorem mem_usedC_record {σ : SimState Dg E C} {x y : SpongeState Dg E C} {k : C}
    (h : k ∈ usedC σ) : k ∈ usedC (σ.record x y) := by
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

/-- Recording a rooted pair keeps the used capacities. -/
theorem mem_usedC_recordRooted {σ : SimState Dg E C} {x y : SpongeState Dg E C}
    {β : List (Dg × E)} {k : C} (h : k ∈ usedC σ) : k ∈ usedC (σ.recordRooted x y β) := by
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ h)
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

/-- The hidden paths read only the rooted paths and the hashed messages. -/
theorem hidden_congr {cs cs' : CState Dg E C Msg} (h1 : cs'.sim.chains = cs.sim.chains)
    (h2 : cs'.hashed = cs.hashed) (β : List (Dg × E)) : Hidden P cs'.vis β ↔ Hidden P cs.vis β := by
  show HPath P cs'.hashed β ∧ β ∉ cs'.sim.chains.map Prod.snd ↔
    HPath P cs.hashed β ∧ β ∉ cs.sim.chains.map Prod.snd
  rw [h1, h2]

/-- A hidden collision at a used capacity reads only the simulator and the hashed messages. -/
theorem usedCollision_congr {cs cs' : CState Dg E C Msg} {c : ACache Msg Dg E C}
    (h1 : cs'.sim = cs.sim)
    (h2 : cs'.hashed = cs.hashed) : UsedCollision P cs'.vis c ↔ UsedCollision P cs.vis c := by
  show UsedCollision P (cs'.sim, cs'.hashed, cs'.bad) c ↔
    UsedCollision P (cs.sim, cs.hashed, cs.bad) c
  rw [h1, h2]
  exact Iff.rfl

/-! ## The steps of the combined game, case by case -/

section Comp

variable [DecidableEq Dg] [DecidableEq E] [DecidableEq C]

/-- A new forward query that is not rooted adds its pair to the full view. -/
theorem fwdOut_unrooted_all {cs : CState Dg E C Msg} {x : SpongeState Dg E C}
    (u : SpongeState Dg E C) (σ' : SimState Dg E C) (hA : cs.all.lookup x = none) :
    (fwdOut P iv cs x u (u, σ', none)).2.all = (x, u) :: cs.all := by
  delta fwdOut
  rw [hA]

/-- A new forward query that is not rooted keeps the flag of a differing answer. -/
theorem fwdOut_unrooted_diff {cs : CState Dg E C Msg} {x : SpongeState Dg E C}
    (u : SpongeState Dg E C) (σ' : SimState Dg E C) (hA : cs.all.lookup x = none) :
    (fwdOut P iv cs x u (u, σ', none)).2.diff = cs.diff := by
  delta fwdOut
  rw [hA]
  exact (by simp : (cs.diff || decide (u ≠ u)) = cs.diff)

/-- The inverse step keeps the hashed messages. -/
theorem invOut_hashed (cs : CState Dg E C Msg) (y u : SpongeState Dg E C) :
    (invOut iv cs y u).2.hashed = cs.hashed := rfl

/-- A new inverse query records its pair in the simulator. -/
theorem invOut_new_sim {cs : CState Dg E C Msg} {y : SpongeState Dg E C} (u : SpongeState Dg E C)
    (hx : (cs.sim.edges.map Prod.swap).lookup y = none) :
    (invOut iv cs y u).2.sim = cs.sim.record u y := by
  delta invOut visInv
  rw [hx]

/-- An inverse query that the full view lacks adds its pair to the full view. -/
theorem invOut_new_all {cs : CState Dg E C Msg} {y : SpongeState Dg E C} (u : SpongeState Dg E C)
    (hA : (cs.all.map Prod.swap).lookup y = none) :
    (invOut iv cs y u).2.all = (u, y) :: cs.all := by
  delta invOut
  rw [hA]

/-- An inverse query that both views lack keeps the flag of a differing answer. -/
theorem invOut_new_diff {cs : CState Dg E C Msg} {y : SpongeState Dg E C} (u : SpongeState Dg E C)
    (hx : (cs.sim.edges.map Prod.swap).lookup y = none)
    (hA : (cs.all.map Prod.swap).lookup y = none) :
    (invOut iv cs y u).2.diff = cs.diff := by
  delta invOut visInv
  rw [hx, hA]
  exact (by simp : (cs.diff || decide (u ≠ u)) = cs.diff)

/-- A recorded inverse query keeps the simulator. -/
theorem invOut_rec_sim {cs : CState Dg E C Msg} {x y : SpongeState Dg E C} (u : SpongeState Dg E C)
    (hx : (cs.sim.edges.map Prod.swap).lookup y = some x) :
    (invOut iv cs y u).2.sim = cs.sim := by
  delta invOut visInv
  rw [hx]

/-- An inverse query that the full view holds keeps the full view. -/
theorem invOut_rec_all {cs : CState Dg E C Msg} {x y : SpongeState Dg E C} (u : SpongeState Dg E C)
    (hA : (cs.all.map Prod.swap).lookup y = some x) :
    (invOut iv cs y u).2.all = cs.all := by
  delta invOut
  rw [hA]

/-- An inverse query with one pair in both views keeps the flag of a differing answer. -/
theorem invOut_rec_diff {cs : CState Dg E C Msg} {x y : SpongeState Dg E C} (u : SpongeState Dg E C)
    (hx : (cs.sim.edges.map Prod.swap).lookup y = some x)
    (hA : (cs.all.map Prod.swap).lookup y = some x) :
    (invOut iv cs y u).2.diff = cs.diff := by
  delta invOut visInv
  rw [hx, hA]
  exact (by simp : (cs.diff || decide (x ≠ x)) = cs.diff)

end Comp

section Xor

variable [XorOp Dg] [XorOp E]

/-- **The invariant of the combined game for the tight bound.**

The facts of every run hold.

The other facts hold while the simulator is consistent and no hidden value hits a used capacity. -/
def CombInvUsed (P : Padding Msg (Dg × E)) (iv : SpongeState Dg E C) (cs : CState Dg E C Msg)
    (c : ACache Msg Dg E C) : Prop :=
  CombStruct P iv cs c ∧ (VisCons cs.sim → ¬ UsedCollision P cs.vis c → CombCons P iv cs c)

/-! ## Consistency before a step, from consistency after it -/

/-- A consistent simulator was consistent before a new pair. -/
theorem VisCons.of_record {σ : SimState Dg E C} {x y : SpongeState Dg E C}
    (h : VisCons (σ.record x y)) : VisCons σ :=
  ⟨h.chainCap, (List.nodup_cons.mp h.vKeys).2, (List.nodup_cons.mp h.vVals).2,
    fun e he => h.vClass e (List.mem_cons_of_mem _ he)⟩

/-- A consistent simulator was consistent before a new rooted pair, whose path was not rooted. -/
theorem VisCons.of_recordRooted {σ : SimState Dg E C} {x v : SpongeState Dg E C}
    {β' : List (Dg × E)} (h : VisCons (σ.recordRooted x v β'))
    (hedge : ∀ p ∈ σ.chains, p.2 ≠ [] → ∃ q ∈ σ.chains, ∃ B,
      p.2 = q.2 ++ [B] ∧ (absorb q.1 B, p.1) ∈ σ.edges)
    (hnot : β' ∉ σ.chains.map Prod.snd) : VisCons σ := by
  have hvv := List.nodup_cons.mp h.vVals
  refine ⟨(List.nodup_cons.mp h.chainCap).2, (List.nodup_cons.mp h.vKeys).2, hvv.2,
    fun e he => ?_⟩
  rcases h.vClass e (List.mem_cons_of_mem _ he) with ⟨s, β, B, hs, hb, hx⟩ | hun
  · rcases List.mem_cons.mp hb with hb1 | hb1
    · -- The answer of `e` would be the new answer, which is new.
      have h2 : e.2 = v := (Prod.mk.inj hb1).1
      exact absurd (List.mem_map.mpr ⟨e, he, h2⟩) hvv.1
    · rcases List.mem_cons.mp hs with hs1 | hs1
      · -- The parent would be the new rooted state, whose path was not rooted.
        have hββ : β = β' := (Prod.mk.inj hs1).2
        obtain ⟨q, hq, B', h1, -⟩ := hedge _ hb1 (by simp)
        obtain ⟨h3, -⟩ := List.append_inj' h1 rfl
        exact absurd (List.mem_map.mpr ⟨q, hq, h3.symm.trans hββ⟩) hnot
      · exact Or.inl ⟨s, β, B, hs1, hb1, hx⟩
  · exact Or.inr fun p hp => hun p (List.mem_cons_of_mem _ hp)

/-- The hidden pairs read only the rooted paths and the hashed messages. -/
theorem hiddenEdge_congr {cs cs' : CState Dg E C Msg} {c : ACache Msg Dg E C}
    (h1 : cs'.sim.chains = cs.sim.chains)
    (h2 : cs'.hashed = cs.hashed) (e : SpongeState Dg E C × SpongeState Dg E C) :
    HiddenEdge P iv cs'.vis c e ↔ HiddenEdge P iv cs.vis c e := by
  delta HiddenEdge
  simp only [hidden_congr h1 h2]

variable [DecidableEq Dg] [DecidableEq E] [DecidableEq C]
variable (u : SpongeState Dg E C)

/-- **A new query that is not rooted** keeps the invariant for the tight bound.

The new answer is new, since the simulator is consistent after the step. -/
theorem combInvUsed_fwd_unrooted (hI : CombInvUsed P iv cs c) {x : SpongeState Dg E C}
    (hy : cs.sim.edges.lookup x = none) (hch : chainOf cs.sim.chains x = none) :
    CombInvUsed P iv (fwdOut P iv cs x u (u, cs.sim.record x u, none)).2 c := by
  obtain ⟨hS, hcond⟩ := hI
  have hsim : (fwdOut P iv cs x u (u, cs.sim.record x u, none)).2.sim = cs.sim.record x u := rfl
  have hhashed : (fwdOut P iv cs x u (u, cs.sim.record x u, none)).2.hashed = cs.hashed := rfl
  have hHid : ∀ β, Hidden P (fwdOut P iv cs x u (u, cs.sim.record x u, none)).2.vis β ↔
      Hidden P cs.vis β := fun β => Iff.rfl
  have hS' : CombStruct P iv (fwdOut P iv cs x u (u, cs.sim.record x u, none)).2 c :=
    ⟨hS.root, hS.chainVal, fun p hp hne => by
      obtain ⟨q, hq, B, h1, h2⟩ := hS.chainEdge p hp hne
      exact ⟨q, hq, B, h1, List.mem_cons_of_mem _ h2⟩, hS.hCached⟩
  refine ⟨hS', fun hVis' hEC' => ?_⟩
  have hVis : VisCons cs.sim := VisCons.of_record (x := x) (y := u) hVis'
  -- The used capacities and the answers only grow, so there was no collision before.
  have hEC : ¬ UsedCollision P cs.vis c := by
    rintro ⟨β, v, hβ, hv, h⟩
    refine hEC' ⟨β, v, (hHid β).mpr hβ, hv, ?_⟩
    rcases h with h | h | ⟨γ, w, hγ, hne, hw, hwv⟩
    · exact Or.inl (mem_usedC_record (σ := cs.sim) (x := x) (y := u) h)
    · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h))
    · exact Or.inr (Or.inr ⟨γ, w, (hHid γ).mpr hγ, hne, hw, hwv⟩)
  have hC := hcond hVis hEC
  -- The full view should hold no pair at `x`.
  have hnoG : ∀ y, ¬ GEdge P iv cs c (x, y) := by
    rintro y (h | ⟨β, B, s, v, hβ, hs, hv, hxy⟩)
    · exact notMem_of_lookup_eq_none hy y h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
      rcases knownPath_init hS (Or.inr hβ) with hk | hk
      · obtain ⟨t, ht⟩ := exists_chain_of_mem_vPaths hk
        have := hS.chainVal _ ht
        rw [hs] at this
        obtain rfl := Option.some.inj this
        exact cap_ne_of_chainOf_eq_none hch _ ht rfl
      · -- The value would have the capacity of the new query.
        refine hEC' ⟨β, s, (hHid β).mpr hk, (svC_of_hidden hk) ▸ hs, Or.inl ?_⟩
        exact fst_mem_usedC (σ := cs.sim.record (absorb s B) u) List.mem_cons_self
  have hA := lookup_all_none hC hnoG
  refine ⟨hVis', fun e => ?_, (fwdOut_unrooted_diff u _ hA).trans hC.noDiff⟩
  rw [fwdOut_unrooted_all u _ hA, List.mem_cons, hC.allMem e]
  delta GEdge
  rw [hiddenEdge_congr (cs := cs) rfl hhashed e, hsim]
  simp only [SimState.record, List.mem_cons]
  tauto

/-- **The inverse step keeps the invariant for the tight bound.**

A new query is new and has no rooted capacity, since the simulator is consistent after the step. -/
theorem combInvUsed_invOut (hI : CombInvUsed P iv cs c) (y : SpongeState Dg E C) :
    CombInvUsed P iv (invOut iv cs y u).2 c := by
  obtain ⟨hS, hcond⟩ := hI
  rcases hx : (cs.sim.edges.map Prod.swap).lookup y with _ | x
  · -- A new inverse query.
    have hsim := invOut_new_sim (iv := iv) u hx
    have hhashed := invOut_hashed (iv := iv) cs y u
    have hS' : CombStruct P iv (invOut iv cs y u).2 c := by
      refine ⟨?_, ?_, fun p hp hne => ?_, hhashed ▸ hS.hCached⟩
      · rw [hsim]; exact hS.root
      · rw [hsim]; exact hS.chainVal
      · rw [hsim] at hp ⊢
        obtain ⟨q, hq, B, h1, h2⟩ := hS.chainEdge p hp hne
        exact ⟨q, hq, B, h1, List.mem_cons_of_mem _ h2⟩
    refine ⟨hS', fun hVis' hEC' => ?_⟩
    have hVis : VisCons cs.sim := VisCons.of_record (x := u) (y := y) (hsim ▸ hVis')
    -- Hidden paths are those of the record step.
    have hHid : ∀ β, Hidden P (invOut iv cs y u).2.vis β ↔ Hidden P cs.vis β := by
      intro β
      show Hidden P ((invOut iv cs y u).2.sim, (invOut iv cs y u).2.hashed, _) β ↔ _
      rw [hsim, hhashed]
      exact Iff.rfl
    have hEC : ¬ UsedCollision P cs.vis c := by
      rintro ⟨β, v, hβ, hv, h⟩
      refine hEC' ⟨β, v, (hHid β).mpr hβ, hv, ?_⟩
      show v.2 ∈ usedC (invOut iv cs y u).2.sim ∨
        v ∈ (invOut iv cs y u).2.sim.edges.map Prod.snd ∨ _
      rw [hsim]
      rcases h with h | h | ⟨γ, w, hγ, hne, hw, hwv⟩
      · exact Or.inl (mem_usedC_record h)
      · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h))
      · exact Or.inr (Or.inr ⟨γ, w, (hHid γ).mpr hγ, hne, hw, hwv⟩)
    have hC := hcond hVis hEC
    have hnoG : ∀ x, ¬ GEdge P iv cs c (x, y) := by
      rintro x (h | ⟨β, B, s, v, hβ, hs, hv, hxy⟩)
      · exact notMem_of_lookup_swap_eq_none hx x h
      · simp only [Prod.mk.injEq] at hxy
        obtain ⟨-, rfl⟩ := hxy
        -- The value of the hidden path would be the new answer `y` of the simulator.
        refine hEC' ⟨β ++ [B], y, (hHid _).mpr hβ, hv, Or.inr (Or.inl ?_)⟩
        show y ∈ (invOut iv cs y u).2.sim.edges.map Prod.snd
        rw [hsim]
        exact List.mem_cons_self
    have hA := lookup_swap_all_none hC hnoG
    refine ⟨hVis', fun e => ?_, (invOut_new_diff u hx hA).trans hC.noDiff⟩
    have hHE : ∀ e, HiddenEdge P iv (invOut iv cs y u).2.vis c e ↔ HiddenEdge P iv cs.vis c e := by
      intro e
      show HiddenEdge P iv ((invOut iv cs y u).2.sim, (invOut iv cs y u).2.hashed, _) c e ↔ _
      rw [hsim, hhashed]
      exact Iff.rfl
    rw [invOut_new_all u hA, List.mem_cons, hC.allMem e]
    delta GEdge
    rw [hHE e, hsim]
    simp only [List.mem_cons]
    tauto
  · -- A recorded inverse query.
    have hsim := invOut_rec_sim (iv := iv) u hx
    have hhashed := invOut_hashed (iv := iv) cs y u
    refine ⟨hS.of_eq hsim hhashed, fun hVis hEC => ?_⟩
    rw [hsim] at hVis
    rw [usedCollision_congr hsim hhashed] at hEC
    have hC := hcond hVis hEC
    have hA :=
      lookup_swap_all_of_not_usedCollision hS hC hEC (Or.inl (mem_of_lookup_swap_eq_some hx))
    refine ⟨hsim ▸ hC.vis, fun e => ?_, (invOut_rec_diff u hx hA).trans hC.noDiff⟩
    rw [invOut_rec_all u hA, hC.allMem e]
    delta GEdge
    rw [hiddenEdge_congr (congrArg SimState.chains hsim) hhashed e, hsim]

end Xor

/-! ## More steps of the combined game -/

section Comp

variable [DecidableEq Dg] [DecidableEq E] [DecidableEq C]

/-- A forward query that the full view holds keeps the full view. -/
theorem fwdOut_some_all {cs : CState Dg E C Msg} {x y : SpongeState Dg E C} (u : SpongeState Dg E C)
    (r : SpongeState Dg E C × SimState Dg E C × Option (List (Dg × E) × SpongeState Dg E C))
    (hA : cs.all.lookup x = some y) : (fwdOut P iv cs x u r).2.all = cs.all := by
  delta fwdOut
  rw [hA]

/-- A forward query that the full view holds compares the two answers. -/
theorem fwdOut_some_diff {cs : CState Dg E C Msg} {x y : SpongeState Dg E C}
    (u : SpongeState Dg E C)
    (r : SpongeState Dg E C × SimState Dg E C × Option (List (Dg × E) × SpongeState Dg E C))
    (hA : cs.all.lookup x = some y) :
    (fwdOut P iv cs x u r).2.diff = (cs.diff || decide (y ≠ r.1)) := by
  delta fwdOut
  rw [hA]

end Comp

/-! ## Facts about a new rooted pair -/

section Xor

variable [XorOp Dg] [XorOp E]

/-- A consistent new rooted answer, at a path that was not rooted, has no used capacity. -/
theorem cap_notMem_usedC_of_recordRooted {σ : SimState Dg E C} {x v : SpongeState Dg E C}
    {β' : List (Dg × E)}
    (h : VisCons (σ.recordRooted x v β'))
    (hedge : ∀ p ∈ σ.chains, p.2 ≠ [] → ∃ q ∈ σ.chains, ∃ B,
      p.2 = q.2 ++ [B] ∧ (absorb q.1 B, p.1) ∈ σ.edges)
    (hnot : β' ∉ σ.chains.map Prod.snd) : v.2 ∉ usedC σ := by
  have hcc := List.nodup_cons.mp h.chainCap
  intro hk
  rcases List.mem_append.mp hk with hk | hk
  · exact hcc.1 hk
  · obtain ⟨e, he, hev⟩ := List.mem_map.mp hk
    rcases h.vClass e (List.mem_cons_of_mem _ he) with ⟨s, β, B, hs, hb, hx⟩ | hun
    · have hcap : e.1.2 = s.2 := by rw [hx]; rfl
      rcases List.mem_cons.mp hs with hs1 | hs1
      · -- The parent would be the new rooted state, whose path was not rooted.
        have hββ : β = β' := (Prod.mk.inj hs1).2
        rcases List.mem_cons.mp hb with hb1 | hb1
        · have h5 := (Prod.mk.inj hb1).2
          rw [hββ] at h5
          exact absurd (congrArg List.length h5) (by simp)
        · obtain ⟨q, hq, B', h1, -⟩ := hedge _ hb1 (by simp)
          obtain ⟨h3, -⟩ := List.append_inj' h1 rfl
          exact hnot (List.mem_map.mpr ⟨q, hq, h3.symm.trans hββ⟩)
      · exact hcc.1 (List.mem_map.mpr ⟨(s, β), hs1, hcap.symm.trans hev⟩)
    · exact hun (v, β') List.mem_cons_self hev.symm

variable [DecidableEq Dg] [DecidableEq E] [DecidableEq C]

section Lawful

variable [Zero Dg] [Zero E] [LawfulXor Dg] [LawfulXor E]

variable (u : SpongeState Dg E C)

/-- **A recorded query** keeps the invariant for the tight bound. -/
theorem combInvUsed_fwd_recorded {cs : CState Dg E C Msg} {c : ACache Msg Dg E C}
    (hI : CombInvUsed P iv cs c) {x y : SpongeState Dg E C} (hy : cs.sim.edges.lookup x = some y) :
    CombInvUsed P iv (fwdOut P iv cs x u (y, cs.sim, none)).2 c := by
  obtain ⟨hS, hcond⟩ := hI
  have hsim : (fwdOut P iv cs x u (y, cs.sim, none)).2.sim = cs.sim := rfl
  have hhashed : (fwdOut P iv cs x u (y, cs.sim, none)).2.hashed = cs.hashed := rfl
  refine ⟨hS.of_eq hsim hhashed, fun hVis hEC => ?_⟩
  rw [usedCollision_congr hsim hhashed] at hEC
  have hC := hcond hVis hEC
  have hA := lookup_all_of_not_usedCollision hS hC hEC (Or.inl (mem_of_lookup_eq_some hy))
  refine ⟨hC.vis, fun e => ?_, ?_⟩
  · rw [fwdOut_some_all u _ hA, hC.allMem e]
    delta GEdge
    rw [hiddenEdge_congr (congrArg SimState.chains hsim) hhashed e, hsim]
  · rw [fwdOut_some_diff u _ hA]
    simp [hC.noDiff]

variable [DecidableEq Msg] [SampleableType Dg] [SampleableType E] [SampleableType C]

/-- **A new rooted query** keeps the invariant for the tight bound.

Its path is hidden, or new to both views.

Its path was not rooted and its answer is new, since the simulator is consistent after the step. -/
theorem combInvUsed_fwd_rooted {cs : CState Dg E C Msg} {c c' : ACache Msg Dg E C}
    (hI : CombInvUsed P iv cs c) {x s v : SpongeState Dg E C} {β : List (Dg × E)}
    (hy : cs.sim.edges.lookup x = none) (hch : chainOf cs.sim.chains x = some (s, β))
    (hv : (v, c') ∈ support ((simulateQ (ASpec Msg Dg E C).romImpl
      (pathValue P (β ++ [blockTo s x]))).run c)) :
    CombInvUsed P iv (fwdOut P iv cs x u (v,
      cs.sim.recordRooted x v (β ++ [blockTo s x]), some (β ++ [blockTo s x], v))).2 c' := by
  obtain ⟨hS, hcond⟩ := hI
  have hsβ := mem_of_chainOf_eq_some hch
  have hsx := cap_eq_of_chainOf_eq_some hch
  set B := blockTo s x with hB
  have hxB : absorb s B = x := absorb_blockTo hsx
  obtain ⟨hcc, hvv, -⟩ := pathValue_support P (β ++ [B]) c hv
  simp only at hcc hvv
  set cs' := (fwdOut P iv cs x u (v,
    cs.sim.recordRooted x v (β ++ [B]), some (β ++ [B], v))).2 with hcs'
  have hhashed : cs'.hashed = cs.hashed := rfl
  have hvP : vPaths cs'.sim = (β ++ [B]) :: vPaths cs.sim := rfl
  have hne : β ++ [B] ≠ [] := by simp
  -- The facts of every run.
  have hS' : CombStruct P iv cs' c' := by
    refine ⟨List.mem_cons_of_mem _ hS.root, fun p hp => ?_, fun p hp hpne => ?_,
      fun δ hδ => ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · simpa [svC, hne] using hvv
      · exact svC_mono hcc (hS.chainVal p hp)
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨(s, β), List.mem_cons_of_mem _ hsβ, B, rfl, by
          rw [hxB]; exact List.mem_cons_self⟩
      · obtain ⟨q, hq, B', h1, h2⟩ := hS.chainEdge p hp hpne
        exact ⟨q, List.mem_cons_of_mem _ hq, B', h1, List.mem_cons_of_mem _ h2⟩
    · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp (hS.hCached δ hδ)
      rw [cachedPathValue_mono P hcc hw]
      simp
  refine ⟨hS', fun hVis' hEC' => ?_⟩
  -- The new path was not rooted: this reads only the distinct rooted capacities after the step.
  have hcap0 : (cs.sim.chains.map fun p => p.1.2).Nodup := (List.nodup_cons.mp hVis'.chainCap).2
  have hnotV : β ++ [B] ∉ vPaths cs.sim := by
    intro h
    obtain ⟨v0, hv0⟩ := exists_chain_of_mem_vPaths h
    obtain ⟨q, hq, B', h1, h2⟩ := hS.chainEdge _ hv0 hne
    obtain ⟨h3, h4⟩ := List.append_inj' h1 rfl
    obtain rfl : B = B' := List.singleton_inj.mp h4
    obtain rfl := chain_eq_of_path_of_nodup hS hcap0 hq hsβ h3.symm
    exact notMem_of_lookup_eq_none hy _ (by simpa [hxB] using h2)
  have hVis : VisCons cs.sim := VisCons.of_recordRooted hVis' hS.chainEdge hnotV
  have hvR : v.2 ∉ usedC cs.sim := cap_notMem_usedC_of_recordRooted hVis' hS.chainEdge hnotV
  have hvA : v ∉ cs.sim.edges.map Prod.snd := (List.nodup_cons.mp hVis'.vVals).1
  have hvC' : v.2 ∈ usedC cs'.sim :=
    chain_cap_mem_usedC (σ := cs'.sim) (p := (v, β ++ [B])) List.mem_cons_self
  have hHid' : ∀ δ, Hidden P cs'.vis δ ↔ Hidden P cs.vis δ ∧ δ ≠ β ++ [B] := by
    intro δ
    show HPath P cs'.hashed δ ∧ δ ∉ vPaths cs'.sim ↔ (HPath P cs.hashed δ ∧ δ ∉ vPaths cs.sim) ∧ _
    rw [hhashed, hvP, List.mem_cons, not_or]
    tauto
  -- There was no hidden collision at a used capacity before.
  have hEC : ¬ UsedCollision P cs.vis c := by
    rintro ⟨β0, v0, hβ0, hv0, h⟩
    have hv0' := cachedPathValue_mono P hcc hv0
    by_cases h0 : β0 = β ++ [B]
    · subst h0
      obtain rfl := cachedPathValue_eq_of_le hcc hv0 hvv
      rcases h with h | h | ⟨γ, w, hγ, hγne, hw, hwv⟩
      · exact hvR h
      · exact hvA h
      · refine hEC' ⟨γ, w, (hHid' γ).mpr ⟨hγ, hγne⟩, cachedPathValue_mono P hcc hw, Or.inl ?_⟩
        rw [hwv]
        exact hvC'
    · refine hEC' ⟨β0, v0, (hHid' β0).mpr ⟨hβ0, h0⟩, hv0', ?_⟩
      rcases h with h | h | ⟨γ, w, hγ, hγne, hw, hwv⟩
      · exact Or.inl (mem_usedC_recordRooted h)
      · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h))
      · by_cases hγ0 : γ = β ++ [B]
        · subst hγ0
          obtain rfl := cachedPathValue_eq_of_le hcc hw hvv
          exact Or.inl (hwv ▸ hvC')
        · exact Or.inr (Or.inr ⟨γ, w, (hHid' γ).mpr ⟨hγ, hγ0⟩, hγne,
            cachedPathValue_mono P hcc hw, hwv⟩)
  have hC := hcond hVis hEC
  exact combCons_fwd_rooted u hS hC hEC hy hch hv hnotV hVis'

omit u in
/-- **The forward step keeps the invariant for the tight bound.** -/
theorem combInvUsed_combFwd {cs : CState Dg E C Msg} {c : ACache Msg Dg E C}
    (hI : CombInvUsed P iv cs c) (x : SpongeState Dg E C)
    {z : ((SpongeState Dg E C × SpongeState Dg E C) × CState Dg E C Msg) × ACache Msg Dg E C}
    (hz : z ∈ support ((simulateQ (ASpec Msg Dg E C).romImpl
      ((combFwd P iv x).run cs)).run c)) : CombInvUsed P iv z.1.2 z.2 := by
  obtain ⟨u, r, hr, hz1⟩ := combFwd_support P iv x cs c hz
  rw [hz1]
  rcases visFwd_support P x u cs.sim c hr with ⟨y, hy, hrz⟩ | ⟨s, β, hy, hch, hv, hrz⟩ |
      ⟨hy, hch, hrz⟩
  · simp only [Prod.mk.injEq] at hrz
    obtain ⟨rfl, hc⟩ := hrz
    rw [hc]
    exact combInvUsed_fwd_recorded u hI hy
  · simp only at hrz hv
    rw [hrz]
    exact combInvUsed_fwd_rooted u hI hy hch hv
  · simp only [Prod.mk.injEq] at hrz
    obtain ⟨rfl, hc⟩ := hrz
    rw [hc]
    exact combInvUsed_fwd_unrooted u hI hy hch

end Lawful

end Xor

section Walk

variable [XorOp Dg] [XorOp E] [DecidableEq Dg] [DecidableEq E] [DecidableEq C]
  [DecidableEq Msg] [SampleableType Dg] [SampleableType E] [SampleableType C]
  [Zero Dg] [Zero E] [LawfulXor Dg] [LawfulXor E]

/-- **The hash step keeps the invariant for the tight bound.** -/
theorem combInvUsed_combHash {cs : CState Dg E C Msg} {c : ACache Msg Dg E C}
    (hI : CombInvUsed P iv cs c) (m : Msg)
    {z : ((Dg × Dg) × CState Dg E C Msg) × ACache Msg Dg E C}
    (hz : z ∈ support ((simulateQ (ASpec Msg Dg E C).romImpl
      ((combHash P iv m).run cs)).run c)) : CombInvUsed P iv z.1.2 z.2 := by
  obtain ⟨hS, hcond⟩ := hI
  obtain ⟨hS', hsim, -, hcc', hHid, hstep⟩ := combHash_spec hS m hz
  refine ⟨hS', fun hV' hEC' => hstep (hcond (hsim ▸ hV') ?_) hEC'⟩
  -- The used capacities, the answers and the hidden paths stay, so there was no collision before.
  rintro ⟨β, v, hβ, hv, h⟩
  refine hEC' ⟨β, v, hHid β hβ, cachedPathValue_mono P hcc' hv, ?_⟩
  rcases h with h | h | ⟨γ, w, hγ, hne, hw, hwv⟩
  · refine Or.inl ?_
    show v.2 ∈ usedC z.1.2.sim
    rw [hsim]
    exact h
  · refine Or.inr (Or.inl ?_)
    show v ∈ z.1.2.sim.edges.map Prod.snd
    rw [hsim]
    exact h
  · exact Or.inr (Or.inr ⟨γ, w, hHid γ hγ, hne, cachedPathValue_mono P hcc' hw, hwv⟩)

end Walk

section Main

variable [XorOp Dg] [XorOp E] [DecidableEq Dg] [DecidableEq E] [DecidableEq C]
  [DecidableEq Msg] [SampleableType Dg] [SampleableType E] [SampleableType C]

omit [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg] [SampleableType Dg]
  [SampleableType E] [SampleableType C] in
/-- The first state satisfies the invariant for the tight bound. -/
theorem combInvUsed_init : CombInvUsed P iv (CState.init iv : CState Dg E C Msg) ∅ := by
  refine ⟨⟨List.mem_singleton_self _, fun p hp => ?_, fun p hp hne => ?_, fun β hβ => ?_⟩,
    fun hV _ => ⟨hV, fun e => ?_, rfl⟩⟩
  · simp only [CState.init, SimState.init, List.mem_singleton] at hp
    subst hp
    simp [svC]
  · simp only [CState.init, SimState.init, List.mem_singleton] at hp
    subst hp
    exact absurd rfl hne
  · simp [CState.init, HPath] at hβ
  · simp only [CState.init, SimState.init, GEdge, List.not_mem_nil, false_or, false_iff]
    rintro ⟨β, B, s, v, hβ, -⟩
    simp [Hidden, CState.vis, HPath] at hβ

variable [Zero Dg] [Zero E] [LawfulXor Dg] [LawfulXor E]

/-- **Every step of the combined game keeps the invariant for the tight bound.** -/
theorem combInvUsed_combStep (t : (GameSpec (SpongeState Dg E C) Msg Dg).Domain)
    {cs : CState Dg E C Msg} {c : ACache Msg Dg E C} (hI : CombInvUsed P iv cs c)
    {z : ((_ × _) × CState Dg E C Msg) × ACache Msg Dg E C}
    (hz : z ∈ support ((simulateQ (ASpec Msg Dg E C).romImpl
      ((combStep P iv t).run cs)).run c)) : CombInvUsed P iv z.1.2 z.2 := by
  rcases t with (n | x | y) | m
  · obtain ⟨h1, h2⟩ := combStep_coin_support P iv n cs c hz
    rw [h1, h2]
    exact hI
  · exact combInvUsed_combFwd hI x hz
  · obtain ⟨u, rfl⟩ := combInverse_support iv y cs c hz
    exact combInvUsed_invOut u hI y
  · exact combInvUsed_combHash hI m hz

/-- The invariant for the tight bound holds after each step of the folded game, either answer. -/
theorem combInvUsed_foldComb_step (sel : Selector Dg E C Msg)
    (t : (GameSpec (SpongeState Dg E C) Msg Dg).Domain)
    (s : CState Dg E C Msg × ACache Msg Dg E C) (hs : CombInvUsed P iv s.1 s.2)
    {z} (hz : z ∈ support ((foldComb P iv sel t).run s)) : CombInvUsed P iv z.2.1 z.2.2 := by
  obtain ⟨w, hw, hz2⟩ := mem_support_foldComb_run P iv sel t s hz
  rw [hz2]
  exact combInvUsed_combStep t hs hw

/-- **Answers differ only after an inconsistent step or a hidden collision at a used capacity.**

On every run of the folded game from the first state, take a differing answer.

Then the simulator is not consistent, or a hidden value hits a used capacity. -/
theorem not_visCons_or_usedCollision_of_diff (sel : Selector Dg E C Msg) {α : Type}
    (oa : OracleComp (GameSpec (SpongeState Dg E C) Msg Dg) α)
    {z} (hz : z ∈ support ((simulateQ (foldComb P iv sel) oa).run
      ((CState.init iv : CState Dg E C Msg), ∅))) :
    z.2.1.diff = true → ¬ VisCons z.2.1.sim ∨ UsedCollision P z.2.1.vis z.2.2 := by
  have hI := simulateQ_run_preserves_inv_of_query (spec' := unifSpec) _
    (fun s => CombInvUsed P iv s.1 s.2)
    (fun t s hs z hz => combInvUsed_foldComb_step sel t s hs hz) oa _
    combInvUsed_init z hz
  intro hdiff
  by_contra h
  push Not at h
  have hC := hI.2 h.1 h.2
  rw [hC.noDiff] at hdiff
  exact Bool.false_ne_true hdiff

end Main

end EthLib.Cryptography.Sponge.Indiff
