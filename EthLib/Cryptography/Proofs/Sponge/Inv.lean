module

public import EthLib.Cryptography.Proofs.Sponge.Support

/-!
# Proofs: the invariant of the combined game of the sponge

The full and the visible view of the combined game answer alike until a collision.

A visible collision is a draw of the simulator at a capacity it has already seen.

A hidden collision is the value of a path that only the sponge asked, at a capacity seen elsewhere.
-/

@[expose] public section

namespace EthLib.Cryptography.Sponge.Indiff

open OracleComp OracleSpec LazyPermutation Indifferentiability

variable {Dg E C Msg : Type}

/-! ## Paths -/

/-- The rooted paths of the simulator, with the empty path. -/
def vPaths (σ : SimState Dg E C) : List (List (Dg × E)) := σ.chains.map Prod.snd

/-- A nonempty prefix of the padding of a hashed message. -/
def HPath (P : Padding Msg (Dg × E)) (hashed : List Msg) (β : List (Dg × E)) : Prop :=
  ∃ m ∈ hashed, β ≠ [] ∧ β <+: P.pad m

/-- A path is used when it is rooted, or a nonempty prefix of a hashed padding. -/
theorem usedPath_eq_true_iff [DecidableEq Dg] [DecidableEq E] {P : Padding Msg (Dg × E)}
    {VC : List (SpongeState Dg E C × List (Dg × E))} {L : List Msg} {β : List (Dg × E)} :
    usedPath P VC L β = true ↔ β ∈ VC.map Prod.snd ∨ HPath P L β := by
  simp [usedPath, HPath]

/-- A hidden path: a prefix of a hashed padding that the simulator has not rooted. -/
def Hidden (P : Padding Msg (Dg × E)) (vs : VState Dg E C Msg) (β : List (Dg × E)) : Prop :=
  HPath P vs.2.1 β ∧ β ∉ vPaths vs.1

/-- The state at the end of a path: `iv` for the empty path, the cached value otherwise. -/
noncomputable def svC (P : Padding Msg (Dg × E)) (iv : SpongeState Dg E C)
    (c : ACache Msg Dg E C) (β : List (Dg × E)) : Option (SpongeState Dg E C) :=
  if β = [] then some iv else cachedPathValue P c β

/-- The states at the ends of paths stay as the cache grows. -/
theorem svC_mono {P : Padding Msg (Dg × E)} {iv : SpongeState Dg E C} {c c' : ACache Msg Dg E C}
    (h : c ≤ c') {β : List (Dg × E)} {s : SpongeState Dg E C} (hs : svC P iv c β = some s) :
    svC P iv c' β = some s := by
  unfold svC at hs ⊢
  split at hs
  · simp_all
  · simp only [*, ite_false]
    exact cachedPathValue_mono P h hs

/-- **A hidden collision.**

The value of a hidden path has a visible capacity, or that of another hidden path. -/
def HiddenCollision (P : Padding Msg (Dg × E)) (iv : SpongeState Dg E C) (vs : VState Dg E C Msg)
    (c : ACache Msg Dg E C) : Prop :=
  ∃ β v, Hidden P vs β ∧ cachedPathValue P c β = some v ∧
    (v.2 ∈ knownC iv vs.1 ∨
      ∃ γ w, Hidden P vs γ ∧ γ ≠ β ∧ cachedPathValue P c γ = some w ∧ w.2 = v.2)

section Edges

variable [XorOp Dg] [XorOp E]

/-- A hidden pair: the step of the sponge into the value of a hidden path. -/
def HiddenEdge (P : Padding Msg (Dg × E)) (iv : SpongeState Dg E C) (vs : VState Dg E C Msg)
    (c : ACache Msg Dg E C) (e : SpongeState Dg E C × SpongeState Dg E C) : Prop :=
  ∃ β B s v, Hidden P vs (β ++ [B]) ∧ svC P iv c β = some s ∧
    cachedPathValue P c (β ++ [B]) = some v ∧ e = (absorb s B, v)

/-- A rooted pair of the simulator: from a rooted state, one block on, to a rooted state. -/
def RootedEdge (σ : SimState Dg E C) (e : SpongeState Dg E C × SpongeState Dg E C) : Prop :=
  ∃ s β B, (s, β) ∈ σ.chains ∧ (e.2, β ++ [B]) ∈ σ.chains ∧ e.1 = absorb s B

/-- The pairs the full view should hold: the visible ones and the hidden ones. -/
def GEdge (P : Padding Msg (Dg × E)) (iv : SpongeState Dg E C) (cs : CState Dg E C Msg)
    (c : ACache Msg Dg E C) (e : SpongeState Dg E C × SpongeState Dg E C) : Prop :=
  e ∈ cs.sim.edges ∨ HiddenEdge P iv cs.vis c e

/-- The facts of the combined game that hold on every run. -/
structure CombStruct (P : Padding Msg (Dg × E)) (iv : SpongeState Dg E C) (cs : CState Dg E C Msg)
    (c : ACache Msg Dg E C) : Prop where
  /-- The initial state is rooted at the empty path. -/
  root : (iv, []) ∈ cs.sim.chains
  /-- A rooted state is the state at the end of its path. -/
  chainVal : ∀ p ∈ cs.sim.chains, svC P iv c p.2 = some p.1
  /-- A rooted state with a nonempty path is one step of the simulator from its parent. -/
  chainEdge : ∀ p ∈ cs.sim.chains, p.2 ≠ [] → ∃ q ∈ cs.sim.chains, ∃ B,
    p.2 = q.2 ++ [B] ∧ (absorb q.1 B, p.1) ∈ cs.sim.edges
  /-- The value of every prefix of a hashed padding is cached. -/
  hCached : ∀ β, HPath P cs.hashed β → cachedPathValue P c β ≠ none

/-- The facts about the state of the simulator that hold until a collision. -/
structure VisCons (σ : SimState Dg E C) : Prop where
  /-- Rooted states have distinct capacities. -/
  chainCap : (σ.chains.map fun p => p.1.2).Nodup
  /-- The recorded pairs have distinct queries. -/
  vKeys : (σ.edges.map Prod.fst).Nodup
  /-- The recorded pairs have distinct answers. -/
  vVals : (σ.edges.map Prod.snd).Nodup
  /-- A recorded pair is rooted, or its query has no rooted capacity. -/
  vClass : ∀ e ∈ σ.edges, RootedEdge σ e ∨ ∀ p ∈ σ.chains, p.1.2 ≠ e.1.2

/-- The first state of the simulator is consistent. -/
theorem visCons_init (iv : SpongeState Dg E C) : VisCons (SimState.init iv : SimState Dg E C) :=
  ⟨by simp [SimState.init], by simp [SimState.init], by simp [SimState.init],
    by simp [SimState.init]⟩

/-- The facts of the combined game that hold until a collision. -/
structure CombCons (P : Padding Msg (Dg × E)) (iv : SpongeState Dg E C) (cs : CState Dg E C Msg)
    (c : ACache Msg Dg E C) : Prop where
  /-- The state of the simulator is consistent. -/
  vis : VisCons cs.sim
  /-- The full view holds exactly the visible and the hidden pairs. -/
  allMem : ∀ e, e ∈ cs.all ↔ GEdge P iv cs c e
  /-- No answer has differed. -/
  noDiff : cs.diff = false

/-- **The invariant of the combined game.**

The facts of every run hold, and the facts that need no collision hold while none has happened. -/
def CombInv (P : Padding Msg (Dg × E)) (iv : SpongeState Dg E C) (cs : CState Dg E C Msg)
    (c : ACache Msg Dg E C) : Prop :=
  CombStruct P iv cs c ∧ (cs.bad = false → ¬ HiddenCollision P iv cs.vis c → CombCons P iv cs c)

end Edges

/-! ## Visible capacities -/

section Known

variable (iv : SpongeState Dg E C)

/-- The visible capacities: that of `iv`, and those of both ends of each recorded pair. -/
theorem mem_knownC {σ : SimState Dg E C} {k : C} :
    k ∈ knownC iv σ ↔ k = iv.2 ∨ ∃ e ∈ σ.edges, k = e.1.2 ∨ k = e.2.2 := by
  simp [knownC]

/-- The capacity of the initial state is visible. -/
theorem iv_mem_knownC (σ : SimState Dg E C) : iv.2 ∈ knownC iv σ :=
  (mem_knownC iv).mpr (Or.inl rfl)

/-- The capacity of a recorded query is visible. -/
theorem fst_mem_knownC {σ : SimState Dg E C} {e : SpongeState Dg E C × SpongeState Dg E C}
    (he : e ∈ σ.edges) : e.1.2 ∈ knownC iv σ :=
  (mem_knownC iv).mpr (Or.inr ⟨e, he, Or.inl rfl⟩)

/-- The capacity of a recorded answer is visible. -/
theorem snd_mem_knownC {σ : SimState Dg E C} {e : SpongeState Dg E C × SpongeState Dg E C}
    (he : e ∈ σ.edges) : e.2.2 ∈ knownC iv σ :=
  (mem_knownC iv).mpr (Or.inr ⟨e, he, Or.inr rfl⟩)

/-- Recording a pair adds the capacities of its two ends. -/
theorem mem_knownC_cons {σ : SimState Dg E C} {x y : SpongeState Dg E C}
    {VC : List (SpongeState Dg E C × List (Dg × E))} {k : C} :
    k ∈ knownC iv { edges := (x, y) :: σ.edges, chains := VC } ↔
      k ∈ knownC iv σ ∨ k = x.2 ∨ k = y.2 := by
  simp only [mem_knownC, List.mem_cons]
  constructor
  · rintro (h | ⟨e, he | he, h⟩)
    · exact Or.inl (Or.inl h)
    · subst he; exact Or.inr h
    · exact Or.inl (Or.inr ⟨e, he, h⟩)
  · rintro ((h | ⟨e, he, h⟩) | h)
    · exact Or.inl h
    · exact Or.inr ⟨e, Or.inr he, h⟩
    · exact Or.inr ⟨(x, y), Or.inl rfl, h⟩

/-- The capacity of a rooted state is visible. -/
theorem chain_cap_mem_knownC [XorOp Dg] [XorOp E] (P : Padding Msg (Dg × E))
    {cs : CState Dg E C Msg} {c : ACache Msg Dg E C} (hS : CombStruct P iv cs c)
    {p : SpongeState Dg E C × List (Dg × E)} (hp : p ∈ cs.sim.chains) :
    p.1.2 ∈ knownC iv cs.sim := by
  by_cases h : p.2 = []
  · have := hS.chainVal p hp
    simp only [svC, h, ↓reduceIte, Option.some.injEq] at this
    rw [← this]
    exact iv_mem_knownC iv _
  · obtain ⟨q, -, B, -, he⟩ := hS.chainEdge p hp h
    exact snd_mem_knownC iv he

end Known

/-! ## Used capacities

A hidden collision needs only the capacities that a rooted state or a recorded query uses.
-/

/-- The used capacities: those of the rooted states, then those of the recorded queries.

They are the capacities of the sets `R` and `O` of [Bertoni et al., 2008][sponge], §4.1.

[sponge]: https://keccak.team/files/SpongeIndifferentiability.pdf -/
def usedC (σ : SimState Dg E C) : List C :=
  σ.chains.map (fun p => p.1.2) ++ σ.edges.map (fun e => e.1.2)

/-- **A hidden collision at a used capacity.**

The value of a hidden path has a used capacity, or it is an answer of the simulator.

Or it has the capacity of the value of another hidden path. -/
def UsedCollision (P : Padding Msg (Dg × E)) (vs : VState Dg E C Msg) (c : ACache Msg Dg E C) :
    Prop :=
  ∃ β v, Hidden P vs β ∧ cachedPathValue P c β = some v ∧
    (v.2 ∈ usedC vs.1 ∨ v ∈ vs.1.edges.map Prod.snd ∨
      ∃ γ w, Hidden P vs γ ∧ γ ≠ β ∧ cachedPathValue P c γ = some w ∧ w.2 = v.2)

/-- The capacity of a rooted state is used. -/
theorem chain_cap_mem_usedC {σ : SimState Dg E C} {p : SpongeState Dg E C × List (Dg × E)}
    (hp : p ∈ σ.chains) : p.1.2 ∈ usedC σ :=
  List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)

/-- The capacity of a recorded query is used. -/
theorem fst_mem_usedC {σ : SimState Dg E C} {e : SpongeState Dg E C × SpongeState Dg E C}
    (he : e ∈ σ.edges) : e.1.2 ∈ usedC σ :=
  List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)

/-- A hidden collision stays as the cache grows. -/
theorem HiddenCollision.mono {P : Padding Msg (Dg × E)} {iv : SpongeState Dg E C}
    {vs : VState Dg E C Msg} {c c' : ACache Msg Dg E C} (hle : c ≤ c')
    (h : HiddenCollision P iv vs c) : HiddenCollision P iv vs c' := by
  obtain ⟨β, v, hβ, hv, h⟩ := h
  refine ⟨β, v, hβ, cachedPathValue_mono P hle hv, ?_⟩
  rcases h with h | ⟨γ, w, hγ, hne, hw, hwv⟩
  · exact Or.inl h
  · exact Or.inr ⟨γ, w, hγ, hne, cachedPathValue_mono P hle hw, hwv⟩

/-- A hidden collision at a used capacity stays as the cache grows. -/
theorem UsedCollision.mono {P : Padding Msg (Dg × E)} {vs : VState Dg E C Msg}
    {c c' : ACache Msg Dg E C} (hle : c ≤ c') (h : UsedCollision P vs c) :
    UsedCollision P vs c' := by
  obtain ⟨β, v, hβ, hv, h⟩ := h
  refine ⟨β, v, hβ, cachedPathValue_mono P hle hv, ?_⟩
  rcases h with h | h | ⟨γ, w, hγ, hne, hw, hwv⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨γ, w, hγ, hne, cachedPathValue_mono P hle hw, hwv⟩)

/-- A hidden collision at a used capacity is a hidden collision. -/
theorem hiddenCollision_of_usedCollision [XorOp Dg] [XorOp E] {P : Padding Msg (Dg × E)}
    {iv : SpongeState Dg E C} {cs : CState Dg E C Msg} {c : ACache Msg Dg E C}
    (hS : CombStruct P iv cs c) (h : UsedCollision P cs.vis c) : HiddenCollision P iv cs.vis c := by
  obtain ⟨β, v, hβ, hv, h⟩ := h
  refine ⟨β, v, hβ, hv, ?_⟩
  rcases h with h | h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨p, hp, hpv⟩ := List.mem_map.mp h
      exact Or.inl (hpv ▸ chain_cap_mem_knownC iv P hS hp)
    · obtain ⟨e, he, hev⟩ := List.mem_map.mp h
      exact Or.inl (hev ▸ fst_mem_knownC iv he)
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact Or.inl (snd_mem_knownC iv he)
  · exact Or.inr h

end EthLib.Cryptography.Sponge.Indiff
