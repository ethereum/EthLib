module

public import EthLib.Cryptography.Proofs.Sponge.Simulator
import EthLib.Base.Proofs.List

/-!
# Proofs: the state of the simulator, replayed from a transcript of the permutation

A transcript lists the queries of the permutation with their answers, the oldest first.

Replaying it step by step gives a state of the simulator, and the paths that this state roots.

Another representation of the graph that refines the simulator's lists replays to a related state.
-/

@[expose] public section

namespace EthLib.Cryptography.Sponge

open OracleComp OracleSpec LazyPermutation Indifferentiability

variable {Dg E C Msg : Type}

/-- The answer of the first forward query at `x` in a transcript, the oldest entry first. -/
def firstForward {A : Type} [DecidableEq A] (log : List (PermEntry A)) (x : A) : Option A :=
  (log.find? fun e => decide (e.1 = .inl x)).map (·.2)

/-- An appended entry keeps each first forward answer, and gives one only where there was none. -/
theorem firstForward_append {A : Type} [DecidableEq A] (log : List (PermEntry A))
    (e : PermEntry A) (x : A) :
    firstForward (log ++ [e]) x =
      (firstForward log x).or (if e.1 = .inl x then some e.2 else none) := by
  unfold firstForward
  rw [List.find?_append]
  cases hf : log.find? (fun e => decide (e.1 = .inl x)) with
  | none => by_cases h : e.1 = .inl x <;> simp [h]
  | some f => simp

/-- An appended entry keeps every first forward answer. -/
theorem firstForward_append_of_eq_some {A : Type} [DecidableEq A]
    (log : List (PermEntry A)) (e : PermEntry A) (x y : A) (h : firstForward log x = some y) :
    firstForward (log ++ [e]) x = some y := by
  rw [firstForward_append, h]
  rfl

/-- A transcript entry read through a map of states. -/
def PermEntry.map {A A' : Type} (f : A → A') : PermEntry A → PermEntry A' :=
  Prod.map (Sum.map f f) f

/-- Reading entries through the identity keeps them. -/
@[simp] theorem PermEntry.map_id {A : Type} (p : PermEntry A) : PermEntry.map id p = p := by
  obtain ⟨x | x, y⟩ := p <;> rfl

/-- Reading entries through two maps in turn reads them through the composite. -/
@[simp] theorem PermEntry.map_map {A A' A'' : Type} (f : A → A') (g : A' → A'') (p : PermEntry A) :
    PermEntry.map g (PermEntry.map f p) = PermEntry.map (g ∘ f) p := by
  obtain ⟨x | x, y⟩ := p <;> rfl

/-- Reading entries through a bijection and back gives them back. -/
theorem PermEntry.map_symm_map {A A' : Type} (e : A ≃ A') (p : PermEntry A) :
    PermEntry.map e.symm (PermEntry.map e p) = p := by
  rw [PermEntry.map_map, Equiv.symm_comp_self, PermEntry.map_id]

/-- Reading a transcript through a bijection reads its first forward answers through it. -/
theorem firstForward_map {A A' : Type} [DecidableEq A] [DecidableEq A'] (e : A ≃ A')
    (log : List (PermEntry A)) (x : A) :
    firstForward (log.map (PermEntry.map e)) (e x) = (firstForward log x).map e := by
  unfold firstForward
  rw [List.find?_map]
  have hp : ((fun p : PermEntry A' => decide (p.1 = .inl (e x))) ∘ PermEntry.map e) =
      fun p => decide (p.1 = .inl x) := by
    funext p
    obtain ⟨y | y, z⟩ := p <;> simp [PermEntry.map]
  rw [hp]
  cases List.find? _ log <;> rfl

section Replay

variable [XorOp Dg] [XorOp E] [DecidableEq Dg] [DecidableEq E] [DecidableEq C]

/-- The state of the simulator after a query and its answer, as the simulator records it. -/
def SimState.step (σ : SimState Dg E C) (e : PermEntry (SpongeState Dg E C)) : SimState Dg E C :=
  SimState.graph.step σ e

/-- A forward query steps the state as the simulator records it. -/
@[simp] theorem SimState.step_inl (σ : SimState Dg E C) (x y : SpongeState Dg E C) :
    σ.step (.inl x, y) = σ.recordFwd x y := rfl

/-- An inverse query steps the state as the simulator records it. -/
@[simp] theorem SimState.step_inr (σ : SimState Dg E C) (x y : SpongeState Dg E C) :
    σ.step (.inr y, x) = σ.recordInv x y := rfl

/-- The state of the simulator replayed from `iv` along a transcript, the oldest entry first. -/
def SimState.replay (iv : SpongeState Dg E C) (log : List (PermEntry (SpongeState Dg E C))) :
    SimState Dg E C :=
  SimState.graph.replay iv log

/-- The messages that `dec` reads from the paths that the simulator roots, replaying from `iv`.

Each comes with the digest part of the last answer of its path. -/
def transcriptPathsWith (dec : List (Dg × E) → Option Msg) (iv : SpongeState Dg E C)
    (log : List (PermEntry (SpongeState Dg E C))) : List (Msg × Dg) :=
  (SimState.replay iv log).pathsWith dec

/-- **The hashes whose paddings the simulator roots, replaying a transcript from `iv`.**

Each message comes with the digest part of the last answer of its path.

The list is sound, not complete.

A path that meets an inverse query or comes out of order is not listed.

Nor is a path that shares its capacity with a later rooted state. -/
noncomputable def transcriptPaths (P : Padding Msg (Dg × E)) (iv : SpongeState Dg E C)
    (log : List (PermEntry (SpongeState Dg E C))) : List (Msg × Dg) :=
  transcriptPathsWith P.unpad iv log

/-- The state replayed along a longer transcript is one more step. -/
theorem replay_append (iv : SpongeState Dg E C) (log : List (PermEntry (SpongeState Dg E C)))
    (e : PermEntry (SpongeState Dg E C)) :
    SimState.replay iv (log ++ [e]) = (SimState.replay iv log).step e :=
  SimState.graph.replay_append iv log e

/-- **An input that the replay has not recorded has no forward query in the transcript.** -/
theorem firstForward_eq_none_of_lookup_replay_eq_none (iv : SpongeState Dg E C)
    (log : List (PermEntry (SpongeState Dg E C))) {x : SpongeState Dg E C}
    (hx : (SimState.replay iv log).edges.lookup x = none) : firstForward log x = none := by
  induction log using List.reverseRecOn generalizing x with
  | nil => rfl
  | append_singleton log e ih =>
    rw [replay_append] at hx
    rcases e with ⟨x' | y, z⟩
    · -- A forward entry at `x'`: the input `x` had no pair before, and is not `x'`.
      obtain ⟨h1, h2⟩ := lookup_recordFwd_eq_none hx
      rw [firstForward_append, ih h1]
      simp [Ne.symm h2]
    · -- An inverse entry adds no forward query.
      rw [firstForward_append, ih (lookup_recordInv_eq_none hx)]
      simp

/-- **Each rooted path of a transcript chains its first forward answers.**

Absorbing its blocks from `iv`, each call answered by the first forward answer, gives its state. -/
theorem absorbAll_firstForward_of_mem_replay [Zero Dg] [Zero E] [LawfulXor Dg] [LawfulXor E]
    (iv : SpongeState Dg E C)
    (log : List (PermEntry (SpongeState Dg E C))) {s : SpongeState Dg E C} {β : List (Dg × E)}
    (h : (s, β) ∈ (SimState.replay iv log).chains) :
    absorbAll (firstForward log) iv β = some s := by
  induction log using List.reverseRecOn generalizing s β with
  | nil =>
    simp only [SimState.replay, SpongeGraph.replay, SpongeGraph.run, SimState.graph, SimState.init,
      List.mem_singleton,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | append_singleton log e ih =>
    -- A path rooted before keeps its absorption.
    have hold : ∀ {s β}, (s, β) ∈ (SimState.replay iv log).chains →
        absorbAll (firstForward (log ++ [e])) iv β = some s :=
      fun h =>
        absorbAll_eq_some_of_forall_eq_some (firstForward_append_of_eq_some log e) _ _ _ (ih h)
    rw [replay_append] at h
    rcases e with ⟨x | y, z⟩
    · -- A forward entry `(x, z)`.
      simp only [SimState.step_inl, SimState.recordFwd_eq] at h
      split at h
      · exact hold h
      · next hx =>
        split at h
        · next t δ hc =>
          rcases List.mem_cons.mp h with h | h
          · -- The new path, `δ` then the block from `t` to `x`, ends at the answer `z` at `x`.
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
            rw [absorbAll_append_singleton, hold (mem_of_chainOf_eq_some hc)]
            change firstForward _ (absorb t (blockTo t x)) = _
            rw [absorb_blockTo (cap_eq_of_chainOf_eq_some hc), firstForward_append,
              firstForward_eq_none_of_lookup_replay_eq_none iv log hx]
            simp
          · exact hold h
        · exact hold h
    · -- An inverse entry `(y, z)` roots no new path.
      simp only [SimState.step_inr, SimState.recordInv_eq] at h
      split at h <;> exact hold h

/-- Rooted states of a replay have distinct paths, and each nonempty path has a parent. -/
private theorem nodup_paths_and_parent_replay [Zero Dg] [Zero E] [LawfulXor Dg] [LawfulXor E]
    (iv : SpongeState Dg E C) (log : List (PermEntry (SpongeState Dg E C))) :
    ((SimState.replay iv log).chains.map Prod.snd).Nodup ∧
      ∀ y γ B, (y, γ ++ [B]) ∈ (SimState.replay iv log).chains →
        ∃ t, (t, γ) ∈ (SimState.replay iv log).chains ∧
          ((SimState.replay iv log).edges.lookup (absorb t B)).isSome := by
  -- The parent is rooted at the path without its last block.
  --
  -- Absorbing that block into the parent's state gives an input with a pair.
  induction log using List.reverseRecOn with
  | nil =>
    simp [SimState.replay, SpongeGraph.replay, SpongeGraph.run, SimState.graph, SimState.init]
  | append_singleton log e ih =>
    obtain ⟨hnd, hpar⟩ := ih
    rw [replay_append]
    generalize SimState.replay iv log = σ at hnd hpar ⊢
    -- A pair recorded without a root keeps both facts.
    have hrec : ∀ a b : SpongeState Dg E C, ((σ.record a b).chains.map Prod.snd).Nodup ∧
        ∀ y γ B, (y, γ ++ [B]) ∈ (σ.record a b).chains →
          ∃ t, (t, γ) ∈ (σ.record a b).chains ∧ ((σ.record a b).edges.lookup (absorb t B)).isSome :=
      fun a b => ⟨hnd, fun y γ B h =>
        let ⟨t, ht, hl⟩ := hpar y γ B h
        ⟨t, ht, (by rw [List.isSome_lookup_cons]; simp [hl])⟩⟩
    rcases e with ⟨x | y, z⟩
    · simp only [SimState.step_inl, SimState.recordFwd_eq]
      split
      · exact ⟨hnd, hpar⟩
      · next hx =>
        split
        · next s β hc =>
          have hs := mem_of_chainOf_eq_some hc
          have hcap := cap_eq_of_chainOf_eq_some hc
          refine ⟨?_, ?_⟩
          · refine List.nodup_cons.2 ⟨fun hmem => ?_, hnd⟩
            obtain ⟨⟨y', γ'⟩, hy', heq⟩ := List.mem_map.1 hmem
            simp only at heq
            subst heq
            -- The rooted state with the same path has a parent at `β`, which is `s`.
            obtain ⟨t, ht, hl⟩ := hpar y' β (blockTo s x) hy'
            have hts : t = s := (Prod.mk.inj (List.inj_on_of_nodup_map hnd ht hs rfl)).1
            subst hts
            -- Then the input `x` already had a pair.
            rw [absorb_blockTo hcap, hx] at hl
            exact absurd hl (by simp)
          · intro y' γ B h
            rcases List.mem_cons.1 h with h | h
            · obtain ⟨-, h⟩ := Prod.mk.inj h
              obtain ⟨rfl, hB⟩ := List.append_inj' h rfl
              obtain rfl : B = blockTo s x := by simpa using hB
              refine ⟨s, List.mem_cons_of_mem _ hs, ?_⟩
              rw [absorb_blockTo hcap]
              simp [List.lookup]
            · obtain ⟨t, ht, hl⟩ := hpar y' γ B h
              exact ⟨t, List.mem_cons_of_mem _ ht, (by rw [List.isSome_lookup_cons]; simp [hl])⟩
        · exact hrec x z
    · simp only [SimState.step_inr, SimState.recordInv_eq]
      split
      · exact ⟨hnd, hpar⟩
      · exact hrec z y

/-- **Distinct rooted states of every transcript have distinct paths.** -/
theorem nodup_map_snd_chains_replay [Zero Dg] [Zero E] [LawfulXor Dg] [LawfulXor E]
    (iv : SpongeState Dg E C) (log : List (PermEntry (SpongeState Dg E C))) :
    ((SimState.replay iv log).chains.map Prod.snd).Nodup :=
  (nodup_paths_and_parent_replay iv log).1

/-- **A representation of the sponge graph refines the simulator's lists under a relation `R`.**

Each operation, on states that `R` relates, agrees with the lists or keeps the relation.

`nodeOf` reads the state and the path of a node. -/
structure SpongeGraph.Refines {Store Node : Type} (G : SpongeGraph Store Node Dg E C)
    (R : Store → SimState Dg E C → Prop)
    (nodeOf : Store → Node → SpongeState Dg E C × List (Dg × E)) : Prop where
  /-- The graphs replayed from no transcript are related. -/
  init (iv : SpongeState Dg E C) : R (G.init iv) (SimState.init iv)
  /-- A pair starts at a state in one graph exactly when it does in the other. -/
  hasIn {g : Store} {s : SimState Dg E C} (x : SpongeState Dg E C) :
    R g s → G.hasIn g x = (s.edges.lookup x).isSome
  /-- A pair ends at a state in one graph exactly when it does in the other. -/
  hasOut {g : Store} {s : SimState Dg E C} (y : SpongeState Dg E C) :
    R g s → G.hasOut g y = ((s.edges.map Prod.swap).lookup y).isSome
  /-- Observing a forward query after its step, which has recorded its input, keeps the relation.
  -/
  observe {g : Store} {s : SimState Dg E C} (x y : SpongeState Dg E C) :
    R g s → (s.edges.lookup x).isSome → R (G.observe g x y) s
  /-- The newest node at the capacity of `x` matches the rooted state that the search finds.

  Both are missing together, and otherwise they have the same state and path. -/
  newestAt {g : Store} {s : SimState Dg E C} (x : SpongeState Dg E C) :
    R g s → (G.newestAt g x.2).map (nodeOf g) = chainOf s.chains x
  /-- A new pair, at an input or an output with no pair, added unrooted keeps the relation. -/
  addPair {g : Store} {s : SimState Dg E C} (x y : SpongeState Dg E C) :
    R g s → (s.edges.lookup x = none ∨ (s.edges.map Prod.swap).lookup y = none) →
      R (G.addPair g x y) (s.record x y)
  /-- A new pair rooted under the newest node, its path one block longer, keeps the relation. -/
  addRooted {g : Store} {s : SimState Dg E C} (x y : SpongeState Dg E C) (v : Node) :
    R g s → s.edges.lookup x = none → G.newestAt g x.2 = some v →
      R (G.addRooted g x y v)
        (s.recordRooted x y ((nodeOf g v).2 ++ [blockTo (nodeOf g v).1 x]))

/-- A step of a refining representation keeps the relation to the simulator's lists. -/
theorem SpongeGraph.Refines.step {Store Node : Type} {G : SpongeGraph Store Node Dg E C}
    {R : Store → SimState Dg E C → Prop}
    {nodeOf : Store → Node → SpongeState Dg E C × List (Dg × E)}
    (hG : G.Refines R nodeOf) {g : Store} {s : SimState Dg E C} (h : R g s)
    (e : PermEntry (SpongeState Dg E C)) : R (G.step g e) (s.step e) := by
  rcases e with ⟨x | y, z⟩
  · rw [SimState.step_inl]
    simp only [SpongeGraph.step]
    -- The graph observes the query after the step, which has recorded its input.
    refine hG.observe x z ?_
      (Option.isSome_iff_ne_none.2 fun h' => (lookup_recordFwd_eq_none h').2 rfl)
    rw [SimState.recordFwd_eq]
    simp only [hG.hasIn x h]
    by_cases hx : (s.edges.lookup x).isSome
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hx
      simpa only [hv, Option.isSome_some, ite_true] using h
    · simp only [Option.not_isSome_iff_eq_none] at hx
      simp only [hx, Option.isSome_none, Bool.false_eq_true, ite_false]
      -- The search of the lists finds the state and the path of the newest node.
      have hn := hG.newestAt x h
      rcases hv : G.newestAt g x.2 with _ | v <;> rw [hv] at hn <;> simp only [← hn]
      · exact hG.addPair x z h (.inl hx)
      · exact hG.addRooted x z v h hx hv
  · rw [SimState.step_inr, SimState.recordInv_eq]
    simp only [SpongeGraph.step, hG.hasOut y h]
    by_cases hy : ((s.edges.map Prod.swap).lookup y).isSome
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hy
      simpa only [hv, Option.isSome_some, ite_true] using h
    · simp only [Option.not_isSome_iff_eq_none] at hy
      simpa only [hy, Option.isSome_none, Bool.false_eq_true, ite_false] using
        hG.addPair z y h (.inr hy)

/-- **A run of a refining representation is related to the simulator's lists run alike.** -/
theorem SpongeGraph.Refines.run {Store Node : Type} {G : SpongeGraph Store Node Dg E C}
    {R : Store → SimState Dg E C → Prop}
    {nodeOf : Store → Node → SpongeState Dg E C × List (Dg × E)}
    (hG : G.Refines R nodeOf) {g : Store} {s : SimState Dg E C} (h : R g s)
    (log : List (PermEntry (SpongeState Dg E C))) :
    R (G.run g log) (SimState.graph.run s log) := by
  induction log using List.reverseRecOn with
  | nil => exact h
  | append_singleton log e ih =>
    rw [SpongeGraph.run_append, SpongeGraph.run_append]
    exact hG.step ih e

/-- **The replay of a refining representation is related to the replay of the simulator.** -/
theorem SpongeGraph.Refines.replay {Store Node : Type} {G : SpongeGraph Store Node Dg E C}
    {R : Store → SimState Dg E C → Prop}
    {nodeOf : Store → Node → SpongeState Dg E C × List (Dg × E)}
    (hG : G.Refines R nodeOf) (iv : SpongeState Dg E C)
    (log : List (PermEntry (SpongeState Dg E C))) :
    R (G.replay iv log) (SimState.replay iv log) :=
  hG.run (hG.init iv) log

/-- The simulator's lists refine themselves, under equality, so a refinement can exist. -/
theorem SimState.refines_graph :
    (SimState.graph (Dg := Dg) (E := E) (C := C)).Refines Eq (fun _ v => v) where
  init _ := rfl
  hasIn _ h := h ▸ rfl
  hasOut _ h := h ▸ rfl
  observe _ _ h _ := h
  newestAt x h := by subst h; simp [SimState.graph, chainOf]
  addPair _ _ h _ := h ▸ rfl
  addRooted _ _ _ h _ _ := h ▸ rfl

variable [SampleableType Dg] [SampleableType E] [SampleableType C]

/-- At a forward query, the simulator moves its state as the replay of the query does. -/
theorem snd_eq_step_of_mem_support_simulatorWith_inl {ι : Type} {hs : OracleSpec ι}
    (rooted : List (Dg × E) → SpongeState Dg E C → OracleComp (unifSpec + hs) (SpongeState Dg E C))
    (fresh : SpongeState Dg E C → OracleComp (unifSpec + hs) (SpongeState Dg E C))
    (x : SpongeState Dg E C) (σ : SimState Dg E C) {z : SpongeState Dg E C × SimState Dg E C}
    (hz : z ∈ support ((simulatorWith rooted fresh (.inl x)).run σ)) :
    z.2 = σ.step (.inl x, z.1) := by
  change z ∈ support (match σ.edges.lookup x with
    | some y => pure (y, σ)
    | none => _) at hz
  rcases h : σ.edges.lookup x with _ | y <;> simp only [h] at hz
  · -- A new input: the simulator records the answer as the replay does.
    split at hz <;>
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨a, -, rfl⟩ := hz
      rfl
  · -- A recorded input: the state stays, and so does the replay.
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp [SimState.recordFwd_eq, h]

/-- At an inverse query, the simulator moves its state as the replay of the query does. -/
theorem snd_eq_step_of_mem_support_simulatorWith_inr {ι : Type} {hs : OracleSpec ι}
    (rooted : List (Dg × E) → SpongeState Dg E C → OracleComp (unifSpec + hs) (SpongeState Dg E C))
    (fresh : SpongeState Dg E C → OracleComp (unifSpec + hs) (SpongeState Dg E C))
    (y : SpongeState Dg E C) (σ : SimState Dg E C) {z : SpongeState Dg E C × SimState Dg E C}
    (hz : z ∈ support ((simulatorWith rooted fresh (.inr y)).run σ)) :
    z.2 = σ.step (.inr y, z.1) := by
  change z ∈ support (match (σ.edges.map Prod.swap).lookup y with
    | some x => pure (x, σ)
    | none => _) at hz
  rcases h : (σ.edges.map Prod.swap).lookup y with _ | x <;> simp only [h] at hz
  · -- A new answer: the simulator records it as the replay does.
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨a, -, rfl⟩ := hz
    rfl
  · -- A recorded answer: the state stays, and so does the replay.
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp [SimState.recordInv_eq, h]

end Replay

end EthLib.Cryptography.Sponge
