module

public import EthLib.Cryptography.Proofs.Sponge.Simulator

/-!
# Proofs: the state of the simulator, replayed from a transcript of the permutation

A transcript lists the queries of the permutation with their answers, the oldest first.

Replaying it step by step gives a state of the simulator, and the paths that this state roots.
-/

@[expose] public section

namespace EthLib.Cryptography.Sponge

open OracleComp OracleSpec LazyPermutation Indifferentiability

variable {Dg E C Msg : Type}

/--
A query of the permutation with its answer: `(.inl x, π x)` forward, `(.inr y, π⁻¹ y)` inverse.
-/
abbrev PermEntry (A : Type) := (A ⊕ A) × A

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
def SimState.step (σ : SimState Dg E C) : PermEntry (SpongeState Dg E C) → SimState Dg E C
  | (.inl x, y) => σ.recordFwd x y
  | (.inr y, x) => σ.recordInv x y

/-- The state of the simulator replayed from `iv` along a transcript, the oldest entry first. -/
def SimState.replay (iv : SpongeState Dg E C) (log : List (PermEntry (SpongeState Dg E C))) :
    SimState Dg E C :=
  log.foldl SimState.step (SimState.init iv)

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
    SimState.replay iv (log ++ [e]) = (SimState.replay iv log).step e := by
  simp [SimState.replay]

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
    simp only [SimState.replay, List.foldl_nil, SimState.init, List.mem_singleton,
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
      simp only [SimState.step, SimState.recordFwd] at h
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
      simp only [SimState.step, SimState.recordInv] at h
      split at h <;> exact hold h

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
    simp [SimState.step, SimState.recordFwd, h]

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
    simp [SimState.step, SimState.recordInv, h]

end Replay

end EthLib.Cryptography.Sponge
