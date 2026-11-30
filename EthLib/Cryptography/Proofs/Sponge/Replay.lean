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

/-- **The hashes that a transcript of the permutation holds.**

Each message comes with the digest part of the last answer of its path.

They are the paths that the simulator roots when it replays the transcript from `iv`. -/
noncomputable def transcriptPaths (P : Padding Msg (Dg × E)) (iv : SpongeState Dg E C)
    (log : List (PermEntry (SpongeState Dg E C))) : List (Msg × Dg) :=
  (SimState.replay iv log).paths P

/-- The state replayed along a longer transcript is one more step. -/
theorem replay_append (iv : SpongeState Dg E C) (log : List (PermEntry (SpongeState Dg E C)))
    (e : PermEntry (SpongeState Dg E C)) :
    SimState.replay iv (log ++ [e]) = (SimState.replay iv log).step e := by
  simp [SimState.replay]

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
