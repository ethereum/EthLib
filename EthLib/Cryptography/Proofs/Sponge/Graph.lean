module

public import EthLib.Cryptography.Proofs.Sponge.Basic

/-!
# Proofs: the sponge graph that a simulator keeps

The simulator of the sponge records the pairs of the permutation that it has answered.

It also roots some answers: a rooted state comes with the path of blocks that leads to it.

A representation of that graph gives seven operations, and one step is written over them.

After the step, a representation observes every forward query, to keep tables of its own.
-/

@[expose] public section

namespace EthLib.Cryptography.Sponge

variable {Store Node Dg E C : Type}

/--
A query of the permutation with its answer: `(.inl x, π x)` forward, `(.inr y, π⁻¹ y)` inverse.
-/
abbrev PermEntry (A : Type) := (A ⊕ A) × A

/-- **The operations of a sponge graph**, stored as `Store`, with its rooted states named by `Node`.

A graph records pairs `(x, y)` of the permutation and roots some answers as children of nodes.

The fields carry no laws: a refinement of the simulator's lists states them. -/
structure SpongeGraph (Store Node Dg E C : Type) where
  /-- The graph from an initial state, meant to have no pair and one node there. -/
  init : SpongeState Dg E C → Store
  /-- Whether a recorded pair starts at a state. -/
  hasIn : Store → SpongeState Dg E C → Bool
  /-- Whether a recorded pair ends at a state. -/
  hasOut : Store → SpongeState Dg E C → Bool
  /-- The newest node whose state has the given capacity, if any. -/
  newestAt : Store → C → Option Node
  /-- The graph with a new pair `(x, y)`, whose answer is not rooted. -/
  addPair : Store → SpongeState Dg E C → SpongeState Dg E C → Store
  /-- The graph with a new pair `(x, y)`, whose answer is rooted as a child of a node. -/
  addRooted : Store → SpongeState Dg E C → SpongeState Dg E C → Node → Store
  /-- The graph after it observes a forward query `x` with its answer `y`, after the step.

  Inverse queries are not observed: no table of a representation needs them. -/
  observe : Store → SpongeState Dg E C → SpongeState Dg E C → Store

namespace SpongeGraph

/-- **The graph after a query of the permutation and its answer.**

An inverse query whose pair is recorded leaves the graph as it is.

A forward query whose pair is recorded is only observed. -/
def step (G : SpongeGraph Store Node Dg E C) (g : Store) : PermEntry (SpongeState Dg E C) → Store
  | (.inl x, y) =>
    let g :=
      if G.hasIn g x then g
      else
        -- A new pair is rooted under the newest node at the capacity of its input, if any.
        match G.newestAt g x.2 with
        | some v => G.addRooted g x y v
        | none => G.addPair g x y
    -- A forward query is observed after the step, recorded or not.
    G.observe g x y
  -- A new inverse pair is never rooted.
  | (.inr y, x) => if G.hasOut g y then g else G.addPair g x y

/-- The graph `g` stepped along a transcript, the oldest entry first. -/
-- It recurses on the transcript with the operations fixed, so it reduces on each entry.
--
-- A compiler that threads the store linearly, and builds no closure around it, can compile it.
def run (G : SpongeGraph Store Node Dg E C) (g : Store) :
    List (PermEntry (SpongeState Dg E C)) → Store
  | [] => g
  | e :: log => G.run (G.step g e) log

/-- Running along a transcript is folding the step over it. -/
theorem run_eq_foldl (G : SpongeGraph Store Node Dg E C) (g : Store)
    (log : List (PermEntry (SpongeState Dg E C))) : G.run g log = log.foldl G.step g := by
  induction log generalizing g with
  | nil => rfl
  | cons e log ih => exact ih _

/-- The graph run along a longer transcript is one more step. -/
theorem run_append (G : SpongeGraph Store Node Dg E C) (g : Store)
    (log : List (PermEntry (SpongeState Dg E C))) (e : PermEntry (SpongeState Dg E C)) :
    G.run g (log ++ [e]) = G.step (G.run g log) e := by
  simp [run_eq_foldl]

/-- The graph replayed from `iv` along a transcript, the oldest entry first. -/
def replay (G : SpongeGraph Store Node Dg E C) (iv : SpongeState Dg E C)
    (log : List (PermEntry (SpongeState Dg E C))) : Store :=
  G.run (G.init iv) log

/-- The graph replayed along a longer transcript is one more step. -/
theorem replay_append (G : SpongeGraph Store Node Dg E C) (iv : SpongeState Dg E C)
    (log : List (PermEntry (SpongeState Dg E C))) (e : PermEntry (SpongeState Dg E C)) :
    G.replay iv (log ++ [e]) = G.step (G.replay iv log) e := by
  exact run_append G _ log e

end SpongeGraph

end EthLib.Cryptography.Sponge
