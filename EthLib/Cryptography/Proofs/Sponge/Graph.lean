module

public import EthLib.Cryptography.Proofs.Sponge.Basic

/-!
# Proofs: the sponge graph that a simulator keeps

The simulator of the sponge records the pairs of the permutation that it has answered.

It also roots some answers: a rooted state comes with the path of blocks that leads to it.

This module writes that bookkeeping once, over any representation of the graph.

A representation gives eight operations, and one step of the graph is written over them.

A representation may also observe every forward query, recorded or not, to keep tables of its own.
-/

@[expose] public section

namespace EthLib.Cryptography.Sponge

variable {σ Node Dg E C : Type}

/--
A query of the permutation with its answer: `(.inl x, π x)` forward, `(.inr y, π⁻¹ y)` inverse.
-/
abbrev PermEntry (A : Type) := (A ⊕ A) × A

/-- **The operations of a sponge graph**, stored as `σ`, with its rooted states named by `Node`.

A graph records pairs `(x, y)` of the permutation and roots some of their answers `y`.

A rooted answer is the child of a node, and its path is the path of that node and one block. -/
structure SpongeGraph (σ Node Dg E C : Type) where
  /-- The graph with no pair, whose only node is rooted at the initial state with no block. -/
  init : SpongeState Dg E C → σ
  /-- Whether a recorded pair starts at a state. -/
  hasIn : σ → SpongeState Dg E C → Bool
  /-- Whether a recorded pair ends at a state. -/
  hasOut : σ → SpongeState Dg E C → Bool
  /-- The newest node whose state has a capacity. -/
  newestAt : σ → C → Option Node
  /-- The state of a node. -/
  stateOf : σ → Node → SpongeState Dg E C
  /-- The graph with a new pair `(x, y)`, whose answer is not rooted. -/
  addPair : σ → SpongeState Dg E C → SpongeState Dg E C → σ
  /-- The graph with a new pair `(x, y)`, whose answer is rooted as a child of a node. -/
  addRooted : σ → SpongeState Dg E C → SpongeState Dg E C → Node → σ
  /-- The graph after it observes a forward query `x` with its answer `y`, before the step. -/
  observe : σ → SpongeState Dg E C → SpongeState Dg E C → σ

namespace SpongeGraph

/-- **The graph after a query of the permutation and its answer.**

A query whose pair is recorded in its direction leaves the graph as observed. -/
def step (G : SpongeGraph σ Node Dg E C) (g : σ) : PermEntry (SpongeState Dg E C) → σ
  | (.inl x, y) =>
    -- A forward query is observed first, recorded or not.
    let g := G.observe g x y
    if G.hasIn g x then g
    else
      -- A new pair is rooted under the newest node at the capacity of its input, if any.
      match G.newestAt g x.2 with
      | some v => G.addRooted g x y v
      | none => G.addPair g x y
  -- A new inverse pair is never rooted.
  | (.inr y, x) => if G.hasOut g y then g else G.addPair g x y

/-- The graph `g` stepped along a transcript, the oldest entry first. -/
def run (G : SpongeGraph σ Node Dg E C) (g : σ) : List (PermEntry (SpongeState Dg E C)) → σ
  | [] => g
  | e :: log => G.run (G.step g e) log

/-- Running along a transcript is folding the step over it. -/
theorem run_eq_foldl (G : SpongeGraph σ Node Dg E C) (g : σ)
    (log : List (PermEntry (SpongeState Dg E C))) : G.run g log = log.foldl G.step g := by
  induction log generalizing g with
  | nil => rfl
  | cons e log ih => exact ih _

/-- The graph replayed from `iv` along a transcript, the oldest entry first. -/
def replay (G : SpongeGraph σ Node Dg E C) (iv : SpongeState Dg E C)
    (log : List (PermEntry (SpongeState Dg E C))) : σ :=
  G.run (G.init iv) log

/-- The graph replayed along a longer transcript is one more step. -/
theorem replay_append (G : SpongeGraph σ Node Dg E C) (iv : SpongeState Dg E C)
    (log : List (PermEntry (SpongeState Dg E C))) (e : PermEntry (SpongeState Dg E C)) :
    G.replay iv (log ++ [e]) = G.step (G.replay iv log) e := by
  simp [replay, run_eq_foldl]

end SpongeGraph

end EthLib.Cryptography.Sponge
