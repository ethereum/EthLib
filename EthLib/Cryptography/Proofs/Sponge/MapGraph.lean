module

public import EthLib.Base.DMap
public import EthLib.Cryptography.Proofs.Sponge.Graph

/-!
# Proofs: the sponge graph in one map, with parent pointers

Each node stores its parent and the block from it, not its path.

So a query writes a few entries at any depth.

One lawful map holds every table: the graph, the first forward answers and an index of node keys.
-/

@[expose] public section

namespace EthLib.Cryptography.Sponge

open EthLib.Base

variable {Dg E C I : Type}

namespace MapGraph

/-- The record of a node: its state, its depth, and its parent with the block to it. -/
structure NodeData (Dg E C : Type) where
  /-- The state of the node. -/
  state : SpongeState Dg E C
  /-- The number of blocks of its path. -/
  depth : Nat
  /-- The parent and the block from the parent's state, except at the root. -/
  parent : Option (Nat × (Dg × E))

/-- How many nodes have a key: exactly one, named, or more than one.

No node: the index has no entry. -/
inductive Hits where
  /-- Exactly one node, `w`. -/
  | one (w : Nat)
  /-- Two or more nodes. -/
  | many

/-- The keys of the store: the form names a table, and the argument an entry in it. -/
inductive Key (Dg E C I : Type) where
  /-- A recorded pair starts at a state. -/
  | input (x : SpongeState Dg E C)
  /-- A recorded pair ends at a state. -/
  | output (y : SpongeState Dg E C)
  /-- The newest node at a capacity. -/
  | newest (c : C)
  /-- The record of a node. -/
  | node (w : Nat)
  /-- The number of nodes. -/
  | size
  /-- The first forward answer at a state. -/
  | forward (x : SpongeState Dg E C)
  /-- The nodes that have a key. -/
  | index (k : I)
  deriving DecidableEq

/-- The type of the value at each key. -/
abbrev Val : Key Dg E C I → Type
  | .input _ | .output _ => Unit
  | .newest _ | .size => Nat
  | .node _ => NodeData Dg E C
  | .forward _ => SpongeState Dg E C
  | .index _ => Hits

/-- The key of a node, if any, from its depth, its state and the last block of its path. -/
abbrev KeyFn (Dg E C I : Type) := Nat → SpongeState Dg E C → Dg × E → Option I

variable {M : Type} [DMap M (Key Dg E C I) Val]

/-- The number of nodes of the store. -/
def size (g : M) : Nat :=
  (DMap.get? g Key.size).getD 0

/-- Node `w` of the store with its record, if it has one. -/
def nodeAt (g : M) (w : Nat) : Option (Nat × NodeData Dg E C) :=
  match DMap.get? g (Key.node w) with
  | some d => some (w, d)
  | none => none

/-- The newest node at a capacity, with its record. -/
def newestAt (g : M) (c : C) : Option (Nat × NodeData Dg E C) :=
  match DMap.get? g (Key.newest c) with
  | some w => nodeAt g w
  | none => none

/-- The store `m` with one node, the root `iv`: node `0`, at depth zero, the newest at its capacity.

The other entries of `m` stay, so the theorems start from a map with no entry. -/
def initOn (m : M) (iv : SpongeState Dg E C) : M :=
  let m := DMap.insert m (Key.node 0) (⟨iv, 0, none⟩ : NodeData Dg E C)
  let m := DMap.insert m (Key.newest iv.2) (0 : Nat)
  DMap.insert m Key.size (1 : Nat)

/-- The store with a new pair `(x, y)`. -/
def addPair (g : M) (x y : SpongeState Dg E C) : M :=
  let g := DMap.insert g (Key.input x) ()
  DMap.insert g (Key.output y) ()

/-- The store with node `w` counted under a key: one node if it was the first, else many. -/
def addKey (g : M) (k : I) (w : Nat) : M :=
  match DMap.get? g (Key.index k) with
  | none => DMap.insert g (Key.index k) (Hits.one w)
  | some _ => DMap.insert g (Key.index k) Hits.many

variable [XorOp Dg] [XorOp E]

/-- The store with a new pair `(x, y)` whose answer is rooted as a child of node `v`.

The new node is the next number, the newest at the capacity of `y`.

If its depth, its state and its last block give it a key, the index counts it under that key. -/
def addRooted (key : KeyFn Dg E C I) (g : M) (x y : SpongeState Dg E C)
    (v : Nat × NodeData Dg E C) : M :=
  let n := size g
  let B := blockTo v.2.state x
  let g := addPair g x y
  let g := DMap.insert g (Key.node n) (⟨y, v.2.depth + 1, some (v.1, B)⟩ : NodeData Dg E C)
  let g := DMap.insert g (Key.newest y.2) n
  let g := DMap.insert g Key.size (n + 1)
  match key (v.2.depth + 1) y B with
  | some k => addKey g k n
  | none => g

/-- The store after it sees a forward query `x` with its answer `y`: the first answer is kept. -/
def observe (g : M) (x y : SpongeState Dg E C) : M :=
  DMap.insertIfNew g (Key.forward x) y

/-- **The sponge graph in one map**, with `key` naming the nodes in the index. -/
def graph (key : KeyFn Dg E C I) : SpongeGraph M (Nat × NodeData Dg E C) Dg E C where
  init := initOn DMap.empty
  hasIn g x := DMap.contains g (Key.input x)
  hasOut g y := DMap.contains g (Key.output y)
  newestAt := newestAt
  addPair := addPair
  addRooted := addRooted key
  observe := observe

/-- The blocks from node `w` up to the root, put in front of `acc`, for at most `fuel` steps. -/
def pathFrom (g : M) : Nat → Nat → List (Dg × E) → List (Dg × E)
  | 0, _, acc => acc
  | fuel + 1, w, acc =>
    match DMap.get? g (Key.node w) with
    | some ⟨_, _, some (p, B)⟩ => pathFrom g fuel p (B :: acc)
    | _ => acc

/-- The path of a node, read along its parents. -/
def pathOf (g : M) (v : Nat × NodeData Dg E C) : List (Dg × E) :=
  pathFrom g v.2.depth v.1 []

/-- The state and the path of a node. -/
def nodeOf (g : M) (v : Nat × NodeData Dg E C) : SpongeState Dg E C × List (Dg × E) :=
  (v.2.state, pathOf g v)

/-- The nodes of the store with their states and paths, the newest first. -/
def chains (g : M) : List (SpongeState Dg E C × List (Dg × E)) :=
  (List.range (size g)).reverse.filterMap fun w => (nodeAt g w).map (nodeOf g)

/-- The first forward answer at a state, if the store has seen one. -/
def forward (g : M) (x : SpongeState Dg E C) : Option (SpongeState Dg E C) :=
  DMap.get? g (Key.forward x)

/-- The state and the path of the only node with a key, or none if no node or several have it. -/
def resolve (g : M) (k : I) : Option (SpongeState Dg E C × List (Dg × E)) :=
  match DMap.get? g (Key.index k) with
  | some (Hits.one w) =>
    match nodeAt g w with
    | some v => some (nodeOf g v)
    | none => none
  | _ => none

/-- The key of a rooted state with its path: none at the root, else `key` at its last block. -/
def keyOf (key : KeyFn Dg E C I) (p : SpongeState Dg E C × List (Dg × E)) : Option I :=
  match p.2.getLast? with
  | some B => key p.2.length p.1 B
  | none => none

/-- Node `w` of the store has the key `k`. -/
def HasKey (key : KeyFn Dg E C I) (g : M) (k : I) (w : Nat) : Prop :=
  ∃ d, DMap.get? g (Key.node w) = some d ∧ keyOf key (nodeOf g (w, d)) = some k

end MapGraph

end EthLib.Cryptography.Sponge
