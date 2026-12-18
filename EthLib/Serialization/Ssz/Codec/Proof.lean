module

public import EthLib.Serialization.Ssz.Codec.Root
public import EthLib.Serialization.Ssz.Merkle.Verify

/-!
Reading an index against a value's data, and building the proofs that carry it.

A proof is the nodes at the branch indices of one index, or at the helper indices of several.

The tree is the one the root of the value hashes, so a node is `H(left || right)` of its children.

[EIP-7916][eip7916] gives the spine of a progressive shape its indices.

[eip7916]: https://github.com/ethereum/EIPs/blob/875fcf6d084c096195fec170310514444f537133/EIPS/eip-7916.md#progressive-merkle-tree
-/

@[expose] public section

namespace EthLib.Serialization.Ssz

/--
Where a walk down the spine of a progressive shape stopped.

Level 1 of the spine holds leaf 0, level 2 holds leaves 1 to 4, and level 3 holds leaves 5 to 20.

A zero node closes the spine.
-/
structure SpineStop where
  /-- Turns of the index still to take, once the spine has been left or exhausted. -/
  depth : Nat
  /-- First leaf of the level reached. -/
  leavesFrom : Nat
  /-- Leaves that level holds. -/
  capacity : Nat
  /-- Whether the walk turned off the spine, rather than running out of turns on it. -/
  turnedLeft : Bool

/--
Walk the spine of a progressive shape, one turn per level.

A clear bit turns left, into the level's own subtree.

A set bit turns right, onto the next level, which holds four times as many leaves.
-/
def spineWalk (leafCount index : Nat) :
    (depth : Nat) → (leavesFrom : Nat) → (capacity : Nat) → Except Err SpineStop
  | 0, leavesFrom, capacity => .ok { depth := 0, leavesFrom, capacity, turnedLeft := false }
  | depth + 1, leavesFrom, capacity => do
    -- A level whose first leaf is past the data is a level the spine never opened.
    if leavesFrom ≥ leafCount then throw .pathPastSpine
    -- EIP-7916: the left child of a spine node is the subtree of its level, the right one the rest.
    if !gindexBit index depth then return { depth, leavesFrom, capacity, turnedLeft := true }
    -- The next level starts past this one, and holds four times as many leaves.
    spineWalk leafCount index depth (leavesFrom + capacity) (capacity * 4)

mutual

/--
Root of the subtree at one generalized index of a value's own Merkle tree.

The index is read from the top down, one bit per level.

The budget covers the declared type depth, which suffices for every addressable nested value.
-/
def nodeRootAt : Nat → Desc → Value → Nat → Except Err Bytes
  -- A budget of the type's nesting never runs out, so this answers only a budget set too low.
  | 0, _, _, _ => .error .proofIncomplete
  | budget + 1, shape, value, index => do
    -- No node has the index 0.
    if index < 1 then throw (.notAGindex index)
    -- The root sits on no branch, but it is still a node, so this walk answers for it.
    if index == 1 then return (← hashTreeRoot shape value)
    layoutNodeRoot budget (← merkleLayout shape value) index
termination_by budget => (budget, 0)

/--
Root of the node at an index below the root of a value, read against the value's layout.

So a walk that reads many nodes of one value can lay the value out once.
-/
def layoutNodeRoot (budget : Nat) (layout : MerkleLayout) (index : Nat) : Except Err Bytes := do
  -- Every bit below the leading one is a turn, so the bit width is the depth to walk.
  let full ← gindexLength index
  -- A mixed-in word is the right child, which puts the contents one level down on the left.
  let depth := if layout.mixin.isSome then full - 1 else full
  -- Under a root `H(r || w)`, the word `w` is node 3 and the contents `r` node 2.
  match layout.mixin with
  | some word =>
    if gindexBit index depth then
      -- A word is one leaf, so a turn below it descends into something with no parts.
      if depth != 0 then throw .pathIntoMixin
      return word
  | none => pure ()
  match layout.limit with
  | some capacity => boundedNode budget layout index depth 0 capacity
  -- A progressive shape spreads its leaves down a spine of widening subtrees.
  | none => progressiveNode budget layout index depth 0 1
termination_by (budget, 3)

/--
Root of a node of the subtree a walk ended in, or of something inside one leaf.

If the turns left are at most the height, the index stops inside this subtree.

Otherwise the index passes into the own tree of one leaf.
-/
def boundedNode (budget : Nat) (layout : MerkleLayout)
    (index depth leavesFrom capacity : Nat) : Except Err Bytes := do
  -- A bounded tree is padded out to a power of two, which fixes its height.
  let width := nextPow2 capacity
  let treeDepth := Nat.log2 width
  if depth ≤ treeDepth then
    -- After `t` turns down a tree of width `w`, a node spans `w / 2^t` leaves.
    --
    -- It is the root of those leaves, as a tree of that width.
    let span := width >>> depth
    let start := leavesFrom + gindexBelow index depth * span
    let chunks ← layoutChunksAt budget layout start (some (start + span))
    merkleizeBoundedUnchecked chunks (some span)
  else
    -- Past the bottom of this subtree, the remaining turns are read inside one leaf.
    let below := depth - treeDepth
    let leaf := leavesFrom + gindexBelow (index >>> below) treeDepth
    match layout.leaves with
    -- Packed data has no tree below a leaf, its elements sharing one node.
    | .packed _ => throw .pathIntoPacked
    | .nested values =>
      match values[leaf]? with
      | some (some (nestedShape, nestedValue)) =>
        -- The rest of the index, rebased, is an index in the tree of that nested value.
        nodeRootAt budget nestedShape nestedValue (gindexRebase index below)
      -- A position past the leaves, or one holding no value, has no tree to descend into.
      | _ => throw .pathIntoGap
termination_by (budget, 1)

/-- A progressive walk reads either a bounded level or the remaining spine. -/
def progressiveNode (budget : Nat) (layout : MerkleLayout)
    (index depth start capacity : Nat) : Except Err Bytes := do
  let stop ← spineWalk layout.leaves.count index depth start capacity
  if stop.turnedLeft then
    boundedNode budget layout index stop.depth stop.leavesFrom stop.capacity
  else
    -- Stopping on the spine covers the whole remaining suffix, zero terminator included.
    let rest ← layoutChunksAt budget layout stop.leavesFrom
    return merkleizeProgressiveFrom rest stop.capacity
termination_by (budget, 2)

end

/--
Root of the subtree at one generalized index of a value's own Merkle tree.

The budget is the nesting of the type plus the index, which is more than the walk can spend.

Each level enters one nested type or consumes one turn of the index.
-/
def nodeRoot (shape : Desc) (value : Value) (index : Nat) : Except Err Bytes :=
  nodeRootAt (shape.nesting + index) shape value index

/--
Roots of several nodes of a value's own Merkle tree, each under the budget of its index.

The value is laid out once, and every node below the root is read against that layout.
-/
def nodeRoots (shape : Desc) (value : Value) (indices : List Nat) : Except Err (List Bytes) :=
  -- The layout is the one each node would lay out again, so it is computed once here.
  let laid := merkleLayout shape value
  indices.mapM fun index =>
    -- The root and a non-index are answered without the layout.
    if index ≤ 1 then nodeRoot shape value index
    else do layoutNodeRoot (shape.nesting + index - 1) (← laid) index

/--
Branch that authenticates one generalized index of a value against its root.

Every node on the path contributes its sibling, bottom-up, as a verifier reads it.
-/
def buildProof (shape : Desc) (value : Value) (index : Nat) : Except Err (List Bytes) := do
  -- The node at each branch index, the sibling of each path node from the bottom up.
  nodeRoots shape value (← getBranchIndices index)

/--
Nodes that authenticate several generalized indices of a value at once.

Only what a verifier cannot rebuild is carried.

Branches that meet share every node above the meeting point, and those are dropped.
-/
def buildMultiproof (shape : Desc) (value : Value) (indices : List Nat) :
    Except Err (List Bytes) := do
  -- The node at each helper index, in the order of those indices.
  nodeRoots shape value (← getHelperIndices indices)

end EthLib.Serialization.Ssz
