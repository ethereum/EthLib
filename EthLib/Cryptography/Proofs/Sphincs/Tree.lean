module

public import EthLib.Cryptography.Sphincs.Tree
public import EthLib.Cryptography.Proofs.Merkle.Completeness
public import EthLib.Cryptography.Proofs.Merkle.Build

/-!
# Proofs: the trees of the leanSPHINCS hypertree

An honest path leads from a key's leaf to the root of its tree.

Each statement specializes one proved for every Merkle tree.
-/

@[expose] public section

namespace EthLib.Cryptography.Sphincs

open EthLib.Cryptography.Sphincs.Constants

/-- No layer is taller than the top one. -/
theorem Layer.height_le (layer : Layer) : layer.height ≤ TOP_HEIGHT := by
  cases layer <;> decide

/-! ## Unfolding, in any monad -/

section Monad

variable {m : Type → Type} [Monad m] (H : ByteArray → m (Vector UInt8 32))
  {pkSeed : PkSeed} {prf : Prf m} {layer : Layer} {tree : Nat}

/-- A node at height 0 is the leaf of one-time key `j`. -/
theorem node_zero (j : Nat) :
    node H pkSeed prf layer tree 0 j = otsPublicLeaf H pkSeed prf ⟨layer, tree, j⟩ :=
  rfl

/-- A node above height 0 hashes its two children, the left subtree first. -/
theorem node_succ (z j : Nat) :
    node H pkSeed prf layer tree (z + 1) j = (do
      let left ← node H pkSeed prf layer tree z (2 * j)
      let right ← node H pkSeed prf layer tree z (2 * j + 1)
      nodeHash H pkSeed layer tree ⟨z + 1, j⟩ left right) :=
  rfl

/-- A node at a position hashes its two children at `ADRS_node(l, tau, z, j)`, left first. -/
theorem nodeHash_eq_th (p : Merkle.Position) (left right : Digest) :
    nodeHash H pkSeed layer tree p left right
      = th H pkSeed (adrsNode layer tree p.level p.index) (packBytes left ++ packBytes right) :=
  rfl

/-- The fold of a path is the Merkle climb from key `e`'s leaf over the path's entries. -/
theorem fold_eq_climb (e : Nat) (leaf : Digest) (pi : Vector Digest layer.height) :
    fold H pkSeed layer tree e leaf pi
      = Merkle.climb (nodeHash H pkSeed layer tree) ⟨0, e⟩ leaf pi.toList :=
  rfl

/-- The fold of a path given entry by entry is the climb over the list of its entries.

The climb lemmas take a list and unfold it one height at a time. -/
theorem fold_ofFn (e : Nat) (leaf : Digest) (path : Nat → Digest) :
    fold H pkSeed layer tree e leaf (Vector.ofFn fun k : Fin layer.height => path k.val)
      = Merkle.climb (nodeHash H pkSeed layer tree) ⟨0, e⟩ leaf
          (List.ofFn fun k : Fin layer.height => path k.val) := by
  rw [fold_eq_climb, Vector.toList_ofFn]

/-! ## Only the heights of the tree matter

A tree hashes only at heights 1 to its own height, so only those node hashes matter.
-/

/-- A path is the same with any node hash that agrees on the heights of the tree. -/
theorem path_eq_of_agree (hash' : Merkle.Position → Digest → Digest → m Digest)
    (agree : ∀ q : Merkle.Position, 1 ≤ q.level → q.level ≤ layer.height →
      nodeHash H pkSeed layer tree q = hash' q) (e : Nat) :
    path H pkSeed prf layer tree e
      = Merkle.path hash' (leaves H pkSeed prf layer tree) layer.height e :=
  Merkle.path_congr _ hash' _ _ e fun q h1 h2 => agree q h1 (by omega)

/-- A fold is the same with any node hash that agrees on the heights of the tree. -/
theorem fold_eq_of_agree (hash' : Merkle.Position → Digest → Digest → m Digest)
    (agree : ∀ q : Merkle.Position, 1 ≤ q.level → q.level ≤ layer.height →
      nodeHash H pkSeed layer tree q = hash' q) (e : Nat)
    (leaf : Digest) (pi : Vector Digest layer.height) :
    fold H pkSeed layer tree e leaf pi = Merkle.climb hash' ⟨0, e⟩ leaf pi.toList :=
  Merkle.climb_congr _ hash' _ ⟨0, e⟩ leaf fun q h1 h2 =>
    agree q (by omega) (by simpa using h2)

/-- The root is the same with any node hash that agrees on the heights of the tree. -/
theorem treeRoot_eq_of_agree (hash' : Merkle.Position → Digest → Digest → m Digest)
    (agree : ∀ q : Merkle.Position, 1 ≤ q.level → q.level ≤ layer.height →
      nodeHash H pkSeed layer tree q = hash' q) :
    treeRoot H pkSeed prf layer tree
      = Merkle.root hash' (leaves H pkSeed prf layer tree) layer.height :=
  Merkle.node_congr _ hash' _ _ agree

end Monad

/-! ## A build holds the root and the paths -/

section Build

-- From here on, the statements hold for every hash function, run in the identity monad.
variable {H : ByteArray → Id (Vector UInt8 32)} {pkSeed : PkSeed} {prf : Prf Id} {layer : Layer}
  {tree : Nat}

/-- The top value of a tree's build is the tree's root. -/
theorem value_buildTree_run :
    (buildTree H pkSeed prf layer tree).run.value = (treeRoot H pkSeed prf layer tree).run :=
  Merkle.value_build_run _ _ _

/-- The path of a key of the tree, read from the tree's build, is the key's path. -/
theorem path_buildTree_run {e : Nat} (he : e < 2 ^ layer.height) :
    (buildTree H pkSeed prf layer tree).run.path layer.height e
      = (path H pkSeed prf layer tree e).run := by
  -- The key's ancestor at the top height is the root, node 0.
  have h := Merkle.path_build_run (nodeHash H pkSeed layer tree) (leaves H pkSeed prf layer tree)
    layer.height e
  rwa [Nat.div_eq_of_lt he] at h

end Build

/-! ## The path reaches the root -/

variable {f : ByteArray → Vector UInt8 32} {pkSeed : PkSeed} {prf : Prf Id} {layer : Layer}
  {tree : Nat}

/-- An honest path leads from key `e`'s leaf to node `floor(e / 2^h)` at the top height. -/
theorem fold_path (e : Nat) :
    (fold (pureHash f) pkSeed layer tree e (node (pureHash f) pkSeed prf layer tree 0 e).run
        (path (pureHash f) pkSeed prf layer tree e).run).run
      = (node (pureHash f) pkSeed prf layer tree layer.height (e / 2 ^ layer.height)).run :=
  Merkle.climb_path _ _ _ _

/-- A key of the tree, below `2^h`, reaches the tree's root.

Every key of the tree is below `2^h`. -/
theorem fold_path_root {e : Nat} (he : e < 2 ^ layer.height) :
    (fold (pureHash f) pkSeed layer tree e
        (otsPublicLeaf (pureHash f) pkSeed prf ⟨layer, tree, e⟩).run
        (path (pureHash f) pkSeed prf layer tree e).run).run
      = (treeRoot (pureHash f) pkSeed prf layer tree).run :=
  Merkle.climb_path_root (nodeHash (pureHash f) pkSeed layer tree)
    (leaves (pureHash f) pkSeed prf layer tree) he

end EthLib.Cryptography.Sphincs
