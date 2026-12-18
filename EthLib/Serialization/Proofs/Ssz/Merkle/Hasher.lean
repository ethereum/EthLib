module

public import EthLib.Base.Proofs.ExceptT
public import EthLib.Serialization.Ssz.Merkle.Tree

/-!
# Proofs: the SHA-256 instances of the merkleization

The merkleization takes a hash that may answer in a monad.

With SHA-256 it runs in the identity monad, and each step reads as a plain computation.
-/

@[expose] public section

namespace EthLib.Serialization.Ssz

open EthLib.Base

/-- Folding two nodes hashes their concatenation with SHA-256. -/
theorem combine_eq (left right : Bytes) :
    combine left right = Cryptography.Hash.Sha256.hash (left ++ right) :=
  rfl

/-- A subtree past the data is the zero subtree, a leaf is padded, and a parent folds two halves. -/
theorem subtreeAt_eq (chunks : Array Bytes) (depth start : Nat) :
    subtreeAt chunks depth start =
      if start ≥ chunks.size then zeroSubtree depth
      else
        match depth with
        | 0 => padded zeroChunk chunks start
        | d + 1 => combine (subtreeAt chunks d start) (subtreeAt chunks d (start + 2 ^ d)) := by
  unfold subtreeAt
  rw [subtreeAtM.eq_def]
  split
  · rfl
  · cases depth <;> rfl

/-- The bounded root checks the capacity, then roots the perfect tree of its depth. -/
theorem merkleizeBoundedUnchecked_eq (chunks : Array Bytes) (limit : Option Nat) :
    merkleizeBoundedUnchecked chunks limit = (do
      match limit with
      | some capacity =>
        if capacity < chunks.size then throw (.merkleizeLimit chunks.size capacity)
        return subtreeAt chunks (depthFor capacity) 0
      | none => return subtreeAt chunks (depthFor chunks.size) 0 : Except Err Bytes) := by
  unfold merkleizeBoundedUnchecked merkleizeBoundedUncheckedM
  cases limit with
  | none => rfl
  | some capacity =>
    by_cases over : capacity < chunks.size
    · simp only [over, ↓reduceIte]
      rfl
    · simp only [over, ↓reduceIte]
      rfl

/-- With any hasher in the identity monad, the bounded root checks the capacity first. -/
theorem merkleizeBoundedUncheckedM_id_eq
    -- Fix the hasher in the identity monad, the chunks and the optional capacity.
    (hasher : Hasher Id) (chunks : Array Bytes)
    (limit : Option Nat) :
    -- The bounded root with that hasher is the computation below.
    (merkleizeBoundedUncheckedM hasher chunks limit).run = (do
      match limit with
      -- With a capacity, more chunks than the capacity are refused.
      | some capacity =>
        if capacity < chunks.size then throw (.merkleizeLimit chunks.size capacity)
        -- Otherwise the root is that of the smallest perfect tree that holds the capacity.
        return (subtreeAtM hasher chunks (depthFor capacity) 0).run
      -- With no capacity, the root is that of the smallest perfect tree that holds the chunks.
      | none => return (subtreeAtM hasher chunks (depthFor chunks.size) 0).run
        : Except Err Bytes) := by
  unfold merkleizeBoundedUncheckedM
  cases limit with
  | none => rfl
  | some capacity =>
    by_cases over : capacity < chunks.size
    · simp only [over, ↓reduceIte]
      rfl
    · simp only [over, ↓reduceIte]
      rfl

/-- The progressive root, in any lawful monad, unfolds by one level of the spine. -/
theorem merkleizeProgressiveUncheckedM_unfold
    -- `m` is a lawful monad.
    {m : Type → Type} [Monad m] [LawfulMonad m]
    -- The hasher runs in that monad, and `level` is the level of the first subtree of `chunks`.
    (hasher : Hasher m) (chunks : List Bytes) (level : Nat) :
    -- The progressive root of `chunks` from `level` is the computation below.
    merkleizeProgressiveUncheckedM hasher chunks level =
      -- An empty suffix gives the zero chunk.
      if chunks.isEmpty then pure zeroChunk
      else
        -- Otherwise at most `4 ^ level` chunks from the front are rooted in a perfect tree first.
        subtreeAtM hasher (chunks.take (4 ^ level)).toArray (depthFor (4 ^ level)) 0
          >>= fun here =>
            -- Then the rest is rooted from the next level.
            merkleizeProgressiveUncheckedM hasher (chunks.drop (4 ^ level)) (level + 1)
              -- Last, the two roots are hashed, the first one on the left.
              >>= fun rest => combineM hasher.hash here rest := by
  unfold merkleizeProgressiveUncheckedM
  rw [progressiveWindows]
  split
  · simp [spineM]
  · -- The first run is rooted before the others, and its root is hashed last.
    simp [List.mapM_cons, spineM, List.foldrM_cons]

/-- The progressive root closes an empty suffix with a zero node.

Otherwise it hashes the root of one level against the root of the rest. -/
theorem merkleizeProgressiveUnchecked_unfold (chunks : List Bytes) (level : Nat) :
    merkleizeProgressiveUnchecked chunks level =
      if chunks.isEmpty then zeroChunk
      else
        combine (subtreeAt (chunks.take (4 ^ level)).toArray (depthFor (4 ^ level)) 0)
          (merkleizeProgressiveUnchecked (chunks.drop (4 ^ level)) (level + 1)) := by
  unfold merkleizeProgressiveUnchecked
  rw [merkleizeProgressiveUncheckedM_unfold]
  split <;> rfl

/-- Mixing a word in folds it in as the right child, with SHA-256. -/
theorem mixIn_eq (root word : Bytes) : mixIn root word = combine root word :=
  rfl

end EthLib.Serialization.Ssz
