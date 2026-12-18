module

public import EthLib.Serialization.Proofs.Ssz.Merkle.Hasher
public import EthLib.Serialization.Ssz.Codec.Root

/-!
# Proofs: the SHA-256 instance of the root of a value

The root of a value takes a hash that may answer in a monad.

With SHA-256 it runs in the identity monad, and each step reads as a plain computation.
-/

@[expose] public section

namespace EthLib.Serialization.Ssz

open EthLib.Base

/-- One more unit of budget roots the layout of the value, with a hasher in any monad. -/
theorem hashTreeRootAtM_succ {m : Type → Type} [Monad m] (hasher : Hasher m) (budget : Nat)
    (shape : Desc) (value : Value) :
    -- One more unit of budget roots the value in these steps.
    hashTreeRootAtM hasher (budget + 1) shape value = (do
      -- The layout of the value comes first, and an error there stops the root.
      let layout ← merkleLayout shape value
      -- The leaves become nodes, each nested value rooted with the budget left.
      let chunks ← layoutChunksAtM hasher budget layout
      -- With no limit the nodes form a progressive tree, else a tree of that capacity.
      let root ← match layout.limit with
        | none => ExceptT.lift (merkleizeProgressiveUncheckedM hasher chunks.toList)
        | some capacity => merkleizeBoundedUncheckedM hasher chunks (some capacity)
      -- The result depends on whether the layout has a word to mix in.
      match layout.mixin with
      -- With no word, the result is the root of the tree.
      | none => return root
      -- With a word, the result is the hash of the root and that word.
      | some word => ExceptT.lift (mixInM hasher root word)) :=
  rfl

/-- A spent budget gives no root. -/
theorem hashTreeRootAt_zero (shape : Desc) (value : Value) :
    hashTreeRootAt 0 shape value = .error .proofIncomplete := by
  simp only [hashTreeRootAt, hashTreeRootAtM]
  rfl

/-- One more unit of budget roots the layout of the value, then mixes in its word. -/
theorem hashTreeRootAt_succ (budget : Nat) (shape : Desc) (value : Value) :
    -- One more unit of budget roots the value in these steps.
    hashTreeRootAt (budget + 1) shape value = (do
      -- The layout of the value comes first, and an error there stops the root.
      let layout ← merkleLayout shape value
      -- The leaves become nodes, each nested value rooted with the budget left.
      let chunks ← layoutChunksAt budget layout
      -- With no limit the nodes form a progressive tree, else a tree of that capacity.
      let root ← match layout.limit with
        | none => .ok (merkleizeProgressiveUnchecked chunks.toList)
        | some capacity => merkleizeBoundedUnchecked chunks (some capacity)
      -- The result depends on whether the layout has a word to mix in.
      return match layout.mixin with
        -- With no word, the result is the root of the tree.
        | none => root
        -- With a word, the result is the hash of the root and that word.
        | some word => mixIn root word : Except Err Bytes) := by
  simp only [hashTreeRootAt, hashTreeRootAtM, ExceptT.run, exceptT_id_bind, exceptT_id_monadLift,
    exceptT_id_lift, exceptT_id_pure, except_bind_eq]
  cases merkleLayout shape value with
  | error => rfl
  | ok layout =>
    simp only [Except.bind]
    cases layout.limit <;> cases layout.mixin <;> rfl

/-- The leaves in a range, each nested value rooted with SHA-256. -/
theorem layoutChunksAt_eq (budget : Nat) (layout : MerkleLayout) (start : Nat)
    (stop : Option Nat) :
    -- The leaves from `start` up to but not including `stop` come from these steps.
    layoutChunksAt budget layout start stop = (do
      -- With no `stop`, the range ends at the leaf count of the layout.
      let last := stop.getD layout.leaves.count
      match layout.leaves with
      -- Packed leaves are already nodes, so the range is cut out of them.
      | .packed chunks => return chunks.extract start last
      | .nested values =>
        -- Nested leaves keep the positions of the range.
        let slots := (values.drop start).take (last - start)
        -- An empty position gives the zero node, and a value its root at the budget.
        let chunks ← slots.mapM fun slot =>
          match slot with
          | none => pure zeroChunk
          | some (shape, value) => hashTreeRootAt budget shape value
        return chunks.toArray : Except Err (Array Bytes)) := by
  simp only [layoutChunksAt, layoutChunksAtM, layoutChunksWithM, ExceptT.run]
  cases layout.leaves with
  | packed chunks => rfl
  | nested values =>
    simp only [exceptT_id_bind, except_bind_eq]
    rw [exceptT_id_mapM]
    rfl

/-- With any hasher in the identity monad, a spent budget gives no root. -/
theorem hashTreeRootAtM_id_zero (hasher : Hasher Id) (shape : Desc) (value : Value) :
    (hashTreeRootAtM hasher 0 shape value).run = .error .proofIncomplete := by
  simp only [hashTreeRootAtM]
  rfl

/-- With any hasher in the identity monad, one more unit of budget roots the layout. -/
theorem hashTreeRootAtM_id_succ (hasher : Hasher Id) (budget : Nat) (shape : Desc)
    (value : Value) :
    -- One more unit of budget roots the value in these steps.
    (hashTreeRootAtM hasher (budget + 1) shape value).run = (do
      -- The layout of the value comes first, and an error there stops the root.
      let layout ← merkleLayout shape value
      -- The leaves become nodes, each nested value rooted with the budget left.
      let chunks ← (layoutChunksAtM hasher budget layout).run
      -- With no limit the nodes form a progressive tree, else a tree of that capacity.
      let root ← match layout.limit with
        | none => .ok (merkleizeProgressiveUncheckedM hasher chunks.toList).run
        | some capacity => (merkleizeBoundedUncheckedM hasher chunks (some capacity)).run
      -- The result depends on whether the layout has a word to mix in.
      return match layout.mixin with
        -- With no word, the result is the root of the tree.
        | none => root
        -- With a word, the result is the hash of the root and that word.
        | some word => (mixInM hasher root word).run : Except Err Bytes) := by
  simp only [hashTreeRootAtM, ExceptT.run, exceptT_id_bind, exceptT_id_monadLift,
    exceptT_id_lift, exceptT_id_pure, except_bind_eq]
  cases merkleLayout shape value with
  | error => rfl
  | ok layout =>
    simp only [Except.bind]
    cases layout.limit <;> cases layout.mixin <;> rfl

/-- With any hasher in the identity monad, the leaves in a range, each nested value rooted. -/
theorem layoutChunksAtM_id_eq (hasher : Hasher Id) (budget : Nat) (layout : MerkleLayout)
    (start : Nat) (stop : Option Nat) :
    -- The leaves from `start` up to but not including `stop` come from these steps.
    (layoutChunksAtM hasher budget layout start stop).run = (do
      -- With no `stop`, the range ends at the leaf count of the layout.
      let last := stop.getD layout.leaves.count
      match layout.leaves with
      -- Packed leaves are already nodes, so the range is cut out of them.
      | .packed chunks => return chunks.extract start last
      | .nested values =>
        -- Nested leaves keep the positions of the range.
        let slots := (values.drop start).take (last - start)
        -- An empty position gives the zero node, and a value its root at the budget.
        let chunks ← slots.mapM fun slot =>
          match slot with
          | none => pure zeroChunk
          | some (shape, value) => (hashTreeRootAtM hasher budget shape value).run
        return chunks.toArray : Except Err (Array Bytes)) := by
  simp only [layoutChunksAtM, layoutChunksWithM, ExceptT.run]
  cases layout.leaves with
  | packed chunks => rfl
  | nested values =>
    simp only [exceptT_id_bind, except_bind_eq]
    rw [exceptT_id_mapM]
    rfl

/-- The root of a value spends the nesting of its type as its budget. -/
theorem hashTreeRoot_eq_nesting (shape : Desc) (value : Value) :
    hashTreeRoot shape value = hashTreeRootAt shape.nesting shape value :=
  rfl

end EthLib.Serialization.Ssz
