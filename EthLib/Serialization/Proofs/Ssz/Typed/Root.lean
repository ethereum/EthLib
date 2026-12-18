module

public import EthLib.Serialization.Proofs.Ssz.Typed.Basic
public import EthLib.Serialization.Proofs.Ssz.Typed.Class
public import EthLib.Serialization.Proofs.Ssz.Codec.Binding
public import EthLib.Serialization.Proofs.Ssz.Codec.RootDomain
public import EthLib.Serialization.Proofs.Ssz.Codec.Summary

/-!
# Proofs: the root of a typed SSZ value

Every lawful typed value has a 32-byte root, and a 32-byte value is its own root.

Two values with one root are equal, or the two root computations contain a SHA-256 collision.
-/

@[expose] public section

namespace EthLib.Serialization.Ssz

open SszType

namespace SszType

/-- Every count of a typed value fits the 256-bit word mixed into its root. -/
def Sized {α : Type} [SszType α] (a : α) : Prop :=
  CommitmentSized (desc α) (toValue a)

variable {α : Type} [SszType α]

section Projection

variable [LawfulSszProjection α]

/-- The typed root is the untyped root of the value. -/
theorem hashTreeRoot_ok_iff {a : α} {root : Vector UInt8 32} :
    hashTreeRoot a = .ok root ↔ Ssz.hashTreeRoot (desc α) (toValue a) = .ok ⟨root.toArray⟩ := by
  rw [hashTreeRoot_eq]
  cases rooted : Ssz.hashTreeRoot (desc α) (toValue a) with
  | error fault => simp [bind, Except.bind]
  | ok bytes =>
    simp only [bind, Except.bind, Except.ok.injEq]
    exact toChunk_ok_iff

/-- Every value whose counts fit their length words has a root. -/
theorem hashTreeRoot_total {a : α} (sized : Sized a) : ∃ root, hashTreeRoot a = .ok root := by
  obtain ⟨root, rooted, width⟩ := Ssz.hashTreeRoot_total (desc α) (toValue a)
    LawfulSszProjection.wellFormed (LawfulSszProjection.fits a) sized
  exact ⟨⟨root.data, width⟩, hashTreeRoot_ok_iff.mpr rooted⟩

/-- Every value of a type whose limits are below 2^256, with none missing, is sized. -/
theorem sized_of_countsBounded (bounded : (desc α).countsBounded = true) (a : α) : Sized a :=
  commitmentSized_of_countsBounded bounded (LawfulSszProjection.fits a)

/-- A value with a root is sized, since its root writes every count in it. -/
theorem sized_of_hashTreeRoot {a : α} {root : Vector UInt8 32}
    (rooted : hashTreeRoot a = .ok root) : Sized a :=
  commitmentSized_of_hashTreeRoot (LawfulSszProjection.fits a) (hashTreeRoot_ok_iff.mp rooted)

/-- A type all of whose values are sized. -/
class AlwaysSized (α : Type) [SszType α] : Prop where
  /-- Every value is sized. -/
  sized : ∀ a : α, Sized a

/-- A type whose limits are all below 2^256, with none missing, has only sized values. -/
theorem AlwaysSized.of_countsBounded (bounded : (desc α).countsBounded = true) :
    AlwaysSized α :=
  ⟨sized_of_countsBounded bounded⟩

/-- A type that bounds its counts has only sized values. -/
instance [CountsBounded α] : AlwaysSized α :=
  .of_countsBounded CountsBounded.bounded

/-- A 32-byte value is its own root. -/
theorem hashTreeRoot_bytes32 (root : Vector UInt8 32) : hashTreeRoot root = .ok root :=
  hashTreeRoot_ok_iff.mpr (hashTreeRoot_chunk (by simp [bytesPerChunk]))

end Projection

variable [LawfulSszType α]

/-- Two values with one root are equal, or a search finds a SHA-256 collision. -/
theorem hashTreeRoot_binding
    -- Fix two values `a` and `b` and a 32-byte root.
    {a b : α} {root : Vector UInt8 32}
    -- Every variable-size count in `a` fits the 256-bit word mixed into its root.
    (leftSized : CommitmentSized (desc α) (toValue a))
    -- Every variable-size count in `b` fits the 256-bit word mixed into its root.
    (rightSized : CommitmentSized (desc α) (toValue b))
    -- The root of `a` is `root`.
    (left : hashTreeRoot a = .ok root)
    -- The root of `b` is `root` too.
    (right : hashTreeRoot b = .ok root) :
    -- Either the two values are equal.
    a = b ∨
      -- Or there are two root computations `leftTree` and `rightTree`.
      ∃ leftTree rightTree,
        -- The value `a` expands to the root computation `leftTree`.
        valueTree (desc α) (toValue a) = .ok leftTree ∧
        -- The value `b` expands to the root computation `rightTree`.
        valueTree (desc α) (toValue b) = .ok rightTree ∧
        -- The search over the hash inputs of the two computations returns `x` and `y`.
        ∃ x y, findMessageCollision leftTree.messages rightTree.messages = some (x, y) ∧
          -- The message `x` is hashed in the computation of `a`.
          x ∈ leftTree.messages ∧
          -- The message `y` is hashed in the computation of `b`.
          y ∈ rightTree.messages ∧
          -- The messages are different, 64 bytes each, with one SHA-256 digest.
          MessageCollision x y := by
  rcases Ssz.hashTreeRoot_binding LawfulSszType.wellFormed (LawfulSszType.fits a)
      (LawfulSszType.fits b) leftSized rightSized (hashTreeRoot_ok_iff.mp left)
      (hashTreeRoot_ok_iff.mp right) with same | collision
  · -- Equal untyped values read back as equal typed values.
    left
    have back := congrArg (ofValue (α := α)) same
    rw [LawfulSszType.ofValue_toValue, LawfulSszType.ofValue_toValue] at back
    exact Except.ok.inj back
  · exact .inr collision

end SszType

/-- A boolean mixes in no count. -/
instance : SszType.AlwaysSized Bool := .of_countsBounded rfl

/-- An integer mixes in no count. -/
instance : SszType.AlwaysSized UInt8 := .of_countsBounded rfl

@[inherit_doc instAlwaysSizedUInt8] instance : SszType.AlwaysSized UInt16 := .of_countsBounded rfl

@[inherit_doc instAlwaysSizedUInt8] instance : SszType.AlwaysSized UInt32 := .of_countsBounded rfl

@[inherit_doc instAlwaysSizedUInt8] instance : SszType.AlwaysSized UInt64 := .of_countsBounded rfl

@[inherit_doc instAlwaysSizedUInt8]
instance : SszType.AlwaysSized (BitVec 128) := .of_countsBounded rfl

@[inherit_doc instAlwaysSizedUInt8]
instance : SszType.AlwaysSized Base.U256 := .of_countsBounded rfl

/-- A fixed number of bytes mixes in no count. -/
instance {n : Nat} [NeZero n] : SszType.AlwaysSized (Vector UInt8 n) := .of_countsBounded rfl

end EthLib.Serialization.Ssz
