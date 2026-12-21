module

public import EthLib.Serialization.Proofs.Ssz.Merkle.Tree
public import EthLib.Serialization.Proofs.Ssz.Typed.Basic

/-!
# Proofs: the roots of the fields of a container

This module computes the roots of 32, 48 and 96 bytes, and of a 64-bit integer.

Each root takes at most three hashes, with a hash in any lawful monad.
-/

@[expose] public section

namespace EthLib.Serialization.Ssz

open EthLib.Base

/-- The 48 bytes of a vector and 16 zero bytes form its two packed nodes. -/
private theorem packBytes_bytes48 (bytes : Vector UInt8 48) :
    padded zeroChunk (Serialization.Ssz.packBytes ⟨bytes.toArray⟩) 0 ++
        padded zeroChunk (Serialization.Ssz.packBytes ⟨bytes.toArray⟩) 1 =
      ⟨bytes.toArray ++ Array.replicate 16 0⟩ := by
  have size : bytes.toArray.size = 48 := bytes.size_toArray
  simp [padded, Serialization.Ssz.packBytes, size, bytesPerChunk, Nat.ceilDiv, ← Array.append_assoc,
    Array.extract_append_extract, Array.extract_eq_self_of_le]

/-- A perfect tree of depth 1 over two nodes is one hash of the two nodes, with any hasher. -/
private theorem subtreeAtM_two {m : Type → Type} [Monad m] [LawfulMonad m] (hasher : Hasher m)
    {chunks : Array Bytes} (count : chunks.size = 2) :
    subtreeAtM hasher chunks 1 0 =
      combineM hasher.hash (padded zeroChunk chunks 0) (padded zeroChunk chunks 1) := by
  simp only [subtreeAtM, count]
  simp

/-- The root of 48 bytes, with any budget above zero, is one hash of those bytes and 16 zero bytes.

A field of a container is rooted with such a budget.

It holds for a hasher in any lawful monad. -/
theorem hashTreeRootAtM_bytes48 {m : Type → Type} [Monad m] [LawfulMonad m]
    (hasher : Hasher m) (budget : Nat) (bytes : Vector UInt8 48) :
    (hashTreeRootAtM hasher (budget + 1) (.byteVector 48) (.bytes ⟨bytes.toArray⟩)).run = (do
      return .ok (← hasher.hash ⟨bytes.toArray ++ Array.replicate 16 0⟩)) := by
  have size : (⟨bytes.toArray⟩ : Bytes).size = 48 := bytes.size_toArray
  have count : (Serialization.Ssz.packBytes ⟨bytes.toArray⟩).size = 2 := by
    simp [size, bytesPerChunk, Nat.ceilDiv]
  simp only [hashTreeRootAtM, merkleLayout, size, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, liftM_pure, pure_bind]
  simp only [layoutChunksWithM, MerkleLayout.packing, Option.getD_none, Leaves.count,
    Array.extract_size, pure_bind, bind_pure, merkleizeBoundedUncheckedM, Nat.lt_irrefl,
    ↓reduceIte, ExceptT.run_lift]
  rw [count, show depthFor 2 = 1 from depthFor_pow 1, subtreeAtM_two hasher count, combineM,
    packBytes_bytes48]
  simp only [bind_pure_comp]

/-- The root of 48 bytes is one hash of those bytes and 16 zero bytes.

It holds for a hasher in any lawful monad. -/
theorem hashTreeRootM_bytes48 {m : Type → Type} [Monad m] [LawfulMonad m]
    (hasher : Hasher m) (bytes : Vector UInt8 48) :
    (hashTreeRootM hasher (SszType.desc (Vector UInt8 48)) (SszType.toValue bytes)).run = (do
      return .ok (← hasher.hash ⟨bytes.toArray ++ Array.replicate 16 0⟩)) :=
  hashTreeRootAtM_bytes48 hasher 0 bytes

/-- The root of 96 bytes, the size of a signature, is three hashes.

The first 64 bytes form one message, and the last 32 bytes with 32 zero bytes the other.

The third hash joins the two digests.

It holds for a hash in any lawful monad. -/
theorem hashTreeRootM_bytes96 {m : Type → Type} [Monad m] [LawfulMonad m]
    (hash : ByteArray → m ByteArray) (bytes : Vector UInt8 96) :
    (hashTreeRootM (Hasher.ofHash hash) (SszType.desc (Vector UInt8 96))
      (SszType.toValue bytes)).run = (do
      let low ← hash ⟨bytes.toArray.extract 0 64⟩
      let high ← hash ⟨bytes.toArray.extract 64 96 ++ Array.replicate 32 0⟩
      return .ok (← hash (low ++ high))) := by
  have size : (⟨bytes.toArray⟩ : Bytes).size = 96 := bytes.size_toArray
  have count : (Serialization.Ssz.packBytes ⟨bytes.toArray⟩).size = 3 := by
    simp [size, bytesPerChunk, Nat.ceilDiv]
  show (hashTreeRootAtM (Hasher.ofHash hash) 1 (.byteVector 96) (.bytes ⟨bytes.toArray⟩)).run = _
  simp only [hashTreeRootAtM, merkleLayout, size, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, liftM_pure, pure_bind]
  simp only [layoutChunksWithM, MerkleLayout.packing, Option.getD_none, Leaves.count,
    Array.extract_size, pure_bind, bind_pure, merkleizeBoundedUncheckedM, Nat.lt_irrefl,
    ↓reduceIte, ExceptT.run_lift]
  rw [count, show depthFor 3 = 2 by simp [depthFor, Nat.ceilDiv],
    subtreeAtM_ofHash_four hash (by omega) (by omega)]
  simp [combineM, padded, Serialization.Ssz.packBytes, bytesPerChunk, Nat.ceilDiv, zeroChunk,
    Array.extract_append_extract]

/-- The root of 32 bytes is those bytes, with no hash.

It holds for a hasher in any lawful monad. -/
theorem hashTreeRootM_bytes32 {m : Type → Type} [Monad m] [LawfulMonad m]
    (hasher : Hasher m) (bytes : Vector UInt8 32) :
    (hashTreeRootM hasher (SszType.desc (Vector UInt8 32)) (SszType.toValue bytes)).run =
      pure (.ok ⟨bytes.toArray⟩) := by
  have size : (⟨bytes.toArray⟩ : Bytes).size = 32 := bytes.size_toArray
  have count : (Serialization.Ssz.packBytes ⟨bytes.toArray⟩).size = 1 := by
    simp [size, bytesPerChunk, Nat.ceilDiv]
  show (hashTreeRootAtM hasher 1 (.byteVector 32) (.bytes ⟨bytes.toArray⟩)).run = _
  simp only [hashTreeRootAtM, merkleLayout, size, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, liftM_pure, pure_bind]
  simp only [layoutChunksWithM, MerkleLayout.packing, Option.getD_none, Leaves.count, pure_bind,
    merkleizeBoundedUncheckedM, count, show depthFor 1 = 0 from depthFor_pow 0]
  simp [subtreeAtM, padded, Serialization.Ssz.packBytes, bytesPerChunk, Nat.ceilDiv,
    Array.extract_eq_self_of_le]

/-- The root of a 64-bit integer is its 8 bytes and 24 zero bytes, with no hash.

It holds for a hasher in any lawful monad. -/
theorem hashTreeRootM_uint64 {m : Type → Type} [Monad m] [LawfulMonad m]
    (hasher : Hasher m) (value : UInt64) :
    (hashTreeRootM hasher (SszType.desc UInt64) (SszType.toValue value)).run =
      pure (.ok (uintBytes 8 value.toNat ++ ⟨Array.replicate 24 0⟩)) := by
  have fits : uintFits 8 value.toNat = true := (uintFits_iff 8 _).mpr value.toNat_lt
  have size : (uintBytes 8 value.toNat).size = 8 := uintBytes_size 8 _
  have count : (Serialization.Ssz.packBytes (uintBytes 8 value.toNat)).size = 1 := by
    simp [size, bytesPerChunk, Nat.ceilDiv]
  have encoded : serialize (.uint 8) (.uint value.toNat) = pure (uintBytes 8 value.toNat) := by
    simp only [serialize, fits, ↓reduceIte]
    rfl
  show (hashTreeRootAtM hasher 1 (.uint 8) (.uint value.toNat)).run = _
  simp only [hashTreeRootAtM, merkleLayout, fixedLeaf, encoded, pure_bind, liftM_pure]
  simp only [layoutChunksWithM, MerkleLayout.packing, Option.getD_none, Leaves.count, pure_bind,
    merkleizeBoundedUncheckedM, count, show depthFor 1 = 0 from depthFor_pow 0]
  -- The one node is the integer's bytes, which a cut at 32 bytes keeps whole, then zeros.
  have whole : (uintBytes 8 value.toNat).extract 0 32 = uintBytes 8 value.toNat :=
    ByteArray.ext (by simp [Array.extract_eq_self_of_le, size])
  simp [subtreeAtM, padded, Serialization.Ssz.packBytes, size, bytesPerChunk,
    Nat.ceilDiv, whole]

end EthLib.Serialization.Ssz
