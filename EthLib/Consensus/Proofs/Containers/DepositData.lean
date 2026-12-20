module

public import EthLib.Consensus.Containers.Operations
public import EthLib.Serialization.Proofs.Ssz.Typed.FieldRoots

/-!
# Proofs: the root of deposit data

The root of deposit data is seven hashes of its fields, with a hash in any lawful monad.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

/-- The root of deposit data is seven hashes, with a hash in any lawful monad.

The Phase 0 beacon chain specification gives its fields, §DepositData.

It makes the key 48 bytes, the signature 96 and the amount 8, §Types. -/
theorem hashTreeRootM_depositData {m : Type → Type} [Monad m] [LawfulMonad m]
    -- The hash.
    (hash : ByteArray → m ByteArray)
    -- The deposit data.
    (data : DepositData) :
    -- Its root with that hash is the result of the seven hashes below.
    (hashTreeRootM (Hasher.ofHash hash) (SszType.desc DepositData)
      (SszType.toValue data)).run = (do
      -- The public key takes one hash.
      let pubkey ← hash ⟨data.pubkey.bytes.toArray ++ Array.replicate 16 0⟩
      -- The first half of the signature is its first 64 bytes.
      let low ← hash ⟨data.signature.toArray.extract 0 64⟩
      -- The second half of the signature, padded with 32 zero bytes.
      let high ← hash ⟨data.signature.toArray.extract 64 96 ++ Array.replicate 32 0⟩
      -- The two halves of the signature join.
      let signature ← hash (low ++ high)
      -- The key root and the credentials take one hash.
      let left ← hash (pubkey ++ ⟨data.withdrawalCredentials.toArray⟩)
      -- The amount is its 8 bytes and 24 zero bytes.
      let right ← hash (uintBytes 8 data.amount.toNat ++ ⟨Array.replicate 24 0⟩ ++ signature)
      -- The two halves of the container join.
      let root ← hash (left ++ right)
      return .ok root) := by
  -- The roots of the four fields, each stated for its SSZ shape.
  have pubkey : (hashTreeRootAtM (Hasher.ofHash hash) 1 (.byteVector 48)
      (.bytes ⟨data.pubkey.bytes.toArray⟩)).run = (do
        return .ok (← hash ⟨data.pubkey.bytes.toArray ++ Array.replicate 16 0⟩)) :=
    hashTreeRootM_bytes48 (Hasher.ofHash hash) data.pubkey.bytes
  have credentials : (hashTreeRootAtM (Hasher.ofHash hash) 1 (.byteVector 32)
      (.bytes ⟨data.withdrawalCredentials.toArray⟩)).run = _ :=
    hashTreeRootM_bytes32 (Hasher.ofHash hash) data.withdrawalCredentials
  have amount : (hashTreeRootAtM (Hasher.ofHash hash) 1 (.uint 8)
      (.uint data.amount.toNat)).run = _ :=
    hashTreeRootM_uint64 (Hasher.ofHash hash) data.amount
  have signature : (hashTreeRootAtM (Hasher.ofHash hash) 1 (.byteVector 96)
      (.bytes ⟨data.signature.toArray⟩)).run = _ :=
    hashTreeRootM_bytes96 hash data.signature
  show (hashTreeRootAtM (Hasher.ofHash hash) 2 (.container ["pubkey", "withdrawal_credentials",
    "amount", "signature"] [.byteVector 48, .byteVector 32, .uint 8, .byteVector 96])
    (.seq [.bytes ⟨data.pubkey.bytes.toArray⟩, .bytes ⟨data.withdrawalCredentials.toArray⟩,
      .uint data.amount.toNat, .bytes ⟨data.signature.toArray⟩])).run = _
  unfold hashTreeRootAtM
  simp only [merkleLayout, List.length_cons, List.length_nil, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, liftM_pure, pure_bind, List.zip_cons_cons, List.zip_nil_left,
    List.map_cons, List.map_nil, MerkleLayout.nesting, layoutChunksWithM, Leaves.count,
    Option.getD_none, List.drop_zero, Nat.sub_zero, List.take_succ_cons, List.take_zero,
    List.mapM_cons, List.mapM_nil]
  simp only [ExceptT.run_bind, ExceptT.run_pure, bind_assoc, pubkey, credentials, amount,
    signature, pure_bind]
  simp only [merkleizeBoundedUncheckedM, List.size_toArray, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.reduceAdd, Nat.lt_irrefl, ↓reduceIte, ExceptT.run_lift,
    show depthFor 4 = 2 from depthFor_pow 2]
  simp [subtreeAtM_ofHash_four hash, combineM, padded]

end EthLib.Consensus
