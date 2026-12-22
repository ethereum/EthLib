module

public import EthLib.Execution.Proofs.Transactions.Envelope
public import EthLib.Cryptography.Hash.Collision
public import EthLib.Serialization.Proofs.Rlp.RoundTrip
import EthLib.Base.Proofs.ByteOrder
import EthLib.Base.Proofs.Bytes
import EthLib.Execution.Proofs.FrameTransactions.Claims

/-!
# Proofs: frame transaction identifiers and payload hashes

An identifier covers each claim and the length of its proof.

The payload hash also covers the proof bytes.

Each binding theorem states the alternative of a collision on the corresponding bytes.

The sources are [Signature Hash][sig], [Transaction Hash][tx] and [Networking][net] in EIP-8141.

[net]: https://github.com/ethereum/EIPs/blob/9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1/EIPS/eip-8141.md#networking
[sig]: https://github.com/ethereum/EIPs/blob/9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1/EIPS/eip-8141.md#signature-hash
[tx]: https://github.com/ethereum/EIPs/blob/9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1/EIPS/eip-8141.md#transaction-hash
-/

@[expose] public section

/-! ## The items of a frame and of a frame transaction -/

namespace EthLib.Execution.FrameTransactions

open EthLib.Serialization.Rlp

/-- Two frames with one item, whatever data item each carries, and the same data, are equal. -/
theorem Frame.eq_of_itemWith {f1 f2 : Frame} {x1 x2 : Item} (h : f1.itemWith x1 = f2.itemWith x2)
    (hd : f1.data = f2.data) : f1 = f2 := by
  unfold Frame.itemWith at h
  simp only [Item.list.injEq, List.cons.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
  have hi : f1.toItem = f2.toItem := by
    simp only [Frame.toItem, Frame.itemWith, h1, h2, h3, h4, h5, hd]
  -- The decoder reads each frame back from its item.
  have := Frame.ofItem_toItem f1
  rw [hi, Frame.ofItem_toItem] at this
  exact (Except.ok.inj this).symm

/-- Two equal frame items have the same data item. -/
theorem Frame.dataItem_eq_of_itemWith {f1 f2 : Frame} {x1 x2 : Item}
    (h : f1.itemWith x1 = f2.itemWith x2) : x1 = x2 := by
  unfold Frame.itemWith at h
  simp only [Item.list.injEq, List.cons.injEq] at h
  exact h.2.2.2.2.2.1

/-- Two equal frame items have the same mode. -/
theorem Frame.mode_eq_of_itemWith {f1 f2 : Frame} {x1 x2 : Item}
    (h : f1.itemWith x1 = f2.itemWith x2) : f1.mode = f2.mode := by
  unfold Frame.itemWith at h
  simp only [Item.list.injEq, List.cons.injEq] at h
  have := congrArg FrameMode.ofItem h.1
  rw [FrameMode.ofItem_scalar, FrameMode.ofItem_scalar] at this
  exact Except.ok.inj this

/-- Two transactions with one item, under one map of frames, have the same frame items. -/
theorem FrameTransaction.frameItems_eq_of_itemWith {g : Frame → Item}
    {tx1 tx2 : FrameTransaction} (h : tx1.itemWith g = tx2.itemWith g) :
    tx1.frames.map g = tx2.frames.map g := by
  unfold FrameTransaction.itemWith FrameTransaction.itemWithFrames at h
  simp only [Item.list.injEq, List.cons.injEq] at h
  exact h.2.2.2.2.1

/-- Two transactions with the same frames and one item, under one map of frames, are equal. -/
theorem FrameTransaction.eq_of_itemWith {g : Frame → Item} {tx1 tx2 : FrameTransaction}
    (h : tx1.itemWith g = tx2.itemWith g) (hf : tx1.frames = tx2.frames) : tx1 = tx2 := by
  have hi : tx1.toItem = tx2.toItem := by
    unfold FrameTransaction.itemWith FrameTransaction.itemWithFrames at h
    simp only [Item.list.injEq, List.cons.injEq] at h
    obtain ⟨hc, hk, hn, hs, -, hfee, hb, -⟩ := h
    unfold FrameTransaction.toItem FrameTransaction.itemWith FrameTransaction.itemWithFrames
    rw [hc, hk, hn, hs, hfee, hb, hf]
  -- The decoder reads each transaction back from its item.
  have := FrameTransaction.ofItem_toItem tx1
  rw [hi, FrameTransaction.ofItem_toItem] at this
  exact (Except.ok.inj this).symm

end EthLib.Execution.FrameTransactions

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.FrameTransactions
open EthLib.Serialization.Rlp
open EthLib.Cryptography.Hash (IsCollision)
open EthLib.Cryptography.Hash.Keccak

/-! ## Bytes -/

/-- Two lists of chunks of one positive length that join to the same bytes are equal. -/
theorem eq_of_foldl_append_chunks_eq {n : Nat} (hn : 0 < n) : ∀ {l1 l2 : List (Vector UInt8 n)},
    l1.foldl (fun (acc : ByteArray) d => acc ++ ⟨d.toArray⟩) .empty =
      l2.foldl (fun (acc : ByteArray) d => acc ++ ⟨d.toArray⟩) .empty → l1 = l2 := by
  intro l1 l2 h
  -- The chunks join to the same bytes, so their byte arrays agree one by one.
  have hmap := EthLib.Base.map_eq_of_foldl_append_eq (f := fun d : Vector UInt8 n => ⟨d.toArray⟩)
    hn (fun d => Vector.size_toArray d) h
  -- A chunk is determined by its byte array.
  exact (List.map_inj_right fun a b hab => Vector.toArray_inj.mp (congrArg ByteArray.data hab)).mp
    hmap

/-! ## Elided frames -/

/-- Setting the elision bit adds 64 to a frame's three flag bits. -/
private theorem flags_elided (f : FrameFlags) : f.toNat ||| ELIDED_FLAG = f.toNat + 64 := by
  rcases f with ⟨_ | _, _ | _, _ | _⟩ <;> decide

/-- The transaction decoder rejects the flags of an elided proof in every frame mode. -/
theorem elidedFlags_rejected (f : FrameFlags) :
    FrameFlags.ofItem (.scalar (f.toNat ||| ELIDED_FLAG)) =
      .error (.reservedFlags (f.toNat ||| ELIDED_FLAG)) := by
  rw [flags_elided]
  simp [FrameFlags.ofItem, toScalar_scalar, FrameFlags.ofNat?, Except.mapError, bind,
    Except.bind, show ¬f.toNat + 64 < 8 by omega]
  rfl

/-- Elision leaves an already elided proof unchanged. -/
theorem elideProofData_of_elided {index flags : Nat} (h : flags &&& ELIDED_FLAG ≠ 0)
    (data : ByteArray) : elideProofData index flags data = .ok (flags, data) := by
  rw [elideProofData, ite_eq_left h]

/-- A second elision gives the same flags and data as the first. -/
theorem elideProofData_idempotent {index flags flags' : Nat} {data data' : ByteArray}
    (h : elideProofData index flags data = .ok (flags', data')) :
    elideProofData index flags' data' = .ok (flags', data') := by
  apply elideProofData_of_elided
  unfold elideProofData at h
  split at h
  · cases h
    assumption
  obtain ⟨-, h⟩ := bind_unit_ok_iff.mp h
  dsimp only at h
  split at h
  · cases h
    rw [Nat.and_or_distrib_right, Nat.and_self]
    simp [Nat.or_eq_zero_iff, ELIDED_FLAG]
  · contradiction

/-- Elision rejects an unrepresentable proof length after checking the claim. -/
theorem elideProofData_of_overflow {index flags : Nat} {data : ByteArray}
    (unmarked : flags &&& ELIDED_FLAG = 0) (checked : validateProofClaim index data = .ok ())
    (large : 2 ^ 32 ≤ data.size - claimLength data) :
    elideProofData index flags data =
      .error (.encoding (.scalarTooLarge (data.size - claimLength data) 32)) := by
  simp [elideProofData, unmarked, checked, Nat.not_lt_of_le large, bind, Except.bind]

/-- A transaction frame carries all its proof bytes, so elision always measures them. -/
private theorem elidedFrameItem_eq (index : Nat) (f : Frame) :
    -- Only a proof frame changes its data item.
    elidedFrameItem index f =
      if f.mode = .proof then
        -- The claim must pass all its checks.
        match validateProofClaim index f.data with
        | .error e => .error e
        | .ok () =>
          -- Only a proof length below 2^32 fits the signing input.
          if f.proof.size < 2 ^ 32 then
            .ok (f.itemWith (.bytes (f.claim ++ bytesOfVector (ByteOrder.toBE 4 f.proof.size)))
              (f.flags.toNat ||| ELIDED_FLAG))
          else .error (.encoding (.scalarTooLarge f.proof.size 32))
      -- Every other frame keeps its original item.
      else .ok f.toItem := by
  have hflags : f.flags.toNat &&& ELIDED_FLAG = 0 := by
    generalize f.flags = flags
    rcases flags with ⟨_ | _, _ | _, _ | _⟩ <;> decide
  simp only [elidedFrameItem, elideProofData, hflags, ne_eq, not_true_eq_false, ↓reduceIte,
    Frame.claim, Frame.proof, ByteArray.size_extract, Nat.min_self]
  split
  · cases validateProofClaim index f.data with
    | error => rfl
    | ok =>
      by_cases h : f.data.size - claimLength f.data < 2 ^ 32 <;>
        simp only [h, ↓reduceIte, bind, Except.bind] <;> rfl
  · rfl

/-- Recover the mode of a frame from a signing item. -/
private theorem mode_of_elidedFrameItem {index : Nat} {f : Frame} {item : Item}
    (h : elidedFrameItem index f = .ok item) :
    ∃ rest, item = .list (.scalar f.mode.code :: rest) := by
  rw [elidedFrameItem_eq] at h
  split at h
  · split at h
    · contradiction
    split at h
    · cases h
      exact ⟨_, rfl⟩
    · contradiction
  · cases h
    exact ⟨_, rfl⟩

/-- Two frames with one signing item have one mode. -/
theorem mode_eq_of_elidedFrameItem {index : Nat} {f1 f2 : Frame} {item : Item}
    (h1 : elidedFrameItem index f1 = .ok item)
    (h2 : elidedFrameItem index f2 = .ok item) :
    f1.mode = f2.mode := by
  obtain ⟨r1, hr1⟩ := mode_of_elidedFrameItem h1
  obtain ⟨r2, hr2⟩ := mode_of_elidedFrameItem h2
  have h := (List.cons.inj (Item.list.inj (hr1.symm.trans hr2))).1
  have hm := congrArg FrameMode.ofItem h
  rw [FrameMode.ofItem_scalar, FrameMode.ofItem_scalar] at hm
  exact Except.ok.inj hm

/-- The signing item of a proof frame retains the claim and a length that fits in four bytes. -/
theorem elidedFrameItem_of_proof {index : Nat} {f : Frame} {item : Item}
    (h : elidedFrameItem index f = .ok item) (hp : f.mode = .proof) :
    validateProofClaim index f.data = .ok () ∧ f.proof.size < 2 ^ 32 ∧
    item = f.itemWith (.bytes (f.claim ++ bytesOfVector (ByteOrder.toBE 4 f.proof.size)))
      (f.flags.toNat ||| ELIDED_FLAG) := by
  rw [elidedFrameItem_eq, ite_eq_left hp] at h
  split at h
  · contradiction
  split at h
  · exact ⟨by assumption, by assumption, (Except.ok.inj h).symm⟩
  · contradiction

/-- Two proof frames with one signing item have one claim, and proofs of one length. -/
theorem claim_eq_of_elidedFrameItem {index : Nat} {f1 f2 : Frame} {item : Item}
    (h1 : elidedFrameItem index f1 = .ok item)
    (h2 : elidedFrameItem index f2 = .ok item)
    (hproof : f1.mode = .proof) :
    f1.claim = f2.claim ∧ f1.proof.size = f2.proof.size := by
  have hproof2 : f2.mode = .proof := mode_eq_of_elidedFrameItem h1 h2 ▸ hproof
  obtain ⟨-, hb1, hi1⟩ := elidedFrameItem_of_proof h1 hproof
  obtain ⟨-, hb2, hi2⟩ := elidedFrameItem_of_proof h2 hproof2
  have h := hi1.symm.trans hi2
  simp only [Frame.itemWith, Item.list.injEq, List.cons.injEq] at h
  have hd := Item.bytes.inj h.2.2.2.2.2.1
  -- The final four bytes give the proof length, and all preceding bytes give the claim.
  have hs := congrArg ByteArray.size hd
  simp only [ByteArray.size_append, size_bytesOfVector] at hs
  have hc := ByteArray.append_inj_left hd (Nat.add_right_cancel hs)
  rw [hc, ByteArray.append_right_inj] at hd
  exact ⟨hc, ByteOrder.toBE_inj hb1 hb2 (bytesOfVector_injective hd)⟩

/-- Two frames with one signing item agree when they also agree on proof bytes. -/
theorem eq_of_elidedFrameItem {index : Nat} {f1 f2 : Frame} {item : Item}
    (h1 : elidedFrameItem index f1 = .ok item)
    (h2 : elidedFrameItem index f2 = .ok item)
    (hp : f1.mode = .proof → f1.proof = f2.proof) : f1 = f2 := by
  have hm := mode_eq_of_elidedFrameItem h1 h2
  by_cases hproof : f1.mode = .proof
  · have hproof2 : f2.mode = .proof := hm ▸ hproof
    have hc := (claim_eq_of_elidedFrameItem h1 h2 hproof).1
    have h := (elidedFrameItem_of_proof h1 hproof).2.2.symm.trans
      (elidedFrameItem_of_proof h2 hproof2).2.2
    simp only [Frame.itemWith, Item.list.injEq, List.cons.injEq] at h
    obtain ⟨hmode, hflags, ht, hl, hv, -⟩ := h
    rw [flags_elided, flags_elided] at hflags
    have hf := Nat.add_right_cancel (scalar_injective _ _ hflags)
    apply Frame.eq_of_itemWith (x1 := .bytes .empty) (x2 := .bytes .empty)
    · simp only [Frame.itemWith, hmode, hf, ht, hl, hv]
    · rw [← f1.claim_append_proof, ← f2.claim_append_proof, hc, hp hproof]
  · have hproof2 : ¬f2.mode = .proof := hm ▸ hproof
    rw [elidedFrameItem, ite_eq_right hproof] at h1
    rw [elidedFrameItem, ite_eq_right hproof2] at h2
    have he := Except.ok.inj (h1.trans h2.symm)
    have := Frame.ofItem_toItem f1
    rw [he, Frame.ofItem_toItem] at this
    exact (Except.ok.inj this).symm

/-! ## The hashes -/

/-- A collision between two encodings of elided transactions under the given signing hash. -/
def FrameSigningCollision {α : Type} (hash : ByteArray → α) (tx1 tx2 : FrameTransaction) : Prop :=
  ∃ i1 i2 p1 p2, frameSigningItem tx1 = .ok i1 ∧ frameSigningItem tx2 = .ok i2 ∧
    encode i1 = .ok p1 ∧ encode i2 = .ok p2 ∧
    IsCollision hash (typedBytes .frame p1, typedBytes .frame p2)

/-- A 40-byte signature hash comes from the typed encoding of the signing item. -/
theorem exists_encode_of_frameSignatureHash40 {tx : FrameTransaction} {s : Vector UInt8 40}
    (h : frameSignatureHash40 tx = .ok s) :
    ∃ i p, frameSigningItem tx = .ok i ∧ encode i = .ok p ∧
      frameSigningHash40 (typedBytes .frame p) = s := by
  unfold frameSignatureHash40 at h
  obtain ⟨i, hi, h⟩ := bind_ok_iff.mp h
  obtain ⟨p, hp, h⟩ := bind_ok_iff.mp h
  exact ⟨i, p, hi, mapError_ok_iff.mp hp, Except.ok.inj h⟩

/-- A signature hash comes from the typed encoding of the signing item. -/
theorem exists_encode_of_frameSignatureHash {tx : FrameTransaction} {s : Hash32}
    (h : frameSignatureHash tx = .ok s) :
    ∃ i p, frameSigningItem tx = .ok i ∧ encode i = .ok p ∧
      frameSigningHash (typedBytes .frame p) = s := by
  obtain ⟨s40, h40, rfl⟩ := map_ok_iff.mp h
  obtain ⟨i, p, hi, hp, rfl⟩ := exists_encode_of_frameSignatureHash40 h40
  exact ⟨i, p, hi, hp, rfl⟩

private theorem signing_binding {α : Type} {hash : ByteArray → α} {s : α}
    {tx1 tx2 : FrameTransaction}
    (h1 : ∃ i p, frameSigningItem tx1 = .ok i ∧ encode i = .ok p ∧
      hash (typedBytes .frame p) = s)
    (h2 : ∃ i p, frameSigningItem tx2 = .ok i ∧ encode i = .ok p ∧
      hash (typedBytes .frame p) = s) :
    frameSigningItem tx1 = frameSigningItem tx2 ∨ FrameSigningCollision hash tx1 tx2 := by
  obtain ⟨i1, p1, hi1, hp1, hs1⟩ := h1
  obtain ⟨i2, p2, hi2, hp2, hs2⟩ := h2
  by_cases hsig : typedBytes .frame p1 = typedBytes .frame p2
  case neg => exact .inr ⟨i1, i2, p1, p2, hi1, hi2, hp1, hp2, hsig, hs1.trans hs2.symm⟩
  have hpp := typedBytes_injective _ hsig
  subst hpp
  -- RLP is injective, so the two signing items agree.
  exact .inl (by rw [hi1, hi2, encode_injective _ _ _ hp1 hp2])

/-- Two frame transactions with one signature hash have one signing item, or the hash collides. -/
theorem frameSignatureHash_binding {tx1 tx2 : FrameTransaction} {s : Hash32}
    (hash1 : frameSignatureHash tx1 = .ok s) (hash2 : frameSignatureHash tx2 = .ok s) :
    frameSigningItem tx1 = frameSigningItem tx2 ∨ FrameSigningCollision frameSigningHash tx1 tx2 :=
  signing_binding (exists_encode_of_frameSignatureHash hash1)
    (exists_encode_of_frameSignatureHash hash2)

/-- Equal 40-byte signature hashes give equal signing items or a collision on all 40 bytes. -/
theorem frameSignatureHash40_binding {tx1 tx2 : FrameTransaction} {s : Vector UInt8 40}
    (hash1 : frameSignatureHash40 tx1 = .ok s) (hash2 : frameSignatureHash40 tx2 = .ok s) :
    frameSigningItem tx1 = frameSigningItem tx2 ∨
      FrameSigningCollision frameSigningHash40 tx1 tx2 :=
  signing_binding (exists_encode_of_frameSignatureHash40 hash1)
    (exists_encode_of_frameSignatureHash40 hash2)

/-- Equal identifiers give equal signing items or a collision on the 32-byte signature hash. -/
theorem frameTransactionHash_binding {tx1 tx2 : FrameTransaction} {d : Hash32}
    (hash1 : frameTransactionHash tx1 = .ok d) (hash2 : frameTransactionHash tx2 = .ok d) :
    frameSigningItem tx1 = frameSigningItem tx2 ∨ FrameSigningCollision frameSigningHash tx1 tx2 :=
  frameSignatureHash_binding hash1 hash2

/-- Equal payload hashes give equal transactions, proofs included, or a Keccak-256 collision. -/
theorem framePayloadHash_binding {tx1 tx2 : FrameTransaction} {b1 b2 : ByteArray}
    (h1 : encodeTransaction (.frame tx1) = .ok b1)
    (h2 : encodeTransaction (.frame tx2) = .ok b2)
    (hash : keccak256 b1 = keccak256 b2) : tx1 = tx2 ∨ IsCollision keccak256 (b1, b2) := by
  by_cases h : b1 = b2
  · subst h
    exact .inl (Transaction.frame.inj (encodeTransaction_injective h1 h2))
  · exact .inr ⟨h, hash⟩

end EthLib.Execution.Transactions
