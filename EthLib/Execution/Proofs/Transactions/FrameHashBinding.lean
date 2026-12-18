module

public import EthLib.Execution.Proofs.Transactions.Envelope
public import EthLib.Execution.Proofs.Trie.Binding
public import EthLib.Serialization.Proofs.Rlp.RoundTrip
import EthLib.Base.Proofs.Bytes
import EthLib.Execution.Proofs.FrameTransactions.Claims

/-!
# Proofs: the hash of a frame transaction binds the transaction

Two frame transactions with one hash are equal, or one call of a hash inside it collides.

Two with one signature hash agree on all but their proof bytes, or the SHAKE256 hash collides.

That holds for the 32-byte hash and for the 40-byte one.

A frame transaction and one of another kind with one hash give a collision of Keccak-256.

The witness hash binds the proofs that the signature hash elides, so no rule of validity is needed.

The sources are the [Signature Hash][sig] and [Transaction Hash][tx] sections of EIP-8141.

[sig]: https://github.com/ethereum/EIPs/blob/e20631d9bdb1971a07c4670519237f5477c8d6cf/EIPS/eip-8141.md#signature-hash
[tx]: https://github.com/ethereum/EIPs/blob/e20631d9bdb1971a07c4670519237f5477c8d6cf/EIPS/eip-8141.md#transaction-hash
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
  unfold FrameTransaction.itemWith at h
  simp only [Item.list.injEq, List.cons.injEq] at h
  exact h.2.2.2.2.1

/-- Two transactions with the same frames and one item, under one map of frames, are equal. -/
theorem FrameTransaction.eq_of_itemWith {g : Frame → Item} {tx1 tx2 : FrameTransaction}
    (h : tx1.itemWith g = tx2.itemWith g) (hf : tx1.frames = tx2.frames) : tx1 = tx2 := by
  have hi : tx1.toItem = tx2.toItem := by
    unfold FrameTransaction.itemWith at h
    simp only [Item.list.injEq, List.cons.injEq] at h
    obtain ⟨hc, hk, hn, hs, -, hfee, hb, -⟩ := h
    unfold FrameTransaction.toItem FrameTransaction.itemWith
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

/-- The elided item of a frame is its item, with some data item. -/
theorem elidedFrameItem_eq_itemWith (f : Frame) : ∃ x, elidedFrameItem f = f.itemWith x := by
  unfold elidedFrameItem
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- Two frames with one elided item have one mode. -/
theorem mode_eq_of_elidedFrameItem {f1 f2 : Frame} (h : elidedFrameItem f1 = elidedFrameItem f2) :
    f1.mode = f2.mode := by
  obtain ⟨x1, hx1⟩ := elidedFrameItem_eq_itemWith f1
  obtain ⟨x2, hx2⟩ := elidedFrameItem_eq_itemWith f2
  rw [hx1, hx2] at h
  exact Frame.mode_eq_of_itemWith h

/-- Two proof frames with one elided item have one claim, and proofs of one length. -/
theorem claim_eq_of_elidedFrameItem {f1 f2 : Frame} (h : elidedFrameItem f1 = elidedFrameItem f2)
    (hproof : f1.mode = .proof) :
    f1.claim = f2.claim ∧ f1.proof.size = f2.proof.size := by
  have hproof2 : f2.mode = .proof := mode_eq_of_elidedFrameItem h ▸ hproof
  unfold elidedFrameItem at h
  rw [ite_eq_left hproof, ite_eq_left hproof2] at h
  -- The elided data item is the claim, then the length of the proof.
  have hx := Item.list.inj (Frame.dataItem_eq_of_itemWith h)
  simp only [List.cons.injEq] at hx
  exact ⟨Codec.toItem_injective hx.1, scalar_injective _ _ hx.2.1⟩

/-- Two frames with one elided item are equal, if their proofs agree when they are proof frames. -/
theorem eq_of_elidedFrameItem {f1 f2 : Frame} (h : elidedFrameItem f1 = elidedFrameItem f2)
    (hp : f1.mode = .proof → f1.proof = f2.proof) : f1 = f2 := by
  have hm := mode_eq_of_elidedFrameItem h
  by_cases hproof : f1.mode = .proof
  · have hproof2 : f2.mode = .proof := hm ▸ hproof
    have hc := (claim_eq_of_elidedFrameItem h hproof).1
    unfold elidedFrameItem at h
    rw [ite_eq_left hproof, ite_eq_left hproof2] at h
    apply Frame.eq_of_itemWith h
    rw [← f1.claim_append_proof, ← f2.claim_append_proof, hc, hp hproof]
  · have hproof2 : ¬f2.mode = .proof := hm ▸ hproof
    unfold elidedFrameItem at h
    rw [ite_eq_right hproof, ite_eq_right hproof2] at h
    have := Frame.ofItem_toItem f1
    rw [h, Frame.ofItem_toItem] at this
    exact (Except.ok.inj this).symm

/-- Two lists of frames with the same elided items and proof digests are equal, or collide.

A collision is two proof frames at one position, with distinct proofs and one digest. -/
theorem frames_eq_or_proof_collision : ∀ {fs1 fs2 : List Frame},
    fs1.map elidedFrameItem = fs2.map elidedFrameItem →
    (fs1.filter (·.mode = .proof)).map (fun f => keccak256 f.proof) =
      (fs2.filter (·.mode = .proof)).map (fun f => keccak256 f.proof) →
    fs1 = fs2 ∨
    ∃ (i : Nat) (f1 f2 : Frame), fs1[i]? = some f1 ∧ fs2[i]? = some f2 ∧
      f1.mode = .proof ∧ f2.mode = .proof ∧
      f1.proof ≠ f2.proof ∧ keccak256 f1.proof = keccak256 f2.proof
  | [], [], _, _ => .inl rfl
  | [], _ :: _, he, _ => by simp at he
  | _ :: _, [], he, _ => by simp at he
  | f1 :: r1, f2 :: r2, he, hd => by
    simp only [List.map_cons, List.cons.injEq] at he
    obtain ⟨he1, her⟩ := he
    -- The two first frames have one mode, so both lists of digests take or skip them together.
    have hm := mode_eq_of_elidedFrameItem he1
    by_cases hp : f1.mode = .proof
    · have hp2 : f2.mode = .proof := hm ▸ hp
      simp only [List.filter_cons, hp, hp2, decide_true, ite_true, List.map_cons,
        List.cons.injEq] at hd
      obtain ⟨hk, hdr⟩ := hd
      by_cases hpe : f1.proof = f2.proof
      · have hf : f1 = f2 := eq_of_elidedFrameItem he1 fun _ => hpe
        rcases frames_eq_or_proof_collision her hdr with hr | ⟨i, g1, g2, hg1, hg2, rest⟩
        · exact .inl (by rw [hf, hr])
        · exact .inr ⟨i + 1, g1, g2, by simpa using hg1, by simpa using hg2, rest⟩
      -- Distinct proofs with one digest: a collision at position 0.
      · exact .inr ⟨0, f1, f2, rfl, rfl, hp, hp2, hpe, hk⟩
    · have hp2 : ¬f2.mode = .proof := hm ▸ hp
      simp only [List.filter_cons, hp, hp2, decide_false, Bool.false_eq_true, ite_false] at hd
      have hf : f1 = f2 := eq_of_elidedFrameItem he1 fun h => absurd h hp
      rcases frames_eq_or_proof_collision her hd with hr | ⟨i, g1, g2, hg1, hg2, rest⟩
      · exact .inl (by rw [hf, hr])
      · exact .inr ⟨i + 1, g1, g2, by simpa using hg1, by simpa using hg2, rest⟩

/-! ## The hashes -/

/-- A signature hash is the hash of the typed encoding of the elided transaction. -/
theorem exists_encode_of_frameSignatureHash {tx : FrameTransaction} {s : Hash32}
    (h : frameSignatureHash tx = .ok s) :
    ∃ p, encode (tx.itemWith elidedFrameItem) = .ok p ∧
      frameSigningHash (typedBytes .frame p) = s := by
  unfold frameSignatureHash at h
  obtain ⟨h40, h40ok, hs⟩ := map_ok_iff.mp h
  unfold frameSignatureHash40 at h40ok
  obtain ⟨p, hp, h40eq⟩ := bind_ok_iff.mp h40ok
  refine ⟨p, hp, ?_⟩
  rw [← hs, ← Except.ok.inj h40eq]
  rfl

/-- A transaction hash is the hash of the typed encoding of the signature and witness hashes. -/
theorem exists_encode_of_frameTransactionHash {tx : FrameTransaction} {d : Hash32}
    (h : frameTransactionHash tx = .ok d) :
    ∃ s, frameSignatureHash tx = .ok s ∧
      ∃ p, encode (.list [Codec.toItem s, Codec.toItem (frameWitnessHash tx)]) = .ok p ∧
        keccak256 (typedBytes .frame p) = d := by
  unfold frameTransactionHash at h
  obtain ⟨s, hs, h⟩ := bind_ok_iff.mp h
  obtain ⟨p, hp, hd⟩ := bind_ok_iff.mp h
  exact ⟨s, hs, p, hp, Except.ok.inj hd⟩

/-- Two frame transactions with one signature hash have one elided item, or the hash collides.

The elided item keeps every field and every frame, with each proof replaced by its length. -/
theorem frameSignatureHash_binding {tx1 tx2 : FrameTransaction} {s : Hash32}
    -- The signature hash of `tx1` is `s`.
    (hash1 : frameSignatureHash tx1 = .ok s)
    -- The signature hash of `tx2` is also `s`.
    (hash2 : frameSignatureHash tx2 = .ok s) :
    -- The two elided items are equal.
    tx1.itemWith elidedFrameItem = tx2.itemWith elidedFrameItem ∨
      -- Or they encode to some bytes `p1` and `p2`.
      ∃ p1 p2 : ByteArray,
        encode (tx1.itemWith elidedFrameItem) = .ok p1 ∧
        encode (tx2.itemWith elidedFrameItem) = .ok p2 ∧
        -- The typed bytes of those encodings collide under the signing hash.
        IsCollision frameSigningHash
          (typedBytes .frame p1, typedBytes .frame p2) := by
  obtain ⟨p1, hp1, hs1⟩ := exists_encode_of_frameSignatureHash hash1
  obtain ⟨p2, hp2, hs2⟩ := exists_encode_of_frameSignatureHash hash2
  -- Equal inputs to the hash, or a collision.
  by_cases hsig : typedBytes .frame p1 = typedBytes .frame p2
  case neg => exact .inr ⟨p1, p2, hp1, hp2, hsig, hs1.trans hs2.symm⟩
  have hpp := typedBytes_injective _ hsig
  subst hpp
  -- RLP is injective, so the elided items agree.
  exact .inl (encode_injective _ _ _ hp1 hp2)

/-- Two frame transactions with one 40-byte signature hash have one elided item, or it collides.

A zero message of 40 bytes signs this hash, so it rests on all 40 bytes, not on the prefix. -/
theorem frameSignatureHash40_binding {tx1 tx2 : FrameTransaction} {s : Vector UInt8 40}
    (hash1 : frameSignatureHash40 tx1 = .ok s) (hash2 : frameSignatureHash40 tx2 = .ok s) :
    tx1.itemWith elidedFrameItem = tx2.itemWith elidedFrameItem ∨
      ∃ p1 p2 : ByteArray,
        encode (tx1.itemWith elidedFrameItem) = .ok p1 ∧
        encode (tx2.itemWith elidedFrameItem) = .ok p2 ∧
        -- Two distinct inputs with one 40-byte SHAKE256 output.
        typedBytes .frame p1 ≠ typedBytes .frame p2 ∧
        frameSigningHash40 (typedBytes .frame p1) =
          frameSigningHash40 (typedBytes .frame p2) := by
  unfold frameSignatureHash40 at hash1 hash2
  obtain ⟨p1, hp1, hs1⟩ := bind_ok_iff.mp hash1
  obtain ⟨p2, hp2, hs2⟩ := bind_ok_iff.mp hash2
  -- Equal inputs to the hash, or a collision.
  by_cases hsig : typedBytes .frame p1 = typedBytes .frame p2
  case neg =>
    exact .inr ⟨p1, p2, hp1, hp2, hsig, (Except.ok.inj hs1).trans (Except.ok.inj hs2).symm⟩
  have hpp := typedBytes_injective _ hsig
  subst hpp
  -- RLP is injective, so the elided items agree.
  exact .inl (encode_injective _ _ _ hp1 hp2)

/-! ## The collisions -/

/-- The collisions of a hash inside the hash of a frame transaction, between `tx1` and `tx2`.

Each is on two distinct inputs of one call, the first from `tx1` and the second from `tx2`.

The calls are the outer call, the signature hash, the witness hash and the digest of each proof. -/
def FrameHashCollision (tx1 tx2 : FrameTransaction) : Prop :=
  -- EIP-8141, Transaction Hash: the outer call, on the type byte and the list of both hashes.
  (∃ (s1 s2 : Hash32) (p1 p2 : ByteArray),
    frameSignatureHash tx1 = .ok s1 ∧ frameSignatureHash tx2 = .ok s2 ∧
    encode (.list [Codec.toItem s1, Codec.toItem (frameWitnessHash tx1)]) = .ok p1 ∧
    encode (.list [Codec.toItem s2, Codec.toItem (frameWitnessHash tx2)]) = .ok p2 ∧
    IsCollision keccak256 (typedBytes .frame p1, typedBytes .frame p2)) ∨
  -- EIP-8141, Signature Hash: SHAKE256 on the type byte and the transaction, its proofs elided.
  (∃ p1 p2 : ByteArray,
    encode (tx1.itemWith elidedFrameItem) = .ok p1 ∧
    encode (tx2.itemWith elidedFrameItem) = .ok p2 ∧
    IsCollision frameSigningHash (typedBytes .frame p1, typedBytes .frame p2)) ∨
  -- EIP-8141, Transaction Hash: the witness hash, on the digests of the proofs, joined in order.
  IsCollision keccak256
    (((tx1.frames.filter (·.mode = .proof)).map fun f => keccak256 f.proof).foldl
        (fun acc d => acc ++ ⟨d.toArray⟩) .empty,
    ((tx2.frames.filter (·.mode = .proof)).map fun f => keccak256 f.proof).foldl
        (fun acc d => acc ++ ⟨d.toArray⟩) .empty) ∨
  -- EIP-8141, Transaction Hash: the digest of one proof, from the proof frames at one position.
  (∃ (i : Nat) (f1 f2 : Frame), tx1.frames[i]? = some f1 ∧ tx2.frames[i]? = some f2 ∧
    f1.mode = .proof ∧ f2.mode = .proof ∧
    IsCollision keccak256 (f1.proof, f2.proof))

/-- No transaction collides with itself, since each call gets one input from it. -/
theorem not_frameHashCollision_self (tx : FrameTransaction) : ¬FrameHashCollision tx tx := by
  rintro (⟨s1, s2, p1, p2, hs1, hs2, hp1, hp2, hne, -⟩ | ⟨p1, p2, hp1, hp2, hne, -⟩ |
    ⟨hne, -⟩ | ⟨i, f1, f2, hf1, hf2, -, -, hne, -⟩)
  · rw [hs1] at hs2
    cases hs2
    rw [hp1] at hp2
    cases hp2
    exact hne rfl
  · rw [hp1] at hp2
    cases hp2
    exact hne rfl
  · exact hne rfl
  · rw [hf1] at hf2
    cases hf2
    exact hne rfl

/-! ## The binding -/

/-- Two frame transactions with one hash are equal, or a hash collides inside the hash.

No rule of validity is needed. -/
theorem frameTransactionHash_binding {tx1 tx2 : FrameTransaction} {d : Hash32}
    (hash1 : frameTransactionHash tx1 = .ok d) (hash2 : frameTransactionHash tx2 = .ok d) :
    tx1 = tx2 ∨ FrameHashCollision tx1 tx2 := by
  unfold FrameHashCollision
  obtain ⟨s1, hs1, p1, hp1, hd1⟩ := exists_encode_of_frameTransactionHash hash1
  obtain ⟨s2, hs2, p2, hp2, hd2⟩ := exists_encode_of_frameTransactionHash hash2
  -- The outer call: equal inputs, or a collision.
  by_cases ho : typedBytes .frame p1 = typedBytes .frame p2
  case neg => exact .inr (.inl ⟨s1, s2, p1, p2, hs1, hs2, hp1, hp2, ho, hd1.trans hd2.symm⟩)
  have hpq := typedBytes_injective _ ho
  subst hpq
  -- RLP is injective, so both hashes agree.
  have hitem := encode_injective _ _ _ hp1 hp2
  simp only [Item.list.injEq, List.cons.injEq] at hitem
  have hs : s1 = s2 := Codec.toItem_injective hitem.1
  have hw : frameWitnessHash tx1 = frameWitnessHash tx2 := Codec.toItem_injective hitem.2.1
  subst hs
  -- The signature hash: equal elided transactions, or a collision.
  rcases frameSignatureHash_binding hs1 hs2 with helided | collision
  case inr => exact .inr (.inr (.inl collision))
  -- The witness hash: equal joined digests, or a collision.
  unfold frameWitnessHash at hw
  by_cases hj : ((tx1.frames.filter (·.mode = .proof)).map fun f => keccak256 f.proof).foldl
          (fun (acc : ByteArray) d => acc ++ ⟨d.toArray⟩) .empty =
      ((tx2.frames.filter (·.mode = .proof)).map fun f => keccak256 f.proof).foldl
          (fun (acc : ByteArray) d => acc ++ ⟨d.toArray⟩) .empty
  case neg => exact .inr (.inr (.inr (.inl ⟨hj, hw⟩)))
  -- Each digest is 32 bytes, so the joined digests give the list of digests back.
  have hdigests := eq_of_foldl_append_chunks_eq (by decide) hj
  -- The frames: equal, or a collision on one proof.
  rcases frames_eq_or_proof_collision
      (FrameTransaction.frameItems_eq_of_itemWith helided) hdigests with hf | collision
  · exact .inl (FrameTransaction.eq_of_itemWith helided hf)
  · exact .inr (.inr (.inr (.inr collision)))

/-! ## Against the other kinds of transaction -/

/-- A frame transaction and one of another kind with one hash give a collision of Keccak-256.

The two inputs are the outer input of the frame hash and the bytes of the other transaction. -/
theorem transactionHash_frame_collision {tx : FrameTransaction} {other : Transaction}
    {d : Hash32} (hash1 : transactionHash (.frame tx) = .ok d)
    (hash2 : transactionHash other = .ok d) (notFrame : ∀ frame, other ≠ .frame frame) :
    ∃ (s : Hash32) (p bytes : ByteArray), frameSignatureHash tx = .ok s ∧
      encode (.list [Codec.toItem s, Codec.toItem (frameWitnessHash tx)]) = .ok p ∧
      encodeTransaction other = .ok bytes ∧
      IsCollision keccak256 (typedBytes .frame p, bytes) := by
  obtain ⟨s, hs, p, hp, hd⟩ := exists_encode_of_frameTransactionHash hash1
  -- A transaction of another kind hashes its bytes.
  have hother : transactionHash other = keccak256 <$> encodeTransaction other := by
    cases other with
    | frame frame => exact absurd rfl (notFrame frame)
    | _ => rfl
  rw [hother] at hash2
  obtain ⟨bytes, hbytes, hd2⟩ := map_ok_iff.mp hash2
  refine ⟨s, p, bytes, hs, hp, hbytes, fun same => ?_, hd.trans hd2.symm⟩
  -- The frame input starts with 6, and the bytes with at least `0xc0` or with a type below 6.
  obtain ⟨_, hlegacy, htyped⟩ := encodeTransaction_head hbytes
  dsimp only at same
  simp only [← same, typedBytes_getElem_zero] at hlegacy htyped
  cases other with
  | frame frame => exact notFrame frame rfl
  | legacy => exact absurd (hlegacy.mp rfl) (by decide)
  | accessList | feeMarket | blob | setCode =>
    simp [Transaction.type, TxType.toByte, FrameTransactions.FRAME_TX_TYPE] at htyped

end EthLib.Execution.Transactions
