module

public import EthLib.Execution.Proofs.Transactions.Envelope
public import EthLib.Execution.Proofs.Trie.Binding
public import EthLib.Serialization.Proofs.Rlp.RoundTrip
import EthLib.Base.Proofs.Bytes

/-!
# Proofs: the hash of a frame transaction binds the transaction

Two frame transactions with one hash are equal, or one call of Keccak-256 in the hash collides.

The witness hash binds the proofs that the signature hash elides, so no rule of validity is needed.

The sources are the [Signature Hash][sig] and [Transaction Hash][tx] sections of EIP-8141.

[sig]: https://github.com/ethereum/EIPs/blob/8f98797088b5383c6ed99727c44322bf453a813d/EIPS/eip-8141.md#signature-hash
[tx]: https://github.com/ethereum/EIPs/blob/8f98797088b5383c6ed99727c44322bf453a813d/EIPS/eip-8141.md#transaction-hash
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
open EthLib.Cryptography.Hash.Keccak

/-! ## Bytes -/

/-- The claim of the data of a frame, then its proof, is the data, at every length. -/
theorem claim_append_proof (data : ByteArray) :
    data.extract 0 PROOF_CLAIM_LENGTH ++ data.extract PROOF_CLAIM_LENGTH data.size = data := by
  simp [ByteArray.extract_zero_max_size]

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

/-- Two frames with one elided item are equal, if their proofs agree when they are proof frames. -/
theorem eq_of_elidedFrameItem {f1 f2 : Frame} (h : elidedFrameItem f1 = elidedFrameItem f2)
    (hp : f1.mode = .proof →
      f1.data.extract PROOF_CLAIM_LENGTH f1.data.size =
        f2.data.extract PROOF_CLAIM_LENGTH f2.data.size) : f1 = f2 := by
  have hm := mode_eq_of_elidedFrameItem h
  by_cases hproof : f1.mode = .proof
  · have hproof2 : f2.mode = .proof := hm ▸ hproof
    unfold elidedFrameItem at h
    rw [ite_eq_left hproof, ite_eq_left hproof2] at h
    apply Frame.eq_of_itemWith h
    -- The elided data item is the claim, then the length of the proof.
    have hx := Item.list.inj (Frame.dataItem_eq_of_itemWith h)
    simp only [List.cons.injEq] at hx
    have hc := Codec.toItem_injective hx.1
    rw [← claim_append_proof f1.data, ← claim_append_proof f2.data, hc, hp hproof]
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
    (fs1.filter (·.mode = .proof)).map
        (fun f => keccak256 (f.data.extract PROOF_CLAIM_LENGTH f.data.size)) =
      (fs2.filter (·.mode = .proof)).map
        (fun f => keccak256 (f.data.extract PROOF_CLAIM_LENGTH f.data.size)) →
    fs1 = fs2 ∨
    ∃ (i : Nat) (f1 f2 : Frame), fs1[i]? = some f1 ∧ fs2[i]? = some f2 ∧
      f1.mode = .proof ∧ f2.mode = .proof ∧
      f1.data.extract PROOF_CLAIM_LENGTH f1.data.size ≠
        f2.data.extract PROOF_CLAIM_LENGTH f2.data.size ∧
      keccak256 (f1.data.extract PROOF_CLAIM_LENGTH f1.data.size) =
        keccak256 (f2.data.extract PROOF_CLAIM_LENGTH f2.data.size)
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
      by_cases hpe : f1.data.extract PROOF_CLAIM_LENGTH f1.data.size =
          f2.data.extract PROOF_CLAIM_LENGTH f2.data.size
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
      keccak256 (typedBytes FRAME_TX_TYPE p) = s := by
  unfold frameSignatureHash at h
  obtain ⟨p, hp, hs⟩ := bind_ok_iff.mp h
  exact ⟨p, hp, Except.ok.inj hs⟩

/-- A transaction hash is the hash of the typed encoding of the signature and witness hashes. -/
theorem exists_encode_of_frameTransactionHash {tx : FrameTransaction} {d : Hash32}
    (h : frameTransactionHash tx = .ok d) :
    ∃ s, frameSignatureHash tx = .ok s ∧
      ∃ p, encode (.list [Codec.toItem s, Codec.toItem (frameWitnessHash tx)]) = .ok p ∧
        keccak256 (typedBytes FRAME_TX_TYPE p) = d := by
  unfold frameTransactionHash at h
  obtain ⟨s, hs, h⟩ := bind_ok_iff.mp h
  obtain ⟨p, hp, hd⟩ := bind_ok_iff.mp h
  exact ⟨s, hs, p, hp, Except.ok.inj hd⟩

/-! ## The collisions -/

/-- The collisions of Keccak-256 inside the hash of a frame transaction, between `tx1` and `tx2`.

Each is on two distinct inputs of one call, the first from `tx1` and the second from `tx2`.

The calls are the outer call, the signature hash, the witness hash and the digest of each proof. -/
def FrameHashCollision (tx1 tx2 : FrameTransaction) : Prop :=
  -- EIP-8141, Transaction Hash: the outer call, on the type byte and the list of both hashes.
  (∃ (s1 s2 : Hash32) (p1 p2 : ByteArray),
    frameSignatureHash tx1 = .ok s1 ∧ frameSignatureHash tx2 = .ok s2 ∧
    encode (.list [Codec.toItem s1, Codec.toItem (frameWitnessHash tx1)]) = .ok p1 ∧
    encode (.list [Codec.toItem s2, Codec.toItem (frameWitnessHash tx2)]) = .ok p2 ∧
    Trie.IsCollision keccak256 (typedBytes FRAME_TX_TYPE p1, typedBytes FRAME_TX_TYPE p2)) ∨
  -- EIP-8141, Signature Hash: the call on the type byte and the transaction, its proofs elided.
  (∃ p1 p2 : ByteArray,
    encode (tx1.itemWith elidedFrameItem) = .ok p1 ∧
    encode (tx2.itemWith elidedFrameItem) = .ok p2 ∧
    Trie.IsCollision keccak256 (typedBytes FRAME_TX_TYPE p1, typedBytes FRAME_TX_TYPE p2)) ∨
  -- EIP-8141, Transaction Hash: the witness hash, on the digests of the proofs, joined in order.
  Trie.IsCollision keccak256
    (((tx1.frames.filter (·.mode = .proof)).map fun f =>
      keccak256 (f.data.extract PROOF_CLAIM_LENGTH f.data.size)).foldl
        (fun acc d => acc ++ ⟨d.toArray⟩) .empty,
    ((tx2.frames.filter (·.mode = .proof)).map fun f =>
      keccak256 (f.data.extract PROOF_CLAIM_LENGTH f.data.size)).foldl
        (fun acc d => acc ++ ⟨d.toArray⟩) .empty) ∨
  -- EIP-8141, Transaction Hash: the digest of one proof, from the proof frames at one position.
  (∃ (i : Nat) (f1 f2 : Frame), tx1.frames[i]? = some f1 ∧ tx2.frames[i]? = some f2 ∧
    f1.mode = .proof ∧ f2.mode = .proof ∧
    Trie.IsCollision keccak256 (f1.data.extract PROOF_CLAIM_LENGTH f1.data.size,
      f2.data.extract PROOF_CLAIM_LENGTH f2.data.size))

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

/-- Two frame transactions with one hash are equal, or Keccak-256 collides inside the hash.

No rule of validity is needed. -/
theorem frameTransactionHash_binding {tx1 tx2 : FrameTransaction} {d : Hash32}
    (hash1 : frameTransactionHash tx1 = .ok d) (hash2 : frameTransactionHash tx2 = .ok d) :
    tx1 = tx2 ∨ FrameHashCollision tx1 tx2 := by
  unfold FrameHashCollision
  obtain ⟨s1, hs1, p1, hp1, hd1⟩ := exists_encode_of_frameTransactionHash hash1
  obtain ⟨s2, hs2, p2, hp2, hd2⟩ := exists_encode_of_frameTransactionHash hash2
  -- The outer call: equal inputs, or a collision.
  by_cases ho : typedBytes FRAME_TX_TYPE p1 = typedBytes FRAME_TX_TYPE p2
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
  obtain ⟨q1, hq1, hsq1⟩ := exists_encode_of_frameSignatureHash hs1
  obtain ⟨q2, hq2, hsq2⟩ := exists_encode_of_frameSignatureHash hs2
  by_cases hsig : typedBytes FRAME_TX_TYPE q1 = typedBytes FRAME_TX_TYPE q2
  case neg => exact .inr (.inr (.inl ⟨q1, q2, hq1, hq2, hsig, hsq1.trans hsq2.symm⟩))
  have hqq := typedBytes_injective _ hsig
  subst hqq
  have helided := encode_injective _ _ _ hq1 hq2
  -- The witness hash: equal joined digests, or a collision.
  unfold frameWitnessHash at hw
  by_cases hj : ((tx1.frames.filter (·.mode = .proof)).map fun f =>
        keccak256 (f.data.extract PROOF_CLAIM_LENGTH f.data.size)).foldl
          (fun (acc : ByteArray) d => acc ++ ⟨d.toArray⟩) .empty =
      ((tx2.frames.filter (·.mode = .proof)).map fun f =>
        keccak256 (f.data.extract PROOF_CLAIM_LENGTH f.data.size)).foldl
          (fun (acc : ByteArray) d => acc ++ ⟨d.toArray⟩) .empty
  case neg => exact .inr (.inr (.inr (.inl ⟨hj, hw⟩)))
  -- Each digest is 32 bytes, so the joined digests give the list of digests back.
  have hdigests := eq_of_foldl_append_chunks_eq (by decide) hj
  -- The frames: equal, or a collision on one proof.
  rcases frames_eq_or_proof_collision
      (FrameTransaction.frameItems_eq_of_itemWith helided) hdigests with hf | collision
  · exact .inl (FrameTransaction.eq_of_itemWith helided hf)
  · exact .inr (.inr (.inr (.inr collision)))

/-- Equal elided frame items give equal elided items at every zipped pair. -/
private theorem elided_eq_of_zip {l1 l2 : List Frame}
    (h : l1.map elidedFrameItem = l2.map elidedFrameItem) :
    ∀ p ∈ List.zip l1 l2, elidedFrameItem p.1 = elidedFrameItem p.2 := by
  induction l1 generalizing l2 with
  | nil =>
    intro p hp
    cases l2 with
    | nil => cases hp
    | cons _ _ => simp at h
  | cons f rest ih =>
    cases l2 with
    | nil => simp at h
    | cons g rest2 =>
      simp only [List.map_cons, List.cons.injEq] at h
      intro p hp
      cases hp with
      | head => exact h.1
      | tail _ hp => exact ih h.2 p hp

/-- Equal signature hashes bind elided fields, claims, and proof sizes up to a Keccak collision. -/
theorem frameSignatureHash_binding {tx1 tx2 : FrameTransaction} {s : Hash32}
    (h1 : frameSignatureHash tx1 = .ok s) (h2 : frameSignatureHash tx2 = .ok s) :
    ((tx1.chainId = tx2.chainId ∧ tx1.nonceKeys = tx2.nonceKeys ∧
      tx1.nonceSeq = tx2.nonceSeq ∧ tx1.sender = tx2.sender ∧
      tx1.frames.map elidedFrameItem = tx2.frames.map elidedFrameItem ∧
      tx1.fees = tx2.fees ∧ tx1.blobVersionedHashes = tx2.blobVersionedHashes) ∧
    (∀ p ∈ List.zip tx1.frames tx2.frames, p.1.mode = .proof →
      p.1.data.extract 0 PROOF_CLAIM_LENGTH = p.2.data.extract 0 PROOF_CLAIM_LENGTH ∧
      (p.1.data.extract PROOF_CLAIM_LENGTH p.1.data.size).size =
        (p.2.data.extract PROOF_CLAIM_LENGTH p.2.data.size).size)) ∨
    (∃ q1 q2 : ByteArray,
      encode (tx1.itemWith elidedFrameItem) = .ok q1 ∧
      encode (tx2.itemWith elidedFrameItem) = .ok q2 ∧
      Trie.IsCollision keccak256 (typedBytes FRAME_TX_TYPE q1, typedBytes FRAME_TX_TYPE q2)) := by
  obtain ⟨q1, hq1, hsq1⟩ := exists_encode_of_frameSignatureHash h1
  obtain ⟨q2, hq2, hsq2⟩ := exists_encode_of_frameSignatureHash h2
  by_cases hsig : typedBytes FRAME_TX_TYPE q1 = typedBytes FRAME_TX_TYPE q2
  case neg => exact .inr ⟨q1, q2, hq1, hq2, hsig, hsq1.trans hsq2.symm⟩
  have hqq := typedBytes_injective _ hsig
  subst hqq
  have helided := encode_injective _ _ _ hq1 hq2
  have hframes := FrameTransaction.frameItems_eq_of_itemWith helided
  -- Recover the non-frame transaction fields by equating both transactions on empty frames.
  have htx : { tx1 with frames := [] } = { tx2 with frames := [] } := by
    apply FrameTransaction.eq_of_itemWith (g := elidedFrameItem)
    · unfold FrameTransaction.itemWith at helided ⊢
      simp only [Item.list.injEq, List.cons.injEq] at helided
      obtain ⟨hc, hk, hn, hs, -, hfee, hb, -⟩ := helided
      rw [hc, hk, hn, hs, hfee, hb]
    · rfl
  obtain ⟨hcid, hnk, hns, hsd, -, hfe, hbv⟩ := FrameTransaction.mk.inj htx
  refine .inl ⟨⟨hcid, hnk, hns, hsd, hframes, hfe, hbv⟩, ?_⟩
  intro p hp hmode
  have hitem := elided_eq_of_zip hframes p hp
  have hmode2 : p.2.mode = .proof := (mode_eq_of_elidedFrameItem hitem).symm.trans hmode
  unfold elidedFrameItem at hitem
  rw [ite_eq_left hmode, ite_eq_left hmode2] at hitem
  have hx := Item.list.inj (Frame.dataItem_eq_of_itemWith hitem)
  simp only [List.cons.injEq] at hx
  exact ⟨Codec.toItem_injective hx.1, EthLib.Serialization.Rlp.scalar_injective _ _ hx.2.1⟩

end EthLib.Execution.Transactions
