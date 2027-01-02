module

public import EthLib.Cryptography.Hash.Collision
public import EthLib.Execution.Network.Transactions
public import EthLib.Execution.Transactions.Network
public import EthLib.Serialization.Proofs.Rlp.Codec
public import EthLib.Serialization.Proofs.Rlp.Encodings
import EthLib.Base.Proofs.CodeInjective
import EthLib.Execution.Proofs.Transactions.Envelope
import EthLib.Execution.Proofs.Transactions.Network

/-!
# Proofs: the transaction exchange

An announcement reads back from its RLP item on the versions that use its form.

An answer passes the check exactly when its transactions hash to requested hashes, in order.

A transaction in its network form hashes the encoding of its body, cut from its own bytes.

The wire hash of a frame transaction that the envelope decodes is its payload hash.

That holds for the form of a block and for the network form.

Two frame transactions with one payload hash are equal, unless Keccak-256 collides on their bytes.

From Hegotá, bytes of type 6 that the frame decoder of the envelope rejects hash as bytes.

Bytes of type 6 that the envelope rejects do not go whole.
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Serialization.Rlp

namespace Announcement

/-- The announcement of eth/68 reads back on eth/68 to eth/71. -/
theorem ofItem_eth68 {version : EthVersion} (hv : version < .eth72) (t : ByteArray)
    (s : List Nat) (h : List Hash32) : ofItem version (eth68 t s h).toItem = .ok (eth68 t s h) := by
  simp [ofItem, toItem, hv, Item.fields, Item.toItems, Item.field_toItem, bind, Except.bind,
    pure, Except.pure]

/-- The announcement of eth/72 reads back on eth/72. -/
theorem ofItem_eth72 (t : ByteArray) (s : List Nat) (h : List Hash32)
    (c : Vector UInt8 16) :
    ofItem .eth72 (eth72 t s h c).toItem = .ok (eth72 t s h c) := by
  have : ¬ EthVersion.eth72 < .eth72 := by decide
  simp [ofItem, toItem, this, Item.fields, Item.toItems, Item.field_toItem, bind, Except.bind,
    pure, Except.pure]

/-- eth/68 to eth/71 reject the announcement of eth/72, which has four fields. -/
theorem ofItem_eth68_of_eth72 {version : EthVersion} (hv : version < .eth72) (t : ByteArray)
    (s : List Nat) (h : List Hash32) (c : Vector UInt8 16) :
    ofItem version (eth72 t s h c).toItem = .error (.wrongFieldCount 3 4) := by
  simp [ofItem, toItem, hv, Item.fields, Item.toItems, bind, Except.bind]

/-- An announcement reads exactly from its own RLP item, on a version that uses its form.

eth/68 to eth/71 read only the three fields of the older form, and eth/72 only the four of its own.

This reader does not check the lengths of the lists.

The decoder of messages does. -/
theorem ofItem_eq_ok_iff {version : EthVersion} {item : Item} {a : Announcement} :
    ofItem version item = .ok a ↔
      item = a.toItem ∧ match a with
        | .eth68 .. => version < .eth72
        | .eth72 .. => version = .eth72 := by
  constructor
  · intro h
    unfold ofItem at h
    split at h
    · rename_i hv
      obtain ⟨items, rfl, hlen, hrest⟩ := Item.fields_bind_eq_ok.mp h
      rcases items with _ | ⟨t, _ | ⟨s, _ | ⟨h, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hlen
      obtain ⟨x₁, rfl, h₁⟩ := Item.field_bind_eq_ok.mp hrest
      obtain ⟨x₂, rfl, h₂⟩ := Item.field_bind_eq_ok.mp h₁
      obtain ⟨x₃, rfl, h₃⟩ := Item.field_bind_eq_ok.mp h₂
      cases h₃
      exact ⟨rfl, hv⟩
    · rename_i hv
      obtain ⟨items, rfl, hlen, hrest⟩ := Item.fields_bind_eq_ok.mp h
      rcases items with _ | ⟨t, _ | ⟨s, _ | ⟨h, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp at hlen
      obtain ⟨x₁, rfl, h₁⟩ := Item.field_bind_eq_ok.mp hrest
      obtain ⟨x₂, rfl, h₂⟩ := Item.field_bind_eq_ok.mp h₁
      obtain ⟨x₃, rfl, h₃⟩ := Item.field_bind_eq_ok.mp h₂
      obtain ⟨x₄, rfl, h₄⟩ := Item.field_bind_eq_ok.mp h₃
      cases h₄
      refine ⟨rfl, ?_⟩
      cases version <;> first | rfl | exact absurd (by decide) hv
  · rintro ⟨rfl, hv⟩
    cases a with
    | eth68 t s h => exact ofItem_eth68 hv t s h
    | eth72 t s h c =>
      subst hv
      exact ofItem_eth72 t s h c

end Announcement

/-- Take an answer that passes the check.

The hashes of its transactions are requested hashes, in the order of the request. -/
theorem sublist_of_checkPooled {fork : Fork} {requested : List Hash32} {txs : List Encoded}
    (h : checkPooled fork requested txs = .ok ()) :
    (txs.map (wireHash fork)).Sublist requested := by
  unfold checkPooled checkPooledHashes at h
  by_cases hs : (txs.map (wireHash fork)).isSublist requested
  · exact List.isSublist_iff_sublist.mp hs
  · simp [hs, throw, throwThe, MonadExceptOf.throw] at h

/-- An answer passes the check of a request exactly when its transactions hash to requested hashes.

The hashes form a sublist of the requested hashes, in order.

The conditions do not ask for every requested hash, since a peer may leave some out.

They read only the hash of each transaction, not whether it is valid. -/
theorem checkPooled_eq_ok_iff {fork : Fork} {requested : List Hash32} {txs : List Encoded} :
    checkPooled fork requested txs = .ok () ↔ (txs.map (wireHash fork)).Sublist requested := by
  refine ⟨sublist_of_checkPooled, fun hs => ?_⟩
  simp [checkPooled, checkPooledHashes, List.isSublist_iff_sublist.mpr hs, pure, Except.pure]

/-- A blob transaction in its network form hashes the encoding of its body, after its type 3.

The body is the first item of the list that follows the type.

Its bytes are cut from the transaction, and they are the encoding of the body. -/
theorem wireHash_networkForm {fork : Fork} {b bytes body : ByteArray} {rest : List UInt8}
    {fields others : List Item} (hb : b.data.toList = BLOB_TX_TYPE :: rest)
    (hd : Serialization.Rlp.decode ⟨rest.toArray⟩ = .ok (.list (.list fields :: others)))
    (he : encode (.list fields) = .ok body) :
    wireHash fork { item := .bytes b, bytes } =
      Cryptography.Hash.Keccak.keccak256 (⟨#[BLOB_TX_TYPE]⟩ ++ body) := by
  -- The network form is the encoding of what it decodes to.
  have hForm := Serialization.Rlp.encode_decode _ _ hd
  -- Its first encoding is the encoding of the body, which is one byte string.
  obtain ⟨encodings, hList, hAll⟩ := listEncodings_of_encode hForm
  cases hAll with
  | cons hHead _ =>
    rw [he, Except.ok.injEq] at hHead
    subst hHead
    -- The payload is a list whose first item is a list.
    have hs : startsWithList (⟨rest.toArray⟩ : ByteArray) = true := by
      unfold startsWithList
      rw [hd]
    simp only [wireHash, hb, networkBody]
    -- The first byte is the blob type, so the network form is hashed.
    simp only [hs, ↓reduceIte, hList, show BLOB_TX_TYPE ≠ FRAME_TX_TYPE by decide, and_false]
    rfl

/-- From Hegotá, a frame transaction uses its payload hash in either wire form.

Its payload, or the body of its network form, decodes to the transaction. -/
theorem wireHash_frame {fork : Fork} {b bytes payload : ByteArray} {rest : List UInt8}
    {tx : FrameTransactions.FrameTransaction} (hFork : .hegota ≤ fork)
    (hb : b.data.toList = FRAME_TX_TYPE :: rest)
    (hp : (networkBody ⟨rest.toArray⟩).getD ⟨rest.toArray⟩ = payload)
    (hd : FrameTransactions.FrameTransaction.decode payload = .ok tx) :
    wireHash fork ⟨.bytes b, bytes⟩ =
      Cryptography.Hash.Keccak.keccak256 (Transactions.typedBytes .frame payload) := by
  simp only [wireHash, hb, hFork, true_and, ↓reduceIte]
  rw [hp, hd]

/-- From Hegotá, bytes of type 6 whose payload holds no frame transaction hash as bytes.

The payload is the bytes after the type, or the body of their network form.

The frame decoder of the envelope rejects it. -/
theorem wireHash_frame_of_error {fork : Fork} {b bytes : ByteArray} {rest : List UInt8}
    {e : FrameTransactions.FrameDecodeError} (hFork : .hegota ≤ fork)
    (hb : b.data.toList = FRAME_TX_TYPE :: rest)
    (hd : FrameTransactions.FrameTransaction.decode
      ((networkBody ⟨rest.toArray⟩).getD ⟨rest.toArray⟩) = .error e) :
    wireHash fork ⟨.bytes b, bytes⟩ = Cryptography.Hash.Keccak.keccak256 b := by
  simp only [wireHash, hb, hFork, true_and, ↓reduceIte]
  rw [hd]

/-- Before Hegotá, bytes of type 6 hash as bytes, since no transaction has that type. -/
theorem wireHash_of_lt_hegota {fork : Fork} {b bytes : ByteArray} {rest : List UInt8}
    (hFork : fork < .hegota) (hb : b.data.toList = FRAME_TX_TYPE :: rest) :
    wireHash fork ⟨.bytes b, bytes⟩ = Cryptography.Hash.Keccak.keccak256 b := by
  have hn : ¬Fork.hegota ≤ fork := Nat.not_le_of_lt hFork
  simp only [wireHash, hb, hn, false_and, ↓reduceIte,
    show FRAME_TX_TYPE ≠ BLOB_TX_TYPE by decide]
  rfl

/-- The payload of a frame transaction starts with its chain ID, so it is no network form. -/
private theorem networkBody_of_encode {tx : FrameTransactions.FrameTransaction}
    {payload : ByteArray} (h : tx.encode = .ok payload) : networkBody payload = none := by
  unfold FrameTransactions.FrameTransaction.encode at h
  simp only [networkBody, startsWithList, Serialization.Rlp.decode_encode _ _ h,
    FrameTransactions.FrameTransaction.toItem, FrameTransactions.FrameTransaction.itemWith,
    FrameTransactions.FrameTransaction.itemWithFrames, Codec.toItem]
  rfl

/-- The wire hash of a frame transaction is Keccak-256 of its typed bytes, proofs included. -/
theorem wireHash_of_decodeTransaction_frame {fork : Fork} {b bytes : ByteArray}
    {tx : FrameTransactions.FrameTransaction}
    (hd : Transactions.decodeTransaction fork b = .ok (.frame tx)) :
    wireHash fork ⟨.bytes b, bytes⟩ = Cryptography.Hash.Keccak.keccak256 b := by
  obtain ⟨he, hle⟩ := (Transactions.decodeTransaction_eq_ok_iff fork b _).mp hd
  simp only [Transactions.encodeTransaction, map_ok_iff] at he
  obtain ⟨payload, hp, rfl⟩ := he
  have hegota : Fork.hegota ≤ fork := by
    simpa [Transactions.Transaction.typeAddedAt, Transactions.Transaction.type,
      Transactions.TxType.since, FrameTransactions.FRAME_TX_TYPE] using hle
  have hdec : FrameTransactions.FrameTransaction.decode payload = .ok tx :=
    FrameTransactions.FrameTransaction.decode_encode hp
  refine wireHash_frame hegota (rest := payload.data.toList) ?_ ?_ hdec
  · simp [Transactions.typedBytes, Transactions.TxType.toByte, FRAME_TX_TYPE,
      ByteArray.data_append]
  · simp [networkBody_of_encode hp]

/-- An RLP list whose first item is a list is a network form, and its body is that first item. -/
private theorem networkBody_of_encode_list {payload body : ByteArray} {fields others : List Item}
    (hp : encode (.list (.list fields :: others)) = .ok payload)
    (hb : encode (.list fields) = .ok body) : networkBody payload = some body := by
  obtain ⟨encodings, hList, hAll⟩ := listEncodings_of_encode hp
  cases hAll with
  | cons hHead _ =>
    rw [hb, Except.ok.injEq] at hHead
    subst hHead
    have hs : startsWithList payload = true := by
      unfold startsWithList
      rw [Serialization.Rlp.decode_encode _ _ hp]
    simp only [networkBody, hs, ↓reduceIte, hList]

/-- The wire hash of a frame transaction with blobs excludes the wrapper and the blobs. -/
theorem wireHash_of_decodeNetwork_frame {fork : Fork} {b bytes : ByteArray}
    {w : Transactions.NetworkBlobTransaction} {tx : FrameTransactions.FrameTransaction}
    (hd : Transactions.decodeNetwork fork b = .ok w) (hw : w.tx = .frame tx) :
    ∃ body, tx.encode = .ok body ∧ wireHash fork ⟨.bytes b, bytes⟩ =
      Cryptography.Hash.Keccak.keccak256 (Transactions.typedBytes .frame body) := by
  obtain ⟨he, hle⟩ := (Transactions.decodeNetwork_eq_ok_iff fork b w).mp hd
  rw [hw] at hle
  have hegota : Fork.hegota ≤ fork := by
    simpa [Transactions.BlobCarrier.toTransaction, Transactions.Transaction.typeAddedAt,
      Transactions.Transaction.type, Transactions.TxType.since,
      FrameTransactions.FRAME_TX_TYPE] using hle
  simp only [Transactions.encodeNetwork, map_ok_iff] at he
  obtain ⟨payload, hp, rfl⟩ := he
  -- The wrapper is a list whose first item is the item of the transaction, itself a list.
  obtain ⟨others, hItem⟩ : ∃ others, w.toItem fork = .list (tx.toItem :: others) := by
    unfold Transactions.NetworkBlobTransaction.toItem
    rw [hw]
    split <;> exact ⟨_, rfl⟩
  obtain ⟨fields, hFields⟩ : ∃ fields, tx.toItem = .list fields := ⟨_, rfl⟩
  rw [hItem, hFields] at hp
  obtain ⟨encodings, -, hAll⟩ := listEncodings_of_encode hp
  obtain ⟨body, hBody⟩ : ∃ body, encode (.list fields) = .ok body := by
    cases hAll with
    | cons hHead _ => exact ⟨_, hHead⟩
  have hEnc : tx.encode = .ok body := by
    unfold FrameTransactions.FrameTransaction.encode
    rw [hFields]
    exact hBody
  have hdec : FrameTransactions.FrameTransaction.decode body = .ok tx :=
    FrameTransactions.FrameTransaction.decode_encode hEnc
  refine ⟨body, hEnc, ?_⟩
  refine wireHash_frame hegota (rest := payload.data.toList) ?_ ?_ hdec
  · simp [hw, Transactions.BlobCarrier.type, FRAME_TX_TYPE, ByteArray.data_append]
  · simp [networkBody_of_encode_list hp hBody]

/-- Two frame transactions with one payload hash are equal, or their typed bytes collide. -/
theorem framePayloadHash_binding {fork : Fork} {b1 b2 r1 r2 : ByteArray}
    {tx1 tx2 : FrameTransactions.FrameTransaction}
    (hd1 : Transactions.decodeTransaction fork b1 = .ok (.frame tx1))
    (hd2 : Transactions.decodeTransaction fork b2 = .ok (.frame tx2))
    (hash : wireHash fork { item := .bytes b1, bytes := r1 } =
      wireHash fork { item := .bytes b2, bytes := r2 }) :
    tx1 = tx2 ∨ Cryptography.Hash.IsCollision Cryptography.Hash.Keccak.keccak256 (b1, b2) := by
  rw [wireHash_of_decodeTransaction_frame hd1, wireHash_of_decodeTransaction_frame hd2] at hash
  by_cases h : b1 = b2
  · subst h
    rw [hd1] at hd2
    exact .inl (Transactions.Transaction.frame.inj (Except.ok.inj hd2))
  · exact .inr ⟨h, hash⟩

/-- From Hegotá, bytes of type 6 whose payload holds no frame transaction stay back.

A node does not send them whole in a Transactions message. -/
theorem mayBroadcastWire_frame_of_error {fork : Fork} {b raw : ByteArray}
    {e : FrameTransactions.FrameDecodeError} (hFork : .hegota ≤ fork)
    (h0 : b.data[0]? = some FRAME_TX_TYPE)
    (hd : FrameTransactions.FrameTransaction.decode (b.extract 1 b.size) = .error e) :
    mayBroadcastWire fork ⟨.bytes b, raw⟩ = false := by
  simp only [mayBroadcastWire, h0, hFork, true_and, ↓reduceIte, mayBroadcastFrame, hd]

/-- From Hegotá, bytes of type 6 that the envelope rejects stay back.

A node does not send them whole in a Transactions message. -/
theorem mayBroadcastWire_of_decodeTransaction_error {fork : Fork} {b raw : ByteArray}
    {e : Transactions.TransactionError} (hFork : .hegota ≤ fork)
    (h0 : b.data[0]? = some FRAME_TX_TYPE)
    (hd : Transactions.decodeTransaction fork b = .error e) :
    mayBroadcastWire fork ⟨.bytes b, raw⟩ = false := by
  -- The first byte is 6, so the envelope decodes the rest as a frame payload.
  obtain ⟨hsize, hfirst⟩ := Array.getElem?_eq_some_iff.mp h0
  have hsize : 0 < b.size := hsize
  have hfirst : b[0] = FRAME_TX_TYPE := hfirst
  cases hf : FrameTransactions.FrameTransaction.decode (b.extract 1 b.size) with
  | error e' => exact mayBroadcastWire_frame_of_error hFork h0 hf
  | ok tx =>
    have hok : Transactions.decodeTransaction fork b = .ok (.frame tx) := by
      simp only [Transactions.decodeTransaction, hsize, ↓reduceDIte, hfirst]
      have hType : Transactions.TxType.ofByte? FRAME_TX_TYPE = some .frame :=
        Transactions.TxType.ofByte?_toByte .frame
      have hSince : Transactions.TxType.frame.since ≤ fork := hFork
      have hLow : ¬(0xc0 : UInt8) ≤ FRAME_TX_TYPE := by decide
      simp [hLow, hType, hSince, Transactions.decodePayload, hf, Functor.map, Except.map,
        Except.mapError]
    rw [hok] at hd
    cases hd

/-- Before Hegotá, bytes of type 6 may go whole, since no rule holds back that type. -/
theorem mayBroadcastWire_of_lt_hegota {fork : Fork} {b raw : ByteArray}
    (hFork : fork < .hegota) (h0 : b.data[0]? = some FRAME_TX_TYPE) :
    mayBroadcastWire fork ⟨.bytes b, raw⟩ = true := by
  have hn : ¬Fork.hegota ≤ fork := Nat.not_le_of_lt hFork
  simp only [mayBroadcastWire, h0, hn, false_and, ↓reduceIte]
  decide

/-- The empty answer passes the check of every request. -/
theorem checkPooled_nil (fork : Fork) (requested : List Hash32) :
    checkPooled fork requested [] = .ok () := by
  exact checkPooled_eq_ok_iff.mpr (List.nil_sublist _)

/-- Two errors with one code come from one constructor. -/
theorem PoolError.code_injective (e₁ e₂ : PoolError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective PoolError.code

end EthLib.Execution.Network
