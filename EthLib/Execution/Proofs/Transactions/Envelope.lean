module

public import EthLib.Base.Proofs.Fork
public import EthLib.Execution.Proofs.FrameTransactions.Codec
public import EthLib.Execution.Proofs.Transactions.Types
public import EthLib.Execution.Transactions.Envelope
public import EthLib.Serialization.Proofs.Rlp.Codec

/-!
# Proofs: the bytes of a transaction

The codec of each kind of transaction is lawful.

A legacy transaction starts with a byte of at least `0xc0`, and a typed one starts with its type.

A fork decodes exactly the bytes of the transactions of the kinds that it has.

So two transactions with the same bytes are equal.

A block holds a legacy transaction as a list and a typed one as a byte string, at every fork.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Serialization.Rlp

/-! ## Each codec is lawful -/

instance : LawfulCodec Access where
  ofItem_toItem _ := Item.fields_bind_eq_ok.mpr
    ⟨_, rfl, rfl, by simp [Item.field_toItem, bind, Except.bind, pure, Except.pure]⟩
  toItem_of_ofItem h := by
    obtain ⟨items, rfl, hLen, h⟩ := Item.fields_bind_eq_ok.mp h
    match items, hLen, h with
    | [x0, x1], _, h =>
      simp only [Item.field_bind_eq_ok, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨y0, rfl, y1, rfl, rfl⟩ := h
      rfl

instance : LawfulCodec Authorization where
  ofItem_toItem _ := Item.fields_bind_eq_ok.mpr
    ⟨_, rfl, rfl, by simp [Item.field_toItem, bind, Except.bind, pure, Except.pure]⟩
  toItem_of_ofItem h := by
    obtain ⟨items, rfl, hLen, h⟩ := Item.fields_bind_eq_ok.mp h
    match items, hLen, h with
    | [x0, x1, x2, x3, x4, x5], _, h =>
      simp only [Item.field_bind_eq_ok, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨y0, rfl, y1, rfl, y2, rfl, y3, rfl, y4, rfl, y5, rfl, rfl⟩ := h
      rfl

instance : LawfulCodec LegacyTransaction where
  ofItem_toItem _ := Item.fields_bind_eq_ok.mpr
    ⟨_, rfl, rfl, by simp [Item.field_toItem, bind, Except.bind, pure, Except.pure]⟩
  toItem_of_ofItem h := by
    obtain ⟨items, rfl, hLen, h⟩ := Item.fields_bind_eq_ok.mp h
    match items, hLen, h with
    | [x0, x1, x2, x3, x4, x5, x6, x7, x8], _, h =>
      simp only [Item.field_bind_eq_ok, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨y0, rfl, y1, rfl, y2, rfl, y3, rfl, y4, rfl, y5, rfl, y6, rfl, y7, rfl, y8, rfl,
        rfl⟩ := h
      rfl

instance : LawfulCodec AccessListTransaction where
  ofItem_toItem _ := Item.fields_bind_eq_ok.mpr
    ⟨_, rfl, rfl, by simp [Item.field_toItem, bind, Except.bind, pure, Except.pure]⟩
  toItem_of_ofItem h := by
    obtain ⟨items, rfl, hLen, h⟩ := Item.fields_bind_eq_ok.mp h
    match items, hLen, h with
    | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10], _, h =>
      simp only [Item.field_bind_eq_ok, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨y0, rfl, y1, rfl, y2, rfl, y3, rfl, y4, rfl, y5, rfl, y6, rfl, y7, rfl, y8, rfl, y9,
        rfl, y10, rfl, rfl⟩ := h
      rfl

instance : LawfulCodec FeeMarketTransaction where
  ofItem_toItem _ := Item.fields_bind_eq_ok.mpr
    ⟨_, rfl, rfl, by simp [Item.field_toItem, bind, Except.bind, pure, Except.pure]⟩
  toItem_of_ofItem h := by
    obtain ⟨items, rfl, hLen, h⟩ := Item.fields_bind_eq_ok.mp h
    match items, hLen, h with
    | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11], _, h =>
      simp only [Item.field_bind_eq_ok, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨y0, rfl, y1, rfl, y2, rfl, y3, rfl, y4, rfl, y5, rfl, y6, rfl, y7, rfl, y8, rfl, y9,
        rfl, y10, rfl, y11, rfl, rfl⟩ := h
      rfl

/-- A versioned hash keeps the laws of the RLP string of its 32 bytes. -/
instance : LawfulCodec Cryptography.Kzg.VersionedHash :=
  .wrapper Cryptography.Kzg.VersionedHash.mk Cryptography.Kzg.VersionedHash.bytes
    (fun _ => rfl) (fun _ => rfl)

instance : LawfulCodec BlobTransaction where
  ofItem_toItem _ := Item.fields_bind_eq_ok.mpr
    ⟨_, rfl, rfl, by simp [Item.field_toItem, bind, Except.bind, pure, Except.pure]⟩
  toItem_of_ofItem h := by
    obtain ⟨items, rfl, hLen, h⟩ := Item.fields_bind_eq_ok.mp h
    match items, hLen, h with
    | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13], _, h =>
      simp only [Item.field_bind_eq_ok, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨y0, rfl, y1, rfl, y2, rfl, y3, rfl, y4, rfl, y5, rfl, y6, rfl, y7, rfl, y8, rfl, y9,
        rfl, y10, rfl, y11, rfl, y12, rfl, y13, rfl, rfl⟩ := h
      rfl

instance : LawfulCodec SetCodeTransaction where
  ofItem_toItem _ := Item.fields_bind_eq_ok.mpr
    ⟨_, rfl, rfl, by simp [Item.field_toItem, bind, Except.bind, pure, Except.pure]⟩
  toItem_of_ofItem h := by
    obtain ⟨items, rfl, hLen, h⟩ := Item.fields_bind_eq_ok.mp h
    match items, hLen, h with
    | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12], _, h =>
      simp only [Item.field_bind_eq_ok, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨y0, rfl, y1, rfl, y2, rfl, y3, rfl, y4, rfl, y5, rfl, y6, rfl, y7, rfl, y8, rfl, y9,
        rfl, y10, rfl, y11, rfl, y12, rfl, rfl⟩ := h
      rfl

/-! ## The first byte -/

/-- The bytes of a typed transaction have one more byte than its payload. -/
theorem size_typedBytes (type : TxType) (payload : ByteArray) :
    (typedBytes type payload).size = payload.size + 1 := by
  simp only [typedBytes, ByteArray.size_append]
  exact Nat.add_comm _ _

/-- The first byte of a typed transaction is its type. -/
theorem typedBytes_getElem_zero (type : TxType) (payload : ByteArray) :
    (typedBytes type payload)[0]'(by simp [size_typedBytes]) = type.toByte := by
  simp [typedBytes, ByteArray.getElem_eq_getElem_data, ByteArray.data_append]

/-- The bytes after the type are the payload. -/
theorem extract_typedBytes (type : TxType) (payload : ByteArray) :
    (typedBytes type payload).extract 1 (typedBytes type payload).size = payload := by
  apply ByteArray.ext
  simp [typedBytes, ByteArray.data_extract, ByteArray.data_append, -ByteArray.size_data,
    ByteArray.size]

/-- Two payloads with one typed encoding are equal. -/
theorem typedBytes_injective (type : TxType) : Function.Injective (typedBytes type) :=
  fun _ _ h => (ByteArray.append_right_inj _).mp h

/-- Bytes whose first byte is that of a type are that type, then the bytes after it. -/
theorem typedBytes_getElem_extract {type : TxType} (bytes : ByteArray) (h : 0 < bytes.size)
    (hType : type.toByte = bytes[0]) : typedBytes type (bytes.extract 1 bytes.size) = bytes := by
  rcases bytes with ⟨⟨_ | ⟨x, xs⟩⟩⟩
  · simp [ByteArray.size] at h
  · apply ByteArray.ext
    simp only [ByteArray.getElem_eq_getElem_data] at hType
    simp [typedBytes, ByteArray.data_extract, ByteArray.data_append, -ByteArray.size_data,
      ByteArray.size, hType]

/-- Bytes whose list starts with `first` are not empty, and their first byte is `first`. -/
theorem getElem_zero_of_toList {bytes : ByteArray} {first : UInt8} {rest : List UInt8}
    (h : bytes.data.toList = first :: rest) : ∃ h0 : 0 < bytes.size, bytes[0] = first := by
  rcases bytes with ⟨⟨l⟩⟩
  simp only at h
  subst h
  exact ⟨by simp [ByteArray.size], by simp [ByteArray.getElem_eq_getElem_data]⟩

/-- A map, then a change of error, succeeds exactly when the computation succeeds. -/
private theorem map_mapError_eq_ok {ε ε' α β : Type} {f : α → β} {g : ε → ε'}
    {x : Except ε α} {y : β} : (f <$> x).mapError g = .ok y ↔ ∃ a, x = .ok a ∧ f a = y := by
  cases x <;> simp [Functor.map, Except.map, Except.mapError]

/-- The byte of the type of a transaction is at most 6, so it is below `0xc0`. -/
theorem Transaction.type_le (t : Transaction) : t.type.toByte ≤ 6 := by
  cases t <;> simp only [Transaction.type, TxType.toByte, FrameTransactions.FRAME_TX_TYPE] <;>
    decide

/-- The bytes of a transaction are not empty, and their first byte tells its kind.

The first byte is at least `0xc0` exactly for a legacy transaction.

For a typed transaction, the first byte is the type. -/
theorem encodeTransaction_head {t : Transaction} {bytes : ByteArray}
    (h : encodeTransaction t = .ok bytes) :
    ∃ h0 : 0 < bytes.size,
      (t.type = .legacy ↔ (0xc0 : UInt8) ≤ bytes[0]) ∧
        (t.type ≠ .legacy → bytes[0] = t.type.toByte) := by
  cases t with
  | legacy tx =>
    obtain ⟨first, rest, hList, hFirst⟩ := encode_list_head _ _ h
    obtain ⟨h0, hEq⟩ := getElem_zero_of_toList hList
    exact ⟨h0, by simp [Transaction.type, hEq, hFirst], by simp [Transaction.type]⟩
  | accessList tx | feeMarket tx | blob tx | setCode tx | frame tx =>
    simp only [encodeTransaction, map_ok_iff] at h
    obtain ⟨payload, -, rfl⟩ := h
    have hLow (type : TxType) : ¬(0xc0 : UInt8) ≤ type.toByte := by cases type <;> decide
    exact ⟨by simp [size_typedBytes], by
      simp [Transaction.type, typedBytes_getElem_zero, hLow],
      by simp [Transaction.type, typedBytes_getElem_zero]⟩

/-- A transaction is a blob transaction exactly when the first byte of its bytes is 3. -/
theorem type_eq_blob_iff_of_encodeTransaction {t : Transaction} {bytes : ByteArray}
    (h : encodeTransaction t = .ok bytes) : t.type = .blob ↔ bytes.data[0]? = some 3 := by
  obtain ⟨h0, hLegacy, hTyped⟩ := encodeTransaction_head h
  have hget : bytes.data[0]? = some bytes[0] := Array.getElem?_eq_getElem (by simpa using h0)
  rw [hget, Option.some.injEq]
  constructor
  · intro h3
    rw [hTyped (by rw [h3]; decide), h3]
    rfl
  · intro h3
    -- A legacy transaction starts with a byte of at least `0xc0`, so it is not 3.
    have hne : t.type ≠ .legacy := fun hz => by
      have := hLegacy.mp hz
      rw [h3] at this
      exact absurd this (by decide)
    have hb := TxType.ofByte?_eq_some_iff.mpr ((hTyped hne).symm.trans h3)
    exact Option.some.inj (hb.symm.trans (by decide))

/-! ## Decoding undoes encoding -/

/-- Decoding the bytes of a transaction gives the transaction, at each fork that has its kind. -/
theorem decodeTransaction_encodeTransaction {fork : Fork} {t : Transaction} {bytes : ByteArray}
    (h : encodeTransaction t = .ok bytes) (hFork : t.typeAddedAt ≤ fork) :
    decodeTransaction fork bytes = .ok t := by
  obtain ⟨h0, hLegacy, -⟩ := encodeTransaction_head h
  cases t with
  | legacy tx =>
    have hFirst : (0xc0 : UInt8) ≤ bytes[0] :=hLegacy.mp rfl
    simp [decodeTransaction, h0, hFirst, Codec.decode_encode h, Functor.map, Except.map,
      Except.mapError]
  | accessList tx | feeMarket tx | blob tx | setCode tx =>
    simp only [encodeTransaction, map_ok_iff] at h
    obtain ⟨payload, hPayload, rfl⟩ := h
    simp [Transaction.typeAddedAt, Transaction.type] at hFork
    have hLow (type : TxType) : ¬(0xc0 : UInt8) ≤ type.toByte := by cases type <;> decide
    simp [decodeTransaction, h0, typedBytes_getElem_zero, TxType.ofByte?_toByte, hFork, hLow,
      decodePayload, extract_typedBytes, Codec.decode_encode hPayload, Functor.map, Except.map,
      Except.mapError]
  | frame tx =>
    simp only [encodeTransaction, map_ok_iff] at h
    obtain ⟨payload, hPayload, rfl⟩ := h
    have hegota : Fork.hegota ≤ fork := by
      simpa [Transaction.typeAddedAt, Transaction.type, TxType.since] using hFork
    have hLow (type : TxType) : ¬(0xc0 : UInt8) ≤ type.toByte := by cases type <;> decide
    simp [decodeTransaction, h0, typedBytes_getElem_zero, TxType.ofByte?_toByte, TxType.since,
      hegota, hLow, decodePayload, extract_typedBytes,
      FrameTransactions.FrameTransaction.decode_encode hPayload, Functor.map, Except.map,
      Except.mapError]

/-- Bytes that decode to a transaction are its bytes, and the fork has its kind. -/
theorem encodeTransaction_of_decodeTransaction {fork : Fork} {bytes : ByteArray}
    {t : Transaction} (h : decodeTransaction fork bytes = .ok t) :
    encodeTransaction t = .ok bytes ∧ t.typeAddedAt ≤ fork := by
  unfold decodeTransaction at h
  split at h
  · rename_i h0
    dsimp only at h
    split at h
    · -- A legacy transaction: the RLP codec is canonical.
      obtain ⟨tx, hTx, rfl⟩ := map_mapError_eq_ok.mp h
      exact ⟨Codec.encode_decode hTx, Fork.frontier_le fork⟩
    · -- A typed transaction: its type, then the payload that the codec reads back.
      split at h
      · rename_i type hType
        rw [← typedBytes_getElem_extract bytes h0 (TxType.ofByte?_eq_some_iff.mp hType)]
        split at h
        · rename_i hLe
          cases type <;> simp only [decodePayload] at h
          all_goals first
            | cases h
            | obtain ⟨tx, hTx, rfl⟩ := map_mapError_eq_ok.mp h
              simp_all [encodeTransaction, Codec.encode_decode hTx, Functor.map, Except.map,
                Transaction.typeAddedAt, Transaction.type]
            | obtain ⟨tx, hTx, rfl⟩ := map_mapError_eq_ok.mp h
              refine ⟨?_, by
                simp_all [Transaction.typeAddedAt, Transaction.type, TxType.since]⟩
              simp_all [encodeTransaction, Functor.map, Except.map,
                FrameTransactions.FrameTransaction.encode_decode hTx]
        · cases h
      · cases h
  · cases h

/-- A fork decodes bytes to a transaction exactly when they encode it and the fork has its kind.
-/
theorem decodeTransaction_eq_ok_iff (fork : Fork) (bytes : ByteArray) (t : Transaction) :
    decodeTransaction fork bytes = .ok t ↔
      encodeTransaction t = .ok bytes ∧ t.typeAddedAt ≤ fork :=
  ⟨encodeTransaction_of_decodeTransaction, fun ⟨h, hFork⟩ =>
    decodeTransaction_encodeTransaction h hFork⟩

/-- Two transactions with the same bytes are equal. -/
theorem encodeTransaction_injective {t u : Transaction} {bytes : ByteArray}
    (ht : encodeTransaction t = .ok bytes) (hu : encodeTransaction u = .ok bytes) : t = u := by
  -- The last fork has every kind, so it decodes both to the same transaction.
  have := (decodeTransaction_encodeTransaction ht (Fork.le_last t.typeAddedAt)).symm.trans
    (decodeTransaction_encodeTransaction hu (Fork.le_last u.typeAddedAt))
  cases this
  rfl

/-! ## The transactions of a block -/

/-- A byte string whose first byte is not a type holds no transaction, at every fork. -/
theorem decodeBodyTransaction_untyped (fork : Fork) {bytes : ByteArray} (h0 : 0 < bytes.size)
    (hList : (0x80 : UInt8) ≤ bytes[0]) :
    decodeBodyTransaction fork (.bytes bytes) = .error (.unsupportedType bytes[0]) := by
  simp [decodeBodyTransaction, h0, UInt8.not_lt.mpr hList]

/-- A byte string with a first byte below `0xc0` decodes as its bytes, at every fork. -/
theorem decodeBodyTransaction_typed (fork : Fork) {bytes : ByteArray} (h0 : 0 < bytes.size)
    (hType : bytes[0] < (0xc0 : UInt8)) :
    decodeBodyTransaction fork (.bytes bytes) = decodeTransaction fork bytes := by
  by_cases hLow : bytes[0] < 0x80
  · simp [decodeBodyTransaction, h0, hLow]
  · -- A first byte from `0x80` to `0xbf` is no type that a fork has, so both fail alike.
    have hHigh : (0x80 : UInt8) ≤ bytes[0] := UInt8.not_lt.mp hLow
    rw [decodeBodyTransaction_untyped fork h0 hHigh]
    unfold decodeTransaction
    simp [h0, UInt8.not_le.mpr hType, TxType.ofByte?_eq_none_of_le hHigh]

/-- The item of a transaction in a body holds that transaction, at each fork that has its kind. -/
theorem decodeBodyTransaction_bodyItem {fork : Fork} {t : Transaction} {item : Item}
    (h : bodyItem t = .ok item) (hFork : t.typeAddedAt ≤ fork) :
    decodeBodyTransaction fork item = .ok t := by
  cases t with
  | legacy tx =>
    simp only [bodyItem, Except.ok.injEq] at h
    subst h
    -- A legacy transaction is a list item, which the codec reads back.
    obtain ⟨l, hl⟩ : ∃ l, Codec.toItem tx = Item.list l := ⟨_, rfl⟩
    rw [hl]
    simp only [decodeBodyTransaction]
    rw [← hl, LawfulCodec.ofItem_toItem]
    rfl
  | accessList tx | feeMarket tx | blob tx | setCode tx | frame tx =>
    -- A typed transaction is the byte string of its bytes, whose first byte is its type.
    obtain ⟨b, hb, rfl⟩ := map_ok_iff.mp h
    obtain ⟨h0, -, htype⟩ := encodeTransaction_head hb
    have hlow : b[0] < (0xc0 : UInt8) := by
      rw [htype (by simp [Transaction.type])]
      exact UInt8.lt_trans (TxType.toByte_lt_0x80 _) (by decide)
    rw [decodeBodyTransaction_typed fork h0 hlow]
    exact decodeTransaction_encodeTransaction hb hFork

/-- The three flag bits of a frame never include the elision bit of the signing input. -/
theorem frameFlags_and_elided (flags : FrameTransactions.FrameFlags) :
    flags.toNat &&& ELIDED_FLAG = 0 := by
  rcases flags with ⟨_ | _, _ | _, _ | _⟩ <;> decide

/-- The hash of a frame transaction is its canonical signature hash. -/
theorem transactionHash_frame_of_signatureHash {tx : FrameTransactions.FrameTransaction}
    {sh : Hash32} (h : frameSignatureHash tx = .ok sh) : transactionHash (.frame tx) = .ok sh :=
  mapError_ok_iff.mpr h

end EthLib.Execution.Transactions
