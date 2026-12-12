module

public import EthLib.Base.Proofs.MapM
public import EthLib.Execution.FrameTransactions.Codec
public import EthLib.Execution.Transactions.Envelope
public import EthLib.Serialization.Proofs.Rlp.Codec

/-!
# Proofs: the RLP form of a frame transaction is one-to-one

Reading the item of a frame transaction gives the transaction back.

An item that holds a frame transaction is the item of that transaction.

So decoding is one-to-one, and each frame transaction has at most one encoding.
-/

@[expose] public section

namespace EthLib.Execution.FrameTransactions

open EthLib.Base
open EthLib.Cryptography.Hash.Keccak
open EthLib.Execution.Transactions
open EthLib.Serialization.Rlp

namespace FrameMode

/-- A mode reads back from its number. -/
theorem ofCode?_code (m : FrameMode) : ofCode? m.code = some m := by
  cases m <;> rfl

/-- The number of a mode read from a number is that number. -/
theorem code_of_ofCode? {n : Nat} {m : FrameMode} (h : ofCode? n = some m) : m.code = n := by
  unfold ofCode? at h
  split at h <;> first | (cases h; rfl) | cases h

end FrameMode

namespace FrameFlags

/-- The flags are a number below 8. -/
theorem toNat_lt (f : FrameFlags) : f.toNat < 8 := by
  rcases f with ⟨_ | _, _ | _, _ | _⟩ <;> decide

/-- The flags read back from their number. -/
theorem ofNat?_toNat (f : FrameFlags) : ofNat? f.toNat = some f := by
  rcases f with ⟨_ | _, _ | _, _ | _⟩ <;> decide

/-- The number of flags read from a number is that number. -/
theorem toNat_of_ofNat? {n : Nat} {f : FrameFlags} (h : ofNat? n = some f) : f.toNat = n := by
  unfold ofNat? at h
  split at h
  · cases h
    rename_i hn
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide
    | _ + 8, hn => omega
  · cases h

end FrameFlags

instance : LawfulCodec GasLimits where
  ofItem_toItem _ := Item.fields_bind_eq_ok.mpr
    ⟨_, rfl, rfl, by simp [Item.field_toItem, bind, Except.bind, pure, Except.pure]⟩
  toItem_of_ofItem h := by
    obtain ⟨items, rfl, hLen, h⟩ := Item.fields_bind_eq_ok.mp h
    match items, hLen, h with
    | [x0, x1], _, h =>
      simp only [Item.field_bind_eq_ok, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨y0, rfl, y1, rfl, rfl⟩ := h
      rfl

instance : LawfulCodec TransactionFees where
  ofItem_toItem _ := Item.fields_bind_eq_ok.mpr
    ⟨_, rfl, rfl, by simp [Item.field_toItem, bind, Except.bind, pure, Except.pure]⟩
  toItem_of_ofItem h := by
    obtain ⟨items, rfl, hLen, h⟩ := Item.fields_bind_eq_ok.mp h
    match items, hLen, h with
    | [x0, x1], _, h =>
      simp only [Item.field_bind_eq_ok, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨y0, rfl, y1, rfl, rfl⟩ := h
      rfl

/-! ## Modes and flags -/

/-- Reading the scalar of a mode code gives the mode. -/
theorem FrameMode.ofItem_scalar (m : FrameMode) : FrameMode.ofItem (.scalar m.code) = .ok m := by
  simp [FrameMode.ofItem, toScalar_scalar, Except.mapError, FrameMode.ofCode?_code,
    bind, Except.bind,
    pure, Except.pure]

/-- An item that reads as a mode is the scalar of its code. -/
theorem FrameMode.eq_scalar_of_ofItem {item : Item} {m : FrameMode}
    (h : FrameMode.ofItem item = .ok m) : item = .scalar m.code := by
  unfold FrameMode.ofItem at h
  cases hs : item.toScalar with
  | error e => simp [hs, bind, Except.bind, Except.mapError] at h
  | ok n =>
    rw [eq_scalar_of_toScalar item n hs]
    cases ho : FrameMode.ofCode? n with
    | none =>
      simp [hs, ho, bind, Except.bind, Except.mapError, throw, throwThe,
        MonadExceptOf.throw] at h
    | some x =>
      simp only [hs, ho, bind, Except.bind, Except.mapError, pure, Except.pure,
        Except.ok.injEq] at h
      subst h
      rw [FrameMode.code_of_ofCode? ho]

/-- Reading the scalar of a flags value gives the flags. -/
theorem FrameFlags.ofItem_scalar (f : FrameFlags) :
    FrameFlags.ofItem (.scalar f.toNat) = .ok f := by
  simp [FrameFlags.ofItem, toScalar_scalar, Except.mapError, FrameFlags.ofNat?_toNat,
    bind, Except.bind,
    pure, Except.pure]

/-- An item that reads as flags is the scalar of their value. -/
theorem FrameFlags.eq_scalar_of_ofItem {item : Item} {f : FrameFlags}
    (h : FrameFlags.ofItem item = .ok f) : item = .scalar f.toNat := by
  unfold FrameFlags.ofItem at h
  cases hs : item.toScalar with
  | error e => simp [hs, bind, Except.bind, Except.mapError] at h
  | ok n =>
    rw [eq_scalar_of_toScalar item n hs]
    cases ho : FrameFlags.ofNat? n with
    | none =>
      simp [hs, ho, bind, Except.bind, Except.mapError, throw, throwThe,
        MonadExceptOf.throw] at h
    | some x =>
      simp only [hs, ho, bind, Except.bind, Except.mapError, pure, Except.pure,
        Except.ok.injEq] at h
      subst h
      rw [FrameFlags.toNat_of_ofNat? ho]

/-! ## Frames -/

private theorem mapError_ok {ε ε' α : Type} (g : ε → ε') (x : α) :
    Except.mapError g (Except.ok x) = Except.ok x := rfl

private theorem rlp_field {α : Type} [Codec α] [LawfulCodec α] {index : Nat} {item : Item}
    {x : α} (h : Except.mapError FrameDecodeError.rlp (Item.field index item) = Except.ok x) :
    Codec.toItem x = item :=
  LawfulCodec.toItem_of_ofItem (Item.field_eq_ok.mp (mapError_ok_iff.mp h))

/-- Reading the item of a frame gives the frame. -/
theorem Frame.ofItem_toItem (f : Frame) : Frame.ofItem f.toItem = .ok f := by
  simp [Frame.ofItem, Frame.toItem, Frame.itemWith, Item.fields_list, FrameMode.ofItem_scalar,
    FrameFlags.ofItem_scalar, Item.field_toItem, bind, Except.bind, Except.mapError, pure,
    Except.pure]

/-- An item that reads as a frame is the item of that frame. -/
theorem Frame.toItem_of_ofItem {item : Item} {f : Frame} (h : Frame.ofItem item = .ok f) :
    f.toItem = item := by
  unfold Frame.ofItem at h
  cases hf : item.fields 6 with
  | error e => simp [hf, bind, Except.bind, Except.mapError] at h
  | ok items =>
    obtain ⟨rfl, hLen⟩ := Item.fields_eq_ok.mp hf
    match items, hLen with
    | [x0, x1, x2, x3, x4, x5], _ =>
      simp only [hf, mapError_ok, bind, Except.bind] at h
      repeat' split at h
      all_goals first | (cases h; done) | skip
      rename_i _ m hm _ fl hfl _ t ht _ l hl _ v hv _ d hd
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp only [Frame.toItem, Frame.itemWith, rlp_field ht, rlp_field hl, rlp_field hv,
        rlp_field hd, FrameMode.eq_scalar_of_ofItem hm, FrameFlags.eq_scalar_of_ofItem hfl]

/-! ## The transaction -/

private theorem mapM_map_of_left {ε α β : Type} {f : α → β} {g : β → Except ε α}
    (h : ∀ x, g (f x) = .ok x) (xs : List α) : (xs.map f).mapM g = .ok xs := by
  rw [List.mapM_map]
  simpa using mapM_eq_ok_map (f := g ∘ f) (g := id) (xs := xs) fun x _ => h x

private theorem eq_list_of_toItems {item : Item} {items : List Item}
    (h : Except.mapError FrameDecodeError.rlp item.toItems = Except.ok items) :
    item = .list items :=
  Item.toItems_eq_ok.mp (mapError_ok_iff.mp h)

private theorem map_eq_of_mapM {ε α β : Type} {f : α → β} {g : β → Except ε α}
    (h : ∀ {y : β} {x : α}, g y = .ok x → f x = y) (items : List β) (xs : List α)
    (hm : items.mapM g = .ok xs) : xs.map f = items := by
  simpa using map_of_mapM_ok (p := f) (q := id) (fun y x hx => h hx) hm

/-- Reading the item of a frame transaction gives the transaction. -/
theorem FrameTransaction.ofItem_toItem (tx : FrameTransaction) :
    FrameTransaction.ofItem tx.toItem = .ok tx := by
  rcases tx with ⟨chainId, keys, nonceSeq, sender, frames, fees, blobs⟩
  simp [FrameTransaction.ofItem, FrameTransaction.toItem, FrameTransaction.itemWith,
    Item.toItems, Item.field_toItem, mapM_map_of_left Frame.ofItem_toItem, bind, Except.bind,
    Except.mapError, pure, Except.pure]
  simp [Function.comp_def]

/-- An item that holds a frame transaction is the item of that transaction. -/
theorem FrameTransaction.toItem_of_ofItem {item : Item} {tx : FrameTransaction}
    (h : FrameTransaction.ofItem item = .ok tx) : tx.toItem = item := by
  unfold FrameTransaction.ofItem at h
  cases hf : Except.mapError FrameDecodeError.rlp item.toItems with
  | error e => simp [hf, bind, Except.bind] at h
  | ok items =>
    simp only [hf, bind, Except.bind] at h
    rw [eq_list_of_toItems hf]
    split at h
    · repeat' split at h
      all_goals first | (cases h; done) | skip
      rename_i _ c hc _ nk hnk _ ns hns _ sd hsd _ fi hfi _ frs hfrs _ fe' hfe _ bl' hbl
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp only [FrameTransaction.toItem, FrameTransaction.itemWith, rlp_field hc, rlp_field hnk,
        rlp_field hns, rlp_field hsd, rlp_field hfe,
        map_eq_of_mapM Frame.toItem_of_ofItem _ _ hfrs, ← eq_list_of_toItems hfi]
      rw [← rlp_field hbl]
      simp only [List.map_map, Function.comp_def, List.map_id']
    · cases h

/-- Decoding the payload of a frame transaction gives the transaction. -/
theorem FrameTransaction.decode_encode {tx : FrameTransaction} {payload : ByteArray}
    (h : tx.encode = .ok payload) : FrameTransaction.decode payload = .ok tx := by
  unfold FrameTransaction.decode
  unfold FrameTransaction.encode at h
  rw [EthLib.Serialization.Rlp.decode_encode _ _ h]
  simp [FrameTransaction.ofItem_toItem, bind, Except.bind, Except.mapError]

/-- A payload that decodes to a frame transaction is the encoding of that transaction. -/
theorem FrameTransaction.encode_decode {payload : ByteArray} {tx : FrameTransaction}
    (h : FrameTransaction.decode payload = .ok tx) : tx.encode = .ok payload := by
  unfold FrameTransaction.decode at h
  cases hd : EthLib.Serialization.Rlp.decode payload with
  | error e => simp [hd, bind, Except.bind, Except.mapError] at h
  | ok item =>
    simp only [hd, mapError_ok, bind, Except.bind] at h
    unfold FrameTransaction.encode
    rw [FrameTransaction.toItem_of_ofItem h]
    exact EthLib.Serialization.Rlp.encode_decode payload item hd

/-! ## Transaction hash preimages -/

private theorem typedBytes_ne_of_type_ne {type otherType : UInt8} {payload other : ByteArray}
    (distinct : type ≠ otherType) : typedBytes type payload ≠ typedBytes otherType other := by
  intro equal
  have bytes := congrArg (fun b : ByteArray => b.data.toList) equal
  simp only [typedBytes, ByteArray.data_append, Array.toList_append] at bytes
  exact distinct (List.cons.inj bytes).1

private theorem frameTransactionHash_preimage {tx : FrameTransaction} {digest : Hash32}
    (hashed : frameTransactionHash tx = .ok digest) :
    ∃ (signature : Hash32) (payload : ByteArray),
      frameSignatureHash tx = .ok signature ∧
      EthLib.Serialization.Rlp.encode
        (.list [Codec.toItem signature, Codec.toItem (frameWitnessHash tx)]) = .ok payload ∧
      keccak256 (typedBytes FRAME_TX_TYPE payload) = digest := by
  unfold frameTransactionHash at hashed
  cases signed : frameSignatureHash tx with
  | error error =>
    rw [signed] at hashed
    change (Except.error error : Except RlpError Hash32) = .ok digest at hashed
    cases hashed
  | ok signature =>
    rw [signed] at hashed
    let item := Item.list [Codec.toItem signature, Codec.toItem (frameWitnessHash tx)]
    change (fun bytes => keccak256 (typedBytes FRAME_TX_TYPE bytes)) <$>
      EthLib.Serialization.Rlp.encode item = .ok digest at hashed
    cases encoded : EthLib.Serialization.Rlp.encode item with
    | error error =>
      rw [encoded] at hashed
      change (Except.error error : Except RlpError Hash32) = .ok digest at hashed
      cases hashed
    | ok payload =>
      rw [encoded] at hashed
      exact ⟨signature, payload, rfl, encoded, Except.ok.inj hashed⟩

/-- Equal hashes for a frame transaction and another typed transaction witness a Keccak collision.

The two inputs are the actual hash preimages, and their type bytes differ. -/
theorem transactionHash_frame_typed_collision
    {tx : FrameTransaction} {other : Transaction} {digest : Hash32}
    (frameDigest : transactionHash (.frame tx) = .ok digest)
    (otherDigest : transactionHash other = .ok digest)
    (notFrame : ∀ frame : FrameTransaction, other ≠ .frame frame)
    (notLegacy : ∀ legacy : LegacyTransaction, other ≠ .legacy legacy) :
    ∃ (signature : Hash32) (framePayload : ByteArray) (type : UInt8) (payload : ByteArray),
      frameSignatureHash tx = .ok signature ∧
      EthLib.Serialization.Rlp.encode
        (.list [Codec.toItem signature, Codec.toItem (frameWitnessHash tx)]) = .ok framePayload ∧
      type ≠ FRAME_TX_TYPE ∧
      encodeTransaction other = .ok (typedBytes type payload) ∧
      typedBytes FRAME_TX_TYPE framePayload ≠ typedBytes type payload ∧
      keccak256 (typedBytes FRAME_TX_TYPE framePayload) = digest ∧
      keccak256 (typedBytes type payload) = digest := by
  obtain ⟨signature, framePayload, signed, frameEncoded, frameHashed⟩ :=
    frameTransactionHash_preimage (show frameTransactionHash tx = .ok digest from frameDigest)
  obtain ⟨type, result, distinct, encoding, hashing⟩ :
      ∃ (type : UInt8) (result : Except RlpError ByteArray),
        type ≠ FRAME_TX_TYPE ∧ encodeTransaction other = typedBytes type <$> result ∧
          transactionHash other = keccak256 <$> encodeTransaction other := by
    cases other with
    | legacy legacy => exact False.elim (notLegacy legacy rfl)
    | accessList tx => exact ⟨1, Codec.encode tx, by decide, rfl, rfl⟩
    | feeMarket tx => exact ⟨2, Codec.encode tx, by decide, rfl, rfl⟩
    | blob tx => exact ⟨3, Codec.encode tx, by decide, rfl, rfl⟩
    | setCode tx => exact ⟨4, Codec.encode tx, by decide, rfl, rfl⟩
    | frame frame => exact False.elim (notFrame frame rfl)
  rw [hashing, encoding] at otherDigest
  cases result with
  | error error =>
    change (Except.error error : Except RlpError Hash32) = .ok digest at otherDigest
    cases otherDigest
  | ok payload =>
    exact ⟨signature, framePayload, type, payload, signed, frameEncoded, distinct, encoding,
      typedBytes_ne_of_type_ne distinct.symm, frameHashed, Except.ok.inj otherDigest⟩

end EthLib.Execution.FrameTransactions
