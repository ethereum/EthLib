module

public import EthLib.Base.Proofs.MapM
public import EthLib.Execution.FrameTransactions.Codec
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
  · cases h

end FrameFlags

namespace SignatureScheme

/-- A scheme reads back from its number. -/
theorem ofCode?_code (s : SignatureScheme) : ofCode? s.code = some s := by
  cases s <;> rfl

/-- The number of a scheme read from a number is that number. -/
theorem code_of_ofCode? {n : Nat} {s : SignatureScheme} (h : ofCode? n = some s) :
    s.code = n := by
  unfold ofCode? at h
  split at h <;> first | (cases h; rfl) | cases h

end SignatureScheme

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

/-! ## Modes, flags and schemes -/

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

/-- Reading the scalar of a scheme code gives the scheme. -/
theorem SignatureScheme.ofItem_scalar (s : SignatureScheme) :
    SignatureScheme.ofItem (.scalar s.code) = .ok s := by
  simp [SignatureScheme.ofItem, toScalar_scalar, Except.mapError, SignatureScheme.ofCode?_code,
    bind, Except.bind,
    pure, Except.pure]

/-- An item that reads as a scheme is the scalar of its code. -/
theorem SignatureScheme.eq_scalar_of_ofItem {item : Item} {s : SignatureScheme}
    (h : SignatureScheme.ofItem item = .ok s) : item = .scalar s.code := by
  unfold SignatureScheme.ofItem at h
  cases hs : item.toScalar with
  | error e => simp [hs, bind, Except.bind, Except.mapError] at h
  | ok n =>
    rw [eq_scalar_of_toScalar item n hs]
    cases ho : SignatureScheme.ofCode? n with
    | none =>
      simp [hs, ho, bind, Except.bind, Except.mapError, throw, throwThe,
        MonadExceptOf.throw] at h
    | some x =>
      simp only [hs, ho, bind, Except.bind, Except.mapError, pure, Except.pure,
        Except.ok.injEq] at h
      subst h
      rw [SignatureScheme.code_of_ofCode? ho]

/-! ## Frames and signature entries -/

private theorem mapError_ok {ε ε' α : Type} (g : ε → ε') (x : α) :
    Except.mapError g (Except.ok x) = Except.ok x := rfl

private theorem rlp_field {α : Type} [Codec α] [LawfulCodec α] {index : Nat} {item : Item}
    {x : α} (h : Except.mapError FrameDecodeError.rlp (Item.field index item) = Except.ok x) :
    Codec.toItem x = item :=
  LawfulCodec.toItem_of_ofItem (Item.field_eq_ok.mp (mapError_ok_iff.mp h))

/-- Reading the item of a frame gives the frame. -/
theorem Frame.ofItem_toItem (f : Frame) : Frame.ofItem f.toItem = .ok f := by
  simp [Frame.ofItem, Frame.toItem, Item.fields_list, FrameMode.ofItem_scalar,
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
      simp only [Frame.toItem, rlp_field ht, rlp_field hl, rlp_field hv, rlp_field hd,
        FrameMode.eq_scalar_of_ofItem hm, FrameFlags.eq_scalar_of_ofItem hfl]

/-- Reading the item of a signature entry gives the entry. -/
theorem FrameSignature.ofItem_toItem (s : FrameSignature) :
    FrameSignature.ofItem s.toItem = .ok s := by
  simp [FrameSignature.ofItem, FrameSignature.toItem, Item.fields_list,
    SignatureScheme.ofItem_scalar, Item.field_toItem, bind, Except.bind, Except.mapError, pure,
    Except.pure]

/-- An item that reads as a signature entry is the item of that entry. -/
theorem FrameSignature.toItem_of_ofItem {item : Item} {s : FrameSignature}
    (h : FrameSignature.ofItem item = .ok s) : s.toItem = item := by
  unfold FrameSignature.ofItem at h
  cases hf : item.fields 4 with
  | error e => simp [hf, bind, Except.bind, Except.mapError] at h
  | ok items =>
    obtain ⟨rfl, hLen⟩ := Item.fields_eq_ok.mp hf
    match items, hLen with
    | [x0, x1, x2, x3], _ =>
      simp only [hf, mapError_ok, bind, Except.bind] at h
      repeat' split at h
      all_goals first | (cases h; done) | skip
      rename_i _ sc hsc _ sg hsg _ ms hms _ sn hsn
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp only [FrameSignature.toItem, rlp_field hsg, rlp_field hms, rlp_field hsn,
        SignatureScheme.eq_scalar_of_ofItem hsc]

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
  simp [FrameTransaction.ofItem, FrameTransaction.toItem, Item.fields_list, Item.field_toItem,
    Item.toItems, mapM_map_of_left Frame.ofItem_toItem,
    mapM_map_of_left FrameSignature.ofItem_toItem, bind, Except.bind, Except.mapError, pure,
    Except.pure]
  simp [Function.comp_def]

/-- An item that holds a frame transaction is the item of that transaction. -/
theorem FrameTransaction.toItem_of_ofItem {item : Item} {tx : FrameTransaction}
    (h : FrameTransaction.ofItem item = .ok tx) : tx.toItem = item := by
  unfold FrameTransaction.ofItem at h
  cases hf : item.fields 8 with
  | error e => simp [hf, bind, Except.bind, Except.mapError] at h
  | ok items =>
    obtain ⟨rfl, hLen⟩ := Item.fields_eq_ok.mp hf
    match items, hLen with
    | [x0, x1, x2, x3, x4, x5, x6, x7], _ =>
      simp only [hf, mapError_ok, bind, Except.bind] at h
      repeat' split at h
      all_goals first | (cases h; done) | skip
      rename_i _ c hc _ nk hnk _ ns hns _ sd hsd _ fi hfi _ frs hfrs _ si hsi _ sgs hsgs _ fe hfe
        _ bl hbl
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp only [FrameTransaction.toItem, rlp_field hc, rlp_field hnk, rlp_field hns,
        rlp_field hsd, rlp_field hfe, List.map_map, Function.comp_def,
        map_eq_of_mapM Frame.toItem_of_ofItem _ _ hfrs,
        map_eq_of_mapM FrameSignature.toItem_of_ofItem _ _ hsgs, eq_list_of_toItems hfi,
        eq_list_of_toItems hsi]
      rw [← rlp_field hbl]
      simp only [List.map_id']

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

end EthLib.Execution.FrameTransactions
