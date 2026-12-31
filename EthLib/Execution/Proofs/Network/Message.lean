module

public import EthLib.Execution.Network.Message
public import EthLib.Execution.Proofs.Network.Blocks
public import EthLib.Execution.Proofs.Network.Cells
public import EthLib.Execution.Proofs.Network.Receipts
public import EthLib.Execution.Proofs.Network.Snap
public import EthLib.Execution.Proofs.Network.Status
public import EthLib.Execution.Proofs.Network.Transactions
import EthLib.Base.Proofs.CodeInjective
import EthLib.Base.Proofs.ByteOrder
import EthLib.Serialization.Proofs.Rlp.Bound

/-!
# Proofs: the messages of the eth capability

Each message reads back from its ID and its RLP item, on every version that uses its form.

The decoder reads no other ID or item, so it takes no field more or less than the writer writes.

A response answers a request only when it repeats the request ID.
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Serialization.Rlp

namespace Message

-- The message IDs are numbers, so each case of the decoder is decided by their values.
attribute [local simp] STATUS_ID NEW_BLOCK_HASHES_ID TRANSACTIONS_ID GET_BLOCK_HEADERS_ID
  BLOCK_HEADERS_ID GET_BLOCK_BODIES_ID BLOCK_BODIES_ID NEW_BLOCK_ID
  NEW_POOLED_TRANSACTION_HASHES_ID GET_POOLED_TRANSACTIONS_ID POOLED_TRANSACTIONS_ID
  GET_RECEIPTS_ID RECEIPTS_ID BLOCK_RANGE_UPDATE_ID GET_BLOCK_ACCESS_LISTS_ID BLOCK_ACCESS_LISTS_ID
  GET_CELLS_ID CELLS_ID

/-- The envelope `[request-id, payload]` reads back as its request ID and its payload. -/
theorem readEnvelope_envelope {α : Type} [Codec α] [LawfulCodec α] (i : UInt64) (x : α) :
    readEnvelope (envelope i (Codec.toItem x)) = .ok (i, x) := by
  simp [readEnvelope, envelope, Item.fields, Item.toItems, Item.field_toItem, bind, Except.bind,
    pure, Except.pure]

/-- An item reads as a request ID and a payload exactly when it is their envelope. -/
theorem readEnvelope_eq_ok_iff {α : Type} [Codec α] [LawfulCodec α] {item : Item} {i : UInt64}
    {x : α} : readEnvelope item = .ok (i, x) ↔ item = envelope i (Codec.toItem x) := by
  constructor
  · intro h
    obtain ⟨items, rfl, hlen, hrest⟩ := Item.fields_bind_eq_ok.mp h
    rcases items with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
    obtain ⟨y, rfl, h₁⟩ := Item.field_bind_eq_ok.mp hrest
    obtain ⟨z, rfl, h₂⟩ := Item.field_bind_eq_ok.mp h₁
    cases h₂
    rfl
  · rintro rfl
    exact readEnvelope_envelope i x

/-- A list of items is the item of itself as a list. -/
theorem list_eq_toItem (items : List Item) : Item.list items = Codec.toItem items := by
  show Item.list items = .list (items.map Codec.toItem)
  congr 1
  exact (List.map_id' items).symm

/-- Lists of lists of items are the item of themselves as nested lists. -/
theorem lists_eq_toItem (lists : List (List Item)) :
    Item.list (lists.map .list) = Codec.toItem lists := by
  show Item.list (lists.map .list) = .list (lists.map Codec.toItem)
  congr 1
  apply List.map_congr_left
  intro l _
  exact list_eq_toItem l

/-- The envelope of a version reads back as its request ID, its part and its payload.

This needs the part to be present exactly from eth/70 on. -/
theorem readWithPart_withPart {α β : Type} [Codec α] [LawfulCodec α] [Codec β] [LawfulCodec β]
    {version : EthVersion} (requestId : UInt64) (part : Option α) (payload : β)
    (h : part.isSome ↔ EthVersion.eth70 ≤ version) :
    readWithPart version (withPart requestId part (Codec.toItem payload)) =
      .ok { requestId, part, payload } := by
  cases part with
  | none =>
    have hv : version < .eth70 := by
      simp at h
      exact Nat.lt_of_not_le h
    simp [readWithPart, withPart, hv, readEnvelope_envelope, bind, Except.bind, pure, Except.pure]
  | some p =>
    have hv : ¬ version < .eth70 := by
      simp at h
      exact Nat.not_lt_of_le h
    simp [readWithPart, withPart, hv, Item.fields, Item.toItems, Item.field_toItem, bind,
      Except.bind, pure, Except.pure]

/-- An item reads as a request ID, a part and a payload exactly when it is their envelope.

The part is present exactly from eth/70 on. -/
theorem readWithPart_eq_ok_iff {α β : Type} [Codec α] [LawfulCodec α] [Codec β] [LawfulCodec β]
    {version : EthVersion} {item : Item} {requestId : UInt64} {part : Option α} {payload : β} :
    readWithPart version item = .ok { requestId, part, payload } ↔
      (part.isSome ↔ EthVersion.eth70 ≤ version) ∧
        item = withPart requestId part (Codec.toItem payload) := by
  constructor
  · intro h
    unfold readWithPart at h
    split at h
    · rename_i hv
      obtain ⟨⟨j, y⟩, hy, h⟩ := bind_ok_iff.mp h
      cases h
      refine ⟨?_, readEnvelope_eq_ok_iff.mp hy⟩
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      exact Nat.not_le_of_lt hv
    · rename_i hv
      obtain ⟨items, rfl, hlen, hrest⟩ := Item.fields_bind_eq_ok.mp h
      rcases items with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hlen
      obtain ⟨y, rfl, h₁⟩ := Item.field_bind_eq_ok.mp hrest
      obtain ⟨z, rfl, h₂⟩ := Item.field_bind_eq_ok.mp h₁
      obtain ⟨w, rfl, h₃⟩ := Item.field_bind_eq_ok.mp h₂
      cases h₃
      exact ⟨iff_of_true rfl (Nat.le_of_not_lt hv), rfl⟩
  · rintro ⟨hv, rfl⟩
    exact readWithPart_withPart requestId part payload hv

/-- A message has the form of a version. -/
def FitsVersion (version : EthVersion) : Message → Prop
  -- Status has the form of its version.
  | .status (.eth68 ..) => version = .eth68
  | .status (.eth69 ..) => version ≠ .eth68
  -- BlockRangeUpdate exists from eth/69 on.
  | .blockRangeUpdate _ => EthVersion.eth69 ≤ version
  -- An announcement has the form of its version.
  --
  -- It has as many types and sizes as hashes.
  | .newPooledTransactionHashes a@(.eth68 ..) => version < .eth72 ∧ a.lengthsAgree
  | .newPooledTransactionHashes a@(.eth72 ..) => version = .eth72 ∧ a.lengthsAgree
  -- The receipt messages carry their part from eth/70 on.
  | .getReceipts _ k _ => (k.isSome ↔ EthVersion.eth70 ≤ version)
  | .receipts _ b _ => (b.isSome ↔ EthVersion.eth70 ≤ version)
  -- The access list messages exist from eth/71 on.
  | .getBlockAccessLists .. | .blockAccessLists .. => EthVersion.eth71 ≤ version
  -- The cell messages exist from eth/72 on.
  | .getCells .. | .cells .. => EthVersion.eth72 ≤ version
  -- The other messages have one form at every version.
  | _ => True

/-- Each transaction, header or access list of a message keeps the bytes of its own encoding. -/
def EncodedItemsAgree (m : Message) : Prop :=
  ∀ e ∈ m.encodedItems, Serialization.Rlp.encode e.item = .ok e.bytes

/-- A message without transactions, headers or access lists keeps every encoding it holds. -/
private theorem encodedItemsAgree_of_nil {m : Message} (h : m.encodedItems = [] := by rfl) :
    m.EncodedItemsAgree := by
  simp [EncodedItemsAgree, h]

/-- The payload of an envelope that encodes as `data` is cut from `data` with its own encoding. -/
private theorem payloadEncodings_envelope {i : UInt64} {items : List Item} {data : ByteArray}
    (h : Serialization.Rlp.encode (envelope i (.list items)) = .ok data) :
    ∃ payload, Serialization.Rlp.encode (.list items) = .ok payload ∧
      payloadEncodings data = listEncodings payload :=
  payloadEncodings_of_encode h

/-- A message of the form of a version reads back from its ID and its item on that version.

Its transactions, headers and access lists must keep their own encodings.

And `data` must encode its item. -/
theorem ofItem_toItem {version : EthVersion} {m : Message} {data : ByteArray}
    (hm : m.FitsVersion version) (hk : m.EncodedItemsAgree)
    (hd : Serialization.Rlp.encode m.toItem = .ok data) :
    ofItem version m.id m.toItem data = .ok m := by
  cases m with
  | status s =>
    cases s with
    | eth68 v n td h g id =>
      subst hm
      simp [ofItem, Message.id, toItem, Status.ofItem_eth68, Functor.map, Except.map,
        Except.mapError]
    | eth69 v n g id r =>
      simp [ofItem, Message.id, toItem, Status.ofItem_eth69 hm, Functor.map, Except.map,
        Except.mapError]
  | blockRangeUpdate r =>
    have hm : EthVersion.eth69 ≤ version := hm
    simp [ofItem, Message.id, toItem, hm, LawfulCodec.ofItem_toItem, Functor.map, Except.map,
      Except.mapError]
  | newBlockHashes bs =>
    simp [ofItem, Message.id, toItem, LawfulCodec.ofItem_toItem, Functor.map, Except.map,
      Except.mapError]
  | transactions txs =>
    -- The encodings cut from `data` are those that the transactions keep.
    have hd : Serialization.Rlp.encode (.list (txs.map (·.item))) = .ok data := hd
    obtain ⟨encodings, hl, hz⟩ :=
      bind_ok_iff.mp ((zip_listEncodings_eq_ok_iff hd).mpr ⟨rfl, hk⟩)
    simp [ofItem, Message.id, toItem, list_eq_toItem (txs.map (·.item)),
      LawfulCodec.ofItem_toItem, hl, hz, bind, Except.bind, pure, Except.pure, Except.mapError]
  | getBlockHeaders i r =>
    simp [ofItem, Message.id, toItem, readEnvelope_envelope, Functor.map, Except.map,
      Except.mapError]
  | blockHeaders i hs =>
    -- The encodings cut from the payload are those that the headers keep.
    have hd : Serialization.Rlp.encode (envelope i (.list (hs.map (·.item)))) = .ok data := hd
    obtain ⟨payload, hp, hpe⟩ := payloadEncodings_envelope hd
    obtain ⟨encodings, hl, hz⟩ :=
      bind_ok_iff.mp ((zip_listEncodings_eq_ok_iff hp).mpr ⟨rfl, hk⟩)
    simp [ofItem, Message.id, toItem, list_eq_toItem (hs.map (·.item)), readEnvelope_envelope,
      hpe, hl, hz, bind, Except.bind, pure, Except.pure, Except.mapError]
  | getBlockBodies i hs =>
    simp [ofItem, Message.id, toItem, readEnvelope_envelope, Functor.map, Except.map,
      Except.mapError]
  | blockBodies i bs =>
    simp [ofItem, Message.id, toItem, list_eq_toItem bs, readEnvelope_envelope, Functor.map,
      Except.map, Except.mapError]
  | newBlock b td =>
    simp [ofItem, Message.id, toItem, Item.fields, Item.toItems, Item.field_toItem, bind,
      Except.bind, pure, Except.pure, Except.mapError]
  | newPooledTransactionHashes a =>
    cases a with
    | eth68 t sz h =>
      obtain ⟨hv, hl⟩ := hm
      simp [ofItem, Message.id, toItem, Announcement.ofItem_eth68 hv, hl, Except.mapError, bind,
        Except.bind, pure, Except.pure]
    | eth72 t sz h c =>
      obtain ⟨rfl, hl⟩ := hm
      simp [ofItem, Message.id, toItem, Announcement.ofItem_eth72, hl, Except.mapError, bind,
        Except.bind, pure, Except.pure]
  | getPooledTransactions i hs =>
    simp [ofItem, Message.id, toItem, readEnvelope_envelope, Functor.map, Except.map,
      Except.mapError]
  | pooledTransactions i txs =>
    -- The encodings cut from the payload are those that the transactions keep.
    have hd : Serialization.Rlp.encode (envelope i (.list (txs.map (·.item)))) = .ok data := hd
    obtain ⟨payload, hp, hpe⟩ := payloadEncodings_envelope hd
    obtain ⟨encodings, hl, hz⟩ :=
      bind_ok_iff.mp ((zip_listEncodings_eq_ok_iff hp).mpr ⟨rfl, hk⟩)
    simp [ofItem, Message.id, toItem, list_eq_toItem (txs.map (·.item)), readEnvelope_envelope,
      hpe, hl, hz, bind, Except.bind, pure, Except.pure, Except.mapError]
  | getReceipts i k hs =>
    simp [ofItem, Message.id, toItem, readWithPart_withPart i k hs hm, Functor.map, Except.map,
      Except.mapError]
  | receipts i b ls =>
    simp [ofItem, Message.id, toItem, lists_eq_toItem ls, readWithPart_withPart i b ls hm,
      Functor.map, Except.map, Except.mapError]
  | getBlockAccessLists i hs =>
    have hm : EthVersion.eth71 ≤ version := hm
    simp [ofItem, Message.id, toItem, hm, readEnvelope_envelope, Functor.map, Except.map,
      Except.mapError]
  | blockAccessLists i ls =>
    have hm : EthVersion.eth71 ≤ version := hm
    -- The encodings cut from the payload are those that the access lists keep.
    have hd : Serialization.Rlp.encode (envelope i (.list (ls.map (·.item)))) = .ok data := hd
    obtain ⟨payload, hp, hpe⟩ := payloadEncodings_envelope hd
    obtain ⟨encodings, hl, hz⟩ :=
      bind_ok_iff.mp ((zip_listEncodings_eq_ok_iff hp).mpr ⟨rfl, hk⟩)
    simp [ofItem, Message.id, toItem, hm, list_eq_toItem (ls.map (·.item)),
      readEnvelope_envelope, hpe, hl, hz, bind, Except.bind, pure, Except.pure, Except.mapError]
  | getCells i hs m =>
    have hm : EthVersion.eth72 ≤ version := hm
    have h71 : EthVersion.eth71 ≤ version := Nat.le_trans (by decide) hm
    simp [ofItem, Message.id, toItem, hm, h71, Item.fields, Item.toItems, Item.field_toItem,
      bind, Except.bind, pure, Except.pure, Except.mapError]
  | cells i hs gs m =>
    have hm : EthVersion.eth72 ≤ version := hm
    have h71 : EthVersion.eth71 ≤ version := Nat.le_trans (by decide) hm
    simp [ofItem, Message.id, toItem, hm, h71, Item.fields, Item.toItems, Item.field_toItem,
      bind, Except.bind, pure, Except.pure, Except.mapError]

/-- A message reads exactly from its own ID and its item, on a version that uses its form.

So the decoder takes no item with fields missing or added, and no message of another version.

It takes no announcement whose lists differ in length.

When `data` encodes the item, each transaction, header and access list keeps its own encoding.
-/
theorem ofItem_eq_ok_iff {version : EthVersion} {id : Nat} {item : Item} {data : ByteArray}
    {m : Message} (hd : Serialization.Rlp.encode item = .ok data) :
    ofItem version id item data = .ok m ↔
      id = m.id ∧ m.FitsVersion version ∧ item = m.toItem ∧ m.EncodedItemsAgree := by
  constructor
  · intro h
    unfold ofItem at h
    by_cases hc : id = STATUS_ID
    · rw [ite_eq_left hc] at h
      obtain ⟨s, hs, rfl⟩ := map_ok_iff.mp (mapError_ok_iff.mp h)
      obtain ⟨rfl, hv⟩ := Status.ofItem_eq_ok_iff.mp hs
      refine ⟨hc, ?_, rfl, encodedItemsAgree_of_nil⟩
      cases s <;> exact hv
    rw [ite_eq_right hc] at h
    by_cases hc : id = NEW_BLOCK_HASHES_ID
    · rw [ite_eq_left hc] at h
      obtain ⟨bs, hb, rfl⟩ := map_ok_iff.mp (mapError_ok_iff.mp h)
      exact ⟨hc, trivial, (Codec.ofItem_eq_ok_iff.mp hb).symm, encodedItemsAgree_of_nil⟩
    rw [ite_eq_right hc] at h
    by_cases hc : id = TRANSACTIONS_ID
    · rw [ite_eq_left hc] at h
      obtain ⟨txs, hb, h⟩ := bind_ok_iff.mp (mapError_ok_iff.mp h)
      obtain ⟨encodings, hl, h⟩ := bind_ok_iff.mp h
      obtain ⟨kept, hz, h⟩ := bind_ok_iff.mp h
      cases h
      obtain rfl := ((list_eq_toItem txs).trans (Codec.ofItem_eq_ok_iff.mp hb)).symm
      -- Each transaction is paired with its own encoding, cut from `data`.
      obtain ⟨rfl, hk⟩ :=
        (zip_listEncodings_eq_ok_iff (kept := kept) hd).mp (by simp [hl, bind, Except.bind, hz])
      exact ⟨hc, trivial, rfl, hk⟩
    rw [ite_eq_right hc] at h
    by_cases hc : id = GET_BLOCK_HEADERS_ID
    · rw [ite_eq_left hc] at h
      obtain ⟨⟨i, r⟩, hr, rfl⟩ := map_ok_iff.mp (mapError_ok_iff.mp h)
      exact ⟨hc, trivial, readEnvelope_eq_ok_iff.mp hr, encodedItemsAgree_of_nil⟩
    rw [ite_eq_right hc] at h
    by_cases hc : id = BLOCK_HEADERS_ID
    · rw [ite_eq_left hc] at h
      obtain ⟨⟨i, hs⟩, hr, h⟩ := bind_ok_iff.mp (mapError_ok_iff.mp h)
      obtain ⟨encodings, hl, h⟩ := bind_ok_iff.mp h
      obtain ⟨kept, hz, h⟩ := bind_ok_iff.mp h
      cases h
      obtain rfl : item = envelope i (.list hs) := by
        rw [list_eq_toItem hs]
        exact readEnvelope_eq_ok_iff.mp hr
      -- Each one is paired with its own encoding, cut from the payload.
      obtain ⟨payload, hp, hpe⟩ := payloadEncodings_envelope hd
      obtain ⟨rfl, hk⟩ :=
        (zip_listEncodings_eq_ok_iff (kept := kept) hp).mp
          (by simp [← hpe, hl, bind, Except.bind, hz])
      exact ⟨hc, trivial, rfl, hk⟩
    rw [ite_eq_right hc] at h
    by_cases hc : id = GET_BLOCK_BODIES_ID
    · rw [ite_eq_left hc] at h
      obtain ⟨⟨i, hs⟩, hr, rfl⟩ := map_ok_iff.mp (mapError_ok_iff.mp h)
      exact ⟨hc, trivial, readEnvelope_eq_ok_iff.mp hr, encodedItemsAgree_of_nil⟩
    rw [ite_eq_right hc] at h
    by_cases hc : id = BLOCK_BODIES_ID
    · rw [ite_eq_left hc] at h
      obtain ⟨⟨i, bs⟩, hr, rfl⟩ := map_ok_iff.mp (mapError_ok_iff.mp h)
      refine ⟨hc, trivial, ?_, encodedItemsAgree_of_nil⟩
      show item = envelope i (.list bs)
      rw [list_eq_toItem bs]
      exact readEnvelope_eq_ok_iff.mp hr
    rw [ite_eq_right hc] at h
    by_cases hc : id = NEW_BLOCK_ID
    · rw [ite_eq_left hc] at h
      obtain ⟨items, rfl, hlen, hrest⟩ := Item.fields_bind_eq_ok.mp (mapError_ok_iff.mp h)
      rcases items with _ | ⟨b, _ | ⟨td, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
      obtain ⟨n, rfl, h₁⟩ := Item.field_bind_eq_ok.mp hrest
      cases h₁
      exact ⟨hc, trivial, rfl, encodedItemsAgree_of_nil⟩
    rw [ite_eq_right hc] at h
    by_cases hc : id = NEW_POOLED_TRANSACTION_HASHES_ID
    · rw [ite_eq_left hc] at h
      obtain ⟨a, ha, h₁⟩ := bind_ok_iff.mp h
      obtain ⟨rfl, hv⟩ := Announcement.ofItem_eq_ok_iff.mp (mapError_ok_iff.mp ha)
      cases hl : a.lengthsAgree
      · cases a <;> simp [Announcement.lists, hl, throw, throwThe, MonadExceptOf.throw] at h₁
      · cases a <;> simp [hl, pure, Except.pure] at h₁ <;> subst h₁ <;>
          exact ⟨hc, ⟨hv, hl⟩, rfl, encodedItemsAgree_of_nil⟩
    rw [ite_eq_right hc] at h
    by_cases hc : id = GET_POOLED_TRANSACTIONS_ID
    · rw [ite_eq_left hc] at h
      obtain ⟨⟨i, hs⟩, hr, rfl⟩ := map_ok_iff.mp (mapError_ok_iff.mp h)
      exact ⟨hc, trivial, readEnvelope_eq_ok_iff.mp hr, encodedItemsAgree_of_nil⟩
    rw [ite_eq_right hc] at h
    by_cases hc : id = POOLED_TRANSACTIONS_ID
    · rw [ite_eq_left hc] at h
      obtain ⟨⟨i, txs⟩, hr, h⟩ := bind_ok_iff.mp (mapError_ok_iff.mp h)
      obtain ⟨encodings, hl, h⟩ := bind_ok_iff.mp h
      obtain ⟨kept, hz, h⟩ := bind_ok_iff.mp h
      cases h
      obtain rfl : item = envelope i (.list txs) := by
        rw [list_eq_toItem txs]
        exact readEnvelope_eq_ok_iff.mp hr
      -- Each one is paired with its own encoding, cut from the payload.
      obtain ⟨payload, hp, hpe⟩ := payloadEncodings_envelope hd
      obtain ⟨rfl, hk⟩ :=
        (zip_listEncodings_eq_ok_iff (kept := kept) hp).mp
          (by simp [← hpe, hl, bind, Except.bind, hz])
      exact ⟨hc, trivial, rfl, hk⟩
    rw [ite_eq_right hc] at h
    by_cases hc : id = GET_RECEIPTS_ID
    · rw [ite_eq_left hc] at h
      obtain ⟨⟨i, k, hs⟩, hr, rfl⟩ := map_ok_iff.mp (mapError_ok_iff.mp h)
      obtain ⟨hk, rfl⟩ := readWithPart_eq_ok_iff.mp hr
      exact ⟨hc, hk, rfl, encodedItemsAgree_of_nil⟩
    rw [ite_eq_right hc] at h
    by_cases hc : id = RECEIPTS_ID
    · rw [ite_eq_left hc] at h
      obtain ⟨⟨i, b, ls⟩, hr, rfl⟩ := map_ok_iff.mp (mapError_ok_iff.mp h)
      obtain ⟨hb, hi⟩ := readWithPart_eq_ok_iff.mp hr
      refine ⟨hc, hb, ?_, encodedItemsAgree_of_nil⟩
      show item = withPart i b (.list (ls.map .list))
      rw [lists_eq_toItem ls]
      exact hi
    rw [ite_eq_right hc] at h
    by_cases hc : id = GET_BLOCK_ACCESS_LISTS_ID ∧ EthVersion.eth71 ≤ version
    · rw [ite_eq_left hc] at h
      obtain ⟨⟨i, hs⟩, hr, rfl⟩ := map_ok_iff.mp (mapError_ok_iff.mp h)
      exact ⟨hc.1, hc.2, readEnvelope_eq_ok_iff.mp hr, encodedItemsAgree_of_nil⟩
    rw [ite_eq_right hc] at h
    by_cases hc : id = BLOCK_ACCESS_LISTS_ID ∧ EthVersion.eth71 ≤ version
    · rw [ite_eq_left hc] at h
      obtain ⟨⟨i, ls⟩, hr, h⟩ := bind_ok_iff.mp (mapError_ok_iff.mp h)
      obtain ⟨encodings, hl, h⟩ := bind_ok_iff.mp h
      obtain ⟨kept, hz, h⟩ := bind_ok_iff.mp h
      cases h
      obtain rfl : item = envelope i (.list ls) := by
        rw [list_eq_toItem ls]
        exact readEnvelope_eq_ok_iff.mp hr
      -- Each one is paired with its own encoding, cut from the payload.
      obtain ⟨payload, hp, hpe⟩ := payloadEncodings_envelope hd
      obtain ⟨rfl, hk⟩ :=
        (zip_listEncodings_eq_ok_iff (kept := kept) hp).mp
          (by simp [← hpe, hl, bind, Except.bind, hz])
      exact ⟨hc.1, hc.2, rfl, hk⟩
    rw [ite_eq_right hc] at h
    by_cases hc : id = GET_CELLS_ID ∧ EthVersion.eth72 ≤ version
    · rw [ite_eq_left hc] at h
      obtain ⟨items, rfl, hlen, hrest⟩ := Item.fields_bind_eq_ok.mp (mapError_ok_iff.mp h)
      rcases items with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hlen
      obtain ⟨i, rfl, h₁⟩ := Item.field_bind_eq_ok.mp hrest
      obtain ⟨hs, rfl, h₂⟩ := Item.field_bind_eq_ok.mp h₁
      obtain ⟨mask, rfl, h₃⟩ := Item.field_bind_eq_ok.mp h₂
      cases h₃
      exact ⟨hc.1, hc.2, rfl, encodedItemsAgree_of_nil⟩
    rw [ite_eq_right hc] at h
    by_cases hc : id = CELLS_ID ∧ EthVersion.eth72 ≤ version
    · rw [ite_eq_left hc] at h
      obtain ⟨items, rfl, hlen, hrest⟩ := Item.fields_bind_eq_ok.mp (mapError_ok_iff.mp h)
      rcases items with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp at hlen
      obtain ⟨i, rfl, h₁⟩ := Item.field_bind_eq_ok.mp hrest
      obtain ⟨hs, rfl, h₂⟩ := Item.field_bind_eq_ok.mp h₁
      obtain ⟨gs, rfl, h₃⟩ := Item.field_bind_eq_ok.mp h₂
      obtain ⟨mask, rfl, h₄⟩ := Item.field_bind_eq_ok.mp h₃
      cases h₄
      exact ⟨hc.1, hc.2, rfl, encodedItemsAgree_of_nil⟩
    rw [ite_eq_right hc] at h
    by_cases hc : id = BLOCK_RANGE_UPDATE_ID ∧ EthVersion.eth69 ≤ version
    · rw [ite_eq_left hc] at h
      obtain ⟨r, hr, rfl⟩ := map_ok_iff.mp (mapError_ok_iff.mp h)
      exact ⟨hc.1, hc.2, (Codec.ofItem_eq_ok_iff.mp hr).symm, encodedItemsAgree_of_nil⟩
    rw [ite_eq_right hc] at h
    cases h
  · rintro ⟨rfl, hm, rfl, hk⟩
    exact ofItem_toItem hm hk hd

/-- A message that the decoder reads from `data` encodes back to exactly `data`.

The RLP decoder takes only canonical input, and the message keeps its whole item. -/
theorem encode_of_decode {version : EthVersion} {id : Nat} {data : ByteArray} {m : Message}
    (h : decode version id data = .ok m) : m.encode = .ok data := by
  unfold decode at h
  cases hd : Serialization.Rlp.decode data with
  | error e => simp [hd, Except.mapError, bind, Except.bind] at h
  | ok item =>
    simp only [hd, Except.mapError, bind, Except.bind] at h
    obtain ⟨-, -, rfl, -⟩ := (ofItem_eq_ok_iff (encode_decode data _ hd)).mp h
    simp [encode, encode_decode data _ hd, Except.mapError]

/-- Each transaction, header or access list that the decoder reads keeps the bytes of its encoding.

So its hash reads those bytes, and no caller has to encode it again. -/
theorem encodedItemsAgree_of_decode {version : EthVersion} {id : Nat} {data : ByteArray}
    {m : Message}
    (h : decode version id data = .ok m) : m.EncodedItemsAgree := by
  unfold decode at h
  cases hd : Serialization.Rlp.decode data with
  | error e => simp [hd, Except.mapError, bind, Except.bind] at h
  | ok item =>
    simp only [hd, Except.mapError, bind, Except.bind] at h
    -- The data is the encoding of the item, so the reader pairs each one with its encoding.
    exact ((ofItem_eq_ok_iff (encode_decode data _ hd)).mp h).2.2.2

/-- A message of the form of a version reads back from its ID and the bytes of its encoding.

Its transactions, headers and access lists must keep the bytes of their own encodings. -/
theorem decode_encode {version : EthVersion} {m : Message} {data : ByteArray}
    (hm : m.FitsVersion version) (hk : m.EncodedItemsAgree) (h : m.encode = .ok data) :
    decode version m.id data = .ok m := by
  -- The encoder writes the RLP item of the message, so the RLP decoder reads that item back.
  have hd : Serialization.Rlp.encode m.toItem = .ok data := by
    unfold encode at h
    cases he : Serialization.Rlp.encode m.toItem <;> simp_all [Except.mapError]
  simp [decode, Serialization.Rlp.decode_encode _ _ hd, ofItem_toItem hm hk hd, Except.mapError,
    bind, Except.bind]

/-- Two messages of the form of a version, with one ID and one encoding, are the same message.

The transactions, headers and access lists of each must keep the bytes of their own encodings. -/
theorem eq_of_encode_eq {version : EthVersion} {m₁ m₂ : Message} {data : ByteArray}
    (hm₁ : m₁.FitsVersion version) (hk₁ : m₁.EncodedItemsAgree) (h₁ : m₁.encode = .ok data)
    (hm₂ : m₂.FitsVersion version) (hk₂ : m₂.EncodedItemsAgree) (h₂ : m₂.encode = .ok data)
    (hid : m₁.id = m₂.id) : m₁ = m₂ := by
  -- Both decode from the same ID and the same bytes, and decoding is a function.
  have e₂ := decode_encode hm₂ hk₂ h₂
  rw [← hid, decode_encode hm₁ hk₁ h₁] at e₂
  exact Except.ok.inj e₂

/-- eth/68 rejects BlockRangeUpdate, which eth/69 adds. -/
theorem ofItem_blockRangeUpdate_eth68 (item : Item) (data : ByteArray) :
    ofItem .eth68 BLOCK_RANGE_UPDATE_ID item data = .error (.unknownId BLOCK_RANGE_UPDATE_ID) := by
  have : ¬ EthVersion.eth69 ≤ .eth68 := by decide
  simp [ofItem, this]

/-- A reader refuses an announcement whose types and sizes are not as many as its hashes. -/
theorem ofItem_unequalLengths {version : EthVersion} {a : Announcement} (data : ByteArray)
    (hv : Announcement.ofItem version a.toItem = .ok a) (hl : a.lengthsAgree = false) :
    ofItem version NEW_POOLED_TRANSACTION_HASHES_ID a.toItem data
      = .error (.unequalLengths a.lists.1.size a.lists.2.1.length a.lists.2.2.length) := by
  simp [ofItem, hv, hl, Except.mapError, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- A version rejects every ID from `n` on as unknown exactly when its count of IDs is at most `n`.

So the count of IDs of a version is the first ID from which every ID is unknown to it. -/
theorem messageCount_le_iff_unknownId {version : EthVersion} {n : Nat} :
    version.messageCount ≤ n ↔
      ∀ id, n ≤ id → ∀ item data, ofItem version id item data = .error (.unknownId id) := by
  constructor
  · intro h id hid item data
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_trans h hid)
    cases version <;> simp +arith +decide [ofItem, EthVersion.messageCount]
  · intro h
    refine Nat.not_lt.mp fun hlt => ?_
    -- A message of the last ID, with an encoding, reads back, so its ID is known.
    have last (m : Message) (hm : m.FitsVersion version) (hid : m.id = version.messageCount - 1)
        (hk : m.EncodedItemsAgree) (hd : ∃ data, Serialization.Rlp.encode m.toItem = .ok data) :
        False := by
      obtain ⟨data, hd⟩ := hd
      have := h m.id (by omega) m.toItem data
      rw [ofItem_toItem hm hk hd] at this
      cases this
    cases version
    · exact last (.receipts 0 none []) (by simp +decide [FitsVersion]) rfl
        encodedItemsAgree_of_nil ⟨_, rfl⟩
    · exact last (.blockRangeUpdate ⟨0, 0, default⟩) (by simp +decide [FitsVersion]) rfl
        encodedItemsAgree_of_nil ⟨_, rfl⟩
    · exact last (.blockRangeUpdate ⟨0, 0, default⟩) (by simp +decide [FitsVersion]) rfl
        encodedItemsAgree_of_nil ⟨_, rfl⟩
    · exact last (.blockAccessLists 0 []) (by simp +decide [FitsVersion]) rfl
        encodedItemsAgree_of_nil ⟨_, rfl⟩
    · exact last (.cells 0 [] [] default) (by simp +decide [FitsVersion]) rfl
        encodedItemsAgree_of_nil ⟨_, rfl⟩

/-- A response that answers a request is a response with the request ID of the request. -/
theorem requestId_of_answers {request response : Message} (h : answers request response) :
    ∃ i, request.requestId? = some i ∧ response.requestId? = some i := by
  cases request <;> cases response <;> simp_all [answers, requestId?]

/-- Every response type answers its request type when it repeats the request ID. -/
theorem answers_of_requestId (i : UInt64) (r : HeaderRequest) (hs : List Encoded)
    (hashes : List Hash32) (bs : List Item) (txs : List Encoded) (k : Option Nat) (b : Option Bool)
    (ls : List (List Item)) :
    answers (getBlockHeaders i r) (blockHeaders i hs) ∧
      answers (getBlockBodies i hashes) (blockBodies i bs) ∧
      answers (getPooledTransactions i hashes) (pooledTransactions i txs) ∧
      answers (getReceipts i k hashes) (receipts i b ls) := by
  simp [answers]

/-- A response of headers that passes the check answers the request, with its request ID. -/
theorem answers_of_checkHeaderResponse {request response : Message}
    (h : checkHeaderResponse request response = .ok ()) : answers request response := by
  unfold checkHeaderResponse at h
  split at h
  · rename_i i r j hs
    by_cases hij : i = j
    · simp [answers, hij]
    · simp [hij, throw, throwThe, MonadExceptOf.throw] at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- A response of transactions that passes the check answers the request, with its request ID. -/
theorem answers_of_checkPooledResponse {request response : Message}
    (h : checkPooledResponse request response = .ok ()) : answers request response := by
  unfold checkPooledResponse at h
  split at h
  · rename_i i hs j txs
    by_cases hij : i = j
    · simp [answers, hij]
    · simp [hij, throw, throwThe, MonadExceptOf.throw] at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- A response passes the check of cells exactly when two conditions hold.

The request is GetCells, and the response is Cells with its request ID.

The cells of the response pass the check against the hashes and the bitmap of the request.

That check also reads the number of blobs of each transaction, which the caller gives. -/
theorem checkCellsResponse_eq_ok_iff {blobs : List Nat} {request response : Message} :
    checkCellsResponse blobs request response = .ok () ↔
      ∃ i requested requestMask hashes groups mask,
        request = getCells i requested requestMask ∧ response = cells i hashes groups mask ∧
          checkCells requested requestMask blobs hashes groups mask = .ok () := by
  unfold checkCellsResponse
  split
  · rename_i i requested requestMask j hashes groups mask
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, getCells.injEq, cells.injEq]
      constructor
      · intro h
        exact ⟨i, requested, requestMask, hashes, groups, mask, ⟨rfl, rfl, rfl⟩,
          ⟨rfl, rfl, rfl, rfl⟩, h⟩
      · rintro ⟨_, _, _, _, _, _, ⟨rfl, rfl, rfl⟩, ⟨-, rfl, rfl, rfl⟩, h⟩
        exact h
    · simp only [hij, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, getCells.injEq,
        cells.injEq]
      constructor
      · intro h
        nomatch h
      · rintro ⟨_, _, _, _, _, _, ⟨rfl, -, -⟩, ⟨h, -⟩, -⟩
        exact absurd h.symm hij
  · rename_i hne
    simp only [throw, throwThe, MonadExceptOf.throw]
    constructor
    · intro h
      nomatch h
    · rintro ⟨i, requested, requestMask, hashes, groups, mask, rfl, rfl, -⟩
      exact absurd rfl (hne i requested requestMask i hashes groups mask rfl)

/-- A response passes the check of access lists exactly when three conditions hold. -/
theorem accessListsResponse_eq_true_iff {expected : List Hash32} {request response : Message} :
    -- The response passes the check against the request and the expected hashes.
    accessListsResponse expected request response = true ↔
      -- The request is GetBlockAccessLists.
      ∃ i hashes lists, request = getBlockAccessLists i hashes ∧
        -- The response is BlockAccessLists with its request ID.
        response = blockAccessLists i lists ∧
        -- It has at most as many entries as expected hashes.
        lists.length ≤ expected.length ∧
          -- Each entry with an expected hash at its position meets one of two conditions.
          ∀ (k : Nat) (hk : k < lists.length) (he : k < expected.length),
            -- The entry is the empty string.
            lists[k].item = .bytes .empty ∨
              -- Or the bytes the entry was read from hash to the expected hash there.
              Cryptography.Hash.Keccak.keccak256 lists[k].bytes = expected[k] := by
  unfold accessListsResponse
  split
  · rename_i i hashes j lists
    simp only [Bool.and_eq_true, beq_iff_eq, accessListsAnswer_eq_true_iff,
      getBlockAccessLists.injEq, blockAccessLists.injEq]
    constructor
    · rintro ⟨rfl, hlen, H⟩
      exact ⟨i, hashes, lists, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hlen, H⟩
    · rintro ⟨_, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hlen, H⟩
      exact ⟨rfl, hlen, H⟩
  · rename_i hne
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    rintro i hashes lists rfl rfl
    exact absurd rfl (hne i hashes i lists rfl)

/-- An eth/71 reply passes exactly when its ID and entries match the request and local headers. -/
theorem checkAccessListsResponse_eq_true_iff
    -- The local headers and the decoded messages.
    {headers : List (Blocks.Header .glamsterdam)} {request response : Message} :
    -- The receiver accepts the reply.
    checkAccessListsResponse headers request response = true ↔
      -- The request names these block hashes.
      ∃ i hashes lists, request = getBlockAccessLists i hashes ∧
        -- The reply repeats the ID.
        response = blockAccessLists i lists ∧
        -- Its entries match the headers of the requested blocks.
        AccessListsMatch headers hashes lists := by
  unfold checkAccessListsResponse
  split
  · rename_i id requested
    simp only [Bool.and_eq_true, accessListsResponse_eq_true_iff, accessListsMatch_iff,
      accessListsAnswer_eq_true_iff, getBlockAccessLists.injEq]
    constructor
    · rintro ⟨matched, _, _, lists, ⟨rfl, rfl⟩, rfl, checked⟩
      exact ⟨id, requested, lists, ⟨rfl, rfl⟩, rfl, matched, checked⟩
    · rintro ⟨_, _, lists, ⟨rfl, rfl⟩, rfl, matched, checked⟩
      exact ⟨matched, id, requested, lists, ⟨rfl, rfl⟩, rfl, checked⟩
  · rename_i other
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    rintro i hashes lists rfl
    exact (other i hashes rfl).elim

/-- A Receipts answer passes exactly when it repeats the request ID and its lists obey the rule. -/
theorem receiptsResponse_eq_true_iff {version : EthVersion}
    -- Take `stored`, the receipt lists that the node holds by block hash, and the message fields.
    {stored : Hash32 → Option (List Item)} {i j : UInt64} {firstIndex : Option Nat}
    {hashes : List Hash32} {lastIncomplete : Option Bool} {lists : List (List Item)} :
    -- The Receipts answer passes for the GetReceipts request.
    receiptsResponse version stored (getReceipts i firstIndex hashes)
        (receipts j lastIncomplete lists) = true ↔
      -- The answer repeats the request ID.
      i = j ∧
        -- Its lists follow the rule, with first index 0 and a clear flag by default.
        servesReceipts version stored (firstIndex.getD 0) hashes (lastIncomplete.getD false)
          lists = true ∧
        -- A set flag needs the message with its last list complete to overflow 10 MiB.
        (lastIncomplete.getD false = true →
          overflows (receipts j (some false)
            (serveReceipts stored (firstIndex.getD 0) (hashes.take lists.length))) = true) := by
  simp only [receiptsResponse, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
    and_assoc]
  cases lastIncomplete.getD false <;> simp

/-- A set flag fails when the message with the last list complete fits in 10 MiB. -/
theorem receiptsResponse_of_fits {version : EthVersion} {stored : Hash32 → Option (List Item)}
    -- Take the fields of both messages and the bytes `data`.
    {i j : UInt64} {firstIndex : Option Nat} {hashes : List Hash32} {lists : List (List Item)}
    {data : ByteArray}
    -- The message with the last list complete, for the blocks the answer covers, encodes to `data`.
    (encoded : (receipts j (some false)
      (serveReceipts stored (firstIndex.getD 0) (hashes.take lists.length))).encode = .ok data)
    -- That encoding is at most 10 MiB.
    (fits : data.size ≤ RECEIPTS_SIZE_LIMIT) :
    -- The answer with the flag set fails the check.
    receiptsResponse version stored (getReceipts i firstIndex hashes)
      (receipts j (some true) lists) = false := by
  rw [Bool.eq_false_iff]
  intro h
  have hover := (receiptsResponse_eq_true_iff.mp h).2.2 rfl
  simp only [overflows, encoded, decide_eq_true_eq] at hover
  omega

/-- From eth/70, the complete answer with the flag clear passes, and so does each of its prefixes.
-/
theorem receiptsResponse_serveReceipts {version : EthVersion} (hv : .eth70 ≤ version)
    {stored : Hash32 → Option (List Item)} {i : UInt64} {firstIndex : Nat}
    {hashes : List Hash32} {lists : List (List Item)}
    (prefix_ : lists <+: serveReceipts stored firstIndex hashes) :
    receiptsResponse version stored (getReceipts i (some firstIndex) hashes)
      (receipts i (some false) lists) = true :=
  receiptsResponse_eq_true_iff.mpr ⟨rfl, (servesReceipts_false_iff hv).mpr prefix_, nofun⟩

section BoundedReceipts

variable {stored : Hash32 → Option (List Item)} {i : UInt64} {firstIndex : Nat}
  {hashes : List Hash32}

private theorem fits_iff {m : Message} :
    overflows m = false ↔ ∃ data, m.encode = .ok data ∧ data.size ≤ RECEIPTS_SIZE_LIMIT := by
  unfold overflows
  cases m.encode <;> simp

private theorem empty_receipts_fit (i : UInt64) {lists : List (List Item)}
    (empty : lists = [] ∨ lists = [[]]) :
    overflows (receipts i (some false) lists) = false := by
  -- Bound the three fields by the scalar bound for a 256-bit word.
  have small : ∀ x ∈ [Item.scalar i.toNat, Item.scalar 0, Item.list (lists.map .list)],
      ∃ e, Serialization.Rlp.encode x = .ok e ∧ e.size ≤ 33 := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact encode_scalar_exists_ok _ (by have := i.toNat_lt; omega)
    · exact encode_scalar_exists_ok _ (by decide)
    · rcases empty with rfl | rfl
      · exact ⟨⟨#[0xc0]⟩, rfl, by decide⟩
      · exact ⟨⟨#[0xc1, 0xc0]⟩, rfl, by decide⟩
  obtain ⟨data, encoded, bound⟩ := encode_list_exists_ok_of_size_le 33 _ small (by simp)
  refine fits_iff.mpr ⟨data, ?_, Nat.le_trans bound (by simp [RECEIPTS_SIZE_LIMIT])⟩
  exact congrArg (Except.mapError EthError.rlp) encoded

/-- A receipt that encodes to at most 2 MiB fits alone in an eth/70 answer with any request ID. -/
theorem overflows_receipts_singleton_eq_false (i : UInt64) {x : Item} {e : ByteArray}
    -- The receipt encodes to `e`.
    (encoded : Serialization.Rlp.encode x = .ok e)
    -- That encoding takes at most 2 MiB.
    (size : e.size ≤ 2 ^ 21) :
    -- The answer with only that receipt and the ID `i`, flag clear, stays within 10 MiB.
    overflows (receipts i (some false) [[x]]) = false := by
  -- Each of the block list and the list of blocks adds at most nine bytes of RLP prefix.
  obtain ⟨block, hb, sb⟩ := encode_list_exists_ok_of_size_le (2 ^ 21) [x]
    (by simp only [List.mem_singleton, forall_eq]; exact ⟨e, encoded, size⟩) (by simp)
  obtain ⟨lists, hl, sl⟩ := encode_list_exists_ok_of_size_le (2 ^ 21 + 9) [.list [x]]
    (by simp only [List.mem_singleton, forall_eq]; exact ⟨block, hb, by simpa using sb⟩)
    (by simp)
  -- Even charging all three fields the bound for the largest leaves room for the outer list.
  have fields : ∀ y ∈ [Item.scalar i.toNat, Item.scalar 0, Item.list [.list [x]]],
      ∃ b, Serialization.Rlp.encode y = .ok b ∧ b.size ≤ 2 ^ 21 + 18 := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · obtain ⟨b, h, s⟩ := encode_scalar_exists_ok i.toNat (by have := i.toNat_lt; omega)
      exact ⟨b, h, by omega⟩
    · obtain ⟨b, h, s⟩ := encode_scalar_exists_ok 0 (by decide)
      exact ⟨b, h, by omega⟩
    · exact ⟨lists, hl, by simpa using sl⟩
  obtain ⟨data, h, s⟩ := encode_list_exists_ok_of_size_le _ _ fields (by simp)
  exact fits_iff.mpr ⟨data, congrArg (Except.mapError EthError.rlp) h,
    Nat.le_trans s (by simp [RECEIPTS_SIZE_LIMIT])⟩

private theorem overflows_receipts_flag (i : UInt64) (lists : List (List Item)) :
    overflows (receipts i (some true) lists) = overflows (receipts i (some false) lists) := by
  -- RLP gives both 0 and 1 one byte, so even the enclosing length prefix stays the same.
  have same :
      (Serialization.Rlp.encode (receipts i (some true) lists).toItem).map ByteArray.size =
      (Serialization.Rlp.encode (receipts i (some false) lists).toItem).map ByteArray.size := by
    simp only [toItem, withPart]
    apply encode_list_size_congr
    rfl
  unfold overflows encode
  cases h : Serialization.Rlp.encode (receipts i (some true) lists).toItem <;>
    cases h' : Serialization.Rlp.encode (receipts i (some false) lists).toItem <;>
    simp [h, h', Except.map, Except.mapError] at same ⊢
  rw [same]

/-- A complete answer that encodes to at most 10 MiB goes out whole with the flag clear. -/
theorem boundedReceipts_of_fits {data : ByteArray}
    (encoded : (receipts i (some false) (serveReceipts stored firstIndex hashes)).encode = .ok data)
    (fits : data.size ≤ RECEIPTS_SIZE_LIMIT) :
    boundedReceipts stored i firstIndex hashes =
      receipts i (some false) (serveReceipts stored firstIndex hashes) := by
  simp only [boundedReceipts, fits_iff.mpr ⟨data, encoded, fits⟩, Bool.false_eq_true, ↓reduceIte]

-- Either stop between blocks or cut the final list at a nonempty proper prefix.
private theorem boundedReceipts_cases (stored : Hash32 → Option (List Item)) (i : UInt64)
    (firstIndex : Nat) (hashes : List Hash32) :
    -- The complete lists that the request asks for.
    let wanted := serveReceipts stored firstIndex hashes
    -- The bounded answer to the request.
    let answer := boundedReceipts stored i firstIndex hashes
    -- Test the message with the flag clear.
    let tooLarge := fun lists => overflows (receipts i (some false) lists)
    -- A clear flag leaves only whole lists outstanding.
    (∃ before rest, answer = receipts i (some false) before ∧
      -- The lists sent are a prefix of the complete lists, and they fit.
      wanted = before ++ rest ∧ tooLarge before = false ∧
      -- Even the next block, cut to its first receipt, would exceed the limit.
      ∀ next tail, rest = next :: tail → tooLarge (before ++ [next.take 1]) = true) ∨
    -- A set flag leaves a nonempty tail in the last block.
    (∃ before part missing rest, answer = receipts i (some true) (before ++ [part]) ∧
      wanted = before ++ (part ++ missing) :: rest ∧ part ≠ [] ∧ missing ≠ [] ∧
      -- The part fits and the complete list would overflow.
      tooLarge (before ++ [part]) = false ∧ tooLarge (before ++ [part ++ missing]) = true ∧
      -- Even the first missing receipt would take the part past the limit.
      ∀ y ys, missing = y :: ys → tooLarge (before ++ [part ++ [y]]) = true) := by
  intro wanted answer tooLarge
  by_cases large : tooLarge wanted = true
  · have ne : wanted ≠ [] := by
      intro he
      rw [he] at large
      exact Bool.noConfusion ((empty_receipts_fit i (.inl rfl)).symm.trans large)
    -- Locate the block that would take the answer past the limit.
    have blocks := splitReceiptPrefix_spec (tooLarge := tooLarge) (before := []) (rest := wanted)
      (.inl rfl) (by simpa using large)
    generalize splitBlocks : splitReceiptPrefix tooLarge [] wanted = pair at blocks
    obtain ⟨before, rest⟩ := pair
    obtain ⟨eq, fit, next⟩ := blocks
    obtain ⟨last, tail, rfl, overflow⟩ := next ne
    rw [List.nil_append] at eq
    have small : tooLarge before = false := fit.elim
      (fun h => h.symm ▸ empty_receipts_fit i (.inl rfl)) (fun h => h)
    -- Inside this block the empty prefix need not fit, so keep the whole blocks as fallback.
    let over := fun p => tooLarge (before ++ [p])
    have items := splitReceiptPrefix_spec (tooLarge := over) (before := []) (rest := last)
      (.inl rfl) (by simpa using overflow)
    generalize splitItems : splitReceiptPrefix over [] last = pair at items
    obtain ⟨part, missing⟩ := pair
    obtain ⟨full, fits, more⟩ := items
    rw [List.nil_append] at full
    have out : answer = if part.isEmpty then receipts i (some false) before
        else receipts i (some true) (before ++ [part]) := by
      unfold answer boundedReceipts
      dsimp only
      rw [ite_eq_left large, splitBlocks]
      dsimp only
      rw [splitItems]
    by_cases empty : part = []
    · subst part
      refine .inl ⟨before, last :: tail, by simpa using out, eq, small, ?_⟩
      rintro next tail' h
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      cases last with
      | nil => simpa using overflow
      | cons x xs =>
        obtain ⟨y, ys, hy, big⟩ := more (by simp)
        simp only [List.nil_append, hy, List.cons.injEq] at full
        simpa [full.1] using big
    · have lastNe : last ≠ [] := by simp [full, empty]
      obtain ⟨x, xs, hx, big⟩ := more lastNe
      refine .inr ⟨before, part, missing, tail, by simpa [empty] using out, full ▸ eq,
        empty, by simp [hx], fits.resolve_left empty, full ▸ overflow, ?_⟩
      rintro y ys rfl
      obtain ⟨rfl, rfl⟩ := List.cons.inj hx
      exact big
  · refine .inl ⟨wanted, [], ?_, by simp, Bool.eq_false_iff.mpr large, by simp⟩
    unfold answer boundedReceipts
    dsimp only
    rw [ite_eq_right large]

/-- The answer encodes successfully in at most 10 MiB. -/
theorem encode_boundedReceipts (stored : Hash32 → Option (List Item)) (i : UInt64)
    (firstIndex : Nat) (hashes : List Hash32) :
    ∃ data, (boundedReceipts stored i firstIndex hashes).encode = .ok data ∧
      data.size ≤ RECEIPTS_SIZE_LIMIT := by
  apply fits_iff.mp
  rcases boundedReceipts_cases stored i firstIndex hashes with
    ⟨_, _, out, _, fits, _⟩ | ⟨_, _, _, _, out, _, _, _, fits, _⟩
  · rw [out]
    exact fits
  · rw [out, overflows_receipts_flag]
    exact fits

/-- From eth/70 the bounded answer passes the whole-message rule for this request. -/
theorem receiptsResponse_boundedReceipts {version : EthVersion} (hv : .eth70 ≤ version)
    (stored : Hash32 → Option (List Item)) (i : UInt64) (firstIndex : Nat) (hashes : List Hash32) :
    receiptsResponse version stored (getReceipts i (some firstIndex) hashes)
      (boundedReceipts stored i firstIndex hashes) = true := by
  rcases boundedReceipts_cases stored i firstIndex hashes with
    ⟨_, rest, out, eq, _⟩ | ⟨before, part, missing, rest, out, eq, _, ne, _, over, _⟩
  · rw [out]
    exact receiptsResponse_serveReceipts hv ⟨rest, eq.symm⟩
  · rw [out]
    refine receiptsResponse_eq_true_iff.mpr ⟨rfl, (servesReceipts_true_iff hv).mpr
      ⟨before, part, missing, rfl, ne, rest, by simpa using eq.symm⟩, fun _ => ?_⟩
    -- Complete only the last list, without charging later blocks to this response.
    simp only [Option.getD_some, serveReceipts_take, eq, List.length_append, List.length_cons,
      List.length_nil, List.take_length_add_append, List.take_succ_cons, List.take_zero]
    exact over

/-- If the next receipt fits in a fresh answer, that answer starts with it. -/
theorem boundedReceipts_progress {x : Item} {xs : List Item} {rest : List (List Item)}
    -- The first requested suffix starts with this receipt.
    (wanted : serveReceipts stored firstIndex hashes = (x :: xs) :: rest)
    -- The receipt fits with all three fields of the response.
    (fits : overflows (receipts i (some false) [[x]]) = false) :
    -- The answer sends at least this receipt of the first block.
    ∃ flag part lists, boundedReceipts stored i firstIndex hashes =
      receipts i (some flag) ((x :: part) :: lists) := by
  rcases boundedReceipts_cases stored i firstIndex hashes with
    ⟨before, tail, out, eq, _, next⟩ | ⟨before, part, missing, tail, out, eq, ne, _⟩
  · rw [wanted] at eq
    cases before with
    | nil =>
      -- Stopping before the first list would mean even its first receipt was too large.
      have h := next (x :: xs) rest eq.symm
      simp [fits] at h
    | cons list lists =>
      rw [List.cons_append] at eq
      exact ⟨false, xs, lists, by rw [out, (List.cons.inj eq).1]⟩
  · rw [wanted] at eq
    cases before with
    | nil =>
      cases part with
      | nil => contradiction
      | cons y ys =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at eq
        exact ⟨true, ys, [], by rw [out, eq.1.1]; rfl⟩
    | cons list lists =>
      rw [List.cons_append] at eq
      exact ⟨true, xs, lists ++ [part], by rw [out, (List.cons.inj eq).1]; rfl⟩

/-- A flagged response sends at least one receipt of its last block. -/
theorem boundedReceipts_part_ne_nil {before : List (List Item)} {part : List Item}
    -- The response ends with a partial list after zero or more whole blocks.
    (out : boundedReceipts stored i firstIndex hashes =
      receipts i (some true) (before ++ [part])) :
    -- So the next index advances by a positive number of receipts.
    part ≠ [] := by
  rcases boundedReceipts_cases stored i firstIndex hashes with
    ⟨_, _, clear, _⟩ | ⟨_, _, _, _, cut, _, nonempty, _⟩
  · simp [out] at clear
  · rw [out] at cut
    obtain ⟨-, rfl⟩ := List.append_singleton_inj.mp (Message.receipts.inj cut).2.2
    exact nonempty

/-- A flagged response leaves exactly the missing receipts for the next request. -/
theorem boundedReceipts_resume {before : List (List Item)} {part : List Item}
    -- The response ends with a partial list after zero or more whole blocks.
    (out : boundedReceipts stored i firstIndex hashes =
      receipts i (some true) (before ++ [part])) :
    -- The missing tail is nonempty.
    ∃ missing rest, missing ≠ [] ∧
      -- Joining that tail to the part recovers the requested suffix with all later blocks.
      serveReceipts stored firstIndex hashes = before ++ (part ++ missing) :: rest ∧
      -- The next request starts with that very tail.
      serveReceipts stored ((if before.isEmpty then firstIndex else 0) + part.length)
        (hashes.drop before.length) = missing :: rest := by
  rcases boundedReceipts_cases stored i firstIndex hashes with
    ⟨_, _, clear, _⟩ | ⟨_, _, missing, rest, cut, eq, _, ne, _⟩
  · simp [out] at clear
  · rw [out] at cut
    obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp (Message.receipts.inj cut).2.2
    exact ⟨missing, rest, ne, eq, serveReceipts_resume eq⟩

/-- A clear-flag answer stops before a block only when its first receipt alone does not fit.

For a block with no receipts, the test adds its empty list. -/
theorem boundedReceipts_stop {before rest : List (List Item)} {next : List Item}
    -- The answer sends whole lists with the flag clear.
    (out : boundedReceipts stored i firstIndex hashes = receipts i (some false) before)
    -- A requested list follows the lists sent.
    (wanted : serveReceipts stored firstIndex hashes = before ++ next :: rest) :
    -- Adding that list, cut to its first receipt, would take the answer past 10 MiB.
    overflows (receipts i (some false) (before ++ [next.take 1])) = true := by
  rcases boundedReceipts_cases stored i firstIndex hashes with
    ⟨sent, tail, clear, eq, _, stop⟩ | ⟨_, _, _, _, cut, _⟩
  · rw [out] at clear
    obtain rfl := (Message.receipts.inj clear).2.2
    rw [wanted] at eq
    exact stop next rest (List.append_cancel_left eq).symm
  · simp [out] at cut

/-- A cut list stops only where its first missing receipt would not fit. -/
theorem boundedReceipts_cut {before : List (List Item)} {part : List Item}
    {y : Item} {ys : List Item} {rest : List (List Item)}
    -- The answer ends with a partial list and the flag set.
    (out : boundedReceipts stored i firstIndex hashes = receipts i (some true) (before ++ [part]))
    -- The complete list continues with the receipt `y`.
    (wanted : serveReceipts stored firstIndex hashes = before ++ (part ++ y :: ys) :: rest) :
    -- Adding that receipt to the part would take the answer past 10 MiB.
    overflows (receipts i (some false) (before ++ [part ++ [y]])) = true := by
  rcases boundedReceipts_cases stored i firstIndex hashes with
    ⟨_, _, clear, _⟩ | ⟨sent, cutPart, missing, tail, cut, eq, _, _, _, _, next⟩
  · simp [out] at clear
  · rw [out] at cut
    obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp (Message.receipts.inj cut).2.2
    rw [wanted] at eq
    obtain ⟨list, -⟩ := List.cons.inj (List.append_cancel_left eq)
    exact next y ys (List.append_cancel_left list).symm

/-- Repeated requests for a stored block recover its suffix if each next receipt fits alone. -/
theorem boundedReceipts_reconstruct {firstIndex : Nat} {hash : Hash32} {full : List Item}
    -- The node keeps the same receipts throughout.
    (available : stored hash = some full)
    -- The caller chooses a request ID at each starting index.
    (idAt : Nat → UInt64)
    -- Each remaining receipt fits with the ID for its index.
    (fits : ∀ n x, firstIndex ≤ n → full[n]? = some x →
      overflows (receipts (idAt n) (some false) [[x]]) = false) :
    -- The finite sequence of parts and the final list recover exactly the requested receipts.
    ∃ (parts : List (List Item)) (last : List Item), parts.flatten ++ last = full.drop firstIndex ∧
      -- Each flagged response sends a nonempty part at the index after all earlier parts.
      (∀ left part right, parts = left ++ part :: right →
        let n := firstIndex + left.flatten.length
        part ≠ [] ∧
        -- The answer is exactly this part with the flag set.
        boundedReceipts stored (idAt n) n [hash] = receipts (idAt n) (some true) [part]) ∧
      -- The last response has the flag clear.
      (let n := firstIndex + parts.flatten.length
       boundedReceipts stored (idAt n) n [hash] = receipts (idAt n) (some false) [last]) := by
  have wanted : serveReceipts stored firstIndex [hash] = [full.drop firstIndex] := by
    simp [serveReceipts, available]
  rcases boundedReceipts_cases stored (idAt firstIndex) firstIndex [hash] with
    ⟨before, rest, out, eq, small, next⟩ | ⟨before, part, missing, rest, out, eq, ne, _⟩
  · rw [wanted] at eq
    rcases List.singleton_eq_append_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- An empty answer would omit a receipt that fits, or omit an empty block.
      cases h : full.drop firstIndex with
      | nil =>
        have over : overflows (receipts (idAt firstIndex) (some false)
            (serveReceipts stored firstIndex [hash])) = false :=
          empty_receipts_fit _ (.inr (by rw [wanted, h]))
        obtain ⟨_, enc, le⟩ := fits_iff.mp over
        rw [boundedReceipts_of_fits enc le, wanted] at out
        cases out
      | cons x xs =>
        have hx : full[firstIndex]? = some x := by
          rw [← Nat.add_zero firstIndex, ← List.getElem?_drop, h]; rfl
        have big := next (x :: xs) [] (by rw [h])
        simp [fits _ _ (Nat.le_refl _) hx] at big
    · exact ⟨[], full.drop firstIndex, by simp, by simp, by simpa using out⟩
  · -- A single requested hash leaves no blocks before or after the cut.
    rw [wanted] at eq
    simp only [List.singleton_eq_append_iff, List.cons.injEq, List.cons_ne_nil,
      and_false, or_false] at eq
    obtain ⟨rfl, suffix, rfl⟩ := eq
    have tail : full.drop (firstIndex + part.length) = missing := by
      rw [← List.drop_drop, ← suffix, List.drop_left]
    obtain ⟨parts, last, join, steps, done⟩ :=
      boundedReceipts_reconstruct (firstIndex := firstIndex + part.length) available idAt
        (fun n x hn => fits n x (by omega))
    refine ⟨part :: parts, last, ?_, ?_, ?_⟩
    · rw [List.flatten_cons, List.append_assoc, join, tail, suffix]
    · intro left p right split
      cases left with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj split
        exact ⟨ne, by simpa using out⟩
      | cons p0 left =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj split
        simpa [Nat.add_assoc] using steps left p right rfl
    · simpa [Nat.add_assoc] using done
termination_by (full.drop firstIndex).length
decreasing_by
  rw [tail, ← suffix, List.length_append]
  have := List.length_pos_iff.mpr ne
  omega

end BoundedReceipts


section CutBarrier

open EthLib.Serialization.Rlp

/-- A shorter item encoding and tail encoding give a shorter joined RLP encoding. -/
private theorem joinEncodings_cons_size_le {x y : Item} {xs ys : List Item}
    (head : ∀ b, Serialization.Rlp.encode y = .ok b →
      ∃ a, Serialization.Rlp.encode x = .ok a ∧ a.size ≤ b.size)
    (tail : ∀ b, joinEncodings ys = .ok b → ∃ a, joinEncodings xs = .ok a ∧ a.size ≤ b.size)
    (b : ByteArray) (ok : joinEncodings (y :: ys) = .ok b) :
    ∃ a, joinEncodings (x :: xs) = .ok a ∧ a.size ≤ b.size := by
  obtain ⟨c, d, hc, hd, rfl⟩ := joinEncodings_cons_ok _ _ _ ok
  obtain ⟨p, hp, lp⟩ := head c hc
  obtain ⟨q, hq, lq⟩ := tail d hd
  refine ⟨p ++ q, ?_, by simpa only [ByteArray.size_append] using Nat.add_le_add lp lq⟩
  rw [joinEncodings_cons, hp, hq]
  rfl

/-- A shorter joined payload gives a shorter RLP list encoding. -/
private theorem encode_list_size_le {xs ys : List Item}
    (sub : ∀ b, joinEncodings ys = .ok b → ∃ a, joinEncodings xs = .ok a ∧ a.size ≤ b.size)
    (b : ByteArray) (ok : Serialization.Rlp.encode (.list ys) = .ok b) :
    ∃ a, Serialization.Rlp.encode (.list xs) = .ok a ∧ a.size ≤ b.size := by
  obtain ⟨large, _, big, _, _⟩ := encode_list_ok _ _ ok
  obtain ⟨small, little, le⟩ := sub large big
  have fits := (encode_list_succeeds_iff _ _ big).mp ⟨b, ok⟩
  obtain ⟨a, ha⟩ := (encode_list_succeeds_iff _ _ little).mpr (Nat.lt_of_le_of_lt le fits)
  refine ⟨a, ha, ?_⟩
  rw [encode_list_size _ _ _ little ha, encode_list_size _ _ _ big ok]
  have width := ByteOrder.byteLength_le_of_lt
    (Nat.lt_of_le_of_lt le (ByteOrder.lt_byteLength large.size))
  split <;> split <;> omega

/-- Any prefix of a list of RLP items has a no-larger joined encoding. -/
private theorem joinEncodings_prefix_size_le {xs ys : List Item} (sub : xs <+: ys)
    (b : ByteArray) (ok : joinEncodings ys = .ok b) :
    ∃ a, joinEncodings xs = .ok a ∧ a.size ≤ b.size := by
  obtain ⟨zs, rfl⟩ := sub
  induction xs generalizing b with
  | nil => exact ⟨ByteArray.empty, rfl, Nat.zero_le _⟩
  | cons x xs ih => exact joinEncodings_cons_size_le (fun c h => ⟨c, h, Nat.le_refl _⟩) ih b ok

/-- Encoding `false` as an RLP boolean is never longer than encoding any boolean. -/
private theorem encode_false_size_le (flag : Bool) (b : ByteArray)
    (ok : Serialization.Rlp.encode (Codec.toItem flag) = .ok b) :
    ∃ a, Serialization.Rlp.encode (Codec.toItem false) = .ok a ∧ a.size ≤ b.size := by
  cases flag
  · exact ⟨b, ok, Nat.le_refl _⟩
  have h : Serialization.Rlp.encode (Codec.toItem true) = .ok ⟨#[1]⟩ := by rfl
  rw [h] at ok
  cases ok
  exact ⟨⟨#[128]⟩, by rfl, by decide⟩

/-- A fitting receipt reply cannot extend an overflowing reply whose request ID is at most as long. -/
private theorem overflows_false_of_prefix {i j : UInt64} {x y : ByteArray} {flag : Bool}
    {xs ys : List (List Item)}
    (left : Serialization.Rlp.encode (Codec.toItem i) = .ok x)
    (right : Serialization.Rlp.encode (Codec.toItem j) = .ok y)
    (width : x.size ≤ y.size)
    (large : overflows (receipts i (some false) xs) = true)
    (fits : overflows (receipts j (some flag) ys) = false) (sub : xs <+: ys) : False := by
  have smaller : ∀ b, Serialization.Rlp.encode (receipts j (some flag) ys).toItem = .ok b →
      ∃ a, Serialization.Rlp.encode (receipts i (some false) xs).toItem = .ok a ∧
        a.size ≤ b.size := by
    simp only [toItem, withPart]
    apply encode_list_size_le
    apply joinEncodings_cons_size_le
    · intro b ok
      rw [right] at ok
      cases ok
      exact ⟨x, left, width⟩
    apply joinEncodings_cons_size_le (encode_false_size_le flag)
    exact joinEncodings_cons_size_le
      (encode_list_size_le (joinEncodings_prefix_size_le (sub.map _)))
      (fun c h => ⟨c, h, Nat.le_refl _⟩)
  unfold overflows Message.encode at large fits
  cases h : Serialization.Rlp.encode (receipts j (some flag) ys).toItem with
  | error => simp [h, Except.mapError] at fits
  | ok b =>
    obtain ⟨a, ha, le⟩ := smaller b h
    simp only [ha, h, Except.mapError, decide_eq_true_eq, decide_eq_false_iff_not] at large fits
    omega

/-- Between two prefixes of one list, the shorter is a prefix of the longer. -/
private theorem prefix_of_length_le {α : Type} {a b full : List α}
    (ha : a <+: full) (hb : b <+: full) (le : a.length ≤ b.length) : a <+: b := by
  rcases List.prefix_or_prefix_of_prefix ha hb with h | h
  · exact h
  · rw [h.eq_of_length (Nat.le_antisymm h.length_le le)]
    exact List.prefix_refl _

/-- Derive both prefix and incomplete-flag bounds for a fitting reply competing with a cut. -/
private theorem receiptsResponse_cut_bounds {v : EthVersion} (hv : .eth70 ≤ v)
    {i j : UInt64} {x y : ByteArray} {flag : Bool}
    {stored : Hash32 → Option (List Item)} {n : Nat} {hs : List Hash32}
    {before other : List (List Item)} {cut last : List Item}
    -- The encoded request ID of the flagged reply.
    (left : Serialization.Rlp.encode (Codec.toItem i) = .ok x)
    -- The encoded request ID of the competing reply.
    (right : Serialization.Rlp.encode (Codec.toItem j) = .ok y)
    -- The competing request ID encodes to at least as many bytes.
    (width : x.size ≤ y.size)
    -- The first reply is accepted with its incomplete flag set.
    (first : receiptsResponse v stored (getReceipts i (some n) hs)
      (receipts i (some true) (before ++ [cut])) = true)
    -- The competing reply is accepted for the same range.
    (second : receiptsResponse v stored (getReceipts j (some n) hs)
      (receipts j (some flag) (other ++ [last])) = true)
    -- The competing reply fits within the 10 MiB packet limit.
    (fits : overflows (receipts j (some flag) (other ++ [last])) = false) :
    -- Its complete leading blocks stay within the blocks before the cut.
    other <+: before ∧
    -- If it reaches the cut block, its incomplete flag must also be set.
    (other.length = before.length → flag = true) := by
  have h := (receiptsResponse_eq_true_iff.mp first).2
  have large := h.2 rfl
  obtain ⟨_, _, tail, lists, _, answered⟩ := (servesReceipts_true_iff hv).mp h.1
  obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp lists
  have cover := List.prefix_iff_eq_take.mp answered
  rw [serveReceipts_take, show (before ++ [cut]).length = (before ++ [cut ++ tail]).length by simp,
    ← cover] at large
  have within : before <+: serveReceipts stored n hs :=
    (List.prefix_append _ _).trans answered
  have served := (receiptsResponse_eq_true_iff.mp second).2.1
  have prior : other <+: serveReceipts stored n hs := by
    cases flag
    · exact (List.prefix_append _ _).trans ((servesReceipts_false_iff hv).mp served)
    · obtain ⟨_, _, _, eq, _, front⟩ := (servesReceipts_true_iff hv).mp served
      obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
      exact (List.prefix_append _ _).trans front
  have impossible := overflows_false_of_prefix left right width large fits
  constructor
  · apply prefix_of_length_le prior within
    apply Classical.byContradiction
    intro longer
    apply impossible
    apply List.IsPrefix.trans _ (List.prefix_append other [last])
    apply prefix_of_length_le answered prior
    simp
    omega
  · intro eq
    cases flag
    · apply False.elim
      apply impossible
      exact prefix_of_length_le answered ((servesReceipts_false_iff hv).mp served) (by simp [eq])
    · rfl

/-- A fitting eth/70 reply with a no-shorter ID cannot pass a block cut by a flagged reply. -/
theorem receiptsResponse_prefix_of_cut {v : EthVersion}
    -- The protocol version is eth/70 or later.
    (hv : .eth70 ≤ v)
    {i j : UInt64} {x y : ByteArray} {flag : Bool}
    {stored : Hash32 → Option (List Item)} {n : Nat} {hs : List Hash32}
    {before other : List (List Item)} {cut last : List Item}
    -- The encoded request ID of the flagged reply.
    (left : Serialization.Rlp.encode (Codec.toItem i) = .ok x)
    -- The encoded request ID of the competing reply.
    (right : Serialization.Rlp.encode (Codec.toItem j) = .ok y)
    -- The competing request ID encodes to at least as many bytes.
    (width : x.size ≤ y.size)
    -- The flagged reply is accepted for the request range.
    (first : receiptsResponse v stored (getReceipts i (some n) hs)
      (receipts i (some true) (before ++ [cut])) = true)
    -- The competing reply is accepted for the same range.
    (second : receiptsResponse v stored (getReceipts j (some n) hs)
      (receipts j (some flag) (other ++ [last])) = true)
    -- The competing reply fits within the 10 MiB limit.
    (fits : overflows (receipts j (some flag) (other ++ [last])) = false) :
    -- Its leading blocks are a prefix of the blocks before the cut.
    other <+: before :=
  (receiptsResponse_cut_bounds hv left right width first second fits).1

/-- A fitting eth/70 reply reaching a cut block with a no-shorter ID sets the incomplete flag. -/
theorem receiptsResponse_incomplete_of_cut {v : EthVersion}
    -- The protocol version is eth/70 or later.
    (hv : .eth70 ≤ v)
    {i j : UInt64} {x y : ByteArray} {flag : Bool}
    {stored : Hash32 → Option (List Item)} {n : Nat} {hs : List Hash32}
    {before other : List (List Item)} {cut last : List Item}
    -- The encoded request ID of the flagged reply.
    (left : Serialization.Rlp.encode (Codec.toItem i) = .ok x)
    -- The encoded request ID of the competing reply.
    (right : Serialization.Rlp.encode (Codec.toItem j) = .ok y)
    -- The competing request ID encodes to at least as many bytes.
    (width : x.size ≤ y.size)
    -- The flagged reply is accepted for the request range.
    (first : receiptsResponse v stored (getReceipts i (some n) hs)
      (receipts i (some true) (before ++ [cut])) = true)
    -- The competing reply is accepted for the same range.
    (second : receiptsResponse v stored (getReceipts j (some n) hs)
      (receipts j (some flag) (other ++ [last])) = true)
    -- The competing reply fits within the 10 MiB limit.
    (fits : overflows (receipts j (some flag) (other ++ [last])) = false)
    -- The competing reply reaches the same cut block.
    (atCut : other.length = before.length) :
    -- Its incomplete flag must be set.
    flag = true :=
  (receiptsResponse_cut_bounds hv left right width first second fits).2 atCut

end CutBarrier

end Message

/-- Two errors with one code come from one constructor. -/
theorem EthError.code_injective (e₁ e₂ : EthError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective EthError.code

end EthLib.Execution.Network
