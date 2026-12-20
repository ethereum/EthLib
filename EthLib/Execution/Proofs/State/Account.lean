module

public import EthLib.Execution.State.Account
public import EthLib.Serialization.Proofs.Rlp.Fields

/-!
# Proofs: the RLP form of an account

Each field of an account has a lawful codec, so the form of the account is lawful too.

So decoding accepts a byte string exactly when it encodes an account with a storage root.
-/

@[expose] public section

namespace EthLib.Execution.State

open EthLib.Base
open EthLib.Serialization.Rlp

/-- The fields of an account read back each account and storage root they write.

The step after them decodes the storage root from its item, by the codec of a 32-byte hash. -/
instance : Account.fields.ReadsBack := by
  -- The four fields, then the step that decodes the storage root.
  unfold Account.fields
  -- The step decodes the storage root from its item by its codec.
  exact Fields.ReadsBack.of_bindExcept fun _ => by
    simp only [Fields.valueOf_seq, Fields.valueOf_map, Fields.valueOf_fieldWithoutPosition,
      Fields.valueOf_rawItem, LawfulCodec.ofItem_toItem]
    rfl

/-- Reading the item of an account gives the account and its storage root. -/
theorem Account.ofItem_toItem (account : Account) (storageRoot : Hash32) :
    Account.ofItem (account.toItem storageRoot) = .ok (account, storageRoot) :=
  Account.fields.ofItem_toItem (account, storageRoot)

/-- An item that holds an account and a storage root is the item of the two. -/
theorem Account.toItem_of_ofItem {item : Item} {account : Account} {storageRoot : Hash32}
    (h : Account.ofItem item = .ok (account, storageRoot)) : account.toItem storageRoot = item := by
  -- The item is a list of four items that the fields read completely.
  obtain ⟨items, rfl, -, hRun⟩ := Fields.ofItem_eq_ok_iff.mp h
  -- The fields took one item each, and the step after them decoded the storage root.
  simp only [Account.fields, Fields.decoder_bindExcept, Fields.decoder_seq, Fields.decoder_map,
    Fields.decoder_fieldWithoutPosition, Fields.decoder_rawItem,
    FieldsDecoder.run_bindExcept_eq_ok_iff, FieldsDecoder.run_seq_eq_ok_iff,
    FieldsDecoder.run_map_eq_ok_iff, FieldsDecoder.run_fieldWith_eq_ok_iff,
    FieldsDecoder.run_rawItem_eq_ok_iff] at hRun
  obtain ⟨_, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, ⟨_, _, hItems, hNonce⟩, rfl⟩,
    ⟨_, _, rfl, hBalance⟩, rfl⟩, ⟨_, rfl⟩, rfl⟩, ⟨_, _, rfl, hCodeHash⟩, rfl⟩, hRoot⟩ := hRun
  -- The step decoded the storage root from its item.
  obtain ⟨storageRoot', hRootItem, hEq⟩ := bind_ok_iff.mp hRoot
  -- The step returns the account and the storage root it decoded.
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hEq
  obtain ⟨rfl, rfl⟩ := hEq
  -- The list is the list of the items that the fields took.
  rw [FieldsDecoder.eq_map_fst_of_zipIdx_eq hItems]
  -- Each decoded item is the item of its value, in the order of §4.1.
  simp [Account.toItem, Account.fields, (Codec.ofItem_eq_ok_iff.mp hNonce),
    (Codec.ofItem_eq_ok_iff.mp hBalance), (Codec.ofItem_eq_ok_iff.mp hCodeHash),
    (Codec.ofItem_eq_ok_iff.mp hRootItem)]

/-- Decoding the encoding of an account gives the account and its storage root. -/
theorem decodeAccount_encodeAccount {account : Account} {storageRoot : Hash32} {b : ByteArray}
    (h : encodeAccount account storageRoot = .ok b) :
    decodeAccount b = .ok (account, storageRoot) := by
  simp [decodeAccount, decode_encode _ _ h, Account.ofItem_toItem, bind, Except.bind]

/-- A byte string that decodes to an account and a storage root is the encoding of the two. -/
theorem encodeAccount_of_decodeAccount {b : ByteArray} {account : Account} {storageRoot : Hash32}
    (h : decodeAccount b = .ok (account, storageRoot)) :
    encodeAccount account storageRoot = .ok b := by
  unfold decodeAccount at h
  cases hItem : decode b with
  | error e => simp [hItem, bind, Except.bind] at h
  | ok item =>
    simp only [hItem, bind, Except.bind] at h
    rw [encodeAccount, Account.toItem_of_ofItem h]
    exact encode_decode b item hItem

/-- Decoding accepts exactly the encoding of each account with each storage root. -/
theorem decodeAccount_eq_ok_iff (b : ByteArray) (account : Account) (storageRoot : Hash32) :
    decodeAccount b = .ok (account, storageRoot) ↔ encodeAccount account storageRoot = .ok b :=
  ⟨encodeAccount_of_decodeAccount, decodeAccount_encodeAccount⟩

end EthLib.Execution.State
