module

public import EthLib.Execution.Proofs.Transactions.Signature
public import EthLib.Execution.Transactions.SignedData

/-!
# Proofs: the signed data of ERC-191

Signed data never decodes as one RLP item, so it differs from the bytes that a transaction signs.

Their hashes are equal only if Keccak-256 collides.

Two messages with the same signed data of version `0x45` are equal.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Serialization.Rlp
open EthLib.Cryptography.Hash.Keccak (keccak256)

/-! ## Signed data is not RLP -/

/-- Signed data is never the encoding of one RLP item: the decoder reads `0x19` and finds more.

ERC-191 chooses the byte `0x19` for this reason. -/
theorem decode_signedData (version : UInt8) (versionData data : ByteArray) :
    decode (signedData version versionData data) =
      .error (.trailingBytes (1 + versionData.size + data.size)) := by
  -- The byte `0x19` is below `0x80`, so it is its own encoding.
  have hx : encode (.bytes ⟨#[0x19]⟩) = .ok ⟨#[0x19]⟩ := by
    simp [encode, encodeBytes, isSingleLowByte]
  -- The signed data is that encoding, then the version and the rest.
  have hSplit : signedData version versionData data =
      ⟨#[0x19]⟩ ++ (⟨#[version]⟩ ++ versionData ++ data) := by
    apply ByteArray.ext
    simp [signedData, ByteArray.data_append]
  rw [hSplit, decode_trailing _ _ hx _ (by simp [ByteArray.size_append])]
  simp [ByteArray.size_append]

/-- Bytes that decode as one RLP item are never signed data. -/
theorem ne_signedData_of_decode_eq_ok {bytes : ByteArray} {item : Item}
    (h : decode bytes = .ok item) (version : UInt8) (versionData data : ByteArray) :
    bytes ≠ signedData version versionData data := by
  rintro rfl
  rw [decode_signedData] at h
  cases h

/-- A type other than `0x19`, then any payload, is never signed data: the first bytes differ. -/
theorem typed_ne_signedData {type : UInt8} (ht : type ≠ 0x19) (payload : ByteArray)
    (version : UInt8) (versionData data : ByteArray) :
    ByteArray.mk #[type] ++ payload ≠ signedData version versionData data := by
  intro he
  apply ht
  have := congrArg (fun b : ByteArray => b.data.toList.head?) he
  simpa [signedData, ByteArray.data_append] using this

/-- A list hash equal to the Keccak-256 hash of signed data names a Keccak-256 collision.

The inputs differ, since the encoding of the list decodes and the signed data does not. -/
theorem hashItems_eq_keccak256_signedData_collision {items : List Item} {hash : Hash32}
    (h : hashItems items = .ok hash) (version : UInt8) (versionData data : ByteArray)
    (hd : keccak256 (signedData version versionData data) = hash) :
    ∃ bytes, decode bytes = .ok (.list items) ∧ bytes ≠ signedData version versionData data ∧
      keccak256 bytes = keccak256 (signedData version versionData data) := by
  obtain ⟨bytes, hb, rfl⟩ := hashItems_eq_ok_iff.mp h
  exact ⟨bytes, hb, ne_signedData_of_decode_eq_ok hb version versionData data, hd.symm⟩

/-- A typed hash equal to the Keccak-256 hash of signed data names a Keccak-256 collision. -/
theorem hashTypedItems_eq_keccak256_signedData_collision {type : TxType}
    -- Take the items of the list and a hash.
    {items : List Item} {hash : Hash32}
    -- The type, then the encoding of the list, hashes to `hash`.
    (h : hashTypedItems type items = .ok hash)
    -- Take the version, its data and the data of the signed message.
    (version : UInt8) (versionData data : ByteArray)
    -- The signed data hashes to the same `hash`.
    (hd : keccak256 (signedData version versionData data) = hash) :
    -- Some `payload` decodes as the list of the items.
    ∃ payload, decode payload = .ok (.list items) ∧
      -- The type, then `payload`, differs from the signed data in its first byte.
      ByteArray.mk #[type.toByte] ++ payload ≠ signedData version versionData data ∧
      -- The two inputs have the same Keccak-256 hash.
      keccak256 (ByteArray.mk #[type.toByte] ++ payload) =
        keccak256 (signedData version versionData data) := by
  obtain ⟨payload, hp, rfl⟩ := hashTypedItems_eq_ok_iff.mp h
  -- The byte of a type is at most 4, so it is not `0x19`.
  have ht : type.toByte ≠ 0x19 := by cases type <;> decide
  exact ⟨payload, hp, typed_ne_signedData ht payload version versionData data, hd.symm⟩

/-- The hash that a legacy transaction signs is the hash of a list of items. -/
private theorem signingInput_legacy_hashItems {fork : Fork} {tx : LegacyTransaction}
    {hash : Hash32} {id : Fin 2} (h : signingInput fork (.legacy tx) = .ok (hash, id)) :
    ∃ items, hashItems items = .ok hash := by
  -- The chain that `v` reports picks one of the two legacy hashes, each a hash of items.
  cases hc : Transaction.chainId fork (.legacy tx) with
  | error e =>
    simp only [signingInput, Transaction.chainId, bind, Except.bind] at h hc
    cases hv : legacyRecovery fork tx.v <;> simp [hv, Functor.map, Except.map] at h hc
  | ok c =>
    cases c with
    | none => exact ⟨_, signingInput_legacy_no_chain h hc⟩
    | some c => exact ⟨_, signingInput_legacy_chain h hc⟩

/-- A signing hash equal to the Keccak-256 hash of signed data names a Keccak-256 collision. -/
theorem signingInput_eq_keccak256_signedData_collision {fork : Fork} {tx : Transaction}
    -- Take the signing hash and the recovery id.
    {hash : Hash32} {id : Fin 2}
    -- The transaction signs `hash` with the recovery id `id`.
    (h : signingInput fork tx = .ok (hash, id))
    -- Take the version, its data and the data of the signed message.
    (version : UInt8) (versionData data : ByteArray)
    -- The signed data hashes to the same `hash`.
    (hd : keccak256 (signedData version versionData data) = hash) :
    -- Some `bytes` differ from the signed data.
    ∃ bytes, bytes ≠ signedData version versionData data ∧
      -- The two inputs have the same Keccak-256 hash.
      keccak256 bytes = keccak256 (signedData version versionData data) ∧
      -- Either the transaction is legacy, its items hash to `hash`, and `bytes` decodes to them.
      ∃ items, (tx.type = .legacy ∧ hashItems items = .ok hash ∧
          decode bytes = .ok (.list items)) ∨
        -- Or the type, then the encoding of the list, hashes to `hash`.
        (hashTypedItems tx.type items = .ok hash ∧ ∃ payload,
          -- Then `bytes` is the type, then a `payload` that decodes as the list.
          decode payload = .ok (.list items) ∧
            bytes = ByteArray.mk #[tx.type.toByte] ++ payload) := by
  cases tx with
  | legacy tx =>
    -- A legacy transaction signs the hash of a list.
    obtain ⟨items, hh⟩ := signingInput_legacy_hashItems h
    obtain ⟨bytes, hb, hne, hk⟩ :=
      hashItems_eq_keccak256_signedData_collision hh version versionData data hd
    exact ⟨bytes, hne, hk, items, .inl ⟨rfl, hh, hb⟩⟩
  -- A typed transaction signs a typed hash.
  | accessList tx =>
    have hh := (signingInput_accessList_eq_ok_iff.mp h).1
    obtain ⟨payload, hp, hne, hk⟩ :=
      hashTypedItems_eq_keccak256_signedData_collision hh version versionData data hd
    exact ⟨_, hne, hk, _, .inr ⟨hh, payload, hp, rfl⟩⟩
  | feeMarket tx =>
    have hh := (signingInput_feeMarket_eq_ok_iff.mp h).1
    obtain ⟨payload, hp, hne, hk⟩ :=
      hashTypedItems_eq_keccak256_signedData_collision hh version versionData data hd
    exact ⟨_, hne, hk, _, .inr ⟨hh, payload, hp, rfl⟩⟩
  | blob tx =>
    have hh := (signingInput_blob_eq_ok_iff.mp h).1
    obtain ⟨payload, hp, hne, hk⟩ :=
      hashTypedItems_eq_keccak256_signedData_collision hh version versionData data hd
    exact ⟨_, hne, hk, _, .inr ⟨hh, payload, hp, rfl⟩⟩
  | setCode tx =>
    have hh := (signingInput_setCode_eq_ok_iff.mp h).1
    obtain ⟨payload, hp, hne, hk⟩ :=
      hashTypedItems_eq_keccak256_signedData_collision hh version versionData data hd
    exact ⟨_, hne, hk, _, .inr ⟨hh, payload, hp, rfl⟩⟩
  -- A frame transaction has no signing input.
  | frame tx => exact nomatch h

/-! ## The personal message -/

/-- A larger number never has fewer decimal digits. -/
private theorem decimalDigits_size_mono {n m : Nat} (h : n ≤ m) :
    (decimalDigits n).size ≤ (decimalDigits m).size := by
  simp only [decimalDigits, ByteArray.size, List.size_toArray, List.length_map]
  rw [Nat.length_toDigits_le_iff (by decide) Nat.length_toDigits_pos]
  exact Nat.lt_of_le_of_lt h ((Nat.length_toDigits_le_iff (by decide)
    Nat.length_toDigits_pos).mp (Nat.le_refl _))

/-- Two messages with the same signed data of version `0x45` are equal.

The size of the signed data is strictly monotone in the size of the message, so it fixes it. -/
theorem personalMessage_injective : Function.Injective personalMessage := by
  intro m m' h
  have hSize := congrArg ByteArray.size h
  simp only [personalMessage, signedData, ByteArray.size_append] at hSize
  -- The sizes of the two messages are equal, since a larger size never has fewer digits.
  have hEq : m.size = m'.size := by
    rcases Nat.lt_trichotomy m.size m'.size with hlt | heq | hgt
    · have := decimalDigits_size_mono (Nat.le_of_lt hlt)
      omega
    · exact heq
    · have := decimalDigits_size_mono (Nat.le_of_lt hgt)
      omega
  -- The bytes before the message are then equal, so the messages are equal.
  have hList := congrArg (fun b : ByteArray => b.data.toList) h
  simp only [personalMessage, signedData, ByteArray.data_append, Array.toList_append, hEq,
    List.append_assoc, List.append_cancel_left_eq] at hList
  exact ByteArray.ext (Array.ext' hList)

end EthLib.Execution.Transactions
