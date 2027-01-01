module

public import EthLib.Serialization.Proofs.Ssz.Codec.DecodeFits
public import EthLib.Serialization.Proofs.Ssz.Codec.ProgressiveCodec

/-!
# Proofs: SSZ boolean sequence deserialization

A boolean vector or list decodes inputs of its length, or within its limit, of bytes 0 or 1 only.

Inputs of `2^32` bytes or more, past a [four-byte offset][offsets], are refused.

[EIP-7916][eip7916] reads a progressive list with a limit as the list of that limit.

[offsets]: https://github.com/ethereum/ssz-specs/blob/ce349963b90f029d510a28279b5042ed199c3bc6/src/ssz/offsets.py#L9
[eip7916]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-7916.md#serialization
-/

@[expose] public section

namespace EthLib.Serialization.Ssz

/-- One byte decodes to its boolean when it is 0 or 1, and is refused otherwise. -/
private theorem deserialize_bool_singleton (byte : UInt8) :
    deserialize .bool ⟨#[byte]⟩ =
      if byte ≠ 0 ∧ byte ≠ 1 then .error (.notABit byte.toNat)
      else .ok (.bool (byte == 1)) := by
  -- The decoder reads the only byte of a one-byte input.
  have read : (⟨#[byte]⟩ : Bytes)[0]?.getD 0 = byte := rfl
  have single : (⟨#[byte]⟩ : Bytes).size = 1 := rfl
  rw [deserialize, read, single]
  split <;> simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- One-byte slices decode to their booleans, or fail on the first byte that is not 0 or 1. -/
private theorem deserializeEach_bool (bytes : List UInt8) :
    deserializeEach .bool (bytes.map fun byte => ⟨#[byte]⟩) =
      (bytes.find? fun byte => decide (byte ≠ 0 ∧ byte ≠ 1)).elim
        (.ok (bytes.map fun byte => .bool (byte == 1)))
        (fun bad => .error (.notABit bad.toNat)) := by
  induction bytes with
  | nil => exact deserializeEach_nil _
  | cons byte rest ih =>
    rw [List.map_cons, deserializeEach_cons, deserialize_bool_singleton, ih, List.find?_cons]
    by_cases bad : byte ≠ 0 ∧ byte ≠ 1
    · simp [bad, Bind.bind, Except.bind]
    · cases rest.find? (fun byte => decide (byte ≠ 0 ∧ byte ≠ 1)) <;>
        simp [bad, Bind.bind, Except.bind, pure, Except.pure]

/-- The decoded one-byte slices of an input form its boolean sequence, or the first refusal. -/
private theorem seq_deserializeEach_bool (data : Bytes) :
    (do
      let values ← deserializeEach .bool (data.data.toList.map fun byte => ⟨#[byte]⟩)
      pure (Value.seq values)) =
      (data.data.toList.find? fun byte => decide (byte ≠ 0 ∧ byte ≠ 1)).elim
        (.ok (.seq (data.data.toList.map fun byte => .bool (byte == 1))))
        (fun bad => .error (.notABit bad.toNat)) := by
  rw [deserializeEach_bool]
  cases data.data.toList.find? (fun byte => decide (byte ≠ 0 ∧ byte ≠ 1)) <;> rfl

/-- Cutting the input into one-byte slices gives the singleton arrays of its bytes, in order. -/
private theorem map_extract_one (data : Bytes) :
    (List.range data.size).map (fun i => data.extract (i * 1) ((i + 1) * 1)) =
      data.data.toList.map (fun byte => (⟨#[byte]⟩ : Bytes)) := by
  apply List.ext_getElem
  · simp
  intro i inside _
  simp only [List.length_map, List.length_range] at inside
  simp only [List.getElem_map, List.getElem_range, Array.getElem_toList, Nat.mul_one]
  -- The slice at position `i` holds one byte, the byte at position `i`.
  apply ByteArray.ext
  apply Array.ext
  · simp
    omega
  intro j _ one
  have zero : j = 0 := by simp at one; omega
  subst zero
  rw [← ByteArray.getElem_eq_getElem_data, ByteArray.getElem_extract]
  rfl

/-- A boolean vector's slices: the size bound, then the exact length, then one byte each. -/
private theorem vectorSlices_bool (data : Bytes) (count : Nat) :
    vectorSlices .bool count data =
      if data.size ≥ 2 ^ (8 * bytesPerOffset) then .error (.offsetOverflow data.size)
      else if data.size ≠ count then .error (.scope count data.size)
      else .ok (data.data.toList.map fun byte => ⟨#[byte]⟩) := by
  by_cases large : data.size ≥ 2 ^ (8 * bytesPerOffset)
  · rw [vectorSlices_overflow _ _ _ large, ite_eq_left large]
  rw [ite_eq_right large, ← map_extract_one]
  by_cases sized : data.size = count
  · subst sized
    simp [vectorSlices, large, Desc.fixedSize, pure, Except.pure]
  · simp [vectorSlices, large, sized, Desc.fixedSize, Bind.bind, Except.bind, throw_error]

/-- A boolean list's slices: the size bound, then the limit, then one byte each. -/
private theorem listSlices_bool (data : Bytes) (limit : Nat) :
    listSlices .bool (some limit) data =
      if data.size ≥ 2 ^ (8 * bytesPerOffset) then .error (.offsetOverflow data.size)
      else if limit < data.size then .error (.overLimit limit data.size)
      else .ok (data.data.toList.map fun byte => ⟨#[byte]⟩) := by
  by_cases large : data.size ≥ 2 ^ (8 * bytesPerOffset)
  · rw [listSlices_overflow _ _ _ large, ite_eq_left large]
  rw [ite_eq_right large, ← map_extract_one]
  -- An empty input is the empty list before the limit is read.
  by_cases empty : data.size = 0
  · simp [listSlices, empty, pure, Except.pure]
  by_cases over : limit < data.size
  · simp [listSlices, large, empty, over, Desc.fixedSize, Nat.mod_one, Bind.bind, Except.bind,
      throw_error]
  · simp [listSlices, large, empty, over, Desc.fixedSize, Nat.mod_one, pure, Except.pure]

/-- A boolean vector decodes inputs under `2^32` bytes of exactly its length, each byte 0 or 1. -/
theorem deserialize_vector_bool (data : Bytes) (count : Nat) :
    -- Decoding a boolean vector of this length gives one of three answers.
    deserialize (.vector .bool count) data =
      -- An input of `2^32` bytes or more is refused, as for every vector, list and byte array.
      if data.size ≥ 2 ^ (8 * bytesPerOffset) then .error (.offsetOverflow data.size)
      -- An input of another length than the vector's is refused.
      else if data.size ≠ count then .error (.scope count data.size)
      -- Otherwise the first byte that is not 0 or 1 is refused, or every byte decodes in order.
      else (data.data.toList.find? fun byte => decide (byte ≠ 0 ∧ byte ≠ 1)).elim
        (.ok (.seq (data.data.toList.map fun byte => .bool (byte == 1))))
        (fun bad => .error (.notABit bad.toNat)) := by
  rw [deserialize, vectorSlices_bool]
  by_cases large : data.size ≥ 2 ^ (8 * bytesPerOffset)
  · rw [ite_eq_left large, ite_eq_left large]
    rfl
  rw [ite_eq_right large, ite_eq_right large]
  by_cases sized : data.size ≠ count
  · rw [ite_eq_left sized, ite_eq_left sized]
    rfl
  · rw [ite_eq_right sized, ite_eq_right sized]
    exact seq_deserializeEach_bool data

/-- A boolean list decodes inputs under `2^32` bytes of at most its limit, each byte 0 or 1. -/
theorem deserialize_list_bool (data : Bytes) (limit : Nat) :
    -- Decoding a boolean list of this limit gives one of three answers.
    deserialize (.list .bool limit) data =
      -- An input of `2^32` bytes or more is refused, as for every vector, list and byte array.
      if data.size ≥ 2 ^ (8 * bytesPerOffset) then .error (.offsetOverflow data.size)
      -- An input longer than the limit is refused.
      else if limit < data.size then .error (.overLimit limit data.size)
      -- Otherwise the first byte that is not 0 or 1 is refused, or every byte decodes in order.
      else (data.data.toList.find? fun byte => decide (byte ≠ 0 ∧ byte ≠ 1)).elim
        (.ok (.seq (data.data.toList.map fun byte => .bool (byte == 1))))
        (fun bad => .error (.notABit bad.toNat)) := by
  rw [deserialize, listSlices_bool]
  by_cases large : data.size ≥ 2 ^ (8 * bytesPerOffset)
  · rw [ite_eq_left large, ite_eq_left large]
    rfl
  rw [ite_eq_right large, ite_eq_right large]
  by_cases over : limit < data.size
  · rw [ite_eq_left over, ite_eq_left over]
    rfl
  · rw [ite_eq_right over, ite_eq_right over]
    exact seq_deserializeEach_bool data

/-- An unbounded progressive boolean list decodes any input under `2^32` bytes of 0s and 1s. -/
theorem deserialize_progressiveList_none_bool (data : Bytes) :
    -- Decoding an unbounded progressive boolean list gives one of two answers.
    deserialize (.progressiveList .bool none) data =
      -- An input of `2^32` bytes or more is refused, as for every vector, list and byte array.
      if data.size ≥ 2 ^ (8 * bytesPerOffset) then .error (.offsetOverflow data.size)
      -- Otherwise the first byte that is not 0 or 1 is refused, or every byte decodes in order.
      else (data.data.toList.find? fun byte => decide (byte ≠ 0 ∧ byte ≠ 1)).elim
        (.ok (.seq (data.data.toList.map fun byte => .bool (byte == 1))))
        (fun bad => .error (.notABit bad.toNat)) := by
  -- With no limit, the list reads as a list whose limit no accepted size exceeds.
  rw [deserialize_progressiveList_none _ _ (2 ^ (8 * bytesPerOffset) - 1) (Nat.le_refl _),
    deserialize_list_bool]
  by_cases large : data.size ≥ 2 ^ (8 * bytesPerOffset)
  · simp [large]
  · have within : ¬2 ^ (8 * bytesPerOffset) - 1 < data.size := by omega
    simp only [large, within, ↓reduceIte]

end EthLib.Serialization.Ssz
