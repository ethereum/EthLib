module

public import EthLib.Serialization.Ssz.Codec.Deserialize

/-!
# Proofs: SSZ boolean sequence deserialization

Size checks precede byte validation across boolean vectors, lists and progressive lists.

The first non-boolean byte determines the error independently of later bytes.
-/

@[expose] public section

namespace EthLib.Serialization.Ssz

/-- Decoding one byte as a boolean yields its bit value or rejects a non-bit byte. -/
private theorem deserialize_bool_singleton (byte : UInt8) :
    deserialize .bool ⟨#[byte]⟩ =
      if byte ≠ 0 ∧ byte ≠ 1 then .error (.notABit byte.toNat) else .ok (.bool (byte == 1)) := by
  rw [deserialize.eq_1]
  by_cases zero : byte = 0
  · subst byte
    rfl
  by_cases one : byte = 1
  · subst byte
    rfl
  rw [ite_eq_left (show byte ≠ 0 ∧ byte ≠ 1 from ⟨zero, one⟩)]
  change deserialize.match_1 (fun _ => Except Err Value) byte
    (fun _ => .ok (.bool false)) (fun _ => .ok (.bool true))
    (fun bad => .error (.notABit bad.toNat)) = _
  unfold deserialize.match_1
  rw [dite_eq_right zero, dite_eq_right one]

/-- Extracting one-byte slices in order gives the singleton byte arrays of the input. -/
private theorem map_extract_one (data : Bytes) :
    (List.range data.size).map (fun i => data.extract i (i + 1)) =
      data.data.toList.map (fun byte => (⟨#[byte]⟩ : Bytes)) := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, Array.length_toList]
    rfl
  intro i hi _
  simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
  simp only [List.length_map, List.length_range] at hi
  apply ByteArray.ext
  apply Array.ext
  · change (data.extract i (i + 1)).size = 1
    rw [ByteArray.size_extract]
    omega
  intro j _ hj
  change j < 1 at hj
  have zero : j = 0 := by omega
  subst j
  rw [← ByteArray.getElem_eq_getElem_data, ByteArray.getElem_extract]
  rfl

/-- Decoding singleton boolean slices stops at the first non-bit byte or decodes every byte. -/
private theorem deserializeEachFrom_bool (bytes : List UInt8) (acc : List Value) :
    deserializeEachFrom .bool (bytes.map fun byte => ⟨#[byte]⟩) acc =
      (bytes.find? fun byte => decide (byte ≠ 0 ∧ byte ≠ 1)).elim
        (.ok (acc.reverse ++ bytes.map fun byte => .bool (byte == 1)))
        (fun bad => .error (.notABit bad.toNat)) := by
  induction bytes generalizing acc with
  | nil =>
    rw [List.map_nil, deserializeEachFrom.eq_1]
    simp only [List.find?_nil, Option.elim_none, List.map_nil, List.append_nil]
  | cons byte rest ih =>
    rw [List.map_cons, deserializeEachFrom.eq_2, deserialize_bool_singleton,
      List.find?_cons, List.map_cons]
    by_cases zero : byte = 0
    · subst byte
      change deserializeEachFrom _ _ (Value.bool false :: acc) = _
      rw [ih, List.reverse_cons, List.append_assoc]
      rfl
    by_cases one : byte = 1
    · subst byte
      change deserializeEachFrom _ _ (Value.bool true :: acc) = _
      rw [ih, List.reverse_cons, List.append_assoc]
      rfl
    simp only [zero, one, ne_eq, not_false_eq_true, and_self, ↓reduceIte, decide_true]
    rfl

/-- Decoding all singleton boolean slices gives either the first non-bit error or the sequence. -/
private theorem deserialize_bool_body (data : Bytes) :
    -- Decoding each singleton slice either fails on the first non-bit or builds the sequence.
    (do
      let parts ← (Except.ok (ε := Err) (data.data.toList.map fun byte => (⟨#[byte]⟩ : Bytes)))
      let values ← deserializeEach .bool parts
      pure (Value.seq values)) =
      (data.data.toList.find? fun byte => decide (byte ≠ 0 ∧ byte ≠ 1)).elim
        (.ok (.seq (data.data.toList.map fun byte => .bool (byte == 1))))
        (fun bad => .error (.notABit bad.toNat)) := by
  change (deserializeEach .bool (data.data.toList.map fun byte => ⟨#[byte]⟩) >>=
    fun values => pure (Value.seq values)) = _
  rw [deserializeEach.eq_1, deserializeEachFrom_bool]
  cases data.data.toList.find? (fun byte => decide (byte ≠ 0 ∧ byte ≠ 1)) <;> rfl

/-- Slicing a boolean list checks the offset limit and cap before returning one-byte parts. -/
private theorem listSlices_bool (data : Bytes) (limit : Option Nat) :
    listSlices .bool limit data =
      if data.size ≥ 2 ^ 32 then .error (.offsetOverflow data.size)
      else if limit.any (fun cap => decide (cap < data.size)) then
        .error (.overLimit (limit.getD 0) data.size)
      else .ok (data.data.toList.map fun byte => ⟨#[byte]⟩) := by
  rw [← map_extract_one]
  by_cases large : data.size ≥ 2 ^ 32
  · unfold listSlices
    rw [ite_eq_left (show data.size ≥ 2 ^ (8 * bytesPerOffset) from large), ite_eq_left large]
    rfl
  unfold listSlices
  rw [ite_eq_right (show ¬data.size ≥ 2 ^ (8 * bytesPerOffset) from large), ite_eq_right large]
  by_cases empty : data.size = 0
  · rw [ite_eq_left (show (data.size == 0) = true from beq_iff_eq.mpr empty)]
    cases limit <;> rw [empty] <;> rfl
  rw [ite_eq_right (show ¬(data.size == 0) = true from fun eq => empty (beq_iff_eq.mp eq))]
  cases limit with
  | none =>
    simp only [Option.any_none, Bool.false_eq_true, ↓reduceIte, Nat.mul_one, Nat.div_one,
      show Desc.bool.fixedSize = some 1 from rfl, Nat.mod_one, bne_self_eq_false]
    rfl
  | some cap =>
    by_cases over : cap < data.size <;>
      simp only [Option.any_some, decide_eq_true_eq, gt_iff_lt, over, ↓reduceIte,
        Nat.mul_one, Nat.div_one, show Desc.bool.fixedSize = some 1 from rfl,
        Nat.mod_one, bne_self_eq_false, Bool.false_eq_true] <;> rfl

/-- Slicing a boolean vector checks the offset limit and exact length before returning parts. -/
private theorem vectorSlices_bool (data : Bytes) (count : Nat) :
    vectorSlices .bool count data =
      if data.size ≥ 2 ^ 32 then .error (.offsetOverflow data.size)
      else if data.size ≠ count then .error (.scope count data.size)
      else .ok (data.data.toList.map fun byte => ⟨#[byte]⟩) := by
  unfold vectorSlices
  rw [← map_extract_one]
  have width : Desc.bool.fixedSize = some 1 := rfl
  simp only [show 2 ^ (8 * bytesPerOffset) = 2 ^ 32 from rfl, width, Nat.one_mul,
    Nat.mul_one, bne_iff_ne]
  by_cases large : data.size ≥ 2 ^ 32
  · simp only [large, ↓reduceIte]
    rfl
  by_cases sized : data.size = count
  · subst count
    simp only [large, ↓reduceIte, ne_eq, not_true_eq_false]
    rfl
  simp only [large, sized, ↓reduceIte, ne_eq, not_false_eq_true]
  rfl

/-- Deserializing a boolean vector checks size and length before the first non-boolean byte. -/
theorem deserialize_vector_bool (data : Bytes) (count : Nat) :
    -- Bytes reaching the offset limit fail with offset overflow.
    deserialize (.vector .bool count) data =
      if data.size ≥ 2 ^ 32 then .error (.offsetOverflow data.size)
      -- Any other length mismatch fails with scope error.
      else if data.size ≠ count then .error (.scope count data.size)
      -- Otherwise the first non-bit byte fails, or every byte decodes in order.
      else (data.data.toList.find? fun byte => decide (byte ≠ 0 ∧ byte ≠ 1)).elim
        (.ok (.seq (data.data.toList.map fun byte => .bool (byte == 1))))
        (fun bad => .error (.notABit bad.toNat)) := by
  rw [deserialize.eq_8, vectorSlices_bool]
  by_cases large : data.size ≥ 2 ^ 32
  · simp only [large, ↓reduceIte]
    rfl
  simp only [large, ↓reduceIte]
  by_cases sized : data.size = count
  · simp only [sized, ne_eq, not_true_eq_false, ↓reduceIte]
    exact deserialize_bool_body data
  · simp only [sized, ne_eq, not_false_eq_true, ↓reduceIte]
    rfl

/-- Deserializing a boolean list checks size and limit before the first non-boolean byte. -/
theorem deserialize_list_bool (data : Bytes) (limit : Nat) :
    -- Bytes reaching the offset limit fail with offset overflow.
    deserialize (.list .bool limit) data =
      if data.size ≥ 2 ^ 32 then .error (.offsetOverflow data.size)
      -- Inputs exceeding the list limit fail with over-limit error.
      else if limit < data.size then .error (.overLimit limit data.size)
      -- Otherwise the first non-bit byte fails, or every byte decodes in order.
      else (data.data.toList.find? fun byte => decide (byte ≠ 0 ∧ byte ≠ 1)).elim
        (.ok (.seq (data.data.toList.map fun byte => .bool (byte == 1))))
        (fun bad => .error (.notABit bad.toNat)) := by
  rw [deserialize.eq_9, listSlices_bool]
  by_cases large : data.size ≥ 2 ^ 32
  · simp only [large, ↓reduceIte]
    rfl
  by_cases over : limit < data.size
  · simp only [large, Option.any_some, decide_eq_true_eq, over, ↓reduceIte, Option.getD_some]
    rfl
  · simp only [large, Option.any_some, decide_eq_true_eq, over, ↓reduceIte]
    exact deserialize_bool_body data

/-- Deserializing a progressive boolean list checks size and optional cap before non-bit bytes. -/
theorem deserialize_progressiveList_bool (data : Bytes) (limit : Option Nat) :
    -- Bytes reaching the offset limit fail with offset overflow.
    deserialize (.progressiveList .bool limit) data =
      if data.size ≥ 2 ^ 32 then .error (.offsetOverflow data.size)
      -- Inputs exceeding an explicit cap fail with over-limit error.
      else if limit.any (fun cap => decide (cap < data.size)) then
        .error (.overLimit (limit.getD 0) data.size)
      -- Otherwise the first non-bit byte fails, or every byte decodes in order.
      else (data.data.toList.find? fun byte => decide (byte ≠ 0 ∧ byte ≠ 1)).elim
        (.ok (.seq (data.data.toList.map fun byte => .bool (byte == 1))))
        (fun bad => .error (.notABit bad.toNat)) := by
  rw [deserialize.eq_10, listSlices_bool]
  by_cases large : data.size ≥ 2 ^ 32
  · simp only [large, ↓reduceIte]
    rfl
  by_cases over : limit.any (fun cap => decide (cap < data.size)) = true
  · simp only [large, over, ↓reduceIte]
    rfl
  · simp only [large, over, ↓reduceIte]
    exact deserialize_bool_body data

end EthLib.Serialization.Ssz
