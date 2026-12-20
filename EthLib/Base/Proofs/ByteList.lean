module

/-!
# Proofs: the list of a byte array

Reading a byte array one byte at a time gives the bytes of its array, in order.

The list of the array of a byte array has its size, and is empty when the byte array is.

The bytes of a slice, as that list, split at any position and start with the byte at its start.
-/

@[expose] public section

namespace EthLib.Base

/-- The bytes of a byte array, read one by one, are the bytes of its array. -/
theorem toList_eq_data_toList (bytes : ByteArray) : bytes.toList = bytes.data.toList := by
  have length : bytes.data.toList.length = bytes.size := Array.length_toList
  -- From index `i` on, the loop puts the bytes it has read back in order, then the rest.
  have loop : ∀ i out, i ≤ bytes.size →
      ByteArray.toList.loop bytes i out = out.reverse ++ bytes.data.toList.drop i := by
    intro i out bound
    fun_induction ByteArray.toList.loop bytes i out with
    | case1 i out more ih =>
      rw [ih (by omega)]
      have get : bytes.get! i = bytes.data.toList[i]'(by omega) := by
        obtain ⟨data⟩ := bytes
        exact (getElem!_pos data i more).trans (Array.getElem_toList _).symm
      rw [get, List.reverse_cons, List.append_assoc, List.singleton_append,
        ← List.drop_eq_getElem_cons]
    | case2 i out done =>
      rw [List.drop_eq_nil_of_le (by omega), List.append_nil]
  unfold ByteArray.toList
  simpa using loop 0 [] (Nat.zero_le _)

/-- The list of a slice of a byte array is the same slice of its list. -/
theorem toList_extract (bytes : ByteArray) (start stop : Nat) :
    (bytes.extract start stop).toList = bytes.toList.extract start stop := by
  rw [toList_eq_data_toList, toList_eq_data_toList, ByteArray.data_extract, Array.toList_extract]

/-- A byte array has as many bytes in its list as in its array. -/
theorem length_toList_eq_size (bytes : ByteArray) : bytes.toList.length = bytes.size := by
  rw [toList_eq_data_toList]
  exact Array.length_toList

/-- The size of a byte array is the length of the list of its array. -/
theorem size_eq_length (b : ByteArray) : b.size = b.data.toList.length := by
  rw [Array.length_toList]
  rfl

/-- An empty byte array has no bytes in the list of its array. -/
theorem data_toList_eq_nil_of_isEmpty {b : ByteArray} (h : b.isEmpty = true) :
    b.data.toList = [] := by
  have : b.size = 0 := by simpa [ByteArray.isEmpty] using h
  rw [size_eq_length] at this
  exact List.eq_nil_of_length_eq_zero this

/-- The bytes of a slice are the bytes after its start, up to its end. -/
theorem extract_toList_eq_take_drop (b : ByteArray) (x y : Nat) :
    (b.extract x y).data.toList = (b.data.toList.drop x).take (y - x) := by
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]

/-- The bytes between two positions have as many bytes as the positions are apart. -/
theorem length_extract_toList (input : ByteArray) (pos stop : Nat) (hStop : stop ≤ input.size) :
    (input.extract pos stop).data.toList.length = stop - pos := by
  simp only [Array.length_toList, ByteArray.size_data, ByteArray.size_extract]
  omega

/-- No bytes lie between two positions that are not in order. -/
theorem extract_toList_of_le (input : ByteArray) (pos stop : Nat) (h : stop ≤ pos) :
    (input.extract pos stop).data.toList = [] := by
  simp
  omega

/-- The bytes from a position before the end are the byte there, then the bytes after it. -/
theorem extract_toList_cons (input : ByteArray) (pos stop : Nat) (hPos : pos < stop)
    (hStop : stop ≤ input.size) :
    (input.extract pos stop).data.toList =
      input[pos]! :: (input.extract (pos + 1) stop).data.toList := by
  rw [getElem!_pos input pos (by omega)]
  obtain ⟨data⟩ := input
  simp only [ByteArray.size] at hStop
  simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  rw [← List.getElem_cons_drop (by simp; omega)]
  simp only [Array.getElem_toList, ByteArray.getElem_eq_getElem_data]
  rw [show stop - pos = stop - (pos + 1) + 1 by omega, List.take_succ_cons]

/-- Bytes that start with `b` start at a position before the end, with the byte `b` there. -/
theorem extract_toList_eq_cons {input : ByteArray} {pos stop : Nat} {b : UInt8} {rest : List UInt8}
    (hStop : stop ≤ input.size) (h : (input.extract pos stop).data.toList = b :: rest) :
    pos < stop ∧ input[pos]! = b ∧ (input.extract (pos + 1) stop).data.toList = rest := by
  by_cases hPos : pos < stop
  · rw [extract_toList_cons input pos stop hPos hStop, List.cons.injEq] at h
    exact ⟨hPos, h⟩
  · rw [extract_toList_of_le input pos stop (by omega)] at h
    cases h

/-- Bytes split in two at a position: the bytes before it, then the bytes after it. -/
theorem extract_toList_split (input : ByteArray) (pos mid stop : Nat) (h1 : pos ≤ mid)
    (h2 : mid ≤ stop) :
    (input.extract pos stop).data.toList =
      (input.extract pos mid).data.toList ++ (input.extract mid stop).data.toList := by
  rw [ByteArray.extract_eq_extract_append_extract mid h1 h2, ByteArray.toList_data_append]

/-- Bytes that are `l1 ++ l2` split after the bytes of `l1`. -/
theorem extract_toList_eq_append {input : ByteArray} {pos stop : Nat} {l1 l2 : List UInt8}
    (hPos : pos ≤ stop) (hStop : stop ≤ input.size)
    (h : (input.extract pos stop).data.toList = l1 ++ l2) :
    pos + l1.length ≤ stop ∧ (input.extract pos (pos + l1.length)).data.toList = l1 ∧
      (input.extract (pos + l1.length) stop).data.toList = l2 := by
  have hLen := congrArg List.length h
  rw [length_extract_toList input pos stop hStop, List.length_append] at hLen
  have hMid : pos + l1.length ≤ stop := by omega
  rw [extract_toList_split input pos (pos + l1.length) stop (by omega) hMid] at h
  have hLen1 := length_extract_toList input pos (pos + l1.length) (by omega)
  obtain ⟨h1, h2⟩ := List.append_inj h (by omega)
  exact ⟨hMid, h1, h2⟩

end EthLib.Base
