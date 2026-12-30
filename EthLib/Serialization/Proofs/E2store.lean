module

public import EthLib.Base.Proofs.ByteOrder
public import EthLib.Base.Proofs.Bytes
public import EthLib.Serialization.E2store
import EthLib.Serialization.Proofs.Ssz.Codec.CanonicalTable
import EthLib.Serialization.Proofs.Ssz.Codec.DecodeFits

/-!
# Proofs: the e2store records read back

The encoding is a bijection onto the bytes that decode.

Its domain is the record lists whose data each have fewer than `2^32` bytes.

This module also states which files decode, where each record sits, and where decoding resumes.
-/

@[expose] public section

namespace EthLib.Serialization.E2store

open EthLib.Base

/-! ### Headers -/

/-- A header is eight bytes. -/
@[simp] theorem size_encodeHeader (type : UInt16) (length : Nat) :
    (encodeHeader type length).size = 8 := by
  simp [encodeHeader, ByteArray.size]

/-- The header at the start of eight bytes, read from their values. -/
private theorem readHeader_mk (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    readHeader ⟨#[b0, b1, b2, b3, b4, b5, b6, b7]⟩ 0 =
      if b6 ≠ 0 ∨ b7 ≠ 0 then .error (.reservedNotZero b6 b7)
      else .ok { type := UInt16.ofNat (ByteOrder.ofBE [b0, b1])
                 length := ByteOrder.ofLE #v[b2, b3, b4, b5] } :=
  rfl

/-- Eight bytes are the array of their values. -/
private theorem eq_mk_of_size (x : ByteArray) (h : x.size = 8) :
    x = ⟨#[byteAtOrZero x 0, byteAtOrZero x 1, byteAtOrZero x 2, byteAtOrZero x 3, byteAtOrZero x 4, byteAtOrZero x 5, byteAtOrZero x 6,
      byteAtOrZero x 7]⟩ := by
  refine eq_of_byteAtOrZero h fun i => ?_
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | i + 8 => rw [byteAtOrZero_of_size_le (by omega), byteAtOrZero_of_size_le (Nat.le_add_left 8 i)]

/-- The header at a position is the header at the start of the eight bytes there. -/
private theorem readHeader_extract (bytes : ByteArray) (offset : Nat)
    (h : offset + 8 ≤ bytes.size) :
    readHeader (bytes.extract offset (offset + 8)) 0 = readHeader bytes offset := by
  -- Byte `i` of the eight extracted bytes is byte `offset + i` of the buffer.
  simp only [readHeader, ByteArray.size_extract, ByteArray.getElem_extract, Nat.zero_add,
    dite_eq_right (show ¬bytes.size < offset + 8 by omega),
    dite_eq_right (show ¬min (offset + 8) bytes.size - offset < 0 + 8 by omega)]

/-- The header of a type and a length that fits reads back as that type and length. -/
private theorem readHeader_encodeHeader (type : UInt16) (length : Nat) (h : length < 2 ^ 32) :
    readHeader (encodeHeader type length) 0 = .ok { type, length } := by
  have ht : ByteOrder.ofBE (ByteOrder.toBE 2 type.toNat).toList = type.toNat :=
    ByteOrder.ofBE_toBE_of_lt type.toNat_lt
  have hl : ByteOrder.ofLE (ByteOrder.toLE 4 length) = length := by
    rw [ByteOrder.ofLE_toLE, Nat.mod_eq_of_lt h]
  obtain ⟨a, b, hab⟩ : ∃ a b, (ByteOrder.toBE 2 type.toNat).toList = [a, b] :=
    match (ByteOrder.toBE 2 type.toNat).toList, ByteOrder.length_toList_toBE 2 type.toNat with
    | [a, b], _ => ⟨a, b, rfl⟩
  generalize hv : ByteOrder.toLE 4 length = v at hl
  -- Name the four bytes of the length, so that the header is a literal array.
  have four : v = #v[v[0], v[1], v[2], v[3]] := by
    ext i hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  rw [four] at hv hl
  have he : encodeHeader type length = ⟨#[a, b, v[0], v[1], v[2], v[3], 0, 0]⟩ := by
    rw [encodeHeader, hab, hv]
    rfl
  rw [he, readHeader_mk, hl, ← hab, ht, UInt16.ofNat_toNat]
  rfl

/-- Eight bytes that read as a header are the header of the type and length they hold. -/
private theorem eq_encodeHeader_of_readHeader {b0 b1 b2 b3 b4 b5 b6 b7 : UInt8} {header : Header}
    (h : readHeader ⟨#[b0, b1, b2, b3, b4, b5, b6, b7]⟩ 0 = .ok header) :
    header.length < 2 ^ 32 ∧
      (⟨#[b0, b1, b2, b3, b4, b5, b6, b7]⟩ : ByteArray) =
        encodeHeader header.type header.length := by
  rw [readHeader_mk] at h
  by_cases hr : b6 ≠ 0 ∨ b7 ≠ 0
  · rw [ite_eq_left hr] at h
    cases h
  rw [ite_eq_right hr] at h
  cases h
  obtain ⟨h6, h7⟩ := not_or.mp hr
  rw [Decidable.not_not] at h6 h7
  subst h6 h7
  have h01 : ByteOrder.ofBE [b0, b1] % 2 ^ 16 = ByteOrder.ofBE [b0, b1] := by
    have := ByteOrder.ofBE_lt [b0, b1]
    rw [List.length_cons, List.length_cons, List.length_nil] at this
    exact Nat.mod_eq_of_lt (by omega)
  have hn : (ByteOrder.toBE 2 (ByteOrder.ofBE [b0, b1])).toList = [b0, b1] :=
    ByteOrder.toList_toBE_ofBE [b0, b1]
  have hl := ByteOrder.ofLE_lt #v[b2, b3, b4, b5]
  refine ⟨by omega, ?_⟩
  rw [encodeHeader]
  dsimp only
  rw [UInt16.toNat_ofNat', h01, hn, ByteOrder.toLE_ofLE]
  rfl

/-- The header at the start of a record is its type and the length of its data.

The record may sit anywhere in the bytes, after any prefix. -/
theorem readHeader_append_encodeHeader (pre rest : ByteArray) (type : UInt16) (length : Nat)
    (h : length < 2 ^ 32) :
    readHeader (pre ++ encodeHeader type length ++ rest) pre.size = .ok { type, length } := by
  have hx := @ByteArray.extract_append_size_add pre (encodeHeader type length ++ rest) 0 8
  rw [Nat.add_zero, ByteArray.extract_append_eq_left (size_encodeHeader type length).symm,
    ← ByteArray.append_assoc] at hx
  rw [← readHeader_extract _ _ (by simp only [ByteArray.size_append, size_encodeHeader]; omega),
    hx, readHeader_encodeHeader type length h]

/-- A header that reads holds eight bytes in range, and they encode its type and length.

Its length is below `2^32`. -/
theorem readHeader_eq_ok {bytes : ByteArray} {offset : Nat} {header : Header}
    (h : readHeader bytes offset = .ok header) :
    offset + 8 ≤ bytes.size ∧ header.length < 2 ^ 32 ∧
      bytes.extract offset (offset + 8) = encodeHeader header.type header.length := by
  have hs : offset + 8 ≤ bytes.size := Nat.le_of_not_lt fun hc => by
    rw [readHeader, dite_eq_left hc] at h
    cases h
  rw [← readHeader_extract _ _ hs] at h
  have hx : (bytes.extract offset (offset + 8)).size = 8 := by
    rw [ByteArray.size_extract]
    omega
  rw [eq_mk_of_size _ hx] at h ⊢
  exact ⟨hs, eq_encodeHeader_of_readHeader h⟩

/-! ### Encoding -/

/-- One encoding step: the record goes onto the output if its data has under `2^32` bytes. -/
private abbrev encodeStep (out : ByteArray) (record : Record) : Except E2storeError ByteArray :=
  if record.data.size < 2 ^ 32 then
    .ok (out ++ encodeHeader record.type record.data.size ++ record.data)
  else .error (.dataTooLong record.data.size)

/-- The fold of the encoding from any output succeeds when every data fits, and appends. -/
private theorem foldlM_encode_eq_ok (records : List Record) (out bytes : ByteArray) :
    records.foldlM encodeStep out = .ok bytes ↔
      (∀ record ∈ records, record.data.size < 2 ^ 32) ∧
        bytes = out ++ records.foldr (fun record out =>
          encodeHeader record.type record.data.size ++ record.data ++ out) .empty := by
  induction records generalizing out with
  | nil =>
    rw [List.foldlM_nil, List.foldr_nil, ByteArray.append_empty]
    exact ⟨fun h => by cases h; exact ⟨nofun, rfl⟩, fun ⟨_, h⟩ => by rw [h]; rfl⟩
  | cons r rs ih =>
    rw [List.foldlM_cons, List.foldr_cons, List.forall_mem_cons, encodeStep]
    by_cases hr : r.data.size < 2 ^ 32
    · rw [ite_eq_left hr]
      refine (ih _).trans ?_
      simp only [hr, true_and, ByteArray.append_assoc]
    · rw [ite_eq_right hr]
      exact ⟨fun h => (nomatch h), fun ⟨⟨h, _⟩, _⟩ => absurd h hr⟩

/-- The encoding succeeds exactly when every data has fewer than `2^32` bytes.

It then gives each record's header and data, one record after the other. -/
theorem encode_eq_ok_iff {records : List Record} {bytes : ByteArray} :
    encode records = .ok bytes ↔ (∀ record ∈ records, record.data.size < 2 ^ 32) ∧
      bytes = records.foldr (fun record out =>
        encodeHeader record.type record.data.size ++ record.data ++ out) .empty := by
  rw [encode, foldlM_encode_eq_ok, ByteArray.empty_append]

/-- Encoding onto an output with a prefix puts that prefix in front of the encoding without it. -/
private theorem foldlM_encodeStep_append (records : List Record) (out start : ByteArray) :
    records.foldlM encodeStep (out ++ start) =
      (records.foldlM encodeStep start).map (out ++ ·) := by
  induction records generalizing start with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldlM_cons, List.foldlM_cons]
    by_cases hr : r.data.size < 2 ^ 32
    · simp only [encodeStep, hr, ite_true]
      have := ih (start ++ encodeHeader r.type r.data.size ++ r.data)
      simp only [ByteArray.append_assoc] at this ⊢
      exact this
    · simp only [encodeStep, hr, ite_false]
      rfl

/-- The encoding of two record lists one after the other is their two encodings joined.

It fails with the first record whose data is too long, in the first list and then in the second. -/
theorem encode_append (left right : List Record) :
    encode (left ++ right) = (do
      let x ← encode left
      let y ← encode right
      return x ++ y) := by
  change (left ++ right).foldlM encodeStep .empty = (do
    let x ← left.foldlM encodeStep .empty
    let y ← right.foldlM encodeStep .empty
    return x ++ y)
  rw [List.foldlM_append]
  cases left.foldlM encodeStep .empty with
  | error => rfl
  | ok x =>
    have shifted := foldlM_encodeStep_append right x .empty
    rw [ByteArray.append_empty] at shifted
    change right.foldlM encodeStep x = _
    rw [shifted]
    cases right.foldlM encodeStep .empty <;> rfl

/-! ### Decoding -/

/-- A record after a prefix has its header at the end of the prefix, and its data after it. -/
private theorem record_after (pre post : ByteArray) (r : Record) (h : r.data.size < 2 ^ 32) :
    readHeader (pre ++ (encodeHeader r.type r.data.size ++ r.data ++ post)) pre.size =
        .ok { type := r.type, length := r.data.size } ∧
      (pre ++ (encodeHeader r.type r.data.size ++ r.data ++ post)).extract
        (pre.size + 8) (pre.size + 8 + r.data.size) = r.data := by
  refine ⟨?_, ?_⟩
  · rw [ByteArray.append_assoc, ← ByteArray.append_assoc]
    exact readHeader_append_encodeHeader _ _ _ _ h
  · have hd := @ByteArray.extract_append_size_add' (encodeHeader r.type r.data.size)
      (r.data ++ post) 0 r.data.size 8 (size_encodeHeader _ _).symm
    rw [Nat.add_zero, ByteArray.extract_append_eq_left rfl, ← ByteArray.append_assoc] at hd
    rw [Nat.add_assoc, ByteArray.extract_append_size_add, hd]

/-- Decoding at the header of a record reads the record, then goes on after its data. -/
private theorem decodeFrom_record (pre post : ByteArray) (r : Record) (acc : Array Record)
    (h : r.data.size < 2 ^ 32) :
    decodeFrom (pre ++ (encodeHeader r.type r.data.size ++ r.data ++ post)) pre.size acc =
      decodeFrom (pre ++ (encodeHeader r.type r.data.size ++ r.data ++ post))
        (pre.size + 8 + r.data.size) (acc.push r) := by
  obtain ⟨hr, he⟩ := record_after pre post r h
  have hs : (pre ++ (encodeHeader r.type r.data.size ++ r.data ++ post)).size =
      pre.size + 8 + r.data.size + post.size := by
    rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_append, size_encodeHeader]
    omega
  rw [decodeFrom.eq_1 _ pre.size, ite_eq_left (by omega), hr]
  dsimp only
  rw [ite_eq_right (by omega), he]

/-- Decoding the bytes of records after a prefix reads them back. -/
private theorem decodeFrom_foldr (records : List Record) (pre : ByteArray) (acc : Array Record)
    (h : ∀ record ∈ records, record.data.size < 2 ^ 32) :
    decodeFrom (pre ++ records.foldr (fun record out =>
        encodeHeader record.type record.data.size ++ record.data ++ out) .empty) pre.size acc =
      .ok (acc.toList ++ records) := by
  induction records generalizing pre acc with
  | nil =>
    rw [List.foldr_nil, ByteArray.append_empty, decodeFrom.eq_1, ite_eq_right (Nat.lt_irrefl _),
      List.append_nil]
  | cons r rs ih =>
    have hr := h r List.mem_cons_self
    have := ih (pre ++ encodeHeader r.type r.data.size ++ r.data) (acc.push r)
      fun r' hr' => h r' (List.mem_cons_of_mem _ hr')
    rw [ByteArray.size_append, ByteArray.size_append, size_encodeHeader, ByteArray.append_assoc,
      ByteArray.append_assoc, Array.toList_push, List.append_assoc, List.singleton_append] at this
    rw [List.foldr_cons, decodeFrom_record _ _ _ _ hr, ByteArray.append_assoc]
    exact this

/-- No records have no positions. -/
@[simp] theorem recordStarts_nil (pos : Nat) : recordStarts pos [] = [] := rfl

/-- The loop after some positions ends with those positions in front of the rest. -/
theorem recordStarts_go (pos : Nat) (records : List Record) (starts : Array Nat) :
    recordStarts.go pos records starts = starts.toList ++ recordStarts pos records := by
  induction records generalizing pos starts with
  | nil => rw [recordStarts.go, recordStarts_nil, List.append_nil]
  | cons r rs ih =>
    rw [recordStarts.go, ih, show recordStarts pos (r :: rs) =
      recordStarts.go (pos + 8 + r.data.size) rs (#[].push pos) from rfl, ih]
    simp

/-- The first record starts at the position, and the next one after its header and data. -/
theorem recordStarts_cons (pos : Nat) (record : Record) (rest : List Record) :
    recordStarts pos (record :: rest) =
      pos :: recordStarts (pos + 8 + record.data.size) rest := by
  rw [show recordStarts pos (record :: rest) =
    recordStarts.go (pos + 8 + record.data.size) rest (#[].push pos) from rfl, recordStarts_go]
  rfl

/-! ### Sizes -/

/-- No records take no bytes. -/
@[simp] theorem encodedSize_nil : encodedSize [] = 0 := rfl

/-- A record takes its 8-byte header and its data, before the records after it. -/
@[simp] theorem encodedSize_cons (record : Record) (records : List Record) :
    encodedSize (record :: records) = 8 + record.data.size + encodedSize records := by
  simp [encodedSize]

/-- Joined records take the bytes of the first ones, then those of the others. -/
@[simp] theorem encodedSize_append (left right : List Record) :
    encodedSize (left ++ right) = encodedSize left + encodedSize right := by
  simp [encodedSize]

/-- Each position of the records is at most the end of all of them. -/
theorem le_of_mem_recordStarts (records : List Record) :
    ∀ (pos s : Nat), s ∈ recordStarts pos records → s ≤ pos + encodedSize records := by
  induction records with
  | nil => intro pos s hs; simp [recordStarts, recordStarts.go] at hs
  | cons r rs ih =>
    intro pos s hs
    rw [recordStarts_cons, List.mem_cons] at hs
    rw [encodedSize_cons]
    rcases hs with rfl | hs
    · omega
    · have := ih _ _ hs
      omega

/-- The positions of joined records: those of the first, then those of the second after them. -/
theorem recordStarts_append (pos : Nat) (left right : List Record) :
    recordStarts pos (left ++ right) =
      recordStarts pos left ++ recordStarts (pos + encodedSize left) right := by
  induction left generalizing pos with
  | nil => simp [recordStarts, recordStarts.go]
  | cons r rs ih =>
    rw [List.cons_append, recordStarts_cons, recordStarts_cons, ih, encodedSize_cons,
      List.cons_append]
    congr 3
    omega

/-- The bytes of encoded records have the size of their headers and data. -/
private theorem size_foldr_encode (records : List Record) :
    (records.foldr (fun record out =>
      encodeHeader record.type record.data.size ++ record.data ++ out) .empty).size =
        encodedSize records := by
  induction records with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.foldr_cons, ByteArray.size_append, size_encodeHeader, ih, encodedSize_cons]

/-- The bytes that the encoding gives have the size of the headers and the data of the records. -/
theorem size_of_encode_eq_ok {records : List Record} {bytes : ByteArray}
    (h : encode records = .ok bytes) : bytes.size = encodedSize records := by
  rw [(encode_eq_ok_iff.mp h).2, size_foldr_encode]

/-- Each record starts at or after the position of the first. -/
private theorem le_of_mem_recordStarts_zip {pos : Nat} {records : List Record}
    {located : Nat × Record} (member : located ∈ (recordStarts pos records).zip records) :
    pos ≤ located.1 := by
  induction records generalizing pos with
  | nil => simp at member
  | cons r rs ih =>
    rw [recordStarts_cons, List.zip_cons_cons] at member
    rcases List.mem_cons.mp member with rfl | later
    · exact Nat.le_refl _
    · have := ih later
      omega

/-- Each record starts at or after the end of every record before it, header and data included. -/
theorem end_le_of_recordStarts_zip {pos : Nat} {records : List Record}
    {pre rest : List (Nat × Record)} {start : Nat} {record : Record}
    (split : (recordStarts pos records).zip records = pre ++ (start, record) :: rest)
    {located : Nat × Record} (member : located ∈ rest) :
    start + 8 + record.data.size ≤ located.1 := by
  induction records generalizing pos pre with
  | nil => simp at split
  | cons r rs ih =>
    rw [recordStarts_cons, List.zip_cons_cons] at split
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at split
      obtain ⟨⟨rfl, rfl⟩, tail⟩ := split
      exact le_of_mem_recordStarts_zip (tail ▸ member)
    | cons _ pre =>
      simp only [List.cons_append, List.cons.injEq] at split
      exact ih split.2

/-- Each record starts after the start of every record before it. -/
theorem lt_of_recordStarts_zip {pos : Nat} {records : List Record}
    {pre rest : List (Nat × Record)} {start : Nat} {record : Record}
    (split : (recordStarts pos records).zip records = pre ++ (start, record) :: rest)
    {located : Nat × Record} (member : located ∈ rest) : start < located.1 := by
  have := end_le_of_recordStarts_zip split member
  omega

/-- In the bytes of records after a prefix, each record sits at its position. -/
private theorem record_at_foldr (records : List Record) (pre : ByteArray)
    -- Every record has fewer than `2^32` bytes of data.
    (h : ∀ record ∈ records, record.data.size < 2 ^ 32)
    -- Record `k` is one of the records.
    (k : Nat) (hk : k < records.length) :
    -- After `pre`, the header at the position of record `k` reads as its type and data length.
    readHeader (pre ++ records.foldr (fun record out =>
        encodeHeader record.type record.data.size ++ record.data ++ out) .empty)
        ((recordStarts pre.size records).getD k 0) =
        .ok { type := records[k].type, length := records[k].data.size } ∧
      -- The bytes after the 8-byte header at that position are the data of record `k`.
      (pre ++ records.foldr (fun record out =>
        encodeHeader record.type record.data.size ++ record.data ++ out) .empty).extract
        ((recordStarts pre.size records).getD k 0 + 8)
        ((recordStarts pre.size records).getD k 0 + 8 + records[k].data.size) =
        records[k].data := by
  induction records generalizing pre k with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | cons r rs ih =>
    cases k with
    | zero =>
      rw [List.foldr_cons, recordStarts_cons]
      exact record_after pre _ r (h r List.mem_cons_self)
    | succ k =>
      have := ih (pre ++ encodeHeader r.type r.data.size ++ r.data)
        (fun r' hr' => h r' (List.mem_cons_of_mem _ hr')) k (by simpa using hk)
      rw [ByteArray.size_append, ByteArray.size_append, size_encodeHeader, ByteArray.append_assoc,
        ByteArray.append_assoc] at this
      rw [List.foldr_cons, recordStarts_cons, List.getD_cons_succ, List.getElem_cons_succ,
        ByteArray.append_assoc]
      exact this

/-- Bytes that decode from a position hold the bytes of the records read from there. -/
private theorem decodeFrom_eq_ok (bytes : ByteArray) (offset : Nat) (acc : Array Record)
    (records : List Record) (h : decodeFrom bytes offset acc = .ok records) :
    ∃ rs, records = acc.toList ++ rs ∧ (∀ r ∈ rs, r.data.size < 2 ^ 32) ∧
      bytes.extract offset bytes.size = rs.foldr (fun record out =>
        encodeHeader record.type record.data.size ++ record.data ++ out) .empty := by
  revert h
  fun_induction decodeFrom bytes offset acc with
  | case1 | case2 => intro h; cases h
  | case4 offset acc hlt =>
    intro h
    cases h
    exact ⟨[], (List.append_nil _).symm, nofun, ByteArray.extract_eq_empty_iff.mpr (by omega)⟩
  | case3 offset acc hlt header hheader hdata data ih =>
    intro h
    obtain ⟨rs, rfl, hs, he⟩ := ih h
    obtain ⟨h8, hl, hx⟩ := readHeader_eq_ok hheader
    have hsize : data.size = header.length := by
      show (bytes.extract _ _).size = _
      rw [ByteArray.size_extract]
      omega
    refine ⟨⟨header.type, data⟩ :: rs, ?_, ?_, ?_⟩
    · rw [Array.toList_push, List.append_assoc, List.singleton_append]
    · rw [List.forall_mem_cons, hsize]
      exact ⟨hl, hs⟩
    · rw [ByteArray.extract_eq_extract_append_extract (offset + 8) (by omega) (by omega),
        ByteArray.extract_eq_extract_append_extract (i := offset + 8)
          (offset + 8 + header.length) (by omega) (by omega),
        he, hx, List.foldr_cons]
      dsimp only
      rw [hsize, ByteArray.append_assoc]

/-- Records read back from the bytes they encode to. -/
theorem decode_encode {records : List Record} {bytes : ByteArray}
    (h : encode records = .ok bytes) : decode bytes = .ok records := by
  obtain ⟨hs, rfl⟩ := encode_eq_ok_iff.mp h
  have := decodeFrom_foldr records .empty #[] hs
  rw [ByteArray.empty_append, ByteArray.size_empty, Array.toList_empty, List.nil_append] at this
  exact this

/-- Bytes that decode are the encoding of their records. -/
theorem encode_decode {records : List Record} {bytes : ByteArray}
    (h : decode bytes = .ok records) : encode records = .ok bytes := by
  obtain ⟨rs, rfl, hs, he⟩ := decodeFrom_eq_ok bytes 0 #[] records h
  rw [ByteArray.extract_zero_size] at he
  exact encode_eq_ok_iff.mpr ⟨hs, he⟩

/-- After bytes that decode, more bytes decode to more records exactly when they decode alone. -/
theorem decode_append_iff {x y : ByteArray} {left right : List Record}
    (hx : decode x = .ok left) :
    decode (x ++ y) = .ok (left ++ right) ↔ decode y = .ok right := by
  refine ⟨fun joined => ?_, fun hy => ?_⟩
  -- The joined records encode to the joined bytes, so the second encoding is the second bytes.
  · have encoded := encode_decode joined
    rw [encode_append, encode_decode hx] at encoded
    cases hr : encode right with
    | error => rw [hr] at encoded; cases encoded
    | ok z =>
      rw [hr] at encoded
      have same : x ++ z = x ++ y := Except.ok.inj encoded
      rw [ByteArray.append_right_inj] at same
      exact same ▸ decode_encode hr
  · apply decode_encode
    rw [encode_append, encode_decode hx, encode_decode hy]
    rfl

/-- A file decodes exactly when its records start with a Version record.

Every Version record must also have no data. -/
theorem decodeFile_eq_ok_iff {bytes : ByteArray} {records : List Record} :
    decodeFile bytes = .ok records ↔
      decode bytes = .ok records ∧ records.head?.map (·.type) = some VERSION ∧
        ∀ record ∈ records, record.type = VERSION → record.data.size = 0 := by
  unfold decodeFile
  cases h : decode bytes with
  | error e => simp [bind, Except.bind]
  | ok rs =>
    have hall : rs.all (fun record => record.type != VERSION || record.data.size == 0) = true ↔
        ∀ record ∈ rs, record.type = VERSION → record.data.size = 0 := by
      simp only [List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
      exact forall₂_congr fun r _ => by by_cases a : r.type = VERSION <;> simp [a]
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    by_cases hv : rs.head?.map (·.type) = some VERSION <;>
      by_cases ha : rs.all (fun record => record.type != VERSION || record.data.size == 0) = true
    · simp only [hv, ha, ite_true]
      constructor
      · intro h1
        cases h1
        exact ⟨rfl, hv, hall.mp ha⟩
      · rintro ⟨h2, -⟩
        exact h2
    all_goals
      constructor
      · intro h1
        simp [hv, ha] at h1
      · rintro ⟨h2, h3, h4⟩
        cases h2
        simp_all

/-- Two valid files, joined, decode as a file to their two record lists in order. -/
theorem decodeFile_append {x y : ByteArray} {left right : List Record}
    (hx : decodeFile x = .ok left) (hy : decodeFile y = .ok right) :
    decodeFile (x ++ y) = .ok (left ++ right) := by
  obtain ⟨hx, first, emptyLeft⟩ := decodeFile_eq_ok_iff.mp hx
  obtain ⟨hy, -, emptyRight⟩ := decodeFile_eq_ok_iff.mp hy
  refine decodeFile_eq_ok_iff.mpr ⟨(decode_append_iff hx).mpr hy, ?_, ?_⟩
  -- The first file has a Version record, so it starts the joined records.
  · cases left with
    | nil => simp at first
    | cons record rest => simpa using first
  -- A Version record of either file has no data.
  · intro record mem
    rcases List.mem_append.mp mem with mem | mem
    · exact emptyLeft record mem
    · exact emptyRight record mem

/-- In bytes that decode, each record sits at its position.

That position is where the sizes of the records before it put it.

Its header reads there, and its data follows the header. -/
theorem record_at {bytes : ByteArray} {records : List Record} (h : decode bytes = .ok records)
    {k : Nat} (hk : k < records.length) :
    readHeader bytes ((recordStarts 0 records).getD k 0) =
        .ok { type := records[k].type, length := records[k].data.size } ∧
      bytes.extract ((recordStarts 0 records).getD k 0 + 8)
        ((recordStarts 0 records).getD k 0 + 8 + records[k].data.size) = records[k].data := by
  obtain ⟨hs, he⟩ := encode_eq_ok_iff.mp (encode_decode h)
  have := record_at_foldr records .empty hs k hk
  rw [ByteArray.empty_append, ByteArray.size_empty] at this
  rw [he]
  exact this

/-- There is one position for each record. -/
@[simp] theorem length_recordStarts (pos : Nat) (records : List Record) :
    (recordStarts pos records).length = records.length := by
  induction records generalizing pos with
  | nil => rfl
  | cons r rs ih => simp [recordStarts_cons, ih]

/-- A position within the first records is a position of the joined records. -/
theorem getElem?_recordStarts_append_left (pos : Nat) (left right : List Record) {j : Nat}
    (h : j < left.length) :
    (recordStarts pos (left ++ right))[j]? = (recordStarts pos left)[j]? := by
  rw [recordStarts_append, List.getElem?_append_left (by simpa using h)]

/-- A position after the first records is a position of the records that follow them. -/
theorem getElem?_recordStarts_append_right (pos : Nat) (left right : List Record) (j : Nat) :
    (recordStarts pos (left ++ right))[left.length + j]? =
      (recordStarts (pos + encodedSize left) right)[j]? := by
  rw [recordStarts_append, List.getElem?_append_right (by simp)]
  simp

/-- There is one start per group. -/
theorem length_groupStarts (pos : Nat) (groups : List (List Record)) :
    (groupStarts pos groups).length = groups.length := by
  induction groups generalizing pos with
  | nil => rfl
  | cons g gs ih => simp [groupStarts, ih]

/-- Each start of a group is at most the end of all the records of the groups. -/
theorem le_of_mem_groupStarts (groups : List (List Record)) :
    ∀ (pos s : Nat), s ∈ groupStarts pos groups → s ≤ pos + encodedSize groups.flatten := by
  induction groups with
  | nil => simp [groupStarts]
  | cons g gs ih =>
    intro pos s hs
    simp only [groupStarts, List.mem_cons] at hs
    rw [List.flatten_cons, encodedSize_append]
    rcases hs with rfl | hs
    · omega
    · have := ih _ _ hs
      omega

/-- With groups of `k` records, the start of group `i` is the position of the record `k * i`. -/
theorem getElem?_groupStarts {k : Nat}
    -- The group size `k` is at least 1.
    (hk : 0 < k)
    -- `rest` is any list of records after the groups.
    (rest : List Record) :
    -- `groups` is any list of groups of records.
    ∀ (groups : List (List Record)),
    -- Every group has `k` records.
    (∀ g ∈ groups, g.length = k) →
    -- Group `i` is one of the groups.
    ∀ pos i, i < groups.length →
      -- It starts where record `k * i` of the groups, then any records, starts.
      (groupStarts pos groups)[i]? = (recordStarts pos (groups.flatten ++ rest))[k * i]?
  | [], _, _, i, hi => by simp at hi
  | g :: gs, h, pos, i, hi => by
    have hg := h g (by simp)
    rw [List.flatten_cons, List.append_assoc, recordStarts_append]
    have hl : (recordStarts pos g).length = k := by rw [length_recordStarts, hg]
    cases i with
    | zero =>
      rw [Nat.mul_zero, List.getElem?_append_left (by omega)]
      cases g with
      | nil => simp at hg; omega
      | cons r rs => simp [groupStarts, recordStarts_cons]
    | succ i =>
      rw [Nat.mul_succ, Nat.add_comm (k * i) k, List.getElem?_append_right (by omega),
        show k + k * i - (recordStarts pos g).length = k * i by omega]
      simp only [groupStarts, List.getElem?_cons_succ]
      exact getElem?_groupStarts hk rest gs (fun x hx => h x (by simp [hx])) _ i
        (by simpa using hi)

/-- In bytes that decode, a record paired with its position sits there.

Its header reads at the position, and its data follows the header. -/
theorem record_at_mem {bytes : ByteArray} {records : List Record}
    (h : decode bytes = .ok records) {pos : Nat} {r : Record}
    (hm : (pos, r) ∈ (recordStarts 0 records).zip records) :
    readHeader bytes pos = .ok { type := r.type, length := r.data.size } ∧
      bytes.extract (pos + 8) (pos + 8 + r.data.size) = r.data := by
  obtain ⟨k, hk, he⟩ := List.getElem_of_mem hm
  rw [List.getElem_zip, Prod.mk.injEq] at he
  obtain ⟨hp, hr⟩ := he
  have hk' : k < records.length := by simpa using hk
  have := record_at h hk'
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hk'),
    Option.getD_some, hp] at this
  rw [← hr]
  exact this

/-- The split gives the records before the last one, then the last one. -/
theorem splitLast_eq_some {rs front : List Record} {last : Record}
    (h : splitLast rs = some (front, last)) : rs = front ++ [last] := by
  unfold splitLast at h
  split at h
  · rename_i last' front' hrev
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [← List.reverse_reverse rs, hrev]
    simp
  · cases h

/-- The split gives a prefix and a last record exactly when they form the input. -/
theorem splitLast_eq_some_iff {rs front : List Record} {last : Record} :
    splitLast rs = some (front, last) ↔ rs = front ++ [last] := by
  refine ⟨splitLast_eq_some, ?_⟩
  rintro rfl
  simp [splitLast]

/-- The split returns no result exactly when the input is empty. -/
theorem splitLast_eq_none_iff {rs : List Record} : splitLast rs = none ↔ rs = [] := by
  unfold splitLast
  rw [← (List.reverse_eq_nil_iff : rs.reverse = [] ↔ rs = [])]
  cases rs.reverse <;> simp

/-! ### Index records -/

/-- The data of an index that reads has 16 bytes plus 8 bytes per offset. -/
theorem readIndex_size {data : ByteArray} {index : Index}
    (h : readIndex data = .ok index) : data.size = 16 + 8 * index.offsets.length := by
  unfold readIndex at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · nomatch h
  rename_i hs
  obtain rfl := Except.ok.inj h
  simp only [List.length_ofFn]
  exact Decidable.of_not_not hs

/-- An offset read from 8 bytes lies in `[-2^63, 2^63)`. -/
theorem readInt64_bounds (data : ByteArray) (pos : Nat) (room : pos + 8 ≤ data.size) :
    -2 ^ 63 ≤ readInt64 data pos room ∧ readInt64 data pos room < 2 ^ 63 :=
  ⟨BitVec.le_toInt _, BitVec.toInt_lt⟩

/-- An offset read from 8 bytes, modulo `2^64`, is the same bytes read unsigned. -/
theorem readInt64_emod (data : ByteArray) (pos : Nat) (room : pos + 8 ≤ data.size) :
    (readInt64 data pos room % 2 ^ 64).toNat =
      Ssz.readUint data pos 8 room := by
  have fits := Ssz.readUint_lt data pos 8 room
  unfold readInt64
  rw [BitVec.toInt_emod_two_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, Int.toNat_natCast]

/-- An unsigned read of 8 bytes is below `2^64`. -/
theorem readUint_eight_lt (data : ByteArray) (pos : Nat) (room : pos + 8 ≤ data.size) :
    Ssz.readUint data pos 8 room < 2 ^ 64 := by
  simpa using Ssz.readUint_lt data pos 8 room

/-- The `count` words of 8 bytes from `pos`, each written back from its unsigned read. -/
theorem extract_eq_flatMap (data : ByteArray) (pos : Nat) :
    ∀ count, (room : pos + 8 * count ≤ data.size) →
      (data.extract pos (pos + 8 * count)).data.toList =
        (List.finRange count).flatMap fun i =>
          (ByteOrder.toLE 8 (Ssz.readUint data (pos + 8 * i.val) 8 (by omega))).toList
  | 0, _ => by simp
  | count + 1, h => by
    have ih := extract_eq_flatMap data pos count (by omega)
    have slice := Ssz.uintBytes_readUint_slice data (pos + 8 * count) 8 (by omega)
    simp only [List.finRange_succ_last, List.flatMap_append, List.flatMap_map, Fin.val_castSucc,
      List.flatMap_singleton, Fin.val_last, ← ih]
    rw [show pos + 8 * (count + 1) = pos + 8 * count + 8 by omega,
      ← Ssz.extract_join data (middle := pos + 8 * count) (by omega) (by omega),
      ByteArray.data_append, Array.toList_append, ← slice]
    rfl

/-- Data of `16 + 8 count` bytes is its first number, its offsets and its count, written back. -/
private theorem toList_of_size {data : ByteArray} {count : Nat} (h : data.size = 16 + 8 * count) :
    data.data.toList = (ByteOrder.toLE 8 (Ssz.readUint data 0 8 (by omega))).toList ++
      (List.ofFn fun i : Fin count => readInt64 data (8 + 8 * i.val) (by omega)).flatMap
        (fun offset => (ByteOrder.toLE 8 (offset % 2 ^ 64).toNat).toList) ++
      (ByteOrder.toLE 8 (Ssz.readUint data (data.size - 8) 8 (by omega))).toList := by
  have first := Ssz.uintBytes_readUint_slice data 0 8 (by omega)
  have last := Ssz.uintBytes_readUint_slice data (8 + 8 * count) 8 (by omega)
  have middle := extract_eq_flatMap data 8 count (by omega)
  simp only [show data.size - 8 = 8 + 8 * count by omega]
  have asMap (f : Fin count → Int) : List.ofFn f = (List.finRange count).map f := by
    simp [List.finRange, Function.comp_def]
  simp only [asMap, List.flatMap_map, readInt64_emod]
  rw [← middle]
  have whole : data = data.extract 0 8 ++ data.extract 8 (8 + 8 * count) ++
      data.extract (8 + 8 * count) (8 + 8 * count + 8) := by
    rw [Ssz.extract_join data (by omega) (by omega),
      Ssz.extract_join data (by omega) (by omega),
      show 8 + 8 * count + 8 = data.size by omega, ByteArray.extract_zero_size]
  conv => lhs; rw [whole]
  simp only [Nat.zero_add] at first
  rw [ByteArray.data_append, ByteArray.data_append, Array.toList_append, Array.toList_append,
    ← first, ← last]
  rfl

/-- Two lists of offsets in range, whose 8-byte writings agree, are the same list. -/
private theorem offsets_inj {xs ys : List Int}
    (hx : ∀ x ∈ xs, -2 ^ 63 ≤ x ∧ x < 2 ^ 63) (hy : ∀ y ∈ ys, -2 ^ 63 ≤ y ∧ y < 2 ^ 63)
    (h : xs.flatMap (fun offset => (ByteOrder.toLE 8 (offset % 2 ^ 64).toNat).toList) =
      ys.flatMap (fun offset => (ByteOrder.toLE 8 (offset % 2 ^ 64).toNat).toList)) :
    xs = ys := by
  -- On offsets in range, the 8-byte writing is injective.
  --
  -- So the lemma on joined pieces applies to the lists with their range attached.
  have joined := EthLib.Base.flatMap_inj_of_length
    (f := fun x : {x : Int // -2 ^ 63 ≤ x ∧ x < 2 ^ 63} =>
      (ByteOrder.toLE 8 (x.1 % 2 ^ 64).toNat).toList)
    (n := 8) (by decide) (fun _ => by simp)
    (fun x y hxy => Subtype.ext (by
      have := ByteOrder.toLE_inj (k := 8) (by have := x.2; simp; omega)
        (by have := y.2; simp; omega) (Vector.toList_inj.mp hxy)
      have := x.2
      have := y.2
      omega))
    (l := xs.attachWith _ hx) (l' := ys.attachWith _ hy) (by simpa using h)
  simpa using congrArg List.unattach joined

/-- Each offset takes 8 bytes. -/
theorem length_flatMap_int64Bytes (offsets : List Int) :
    (offsets.flatMap int64Bytes).length = 8 * offsets.length :=
  Base.length_flatMap_eq_mul fun _ _ => by simp [int64Bytes, uint64Bytes]

/-- The data of an index has two fixed words and one word per offset, at 8 bytes per word. -/
theorem size_encodeIndex (index : Index) :
    (encodeIndex index).size = 16 + 8 * index.offsets.length := by
  simp only [encodeIndex, ByteArray.size, List.size_toArray, List.length_append,
    length_flatMap_int64Bytes, uint64Bytes, Vector.length_toList]
  omega

/-- The data of an index record reads as an index exactly when it holds its 8-byte numbers. -/
theorem readIndex_eq_ok_iff {data : ByteArray} {index : Index} :
    -- The data reads as the index exactly when the facts below hold.
    readIndex data = .ok index ↔
      -- The first number is below `2^64`.
      index.startingNumber < 2 ^ 64 ∧
        -- The count is below `2^64`.
        index.offsets.length < 2 ^ 64 ∧
        -- Each offset lies in `[-2^63, 2^63)`.
        (∀ offset ∈ index.offsets, -2 ^ 63 ≤ offset ∧ offset < 2 ^ 63) ∧
        -- The data is the 8-byte words that the writer gives the index.
        data = encodeIndex index := by
  -- The data is that of the writer exactly when it has the list of bytes of the writer.
  have bytes : data = encodeIndex index ↔
      data.data.toList = (ByteOrder.toLE 8 index.startingNumber).toList ++
      index.offsets.flatMap (fun offset => (ByteOrder.toLE 8 (offset % 2 ^ 64).toNat).toList) ++
      (ByteOrder.toLE 8 index.offsets.length).toList := by
    constructor
    · rintro rfl
      rfl
    · intro h
      exact ByteArray.ext (Array.ext' (h.trans rfl))
  rw [bytes]
  constructor
  · intro h
    unfold readIndex at h
    split at h
    · cases h
    dsimp only at h
    split at h
    · nomatch h
    rename_i hs
    obtain rfl := Except.ok.inj h
    have hc := Decidable.of_not_not hs
    have hl := readUint_eight_lt data (data.size - 8) (by omega)
    dsimp only
    refine ⟨readUint_eight_lt data 0 (by omega), ?_, ?_, ?_⟩
    · simp only [List.length_ofFn]
      exact hl
    · intro offset ho
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ho
      exact readInt64_bounds data _ (by omega)
    · simp only [List.length_ofFn]
      exact toList_of_size hc
  · rintro ⟨hstart, hlen, hrange, hbytes⟩
    have hsize : data.size = 16 + 8 * index.offsets.length := by
      rw [bytes.mpr hbytes, size_encodeIndex]
    have hread := toList_of_size hsize
    rw [hbytes] at hread
    obtain ⟨front, hlast⟩ := List.append_inj' hread (by simp)
    obtain ⟨hfirst, hmiddle⟩ := List.append_inj front (by simp)
    have hs := ByteOrder.toLE_inj (k := 8) (by simpa using hstart)
      (by simpa using readUint_eight_lt data 0 (by omega)) (Vector.toList_inj.mp hfirst)
    have hc := ByteOrder.toLE_inj (k := 8) (by simpa using hlen)
      (by simpa using readUint_eight_lt data (data.size - 8) (by omega))
      (Vector.toList_inj.mp hlast)
    have ho := offsets_inj hrange
      (fun offset ho => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ho
        exact readInt64_bounds data _ (by omega)) hmiddle
    have h16 : ¬data.size < 16 := by omega
    have hfit : ¬data.size ≠ 16 + 8 * index.offsets.length := by omega
    unfold readIndex
    simp only [h16, ← hc, hfit, ↓reduceDIte, ← hs]
    -- The two lists use the same positions, one bounded by the count and one by the length.
    refine congrArg (fun offsets => (Except.ok {index with offsets} : Except E2storeError Index)) ?_
    refine Eq.trans ?_ ho.symm
    refine List.ext_getElem (by simp [hc]) fun i hi hi' => ?_
    simp only [List.getElem_ofFn]

/-- An index below the count of words has all 8 bytes, whatever bytes follow. -/
private theorem room_uint64Bytes {words : List Nat} {j : Nat} (back : ByteArray)
    (hj : j < words.length) :
    8 * j + 8 ≤ ((⟨(words.flatMap uint64Bytes).toArray⟩ : ByteArray) ++ back).size := by
  rw [ByteArray.size_append]
  simp only [ByteArray.size, List.size_toArray,
    Base.length_flatMap_eq_mul (f := uint64Bytes) (k := 8) (fun _ _ => by simp [uint64Bytes])]
  omega

/-- The bytes of words, then any bytes: each word reads back from its 8 bytes. -/
private theorem readUint_flatMap_uint64Bytes_append :
    ∀ (words : List Nat) (back : ByteArray) (j : Nat) (hj : j < words.length),
      -- Each word is below `2^64`.
      (∀ word ∈ words, word < 2 ^ 64) →
        -- Word `j` reads back from the 8 bytes at `8 j`, whatever bytes follow.
        Ssz.readUint (⟨(words.flatMap uint64Bytes).toArray⟩ ++ back) (8 * j) 8
          (room_uint64Bytes back hj) = words[j]
  | [], _, j, hj, _ => absurd hj (by simp)
  | word :: words, back, j, hj, fit => by
    -- The first word is the 8 bytes that SSZ writes for it.
    have front : (⟨((word :: words).flatMap uint64Bytes).toArray⟩ : ByteArray) =
        Ssz.uintBytes 8 word ++ ⟨(words.flatMap uint64Bytes).toArray⟩ := by
      apply ByteArray.ext
      simp [uint64Bytes, Ssz.uintBytes]
      rfl
    simp only [front, ByteArray.append_assoc]
    cases j with
    | zero => exact Ssz.readUint_uintBytes_prefix _ 8 word (by simpa using fit word (by simp))
    | succ j =>
      have size : (Ssz.uintBytes 8 word).size = 8 := by simp [Ssz.uintBytes, ByteArray.size]
      have room := room_uint64Bytes (words := words) (j := j) back (by simpa using hj)
      simp only [show 8 * (j + 1) = (Ssz.uintBytes 8 word).size + 8 * j by omega,
        Ssz.readUint_append _ _ _ _ room]
      exact readUint_flatMap_uint64Bytes_append words back j (by simpa using hj)
        fun x hx => fit x (by simp [hx])

/-- In the bytes of words below `2^64`, 8 bytes each, word `j` reads back from `8 j`. -/
theorem readUint_flatMap_uint64Bytes {words : List Nat} {j : Nat} (hj : j < words.length)
    (fit : ∀ word ∈ words, word < 2 ^ 64) :
    Ssz.readUint ⟨(words.flatMap uint64Bytes).toArray⟩ (8 * j) 8
      (by simpa using room_uint64Bytes .empty hj) = words[j] := by
  simpa using readUint_flatMap_uint64Bytes_append words .empty j hj fit

/-- The data that the writer gives reads back as the index, when its numbers fit in 8 bytes. -/
theorem readIndex_encodeIndex {index : Index} (start : index.startingNumber < 2 ^ 64)
    (count : index.offsets.length < 2 ^ 64)
    (range : ∀ offset ∈ index.offsets, -2 ^ 63 ≤ offset ∧ offset < 2 ^ 63) :
    readIndex (encodeIndex index) = .ok index :=
  readIndex_eq_ok_iff.mpr ⟨start, count, range, rfl⟩

/-! ### Resuming decoding at the last complete record

A header is 8 bytes: the [Version type][version] gives its empty record 8 bytes.

Bytes 6 and 7 of a header are reserved and zero in EthLib's own layout of those 8 bytes.

[version]: https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/types/0x6532.md
-/

/-- Two byte arrays agree on their first `p` bytes. -/
private def SamePrefix (b c : ByteArray) (p : Nat) : Prop :=
  p ≤ c.size ∧ b.extract 0 p = c.extract 0 p

/-- If `b` has at least `p` bytes, so does every byte array with the same first `p` bytes. -/
private theorem le_size_of_extract_eq {b c : ByteArray} {p : Nat} (hp : p ≤ b.size)
    (h : b.extract 0 p = c.extract 0 p) : p ≤ c.size := by
  have hs := congrArg ByteArray.size h
  simp only [ByteArray.size_extract] at hs
  omega

/-- Equal prefixes imply equal sub-slices within the prefix. -/
private theorem extract_eq_of_samePrefix {b c : ByteArray} {p : Nat} (h : SamePrefix b c p)
    (i j : Nat) (hj : j ≤ p) :
    b.extract i j = c.extract i j := by
  have hh := congrArg (fun a : ByteArray => a.extract i j) h.2
  simpa only [ByteArray.extract_extract, Nat.zero_add, Nat.min_eq_left hj] using hh

/-- Two byte arrays with the same first `p + 8` bytes read the same header at `p`. -/
private theorem readHeader_eq_of_samePrefix {b c : ByteArray} {p : Nat} (hb : p + 8 ≤ b.size)
    (h : SamePrefix b c (p + 8)) : readHeader b p = readHeader c p := by
  rw [← readHeader_extract b p hb, ← readHeader_extract c p h.1,
    extract_eq_of_samePrefix h p (p + 8) (Nat.le_refl _)]

/-- Each byte array with the first `p` bytes of `b` decodes from `p`, after the records `acc`. -/
private def DecodeReady (b : ByteArray) (p : Nat) (acc : Array Record) : Prop :=
  ∀ c, SamePrefix b c p → decode c = decodeFrom c p acc

/-- When the record at `p` fits in `b`, resuming after it, with that record added, also works. -/
private theorem DecodeReady.advance {b : ByteArray} {p : Nat} {acc : Array Record}
    (h : DecodeReady b p acc) {u : Header} (hu : readHeader b p = .ok u)
    (hd : p + 8 + u.length ≤ b.size) :
    DecodeReady b (p + 8 + u.length)
      (acc.push { type := u.type, data := b.extract (p + 8) (p + 8 + u.length) }) := by
  intro c hc
  have hl := hc.1
  have hr := readHeader_eq_of_samePrefix (b := b) (p := p) (c := c) (by omega)
    ⟨by omega, extract_eq_of_samePrefix hc 0 _ (by omega)⟩
  rw [h c ⟨by omega, extract_eq_of_samePrefix hc 0 _ (by omega)⟩, decodeFrom.eq_1,
    ite_eq_left (by omega), ← hr, hu]
  dsimp only
  rw [ite_eq_right (by omega), extract_eq_of_samePrefix hc _ _ (by omega)]

/-- A prefix slice of `b` shares the first `p` bytes with `b`. -/
private theorem samePrefix_extract (b : ByteArray) (p q : Nat) (hl : p ≤ q) (hu : q ≤ b.size) :
    SamePrefix b (b.extract 0 q) p := by
  constructor
  · rw [ByteArray.size_extract]; omega
  · simp only [ByteArray.extract_extract, Nat.zero_add, Nat.min_eq_left hl]

/-- When no further record fits, the first `p` bytes decode to `acc`, and longer prefixes fail. -/
private theorem decode_stop (b : ByteArray) (p : Nat) (acc : Array Record)
    (hp : p ≤ b.size) (h : DecodeReady b p acc)
    (halt : ∀ u, readHeader b p = .ok u → b.size < p + 8 + u.length) :
    decode (b.extract 0 p) = .ok acc.toList ∧
      (∀ q, p < q → q ≤ b.size → ∀ rs, decode (b.extract 0 q) ≠ .ok rs) := by
  constructor
  · rw [h _ (samePrefix_extract b p p (Nat.le_refl _) hp), decodeFrom.eq_1,
      ite_eq_right (by rw [ByteArray.size_extract]; omega)]
  · intro q hq hqb rs eq
    have sz : (b.extract 0 q).size = q := by rw [ByteArray.size_extract]; omega
    rw [h _ (samePrefix_extract b p q (by omega) hqb), decodeFrom.eq_1,
      ite_eq_left (by omega)] at eq
    cases hu : readHeader (b.extract 0 q) p with
    | error e => rw [hu] at eq; cases eq
    | ok u =>
      have bound := (readHeader_eq_ok hu).1
      have bad := halt u
        ((readHeader_eq_of_samePrefix (by omega)
          (samePrefix_extract b (p + 8) q (by omega) hqb)).trans hu)
      rw [hu] at eq
      dsimp only at eq
      rw [ite_eq_left (by omega)] at eq
      cases eq

/-- From a resume point, decoding reaches a later one within `b` where no complete record fits. -/
private theorem scan_complete (b : ByteArray) (p : Nat) (acc : Array Record)
    (hp : p ≤ b.size) (h : DecodeReady b p acc) :
    ∃ q : Nat, ∃ out : Array Record, q ≤ b.size ∧ DecodeReady b q out ∧
      (∀ u, readHeader b q = .ok u → b.size < q + 8 + u.length) := by
  cases hu : readHeader b p with
  | error e => exact ⟨p, acc, hp, h, by intro u he; rw [hu] at he; cases he⟩
  | ok u =>
    by_cases hd : p + 8 + u.length ≤ b.size
    · exact scan_complete b _ _ hd (h.advance hu hd)
    · refine ⟨p, acc, hp, h, ?_⟩
      intro v hv
      rw [hu] at hv
      cases hv
      omega
termination_by b.size - p

/-- Every byte array has a last complete record boundary from which decoding can resume. -/
theorem decode_resume (b : ByteArray) :
    -- The boundary offset `p` and decoded records `acc`.
    ∃ (p : Nat) (acc : Array Record),
      -- The boundary lies within `b`.
      p ≤ b.size ∧
      -- The prefix up to `p` decodes to `acc`.
      decode (b.extract 0 p) = .ok acc.toList ∧
      -- No strictly longer prefix of `b` decodes.
      (∀ q, p < q → q ≤ b.size → ∀ rs, decode (b.extract 0 q) ≠ .ok rs) ∧
      -- Each stream with the first `p` bytes of `b` decodes from `p`, after the records `acc`.
      (∀ c : ByteArray, b.extract 0 p = c.extract 0 p → decode c = decodeFrom c p acc) ∧
      -- Either `b` ends at `p` and decodes to `acc`,
      ((p = b.size ∧ decode b = .ok acc.toList) ∨
        -- or between 1 and 7 bytes remain, so the header is truncated,
        (p < b.size ∧ b.size < p + 8 ∧ decode b = .error (.truncatedHeader p b.size)) ∨
        -- or its reserved bytes are not zero, so each stream with these `p + 8` bytes fails,
        (p + 8 ≤ b.size ∧ ∃ x y, readHeader b p = .error (.reservedNotZero x y) ∧
          ∀ c : ByteArray, b.extract 0 (p + 8) = c.extract 0 (p + 8) →
            decode c = .error (.reservedNotZero x y)) ∨
        -- or its header is valid and its data is cut.
        (∃ u, readHeader b p = .ok u ∧ b.size < p + 8 + u.length ∧
          ∀ c : ByteArray, b.extract 0 (p + 8) = c.extract 0 (p + 8) →
            -- A stream with these `p + 8` bytes then fails while it ends before the record does,
            (c.size < p + 8 + u.length → decode c = .error (.truncatedData p u.length c.size)) ∧
            -- and decodes on from the end of the record once it holds the record.
            (p + 8 + u.length ≤ c.size → decode c = decodeFrom c (p + 8 + u.length)
              (acc.push { type := u.type, data := c.extract (p + 8) (p + 8 + u.length) })))) := by
  obtain ⟨p, acc, hp, h, halt⟩ := scan_complete b 0 #[] (Nat.zero_le _) (fun _ _ => rfl)
  obtain ⟨ok, top⟩ := decode_stop b p acc hp h halt
  refine ⟨p, acc, hp, ok, top, fun c he => h c ⟨le_size_of_extract_eq hp he, he⟩, ?_⟩
  by_cases done : p = b.size
  · refine .inl ⟨done, ?_⟩
    rw [← ByteArray.extract_zero_size (b := b), ← done]
    exact ok
  right
  by_cases small : b.size < p + 8
  · refine .inl ⟨by omega, small, ?_⟩
    rw [h b ⟨hp, rfl⟩, decodeFrom.eq_1, ite_eq_left (by omega), readHeader, dite_eq_left small]
  right
  -- A stream with the same first `p + 8` bytes resumes at `p` and reads the same header there.
  have next (c : ByteArray) (he : b.extract 0 (p + 8) = c.extract 0 (p + 8)) :
      p + 8 ≤ c.size ∧ decode c = decodeFrom c p acc ∧ readHeader c p = readHeader b p :=
    have hc := le_size_of_extract_eq (by omega) he
    ⟨hc, h c ⟨by omega, extract_eq_of_samePrefix (p := p + 8) ⟨hc, he⟩ 0 _ (by omega)⟩,
      (readHeader_eq_of_samePrefix (by omega) ⟨hc, he⟩).symm⟩
  cases hu : readHeader b p with
  | error e =>
    have bad : ∃ x y, e = .reservedNotZero x y := by
      rw [readHeader, dite_eq_right small] at hu
      dsimp only at hu
      split at hu <;> cases hu
      exact ⟨_, _, rfl⟩
    obtain ⟨x, y, rfl⟩ := bad
    refine .inl ⟨by omega, x, y, rfl, fun c he => ?_⟩
    obtain ⟨hc, resume, same⟩ := next c he
    rw [resume, decodeFrom.eq_1, ite_eq_left (by omega), same, hu]
  | ok u =>
    refine .inr ⟨u, rfl, halt u hu, fun c he => ?_⟩
    obtain ⟨hc, resume, same⟩ := next c he
    rw [resume, decodeFrom.eq_1, ite_eq_left (by omega), same, hu]
    dsimp only
    constructor
    · intro hx
      rw [ite_eq_left hx]
    · intro hx
      rw [ite_eq_right (by omega)]

end EthLib.Serialization.E2store
