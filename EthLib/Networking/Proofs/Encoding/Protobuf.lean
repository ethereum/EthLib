module

public import EthLib.Networking.Encoding.Protobuf
public import EthLib.Networking.Proofs.Encoding.Varint
public import EthLib.Networking.Proofs.Encoding.ByteReader
import EthLib.Base.Proofs.CodeInjective

/-!
# Proofs: the protobuf wire format

Reading a varint, a key or a record back from its encoding returns it, whatever bytes follow.

Reading a serialized message returns its records.

The values of one field follow the order of the records.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Encoding.Protobuf

open EthLib.Networking.Encoding.Protobuf
open EthLib.Networking.Encoding

/-- Reading a varint back from its encoding returns it, and the bytes after it. -/
theorem readVarint_encode (v : UInt64) (rest : List UInt8) :
    readVarint (Varint.encode v ++ rest) = .ok (v, rest) := by
  have hlt : v.toNat < Varint.radix ^ Varint.maxLength := by
    have := v.toNat_lt_size
    simp only [UInt64.size, Varint.radix, Varint.payloadBits, Varint.maxLength] at *
    omega
  have hg : Varint.groups Varint.maxLength (Varint.encode v) = .ok (Varint.encode v) :=
    Proofs.Encoding.Varint.groups_encodeAux (by decide) hlt
  have hv : Varint.valueOf (Varint.encode v) = v.toNat :=
    Proofs.Encoding.Varint.valueOf_encodeAux hlt
  have hs : ¬ 2 ^ 64 ≤ v.toNat := by have := v.toNat_lt_size; simp [UInt64.size] at this; omega
  simp [readVarint, Proofs.Encoding.Varint.split_encode, hg, hv, hs, Except.mapError, bind,
    Except.bind, pure, Except.pure]

/-- A key of a field number below `2^29` and a wire type below 8 fits in 64 bits. -/
private theorem toNat_ofNat_key {field wire : Nat} (h29 : field < 2 ^ 29) (hw : wire < 8) :
    (UInt64.ofNat (field * 8 + wire)).toNat = field * 8 + wire := by
  rw [UInt64.toNat_ofNat_of_lt']
  simp only [UInt64.size]
  omega

/-- Reading a key returns a field number, a wire type and the bytes after it exactly when:

- the field number is from 1 to `2^29 - 1`;
- the wire type is below 8;
- the input starts with a varint of value 8 times the field number plus the wire type;
- those bytes follow the varint. -/
theorem readKey_eq_ok_iff {bytes rest : List UInt8} {field wire : Nat} :
    readKey bytes = .ok (field, wire, rest) ↔ 0 < field ∧ field < 2 ^ 29 ∧ wire < 8 ∧
      readVarint bytes = .ok (UInt64.ofNat (field * 8 + wire), rest) := by
  cases hv : readVarint bytes with
  | error e => simp [readKey, hv, bind, Except.bind]
  | ok p =>
    obtain ⟨key, r⟩ := p
    have hk : key = UInt64.ofNat (key.toNat / 8 * 8 + key.toNat % 8) := by
      rw [show key.toNat / 8 * 8 + key.toNat % 8 = key.toNat by omega, UInt64.ofNat_toNat]
    by_cases hc : key.toNat / 8 = 0 ∨ maxField < key.toNat / 8
    · simp only [readKey, hv, bind, Except.bind, hc, ↓reduceIte, throw, throwThe,
        MonadExceptOf.throw, reduceCtorEq, false_iff, Except.ok.injEq, Prod.mk.injEq, not_and]
      rintro h0 h29 hw rfl -
      have hn := toNat_ofNat_key h29 hw
      simp only [hn, maxField] at hc
      omega
    · simp only [readKey, hv, bind, Except.bind, hc, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq]
      simp only [maxField, not_or] at hc
      constructor
      · rintro ⟨rfl, rfl, rfl⟩
        exact ⟨by omega, by omega, by omega, hk, rfl⟩
      · rintro ⟨h0, h29, hw, rfl, rfl⟩
        have hn := toNat_ofNat_key h29 hw
        refine ⟨?_, ?_, rfl⟩ <;> rw [hn] <;> omega

/-- Reading a key back from its encoding returns its field number and its wire type below 8.

The field number must be in range, from 1 to `2^29 - 1`. -/
theorem readKey_encodeKey {field wire : Nat} (h0 : 0 < field) (hmax : field ≤ maxField)
    (hw : wire < 8) (rest : List UInt8) :
    readKey (encodeKey field wire ++ rest) = .ok (field, wire, rest) :=
  readKey_eq_ok_iff.mpr
    ⟨h0, by simp only [maxField] at hmax; omega, hw, readVarint_encode _ rest⟩

/-- Reading `n` bytes from `n` bytes and more returns them, and the bytes after them. -/
theorem readFixed_append {n : Nat} (bytes : Vector UInt8 n) (rest : List UInt8) :
    readFixed n (bytes.toList ++ rest) = .ok (bytes, rest) :=
  Encoding.ByteReader.vector_append _ bytes rest

/-- Reading a length-delimited value back from its encoding returns it. -/
theorem readLen_encodeValue {field : Nat} {bytes : ByteArray} (h : bytes.size < 2 ^ 64)
    (rest : List UInt8) : readLen (encodeValue field (.len bytes) ++ rest) = .ok (bytes, rest) := by
  have hn : (UInt64.ofNat bytes.size).toNat = bytes.size := by
    rw [UInt64.toNat_ofNat_of_lt']
    simpa [UInt64.size] using h
  simp only [encodeValue, List.append_assoc, readLen, readVarint_encode, bind, Except.bind]
  -- The bytes of the value are those of the object of its size.
  rw [hn, show bytes.data.toList = (⟨bytes.data, rfl⟩ : Vector UInt8 bytes.size).toList from rfl,
    readFixed_append]
  rfl

/-- A key takes at least one byte. -/
theorem encodeKey_ne_nil (field wire : Nat) : encodeKey field wire ≠ [] :=
  Proofs.Encoding.Varint.encodeAux_ne_nil (by decide)

/-- A record takes at least two bytes: its key, and a value or an end key. -/
theorem two_le_length_encodeRecord (r : Record) : 2 ≤ (encodeRecord r).length := by
  obtain ⟨field, value⟩ := r
  have hk := List.length_pos_iff.mpr (encodeKey_ne_nil field value.wireType)
  have hvar (v : UInt64) : 0 < (Varint.encode v).length := List.length_pos_iff.mpr
    (Proofs.Encoding.Varint.encodeAux_ne_nil (n := v.toNat) (fuel := Varint.maxLength) (by decide))
  simp only [encodeRecord, List.length_append]
  cases value with
  | varint v => have := hvar v; simp only [encodeValue]; exact Nat.add_le_add hk this
  | i64 bytes => simp only [encodeValue, Vector.length_toList]; omega
  | len bytes =>
    have := hvar (UInt64.ofNat bytes.size)
    simp only [encodeValue, List.length_append]
    exact Nat.le_trans (Nat.add_le_add hk this) (by omega)
  | group =>
    have := List.length_pos_iff.mpr (encodeKey_ne_nil field 4)
    simp only [encodeValue]; omega
  | i32 bytes => simp only [encodeValue, Vector.length_toList]; omega

/-- If skipping open groups succeeds within some steps, one more step gives the same bytes. -/
private theorem skipGroup_succ_of_ok {fuel : Nat} {groups : List Nat} {bytes rest : List UInt8}
    (h : skipGroup fuel groups bytes = .ok rest) :
    skipGroup (fuel + 1) groups bytes = .ok rest := by
  induction fuel generalizing groups bytes with
  | zero =>
    cases groups with
    | nil => simpa [skipGroup] using h
    | cons _ _ => simp [skipGroup] at h
  | succ fuel ih =>
    cases groups with
    | nil => simpa [skipGroup] using h
    | cons expected outer =>
      rw [skipGroup] at h ⊢
      -- An empty input fails at once, whatever the steps left.
      by_cases he : bytes.isEmpty = true
      · simp [he, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      simp only [he, Bool.false_eq_true, ite_false] at h ⊢
      cases hk : readKey bytes with
      | error e => simp [hk, bind, Except.bind] at h
      | ok k =>
        obtain ⟨field, wire, r⟩ := k
        simp only [hk, bind, Except.bind] at h ⊢
        split
        · exact ih h
        · simp only at h
          by_cases he : field = expected
          · simp only [he, ↓reduceIte] at h ⊢
            exact ih h
          · simp [he, throw, throwThe, MonadExceptOf.throw] at h
        · cases hs : readScalar wire r with
          | error e => simp [hs] at h
          | ok v => simp only [hs] at h ⊢; exact ih h

/-- If skipping open groups succeeds within some steps, any more steps give the same bytes. -/
private theorem skipGroup_add_of_ok {fuel : Nat} (k : Nat) {groups : List Nat}
    {bytes rest : List UInt8} (h : skipGroup fuel groups bytes = .ok rest) :
    skipGroup (fuel + k) groups bytes = .ok rest := by
  induction k with
  | zero => exact h
  | succ k ih => exact skipGroup_succ_of_ok ih

/-- Inside a group, a well-formed record and the bytes after it are skipped in two more steps. -/
private theorem skipGroup_encodeRecord {r : Record} (hr : r.WellFormed) {fuel expected : Nat}
    {outer : List Nat} {more rest : List UInt8}
    (h : skipGroup fuel (expected :: outer) more = .ok rest) :
    skipGroup (fuel + 2) (expected :: outer) (encodeRecord r ++ more) = .ok rest := by
  obtain ⟨field, value⟩ := r
  obtain ⟨h0, hmax, hv⟩ := hr
  have h1 := skipGroup_succ_of_ok h
  cases value with
  | varint v =>
    simp only [encodeRecord, encodeValue, Value.wireType, List.append_assoc]
    rw [skipGroup, readKey_encodeKey h0 hmax (by decide)]
    simpa [encodeKey_ne_nil, readScalar, readVarint_encode, bind, Except.bind, Except.map] using h1
  | i64 bytes =>
    simp only [encodeRecord, encodeValue, Value.wireType, List.append_assoc]
    rw [skipGroup, readKey_encodeKey h0 hmax (by decide)]
    simpa [encodeKey_ne_nil, readScalar, readFixed_append, bind, Except.bind, Except.map] using h1
  | len bytes =>
    simp only [encodeRecord, Value.wireType, List.append_assoc]
    rw [skipGroup, readKey_encodeKey h0 hmax (by decide)]
    simpa [encodeKey_ne_nil, readScalar, readLen_encodeValue hv, bind, Except.bind, Except.map]
      using h1
  | group =>
    simp only [encodeRecord, encodeValue, Value.wireType, List.append_assoc]
    rw [skipGroup, readKey_encodeKey h0 hmax (by decide)]
    simp only [bind, Except.bind]
    rw [skipGroup, readKey_encodeKey h0 hmax (by decide)]
    simpa [encodeKey_ne_nil, bind, Except.bind] using h
  | i32 bytes =>
    simp only [encodeRecord, encodeValue, Value.wireType, List.append_assoc]
    rw [skipGroup, readKey_encodeKey h0 hmax (by decide)]
    simpa [encodeKey_ne_nil, readScalar, readFixed_append, bind, Except.bind, Except.map] using h1

/-- Inside a group, well-formed records are skipped in at most two steps each. -/
private theorem skipGroup_encodeRecords {rs : List Record} (hrs : ∀ r ∈ rs, r.WellFormed)
    {fuel expected : Nat} {outer : List Nat} {more rest : List UInt8}
    (h : skipGroup fuel (expected :: outer) more = .ok rest) :
    skipGroup (fuel + 2 * rs.length) (expected :: outer) (encodeRecords rs ++ more) = .ok rest := by
  induction rs with
  | nil => simpa [encodeRecords] using h
  | cons r rs ih =>
    have hr := hrs r (by simp)
    have ih := ih fun r' hr' => hrs r' (by simp [hr'])
    have he : encodeRecords (r :: rs) ++ more = encodeRecord r ++ (encodeRecords rs ++ more) := by
      simp [encodeRecords]
    rw [he, List.length_cons, show fuel + 2 * (rs.length + 1) = fuel + 2 * rs.length + 2 by omega]
    exact skipGroup_encodeRecord hr ih

/-- The records of a sequence take at least two bytes each. -/
private theorem two_mul_length_le_encodeRecords (rs : List Record) :
    2 * rs.length ≤ (encodeRecords rs).length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have := two_le_length_encodeRecord r
    simp only [encodeRecords, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

/-- A group with a field number from 1 to `2^29 - 1` reads back as one record.

Its contents are well-formed records, and empty groups may be among them.

The record holds the field number and a group value, and the bytes after the end key remain.

The budget covers the encoded group after its first byte. -/
theorem readRecord_group {field : Nat} (h0 : 0 < field) (h29 : field < 2 ^ 29)
    {rs : List Record} (hrs : ∀ r ∈ rs, r.WellFormed) (rest : List UInt8) {fuel : Nat}
    (hfuel : (encodeKey field 3 ++ encodeRecords rs ++ encodeKey field 4).length ≤ fuel + 1) :
    readRecord fuel (encodeKey field 3 ++ encodeRecords rs ++ encodeKey field 4 ++ rest) =
      .ok ({ field, value := .group }, rest) := by
  have hmax : field ≤ maxField := by simp only [maxField]; omega
  have hend : skipGroup 1 [field] (encodeKey field 4 ++ rest) = .ok rest := by
    rw [skipGroup, readKey_encodeKey h0 hmax (by decide)]
    simp [encodeKey_ne_nil, skipGroup, bind, Except.bind]
  have hs := skipGroup_encodeRecords hrs hend
  have hl := two_mul_length_le_encodeRecords rs
  have hk := List.length_pos_iff.mpr (encodeKey_ne_nil field 4)
  have hk3 := List.length_pos_iff.mpr (encodeKey_ne_nil field 3)
  -- The budget covers the two steps of each record inside, and the end key.
  obtain ⟨k, rfl⟩ : ∃ k, fuel = 1 + 2 * rs.length + k :=
    ⟨_, (Nat.add_sub_of_le (by simp only [List.length_append] at hfuel; omega)).symm⟩
  simp only [readRecord, List.append_assoc]
  rw [readKey_encodeKey h0 hmax (by decide)]
  simp [bind, Except.bind, skipGroup_add_of_ok k hs, pure, Except.pure]

/-- Reading a well-formed record back from its encoding returns it.

Its key needs a field number in range, and a length-delimited value is shorter than `2^64` bytes.

The budget covers the encoded record after its first byte. -/
theorem readRecord_encodeRecord {r : Record} (h : r.WellFormed) (rest : List UInt8) {fuel : Nat}
    (hfuel : (encodeRecord r).length ≤ fuel + 1) :
    readRecord fuel (encodeRecord r ++ rest) = .ok (r, rest) := by
  obtain ⟨field, value⟩ := r
  obtain ⟨h0, hmax, hv⟩ := h
  cases value with
  | varint v =>
    simp [readRecord, encodeRecord, encodeValue, Value.wireType, List.append_assoc,
      readKey_encodeKey h0 hmax, readScalar, readVarint_encode, bind, Except.bind, pure,
      Except.pure, Except.map]
  | i64 bytes =>
    simp [readRecord, encodeRecord, encodeValue, Value.wireType, List.append_assoc,
      readKey_encodeKey h0 hmax, readScalar, readFixed_append, bind, Except.bind, pure,
      Except.pure, Except.map]
  | len bytes =>
    simp only [readRecord, encodeRecord, Value.wireType, List.append_assoc]
    rw [readKey_encodeKey h0 hmax (by decide)]
    simp [readScalar, readLen_encodeValue hv, bind, Except.bind, pure, Except.pure, Except.map]
  | group =>
    -- A group value is encoded empty: its start key, then its end key at once.
    simpa [encodeRecord, encodeValue, Value.wireType, encodeRecords, List.append_assoc] using
      readRecord_group (rs := []) h0 (Nat.lt_of_le_of_lt hmax (by simp [maxField])) (by simp) rest
        (fuel := fuel)
        (by simpa [encodeRecord, encodeValue, Value.wireType, encodeRecords] using hfuel)
  | i32 bytes =>
    simp [readRecord, encodeRecord, encodeValue, Value.wireType, List.append_assoc,
      readKey_encodeKey h0 hmax, readScalar, readFixed_append, bind, Except.bind, pure,
      Except.pure, Except.map]

/-- The loop reads back well-formed records from their encoding, given one step per input byte. -/
theorem records_go_encodeRecords {rs : List Record} (h : ∀ r ∈ rs, r.WellFormed)
    (fuel : Nat) (hfuel : (encodeRecords rs).length ≤ fuel) (acc : List Record) :
    records.go fuel (encodeRecords rs) acc = .ok (acc.reverse ++ rs) := by
  induction rs generalizing fuel acc with
  | nil => simp [encodeRecords, records.go]
  | cons r rs ih =>
    have hr := h r (by simp)
    have h2 := two_le_length_encodeRecord r
    have he : encodeRecords (r :: rs) = encodeRecord r ++ encodeRecords rs := by
      simp [encodeRecords]
    rw [he, List.length_append] at hfuel
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    have hne : encodeRecord r ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨b, bs, hb⟩ := List.exists_cons_of_ne_nil hne
    rw [he, hb]
    simp only [List.cons_append, records.go]
    rw [← List.cons_append, ← hb, readRecord_encodeRecord hr _ (by omega)]
    simp only [bind, Except.bind]
    rw [ih (fun r' hr' => h r' (by simp [hr'])) fuel (by omega)]
    simp

/-- Reading the records of an encoded sequence of well-formed records returns the sequence. -/
theorem records_encodeRecords {rs : List Record} (h : ∀ r ∈ rs, r.WellFormed) :
    records (encodeRecords rs) = .ok rs := by
  have := records_go_encodeRecords h _ (Nat.le_refl _) []
  simpa [records] using this

/-- The bytes of a serialized message are the encoding of its records. -/
theorem toList_serialize (rs : List Record) :
    (serialize rs).data.toList = encodeRecords rs := by
  simp [serialize]

/-- A serialized message is as long as the encoding of its records. -/
theorem size_serialize (rs : List Record) :
    (serialize rs).size = (encodeRecords rs).length := by
  simp [serialize, ByteArray.size]

/-- A length-delimited value is no longer than the encoding of a sequence that holds it. -/
theorem size_le_of_mem {rs : List Record} {n : Nat} {b : ByteArray} (h : lenRecord n b ∈ rs) :
    b.size ≤ (encodeRecords rs).length := by
  induction rs with
  | nil => simp at h
  | cons r rs ih =>
    simp only [encodeRecords, List.flatMap_cons, List.length_append] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · simp only [lenRecord, encodeRecord, encodeValue, List.length_append, Array.length_toList]
      have : b.data.size = b.size := rfl
      omega
    · have := ih h; omega

/-- A length-delimited value in a message shorter than `2^64` bytes is shorter too. -/
theorem size_lt_of_mem {rs : List Record} {n : Nat} {b : ByteArray} (hm : lenRecord n b ∈ rs)
    (h : (serialize rs).size < 2 ^ 64) : b.size < 2 ^ 64 := by
  have := size_le_of_mem hm
  rw [size_serialize] at h
  omega

/-- Reading the records of a serialized message returns them.

Every field number must be in range, and the message shorter than `2^64` bytes. -/
theorem records_serialize {rs : List Record}
    (hf : ∀ r ∈ rs, 0 < r.field ∧ r.field ≤ maxField) (h : (serialize rs).size < 2 ^ 64) :
    records (serialize rs).data.toList = .ok rs := by
  have hw : ∀ r ∈ rs, r.WellFormed := by
    intro ⟨n, v⟩ hr
    refine ⟨(hf _ hr).1, (hf _ hr).2, ?_⟩
    cases v with
    | len b => exact size_lt_of_mem hr h
    | _ => trivial
  rw [toList_serialize, records_encodeRecords hw]

/-- With no records, a field has no values. -/
theorem valuesOf_nil (field : Nat) : valuesOf [] field = [] := rfl

/-- A record of the field puts its value first; a record of another field adds nothing. -/
theorem valuesOf_cons (r : Record) (rs : List Record) (field : Nat) :
    valuesOf (r :: rs) field =
      if r.field = field then r.value :: valuesOf rs field else valuesOf rs field := by
  by_cases h : r.field = field <;> simp [valuesOf, h]

/-- The values of two sequences of records follow one another. -/
theorem valuesOf_append (rs rs' : List Record) (field : Nat) :
    valuesOf (rs ++ rs') field = valuesOf rs field ++ valuesOf rs' field := by
  simp [valuesOf]

/-- The length-delimited values of one field, in the order of the records. -/
def lenValues (rs : List Record) (field : Nat) : List ByteArray :=
  (valuesOf rs field).filterMap fun
    | .len bytes => some bytes
    | _ => none

/-- The length-delimited values of two sequences of records follow one another. -/
theorem lenValues_append (rs rs' : List Record) (field : Nat) :
    lenValues (rs ++ rs') field = lenValues rs field ++ lenValues rs' field := by
  simp [lenValues, valuesOf_append]

/-- A length-delimited record of the field has its one value. -/
theorem lenValues_singleton_self (n : Nat) (b : ByteArray) :
    lenValues [{ field := n, value := .len b }] n = [b] := by
  simp [lenValues, valuesOf]

/-- A record of another field adds no value to the field that is read. -/
theorem lenValues_singleton_of_ne {f n : Nat} (v : Value) (h : f ≠ n) :
    lenValues [{ field := f, value := v }] n = [] := by
  simp [lenValues, valuesOf, h]

/-- Two errors with one code come from one constructor. -/
theorem _root_.EthLib.Networking.Encoding.Protobuf.ProtobufError.code_injective
    (e₁ e₂ : ProtobufError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective ProtobufError.code


open EthLib.Networking.Encoding

theorem radix_eq : Varint.radix = 128 := rfl

theorem pow_nine : (128 : Nat) ^ 9 = 2 ^ 63 := by
  rw [show (128 : Nat) = 2 ^ 7 from rfl, ← Nat.pow_mul]

theorem valueOf_append (a b : List UInt8) :
    Varint.valueOf (a ++ b) = Varint.valueOf a + 128 ^ a.length * Varint.valueOf b := by
  induction a with
  | nil => simp [Varint.valueOf]
  | cons x a ih =>
    simp only [List.cons_append, Varint.valueOf, ih, List.length_cons, radix_eq, Nat.pow_succ]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 128 (128 ^ a.length), Nat.add_assoc]

theorem valueOf_lt (a : List UInt8) : Varint.valueOf a < 128 ^ a.length := by
  induction a with
  | nil => simp [Varint.valueOf]
  | cons x a ih =>
    simp only [Varint.valueOf, List.length_cons, radix_eq, Nat.pow_succ]
    have h1 : x.toNat % 128 < 128 := Nat.mod_lt _ (by omega)
    have h2 : 128 * Varint.valueOf a + 128 ≤ 128 ^ a.length * 128 := by
      rw [Nat.mul_comm (128 ^ a.length)]
      have := Nat.mul_le_mul_left 128 (Nat.succ_le_of_lt ih)
      rw [Nat.mul_succ] at this
      exact this
    omega

theorem groups_snoc (a : List UInt8) (x : UInt8) (fuel : Nat)
    (ha : ∀ c ∈ a, Varint.continuation ≤ c.toNat) (hx : x.toNat < Varint.continuation)
    (hf : a.length < fuel) : Varint.groups fuel (a ++ [x]) = .ok (a ++ [x]) := by
  induction a generalizing fuel with
  | nil =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      rw [List.nil_append]
      show (if x.toNat < Varint.continuation then (.ok [x] : Except Varint.VarintError (List UInt8))
        else (Varint.groups fuel []).map (x :: ·)) = .ok [x]
      simp only [hx, ↓reduceIte]
  | cons b a ih =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have hb : ¬ b.toNat < Varint.continuation :=
        Nat.not_lt.mpr (ha b (List.mem_cons_self ..))
      simp only [List.cons_append, Varint.groups, hb, ↓reduceIte]
      rw [ih fuel (fun c hc => ha c (List.mem_cons_of_mem _ hc)) (by simp at hf; omega)]
      rfl

theorem groups_ok {fuel : Nat} {bs gs : List UInt8} (h : Varint.groups fuel bs = .ok gs) :
    gs = bs ∧ ∃ a x, bs = a ++ [x] ∧ (∀ c ∈ a, Varint.continuation ≤ c.toNat) ∧
      x.toNat < Varint.continuation ∧ a.length < fuel := by
  induction fuel generalizing bs gs with
  | zero =>
    cases bs with
    | nil => simp [Varint.groups] at h
    | cons b bs => simp [Varint.groups] at h
  | succ fuel ih =>
    cases bs with
    | nil => simp [Varint.groups] at h
    | cons b bs =>
      by_cases hb : b.toNat < Varint.continuation
      · cases bs with
        | nil =>
          have e := groups_snoc [] b (fuel + 1) (by simp) hb (by simp)
          rw [List.nil_append] at e
          rw [e] at h
          cases h
          exact ⟨rfl, [], b, rfl, by simp, hb, by simp⟩
        | cons c cs =>
          have e : Varint.groups (fuel + 1) (b :: c :: cs) =
              .error (.trailingBytes (c :: cs).length) := by
            show (if b.toNat < Varint.continuation then
                (.error (.trailingBytes (c :: cs).length) : Except Varint.VarintError (List UInt8))
              else (Varint.groups fuel (c :: cs)).map (b :: ·)) = _
            simp only [hb, ↓reduceIte]
          rw [e] at h
          cases h
      · simp only [Varint.groups, hb, ↓reduceIte] at h
        cases hg : Varint.groups fuel bs with
        | error e => rw [hg] at h; cases h
        | ok gs' =>
          rw [hg] at h
          cases h
          obtain ⟨rfl, a, x, rfl, ha, hx, hl⟩ := ih hg
          refine ⟨rfl, b :: a, x, rfl, ?_, hx, by simp; omega⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact Nat.le_of_not_lt hb
          · exact ha c hc

theorem groups_ne_overflow (fuel : Nat) (bs : List UInt8) (n : Nat) :
    Varint.groups fuel bs ≠ .error (.overflow n) := by
  induction fuel generalizing bs with
  | zero =>
    cases bs with
    | nil => simp [Varint.groups]
    | cons b bs => simp [Varint.groups]
  | succ fuel ih =>
    cases bs with
    | nil => simp [Varint.groups]
    | cons b bs =>
      by_cases hb : b.toNat < Varint.continuation
      · cases bs with
        | nil =>
          have e := groups_snoc [] b (fuel + 1) (by simp) hb (by simp)
          rw [List.nil_append] at e
          rw [e]
          exact fun h => by cases h
        | cons c cs =>
          have e : Varint.groups (fuel + 1) (b :: c :: cs) =
              .error (.trailingBytes (c :: cs).length) := by
            show (if b.toNat < Varint.continuation then
                (.error (.trailingBytes (c :: cs).length) : Except Varint.VarintError (List UInt8))
              else (Varint.groups fuel (c :: cs)).map (b :: ·)) = _
            simp only [hb, ↓reduceIte]
          rw [e]
          exact fun h => by cases h
      · simp only [Varint.groups, hb, ↓reduceIte]
        cases hg : Varint.groups fuel bs with
        | error e =>
          intro h
          cases h
          exact ih bs hg
        | ok gs' => exact fun h => by cases h

theorem findIdx_snoc (a : List UInt8) (x : UInt8)
    (ha : ∀ c ∈ a, Varint.continuation ≤ c.toNat) (hx : x.toNat < Varint.continuation) :
    (a ++ [x]).findIdx (·.toNat < Varint.continuation) = a.length := by
  induction a with
  | nil => simp [List.findIdx_cons, hx]
  | cons b a ih =>
    have hb : ¬ b.toNat < Varint.continuation := Nat.not_lt.mpr (ha b (List.mem_cons_self ..))
    rw [List.cons_append, List.findIdx_cons, ih (fun c hc => ha c (List.mem_cons_of_mem _ hc))]
    simp [hb]

theorem shape_of_overflow (bytes : List UInt8) (n : Nat)
    (h : Protobuf.readVarint bytes = .error (.varint (.overflow n))) :
    (∀ c ∈ bytes.take 9, 0x80 ≤ c.toNat) ∧
      (∃ x : UInt8, bytes[9]? = some x ∧ 2 ≤ x.toNat ∧ x.toNat < 0x80) ∧
        n = Varint.valueOf (bytes.take 10) := by
  have hc : Varint.continuation = 0x80 := rfl
  unfold Protobuf.readVarint at h
  generalize hs : Varint.split bytes = sp at h
  obtain ⟨head, rest⟩ := sp
  dsimp only at h
  cases hg : Varint.groups Varint.maxLength head with
  | error e =>
    simp only [hg, Except.mapError, bind, Except.bind, Except.error.injEq,
      Protobuf.ProtobufError.varint.injEq] at h
    subst h
    exact absurd hg (groups_ne_overflow _ _ _)
  | ok gs =>
    obtain ⟨rfl, a, x, rfl, ha, hx, hl⟩ := groups_ok hg
    by_cases ho : 2 ^ 64 ≤ Varint.valueOf (a ++ [x])
    · simp only [hg, Except.mapError, bind, Except.bind, ho, ↓reduceIte, throw, throwThe,
        MonadExceptOf.throw, Except.error.injEq, Protobuf.ProtobufError.varint.injEq,
        Varint.VarintError.overflow.injEq] at h
      subst h
      have hxv : Varint.valueOf [x] = x.toNat := by
        simp only [Varint.valueOf, radix_eq]; omega
      have ho' := ho
      rw [valueOf_append, hxv] at ho'
      have hml : Varint.maxLength = 10 := rfl
      rw [hml] at hl
      have hx1 : x.toNat ≤ 127 := by rw [hc] at hx; omega
      have hlen : a.length = 9 := by
        refine Nat.le_antisymm (by omega) (Nat.le_of_not_lt fun hne => ?_)
        have hle : a.length + 1 ≤ 9 := by omega
        have hp : 128 ^ (a.length + 1) ≤ 128 ^ 9 := Nat.pow_le_pow_right (by omega) hle
        have hva := valueOf_lt a
        have : Varint.valueOf a + 128 ^ a.length * x.toNat < 128 ^ (a.length + 1) := by
          rw [Nat.pow_succ]
          have := Nat.mul_le_mul_left (128 ^ a.length) hx1
          omega
        have h63 : (128 : Nat) ^ 9 = 2 ^ 63 := pow_nine
        omega
      have h9 : (128 : Nat) ^ 9 = 2 ^ 63 := pow_nine
      have hlt := valueOf_lt a
      rw [hlen, h9] at hlt
      rw [hlen, h9] at ho'
      have hx2 : 2 ≤ x.toNat := by
        refine Nat.le_of_not_lt fun hx2 => ?_
        have hx3 : x.toNat ≤ 1 := by omega
        have := Nat.mul_le_mul_left (2 ^ 63) hx3
        omega
      have hk := List.take_append_drop
        ((bytes.take Varint.maxLength).findIdx (·.toNat < Varint.continuation) + 1) bytes
      have hs1 := congrArg Prod.fst hs
      simp only [Varint.split] at hs1
      rw [hs1] at hk
      rw [← hk]
      refine ⟨?_, ⟨x, ?_, hx2, by omega⟩, ?_⟩
      · intro c hcm
        rw [← hc]
        apply ha c
        rw [List.append_assoc, List.take_append_of_le_length (by omega),
          List.take_of_length_le (by omega)] at hcm
        exact hcm
      · rw [List.append_assoc, List.getElem?_append_right (by omega), hlen]
        rfl
      · rw [List.take_append_of_le_length (by simp [hlen]),
          List.take_of_length_le (by simp [hlen])]
    · simp only [hg, Except.mapError, bind, Except.bind, ho, ↓reduceIte, pure, Except.pure,
        reduceCtorEq] at h

theorem overflow_of_shape (bytes : List UInt8) (n : Nat)
    (ha : ∀ c ∈ bytes.take 9, 0x80 ≤ c.toNat) (x : UInt8) (h9 : bytes[9]? = some x)
    (hx2 : 2 ≤ x.toNat) (hx : x.toNat < 0x80) (hn : n = Varint.valueOf (bytes.take 10)) :
    Protobuf.readVarint bytes = .error (.varint (.overflow n)) := by
  have hc : Varint.continuation = 0x80 := rfl
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp h9
  obtain ⟨a, r, rfl, hal⟩ : ∃ a r, bytes = a ++ x :: r ∧ a.length = 9 := by
    refine ⟨bytes.take 9, bytes.drop 10, ?_, by simp; omega⟩
    conv => lhs; rw [← List.take_append_drop 9 bytes]
    rw [List.drop_eq_getElem_cons hlt, heq]
  have ht9 : (a ++ x :: r).take 9 = a := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have ht10 : (a ++ x :: r).take 10 = a ++ [x] := by
    rw [List.take_append, List.take_of_length_le (by omega), hal]
    rfl
  have hd10 : (a ++ x :: r).drop 10 = r := by
    rw [List.drop_append, List.drop_of_length_le (by omega), hal]
    rfl
  rw [ht9] at ha
  rw [ht10] at hn
  have ha' : ∀ c ∈ a, Varint.continuation ≤ c.toNat := by rw [hc]; exact ha
  have h1 : x.toNat < Varint.continuation := by rw [hc]; exact hx
  have hsplit : Varint.split (a ++ x :: r) = (a ++ [x], r) := by
    have hml : Varint.maxLength = 10 := rfl
    simp only [Varint.split, hml, ht10, findIdx_snoc a x ha' h1, hal, hd10]
  have hxv : Varint.valueOf [x] = x.toNat := by
    simp only [Varint.valueOf, radix_eq]; omega
  have h9' : (128 : Nat) ^ 9 = 2 ^ 63 := pow_nine
  have hv : Varint.valueOf (a ++ [x]) = Varint.valueOf a + 2 ^ 63 * x.toNat := by
    rw [valueOf_append, hxv, hal, h9']
  have hgr : Varint.groups Varint.maxLength (a ++ [x]) = .ok (a ++ [x]) :=
    groups_snoc a x _ ha' h1 (by rw [hal]; show 9 < 10; omega)
  have hm := Nat.mul_le_mul_left (2 ^ 63) hx2
  have ho : 2 ^ 64 ≤ Varint.valueOf (a ++ [x]) := by rw [hv]; omega
  subst hn
  unfold Protobuf.readVarint
  rw [hsplit]
  dsimp only
  simp only [hgr, Except.mapError, bind, Except.bind, ho, ↓reduceIte, throw, throwThe,
    MonadExceptOf.throw]

/-- `Protobuf.readVarint` fails with `overflow n` iff 9 continued bytes precede `0x02..0x7f`.

Varints of 9 bytes or fewer never overflow, and ten-byte varints ending in `0x00` or `0x01` fit. -/
theorem readVarint_overflow_iff (bytes : List UInt8) (n : Nat) :
    EthLib.Networking.Encoding.Protobuf.readVarint bytes =
        .error (.varint (.overflow n)) ↔
      (∀ c ∈ bytes.take 9, 0x80 ≤ c.toNat) ∧
        (∃ x : UInt8, bytes[9]? = some x ∧ 2 ≤ x.toNat ∧ x.toNat < 0x80) ∧
          n = EthLib.Networking.Encoding.Varint.valueOf (bytes.take 10) :=
  ⟨shape_of_overflow bytes n, fun ⟨ha, ⟨x, h9, hx2, hx⟩, hn⟩ =>
    overflow_of_shape bytes n ha x h9 hx2 hx hn⟩

end EthLib.Networking.Proofs.Encoding.Protobuf
