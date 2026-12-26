module

public import EthLib.Base.Bytes

/-!
# Proofs: `Bytes`

The bytes of a fixed-size object have its length, and reading them returns the object.

The module also covers the exclusive or of byte strings, and the bytes of joins and slices.

It covers reads and writes of one byte too.

It ends with facts about byte arrays that Lean core lacks, such as loops over their bytes.
-/

@[expose] public section

namespace EthLib.Base

/-- A fixed-size object serializes to exactly its own length. -/
@[simp] theorem size_bytesOfVector {n : Nat} (v : Vector UInt8 n) :
    (bytesOfVector v).size = n := v.size_toArray

/-- A read of a buffer gives the entries of its array of bytes, from the offset on.

Proofs rewrite with it to reason about the array of bytes. -/
theorem readBytes_eq_ofFn_data (b : ByteArray) (offset n : Nat) (h : offset + n ≤ b.size) :
    readBytes b offset n h =
      Vector.ofFn fun i => b.data[offset + i.val]'(by simp only [ByteArray.size] at h; omega) :=
  rfl

/-- Byte `j` of a read of `n` bytes is the byte of the buffer at `offset + j`. -/
theorem getElem_readBytes {b : ByteArray} {offset n j : Nat} (h : offset + n ≤ b.size)
    (hj : j < n) : (readBytes b offset n h)[j] = b[offset + j] :=
  Vector.getElem_ofFn ..

/-- Reading the bytes of an object returns that object. -/
@[simp] theorem readBytes_bytesOfVector {n : Nat} (v : Vector UInt8 n) (h) :
    readBytes (bytesOfVector v) 0 n h = v := by
  apply Vector.ext
  intro i hi
  simp [readBytes_eq_ofFn_data, bytesOfVector]

/-- A read of a slice of a buffer is a read of the buffer, from the start of the slice on. -/
theorem readBytes_extract (b : ByteArray) (i j o n : Nat) (h : o + n ≤ (b.extract i j).size)
    (h' : i + o + n ≤ b.size) : readBytes (b.extract i j) o n h = readBytes b (i + o) n h' := by
  ext k hk
  simp only [readBytes, Vector.getElem_ofFn, ByteArray.getElem_extract]
  congr 1
  omega

/-- The bytes of a read of a buffer are the slice of the buffer that it reads. -/
theorem bytesOfVector_readBytes (b : ByteArray) (o n : Nat) (h : o + n ≤ b.size) :
    bytesOfVector (readBytes b o n h) = b.extract o (o + n) := by
  apply ByteArray.ext
  apply Array.ext
  · simp [bytesOfVector]
    omega
  · intro i h1 h2
    simp [bytesOfVector, readBytes]
    rfl

/-- Two objects with the same bytes are the same object. -/
theorem bytesOfVector_injective {n : Nat} :
    Function.Injective (bytesOfVector (n := n)) := by
  -- The bytes are the object's array, and the array determines the vector.
  intro v w h
  exact Vector.toArray_inj.mp (congrArg ByteArray.data h)

/-- A buffer read as an object of its own size has the same bytes. -/
@[simp] theorem bytesOfVector_mk_data {n : Nat} (b : ByteArray) (h : b.data.size = n) :
    bytesOfVector (⟨b.data, h⟩ : Vector UInt8 n) = b := rfl

/-- An array of the wanted length reads as its own elements. -/
theorem exactArray?_of_size_eq {α : Type} {n : Nat} {a : Array α} (h : a.size = n) :
    exactArray? n a = some ⟨a, h⟩ :=
  dite_eq_left h

/-- An array of any other length reads as nothing. -/
theorem exactArray?_of_size_ne {α : Type} {n : Nat} {a : Array α} (h : a.size ≠ n) :
    exactArray? n a = none :=
  dite_eq_right h

/-- The elements of a vector, read back at its length, give the vector. -/
@[simp] theorem exactArray?_toArray {α : Type} {n : Nat} (v : Vector α n) :
    exactArray? n v.toArray = some v :=
  exactArray?_of_size_eq v.size_toArray

/-- An array of the wanted length reads as its own elements. -/
theorem exactArray_of_size_eq {α ε : Type} {n : Nat} {a : Array α} (bad : Nat → ε)
    (h : a.size = n) : exactArray n a bad = .ok ⟨a, h⟩ := by
  simp [exactArray, exactArray?_of_size_eq h]

/-- An array of any other length gives the error built from its length. -/
theorem exactArray_of_size_ne {α ε : Type} {n : Nat} {a : Array α} (bad : Nat → ε)
    (h : a.size ≠ n) : exactArray n a bad = .error (bad a.size) := by
  simp [exactArray, exactArray?_of_size_ne h]

/-- The elements of a vector, read back at its length, give the vector. -/
@[simp] theorem exactArray_toArray {α ε : Type} {n : Nat} (v : Vector α n) (bad : Nat → ε) :
    exactArray n v.toArray bad = .ok v :=
  exactArray_of_size_eq bad v.size_toArray

/-- An array reads as a vector exactly when the vector has the elements of the array. -/
theorem exactArray_eq_ok_iff {α ε : Type} {n : Nat} {a : Array α} {bad : Nat → ε}
    {v : Vector α n} : exactArray n a bad = .ok v ↔ v.toArray = a := by
  by_cases h : a.size = n
  · rw [exactArray_of_size_eq bad h]
    constructor
    · intro made
      cases made
      rfl
    · rintro rfl
      rfl
  · rw [exactArray_of_size_ne bad h]
    constructor
    · intro made
      cases made
    · rintro rfl
      exact absurd v.size_toArray h

/-- An array fails to read exactly when it has another length, with the error for that length. -/
theorem exactArray_eq_error_iff {α ε : Type} {n : Nat} {a : Array α} {bad : Nat → ε} {e : ε} :
    exactArray n a bad = .error e ↔ a.size ≠ n ∧ e = bad a.size := by
  by_cases h : a.size = n
  · simp [exactArray_of_size_eq bad h, h]
  · simp [exactArray_of_size_ne bad h, h, eq_comm]

/-- A vector read from an array has the elements of that array. -/
theorem toArray_of_exactArray? {α : Type} {n : Nat} {a : Array α} {v : Vector α n}
    (h : exactArray? n a = some v) : v.toArray = a := by
  unfold exactArray? at h
  split at h
  · cases h
    rfl
  · cases h

/-- The bytes of an object, read back at its size, give the object. -/
@[simp] theorem exactBytes?_bytesOfVector {n : Nat} (v : Vector UInt8 n) :
    exactBytes? n (bytesOfVector v) = some v :=
  exactArray?_toArray v

/-- A buffer of the wanted length reads as its own bytes. -/
theorem exactBytes?_of_size_eq {n : Nat} {b : ByteArray} (h : b.size = n) :
    exactBytes? n b = some ⟨b.data, h⟩ :=
  exactArray?_of_size_eq h

/-- A buffer of any other length reads as nothing. -/
theorem exactBytes?_of_size_ne {n : Nat} {b : ByteArray} (h : b.size ≠ n) :
    exactBytes? n b = none :=
  exactArray?_of_size_ne h

/-- A buffer of the wanted length reads as its own bytes. -/
theorem exactBytes_of_size_eq {ε : Type} {n : Nat} {b : ByteArray} (bad : Nat → ε)
    (h : b.size = n) : exactBytes n b bad = .ok ⟨b.data, h⟩ :=
  exactArray_of_size_eq bad h

/-- A buffer of any other length gives the error built from its length. -/
theorem exactBytes_of_size_ne {ε : Type} {n : Nat} {b : ByteArray} (bad : Nat → ε)
    (h : b.size ≠ n) : exactBytes n b bad = .error (bad b.size) :=
  exactArray_of_size_ne bad h

/-- A buffer built from an object's array, read back at its size, gives the object. -/
@[simp] theorem exactBytes_mk_toArray {ε : Type} {n : Nat} (v : Vector UInt8 n) (bad : Nat → ε) :
    exactBytes n ⟨v.toArray⟩ bad = .ok v :=
  exactBytes_of_size_eq (b := ⟨v.toArray⟩) bad v.size_toArray

/-- The bytes of a vector, read back at its size, give the vector. -/
@[simp] theorem exactBytes_bytesOfVector {ε : Type} {n : Nat} (v : Vector UInt8 n) (bad : Nat → ε) :
    exactBytes n (bytesOfVector v) bad = .ok v :=
  exactArray_toArray v bad

/-- A buffer reads as an object exactly when the object has the bytes of the buffer. -/
theorem exactBytes_eq_ok_iff {ε : Type} {n : Nat} {b : ByteArray} {bad : Nat → ε}
    {v : Vector UInt8 n} : exactBytes n b bad = .ok v ↔ v.toArray = b.data :=
  exactArray_eq_ok_iff

/-- A buffer fails to read exactly when it has another length, with the error for that length. -/
theorem exactBytes_eq_error_iff {ε : Type} {n : Nat} {b : ByteArray} {bad : Nat → ε} {e : ε} :
    exactBytes n b bad = .error e ↔ b.size ≠ n ∧ e = bad b.size :=
  exactArray_eq_error_iff

/-- An object read from a buffer has the bytes of that buffer. -/
theorem bytesOfVector_of_exactBytes? {n : Nat} {b : ByteArray} {v : Vector UInt8 n}
    (h : exactBytes? n b = some v) : bytesOfVector v = b := by
  rw [bytesOfVector, toArray_of_exactArray? h]

/-- An object read from a buffer, with an error for a wrong length, has the bytes of that buffer. -/
theorem bytesOfVector_of_exactBytes_eq_ok {ε : Type} {n : Nat} {b : ByteArray} {bad : Nat → ε}
    {v : Vector UInt8 n} (h : exactBytes n b bad = .ok v) : bytesOfVector v = b := by
  rw [bytesOfVector, exactBytes_eq_ok_iff.mp h]

/-- A byte of an object is the byte at the same index of its bytes. -/
theorem getElem_eq_get!_bytesOfVector {n : Nat} (v : Vector UInt8 n) (i : Nat) (h : i < n) :
    v[i] = (bytesOfVector v).get! i := by
  change v.toArray[i]'(by simpa using h) = v.toArray[i]!
  exact (getElem!_pos v.toArray i (by simpa using h)).symm

/-- Writing a byte of an object writes the same byte of its bytes. -/
theorem bytesOfVector_set {n : Nat} (v : Vector UInt8 n) (i : Nat) (x : UInt8) (h : i < n) :
    bytesOfVector (v.set i x h) = (bytesOfVector v).set! i x := by
  change ByteArray.mk (v.toArray.set i x (by simpa using h)) =
    ByteArray.mk (v.toArray.setIfInBounds i x)
  rw [Array.setIfInBounds_def, dite_eq_left (by simpa using h)]

/-- The exclusive or of two byte strings does not depend on their order. -/
theorem xorBytes_comm {n : Nat} (a b : Vector UInt8 n) : xorBytes a b = xorBytes b a := by
  apply Vector.ext
  intro i hi
  simp [xorBytes, UInt8.xor_comm]

/-- Applying the same byte string twice gives back the first string. -/
@[simp] theorem xorBytes_xorBytes_cancel_right {n : Nat} (a b : Vector UInt8 n) :
    xorBytes (xorBytes a b) b = a := by
  apply Vector.ext
  intro i hi
  simp [xorBytes, UInt8.xor_assoc]

/-! ## One byte of a buffer -/

/-- A byte of the buffer is the byte of its array, or zero past its end. -/
theorem byteAtOrZero_eq_getD (data : ByteArray) (i : Nat) : byteAtOrZero data i = data.data.getD i 0 := by
  unfold byteAtOrZero
  split
  · rename_i h
    simp [Array.getD_eq_getD_getElem?, ByteArray.getElem_eq_getElem_data,
      Array.getElem?_eq_getElem (by simpa [← ByteArray.size_data] using h)]
  · rename_i h
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none
      (by simpa [← ByteArray.size_data] using Nat.le_of_not_lt h)]

/-- Byte `i` of the byte array built from a list is entry `i` of the list, or zero past its end. -/
theorem byteAtOrZero_mk (l : List UInt8) (i : Nat) : byteAtOrZero ⟨l.toArray⟩ i = l.getD i 0 := by
  simp [byteAtOrZero_eq_getD, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- Byte `i < n` of the buffer that holds `n` bytes is byte `i` of them. -/
theorem byteAtOrZero_bytesOfVector {n : Nat} (v : Vector UInt8 n) {i : Nat} (h : i < n) :
    byteAtOrZero (bytesOfVector v) i = v[i] := by
  simp [byteAtOrZero_eq_getD, bytesOfVector, Array.getD_eq_getD_getElem?, h]

/-- A byte within the buffer reads as itself. -/
theorem byteAtOrZero_of_lt {data : ByteArray} {i : Nat} (h : i < data.size) :
    byteAtOrZero data i = data[i] := by
  simp [byteAtOrZero, h]

/-- Past the end of the buffer every byte reads as zero. -/
theorem byteAtOrZero_of_size_le {data : ByteArray} {i : Nat} (h : data.size ≤ i) :
    byteAtOrZero data i = 0 := by
  simp [byteAtOrZero_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h]

/-- A byte of two strings joined is a byte of the first, or of the second past its end. -/
theorem byteAtOrZero_append (a b : ByteArray) (i : Nat) :
    byteAtOrZero (a ++ b) i = if i < a.size then byteAtOrZero a i else byteAtOrZero b (i - a.size) := by
  have hs := @ByteArray.size_append a b
  unfold byteAtOrZero
  by_cases ha : i < a.size
  · rw [ite_eq_left ha, dite_eq_left ha, dite_eq_left (show i < (a ++ b).size by omega),
      ByteArray.getElem_append_left ha]
  · rw [ite_eq_right ha]
    by_cases hb : i - a.size < b.size
    · rw [dite_eq_left hb, dite_eq_left (show i < (a ++ b).size by omega),
        ByteArray.getElem_append_right (Nat.le_of_not_lt ha)]
    · rw [dite_eq_right hb, dite_eq_right (show ¬i < (a ++ b).size by omega)]

/-- Padding the buffer with zero bytes on the right changes no byte. -/
theorem byteAtOrZero_append_zeros (data : ByteArray) (n i : Nat) :
    byteAtOrZero (data ++ ByteArray.mk (Array.replicate n 0)) i = byteAtOrZero data i := by
  rw [byteAtOrZero_append]
  split
  · rfl
  · rw [byteAtOrZero_eq_getD, Nat.not_lt.mp ‹_› |> byteAtOrZero_of_size_le |>.symm]
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> rfl

/-- A byte of a slice is the byte at the same offset from its start, or zero past its end. -/
theorem byteAtOrZero_extract (b : ByteArray) (start stop j : Nat) :
    byteAtOrZero (b.extract start stop) j
      = if start + j < min stop b.size then byteAtOrZero b (start + j) else 0 := by
  have hs := @ByteArray.size_extract b start stop
  have hm := Nat.min_le_right stop b.size
  unfold byteAtOrZero
  by_cases hj : start + j < min stop b.size
  · rw [ite_eq_left hj, dite_eq_left (show j < (b.extract start stop).size by omega),
      dite_eq_left (show start + j < b.size by omega), ByteArray.getElem_extract]
  · rw [ite_eq_right hj, dite_eq_right (show ¬j < (b.extract start stop).size by omega)]

/-- Two strings of one size are equal when they agree on every byte. -/
theorem eq_of_byteAtOrZero {a b : ByteArray} (size : a.size = b.size)
    (bytes : ∀ i, byteAtOrZero a i = byteAtOrZero b i) : a = b := by
  apply ByteArray.ext
  apply Array.ext size
  intro i ha hb
  have h := bytes i
  unfold byteAtOrZero at h
  rw [dite_eq_left (show i < a.size from ha), dite_eq_left (show i < b.size from hb)] at h
  exact h

/-- Writing one byte of a buffer changes that byte and no other. -/
theorem byteAtOrZero_set {acc : ByteArray} {i : Nat} (h : i < acc.size) (v : UInt8) (j : Nat) :
    byteAtOrZero (acc.set i v h) j = if j = i then v else byteAtOrZero acc j := by
  have hs : (acc.set i v h).size = acc.size := by
    simp only [ByteArray.set, ByteArray.size, Array.size_set]
  unfold byteAtOrZero
  by_cases hj : j = i
  · subst hj
    rw [ite_eq_left rfl, dite_eq_left (show j < (acc.set j v h).size by omega)]
    simp [ByteArray.set, ByteArray.getElem_eq_getElem_data]
  · rw [ite_eq_right hj]
    by_cases hlt : j < acc.size
    · rw [dite_eq_left (show j < (acc.set i v h).size by omega), dite_eq_left hlt]
      simp [ByteArray.set, ByteArray.getElem_eq_getElem_data, Array.getElem_set, Ne.symm hj]
    · rw [dite_eq_right (show ¬j < (acc.set i v h).size by omega), dite_eq_right hlt]

/-- A byte of the exclusive or is the exclusive or of both bytes, or zero past the first string. -/
theorem byteAtOrZero_xorByteArray (a b : ByteArray) (j : Nat) :
    byteAtOrZero (xorByteArray a b) j = if j < a.size then byteAtOrZero a j ^^^ byteAtOrZero b j else 0 := by
  -- From index `i` on, the loop XORs each byte of the buffer with the byte of `b`.
  suffices ∀ i acc, byteAtOrZero (xorByteArray.go b i acc) j =
      if i ≤ j ∧ j < acc.size then byteAtOrZero acc j ^^^ byteAtOrZero b j else byteAtOrZero acc j by
    rw [xorByteArray, this 0 a]
    by_cases hj : j < a.size
    · simp [hj]
    · simp [hj, byteAtOrZero_of_size_le (Nat.le_of_not_lt hj)]
  intro i acc
  induction i, acc using xorByteArray.go.induct b with
  | case1 i acc h ih =>
    rw [xorByteArray.go, dite_eq_left h, ih, byteAtOrZero_set h]
    have hs : (acc.set i (acc[i] ^^^ byteAtOrZero b i) h).size = acc.size := by
      simp only [ByteArray.set, ByteArray.size, Array.size_set]
    rw [hs]
    by_cases hji : j = i
    · subst hji
      have hacc : acc[j] = byteAtOrZero acc j := by unfold byteAtOrZero; rw [dite_eq_left h]
      simp [hacc, h, show ¬(j + 1 ≤ j) by omega]
    · by_cases hle : i + 1 ≤ j ∧ j < acc.size
      · simp [hji, hle, show i ≤ j by omega]
      · have : ¬(i ≤ j ∧ j < acc.size) := by omega
        simp [hji, hle, this]
  | case2 i acc h =>
    rw [xorByteArray.go, dite_eq_right h]
    have : ¬(i ≤ j ∧ j < acc.size) := by omega
    simp [this]

/-- Applying the same string twice gives back the first string. -/
@[simp] theorem xorByteArray_xorByteArray_cancel_right (a b : ByteArray) :
    xorByteArray (xorByteArray a b) b = a := by
  apply eq_of_byteAtOrZero (by rw [xorByteArray_size, xorByteArray_size])
  intro j
  rw [byteAtOrZero_xorByteArray, byteAtOrZero_xorByteArray, xorByteArray_size]
  by_cases hj : j < a.size
  · simp [hj, UInt8.xor_assoc]
  · simp [hj, byteAtOrZero_of_size_le (Nat.le_of_not_lt hj)]

/-! ## Joins of pieces -/

/-- A fold that appends pieces appends them after its start. -/
theorem foldl_append_eq_append_foldl {α : Type} (f : α → ByteArray) (l : List α)
    (acc : ByteArray) :
    l.foldl (fun acc a => acc ++ f a) acc = acc ++ l.foldl (fun acc a => acc ++ f a) .empty := by
  induction l generalizing acc with
  | nil => simp [ByteArray.append_empty]
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [ih (acc ++ _), ih (ByteArray.empty ++ _), ByteArray.empty_append, ByteArray.append_assoc]

/-- Two lists of pieces of one positive size that join to the same bytes have the same pieces. -/
theorem map_eq_of_foldl_append_eq {α : Type} {f : α → ByteArray} {n : Nat} (hn : 0 < n)
    (size : ∀ a, (f a).size = n) {xs ys : List α}
    (h : xs.foldl (fun acc a => acc ++ f a) .empty = ys.foldl (fun acc a => acc ++ f a) .empty) :
    xs.map f = ys.map f := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b ys =>
      -- The empty list joins to no bytes, and any other list to at least `n`.
      rw [List.foldl_cons, foldl_append_eq_append_foldl f ys, ByteArray.empty_append] at h
      have := congrArg ByteArray.size h
      simp only [List.foldl_nil, ByteArray.size_empty, ByteArray.size_append, size] at this
      omega
  | cons a xs ih =>
    cases ys with
    | nil =>
      rw [List.foldl_cons, foldl_append_eq_append_foldl f xs, ByteArray.empty_append] at h
      have := congrArg ByteArray.size h
      simp only [List.foldl_nil, ByteArray.size_empty, ByteArray.size_append, size] at this
      omega
    | cons b ys =>
      rw [List.foldl_cons, List.foldl_cons, foldl_append_eq_append_foldl f xs,
        foldl_append_eq_append_foldl f ys, ByteArray.empty_append,
        ByteArray.empty_append] at h
      -- The first pieces have one size, so they are the first `n` bytes of both sides.
      have hab := ByteArray.append_inj_left h ((size a).trans (size b).symm)
      rw [hab, ByteArray.append_right_inj] at h
      rw [List.map_cons, List.map_cons, hab, ih h]

/-! ## Facts about byte arrays missing from Lean core -/

/-- Bytes built from an array have the size of that array. -/
@[simp] theorem byteArray_size_mk (a : Array UInt8) : (ByteArray.mk a).size = a.size := rfl

/-- A read of bytes built from an array is the read of that array. -/
@[simp] theorem byteArray_getElem_mk (a : Array UInt8) (i : Nat)
    (inside : i < (ByteArray.mk a).size) :
    (ByteArray.mk a)[i] = a[i]'inside :=
  rfl

/-- Bytes built from an empty array are the empty bytes. -/
@[simp] theorem byteArray_mk_empty : ByteArray.mk #[] = .empty := rfl

/-- Joining bytes built from two arrays gives the bytes built from the joined arrays. -/
@[simp] theorem byteArray_mk_append_mk (a b : Array UInt8) :
    ByteArray.mk a ++ ByteArray.mk b = ByteArray.mk (a ++ b) :=
  ByteArray.ext ByteArray.data_append

/-- A slice of bytes built from an array is built from the same slice of that array. -/
@[simp] theorem byteArray_mk_extract (a : Array UInt8) (start stop : Nat) :
    (ByteArray.mk a).extract start stop = ByteArray.mk (a.extract start stop) :=
  ByteArray.ext ByteArray.data_extract

-- The two slices below are cases of lemmas of Lean core, in a form that `simp` can use.

/-- The slice of a join that covers its first part is that part. -/
@[simp] theorem byteArray_extract_append_size (a b : ByteArray) : (a ++ b).extract 0 a.size = a :=
  ByteArray.extract_append_eq_left rfl

/-- The slice of a join that starts past a front and covers the next part is that part. -/
@[simp] theorem byteArray_extract_append_append_size (a b c : ByteArray) :
    (a ++ (b ++ c)).extract a.size (a.size + b.size) = b := by
  -- Past the front, the slice reads the rest, where the part comes first.
  simpa using ByteArray.extract_append_size_add (a := a) (b := b ++ c) (i := 0) (j := b.size)

/-- An optional read of bytes is the same read of the array that holds them. -/
theorem byteArray_getElem?_eq_data (b : ByteArray) (i : Nat) : b[i]? = b.data[i]? := by
  -- Both reads test the same bound, since the bytes and their array have one size.
  by_cases h : i < b.size
  · rw [getElem?_pos b i h, getElem?_pos b.data i h]; rfl
  · rw [getElem?_neg b i h, getElem?_neg b.data i h]

/-- An optional read of bytes built from an array is the read of that array. -/
@[simp] theorem byteArray_getElem?_mk (a : Array UInt8) (i : Nat) :
    (ByteArray.mk a)[i]? = a[i]? :=
  byteArray_getElem?_eq_data _ i

/-- A read of joined bytes reads the first part below its size, and the second part past it. -/
theorem byteArray_getElem?_append (a b : ByteArray) (i : Nat) :
    (a ++ b)[i]? = if i < a.size then a[i]? else b[i - a.size]? := by
  simp only [byteArray_getElem?_eq_data, ByteArray.data_append, Array.getElem?_append]
  rfl

/-- Bytes whose first byte is `first` are that byte followed by the rest. -/
theorem byteArray_singleton_append_extract_one {bytes : ByteArray} {first : UInt8}
    (head : bytes.data[0]? = some first) :
    ByteArray.mk #[first] ++ bytes.extract 1 bytes.size = bytes := by
  obtain ⟨⟨list⟩⟩ := bytes
  cases list with
  | nil => simp at head
  | cons byte rest =>
    obtain rfl : byte = first := by simpa using head
    apply ByteArray.ext
    simp [List.extract]

/-- The defaulting read of a byte array is its defaulting index read. -/
private theorem get!_eq_getElem! (b : ByteArray) (i : Nat) : b.get! i = b[i]! := by
  change b.data[i]! = b[i]!
  by_cases h : i < b.size
  · rw [getElem!_pos b.data i h, getElem!_pos b i h]; rfl
  · rw [getElem!_neg b.data i h, getElem!_neg b i h]

/-- A defaulting write inside the array is read back by the defaulting read. -/
theorem byteArray_get!_set!_self (b : ByteArray) {j : Nat} (v : UInt8)
    (hj : j < b.size) : (b.set! j v).get! j = v := by
  rw [get!_eq_getElem!, ByteArray.getElem!_set!_self _ _ _ hj]

/-- A defaulting write leaves every other byte unchanged. -/
theorem byteArray_get!_set!_ne (b : ByteArray) {i j : Nat} (v : UInt8)
    (hne : i ≠ j) : (b.set! j v).get! i = b.get! i := by
  rw [get!_eq_getElem!, get!_eq_getElem!, ByteArray.getElem!_set!_ne _ _ _ _ (Ne.symm hne)]

/-- Two arrays of one size are equal when their defaulting reads agree inside them. -/
theorem byteArray_ext_get! {a b : ByteArray} (hsz : a.size = b.size)
    (h : ∀ i, i < a.size → a.get! i = b.get! i) : a = b :=
  ByteArray.ext_getElem hsz fun i hi1 hi2 => by
    have same := h i hi1
    rwa [get!_eq_getElem!, get!_eq_getElem!, getElem!_pos a i hi1, getElem!_pos b i hi2] at same

/-- Writing the same position twice keeps only the second write. -/
theorem byteArray_set!_set! (b : ByteArray) (j : Nat) (u v : UInt8) :
    (b.set! j u).set! j v = b.set! j v := by
  -- Compare the two arrays byte by byte.
  refine byteArray_ext_get! (by rw [ByteArray.size_set!, ByteArray.size_set!,
    ByteArray.size_set!]) (fun i hi => ?_)
  rw [ByteArray.size_set!, ByteArray.size_set!] at hi
  by_cases hij : i = j
  -- At the written position both sides hold the second value.
  · subst hij
    rw [byteArray_get!_set!_self _ _ (by rw [ByteArray.size_set!]; exact hi),
      byteArray_get!_set!_self _ _ hi]
  -- Elsewhere both sides hold the original byte.
  · rw [byteArray_get!_set!_ne _ _ hij, byteArray_get!_set!_ne _ _ hij,
      byteArray_get!_set!_ne _ _ hij]

/-- Writing a byte back to where it was read leaves the array unchanged. -/
theorem byteArray_set!_get!_self (b : ByteArray) {j : Nat} (hj : j < b.size) :
    b.set! j (b.get! j) = b := by
  -- Compare the two arrays byte by byte.
  refine byteArray_ext_get! (ByteArray.size_set! b j _) (fun i hi => ?_)
  rw [ByteArray.size_set!] at hi
  by_cases hij : i = j
  -- At the written position the new byte is the old byte.
  · subst hij; exact byteArray_get!_set!_self b _ hj
  -- Elsewhere nothing changed.
  · exact byteArray_get!_set!_ne b _ hij

/-- A loop over a buffer with `i` bytes left runs as a loop over the last `i` bytes of its list.

With `i + 1` bytes left, it reads byte `size - 1 - i`. -/
private theorem forIn_loop_eq_forIn_drop {β : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (as : ByteArray) (f : UInt8 → β → m (ForInStep β)) :
    ∀ (i : Nat) (h : i ≤ as.size) (b : β),
      ByteArray.forIn.loop as f i h b = forIn (as.data.toList.drop (as.size - i)) b f := by
  have hl : as.data.toList.length = as.size := Array.length_toList
  intro i
  induction i with
  | zero =>
    intro h b
    rw [ByteArray.forIn.loop.eq_1, Nat.sub_zero, ← hl, List.drop_length]
    rfl
  | succ i ih =>
    intro h b
    have hlt : as.size - (i + 1) < as.data.toList.length := by omega
    rw [ByteArray.forIn.loop.eq_2, List.drop_eq_getElem_cons hlt, List.forIn_cons]
    -- With `i + 1` bytes left, the loop reads the first of them.
    have hget : as[as.size - 1 - i] = as.data.toList[as.size - (i + 1)] := by
      simp only [Array.getElem_toList, show as.size - 1 - i = as.size - (i + 1) by omega]
      rfl
    -- The loop step binds its bound proofs with `have`, so `dsimp only` drops them first.
    dsimp only
    rw [hget]
    congr 1
    funext r
    cases r with
    | done b => rfl
    | yield b =>
      dsimp only
      rw [ih]
      congr 2
      omega

/-- A loop over the bytes of a buffer runs as a loop over the list of its bytes, in order. -/
theorem forIn_eq_forIn_toList {β : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (as : ByteArray) (b : β) (f : UInt8 → β → m (ForInStep β)) :
    forIn as b f = forIn as.data.toList b f := by
  show ByteArray.forIn.loop as f as.size (Nat.le_refl _) b = _
  rw [forIn_loop_eq_forIn_drop, Nat.sub_self, List.drop_zero]

/-- Joining byte strings onto a start adds up their sizes. -/
theorem byteArray_size_foldl_append (parts : List ByteArray) (start : ByteArray) :
    (parts.foldl (· ++ ·) start).size = start.size + (parts.map (·.size)).sum := by
  induction parts generalizing start with
  | nil => simp
  | cons r rest ih =>
    simp only [List.foldl_cons, ih, ByteArray.size_append, List.map_cons, List.sum_cons]
    omega

/-- Records of one width joined onto a start: the slice at the offset of a record is that record. -/
theorem byteArray_extract_foldl_append {parts : List ByteArray} {width : Nat}
    (hsizes : ∀ part ∈ parts, part.size = width) (start : ByteArray)
    (i : Nat) (hi : i < parts.length) :
    (parts.foldl (· ++ ·) start).extract
      (start.size + width * i) (start.size + width * (i + 1)) = parts[i] := by
  induction parts generalizing start i with
  | nil => exact (Nat.not_lt_zero i hi).elim
  | cons part rest ih =>
    have hsize := hsizes part List.mem_cons_self
    rw [List.foldl_cons]
    cases i with
    | zero =>
      -- Split the join into the bytes before the record, the record itself, and the tail.
      have hfold : rest.foldl (· ++ ·) (start ++ part) =
          (start ++ part) ++ rest.foldl (· ++ ·) .empty := by
        simpa only [ByteArray.append_empty] using
          (List.foldl_hom ((start ++ part) ++ ·) (g₁ := (· ++ ·)) (g₂ := (· ++ ·))
            (l := rest) (init := ByteArray.empty) fun _ _ => ByteArray.append_assoc)
      rw [hfold, ByteArray.append_assoc]
      simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_one, List.getElem_cons_zero,
        hsize] using byteArray_extract_append_append_size start part
          (rest.foldl (· ++ ·) .empty)
    | succ i =>
      -- Past the head record, each offset grows by one record width.
      have hshift (j : Nat) :
          (start ++ part).size + width * j = start.size + width * (j + 1) := by
        rw [ByteArray.size_append, hsize, Nat.mul_succ]
        omega
      simpa only [hshift, List.getElem_cons_succ] using
        ih (fun r hr => hsizes r (List.mem_cons_of_mem _ hr)) (start ++ part) i
          (Nat.lt_of_succ_lt_succ hi)

/-- Packing the list view of a byte array recovers that array. -/
@[simp] theorem toByteArray_data_toList (bytes : ByteArray) :
    bytes.data.toList.toByteArray = bytes := by
  apply ByteArray.ext
  simp

/-- A list packs into a byte array exactly when it is the list of that array's bytes. -/
theorem toByteArray_eq_iff {bytes : List UInt8} {packed : ByteArray} :
    bytes.toByteArray = packed ↔ bytes = packed.data.toList := by
  constructor
  · rintro rfl
    simp
  · rintro rfl
    exact toByteArray_data_toList packed

/-- A byte array rebuilt from the list of its bytes is itself. -/
theorem byteArray_mk_toArray_toList (bytes : ByteArray) :
    (⟨bytes.data.toList.toArray⟩ : ByteArray) = bytes := by
  simp

/-- Two byte arrays with the same list of bytes are equal. -/
theorem byteArray_eq_of_toList {a b : ByteArray} (h : a.data.toList = b.data.toList) : a = b :=
  ByteArray.ext (Array.toList_inj.mp h)

/-- The UTF-8 bytes of a text decode back to it. -/
theorem fromUTF8?_toByteArray (text : String) :
    String.fromUTF8? text.toByteArray = some text := by
  simp [String.fromUTF8?, String.fromUTF8, text.isValidUTF8]

end EthLib.Base
