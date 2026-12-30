module

public import EthLib.Base.Proofs.Hex
public import EthLib.Base.Proofs.HexDigits
public import EthLib.Serialization.JsonRpc
public import EthLib.Base.Hex
public import EthLib.Base.Except
public import EthLib.Base.Proofs.MapM
public import EthLib.Base.Proofs.Bytes
public import Std.Data.TreeMap.Raw.WF
public import Std.Data.TreeMap.Raw.Lemmas
public import Batteries.Data.List.Basic
import Batteries.Data.List.Lemmas
import EthLib.Base.Proofs.Toolchain.JsonBasic
import EthLib.Base.Proofs.Nat
import EthLib.Base.Proofs.List

/-!
# Proofs: the JSON form of the base types

This module proves that the JSON readers of the base types read back what the encoders write.

It also states exactly which text each reader accepts.
-/

public section

namespace EthLib.Serialization.JsonRpc

open EthLib.Base

/-- A rejection is that failure, never a value. -/
@[simp] theorem reject_eq {α : Type} (reason : String) : (reject reason : Read α) = .error reason :=
  rfl

/-- The decoders read the value of each digit that the hex encoder writes.

Those digits are lowercase, so this holds whether or not the decoders accept uppercase. -/
theorem asciiHexValue_hexDigitChar (upper : Bool) (n : Fin 16) :
    asciiHexValue upper (hexDigitChar n).toUInt8 = some n.val.toUInt8 := by
  decide +revert

/-- A decoded number is below the bound that the decoder checks. -/
theorem lt_of_quantity {what : String} {bits : Nat} {j : Lean.Json} {upper : Bool} {value : Nat}
    (h : quantity what bits j upper = .ok value) : value < 2 ^ bits := by
  unfold quantity at h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  -- The digit count, then the number, is compared with the bound.
  split at h
  · cases h
  dsimp only at h
  split at h
  · cases h
    assumption
  · cases h

/-- A decoded 64-bit number is the number read with the bound `2^64`, so it does not wrap. -/
theorem quantity_of_uint64 {what : String} {j : Lean.Json} {upper : Bool} {x : UInt64}
    (h : uint64 what j upper = .ok x) : quantity what 64 j upper = .ok x.toNat := by
  unfold uint64 at h
  obtain ⟨value, hq, hx⟩ := bind_ok_iff.mp h
  cases hx
  -- The value is below `2^64`, so its conversion keeps it.
  rw [hq, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (lt_of_quantity hq)]

/-- A byte string decoded with a limit has at most that many bytes. -/
theorem size_le_of_bytesMax {what : String} {n : Nat} {j : Lean.Json} {upper : Bool}
    {b : ByteArray} (h : bytesMax what n j upper = .ok b) : b.size ≤ n := by
  unfold bytesMax at h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  split at h
  · cases h
    assumption
  · cases h

/-- A 64-bit number decodes to `x` exactly when the number read with the bound `2^64` is `x`. -/
theorem uint64_eq_ok_iff {what : String} {j : Lean.Json} {upper : Bool} {x : UInt64} :
    uint64 what j upper = .ok x ↔ quantity what 64 j upper = .ok x.toNat := by
  refine ⟨quantity_of_uint64, fun h => ?_⟩
  unfold uint64
  rw [h]
  simp [bind, Except.bind, pure, Except.pure]

/-- A byte string decodes within a limit exactly when it decodes and fits the limit. -/
theorem bytesMax_eq_ok_iff {what : String} {n : Nat} {j : Lean.Json} {upper : Bool}
    {b : ByteArray} :
    bytesMax what n j upper = .ok b ↔ bytes what j upper = .ok b ∧ b.size ≤ n := by
  unfold bytesMax
  constructor
  · intro h
    obtain ⟨c, hc, h⟩ := bind_ok_iff.mp h
    split at h
    · cases h
      exact ⟨hc, by assumption⟩
    · cases h
  · rintro ⟨h, hn⟩
    rw [h]
    simp [bind, Except.bind, hn, pure, Except.pure]

/-- ASCII characters encode to their own bytes. -/
theorem ascii_utf8Encode (l : List Char) (h : ∀ c ∈ l, c.val ≤ 0x7F) :
    l.utf8Encode = (l.map fun c => c.val.toUInt8).toByteArray := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have hc : c.utf8Size = 1 := by simp [Char.utf8Size, h c (by simp)]
    rw [List.utf8Encode_cons, List.utf8Encode_singleton, ih (fun d hd => h d (by simp [hd])),
      String.utf8EncodeChar_eq_singleton hc, List.map_cons]
    exact (List.toByteArray_append (l := [c.val.toUInt8])).symm

/-- Entry `2 * i` and `2 * i + 1` of a list that holds two entries per element. -/
private theorem flatMap_pair_getElem? {α β : Type} (x y : α → β) (l : List α) (i : Nat) :
    (l.flatMap fun a => [x a, y a])[2 * i]? = l[i]?.map x ∧
    (l.flatMap fun a => [x a, y a])[2 * i + 1]? = l[i]?.map y := by
  have first := getElem?_flatMap_mul_add (f := fun a => [x a, y a]) (k := 2) (j := 0)
    (by decide) (xs := l) (fun _ _ => rfl) i
  have second := getElem?_flatMap_mul_add (f := fun a => [x a, y a]) (k := 2) (j := 1)
    (by decide) (xs := l) (fun _ _ => rfl) i
  rw [Nat.add_zero] at first
  rw [first, second]
  cases l[i]? <;> exact ⟨rfl, rfl⟩

/-- The hex digits are ASCII. -/
private theorem hexDigitChar_ascii (n : Fin 16) : (hexDigitChar n).val ≤ 0x7F := by
  revert n; decide +revert

/-- The digits after the marker `0x` of an ASCII text are the codes of its characters. -/
theorem hexDigits_ascii (what : String) (l : List Char) (h : ∀ c ∈ l, c.val ≤ 0x7F) :
    hexDigits what (.str ("0x" ++ String.ofList l)) =
      .ok (l.map fun c => c.val.toUInt8).toByteArray := by
  unfold hexDigits
  have hascii : ∀ c ∈ '0' :: 'x' :: l, c.val ≤ 0x7F := by
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · decide
    · decide
    · exact h c hc
  have hs : ("0x" ++ String.ofList l).toUTF8 =
      ('0'.val.toUInt8 :: 'x'.val.toUInt8 :: l.map fun c => c.val.toUInt8).toByteArray := by
    have : ("0x" ++ String.ofList l) = String.ofList ('0' :: 'x' :: l) := by
      apply String.ext; simp
    rw [this, String.toUTF8_eq_toByteArray, String.toByteArray_ofList, ascii_utf8Encode _ hascii]
    rfl
  simp only [hs]
  generalize l.map (fun c => c.val.toUInt8) = ds
  have h0 : '0'.val.toUInt8 = 48 := by decide
  have hx : 'x'.val.toUInt8 = 120 := by decide
  rw [h0, hx]
  have h1 : (48 :: 120 :: ds).toByteArray[0]? = some 48 := by simp
  have h2 : (48 :: 120 :: ds).toByteArray[1]? = some 120 := by simp
  simp only [h1, h2, and_self, ↓reduceIte]
  congr 1
  apply ByteArray.ext
  simp [ByteArray.data_extract]

/-- The digits after the marker `0x` of a hex encoding are the ASCII codes of its characters. -/
theorem hexDigits_hexString (what : String) (data : List UInt8) :
    hexDigits what (.str (hexString data)) =
      .ok ((data.flatMap byteHexDigits).map fun c => c.val.toUInt8).toByteArray := by
  have htext : hexString data = "0x" ++ String.ofList (data.flatMap byteHexDigits) := by
    apply String.ext
    simp [toList_hexString]
  rw [htext]
  refine hexDigits_ascii what _ fun c hc => ?_
  simp only [List.mem_flatMap, byteHexDigits, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with ⟨b, -, rfl | rfl⟩ <;> exact hexDigitChar_ascii _

/-- The high digit of a byte. -/
private def highDigit (b : UInt8) : Fin 16 := ⟨b.toNat / 16, by have := b.toNat_lt; omega⟩

/-- The low digit of a byte. -/
private def lowDigit (b : UInt8) : Fin 16 := ⟨b.toNat % 16, by omega⟩

/-- The two digits of each byte of a list, at positions `2 * i` and `2 * i + 1` of its encoding. -/
private theorem flatMap_byteHexDigits_getElem? (data : List UInt8) (i : Nat) :
    (data.flatMap byteHexDigits)[2 * i]? = data[i]?.map (fun b => hexDigitChar (highDigit b)) ∧
    (data.flatMap byteHexDigits)[2 * i + 1]? = data[i]?.map (fun b => hexDigitChar (lowDigit b)) :=
  flatMap_pair_getElem? (fun b => hexDigitChar (highDigit b)) (fun b => hexDigitChar (lowDigit b))
    data i

/-- The fact below, checked by the kernel on each of the 256 codes.

A code with a lowercase hex value is not an uppercase letter. -/
private theorem isUpper_of_asciiHexValue_false_lt : ∀ n, n < 256 →
    (asciiHexValue false n.toUInt8).isSome = true → (Char.ofUInt8 n.toUInt8).isUpper = false := by
  decide +kernel

/-- A code that is not an uppercase letter has the same value with and without uppercase.

The kernel checks it on each of the 256 codes. -/
private theorem asciiHexValue_true_eq_false_lt : ∀ n, n < 256 →
    (Char.ofUInt8 n.toUInt8).isUpper = false →
      asciiHexValue true n.toUInt8 = asciiHexValue false n.toUInt8 := by
  decide +kernel

/-- A code with a lowercase hex value is not an uppercase letter. -/
private theorem isUpper_of_asciiHexValue_false {c v : UInt8} (h : asciiHexValue false c = some v) :
    (Char.ofUInt8 c).isUpper = false := by
  have := isUpper_of_asciiHexValue_false_lt c.toNat c.toNat_lt
  rw [show c.toNat.toUInt8 = c from UInt8.ofNat_toNat, h] at this
  exact this rfl

/-- A code read with uppercase allowed has the same value under the decoder's own rule.

When that rule refuses uppercase, the code must not be an uppercase letter. -/
private theorem asciiHexValue_of_asciiHexValue_true {upper : Bool} {c v : UInt8}
    (hup : upper = false → (Char.ofUInt8 c).isUpper = false) (h : asciiHexValue true c = some v) :
    asciiHexValue upper c = some v := by
  cases upper
  · have := asciiHexValue_true_eq_false_lt c.toNat c.toNat_lt
    rw [show c.toNat.toUInt8 = c from UInt8.ofNat_toNat] at this
    rw [← this (hup rfl), h]
  · exact h

/-- A code that the decoder reads as a digit has the same value when uppercase is allowed. -/
theorem asciiHexValue_true_of_asciiHexValue {upper : Bool} {c v : UInt8}
    (h : asciiHexValue upper c = some v) : asciiHexValue true c = some v := by
  cases upper
  · have := asciiHexValue_true_eq_false_lt c.toNat c.toNat_lt
    rw [show c.toNat.toUInt8 = c from UInt8.ofNat_toNat] at this
    rw [this (isUpper_of_asciiHexValue_false h), h]
  · exact h

/-- The decoder returns the bytes whose two digits it reads at positions `2 * i` and `2 * i + 1`.

This holds when the text after `0x` has exactly two digit codes for each byte. -/
private theorem bytesOf_of_hexDigits {what : String} {upper : Bool} {j : Lean.Json}
    {ds data : List UInt8} (hj : hexDigits what j = .ok ds.toByteArray)
    (hlen : ds.length = 2 * data.length)
    (hidx : ∀ (i : Nat) (hi : i < data.length),
      ds[2 * i]?.bind (asciiHexValue upper) = some (highDigit data[i]).val.toUInt8 ∧
        ds[2 * i + 1]?.bind (asciiHexValue upper) = some (lowDigit data[i]).val.toUInt8) :
    bytesOf what upper j = .ok data.toByteArray := by
  unfold bytesOf
  rw [hj]
  simp only [bind, Except.bind, List.data_toByteArray, List.toList_toArray]
  have hsz : ds.toByteArray.size = 2 * data.length := by simpa using hlen
  have hne : ¬ (ds.toByteArray.size % 2 ≠ 0) := by omega
  -- Every code is one of the two digits of some byte, so the decoder reads a value from it.
  have hall : ∀ c ∈ ds, ∃ v, asciiHexValue upper c = some v := by
    intro c hc
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨i, rfl | rfl⟩ : ∃ i, k = 2 * i ∨ k = 2 * i + 1 := ⟨k / 2, by omega⟩
    · have h0 := (hidx i (by omega)).1
      rw [List.getElem?_eq_getElem hk, Option.bind_some] at h0
      exact ⟨_, h0⟩
    · have h1 := (hidx i (by omega)).2
      rw [List.getElem?_eq_getElem hk, Option.bind_some] at h1
      exact ⟨_, h1⟩
  -- Without uppercase, no code is an uppercase letter, so the check of case passes.
  have hany : (!upper && (ds.map Char.ofUInt8).any Char.isUpper) = false := by
    cases upper
    · simp only [Bool.not_false, Bool.true_and, List.any_eq_false, List.mem_map]
      rintro _ ⟨c, hc, rfl⟩
      obtain ⟨v, hv⟩ := hall c hc
      simp [isUpper_of_asciiHexValue_false hv]
    · rfl
  -- Each pair of codes reads, uppercase allowed, as the two digits of its byte.
  have hbytes : Base.hexBytes? (ds.map Char.ofUInt8) = some data.toByteArray := by
    refine Base.hexBytesFrom?_eq_some_iff.mpr ⟨data, by simp [hlen], ?_, fun i hi => ?_⟩
    · apply ByteArray.ext
      simp
    · obtain ⟨h0, h1⟩ := hidx i hi
      obtain ⟨c, hc, hv1⟩ := Option.bind_eq_some_iff.mp h0
      obtain ⟨d, hd, hv2⟩ := Option.bind_eq_some_iff.mp h1
      refine ⟨_, _, ?_, ?_, (Base.toUInt8_div_add_mod data[i]).symm⟩
      · rw [List.getElem?_map, hc]
        exact asciiHexValue_true_of_asciiHexValue hv1
      · rw [List.getElem?_map, hd]
        exact asciiHexValue_true_of_asciiHexValue hv2
  simp only [hne, hany, hbytes, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- The decoder reads back the bytes of their hex encoding.

This holds whether or not it accepts uppercase digits. -/
theorem bytesOf_hexString (what : String) (upper : Bool) (data : List UInt8) :
    bytesOf what upper (.str (hexString data)) = .ok data.toByteArray := by
  -- The proof rests on two facts about the encoding.
  --
  -- Its characters are ASCII.
  --
  -- It writes two digits for each byte.
  refine bytesOf_of_hexDigits (hexDigits_hexString what data)
    (by rw [List.length_map, length_flatMap_byteHexDigits]) fun i hi => ?_
  obtain ⟨h0, h1⟩ := flatMap_byteHexDigits_getElem? data i
  rw [List.getElem?_map, List.getElem?_map, h0, h1, List.getElem?_eq_getElem hi]
  have hv1 := asciiHexValue_hexDigitChar upper (highDigit data[i])
  have hv2 := asciiHexValue_hexDigitChar upper (lowDigit data[i])
  simp only [Char.toUInt8] at hv1 hv2
  exact ⟨hv1, hv2⟩

/-- The decoder of byte strings reads back the bytes of their hex encoding. -/
theorem bytes_hexString {upper : Bool} (what : String) (data : List UInt8) :
    bytes what (.str (hexString data)) upper = .ok data.toByteArray :=
  bytesOf_hexString what upper data

/-- The decoder of byte strings of a size reads back the bytes of their hex encoding. -/
theorem fixedBytes_hexString (what : String) (n : Nat) (v : Vector UInt8 n) (upper : Bool) :
    fixedBytes what n (.str (hexString v.toList)) upper = .ok v := by
  unfold fixedBytes
  rw [bytesOf_hexString]
  simp only [bind, Except.bind]
  have h : (v.toList.toByteArray).size = n := by simp
  rw [exactBytes_of_size_eq _ h]
  congr 1
  exact Vector.toArray_inj.mp (by
    simp only [List.data_toByteArray]
    rw [← Vector.toArray_toList])

/-- A field of an object decodes to a value exactly when the object holds it under that name. -/
theorem field_eq_ok_iff {what name : String} {fs : List (String × Lean.Json)} {v : Lean.Json} :
    field what fs name = .ok v ↔ fs.lookup name = some v := by
  unfold field
  cases h : fs.lookup name <;>
    simp [pure, Except.pure]

/-- A string decodes exactly from its JSON string. -/
theorem string_eq_ok_iff {what : String} {j : Lean.Json} {s : String} :
    string what j = .ok s ↔ j = .str s := by
  cases j <;> simp [string, pure, Except.pure]

/-- A list decodes exactly when the value is an array whose items each decode, in order.

Item `i` of the list is the decoded item `i` of the array. -/
theorem array_eq_ok_iff {α : Type} {what : String} {f : Lean.Json → Read α} {j : Lean.Json}
    {l : List α} :
    array what f j = .ok l ↔
      ∃ items : Array Lean.Json, j = .arr items ∧
        ∃ h : l.length = items.size, ∀ (i : Nat) (hi : i < items.size), f items[i] = .ok l[i] := by
  cases j with
  | arr items =>
    simp only [array, Lean.Json.arr.injEq, exists_eq_left', mapM_eq_ok_iff]
    simp
  -- Any other JSON value is not an array, so the read fails at once.
  | _ => simp [array]

/-- A byte string of a fixed size decodes to a vector exactly when its bytes are the vector's.

The decoder of byte strings must then return exactly those bytes, so their number is the size. -/
theorem fixedBytes_eq_ok_iff {what : String} {n : Nat} {j : Lean.Json} {upper : Bool}
    {v : Vector UInt8 n} :
    fixedBytes what n j upper = .ok v ↔ bytesOf what upper j = .ok ⟨v.toArray⟩ := by
  unfold fixedBytes
  constructor
  · intro h
    obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
    -- A string of another size fails, so the bytes have the size and form the vector.
    by_cases hs : b.size = n
    · rw [exactBytes_of_size_eq _ hs] at h
      cases h
      rw [hb]
    · rw [exactBytes_of_size_ne _ hs] at h
      cases h
  · intro h
    rw [h]
    simp only [bind, Except.bind, exactBytes_mk_toArray]

/-- An address decodes exactly when its bytes are the address's, with uppercase digits allowed. -/
theorem address_eq_ok_iff {what : String} {j : Lean.Json} {a : Address} :
    address what j = .ok a ↔ bytesOf what true j = .ok ⟨a.toArray⟩ :=
  fixedBytes_eq_ok_iff

/-! ## A number written in hex -/

/-- The value of the code of a hex digit, or zero for any other code. -/
@[expose] def digitValue (c : UInt8) : Nat := ((asciiHexValue false c).getD 0).toNat

/-- The digit that Lean core writes for a value below sixteen is the lowercase hex digit. -/
theorem digitChar_eq_hexDigitChar : ∀ n (h : n < 16),
    Nat.digitChar n = hexDigitChar ⟨n, h⟩ := by
  simp only [Base.digitChar_eq]
  decide

/-- Each digit that `Nat.toDigits 16` writes is a lowercase hex digit, read back as its value. -/
theorem asciiHexValue_digitChar (n : Nat) (hn : n < 16) :
    asciiHexValue false (Nat.digitChar n).val.toUInt8 = some n.toUInt8 ∧
      (Nat.digitChar n).val ≤ 0x7F := by
  rw [digitChar_eq_hexDigitChar n hn]
  exact ⟨asciiHexValue_hexDigitChar false ⟨n, hn⟩, hexDigitChar_ascii _⟩

/-- No digit of a positive value below sixteen is the digit `0`. -/
private theorem digitChar_ne_zero : ∀ n, n < 16 → 0 < n → ¬ Nat.digitChar n = '0' := by
  simp only [Base.digitChar_eq]
  decide

/-- The hex digits of a number are ASCII digits whose values, read from the first, give the number.

A positive number does not start with the digit `0`. -/
theorem toDigits_hex (n : Nat) :
    (∀ c ∈ Nat.toDigits 16 n, ∃ d, d < 16 ∧ c = Nat.digitChar d) ∧
      ((Nat.toDigits 16 n).map fun c => c.val.toUInt8).foldl
        (fun acc c => 16 * acc + digitValue c) 0 = n ∧
      (0 < n → (Nat.toDigits 16 n).head? ≠ some '0') := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [Nat.toDigits_eq_ite (by decide : 1 < 16)]
    split
    · rename_i hn
      refine ⟨?_, ?_, ?_⟩
      · intro c hc
        exact ⟨n, hn, by simpa using hc⟩
      · simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, digitValue]
        rw [(asciiHexValue_digitChar n hn).1]
        simp [Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : n < 256)]
      · intro hpos
        simp only [List.head?_cons, ne_eq, Option.some.injEq]
        exact digitChar_ne_zero n hn hpos
    · rename_i hn
      have hq : n / 16 < n := by omega
      obtain ⟨hall, hval, hhead⟩ := ih (n / 16) hq
      refine ⟨?_, ?_, ?_⟩
      · intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact hall c hc
        · exact ⟨n % 16, by omega, by simpa using hc⟩
      · rw [List.map_append, List.foldl_append, hval]
        simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, digitValue]
        rw [(asciiHexValue_digitChar (n % 16) (by omega)).1]
        simp [Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : n % 16 < 256)]
        omega
      · intro _
        have hne := Nat.toDigits_ne_nil (b := 16) (n := n / 16)
        obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
        have := hhead (by omega)
        rw [hx] at this ⊢
        simpa using this

/-- A digit whose code is that of `0` is the digit `0`. -/
private theorem digitChar_code_zero : ∀ n, n < 16 →
    (Nat.digitChar n).val.toUInt8 = 48 → Nat.digitChar n = '0' := by
  simp only [Base.digitChar_eq]
  decide

/-- Hex digits in either case write the fold of their values, the high digit first. -/
theorem hexNumber_eq (digits : ByteArray) :
    hexNumber digits =
      digits.data.toList.foldl (fun a c => 16 * a + ((asciiHexValue true c).getD 0).toNat) 0 := by
  rw [hexNumber, ofHexDigits_eq, List.foldl_map]

/-- Digits that all read under a rule write the fold of their values under that rule. -/
theorem hexNumber_eq_of_isSome {upper : Bool} {digits : ByteArray}
    (h : ∀ c ∈ digits.data.toList, (asciiHexValue upper c).isSome = true) :
    hexNumber digits =
      digits.data.toList.foldl (fun a c => 16 * a + ((asciiHexValue upper c).getD 0).toNat) 0 := by
  rw [hexNumber_eq]
  suffices key : ∀ (ds : List UInt8) (acc : Nat),
      (∀ c ∈ ds, (asciiHexValue upper c).isSome = true) →
      ds.foldl (fun a c => 16 * a + ((asciiHexValue true c).getD 0).toNat) acc =
        ds.foldl (fun a c => 16 * a + ((asciiHexValue upper c).getD 0).toNat) acc from
    key _ 0 h
  intro ds
  induction ds with
  | nil => intro _ _; rfl
  | cons c cs ih =>
    intro acc hall
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hall c (by simp))
    simp only [List.foldl_cons, hv, asciiHexValue_true_of_asciiHexValue hv]
    exact ih _ fun x hx => hall x (by simp [hx])

/-- Each digit that Lean core writes for a value below 16 reads as its value, uppercase or not. -/
private theorem asciiHexValue_upper_digitChar (upper : Bool) (n : Nat) (hn : n < 16) :
    asciiHexValue upper (Nat.digitChar n).val.toUInt8 = some n.toUInt8 := by
  rw [digitChar_eq_hexDigitChar n hn]
  exact asciiHexValue_hexDigitChar upper ⟨n, hn⟩

/-- What the reader of digits checks about the digits it returns. -/
private theorem uintDigits_eq_ok {what : String} {j : Lean.Json} {upper : Bool} {digits : ByteArray}
    (h : uintDigits what j upper = .ok digits) :
    hexDigits what j = .ok digits ∧ digits.size ≠ 0 ∧ ¬(digits.size > 1 ∧ digits[0]? = some 48) ∧
      ∀ c ∈ digits.data.toList, (asciiHexValue upper c).isSome = true := by
  unfold uintDigits at h
  obtain ⟨ds, hd, h⟩ := bind_ok_iff.mp h
  split at h
  · cases h
  rename_i hsize
  split at h
  · cases h
  rename_i hlead
  split at h
  · rename_i hall
    cases h
    refine ⟨hd, hsize, hlead, fun c hc => ?_⟩
    rw [Array.all_eq_true_iff_forall_mem] at hall
    exact hall c (Array.mem_toList_iff.mp hc)
  · cases h

/-- The reader of digits returns the digits of a quantity. -/
private theorem uintDigits_quantityJson (what : String) (v : Nat) (upper : Bool) :
    uintDigits what (quantityJson v) upper =
      .ok (List.map (fun c => c.val.toUInt8) (Nat.toDigits 16 v)).toByteArray := by
  unfold quantityJson
  obtain ⟨hall, -, hhead⟩ := toDigits_hex v
  have hascii : ∀ c ∈ Nat.toDigits 16 v, c.val ≤ 0x7F := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := hall c hc
    exact (asciiHexValue_digitChar d hd).2
  unfold uintDigits
  rw [hexDigits_ascii _ _ hascii]
  simp only [bind, Except.bind]
  have hne := Nat.toDigits_ne_nil (b := 16) (n := v)
  have hsize : (List.map (fun c => c.val.toUInt8) (Nat.toDigits 16 v)).toByteArray.size =
      (Nat.toDigits 16 v).length := by simp
  -- There is at least one digit.
  rw [ite_eq_right (by rw [hsize]; exact fun h => hne (List.length_eq_zero_iff.mp h))]
  -- The first digit is `0` only for the number 0, which has no other digit.
  rw [ite_eq_right]
  · -- Every digit is a lowercase hex digit, which reads with or without uppercase.
    rw [ite_eq_left]
    · rfl
    rw [Array.all_eq_true_iff_forall_mem]
    intro c hc
    have hmem : c ∈ List.map (fun c => c.val.toUInt8) (Nat.toDigits 16 v) := by
      simpa [← Array.mem_toList_iff] using hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hmem
    obtain ⟨d, hd, rfl⟩ := hall c' hc'
    rw [asciiHexValue_upper_digitChar upper d hd]
    rfl
  · rintro ⟨hgt, hzero⟩
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
    rw [hx] at hzero hgt
    have hx48 : x.val.toUInt8 = 48 := by simpa using hzero
    obtain ⟨d, hd, rfl⟩ := hall x (by simp [hx])
    have hpos : 0 < v := by
      rcases Nat.eq_zero_or_pos v with rfl | hp
      · simp [Nat.toDigits_zero] at hx
        obtain ⟨rfl, rfl⟩ := hx
        simp at hgt
      · exact hp
    exact hhead hpos (by rw [hx]; simp [digitChar_code_zero d hd hx48])

/-- The decoder of numbers of any size reads back a number, written in lowercase hex.

The text is `0x` and the digits of the number, without leading zeros, and `0x0` for zero.

It reads back whether or not it accepts uppercase digits.

Without uppercase, no other text decodes to the number, as proved below.

With uppercase allowed, exactly the texts whose digits after `0x` lowercase to it do. -/
theorem uint_quantityJson {upper : Bool} (what : String) (v : Nat) :
    uint what (quantityJson v) upper = .ok v := by
  unfold uint
  rw [uintDigits_quantityJson]
  simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq]
  rw [hexNumber_eq_of_isSome (upper := false), List.data_toByteArray]
  · exact (toDigits_hex v).2.1
  -- Each digit is one that Lean core writes, a lowercase hex digit.
  · intro c hc
    rw [List.data_toByteArray] at hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    obtain ⟨d, hd, rfl⟩ := (toDigits_hex v).1 c' hc'
    rw [(asciiHexValue_digitChar d hd).1]
    rfl

/-! ## Without uppercase, only the canonical text decodes -/

/-- The fact below, checked by the kernel on each of the 256 codes. -/
private theorem digitChar_digitValue_lt : ∀ n, n < 256 →
    (asciiHexValue false n.toUInt8).isSome = true →
    digitValue n.toUInt8 < 16 ∧ (Nat.digitChar (digitValue n.toUInt8)).val.toUInt8 = n.toUInt8 ∧
      (n.toUInt8 ≠ 48 → 0 < digitValue n.toUInt8) := by
  simp only [Base.digitChar_eq]
  decide +kernel

/-- A code that the decoder reads as a hex digit is the code of the digit of its value.

Only the code of `0` has the value zero. -/
private theorem digitChar_digitValue (c : UInt8) (h : (asciiHexValue false c).isSome = true) :
    digitValue c < 16 ∧ (Nat.digitChar (digitValue c)).val.toUInt8 = c ∧
      (c ≠ 48 → 0 < digitValue c) := by
  have := digitChar_digitValue_lt c.toNat c.toNat_lt
  simp only [show c.toNat.toUInt8 = c from UInt8.ofNat_toNat] at this
  exact this h

/-- Digits read from a positive first digit give a number at least that digit. -/
private theorem foldl_digits_pos {f : UInt8 → Nat} {ds : List UInt8} {acc : Nat} (h : 0 < acc) :
    0 < ds.foldl (fun a c => 16 * a + f c) acc := by
  induction ds generalizing acc with
  | nil => exact h
  | cons c ds ih => exact ih (by simp only; omega)

/-- Hex digits without a leading `0` are what `Nat.toDigits 16` writes for their value. -/
private theorem digits_canonical : ∀ (k : Nat) (ds : List UInt8), ds.length = k → ds ≠ [] →
    (∀ c ∈ ds, (asciiHexValue false c).isSome = true) → (1 < ds.length → ds.head? ≠ some 48) →
    ds = (Nat.toDigits 16 (ds.foldl (fun a c => 16 * a + digitValue c) 0)).map
      fun c => c.val.toUInt8 := by
  intro k
  induction k with
  | zero => intro ds hk hne; exact absurd (List.length_eq_zero_iff.mp hk) hne
  | succ k ih =>
    intro ds hk hne hall hlead
    obtain ⟨l, c, rfl⟩ : ∃ l c, ds = l ++ [c] := by
      rcases List.eq_nil_or_concat ds with h | ⟨l, c, h⟩
      · exact absurd h hne
      · exact ⟨l, c, by simpa using h⟩
    have hc := digitChar_digitValue c (hall c (by simp))
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hl : l = []
    · -- One digit: its value is below sixteen and `Nat.toDigits` writes that digit.
      subst hl
      simp only [List.nil_append, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
      rw [Nat.toDigits_eq_ite (by decide), ite_eq_left hc.1]
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      exact hc.2.1.symm
    · -- Several digits: the first is not `0`, so the digits before the last give a positive number.
      obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hl
      have hy48 : y ≠ 48 := by
        have := hlead (by simp [hy])
        subst hy
        simpa using this
      have hpos : 0 < l.foldl (fun a c => 16 * a + digitValue c) 0 := by
        rw [hy, List.foldl_cons]
        have := (digitChar_digitValue y (hall y (by simp [hy]))).2.2 hy48
        exact foldl_digits_pos (by omega)
      have hih := ih l (by simp at hk; omega) hl (fun c' hc' => hall c' (by simp [hc']))
        (fun _ => by rw [hy]; simpa using hy48)
      generalize l.foldl (fun a c => 16 * a + digitValue c) 0 = n at hpos hih
      have hge : ¬ 16 * n + digitValue c < 16 := by omega
      rw [Nat.toDigits_eq_ite (by decide), ite_eq_right hge,
        show (16 * n + digitValue c) / 16 = n by omega,
        show (16 * n + digitValue c) % 16 = digitValue c by omega, List.map_append]
      congr 1
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      exact hc.2.1.symm

/-- A text from which the decoder reads digits is `0x` and the codes of those digits. -/
private theorem toUTF8_of_hexDigits {what s : String} {digits : ByteArray}
    (h : hexDigits what (.str s) = .ok digits) :
    s.toUTF8.data.toList = 48 :: 120 :: digits.data.toList := by
  unfold hexDigits at h
  dsimp only at h
  split at h
  · rename_i hm
    cases h
    obtain ⟨h0, h1⟩ := hm
    generalize s.toUTF8 = b at h0 h1 ⊢
    obtain ⟨arr⟩ := b
    obtain ⟨l⟩ := arr
    have hsize : (ByteArray.mk ⟨l⟩).size = l.length := rfl
    have hx : (ByteArray.mk ⟨l⟩).extract 2 (ByteArray.mk ⟨l⟩).size = ByteArray.mk ⟨l.drop 2⟩ := by
      apply ByteArray.ext
      simp only [ByteArray.data_extract, hsize, List.extract_toArray]
      simp [List.take_of_length_le]
    rw [hx]
    -- The first two bytes are those of `0` and `x`.
    match l, h0, h1 with
    | x :: y :: rest, h0, h1 =>
      have e0 : (ByteArray.mk ⟨x :: y :: rest⟩)[0]? = some x := rfl
      have e1 : (ByteArray.mk ⟨x :: y :: rest⟩)[1]? = some y := rfl
      rw [e0] at h0
      rw [e1] at h1
      cases Option.some.inj h0
      cases Option.some.inj h1
      rfl
  · cases h

/-- Two texts with the same digits after their marker `0x` are the same text. -/
theorem eq_of_hexDigits {what s t : String} {digits : ByteArray}
    (hs : hexDigits what (.str s) = .ok digits) (ht : hexDigits what (.str t) = .ok digits) :
    s = t := by
  have es := toUTF8_of_hexDigits hs
  have et := toUTF8_of_hexDigits ht
  rw [← et] at es
  apply String.toByteArray_inj.mp
  rw [← String.toUTF8_eq_toByteArray, ← String.toUTF8_eq_toByteArray]
  exact ByteArray.ext (Array.ext' es)

/-- Without uppercase, the unbounded decoder reads a number exactly from its canonical text.

That text is `0x` and the lowercase hex digits of the number, without leading zeros.

So uppercase digits, leading zeros, `0x` alone and any other text are rejected. -/
theorem uint_eq_ok_iff {what : String} {j : Lean.Json} {v : Nat} :
    uint what j = .ok v ↔ j = quantityJson v := by
  unfold quantityJson
  constructor
  · intro h'
    unfold uint at h'
    cases j with
    | str s =>
      obtain ⟨digits, hds, h'⟩ := bind_ok_iff.mp h'
      obtain ⟨hd, hsize, hlead, hall⟩ := uintDigits_eq_ok hds
      -- The value is that of the digits, each of them a hex digit.
      have hval : v = digits.data.toList.foldl (fun a c => 16 * a + digitValue c) 0 :=
        (Except.ok.inj h').symm.trans (hexNumber_eq_of_isSome hall)
      -- Those digits are the canonical digits of the number.
      have hcanon := digits_canonical _ _ rfl
        (fun hnil => hsize (by simp [ByteArray.size, ← Array.length_toList, hnil]))
        hall
        (fun hlen hzero => hlead ⟨by simpa [ByteArray.size, ← Array.length_toList] using hlen,
          by obtain ⟨arr⟩ := digits; obtain ⟨l⟩ := arr; cases l with
            | nil => simp at hzero
            | cons x xs =>
              have hx : x = 48 := by simpa using hzero
              subst hx
              rfl⟩)
      rw [← hval] at hcanon
      -- So the text has the bytes of the canonical text, and is that text.
      have ht := toUTF8_of_hexDigits (hexDigits_ascii what (Nat.toDigits 16 v) fun c hc => by
        obtain ⟨d, hdl, rfl⟩ := (toDigits_hex v).1 c hc
        exact (asciiHexValue_digitChar d hdl).2)
      have hs := toUTF8_of_hexDigits hd
      rw [List.data_toByteArray, ← hcanon, ← hs] at ht
      congr 1
      apply String.toByteArray_inj.mp
      rw [← String.toUTF8_eq_toByteArray, ← String.toUTF8_eq_toByteArray]
      exact ByteArray.ext (Array.ext' ht.symm)
    -- Any other JSON value is not a string, so the read fails at once.
    | _ =>
      obtain ⟨digits, hds, -⟩ := bind_ok_iff.mp h'
      have hd := (uintDigits_eq_ok hds).1
      simp [hexDigits] at hd
  · rintro rfl
    exact uint_quantityJson what v

/-- Digits read from a start value give at least the start value times sixteen per digit. -/
private theorem foldl_digits_ge (f : UInt8 → Nat) (ds : List UInt8) (acc : Nat) :
    16 ^ ds.length * acc ≤ ds.foldl (fun a c => 16 * a + f c) acc := by
  induction ds generalizing acc with
  | nil => simp
  | cons c ds ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
    calc 16 ^ ds.length * 16 * acc = 16 ^ ds.length * (16 * acc) := by rw [Nat.mul_assoc]
      _ ≤ 16 ^ ds.length * (16 * acc + f c) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := ih _

/-- The fact below, checked by the kernel on each of the 256 codes, with and without uppercase. -/
private theorem pos_of_asciiHexValue_lt : ∀ n, n < 256 → ∀ upper : Bool,
    (asciiHexValue upper n.toUInt8).isSome = true → n.toUInt8 ≠ 48 →
      0 < ((asciiHexValue true n.toUInt8).getD 0).toNat := by
  decide +kernel

/-- A digit other than `0`, in either case, has a positive value. -/
private theorem pos_of_asciiHexValue {upper : Bool} {c : UInt8}
    (h : (asciiHexValue upper c).isSome = true) (h48 : c ≠ 48) :
    0 < ((asciiHexValue true c).getD 0).toNat := by
  have := pos_of_asciiHexValue_lt c.toNat c.toNat_lt upper
  simp only [show c.toNat.toUInt8 = c from UInt8.ofNat_toNat] at this
  exact this h h48

/-- The bounded reader is the reader of any size followed by the bound.

Its early test of the digit count rejects only numbers that the bound rejects. -/
theorem quantity_eq {upper : Bool} (what : String) (bits : Nat) (j : Lean.Json) :
    quantity what bits j upper = (do
      let value ← uint what j upper
      if value < 2 ^ bits then pure value else reject s!"{what}: above 2^{bits}") := by
  unfold quantity uint
  cases h : uintDigits what j upper with
  | error e => rfl
  | ok digits =>
    simp only [bind, Except.bind, pure, Except.pure]
    split
    · -- More than `bits / 4 + 1` digits, the first not `0`, write at least `2^bits`.
      rename_i hbig
      obtain ⟨-, -, hlead, hall⟩ := uintDigits_eq_ok h
      obtain ⟨l⟩ := digits
      obtain ⟨l⟩ := l
      cases l with
      | nil => simp [ByteArray.size] at hbig
      | cons c cs =>
        have hsize : (ByteArray.mk ⟨c :: cs⟩).size = cs.length + 1 := by simp [ByteArray.size]
        have hc48 : c ≠ 48 := fun hc => hlead ⟨by omega, by rw [hc]; rfl⟩
        have hc := pos_of_asciiHexValue (hall c (by simp)) hc48
        have hge : 2 ^ bits ≤ hexNumber (ByteArray.mk ⟨c :: cs⟩) := by
          rw [hexNumber_eq]
          simp only [List.foldl_cons]
          refine Nat.le_trans ?_ (foldl_digits_ge _ cs _)
          have hpow : 2 ^ bits ≤ 16 ^ cs.length := by
            rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_mul]
            exact Nat.pow_le_pow_right (by decide) (by omega)
          calc 2 ^ bits ≤ 16 ^ cs.length := hpow
            _ ≤ 16 ^ cs.length * (16 * 0 + ((asciiHexValue true c).getD 0).toNat) :=
              Nat.le_mul_of_pos_right _ (by omega)
        rw [ite_eq_right (by omega)]
    · rfl

/-- The decoder of numbers reads back a number below its bound, written in lowercase hex.

It reads back whether or not it accepts uppercase digits.

Without uppercase, no other text decodes to the number.

With uppercase allowed, exactly the texts whose digits after `0x` lowercase to it do. -/
theorem quantity_toDigits {upper : Bool} (what : String) {bits v : Nat} (hv : v < 2 ^ bits) :
    quantity what bits (quantityJson v) upper = .ok v := by
  rw [quantity_eq, uint_quantityJson]
  simp [hv, bind, Except.bind, pure, Except.pure]

/-- The decoder of 64-bit numbers reads back any 64-bit number, written in lowercase hex.

It reads back whether or not it accepts uppercase digits. -/
theorem uint64_toDigits {upper : Bool} (what : String) (x : UInt64) :
    uint64 what (quantityJson x.toNat) upper = .ok x :=
  uint64_eq_ok_iff.mpr (quantity_toDigits what x.toNat_lt)

/-- Without uppercase, the bounded decoder reads a number exactly from its canonical text.

That text is `0x` and the lowercase hex digits of the number, without leading zeros.

The number must also be below the bound of the decoder.

So uppercase digits, leading zeros, `0x` alone and any other text are rejected. -/
theorem quantity_eq_ok_iff {what : String} {bits : Nat} {j : Lean.Json} {v : Nat} :
    quantity what bits j = .ok v ↔ v < 2 ^ bits ∧ j = quantityJson v := by
  constructor
  · intro h
    refine ⟨lt_of_quantity h, ?_⟩
    rw [quantity_eq] at h
    obtain ⟨w, hw, h⟩ := bind_ok_iff.mp h
    split at h
    · cases h
      exact uint_eq_ok_iff.mp hw
    · cases h
  · rintro ⟨hv, rfl⟩
    exact quantity_toDigits what hv

/-- A 64-bit number decodes exactly from its quantity, `0x` and its hex digits.

Those digits are lowercase, without leading zeros. -/
theorem uint64_eq_ok_iff_quantityJson {what : String} {j : Lean.Json} {x : UInt64} :
    uint64 what j = .ok x ↔ j = quantityJson x.toNat := by
  rw [uint64_eq_ok_iff, quantity_eq_ok_iff]
  exact and_iff_right x.toNat_lt

/-! ## Without uppercase, only the canonical text decodes to bytes -/

/-- A code that the decoder reads as a lowercase hex digit is the code of the digit of its value.

That value is below sixteen. -/
private theorem hexDigitChar_asciiHexValue (c : UInt8) (h : (asciiHexValue false c).isSome = true) :
    (hexDigitChar ⟨digitValue c % 16, Nat.mod_lt _ (by decide)⟩).val.toUInt8 = c ∧
      digitValue c < 16 := by
  obtain ⟨below, code, -⟩ := digitChar_digitValue c h
  have digit : (⟨digitValue c % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = ⟨digitValue c, below⟩ :=
    Fin.ext (Nat.mod_eq_of_lt below)
  rw [digit, ← digitChar_eq_hexDigitChar _ below]
  exact ⟨code, below⟩

/-- The fact below, checked by the kernel on each of the 256 codes, with and without uppercase. -/
private theorem asciiHexValue_lt_lt : ∀ n, n < 256 → ∀ upper : Bool,
    (asciiHexValue upper n.toUInt8).isSome = true →
      n < 128 ∧ ((asciiHexValue upper n.toUInt8).getD 0).toNat < 16 := by
  decide +kernel

/-- A code that the decoder reads as a hex digit is ASCII, and its value is below sixteen. -/
theorem asciiHexValue_lt {upper : Bool} {c v : UInt8} (h : asciiHexValue upper c = some v) :
    c.toNat < 128 ∧ v.toNat < 16 := by
  have := asciiHexValue_lt_lt c.toNat c.toNat_lt upper
  simp only [show c.toNat.toUInt8 = c from UInt8.ofNat_toNat, h, Option.isSome_some,
    Option.getD_some, forall_const] at this
  exact this

/-- A byte of two digits below sixteen has those digits as its high and low digit. -/
private theorem highDigit_lowDigit {u v : UInt8} (hu : u.toNat < 16) (hv : v.toNat < 16) :
    (highDigit (16 * u + v)).val.toUInt8 = u ∧ (lowDigit (16 * u + v)).val.toUInt8 = v := by
  have hx : (16 * u + v).toNat = 16 * u.toNat + v.toNat := by
    simp only [UInt8.toNat_add, UInt8.toNat_mul]
    simp
    omega
  constructor
  · apply UInt8.toNat_inj.mp
    simp only [highDigit, hx, Nat.toUInt8_eq, UInt8.toNat_ofNat']
    omega
  · apply UInt8.toNat_inj.mp
    simp only [lowDigit, hx, Nat.toUInt8_eq, UInt8.toNat_ofNat']
    omega

/-- The decoder returns bytes only from text after `0x` with two digit codes for each byte. -/
private theorem bytesOf_eq_ok_digits {what : String} {upper : Bool} {j : Lean.Json}
    {b : ByteArray}
    -- The decoder returns the bytes `b`.
    (h : bytesOf what upper j = .ok b) :
    -- The JSON value is a string `s`.
    ∃ s digits, j = .str s ∧
      -- The codes after its `0x` marker are `digits`.
      hexDigits what (.str s) = .ok digits ∧
      -- There are two codes for each byte.
      digits.data.toList.length = 2 * b.data.toList.length ∧
      -- For each byte `i` of `b`, the facts below hold.
      ∀ (i : Nat) (hi : i < b.data.toList.length),
        -- The code at position `2 * i` has the value of the high digit of byte `i`.
        digits.data.toList[2 * i]?.bind (asciiHexValue upper) =
            some (highDigit b.data.toList[i]).val.toUInt8 ∧
          -- The code at position `2 * i + 1` has the value of the low digit of byte `i`.
          digits.data.toList[2 * i + 1]?.bind (asciiHexValue upper) =
            some (lowDigit b.data.toList[i]).val.toUInt8 := by
  unfold bytesOf at h
  cases j with
  | str s =>
    obtain ⟨digits, hd, h⟩ := bind_ok_iff.mp h
    dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    rename_i hcase
    split at h
    · rename_i _ hout
      cases h
      -- The digits read in pairs, uppercase allowed, as the bytes.
      obtain ⟨xs, hl, hr, hxs⟩ := Base.hexBytesFrom?_eq_some_iff.mp hout
      have hb : b.data.toList = xs := by
        rw [hr]
        simp
      -- Without uppercase, the check of case passed, so no digit is an uppercase letter.
      have hup : ∀ c ∈ digits.data.toList, upper = false → (Char.ofUInt8 c).isUpper = false := by
        rintro c hc rfl
        simp only [Bool.not_false, Bool.true_and, Bool.not_eq_true, List.any_eq_false,
          List.mem_map] at hcase
        simpa using hcase _ ⟨c, hc, rfl⟩
      refine ⟨s, digits, rfl, hd, ?_, fun i hi => ?_⟩
      · rw [hb]
        simpa using hl
      · have hi' : i < xs.length := hb ▸ hi
        obtain ⟨u, v, hu, hv, hx⟩ := hxs i hi'
        rw [List.getElem?_map] at hu hv
        obtain ⟨c, hc, hu⟩ := Option.bind_eq_some_iff.mp hu
        obtain ⟨c, hc', rfl⟩ := Option.map_eq_some_iff.mp hc
        obtain ⟨d, hd', hv⟩ := Option.bind_eq_some_iff.mp hv
        obtain ⟨d, hd'', rfl⟩ := Option.map_eq_some_iff.mp hd'
        have hu' := asciiHexValue_of_asciiHexValue_true (hup c (List.mem_of_getElem? hc')) hu
        have hv' := asciiHexValue_of_asciiHexValue_true (hup d (List.mem_of_getElem? hd'')) hv
        -- Each byte is sixteen times its high digit plus its low digit.
        obtain ⟨eh, el⟩ := highDigit_lowDigit (asciiHexValue_lt hu').2 (asciiHexValue_lt hv').2
        rw [hc', hd'', Option.bind_some, Option.bind_some, List.getElem_of_eq hb hi, hx, eh, el]
        exact ⟨hu', hv'⟩
    · cases h
  | _ =>
    obtain ⟨digits, hd, -⟩ := bind_ok_iff.mp h
    simp [hexDigits] at hd

/-- A code that the decoder reads as a lowercase hex digit of a value is the code of that digit. -/
theorem eq_of_asciiHexValue_false {c : UInt8} {n : Fin 16}
    (h : asciiHexValue false c = some n.val.toUInt8) : c = (hexDigitChar n).val.toUInt8 := by
  obtain ⟨code, -⟩ := hexDigitChar_asciiHexValue c (by simp [h])
  have digit : (⟨digitValue c % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = n := by
    apply Fin.ext
    simp only [digitValue, h, Option.getD_some, Nat.toUInt8_eq, UInt8.toNat_ofNat']
    omega
  rw [digit] at code
  exact code.symm

/-- The byte decoder without uppercase digits returns bytes exactly when the text encodes them.

That encoding is `0x` and two lowercase hex digits for each byte, high digit first.

So uppercase digits, an odd number of digits, a missing `0x` and any other text are rejected. -/
theorem bytesOf_false_eq_ok_iff {what : String} {j : Lean.Json} {b : ByteArray} :
    bytesOf what false j = .ok b ↔ j = .str (hexString b.data.toList) := by
  constructor
  · intro h
    obtain ⟨s, digits, rfl, hd, hdl, hidx⟩ := bytesOf_eq_ok_digits h
    generalize b.data.toList = xs at hdl hidx ⊢
    -- The digit codes are the hex encoding of the bytes, two digits per byte.
    have hdig : digits.data.toList = (xs.flatMap byteHexDigits).map fun c => c.val.toUInt8 := by
      apply List.ext_getElem?
      intro k
      obtain ⟨j, hk⟩ : ∃ j, k = 2 * j ∨ k = 2 * j + 1 := ⟨k / 2, by omega⟩
      obtain ⟨e1, e2⟩ := flatMap_byteHexDigits_getElem? xs j
      by_cases hj : j < xs.length
      · obtain ⟨h0, h1⟩ := hidx j hj
        rw [List.getElem?_eq_getElem hj, Option.map_some] at e1 e2
        rcases hk with rfl | rfl
        · obtain ⟨c, hc, hv⟩ := Option.bind_eq_some_iff.mp h0
          rw [hc, List.getElem?_map, e1, Option.map_some, eq_of_asciiHexValue_false hv]
        · obtain ⟨d, hd2, hv⟩ := Option.bind_eq_some_iff.mp h1
          rw [hd2, List.getElem?_map, e2, Option.map_some, eq_of_asciiHexValue_false hv]
      · -- Past the last byte, neither list has an entry.
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by
          rw [List.length_map, length_flatMap_byteHexDigits]; omega)]
    -- So the text has the bytes of the hex encoding, and is that encoding.
    have ht := toUTF8_of_hexDigits (hexDigits_hexString what xs)
    have hs := toUTF8_of_hexDigits hd
    rw [List.data_toByteArray, ← hdig, ← hs] at ht
    congr 1
    apply String.toByteArray_inj.mp
    rw [← String.toUTF8_eq_toByteArray, ← String.toUTF8_eq_toByteArray]
    exact ByteArray.ext (Array.ext' ht.symm)
  · rintro rfl
    rw [bytesOf_hexString]
    congr 1
    apply ByteArray.ext
    simp

/-- A byte string decodes exactly when the text is `0x` and two lowercase hex digits per byte. -/
theorem bytes_eq_ok_iff {what : String} {j : Lean.Json} {b : ByteArray} :
    bytes what j = .ok b ↔ j = .str (hexString b.data.toList) :=
  bytesOf_false_eq_ok_iff

/-- A byte string of a fixed size, without uppercase digits, decodes exactly from its encoding.

It applies to the hashes, roots and the logs bloom, which take lowercase digits only. -/
theorem fixedBytes_false_eq_ok_iff {what : String} {n : Nat} {j : Lean.Json} {v : Vector UInt8 n} :
    fixedBytes what n j false = .ok v ↔ j = .str (hexString v.toList) := by
  rw [fixedBytes_eq_ok_iff, bytesOf_false_eq_ok_iff]
  exact Iff.rfl

/-- A list decodes exactly from the array of the JSON of its items, in order.

This holds for every reader of items that decodes a value exactly from one JSON form of it. -/
theorem array_eq_ok_iff_of {α : Type} {what : String} {f : Lean.Json → Read α}
    {g : α → Lean.Json} (hf : ∀ j a, f j = .ok a ↔ j = g a) {j : Lean.Json} {l : List α} :
    array what f j = .ok l ↔ j = .arr (l.map g).toArray := by
  cases j with
  | arr items =>
    simp only [array, Lean.Json.arr.injEq]
    rw [← Array.toList_inj, List.toList_toArray]
    generalize items.toList = xs
    induction xs generalizing l with
    | nil => cases l <;> simp [pure, Except.pure]
    | cons x xs ih =>
      cases l with
      | nil => rw [mapM_cons_ok]; simp
      | cons v l => rw [mapM_cons_ok]; simp [hf, ih]
  -- Any other JSON value is not an array, so the read fails at once.
  | _ => simp [array]

/-- A list of fixed-size byte strings without uppercase digits decodes exactly from its array.

The array has one item per item of the list, in order.

Each is `0x` and two lowercase hex digits per byte of its item. -/
theorem array_fixedBytes_false_eq_ok_iff {what w : String} {n : Nat} {j : Lean.Json}
    {l : List (Vector UInt8 n)} :
    array what (fixedBytes w n · false) j = .ok l ↔
      j = .arr (l.map fun v => .str (hexString v.toList)).toArray :=
  array_eq_ok_iff_of fun _ _ => fixedBytes_false_eq_ok_iff

/-! ## Uppercase digits -/

/-- The fact below, checked by the kernel on each of the 128 ASCII codes and the 16 digits. -/
private theorem toLower_ofNat_lt : ∀ m, m < 128 → (Char.ofNat m).val.toUInt8 = m.toUInt8 ∧
    ∀ n : Fin 16, ((Char.ofNat m).toLower = hexDigitChar n ↔
      asciiHexValue true m.toUInt8 = some n.val.toUInt8) := by
  decide +kernel

/-- A character whose lowercase form is a hex digit is ASCII, and the decoder reads its value. -/
private theorem asciiHexValue_of_toLower {c : Char} {n : Fin 16} (h : c.toLower = hexDigitChar n) :
    c.val ≤ 0x7F ∧ asciiHexValue true c.val.toUInt8 = some n.val.toUInt8 := by
  by_cases hc : c.val ≤ 0x7F
  · have hm : c.toNat < 128 := by
      have := UInt32.le_iff_toNat_le.mp hc
      simp at this
      omega
    have := ((toLower_ofNat_lt c.toNat hm).2 n).mp (by rw [Char.ofNat_toNat]; exact h)
    exact ⟨hc, this⟩
  · -- Above ASCII, the lowercase form is the character itself, which is not a hex digit.
    exfalso
    have hz : ¬ (c.val ≥ 'A'.val ∧ c.val ≤ 'Z'.val) := by
      intro hz
      apply hc
      have := UInt32.le_iff_toNat_le.mp hz.2
      apply UInt32.le_iff_toNat_le.mpr
      simp at this ⊢
      omega
    have hl : c.toLower = c := by
      unfold Char.toLower
      exact dite_eq_right_of_eq_false (eq_false hz)
    have := hexDigitChar_ascii n
    rw [← h, hl] at this
    exact hc this

/-- A code that the decoder reads as a hex digit, in either case, lowercases to that digit. -/
private theorem toLower_ofNat_of_asciiHexValue {c : UInt8} {n : Fin 16}
    (h : asciiHexValue true c = some n.val.toUInt8) :
    (Char.ofNat c.toNat).toLower = hexDigitChar n ∧ (Char.ofNat c.toNat).val.toUInt8 = c := by
  have hm := toLower_ofNat_lt c.toNat (asciiHexValue_lt h).1
  simp only [show c.toNat.toUInt8 = c from UInt8.ofNat_toNat] at hm
  exact ⟨(hm.2 n).mpr h, hm.1⟩

/-- The byte decoder with uppercase digits returns bytes exactly when the text encodes them.

That text is `0x` and two hex digits for each byte, high digit first, each digit in either case.

So the digits in lowercase are the hex encoding of the bytes.

The marker must still be `0x` with a lowercase `x`. -/
theorem bytesOf_true_eq_ok_iff {what : String} {j : Lean.Json} {b : ByteArray} :
    bytesOf what true j = .ok b ↔ ∃ ds : List Char,
      j = .str ("0x" ++ String.ofList ds) ∧
        ds.map Char.toLower = b.data.toList.flatMap byteHexDigits := by
  constructor
  · intro h
    obtain ⟨s, digits, rfl, hd, hdl, hidx⟩ := bytesOf_eq_ok_digits h
    generalize b.data.toList = xs at hdl hidx ⊢
    -- Each digit code is the code of an ASCII character, whose lowercase form the encoding writes.
    have hpos : ∀ k : Nat,
        ((digits.data.toList.map fun c => Char.ofNat c.toNat).map Char.toLower)[k]? =
          (xs.flatMap byteHexDigits)[k]? ∧
        ((digits.data.toList.map fun c => Char.ofNat c.toNat).map fun c => c.val.toUInt8)[k]? =
          digits.data.toList[k]? := by
      intro k
      simp only [List.map_map, List.getElem?_map]
      obtain ⟨j, hk⟩ : ∃ j, k = 2 * j ∨ k = 2 * j + 1 := ⟨k / 2, by omega⟩
      obtain ⟨e1, e2⟩ := flatMap_byteHexDigits_getElem? xs j
      by_cases hj : j < xs.length
      · obtain ⟨h0, h1⟩ := hidx j hj
        rw [List.getElem?_eq_getElem hj, Option.map_some] at e1 e2
        rcases hk with rfl | rfl
        · obtain ⟨c, hc, hv⟩ := Option.bind_eq_some_iff.mp h0
          obtain ⟨el, ec⟩ := toLower_ofNat_of_asciiHexValue hv
          rw [hc, e1]
          exact ⟨congrArg some el, congrArg some ec⟩
        · obtain ⟨d, hd2, hv⟩ := Option.bind_eq_some_iff.mp h1
          obtain ⟨el, ec⟩ := toLower_ofNat_of_asciiHexValue hv
          rw [hd2, e2]
          exact ⟨congrArg some el, congrArg some ec⟩
      · -- Past the last byte, no list has an entry.
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by
          rw [length_flatMap_byteHexDigits]; omega)]
        exact ⟨rfl, rfl⟩
    generalize hds : digits.data.toList.map (fun c => Char.ofNat c.toNat) = ds at hpos
    have hlower : ds.map Char.toLower = xs.flatMap byteHexDigits :=
      List.ext_getElem? fun k => (hpos k).1
    have hcodes : ds.map (fun c => c.val.toUInt8) = digits.data.toList :=
      List.ext_getElem? fun k => (hpos k).2
    refine ⟨ds, ?_, hlower⟩
    -- The characters are ASCII, so the text has the bytes `0x` and the digit codes.
    have hascii : ∀ c ∈ ds, c.val ≤ 0x7F := by
      intro c hc
      have hm : c.toLower ∈ xs.flatMap byteHexDigits := hlower ▸ List.mem_map_of_mem hc
      simp only [List.mem_flatMap, byteHexDigits, List.mem_cons, List.not_mem_nil,
        or_false] at hm
      obtain ⟨x, -, hx | hx⟩ := hm
      · exact (asciiHexValue_of_toLower hx).1
      · exact (asciiHexValue_of_toLower hx).1
    have ht := toUTF8_of_hexDigits (hexDigits_ascii what ds hascii)
    have hs := toUTF8_of_hexDigits hd
    rw [List.data_toByteArray, hcodes, ← hs] at ht
    congr 1
    apply String.toByteArray_inj.mp
    rw [← String.toUTF8_eq_toByteArray, ← String.toUTF8_eq_toByteArray]
    exact ByteArray.ext (Array.ext' ht.symm)
  · rintro ⟨ds, rfl, hlower⟩
    have hascii : ∀ c ∈ ds, c.val ≤ 0x7F := by
      intro c hc
      have hm : c.toLower ∈ b.data.toList.flatMap byteHexDigits :=
        hlower ▸ List.mem_map_of_mem hc
      simp only [List.mem_flatMap, byteHexDigits, List.mem_cons, List.not_mem_nil,
        or_false] at hm
      obtain ⟨x, -, hx | hx⟩ := hm
      · exact (asciiHexValue_of_toLower hx).1
      · exact (asciiHexValue_of_toLower hx).1
    have hlen : ds.length = 2 * b.data.toList.length := by
      rw [← length_flatMap_byteHexDigits, ← hlower, List.length_map]
    have hb := bytesOf_of_hexDigits (upper := true) (data := b.data.toList)
      (hexDigits_ascii what ds hascii) (by rw [List.length_map, hlen]) fun i hi => by
        obtain ⟨e1, e2⟩ := flatMap_byteHexDigits_getElem? b.data.toList i
        rw [List.getElem?_eq_getElem hi, Option.map_some, ← hlower, List.getElem?_map] at e1 e2
        obtain ⟨c, hc, hcl⟩ := Option.map_eq_some_iff.mp e1
        obtain ⟨d, hd, hdl⟩ := Option.map_eq_some_iff.mp e2
        rw [List.getElem?_map, List.getElem?_map, hc, hd]
        exact ⟨(asciiHexValue_of_toLower hcl).2, (asciiHexValue_of_toLower hdl).2⟩
    rw [hb]
    congr 1
    apply ByteArray.ext
    simp

/-- An address decodes exactly when its text encodes its bytes, with digits in either case.

That text is `0x` and two hex digits for each of the 20 bytes, whose lowercase forms encode them. -/
theorem address_eq_ok_iff_map_toLower {what : String} {j : Lean.Json} {a : Address} :
    address what j = .ok a ↔ ∃ ds : List Char,
      j = .str ("0x" ++ String.ofList ds) ∧
        ds.map Char.toLower = a.toList.flatMap byteHexDigits := by
  rw [address_eq_ok_iff, bytesOf_true_eq_ok_iff]
  exact Iff.rfl

/-! ## Hex in either case, as the Engine API reads it -/

/-- Whether the second JSON value is the first with every ASCII letter after `0x` lowercased.

Both are strings that start with the marker `0x`, which stays lowercase.

After the marker, the second holds the characters of the first, each in lowercase.

When the second is lowercase hex, the first is that hex with its digits in either case. -/
@[expose] def CaseFoldsTo (j t : Lean.Json) : Prop :=
  ∃ ds : List Char,
    j = .str ("0x" ++ String.ofList ds) ∧ t = .str ("0x" ++ String.ofList (ds.map Char.toLower))

/-- Two texts behind the marker `0x` are equal exactly when their characters after it are. -/
private theorem marked_inj {a b : List Char} :
    "0x" ++ String.ofList a = "0x" ++ String.ofList b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have := congrArg String.toList h
  simpa using this

/-- The hex encoding of bytes is `0x`, then the two digits of each byte. -/
private theorem hexString_eq_marked (data : List UInt8) :
    hexString data = "0x" ++ String.ofList (data.flatMap byteHexDigits) := by
  apply String.ext
  simp [toList_hexString]

/-- With uppercase allowed, bytes decode exactly from `0x` and digits lowercasing to their hex. -/
theorem bytesOf_true_eq_ok_iff_caseFoldsTo {what : String} {j : Lean.Json} {b : ByteArray} :
    bytesOf what true j = .ok b ↔ CaseFoldsTo j (.str (hexString b.data.toList)) := by
  rw [bytesOf_true_eq_ok_iff, CaseFoldsTo, hexString_eq_marked]
  refine exists_congr fun ds => and_congr_right fun _ => ?_
  rw [Lean.Json.str.injEq, marked_inj, eq_comm]

/-- With uppercase allowed, a byte string of a fixed size decodes exactly from such a text.

That text is `0x` and two hex digits per byte, in either case, whose lowercase forms encode it. -/
theorem fixedBytes_true_eq_ok_iff {what : String} {n : Nat} {j : Lean.Json} {v : Vector UInt8 n} :
    fixedBytes what n j true = .ok v ↔ CaseFoldsTo j (.str (hexString v.toList)) := by
  rw [fixedBytes_eq_ok_iff, bytesOf_true_eq_ok_iff_caseFoldsTo]
  exact Iff.rfl

/-- A list decodes exactly from an array whose items relate to its items, in order.

This holds for every reader of items that decodes a value exactly from the related JSON values. -/
theorem array_eq_ok_iff_of_rel {α : Type} {what : String} {f : Lean.Json → Read α}
    {R : Lean.Json → α → Prop} (hf : ∀ j a, f j = .ok a ↔ R j a) {j : Lean.Json} {l : List α} :
    array what f j = .ok l ↔
      ∃ items : List Lean.Json, j = .arr items.toArray ∧ List.Forall₂ R items l := by
  cases j with
  | arr items =>
    obtain ⟨xs⟩ := items
    simp only [array, List.mapM_eq_ok_iff_forall₂, hf]
    constructor
    · intro h
      exact ⟨xs, rfl, h⟩
    · rintro ⟨items, h, h'⟩
      have hx : xs = items := by
        have := congrArg Array.toList (Lean.Json.arr.inj h)
        simpa using this
      exact hx ▸ h'
  -- Any other JSON value is not an array, so the read fails at once.
  | _ => simp [array]

/-- With uppercase allowed, a list of fixed-size byte strings decodes exactly from such an array.

The array has one item per item of the list, in order, whose digits lowercase to its encoding. -/
theorem array_fixedBytes_true_eq_ok_iff {what w : String} {n : Nat} {j : Lean.Json}
    {l : List (Vector UInt8 n)} :
    array what (fixedBytes w n · true) j = .ok l ↔ ∃ items : List Lean.Json,
      j = .arr items.toArray ∧
        List.Forall₂ (fun i v => CaseFoldsTo i (.str (hexString v.toList))) items l :=
  array_eq_ok_iff_of_rel fun _ _ => fixedBytes_true_eq_ok_iff

/-- The fact below, checked by the kernel on each of the 256 codes, with and without uppercase. -/
private theorem eq_zero_digit_lt : ∀ n, n < 256 → ∀ upper : Bool,
    (n.toUInt8 = 48 ↔ asciiHexValue upper n.toUInt8 = some 0) := by
  decide +kernel

/-- Only the code of `0` reads as the digit 0, with or without uppercase. -/
private theorem eq_zero_digit (c : UInt8) (upper : Bool) :
    c = 48 ↔ asciiHexValue upper c = some 0 := by
  have := eq_zero_digit_lt c.toNat c.toNat_lt upper
  simpa only [show c.toNat.toUInt8 = c from UInt8.ofNat_toNat] using this

/-- Two texts whose digits read alike, place by place, under two rules decode to the same number. -/
private theorem uint_congr {what : String} {j j' : Lean.Json} {u u' : Bool} {d d' : List UInt8}
    (hd : hexDigits what j = .ok d.toByteArray) (hd' : hexDigits what j' = .ok d'.toByteArray)
    (hval : d.map (asciiHexValue u) = d'.map (asciiHexValue u')) :
    uint what j u = uint what j' u' := by
  have hlen : d.length = d'.length := by simpa using congrArg List.length hval
  -- The first digit is `0` on one side exactly when it is on the other.
  have hzero : d.toByteArray[0]? = some 48 ↔ d'.toByteArray[0]? = some 48 := by
    cases d with
    | nil => cases d' with
      | nil => exact Iff.rfl
      | cons _ _ => simp at hlen
    | cons x xs => cases d' with
      | nil => simp at hlen
      | cons y ys =>
        simp only [List.map_cons, List.cons.injEq] at hval
        have ex : (x :: xs).toByteArray[0]? = some x := by simp
        have ey : (y :: ys).toByteArray[0]? = some y := by simp
        rw [ex, ey, Option.some.injEq, Option.some.injEq, eq_zero_digit x u, eq_zero_digit y u',
          hval.1]
  -- Every digit reads on one side exactly when every digit reads on the other.
  have hall : (d.toByteArray.data.all fun c => (asciiHexValue u c).isSome) =
      (d'.toByteArray.data.all fun c => (asciiHexValue u' c).isSome) := by
    have := congrArg (fun l => l.all Option.isSome) hval
    simpa [List.all_map, Function.comp_def] using this
  -- When every digit reads, both sides write the same number.
  have hnum : (d.toByteArray.data.all fun c => (asciiHexValue u c).isSome) = true →
      hexNumber d.toByteArray = hexNumber d'.toByteArray := by
    intro h
    have h' := hall ▸ h
    rw [Array.all_eq_true_iff_forall_mem] at h h'
    rw [hexNumber_eq_of_isSome (upper := u) fun c hc => h c (Array.mem_toList_iff.mp hc),
      hexNumber_eq_of_isSome (upper := u') fun c hc => h' c (Array.mem_toList_iff.mp hc)]
    simp only [List.data_toByteArray, List.toList_toArray]
    rw [← List.foldl_map (f := asciiHexValue u) (g := fun a o => 16 * a + (o.getD 0).toNat),
      ← List.foldl_map (f := asciiHexValue u') (g := fun a o => 16 * a + (o.getD 0).toNat), hval]
  unfold uint uintDigits
  rw [hd, hd']
  simp only [bind, Except.bind, List.size_toByteArray, hlen, hzero, ← hall]
  by_cases h0 : d'.length = 0
  · simp only [ite_eq_left_of_eq_true _ _ (eq_true h0)]
  simp only [ite_eq_right_of_eq_false _ _ (eq_false h0)]
  by_cases h1 : d'.length > 1 ∧ d'.toByteArray[0]? = some 48
  · simp only [ite_eq_left_of_eq_true _ _ (eq_true h1)]
  simp only [ite_eq_right_of_eq_false _ _ (eq_false h1)]
  by_cases h2 : (d.toByteArray.data.all fun c => (asciiHexValue u c).isSome) = true
  · simp only [ite_eq_left_of_eq_true _ _ (eq_true h2), pure, Except.pure, hnum h2]
  · simp only [ite_eq_right_of_eq_false _ _ (eq_false h2)]

/-- A character that lowercases to a hex digit reads, uppercase allowed, as that digit reads. -/
private theorem asciiHexValue_true_toLower {c : Char} {n : Fin 16}
    (h : c.toLower = hexDigitChar n) :
    asciiHexValue true c.val.toUInt8 = asciiHexValue false c.toLower.val.toUInt8 := by
  rw [(asciiHexValue_of_toLower h).2, h]
  exact (asciiHexValue_hexDigitChar false n).symm

/-- A text of digits in either case reads, uppercase allowed, as its lowercase form. -/
private theorem uint_true_toLower (what : String) {ds : List Char}
    (h : ∀ c ∈ ds, ∃ n : Fin 16, c.toLower = hexDigitChar n) :
    uint what (.str ("0x" ++ String.ofList ds)) true =
      uint what (.str ("0x" ++ String.ofList (ds.map Char.toLower))) false := by
  have hascii : ∀ c ∈ ds, c.val ≤ 0x7F := fun c hc => by
    obtain ⟨n, hn⟩ := h c hc
    exact (asciiHexValue_of_toLower hn).1
  have hlower : ∀ c ∈ ds.map Char.toLower, c.val ≤ 0x7F := fun c hc => by
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    obtain ⟨n, hn⟩ := h c' hc'
    rw [hn]
    exact hexDigitChar_ascii n
  refine uint_congr (hexDigits_ascii what ds hascii) (hexDigits_ascii what _ hlower) ?_
  rw [List.map_map, List.map_map, List.map_map]
  apply List.map_congr_left
  intro c hc
  obtain ⟨n, hn⟩ := h c hc
  exact asciiHexValue_true_toLower hn

/-- With uppercase allowed, a number decodes exactly from a text whose digits encode it.

That text is `0x` and the digits of the number in either case, without leading zeros. -/
theorem uint_true_eq_ok_iff {what : String} {j : Lean.Json} {v : Nat} :
    uint what j true = .ok v ↔ CaseFoldsTo j (quantityJson v) := by
  constructor
  · intro h
    have h' := h
    unfold uint at h'
    obtain ⟨digits, hds, -⟩ := bind_ok_iff.mp h'
    obtain ⟨hd, -, -, hall⟩ := uintDigits_eq_ok hds
    -- Each code is the code of an ASCII character that lowercases to a hex digit.
    have hcode : ∀ c ∈ digits.data.toList, ∃ n : Fin 16,
        (Char.ofNat c.toNat).toLower = hexDigitChar n ∧ (Char.ofNat c.toNat).val.toUInt8 = c := by
      intro c hc
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hall c hc)
      refine ⟨⟨w.toNat, (asciiHexValue_lt hw).2⟩, toLower_ofNat_of_asciiHexValue ?_⟩
      simpa using hw
    obtain ⟨ds, hdsdef⟩ : ∃ ds, ds = digits.data.toList.map fun c => Char.ofNat c.toNat :=
      ⟨_, rfl⟩
    have hlow : ∀ c ∈ ds, ∃ n : Fin 16, c.toLower = hexDigitChar n := by
      intro c hc
      rw [hdsdef] at hc
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      obtain ⟨n, hn, -⟩ := hcode c' hc'
      exact ⟨n, hn⟩
    have hascii : ∀ c ∈ ds, c.val ≤ 0x7F := fun c hc => by
      obtain ⟨n, hn⟩ := hlow c hc
      exact (asciiHexValue_of_toLower hn).1
    have hdig : (ds.map fun c => c.val.toUInt8).toByteArray = digits := by
      rw [hdsdef, List.map_map]
      have : (digits.data.toList.map
          ((fun c : Char => c.val.toUInt8) ∘ fun c => Char.ofNat c.toNat)) =
          digits.data.toList := by
        refine (List.map_congr_left (g := id) fun c hc => ?_).trans (List.map_id _)
        obtain ⟨_, -, e⟩ := hcode c hc
        exact e
      rw [this]
      apply ByteArray.ext
      simp
    -- So the text is `0x` and these characters, and its lowercase form is the quantity.
    cases j with
    | str s =>
      have hs : s = "0x" ++ String.ofList ds :=
        eq_of_hexDigits hd (by rw [hexDigits_ascii _ _ hascii, hdig])
      subst hs
      refine ⟨ds, rfl, ?_⟩
      exact (uint_eq_ok_iff.mp ((uint_true_toLower what hlow).symm.trans h)).symm
    | _ => simp [hexDigits] at hd
  · rintro ⟨ds, rfl, hq⟩
    -- The lowercase characters are the digits of the number.
    have hlow : ds.map Char.toLower = Nat.toDigits 16 v := by
      unfold quantityJson at hq
      exact (marked_inj.mp (Lean.Json.str.inj hq)).symm
    have hdig : ∀ c ∈ ds, ∃ n : Fin 16, c.toLower = hexDigitChar n := by
      intro c hc
      have hm : c.toLower ∈ Nat.toDigits 16 v := hlow ▸ List.mem_map_of_mem hc
      obtain ⟨d, hd, hdc⟩ := (toDigits_hex v).1 _ hm
      exact ⟨⟨d, hd⟩, hdc.trans (digitChar_eq_hexDigitChar d hd)⟩
    rw [uint_true_toLower what hdig, ← hq]
    exact uint_quantityJson what v

/-- With uppercase allowed, a number below a bound decodes exactly from such a text.

That text is `0x` and the digits of the number in either case, without leading zeros. -/
theorem quantity_true_eq_ok_iff {what : String} {bits : Nat} {j : Lean.Json} {v : Nat} :
    quantity what bits j true = .ok v ↔ v < 2 ^ bits ∧ CaseFoldsTo j (quantityJson v) := by
  rw [quantity_eq]
  constructor
  · intro h
    obtain ⟨w, hw, h⟩ := bind_ok_iff.mp h
    split at h
    · cases h
      exact ⟨by assumption, uint_true_eq_ok_iff.mp hw⟩
    · cases h
  · rintro ⟨hv, hc⟩
    rw [uint_true_eq_ok_iff.mpr hc]
    simp [hv, bind, Except.bind, pure, Except.pure]

/-- With uppercase allowed, a 64-bit number decodes exactly from a text whose digits encode it. -/
theorem uint64_true_eq_ok_iff {what : String} {j : Lean.Json} {x : UInt64} :
    uint64 what j true = .ok x ↔ CaseFoldsTo j (quantityJson x.toNat) := by
  rw [uint64_eq_ok_iff, quantity_true_eq_ok_iff]
  exact and_iff_right x.toNat_lt

/-- The hex encoding of bytes is already lowercase. -/
theorem caseFoldsTo_hexString (data : List UInt8) :
    CaseFoldsTo (.str (hexString data)) (.str (hexString data)) := by
  have h := bytesOf_true_eq_ok_iff_caseFoldsTo.mp (bytesOf_hexString "" true data)
  simpa using h

/-- The hex encoding of a number is already lowercase. -/
theorem caseFoldsTo_quantityJson (n : Nat) : CaseFoldsTo (quantityJson n) (quantityJson n) :=
  uint_true_eq_ok_iff.mp (uint_quantityJson "" n)

/-! ## The encoders

Without uppercase, the decoder of numbers takes only the text that the encoder writes.

So two numbers never share a text, however large they are.

A list decodes from its encoding exactly as its items decode from theirs, in order.

An object built from pairs with distinct names holds those pairs, and reads each by its name.
-/

/-- Two numbers have the same encoding only when they are equal. -/
theorem quantityJson_inj {m n : Nat} : quantityJson m = quantityJson n ↔ m = n := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  -- Both numbers are below one bound, and the decoder reads each back from the shared text.
  have hm : m < 2 ^ (m + n) := Nat.lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right
    (by decide) (Nat.le_add_right m n))
  have hn : n < 2 ^ (m + n) := Nat.lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right
    (by decide) (Nat.le_add_left n m))
  have h1 := quantity_eq_ok_iff (what := "") (j := quantityJson m) |>.mpr ⟨hm, rfl⟩
  rw [(quantity_eq_ok_iff (what := "")).mpr ⟨hn, h⟩] at h1
  exact (Except.ok.inj h1).symm

/-- A list decodes from its encoding exactly as its items decode from theirs, in order. -/
theorem array_listJson {α β : Type} (what : String) (f : Lean.Json → Read α) (g : β → Lean.Json)
    (items : List β) :
    array what f (listJson g items) = items.mapM fun x => f (g x) := by
  simp only [array, listJson, Array.toList_map]
  induction items with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.mapM_cons, ih]

open Std in
/-- An object built from pairs with distinct names holds exactly those pairs, no two of one name. -/
theorem toList_mkObj {pairs : List (String × Lean.Json)}
    (distinct : pairs.Pairwise fun a b => a.1 ≠ b.1) :
    ∃ kvs, Lean.Json.mkObj pairs = .obj kvs ∧ kvs.toList.length = pairs.length ∧
      (∀ p, p ∈ kvs.toList ↔ p ∈ pairs) ∧ kvs.toList.Pairwise fun a b => a.1 ≠ b.1 := by
  have keys : pairs.Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) :=
    distinct.imp fun different equal => different (compare_eq_iff_eq.mp equal)
  have wf : (Std.TreeMap.Raw.ofList pairs (cmp := compare)).WF := Std.TreeMap.Raw.WF.ofList
  refine ⟨_, Base.Toolchain.Json.mkObj_eq pairs, ?_, ?_, ?_⟩
  · rw [Std.TreeMap.Raw.length_toList wf, Std.TreeMap.Raw.size_ofList keys]
  · rintro ⟨k, v⟩
    rw [Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some wf]
    refine ⟨fun h => ?_, fun hm => Std.TreeMap.Raw.getElem?_ofList_of_mem compare_self keys hm⟩
    -- A name that no pair carries reads as absent, so the name is that of a pair.
    by_cases hk : (pairs.map Prod.fst).contains k = true
    · obtain ⟨v', hm⟩ : ∃ v', (k, v') ∈ pairs := by simpa using hk
      rw [Std.TreeMap.Raw.getElem?_ofList_of_mem compare_self keys hm] at h
      cases h
      exact hm
    · rw [Std.TreeMap.Raw.getElem?_ofList_of_contains_eq_false (by simpa using hk)] at h
      cases h
  · exact (Std.TreeMap.Raw.distinct_keys_toList wf).imp fun h e => h (compare_eq_iff_eq.mpr e)

/-- A pair of a list with distinct names is what the list holds under its name. -/
theorem lookup_of_mem {fs : List (String × Lean.Json)} {k : String} {v : Lean.Json}
    (distinct : fs.Pairwise fun a b => a.1 ≠ b.1) (h : (k, v) ∈ fs) : fs.lookup k = some v := by
  induction fs with
  | nil => cases h
  | cons p fs ih =>
    obtain ⟨hp, hrest⟩ := List.pairwise_cons.mp distinct
    obtain ⟨k', v'⟩ := p
    rcases List.mem_cons.mp h with h | hm
    · cases h
      simp [List.lookup]
    · -- The name of the first pair is another name, so the lookup reads on.
      have hne : k' ≠ k := hp _ hm
      have hb : (k == k') = false := by simpa using Ne.symm hne
      simp only [List.lookup, hb]
      exact ih hrest hm

/-- An object built from pairs with distinct names, none of them `null`, has those pairs as fields.

They may come in another order. -/
theorem fields_mkObj (what : String) {pairs : List (String × Lean.Json)}
    (distinct : pairs.Pairwise fun a b => a.1 ≠ b.1) (present : ∀ p ∈ pairs, p.2.isNull = false) :
    ∃ fs, fields what (Lean.Json.mkObj pairs) = .ok fs ∧ fs.Perm pairs := by
  obtain ⟨kvs, hobj, -, hmem, hd⟩ := toList_mkObj distinct
  have hkeep : kvs.toList.filter (fun (_, v) => !v.isNull) = kvs.toList := by
    rw [List.filter_eq_self]
    intro p hp
    simp [present p ((hmem p).mp hp)]
  refine ⟨kvs.toList, ?_, ?_⟩
  · rw [hobj]
    simp only [fields, hkeep]
    rfl
  · -- Distinct names make both lists free of repeats, so equal members give a permutation.
    have nodup : ∀ l : List (String × Lean.Json), (l.Pairwise fun a b => a.1 ≠ b.1) → l.Nodup :=
      fun l h => h.imp_of_mem (fun {a b} _ _ hne heq => hne (by rw [heq]))
    exact (List.perm_ext_iff_of_nodup (nodup _ hd) (nodup _ distinct)).mpr hmem

/-- An object with a key outside the given keys is rejected. -/
theorem onlyKeys_rejects {kvs : Std.TreeMap.Raw String Lean.Json compare} {name : String}
    {value : Lean.Json} {keys : List String} (what : String) (hmem : (name, value) ∈ kvs.toList)
    (hk : name ∉ keys) : ∃ e, onlyKeys what keys (.obj kvs) = .error e := by
  unfold onlyKeys
  cases h : outsideField kvs.toList keys with
  | none =>
    have := List.find?_eq_none.1 h _ hmem
    simp_all
  | some p =>
    obtain ⟨n, v⟩ := p
    exact ⟨_, by simp only [h]; rfl⟩

/-- An object of pairs with distinct names, each among the given keys, holds only those keys. -/
theorem onlyKeys_mkObj (what : String) {keys : List String} {pairs : List (String × Lean.Json)}
    (distinct : pairs.Pairwise fun a b => a.1 ≠ b.1) (named : ∀ p ∈ pairs, p.1 ∈ keys) :
    onlyKeys what keys (Lean.Json.mkObj pairs) = .ok () := by
  obtain ⟨kvs, hobj, -, hmem, -⟩ := toList_mkObj distinct
  rw [hobj]
  unfold onlyKeys
  dsimp only
  split
  -- A pair that the search finds is a pair of the list, so its name is among the keys.
  · rename_i name value hfind
    have hkey := List.find?_some hfind
    have hin := named _ ((hmem _).mp (List.mem_of_find?_eq_some hfind))
    simp_all
  · rfl

/-- An object built from pairs with distinct names has the pairs that are not `null` as fields.

They may come in another order. -/
theorem fields_mkObj_filter (what : String) {pairs : List (String × Lean.Json)}
    (distinct : pairs.Pairwise fun a b => a.1 ≠ b.1) :
    ∃ fs, fields what (Lean.Json.mkObj pairs) = .ok fs ∧
      fs.Perm (pairs.filter fun p => !p.2.isNull) := by
  obtain ⟨kvs, hobj, -, hmem, hd⟩ := toList_mkObj distinct
  refine ⟨kvs.toList.filter (fun (_, v) => !v.isNull), ?_, ?_⟩
  · rw [hobj]
    rfl
  · have nodup : ∀ l : List (String × Lean.Json), (l.Pairwise fun a b => a.1 ≠ b.1) → l.Nodup :=
      fun l h => h.imp_of_mem (fun {a b} _ _ hne heq => hne (by rw [heq]))
    refine (List.perm_ext_iff_of_nodup ((nodup _ hd).filter _)
      ((nodup _ distinct).filter _)).mpr fun p => ?_
    simp only [List.mem_filter, hmem]

/-- Fields that are some pairs in another order hold exactly the names of those pairs. -/
theorem hasExactly_of_perm {fs pairs : List (String × Lean.Json)} (h : fs.Perm pairs) :
    hasExactly fs (pairs.map Prod.fst) = true := by
  simp only [hasExactly, List.length_map, h.length_eq, beq_self_eq_true, Bool.true_and,
    List.all_eq_true, List.any_eq_true, List.mem_map]
  rintro name ⟨p, hp, rfl⟩
  exact ⟨p, h.mem_iff.mpr hp, by simp⟩

/-- Fields that are pairs with distinct names, in another order, read each pair by its name. -/
theorem field_of_perm {what k : String} {v : Lean.Json} {fs pairs : List (String × Lean.Json)}
    (h : fs.Perm pairs) (distinct : pairs.Pairwise fun a b => a.1 ≠ b.1) (hm : (k, v) ∈ pairs) :
    field what fs k = .ok v := by
  have hd : fs.Pairwise fun a b => a.1 ≠ b.1 :=
    (h.pairwise_iff fun hab => Ne.symm hab).mpr distinct
  simp only [field, lookup_of_mem hd (h.mem_iff.mpr hm)]
  rfl

/-- The decoder of byte strings of a size reads back a vector written as data. -/
theorem fixedBytes_dataJson {n : Nat} (what : String) (v : Vector UInt8 n) (upper : Bool) :
    fixedBytes what n (dataJson v.toList) upper = .ok v :=
  fixedBytes_hexString what n v upper

/-- The decoder of addresses reads back an address written as data. -/
theorem address_dataJson (what : String) (v : Address) :
    address what (dataJson v.toList) = .ok v :=
  fixedBytes_dataJson what v true

/-- Fields that are some pairs in another order, with distinct names, read a name as those do. -/
theorem lookup_of_perm {fs pairs : List (String × Lean.Json)} (h : fs.Perm pairs)
    (distinct : pairs.Pairwise fun a b => a.1 ≠ b.1) (k : String) :
    fs.lookup k = pairs.lookup k := by
  cases hl : pairs.lookup k with
  | none =>
    rw [List.lookup_eq_none_iff] at hl ⊢
    exact fun p hp => hl p (h.mem_iff.mp hp)
  | some v =>
    obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp hl
    exact lookup_of_mem ((h.pairwise_iff fun hab => Ne.symm hab).mpr distinct)
      (h.mem_iff.mpr (by simp))

/-- Fields that hold the pairs not `null` of a list with distinct names read each name as the list.

A name whose value is `null` reads as absent. -/
theorem lookup_of_perm_filter {fs pairs : List (String × Lean.Json)}
    (h : fs.Perm (pairs.filter fun p => !p.2.isNull))
    (distinct : pairs.Pairwise fun a b => a.1 ≠ b.1) (k : String) :
    fs.lookup k = (pairs.lookup k).filter fun v => !v.isNull := by
  have hdf : (pairs.filter fun p => !p.2.isNull).Pairwise fun a b => a.1 ≠ b.1 :=
    List.Pairwise.sublist List.filter_sublist distinct
  have hd : fs.Pairwise fun a b => a.1 ≠ b.1 := (h.pairwise_iff fun hab => Ne.symm hab).mpr hdf
  cases hl : pairs.lookup k with
  | none =>
    rw [List.lookup_eq_none_iff] at hl
    rw [Option.filter_none, List.lookup_eq_none_iff]
    intro p hp
    exact hl p (List.mem_filter.mp (h.mem_iff.mp hp)).1
  | some v =>
    have hv : (k, v) ∈ pairs := by
      obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp hl
      simp
    by_cases hn : v.isNull = true
    · simp only [Option.filter_some, hn, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [List.lookup_eq_none_iff]
      intro p hp
      obtain ⟨hp, hpn⟩ := List.mem_filter.mp (h.mem_iff.mp hp)
      by_cases hk : p.1 = k
      · have := lookup_of_mem distinct hp
        rw [hk, hl] at this
        cases this
        simp_all
      · simpa using Ne.symm hk
    · simp only [Option.filter_some, hn, Bool.not_false, ↓reduceIte]
      exact lookup_of_mem hd (h.mem_iff.mpr (List.mem_filter.mpr ⟨hv, by simpa using hn⟩))

/-- A list reads back from its encoding when each item of the list reads back from its own. -/
theorem array_listJson_of_mem {α : Type} (what : String) {f : Lean.Json → Read α}
    {g : α → Lean.Json} {items : List α} (h : ∀ x ∈ items, f (g x) = .ok x) :
    array what f (listJson g items) = .ok items := by
  rw [array_listJson]
  exact (mapM_eq_ok_map (g := id) h).trans (by simp)

/-- A list reads back from its encoding when every value reads back from its encoding. -/
theorem array_listJson_of {α : Type} (what : String) {f : Lean.Json → Read α}
    {g : α → Lean.Json} (h : ∀ x, f (g x) = .ok x) (items : List α) :
    array what f (listJson g items) = .ok items :=
  array_listJson_of_mem what fun x _ => h x

/-- The decoder of byte strings reads back a byte string that holds its bytes as data. -/
theorem bytes_dataJson {upper : Bool} (what : String) (b : ByteArray) :
    bytes what (dataJson b.data.toList) upper = .ok b := by
  rw [dataJson, bytes_hexString]
  congr 1
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp

/-- The decoder of lists of byte strings reads back a list written as data. -/
theorem array_bytes_listJson {upper : Bool} (what w : String) (l : List ByteArray) :
    array what (bytes w · upper) (listJson (dataJson ·.data.toList) l) = .ok l :=
  array_listJson_of what (bytes_dataJson w) l

/-- The decoder of lists of byte strings of a size reads back a list written as data. -/
theorem array_fixedBytes_listJson {upper : Bool} {n : Nat} (what w : String)
    (l : List (Vector UInt8 n)) :
    array what (fixedBytes w n · upper) (listJson (dataJson ·.toList) l) = .ok l :=
  array_listJson_of what (fun v => fixedBytes_dataJson w v upper) l

/-- A value or `null` reads back from its encoding, when no value is written as `null`. -/
theorem nullable_optionJson {α : Type} {f : Lean.Json → Read α} {g : α → Lean.Json}
    (h : ∀ x, f (g x) = .ok x) (present : ∀ x, (g x).isNull = false) (o : Option α) :
    nullable f (optionJson g o) = .ok o := by
  cases o with
  | none => rfl
  | some x =>
    have hx := present x
    have hn : nullable f (g x) = some <$> f (g x) := by
      cases hg : g x with
      | null => rw [hg, Base.Toolchain.Json.isNull_null] at hx; cases hx
      | _ => rfl
    simp only [optionJson, hn, h]
    rfl

/-- Fields that are some pairs in another order hold only the names of those pairs. -/
theorem hasOnly_of_perm {fs pairs : List (String × Lean.Json)} {names : List String}
    (h : fs.Perm pairs) (hn : ∀ p ∈ pairs, p.1 ∈ names) : hasOnly fs names = true := by
  simp only [hasOnly, outsideField, Option.isNone_iff_eq_none, List.find?_eq_none]
  intro p hp
  simpa using hn p (h.mem_iff.mp hp)

/-- Passing the exact-fields check for distinct expected names means every field is expected. -/
theorem hasOnly_of_hasExactly {fs : List (String × Lean.Json)} {names : List String}
    -- The expected field names are distinct.
    (distinct : names.Nodup)
    -- The list has as many fields as expected names and every expected name is present.
    (exact : hasExactly fs names = true) :
    -- Every field in the list has one of the expected names.
    hasOnly fs names = true := by
  have exact' : fs.length = names.length
      ∧ ∀ name ∈ names, fs.any (fun (p : String × Lean.Json) => p.1 == name) = true := by
    unfold hasExactly at exact
    rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at exact
    exact ⟨exact.1, exact.2⟩
  obtain ⟨counts, present⟩ := exact'
  -- Every expected name is the name of some field.
  have subset : names ⊆ fs.map (fun (p : String × Lean.Json) => p.1) := by
    intro name mem
    obtain ⟨pair, inFs, isName⟩ := List.any_eq_true.mp (present name mem)
    exact List.mem_map.mpr ⟨pair, inFs, by simpa using isName⟩
  -- A field whose name is not expected would leave no room for the expected ones.
  have inside : ∀ pair ∈ fs, names.contains pair.1 = true := by
    intro pair mem
    by_cases present? : names.contains pair.1 = true
    · exact present?
    exfalso
    have notMem : pair.1 ∉ names := by simpa using present?
    have memL : pair.1 ∈ fs.map (fun (p : String × Lean.Json) => p.1) :=
      List.mem_map.mpr ⟨pair, mem, rfl⟩
    have sub' : names ⊆ (fs.map (fun (p : String × Lean.Json) => p.1)).erase pair.1 := by
      intro name nm
      have ne : name ≠ pair.1 := by
        intro eq
        apply notMem
        rw [← eq]
        exact nm
      exact (List.mem_erase_of_ne ne).mpr (subset nm)
    have count := distinct.length_le_of_subset sub'
    rw [List.length_erase_of_mem memL, List.length_map] at count
    have positive : 0 < fs.length := List.length_pos_of_mem mem
    omega
  unfold hasOnly outsideField
  rw [Option.isNone_iff_eq_none, List.find?_eq_none]
  intro pair mem
  simpa using inside pair mem

/-! ## The error object -/

/-- A multiple of `10^e` other than 0 has a binary logarithm of at least `e`. -/
private theorem le_log2_of_emod_eq_zero {m : Int} {e : Nat} (hm : m ≠ 0) (h : m % 10 ^ e = 0) :
    e ≤ m.natAbs.log2 := by
  have hd : (10 : Int) ^ e ∣ m := Int.dvd_of_emod_eq_zero h
  have hn : 10 ^ e ∣ m.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hd
    simpa [Int.natAbs_pow] using this
  exact Base.le_log2_of_ten_pow_le (Nat.le_of_dvd (Int.natAbs_pos.mpr hm) hn)

/-- The integer reader on a number tests only whether `10^e` divides the mantissa. -/
theorem integer_num (what : String) (m : Int) (e : Nat) :
    integer what (.num ⟨m, e⟩) =
      if m % 10 ^ e = 0 then pure (m / 10 ^ e) else reject s!"{what}: not an integer" := by
  by_cases h0 : m = 0
  · subst h0
    simp [integer]
  · by_cases hl : m.natAbs.log2 < e
    · have h : m % 10 ^ e ≠ 0 := fun h => absurd (le_log2_of_emod_eq_zero h0 h) (by omega)
      simp [integer, h0, hl, h]
    · simp [integer, h0, hl]

/-- The integer reader reads back the number that an integer writes. -/
theorem integer_fromInt (what : String) (c : Int) :
    integer what (.num (.fromInt c)) = .ok c := by
  simp [integer_num, Lean.JsonNumber.fromInt]
  rfl

/-- The reader of error objects reads back the error object that the writer writes for any error.

That holds for data of any value, the JSON `null` among them. -/
theorem rpcErrorOfJson_json (e : RpcError) : rpcErrorOfJson (rpcErrorJson e) = .ok e := by
  obtain ⟨c, m, d⟩ := e
  cases d with
  | none =>
    obtain ⟨kvs, hobj, -, hmem, hd⟩ := toList_mkObj (pairs :=
      [("code", .num (.fromInt c)), ("message", .str m)]) (by simp)
    have hc := lookup_of_mem hd ((hmem _).mpr (by simp : ("code", Lean.Json.num (.fromInt c)) ∈
      [("code", Lean.Json.num (.fromInt c)), ("message", Lean.Json.str m)]))
    have hm := lookup_of_mem hd ((hmem _).mpr (by simp : ("message", Lean.Json.str m) ∈
      [("code", Lean.Json.num (.fromInt c)), ("message", Lean.Json.str m)]))
    have hdata : kvs.toList.lookup "data" = none := by
      rw [List.lookup_eq_none_iff]
      intro p hp
      have := (hmem p).mp hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl <;> simp
    have hall : (kvs.toList.all fun (name, _) =>
        name == "code" || name == "message" || name == "data") = true := by
      rw [List.all_eq_true]
      intro p hp
      have := (hmem p).mp hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl <;> simp
    have hobj' : rpcErrorJson ⟨c, m, none⟩ = .obj kvs := hobj
    rw [hobj']
    simp only [rpcErrorOfJson, hall, field, hc, hm, hdata, ite_true, pure_bind, integer_fromInt]
    rfl
  | some v =>
    obtain ⟨kvs, hobj, -, hmem, hd⟩ := toList_mkObj (pairs :=
      [("code", .num (.fromInt c)), ("message", .str m), ("data", v)]) (by simp)
    have hc := lookup_of_mem hd ((hmem _).mpr (by simp : ("code", Lean.Json.num (.fromInt c)) ∈
      [("code", Lean.Json.num (.fromInt c)), ("message", Lean.Json.str m), ("data", v)]))
    have hm := lookup_of_mem hd ((hmem _).mpr (by simp : ("message", Lean.Json.str m) ∈
      [("code", Lean.Json.num (.fromInt c)), ("message", Lean.Json.str m), ("data", v)]))
    have hdata := lookup_of_mem hd ((hmem _).mpr (by simp : ("data", v) ∈
      [("code", Lean.Json.num (.fromInt c)), ("message", Lean.Json.str m), ("data", v)]))
    have hall : (kvs.toList.all fun (name, _) =>
        name == "code" || name == "message" || name == "data") = true := by
      rw [List.all_eq_true]
      intro p hp
      have := (hmem p).mp hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl <;> simp
    have hobj' : rpcErrorJson ⟨c, m, some v⟩ = .obj kvs := hobj
    rw [hobj']
    simp only [rpcErrorOfJson, hall, field, hc, hm, hdata, ite_true, pure_bind, integer_fromInt]
    rfl

/-- A JSON value reads as an integer exactly when it is a number that equals an integer.

A JSON number in Lean is a mantissa `m` over `10` to the power of an exponent `e`.

It reads as `m / 10 ^ e` when `10 ^ e` divides `m`. -/
theorem integer_eq_ok_iff {what : String} {j : Lean.Json} {i : Int} :
    integer what j = .ok i ↔ ∃ m e, j = .num ⟨m, e⟩ ∧ m % 10 ^ e = 0 ∧ i = m / 10 ^ e := by
  cases j with
  | num n =>
    obtain ⟨m, e⟩ := n
    constructor
    · intro hi
      by_cases h : m % 10 ^ e = 0
      · simp only [integer_num, h, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hi
        exact ⟨m, e, rfl, h, hi.symm⟩
      · simp [integer_num, h, reject, throw, throwThe, MonadExceptOf.throw] at hi
    · rintro ⟨m', e', heq, h, rfl⟩
      simp only [Lean.Json.num.injEq, Lean.JsonNumber.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simp [integer_num, h, pure, Except.pure]
  | _ => simp [integer, reject, throw, throwThe, MonadExceptOf.throw]

/-- A JSON value reads as an error object exactly when it is an object with no unknown member.

The known members are `code`, `message` and `data`.

The code is the integer under `code`, and the message the string under `message`.

The data is the value under `data`, `null` included, or none when it is missing. -/
theorem rpcErrorOfJson_eq_ok_iff {j : Lean.Json} {e : RpcError} :
    rpcErrorOfJson j = .ok e ↔ ∃ kvs, j = .obj kvs ∧
      (∀ member ∈ kvs.toList, member.1 = "code" ∨ member.1 = "message" ∨
        member.1 = "data") ∧
      (∃ c, kvs.toList.lookup "code" = some c ∧ integer "code" c = .ok e.code) ∧
      kvs.toList.lookup "message" = some (.str e.message) ∧
      kvs.toList.lookup "data" = e.data := by
  obtain ⟨code, message, data⟩ := e
  cases j with
  | obj kvs =>
    have allIff : (kvs.toList.all fun (name, _) =>
        name == "code" || name == "message" || name == "data") = true ↔
        ∀ member ∈ kvs.toList, member.1 = "code" ∨ member.1 = "message" ∨
          member.1 = "data" := by
      simp [List.all_eq_true, or_assoc]
    simp only [rpcErrorOfJson, Lean.Json.obj.injEq, exists_eq_left']
    by_cases hall : (kvs.toList.all fun (name, _) =>
        name == "code" || name == "message" || name == "data") = true
    · rw [and_iff_right (allIff.mp hall)]
      cases hc : kvs.toList.lookup "code" with
      | none =>
        simp [hall, hc, field, reject, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
      | some cj =>
        cases hi : integer "code" cj with
        | error _ => simp [hall, hc, hi, field, bind, Except.bind, pure, Except.pure]
        | ok c =>
          cases hm : kvs.toList.lookup "message" with
          | none =>
            simp [hall, hc, hi, hm, field, reject, throw, throwThe, MonadExceptOf.throw, bind,
              Except.bind, pure, Except.pure]
          | some mj =>
            cases mj <;> simp [hall, hc, hi, hm, field, string, reject, throw, throwThe,
              MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]
    · constructor
      · intro h
        simp [hall, reject, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      · rintro ⟨members, -⟩
        exact absurd (allIff.mpr members) hall
  | _ => simp [rpcErrorOfJson, reject, throw, throwThe, MonadExceptOf.throw]

end EthLib.Serialization.JsonRpc
