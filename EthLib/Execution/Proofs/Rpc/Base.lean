module

public import EthLib.Execution.Rpc.Base
public import EthLib.Serialization.Proofs.JsonRpc
import EthLib.Base.Proofs.ByteOrder
import EthLib.Base.Proofs.Digits
import EthLib.Base.Proofs.Nat

/-!
# Proofs: the base types of the execution JSON-RPC API

Each reader of a base type reads back what its writer writes.

A byte reads back from the digits of its value, and a decimal number from its decimal digits.

Its two lowercase hex digits, as `0x05` for 5, are the only other text that reads as a byte.

The 32-bit and 256-bit numbers read back from their quantities.

A storage slot reads back from the hex digits of its 32 bytes.

A hash reads exactly from `0x` and the lowercase hex digits of its 32 bytes.

Dropping the trailing zeros of a fraction keeps its value and leaves no trailing zero.
-/

public section

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Serialization.JsonRpc

/-- A hash reads exactly from `0x` and two lowercase hex digits for each of its 32 bytes. -/
theorem hash32_eq_ok_iff {what : String} {j : Lean.Json} {h : Hash32} :
    hash32 what j = .ok h ↔ j = .str (hexString h.toList) :=
  fixedBytes_false_eq_ok_iff

/-- A byte has one hex digit below sixteen and two from sixteen on. -/
private theorem toDigits_byte (n : Nat) (hn : n < 256) :
    Nat.toDigits 16 n =
      if n < 16 then [n.digitChar] else [(n / 16).digitChar, (n % 16).digitChar] := by
  rw [Nat.toDigits_eq_ite (by decide)]
  split
  · rfl
  · rw [Nat.toDigits_of_lt_base (by omega)]; rfl

/-- Each hex digit below sixteen is an ASCII character whose code decodes to its value. -/
private theorem hex_digit_char : ∀ d, d < 16 →
    (Nat.digitChar d).val ≤ 0x7F ∧
      asciiHexValue false (Nat.digitChar d).val.toUInt8 = some d.toUInt8 := by
  simp only [Base.digitChar_eq]
  decide

/-- The hex digits of a byte are one or two ASCII characters, and they read back as the byte. -/
private theorem byte_digits : ∀ n, n < 256 →
    (∀ c ∈ Nat.toDigits 16 n, c.val ≤ 0x7F) ∧
      (0 < (Nat.toDigits 16 n).length ∧ (Nat.toDigits 16 n).length ≤ 2) ∧
      (∀ c ∈ (Nat.toDigits 16 n).map (fun c => c.val.toUInt8), (asciiHexValue false c).isSome) ∧
      ((Nat.toDigits 16 n).map (fun c => c.val.toUInt8)).foldl
        (fun a c => 16 * a + (asciiHexValue false c).getD 0) (0 : UInt8) = n.toUInt8 := by
  intro n hn
  rw [toDigits_byte n hn]
  split
  · rename_i hlt
    obtain ⟨hascii, hhex⟩ := hex_digit_char n hlt
    refine ⟨?_, by simp, ?_, ?_⟩
    · intro c hc
      simp only [List.mem_singleton] at hc
      exact hc ▸ hascii
    · intro c hc
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hc
      rw [hc, hhex]
      rfl
    · simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, hhex,
        Option.getD_some]
      apply UInt8.toNat_inj.mp
      simp only [UInt8.toNat_add, UInt8.toNat_mul, UInt8.toNat_ofNat, UInt8.toNat_ofNat',
        Nat.toUInt8_eq]
      omega
  · rename_i hge
    obtain ⟨ha1, hh1⟩ := hex_digit_char (n / 16) (by omega)
    obtain ⟨ha2, hh2⟩ := hex_digit_char (n % 16) (by omega)
    refine ⟨?_, by simp, ?_, ?_⟩
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> assumption
    · intro c hc
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · rw [hh1]; rfl
      · rw [hh2]; rfl
    · simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, hh1, hh2,
        Option.getD_some]
      apply UInt8.toNat_inj.mp
      simp only [UInt8.toNat_add, UInt8.toNat_mul, UInt8.toNat_ofNat, UInt8.toNat_ofNat',
        Nat.toUInt8_eq]
      omega

/-- A loop whose step multiplies by sixteen and adds the digit of a code computes the fold. -/
private theorem forIn_byte {ds : List UInt8}
    {f : UInt8 → UInt8 → Except String (ForInStep UInt8)}
    (h : ∀ c ∈ ds, ∀ s, f c s = .ok (.yield (16 * s + (asciiHexValue false c).getD 0)))
    (acc : UInt8) :
    forIn ds acc f = .ok (ds.foldl (fun a c => 16 * a + (asciiHexValue false c).getD 0) acc) := by
  induction ds generalizing acc with
  | nil => rfl
  | cons c ds ih =>
    rw [List.forIn_cons, h c (by simp) acc]
    exact ih (fun c' hc' s => h c' (by simp [hc']) s) _

/-- The reader of bytes reads back the byte that its writer writes. -/
theorem byte_byteJson (what : String) (b : UInt8) : byte what (byteJson b) = .ok b := by
  have hb := b.toNat_lt
  obtain ⟨hascii, ⟨hpos, hle⟩, hsome, hfold⟩ := byte_digits b.toNat hb
  unfold byteJson quantityJson
  unfold byte
  rw [hexDigits_ascii _ _ hascii]
  simp only [bind, Except.bind]
  have hsize : (List.map (fun c => c.val.toUInt8) (Nat.toDigits 16 b.toNat)).toByteArray.size =
      (Nat.toDigits 16 b.toNat).length := by simp
  rw [ite_eq_right (by rw [hsize]; omega)]
  rw [forIn_eq_forIn_toList]
  have hdata : (List.map (fun c => c.val.toUInt8) (Nat.toDigits 16 b.toNat)).toByteArray.data.toList
      = List.map (fun c => c.val.toUInt8) (Nat.toDigits 16 b.toNat) := by simp
  rw [hdata, forIn_byte, hfold]
  · simp
    rfl
  · intro c hc s
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (hsome c hc)
    simp [hd]
    rfl

/-- A code that the reader takes as a lowercase hex digit is the code of the digit of its value. -/
private theorem code_of_asciiHexValue {c v : UInt8} (h : asciiHexValue false c = some v) :
    v.toNat < 16 ∧ c = (hexDigitChar ⟨v.toNat % 16, Nat.mod_lt _ (by decide)⟩).val.toUInt8 := by
  have lt := (asciiHexValue_lt h).2
  refine ⟨lt, eq_of_asciiHexValue_false ?_⟩
  simpa [Nat.mod_eq_of_lt lt, UInt8.ofNat_toNat] using h

/-- The reader of bytes returns a byte exactly when the text is one of its two forms.

Those forms are its quantity and its two lowercase hex digits, as `0x5` and `0x05` for 5.

So uppercase digits, `0x` alone, three or more digits, and any other JSON are rejected. -/
theorem byte_eq_ok_iff {what : String} {j : Lean.Json} {b : UInt8} :
    byte what j = .ok b ↔ j = byteJson b ∨ j = .str (hexString [b]) := by
  constructor
  · intro h
    unfold byte at h
    obtain ⟨digits, hd, h⟩ := bind_ok_iff.mp h
    dsimp only at h
    split at h
    · cases h
    rename_i hsize
    obtain ⟨w, hw, h⟩ := bind_ok_iff.mp h
    have hwb : w = b := Except.ok.inj h
    subst hwb
    cases j with
    | str s =>
      rw [forIn_eq_forIn_toList] at hw
      have hlen : digits.data.toList.length = 1 ∨ digits.data.toList.length = 2 := by
        simp only [ByteArray.size, ← Array.length_toList] at hsize
        omega
      rcases hlen with hlen | hlen
      · -- One digit: the text is the quantity of the byte, as the reader of numbers says.
        obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hlen
        rw [hc] at hw
        cases hv : asciiHexValue false c with
        | none => simp [hv, bind, Except.bind, pure, Except.pure] at hw
        | some v =>
          simp only [List.forIn_cons, List.forIn_nil, hv, bind, Except.bind, pure,
            Except.pure, Except.ok.injEq] at hw
          subst hw
          left
          have hu : uint what (.str s) = .ok (16 * (0 : UInt8) + v).toNat := by
            have hs1 : digits.size = 1 := by
              simpa [ByteArray.size, ← Array.length_toList] using hlen
            have hall : (digits.data.all fun c => (asciiHexValue false c).isSome) = true := by
              rw [Array.all_eq_true_iff_forall_mem]
              intro x hx
              rw [← Array.mem_toList_iff, hc, List.mem_singleton] at hx
              subst hx
              simp [hv]
            unfold uint uintDigits
            rw [hd]
            simp only [bind, Except.bind]
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hall]
            simp only [pure, Except.pure, Except.ok.injEq]
            rw [hexNumber_eq, hc]
            simp [asciiHexValue_true_of_asciiHexValue hv]
          exact uint_eq_ok_iff.mp hu
      · -- Two digits: the text is the two lowercase digits of the byte.
        obtain ⟨c₁, c₂, hc⟩ : ∃ a b, digits.data.toList = [a, b] := by
          exact ⟨_, _, List.eq_getElem_of_length_eq_two _ hlen⟩
        rw [hc] at hw
        cases hv₁ : asciiHexValue false c₁ with
        | none => simp [hv₁, bind, Except.bind, pure, Except.pure] at hw
        | some v₁ =>
          cases hv₂ : asciiHexValue false c₂ with
          | none => simp [hv₁, hv₂, bind, Except.bind, pure, Except.pure] at hw
          | some v₂ =>
            simp only [List.forIn_cons, List.forIn_nil, hv₁, hv₂, bind, Except.bind, pure,
              Except.pure, Except.ok.injEq] at hw
            subst hw
            right
            obtain ⟨lt₁, e₁⟩ := code_of_asciiHexValue hv₁
            obtain ⟨lt₂, e₂⟩ := code_of_asciiHexValue hv₂
            congr 1
            refine eq_of_hexDigits hd ?_
            rw [hexDigits_hexString]
            congr 1
            apply ByteArray.ext
            apply Array.ext'
            have hb : (16 * (16 * (0 : UInt8) + v₁) + v₂).toNat = 16 * v₁.toNat + v₂.toNat := by
              simp only [UInt8.toNat_add, UInt8.toNat_mul]
              simp
              omega
            rw [hc]
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, byteHexDigits,
              List.map_cons, List.map_nil, List.data_toByteArray, e₁, e₂, hb]
            have f₁ : (16 * v₁.toNat + v₂.toNat) / 16 = v₁.toNat % 16 := by omega
            have f₂ : (16 * v₁.toNat + v₂.toNat) % 16 = v₂.toNat % 16 := by omega
            simp only [f₁, f₂]
    | _ => simp [hexDigits] at hd
  · rintro (rfl | rfl)
    · exact byte_byteJson what b
    · unfold byte
      rw [hexDigits_hexString]
      simp only [bind, Except.bind]
      have hb := b.toNat_lt
      have hv := asciiHexValue_hexDigitChar false
      simp only [Char.toUInt8] at hv
      rw [ite_eq_right (by simp [byteHexDigits]), forIn_eq_forIn_toList]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, byteHexDigits,
        List.map_cons, List.map_nil, List.data_toByteArray, List.forIn_cons, List.forIn_nil,
        hv, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
      apply UInt8.toNat_inj.mp
      simp only [UInt8.toNat_add, UInt8.toNat_mul, Nat.toUInt8_eq, UInt8.toNat_ofNat']
      simp
      omega

/-- Each decimal digit of a number is an ASCII digit whose code gives its value. -/
private theorem digitChar_dec : ∀ d, d < 10 →
    (Nat.digitChar d).val ≤ 0x7F ∧ 48 ≤ (Nat.digitChar d).val.toUInt8 ∧
      (Nat.digitChar d).val.toUInt8 ≤ 57 ∧
      ((Nat.digitChar d).val.toUInt8 - 48).toNat = d := by
  simp only [Base.digitChar_eq]
  decide

/-- The decimal digits of a number are ASCII digits whose values, read from the first, give it.

A positive number does not start with the digit `0`. -/
private theorem toDigits_dec (n : Nat) :
    (∀ c ∈ Nat.toDigits 10 n, ∃ d, d < 10 ∧ c = Nat.digitChar d) ∧
      ((Nat.toDigits 10 n).map fun c => c.val.toUInt8).foldl
        (fun acc c => 10 * acc + (c - 48).toNat) 0 = n ∧
      (0 < n → (Nat.toDigits 10 n).head? ≠ some '0') := by
  have hall : ∀ c ∈ Nat.toDigits 10 n, ∃ d, d < 10 ∧ c = Nat.digitChar d := fun c hc =>
    Base.exists_digitChar (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc)
  have hfold : ∀ (l : List Char) (init : Nat), (∀ c ∈ l, ∃ d, d < 10 ∧ c = Nat.digitChar d) →
      (l.map fun c => c.val.toUInt8).foldl (fun acc c => 10 * acc + (c - 48).toNat) init =
        l.foldl (fun acc c => 10 * acc + (c.toNat - 48)) init := by
    intro l
    induction l with
    | nil => intro init _; rfl
    | cons c cs ih =>
      intro init h
      obtain ⟨d, hd, rfl⟩ := h c (by simp)
      simp only [List.map_cons, List.foldl_cons, (digitChar_dec d hd).2.2.2,
        Nat.toNat_digitChar_sub_48_of_lt_ten hd]
      exact ih _ fun c' hc' => h c' (by simp [hc'])
  exact ⟨hall, by rw [hfold _ 0 hall, Base.foldl_toDigits], Base.head?_toDigits_ne_zero n⟩

/-- A loop whose step multiplies by ten and adds the value of a digit code computes the fold. -/
private theorem forIn_dec {ds : List UInt8}
    {f : UInt8 → Nat → Except String (ForInStep Nat)}
    (h : ∀ c ∈ ds, ∀ s, f c s = .ok (.yield (10 * s + (c - 48).toNat))) (acc : Nat) :
    forIn ds acc f = .ok (ds.foldl (fun a c => 10 * a + (c - 48).toNat) acc) := by
  induction ds generalizing acc with
  | nil => rfl
  | cons c ds ih =>
    rw [List.forIn_cons, h c (by simp) acc]
    exact ih (fun c' hc' s => h c' (by simp [hc']) s) _

/-- The reader of 32-bit numbers reads back the quantity of any 32-bit number. -/
theorem uint32_quantityJson (what : String) (x : UInt32) :
    uint32 what (quantityJson x.toNat) = .ok x := by
  unfold uint32
  rw [quantity_toDigits what (bits := 32) (by simpa using x.toNat_lt)]
  simp [bind, Except.bind, pure, Except.pure]

/-- The reader of 256-bit numbers reads back the quantity of any 256-bit number. -/
theorem uint256_quantityJson (what : String) (x : U256) :
    uint256 what (quantityJson x.toNat) = .ok x := by
  unfold uint256
  rw [quantity_toDigits what (bits := 256) (by simpa using x.isLt)]
  simp [bind, Except.bind, pure, Except.pure]

/-- The reader of decimal numbers reads back the number that its writer writes. -/
theorem uintDecimal_uintDecimalJson (what : String) (n : Nat) :
    uintDecimal what (uintDecimalJson n) = .ok n := by
  obtain ⟨hall, hval, hhead⟩ := toDigits_dec n
  have hascii : ∀ c ∈ Nat.toDigits 10 n, c.val ≤ 0x7F := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := hall c hc
    exact (digitChar_dec d hd).1
  have hs : (String.ofList (Nat.toDigits 10 n)).toUTF8 =
      (List.map (fun c => c.val.toUInt8) (Nat.toDigits 10 n)).toByteArray := by
    rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList, ascii_utf8Encode _ hascii]
  unfold uintDecimalJson uintDecimal
  simp only [hs, bind, Except.bind]
  have hne := Nat.toDigits_ne_nil (b := 10) (n := n)
  have hsize : (List.map (fun c => c.val.toUInt8) (Nat.toDigits 10 n)).toByteArray.size =
      (Nat.toDigits 10 n).length := by simp
  rw [ite_eq_right (by rw [hsize]; exact fun h => hne (List.length_eq_zero_iff.mp h))]
  rw [ite_eq_right]
  · rw [forIn_eq_forIn_toList]
    have hdata : (List.map (fun c => c.val.toUInt8) (Nat.toDigits 10 n)).toByteArray.data.toList
        = List.map (fun c => c.val.toUInt8) (Nat.toDigits 10 n) := by simp
    rw [hdata, forIn_dec, hval]
    · rfl
    · intro c hc s
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      obtain ⟨d, hd, rfl⟩ := hall c' hc'
      obtain ⟨-, h1, h2, -⟩ := digitChar_dec d hd
      have h12 : 48 ≤ d.digitChar.toUInt8 ∧ d.digitChar.toUInt8 ≤ 57 := ⟨h1, h2⟩
      simp [h12]
      rfl
  · rintro ⟨hgt, hzero⟩
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
    rw [hx] at hzero hgt
    have hx48 : x.val.toUInt8 = 48 := by simpa using hzero
    obtain ⟨d, hd, rfl⟩ := hall x (by simp [hx])
    have hpos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hp
      · simp [Nat.toDigits_zero] at hx
        obtain ⟨rfl, rfl⟩ := hx
        simp at hgt
      · exact hp
    exact hhead hpos (by
      rw [hx]
      have key : ∀ d, d < 10 → (Nat.digitChar d).val.toUInt8 = 48 → Nat.digitChar d = '0' := by
        simp only [Base.digitChar_eq]
        decide
      have h0 : Nat.digitChar d = '0' := key d hd hx48
      simp [h0])

/-- The two hex digits of each byte, read as one number, give the number that the bytes write. -/
theorem foldl_byteHexDigits (data : List UInt8) (acc : Nat) :
    ((data.flatMap byteHexDigits).map fun c => c.val.toUInt8).foldl
        (fun a c => 16 * a + ((asciiHexValue false c).getD 0).toNat) acc =
      data.foldl (fun a b => 256 * a + b.toNat) acc := by
  induction data generalizing acc with
  | nil => rfl
  | cons b data ih =>
    rw [List.flatMap_cons, List.map_append, List.foldl_append, List.foldl_cons, ← ih]
    have hv := fun n => asciiHexValue_hexDigitChar false n
    simp only [Char.toUInt8] at hv
    simp only [byteHexDigits, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, hv,
      Option.getD_some]
    have hb := b.toNat_lt
    congr 1
    simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
    omega

/-- A loop whose step multiplies by sixteen and adds the value of a digit computes the fold. -/
theorem forIn_hex {ds : List UInt8}
    {f : UInt8 → Nat → Except String (ForInStep Nat)}
    (h : ∀ c ∈ ds, ∀ s, f c s = .ok (.yield (16 * s + ((asciiHexValue false c).getD 0).toNat)))
    (acc : Nat) :
    forIn ds acc f =
      .ok (ds.foldl (fun a c => 16 * a + ((asciiHexValue false c).getD 0).toNat) acc) := by
  induction ds generalizing acc with
  | nil => rfl
  | cons c ds ih =>
    rw [List.forIn_cons, h c (by simp) acc]
    exact ih (fun c' hc' s => h c' (by simp [hc']) s) _

/-- The reader of storage slots reads back the 32 bytes that the writer of bytes writes. -/
theorem bytesMax32_dataJson (what : String) (v : Bytes32) :
    bytesMax32 what (dataJson v.toList) = .ok v := by
  unfold bytesMax32 dataJson
  rw [hexDigits_hexString]
  simp only [bind, Except.bind]
  have hsize : ((v.toList.flatMap byteHexDigits).map fun c => c.val.toUInt8).toByteArray.size =
      64 := by
    simp [byteHexDigits, List.map_const']
  rw [ite_eq_right (by rw [hsize]; omega), forIn_eq_forIn_toList]
  have hdata : ((v.toList.flatMap byteHexDigits).map fun c => c.val.toUInt8).toByteArray.data.toList
      = (v.toList.flatMap byteHexDigits).map fun c => c.val.toUInt8 := by simp
  rw [hdata, forIn_hex, foldl_byteHexDigits]
  · simp only [pure, Except.pure, Except.ok.injEq]
    -- The bytes of `v`, read as a number and written back on 32 bytes, are `v`.
    rw [← ByteOrder.ofBE_eq_foldl]
    exact ByteOrder.toBE_ofBE v
  · intro c hc s
    simp only [List.mem_map, List.mem_flatMap, byteHexDigits, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    obtain ⟨_, ⟨b, -, rfl | rfl⟩, rfl⟩ := hc <;>
    · have hv := asciiHexValue_hexDigitChar false
      simp only [Char.toUInt8] at hv
      rw [hv]
      rfl

/-- Dropping the trailing zeros keeps the value, with at most the places it was given. -/
theorem dropTrailingZeros_value (digits places : Nat) :
    (dropTrailingZeros digits places).2 ≤ places ∧
      (dropTrailingZeros digits places).1 * 10 ^ (places - (dropTrailingZeros digits places).2) =
        digits := by
  induction places generalizing digits with
  | zero => simp [dropTrailingZeros]
  | succ places ih =>
    unfold dropTrailingZeros
    split
    · next zero =>
      obtain ⟨le, value⟩ := ih (digits / 10)
      refine ⟨by omega, ?_⟩
      -- One place more multiplies by ten, which the last digit of zero gives back.
      rw [show places + 1 - (dropTrailingZeros (digits / 10) places).2 =
        places - (dropTrailingZeros (digits / 10) places).2 + 1 by omega, Nat.pow_succ,
        ← Nat.mul_assoc, value]
      omega
    · simp

/-- What is left has no places, or a last digit that is not zero. -/
theorem dropTrailingZeros_canonical (digits places : Nat) :
    (dropTrailingZeros digits places).2 = 0 ∨ (dropTrailingZeros digits places).1 % 10 ≠ 0 := by
  induction places generalizing digits with
  | zero => simp [dropTrailingZeros]
  | succ places ih =>
    unfold dropTrailingZeros
    split
    · exact ih (digits / 10)
    · next nonzero => exact .inr nonzero

end EthLib.Execution.Rpc
