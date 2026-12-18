module

public import EthLib.Networking.Proofs.Snappy.Block
public import EthLib.Networking.Snappy.Encode

/-!
# `Networking.Proofs.Snappy.Encode`

The decoder reads the elements that the encoder writes.

Source: [`format_description.txt`][format] of `google/snappy`.

[format]: https://github.com/google/snappy/blob/946606459314e55d029c85f9a8c46f8809467f0f/format_description.txt
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Snappy.Encode

open EthLib.Base (ByteOrder.toLE)
open EthLib.Networking.Snappy
open EthLib.Networking.Proofs.Snappy.Block

/-- Bytes `e` take the output `o` to the output `o'`, for a block that declares `declared` bytes.

The element loop reads `e` followed by any `s`, and then reads `s` with the output `o'`.

Each side runs with fuel equal to the length of its input.
-/
def Reads (declared : Nat) (e o o' : List UInt8) : Prop :=
  ∀ s, decompressElements declared (e ++ s) o.toByteArray (e ++ s).length =
    decompressElements declared s o'.toByteArray s.length

/-- No bytes leave the output as it is. -/
theorem Reads.nil (declared : Nat) (o : List UInt8) : Reads declared [] o o :=
  fun _ => rfl

/-- Bytes that take `o` to `o'`, then bytes that take `o'` to `o''`, take `o` to `o''`. -/
theorem Reads.trans {declared : Nat} {e₁ e₂ o o' o'' : List UInt8}
    (h₁ : Reads declared e₁ o o') (h₂ : Reads declared e₂ o' o'') :
    Reads declared (e₁ ++ e₂) o o'' := by
  intro s
  rw [List.append_assoc, h₁ (e₂ ++ s), h₂ s]

/-- Nonempty bytes that the loop reads in one step, whatever follows, take `o` to `o'`. -/
theorem reads_of_step {declared : Nat} {e o o' : List UInt8} (he : e ≠ [])
    (h : ∀ (s : List UInt8) (fuel : Nat), decompressElements declared (e ++ s) o.toByteArray
      (fuel + 1) = decompressElements declared s o'.toByteArray fuel) :
    Reads declared e o o' := by
  intro s
  obtain ⟨k, hk⟩ : ∃ k, e.length = k + 1 :=
    ⟨e.length - 1, by have := List.length_pos_iff.mpr he; omega⟩
  rw [show (e ++ s).length = (k + s.length) + 1 by simp [hk]; omega, h]
  exact decompressElements_fuel declared s _ (by omega)

/-! ## Literals (§2.1) -/

/-- The bytes of a literal take the output to the output followed by the data. -/
theorem reads_literal {declared : Nat} {o data : List UInt8} (hne : data ≠ [])
    (h : data.length ≤ 2 ^ 32) (hd : o.length + data.length ≤ declared) :
    Reads declared (literal data) o (o ++ data) :=
  reads_of_step (by simp [literal, hne]) fun _ fuel =>
    decompressElements_literal_append hne h hd fuel

/-! ## Copies (§2.2) -/

/-- A list `r` that starts with the first `p` bytes of `L` is the first `p + n` bytes of `L`. -/
private theorem eq_take_of_repeat {L r : List UInt8} {p n offset : Nat}
    -- The offset is positive.
    (hoff : 0 < offset)
    -- The offset is at most `p`.
    (hle : offset ≤ p)
    -- The list `L` has at least `p + n` bytes.
    (hpn : p + n ≤ L.length)
    -- The list `r` has `p + n` bytes.
    (hlen : r.length = p + n)
    -- The list `r` starts with the first `p` bytes of `L`.
    (hpre : L.take p <+: r)
    -- Each byte of `r` from `p` on equals the byte `offset` places before it in `r`.
    (hr : ∀ (j : Nat) (hj : p ≤ j) (hjr : j < r.length), r[j] = r[j - offset]'(by omega))
    -- Each byte of `L` at `p` to `p + n - 1` equals the byte `offset` places before it in `L`.
    (hmatch : ∀ (j : Nat) (_hj : p ≤ j) (_hjn : j < p + n) (h1 : j < L.length)
      (h2 : j - offset < L.length), L[j] = L[j - offset]) :
    -- The list `r` is the first `p + n` bytes of `L`.
    r = L.take (p + n) := by
  have key : ∀ (j : Nat) (hjr : j < r.length), r[j] = L[j]'(by omega) := by
    intro j
    induction j using Nat.strongRecOn with
    | _ j ih =>
        intro hjr
        by_cases hjp : j < p
        · have := hpre.getElem (i := j) (by simp; omega)
          simp only [List.getElem_take] at this
          exact this.symm
        · rw [hr j (by omega) hjr, ih (j - offset) (by omega) (by omega),
            hmatch j (by omega) (by omega) (by omega) (by omega)]
  refine List.ext_getElem (by simp; omega) fun j h1 h2 => ?_
  simp only [List.getElem_take]
  exact key j h1

/-- A copy element takes the first `p` bytes of a list `L` to its first `p + len` bytes.

Each byte of the copy is the byte `offset` places before it in `L`.

The offset is from 1 to 65535 and at most `p`, and the length is from 1 to 64.

Both `L` and the declared length hold at least `p + len` bytes.
-/
theorem reads_copyElement {declared : Nat} {L : List UInt8} {p offset len : Nat}
    (hoff : 0 < offset) (hle : offset ≤ p) (hlen1 : 1 ≤ len) (hlen2 : len ≤ maxCopyLength)
    (hbound : offset < copyTwoOffsetBound) (hL : p + len ≤ L.length)
    (hfit : p + len ≤ declared)
    (hmatch : ∀ (j : Nat) (_hj : p ≤ j) (_hjn : j < p + len) (h1 : j < L.length)
      (h2 : j - offset < L.length), L[j] = L[j - offset]) :
    Reads declared (copyElement offset len) (L.take p) (L.take (p + len)) := by
  have hlp : (L.take p).length = p := by simp; omega
  obtain ⟨r, hr, hrlen, hpre, hrep⟩ := copyBytes_spec (o := L.take p) len hoff (by omega)
  have hrL : r = L.take (p + len) :=
    eq_take_of_repeat hoff hle hL (by omega) hpre (fun j hj hjr => hrep j (by omega) hjr) hmatch
  subst hrL
  simp only [maxCopyLength, copyTwoOffsetBound] at hlen2 hbound
  refine reads_of_step ?_ fun s fuel => ?_
  · unfold copyElement; split <;> simp [copyOne, copyTwo]
  unfold copyElement
  by_cases hc : 4 ≤ len ∧ len ≤ 11 ∧ offset < copyOneOffsetBound
  -- A copy with a one-byte offset.
  · obtain ⟨hc1, hc2, hc3⟩ := hc
    simp only [copyOneOffsetBound] at hc3
    have ht : (UInt8.ofNat (1 + (len - 4) * 4 + offset / 256 * 32)).toNat =
        1 + (len - 4) * 4 + offset / 256 * 32 := by
      rw [UInt8.toNat_ofNat']; omega
    have hb : (UInt8.ofNat (offset % 256)).toNat = offset % 256 := by
      rw [UInt8.toNat_ofNat']; omega
    simp only [copyOneOffsetBound, hc1, hc2, hc3, and_self, ↓reduceIte, copyOne, List.cons_append,
      List.nil_append, decompressElements, ht]
    simp [show (1 + (len - 4) * 4 + offset / 256 * 32) % 4 = 1 by omega,
      show (1 + (len - 4) * 4 + offset / 256 * 32) / 4 % 8 = len - 4 by omega,
      show (1 + (len - 4) * 4 + offset / 256 * 32) / 4 / 8 = offset / 256 by omega,
      EthLib.Base.ByteOrder.ofLE_toVector, hb, show 4 + (len - 4) = len by omega,
      show offset / 256 * 256 + offset % 256 = offset by omega,
      Nat.min_eq_left (show p ≤ L.length by omega), show offset ≠ 0 by omega,
      show ¬ declared < p + len by omega, hr]
  -- A copy with a two-byte offset.
  · have ht : (UInt8.ofNat (2 + (len - 1) * 4)).toNat = 2 + (len - 1) * 4 := by
      rw [UInt8.toNat_ofNat']; omega
    have hb0 : (UInt8.ofNat (offset % 256)).toNat = offset % 256 := by
      rw [UInt8.toNat_ofNat']; omega
    have hb1 : (UInt8.ofNat (offset / 256)).toNat = offset / 256 := by
      rw [UInt8.toNat_ofNat']; omega
    simp only [hc, ↓reduceIte, copyTwo, List.cons_append, List.nil_append, decompressElements, ht]
    simp [show (2 + (len - 1) * 4) % 4 = 2 by omega,
      show (2 + (len - 1) * 4) / 4 = len - 1 by omega,
      EthLib.Base.ByteOrder.ofLE_toVector, hb0, hb1, show len - 1 + 1 = len by omega,
      show offset % 256 + 256 * (offset / 256) = offset by omega,
      Nat.min_eq_left (show p ≤ L.length by omega), show offset ≠ 0 by omega,
      show ¬ declared < p + len by omega, show ¬ s.length + 1 + 1 < 2 by omega, hr]

/-- A copy with a four-byte offset takes the first `p` bytes of `L` to its first `p + len`. -/
theorem reads_copyFour {declared : Nat} {L : List UInt8} {p offset len : Nat}
    -- The offset is positive.
    (hoff : 0 < offset)
    -- The offset is below 2^32.
    (hbound : offset < 2 ^ 32)
    -- The offset is at most `p`.
    (hle : offset ≤ p)
    -- The length is at least 1.
    (hlen1 : 1 ≤ len)
    -- The length is at most 64 bytes, the most that one copy element copies.
    (hlen2 : len ≤ maxCopyLength)
    -- The list `L` holds at least `p + len` bytes.
    (hL : p + len ≤ L.length)
    -- The declared length is at least `p + len`.
    (hfit : p + len ≤ declared)
    -- Each byte of the copy is the byte `offset` places before it in `L`.
    (hmatch : ∀ (j : Nat) (_hj : p ≤ j) (_hjn : j < p + len) (h1 : j < L.length)
      (h2 : j - offset < L.length), L[j] = L[j - offset]) :
    -- The tag holds type 11 and len - 1 (§2.2.2), then a little-endian 32-bit offset (§2.2.3).
    Reads declared (UInt8.ofNat (3 + (len - 1) * 4) :: (ByteOrder.toLE 4 offset).toList)
      (L.take p) (L.take (p + len)) := by
  have hlp : (L.take p).length = p := by simp; omega
  obtain ⟨r, hr, hrlen, hpre, hrep⟩ := copyBytes_spec (o := L.take p) len hoff (by omega)
  have hrL : r = L.take (p + len) :=
    eq_take_of_repeat hoff hle hL (by omega) hpre (fun j hj hjr => hrep j (by omega) hjr) hmatch
  subst hrL
  simp only [maxCopyLength] at hlen2
  refine reads_of_step (by simp) fun s fuel => ?_
  have ht : (UInt8.ofNat (3 + (len - 1) * 4)).toNat = 3 + (len - 1) * 4 := by
    rw [UInt8.toNat_ofNat']; omega
  -- The four bytes after the tag read back as the offset.
  have hread :
      (ByteOrder.toLE 4 offset).foldr (fun byte acc => byte.toNat + 256 * acc) 0 = offset :=
    EthLib.Base.ByteOrder.foldr_toLE_of_lt (by omega)
  have h3 : (3 + (len - 1) * 4) % 4 = 3 := by omega
  have hup : (3 + (len - 1) * 4) / 4 + 1 = len := by omega
  simp only [List.cons_append, decompressElements]
  rw [ht, h3, hup]
  simp [EthLib.Base.ByteOrder.ofLE_toVector, hread, show offset ≠ 0 by omega,
    Nat.min_eq_left (show p ≤ L.length by omega), show ¬ declared < p + len by omega, hr,
    show ¬ 4 + s.length < 4 by omega]

/-! ## The encoder -/

/-- The copies that the encoder appends for one offset do not depend on the output before them. -/
theorem toList_emitCopies (offset : Nat) (out : ByteArray) (len : Nat) :
    (emitCopies offset out len).data.toList =
      out.data.toList ++ (emitCopies offset ByteArray.empty len).data.toList := by
  induction len using Nat.strongRecOn generalizing out with
  | _ len ih =>
      unfold emitCopies
      by_cases h0 : len = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        rw [ih _ (by simp only [maxCopyLength]; grind) (out ++ ⟨(copyElement offset _).toArray⟩),
          ih _ (by simp only [maxCopyLength]; grind)
            (ByteArray.empty ++ ⟨(copyElement offset _).toArray⟩)]
        simp

/-- The copies that the encoder writes for one offset copy the next `len` bytes of a list.

They take the first `p` bytes of the list to its first `p + len` bytes.

Each byte the copies write must repeat the byte `offset` places before it.
-/
theorem emitCopies_reads {declared : Nat} {L : List UInt8} {offset : Nat} (hoff : 0 < offset)
    (hbound : offset < copyTwoOffsetBound) (len : Nat) {p : Nat} (hle : offset ≤ p)
    (hL : p + len ≤ L.length) (hfit : p + len ≤ declared)
    (hmatch : ∀ (j : Nat) (_ : p ≤ j) (_ : j < p + len) (h1 : j < L.length)
      (h2 : j - offset < L.length), L[j] = L[j - offset]) :
    Reads declared (emitCopies offset ByteArray.empty len).data.toList (L.take p)
      (L.take (p + len)) := by
  induction len using Nat.strongRecOn generalizing p with
  | _ len ih =>
      rw [emitCopies]
      by_cases h0 : len = 0
      · subst h0
        simpa using Reads.nil declared _
      · simp only [h0, ↓reduceIte]
        -- The length of the next element: 1 to 64 bytes, and at most what remains.
        generalize hn : (if maxCopyLength + 4 ≤ len then maxCopyLength
          else if maxCopyLength < len then maxCopyLength - 4 else len) = n
        have hb : 1 ≤ n ∧ n ≤ len ∧ n ≤ maxCopyLength := by
          subst hn; simp only [maxCopyLength]; grind
        obtain ⟨hn1, hnl, hn2⟩ := hb
        have h₁ := reads_copyElement (declared := declared) (L := L) (p := p) hoff hle hn1 hn2
          hbound (by omega) (by omega)
          (fun j hj hjn h1 h2 => hmatch j hj (by omega) h1 h2)
        have hr := ih (len - n) (by omega) (p := p + n) (by omega) (by omega) (by omega)
          (fun j hj hjn h1 h2 => hmatch j (by omega) (by omega) h1 h2)
        rw [toList_emitCopies]
        simp only [ByteArray.empty_append, List.toList_toArray] at hr ⊢
        rw [show p + len = p + n + (len - n) by omega]
        exact h₁.trans hr

/-- The encoder appends one literal for the bytes of `src` from `lo` up to `hi`, if there are any.

The range must end within `src`.
-/
theorem toList_emitLiteral (out : ByteArray) {src : ByteArray} {lo hi : Nat}
    (hhi : hi ≤ src.size) :
    (emitLiteral out src lo hi).data.toList = out.data.toList ++
      if lo < hi then literal ((src.data.toList.drop lo).take (hi - lo)) else [] := by
  unfold emitLiteral
  by_cases hlt : lo < hi
  · have hsz : src.data.toList.length = src.size := Array.length_toList
    have hdl : ((src.data.toList.drop lo).take (hi - lo)).length = hi - lo := by simp; omega
    -- The slice appends the data after the header, and leaves nothing behind it.
    simp only [hlt, ↓reduceIte, ByteArray.copySlice, literal, hdl]
    have hm : min (hi - lo) (src.data.size - lo) = hi - lo := by
      rw [ByteArray.size_data]; omega
    have h0 : ∀ a b c : Nat, b - (a + b + c - a) = 0 := by intros; omega
    simp [Array.toList_extract, List.extract, Nat.add_sub_cancel' (by omega : lo ≤ hi),
      ← ByteArray.size_data, hm, h0, List.take_of_length_le]
    omega
  · simp [hlt]

/-- The literal for a range of `src` takes the bytes before the range to the bytes up to its end.

The range goes from `lo` up to `hi`, and an empty range gives no bytes.
-/
theorem emitLiteral_reads {declared : Nat} {src : ByteArray} {lo hi : Nat}
    (hlh : lo ≤ hi) (hhi : hi ≤ src.size) (hlen : hi - lo ≤ 2 ^ 32) (hfit : hi ≤ declared) :
    Reads declared (if lo < hi then literal ((src.data.toList.drop lo).take (hi - lo)) else [])
      (src.data.toList.take lo) (src.data.toList.take hi) := by
  by_cases hlt : lo < hi
  · have hsz : src.data.toList.length = src.size := Array.length_toList
    have hlo : (src.data.toList.take lo).length = lo := by simp; omega
    have hdl : ((src.data.toList.drop lo).take (hi - lo)).length = hi - lo := by simp; omega
    simp only [hlt, ↓reduceIte]
    rw [show hi = lo + (hi - lo) by omega, List.take_add, Nat.add_sub_cancel_left]
    refine reads_literal (fun h => ?_) (by omega) (by omega)
    rw [h] at hdl
    simp at hdl
    omega
  · obtain rfl : lo = hi := by omega
    simpa using Reads.nil declared _

end EthLib.Networking.Proofs.Snappy.Encode
