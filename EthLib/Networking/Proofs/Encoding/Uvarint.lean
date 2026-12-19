module

public import EthLib.Networking.Encoding.Uvarint
public import EthLib.Networking.Proofs.Encoding.Varint
import EthLib.Base.Proofs.CodeInjective

/-!
# Proofs: multiformats unsigned varints

- A value below `2^63` encodes in at most nine bytes, and every value in at least one.
- Decoding reads back such a value from an encoding, whatever bytes follow it.
- The decoder accepts only these encodings, so each value has exactly one.
- An input is refused as too large exactly when it starts with nine continued bytes, then `0x01`.
- Two errors with one code come from one constructor.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Encoding.Uvarint

open EthLib.Networking.Encoding.Uvarint
open EthLib.Networking.Encoding.Varint (radix payloadBits encodeAux)

/-- The bound is below `2^64`, so a value below it survives the conversion to 64 bits. -/
private theorem toNat_ofNat {n : Nat} (h : n < bound) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat_of_lt']
  simp only [bound] at h
  simp only [UInt64.size]
  omega

/-- A value below `2^63` encodes in at most nine bytes. -/
theorem encode_length_le {n : Nat} (h : n < bound) : (encode n).length ≤ maxLength := by
  have hn : n < radix ^ (8 + 1) := by
    simpa [bound, radix, payloadBits] using h
  have hv := toNat_ofNat h
  show (encodeAux (UInt64.ofNat n).toNat _).length ≤ maxLength
  rw [hv]
  exact Varint.length_encodeAux_le_of_lt (k := 8) hn

/-- An unsigned varint is at least one byte. -/
theorem encode_ne_nil (n : Nat) : encode n ≠ [] := by
  simp only [encode, Encoding.Varint.encode, Encoding.Varint.maxLength, Encoding.Varint.encodeAux]
  split <;> simp

/-- Decoding an encoding followed by any bytes returns the value and those bytes. -/
theorem decode_encode {n : Nat} (h : n < bound) (rest : List UInt8) :
    decode (encode n ++ rest) = .ok (n, rest) := by
  have hv := toNat_ofNat h
  have hb : ¬ bound ≤ n := Nat.not_le.mpr h
  simp [decode, encode, Varint.split_encode, Varint.decode_encode, Except.mapError, bind,
    Except.bind, pure, Except.pure, hv, hb]

/-- A decoded value is below `2^63`, and the input is its encoding followed by the rest. -/
theorem encode_decode {bytes rest : List UInt8} {n : Nat} (h : decode bytes = .ok (n, rest)) :
    n < bound ∧ encode n ++ rest = bytes := by
  simp only [decode] at h
  cases hd : EthLib.Networking.Encoding.Varint.decode
      (EthLib.Networking.Encoding.Varint.split bytes).1 with
  | error e => simp [hd, Except.mapError, bind, Except.bind] at h
  | ok v =>
      simp only [hd, Except.mapError, bind, Except.bind] at h
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hv := Varint.encode_decode hd
        refine ⟨by omega, ?_⟩
        have : UInt64.ofNat v.toNat = v := UInt64.ofNat_toNat
        rw [encode, this, hv]
        exact Varint.split_append bytes

/-- The decoder accepts exactly the encodings of values below `2^63`, then any bytes. -/
theorem decode_eq_ok_iff {bytes rest : List UInt8} {n : Nat} :
    decode bytes = .ok (n, rest) ↔ n < bound ∧ encode n ++ rest = bytes :=
  ⟨encode_decode, fun ⟨hn, he⟩ => he ▸ decode_encode hn rest⟩

/-- Two errors with one code come from one constructor. -/
theorem _root_.EthLib.Networking.Encoding.Uvarint.UvarintError.code_injective
    (e₁ e₂ : UvarintError) (h : e₁.code = e₂.code) : e₁.ctorIdx = e₂.ctorIdx := by
  code_injective UvarintError.code

/-! ## Values past the practical maximum -/

section

open EthLib.Networking.Encoding

/-- The decoder refuses `w` as too large exactly when the prefix decodes to `w` and `w ≥ 2^63`. -/
private theorem decode_eq_tooLarge_iff_varint {bytes : List UInt8} {w : UInt64} :
    decode bytes = .error (.tooLarge w) ↔
      Varint.decode (Varint.split bytes).1 = .ok w ∧ bound ≤ w.toNat := by
  simp only [decode]
  cases hd : Varint.decode (Varint.split bytes).1 with
  | error e => simp [Except.mapError, bind, Except.bind]
  | ok v =>
      by_cases hb : bound ≤ v.toNat <;>
        simp [Except.mapError, bind, Except.bind, hb, throw, throwThe, MonadExceptOf.throw, pure,
          Except.pure, eq_comm] <;>
        rintro rfl <;> omega

/-- Up to nine bytes then a last byte denote `2^63` to `2^64 - 1` exactly for nine then `0x01`. -/
private theorem bound_le_valueOf_iff {a : List UInt8} {x : UInt8} (hl : a.length < 10)
    (hx : x.toNat < Varint.continuation) :
    (bound ≤ Varint.valueOf (a ++ [x]) ∧ Varint.valueOf (a ++ [x]) < 2 ^ 64) ↔
      a.length = 9 ∧ x = 0x01 := by
  have hxv : Varint.valueOf [x] = x.toNat := by
    simp only [Varint.valueOf, Varint.radix_eq]; rw [Varint.continuation_eq] at hx; omega
  have hva := Varint.valueOf_lt a
  have h9 : (128 : Nat) ^ 9 = 2 ^ 63 := rfl
  rw [Varint.valueOf_append, hxv, Varint.radix_eq]
  rw [Varint.radix_eq] at hva
  rw [Varint.continuation_eq] at hx
  simp only [bound]
  constructor
  · rintro ⟨hb, ho⟩
    -- Fewer than nine bytes before the last leave the value below `2^63`.
    have hlen : a.length = 9 := by
      refine Nat.le_antisymm (by omega) (Nat.le_of_not_lt fun hne => ?_)
      have hp : 128 ^ (a.length + 1) ≤ 128 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
      have hm := Nat.mul_le_mul_left (128 ^ a.length) (show x.toNat ≤ 127 by omega)
      rw [Nat.pow_succ] at hp
      omega
    rw [hlen] at hb ho hva
    -- With nine, the last byte counts `2^63` times, so it is 1.
    rw [h9] at hb ho hva
    refine ⟨hlen, UInt8.toNat_inj.mp ?_⟩
    rcases Nat.lt_or_ge x.toNat 2 with hx2 | hx2
    · rcases Nat.lt_or_ge x.toNat 1 with hx1 | hx1
      · have : x.toNat = 0 := by omega
        rw [this] at hb; omega
      · show x.toNat = 1; omega
    · have := Nat.mul_le_mul_left (2 ^ 63) hx2
      omega
  · rintro ⟨hlen, rfl⟩
    rw [hlen] at hva ⊢
    rw [h9] at hva ⊢
    show 2 ^ 63 ≤ _ + 2 ^ 63 * 1 ∧ _ + 2 ^ 63 * 1 < 2 ^ 64
    omega

/-- An input is refused as too large exactly when it starts with nine continued bytes, then `0x01`.

That varint is minimal and below `2^64`, but it takes a tenth byte, past the practical maximum.

Another tenth byte below `0x80` is refused otherwise: `0x00` pads, and `0x02` to `0x7f` overflow. -/
theorem decode_eq_tooLarge_iff {bytes : List UInt8} {w : UInt64} :
    -- The decoder refuses the value `w` as too large.
    decode bytes = .error (.tooLarge w) ↔
      -- The first nine bytes carry the continuation bit.
      (∀ c ∈ bytes.take 9, 0x80 ≤ c.toNat) ∧
        -- The tenth byte is `0x01`.
        bytes[9]? = some 0x01 ∧
          -- The error carries the value of those ten bytes.
          w.toNat = Varint.valueOf (bytes.take 10) := by
  have hc := Varint.continuation_eq
  rw [decode_eq_tooLarge_iff_varint]
  constructor
  · rintro ⟨hd, hb⟩
    -- The prefix passed the shape check: continued bytes, then a last byte.
    have hd' := hd
    unfold Varint.decode at hd'
    cases hg : Varint.groups Varint.maxLength (Varint.split bytes).1 with
    | error e => rw [hg] at hd'; cases hd'
    | ok gs =>
        rw [hg] at hd'
        obtain ⟨rfl, a, x, hsp, ha, hx, hl⟩ := Varint.groups_eq_ok_iff.mp hg
        rw [hsp] at hd'
        rw [hsp] at hg
        simp only at hd'
        split at hd'
        · cases hd'
        split at hd'
        · cases hd'
        rename_i ho
        cases hd'
        have hv : (UInt64.ofNat (Varint.valueOf (a ++ [x]))).toNat = Varint.valueOf (a ++ [x]) :=
          UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
        rw [hv] at hb
        obtain ⟨hlen, rfl⟩ := (bound_le_valueOf_iff hl hx).mp ⟨hb, by omega⟩
        -- The input is that prefix, then the rest of the split.
        have hk := Varint.split_append bytes
        rw [hsp] at hk
        rw [← hk]
        refine ⟨?_, ?_, ?_⟩
        · intro c hcm
          rw [List.append_assoc, List.take_append_of_le_length (by omega),
            List.take_of_length_le (by omega)] at hcm
          rw [← hc]
          exact ha c hcm
        · rw [List.append_assoc, List.getElem?_append_right (by omega), hlen]
          rfl
        · rw [List.take_append_of_le_length (by simp [hlen]),
            List.take_of_length_le (by simp [hlen])]
          exact hv
  · rintro ⟨ha, h9, hw⟩
    -- Cut the input into nine bytes, `0x01`, and the rest.
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp h9
    obtain ⟨a, r, rfl, hal⟩ : ∃ a r, bytes = a ++ 0x01 :: r ∧ a.length = 9 := by
      refine ⟨bytes.take 9, bytes.drop 10, ?_, by simp; omega⟩
      conv => lhs; rw [← List.take_append_drop 9 bytes]
      rw [List.drop_eq_getElem_cons hlt, heq]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at ha
    have ht10 : (a ++ 0x01 :: r).take 10 = a ++ [0x01] := by
      rw [List.take_append, List.take_of_length_le (by omega), hal]
      rfl
    rw [ht10] at hw
    have ha' : ∀ c ∈ a, Varint.continuation ≤ c.toNat := by rw [hc]; exact ha
    have h1 : (0x01 : UInt8).toNat < Varint.continuation := by rw [hc]; decide
    have hl : a.length < Varint.maxLength := by rw [hal]; decide
    obtain ⟨hb, ho⟩ := (bound_le_valueOf_iff (by omega) h1).mpr ⟨hal, rfl⟩
    -- The prefix passes the shape check, has no padding and fits 64 bits.
    have hnm : Varint.nonMinimal (a ++ [0x01]) = false := by simp [Varint.nonMinimal]
    have hv : (UInt64.ofNat (Varint.valueOf (a ++ [0x01]))).toNat =
        Varint.valueOf (a ++ [0x01]) :=
      UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
    have hweq : w = UInt64.ofNat (Varint.valueOf (a ++ [0x01])) :=
      UInt64.toNat_inj.mp (by rw [hv, hw])
    subst hweq
    have hg := Varint.groups_eq_ok_iff.mpr ⟨rfl, a, 0x01, rfl, ha', h1, hl⟩
    rw [show a ++ 0x01 :: r = a ++ [0x01] ++ r by simp, Varint.split_append_of_groups_eq_ok r hg,
      hv]
    exact ⟨by simp [Varint.decode, hg, hnm, Nat.not_le.mpr ho], hb⟩

end

end EthLib.Networking.Proofs.Encoding.Uvarint
