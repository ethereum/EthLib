module

public import EthLib.Networking.Encoding.Uvarint
public import EthLib.Networking.Proofs.Encoding.Varint
import EthLib.Base.Proofs.CodeInjective

/-!
# Proofs: multiformats unsigned varints

- A value below `2^63` encodes in at most nine bytes, and every value in at least one.
- Decoding reads back such a value from an encoding, whatever bytes follow it.
- The decoder accepts only these encodings, so each value has exactly one.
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

theorem findIdx_snoc (a : List UInt8) (x : UInt8)
    (ha : ∀ c ∈ a, Varint.continuation ≤ c.toNat) (hx : x.toNat < Varint.continuation) :
    (a ++ [x]).findIdx (·.toNat < Varint.continuation) = a.length := by
  induction a with
  | nil => simp [List.findIdx_cons, hx]
  | cons b a ih =>
    have hb : ¬ b.toNat < Varint.continuation := Nat.not_lt.mpr (ha b (List.mem_cons_self ..))
    rw [List.cons_append, List.findIdx_cons, ih (fun c hc => ha c (List.mem_cons_of_mem _ hc))]
    simp [hb]

theorem shape_of_tooLarge (bytes : List UInt8) (w : UInt64)
    (h : Uvarint.decode bytes = .error (.tooLarge w)) :
    (∀ c ∈ bytes.take 9, 0x80 ≤ c.toNat) ∧ bytes[9]? = some 0x01 ∧
      w.toNat = Varint.valueOf (bytes.take 10) := by
  have hc : Varint.continuation = 0x80 := rfl
  unfold Uvarint.decode at h
  generalize hs : Varint.split bytes = sp at h
  obtain ⟨head, rest⟩ := sp
  dsimp only at h
  cases hd : Varint.decode head with
  | error e =>
    rw [hd] at h
    cases h
  | ok v =>
    rw [hd] at h
    by_cases hb : Uvarint.bound ≤ v.toNat
    · simp only [Except.mapError, bind, Except.bind, hb, ↓reduceIte, throw, throwThe,
        MonadExceptOf.throw, Except.error.injEq, Uvarint.UvarintError.tooLarge.injEq] at h
      subst h
      unfold Varint.decode at hd
      cases hg : Varint.groups Varint.maxLength head with
      | error e => rw [hg] at hd; cases hd
      | ok gs =>
        rw [hg] at hd
        obtain ⟨rfl, a, x, rfl, ha, hx, hl⟩ := groups_ok hg
        by_cases hn : Varint.nonMinimal (a ++ [x]) = true
        · simp only [hn, ↓reduceIte, reduceCtorEq] at hd
        simp only [hn, Bool.false_eq_true, ↓reduceIte] at hd
        by_cases ho : 2 ^ 64 ≤ Varint.valueOf (a ++ [x])
        · simp only [ho, ↓reduceIte, reduceCtorEq] at hd
        simp only [ho, ↓reduceIte] at hd
        cases hd
        have hv : (UInt64.ofNat (Varint.valueOf (a ++ [x]))).toNat = Varint.valueOf (a ++ [x]) := by
          rw [UInt64.toNat_ofNat']
          exact Nat.mod_eq_of_lt (by omega)
        rw [hv] at hb
        have hva := valueOf_lt a
        have hxv : Varint.valueOf [x] = x.toNat := by
          simp only [Varint.valueOf, radix_eq]; omega
        rw [valueOf_append, hxv] at hb ho
        have hb' : 2 ^ 63 ≤ Varint.valueOf a + 128 ^ a.length * x.toNat := hb
        have hml : Varint.maxLength = 10 := rfl
        rw [hml] at hl
        have hx1 : x.toNat ≤ 127 := by rw [hc] at hx; omega
        -- the length is nine continued bytes
        have hlen : a.length = 9 := by
          refine Nat.le_antisymm (by omega) (Nat.le_of_not_lt fun hne => ?_)
          have hle : a.length + 1 ≤ 9 := by omega
          have hp : 128 ^ (a.length + 1) ≤ 128 ^ 9 := Nat.pow_le_pow_right (by omega) hle
          have : Varint.valueOf a + 128 ^ a.length * x.toNat < 128 ^ (a.length + 1) := by
            rw [Nat.pow_succ]
            have := Nat.mul_le_mul_left (128 ^ a.length) hx1
            omega
          have h63 : (2 : Nat) ^ 63 = 128 ^ 9 := pow_nine.symm
          omega
        rw [hlen] at hb' ho
        have h9 : (128 : Nat) ^ 9 = 2 ^ 63 := pow_nine
        rw [h9] at hb' ho
        have hx0 : x.toNat = 1 := by
          have hlt := valueOf_lt a
          rw [hlen, h9] at hlt
          rcases Nat.lt_or_ge x.toNat 2 with hx2 | hx2
          · rcases Nat.lt_or_ge x.toNat 1 with hx3 | hx3
            · exfalso
              have : x.toNat = 0 := by omega
              rw [this] at hb'
              omega
            · omega
          · exfalso
            have := Nat.mul_le_mul_left (2 ^ 63) hx2
            omega
        have hx' : x = 0x01 := UInt8.toNat_inj.mp hx0
        subst hx'
        -- the prefix is the first ten bytes
        have hk := List.take_append_drop
          ((bytes.take Varint.maxLength).findIdx (·.toNat < Varint.continuation) + 1) bytes
        have hs1 := congrArg Prod.fst hs
        simp only [Varint.split] at hs1
        rw [hs1] at hk
        rw [← hk]
        refine ⟨?_, ?_, ?_⟩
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
          exact hv
    · simp only [Except.mapError, bind, Except.bind, hb, ↓reduceIte, pure, Except.pure,
        reduceCtorEq] at h

theorem tooLarge_of_shape (bytes : List UInt8) (w : UInt64)
    (ha : ∀ c ∈ bytes.take 9, 0x80 ≤ c.toNat) (h9 : bytes[9]? = some 0x01)
    (hw : w.toNat = Varint.valueOf (bytes.take 10)) :
    Uvarint.decode bytes = .error (.tooLarge w) := by
  have hc : Varint.continuation = 0x80 := rfl
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp h9
  obtain ⟨a, r, rfl, hal⟩ : ∃ a r, bytes = a ++ 0x01 :: r ∧ a.length = 9 := by
    refine ⟨bytes.take 9, bytes.drop 10, ?_, by simp; omega⟩
    conv => lhs; rw [← List.take_append_drop 9 bytes]
    rw [List.drop_eq_getElem_cons hlt, heq]
  have ht9 : (a ++ 0x01 :: r).take 9 = a := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have ht10 : (a ++ 0x01 :: r).take 10 = a ++ [0x01] := by
    rw [List.take_append, List.take_of_length_le (by omega), hal]
    rfl
  have hd10 : (a ++ 0x01 :: r).drop 10 = r := by
    rw [List.drop_append, List.drop_of_length_le (by omega), hal]
    rfl
  rw [ht9] at ha
  rw [ht10] at hw
  have ha' : ∀ c ∈ a, Varint.continuation ≤ c.toNat := by rw [hc]; exact ha
  have h1 : (0x01 : UInt8).toNat < Varint.continuation := by rw [hc]; show 1 < 128; omega
  have hsplit : Varint.split (a ++ 0x01 :: r) = (a ++ [0x01], r) := by
    have hml : Varint.maxLength = 10 := rfl
    simp only [Varint.split, hml, ht10, findIdx_snoc a 0x01 ha' h1, hal, hd10]
  have hxv : Varint.valueOf [0x01] = 1 := rfl
  have hv : Varint.valueOf (a ++ [0x01]) = Varint.valueOf a + 2 ^ 63 := by
    rw [valueOf_append, hxv, hal]
  have hva := valueOf_lt a
  rw [hal] at hva
  have h9' : (128 : Nat) ^ 9 = 2 ^ 63 := pow_nine
  rw [h9'] at hva
  have hnm : Varint.nonMinimal (a ++ [0x01]) = false := by
    simp [Varint.nonMinimal]
  have hgr : Varint.groups Varint.maxLength (a ++ [0x01]) = .ok (a ++ [0x01]) :=
    groups_snoc a 0x01 _ ha' h1 (by rw [hal]; show 9 < 10; omega)
  have hlt64 : ¬ 2 ^ 64 ≤ Varint.valueOf (a ++ [0x01]) := by rw [hv]; omega
  have hdec : Varint.decode (a ++ [0x01]) = .ok (UInt64.ofNat (Varint.valueOf (a ++ [0x01]))) := by
    unfold Varint.decode
    simp only [hgr, hnm, Bool.false_eq_true, ↓reduceIte, hlt64]
  have hto : (UInt64.ofNat (Varint.valueOf (a ++ [0x01]))).toNat =
      Varint.valueOf (a ++ [0x01]) := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have hbnd : Uvarint.bound ≤ (UInt64.ofNat (Varint.valueOf (a ++ [0x01]))).toNat := by
    rw [hto, hv]; show 2 ^ 63 ≤ _; omega
  have hweq : w = UInt64.ofNat (Varint.valueOf (a ++ [0x01])) := by
    apply UInt64.toNat_inj.mp
    rw [hto, hw]
  subst hweq
  unfold Uvarint.decode
  rw [hsplit]
  dsimp only
  rw [hdec]
  simp only [Except.mapError, bind, Except.bind, hbnd, ↓reduceIte, throw, throwThe,
    MonadExceptOf.throw]

theorem frontier (bytes : List UInt8) (w : UInt64) :
    Uvarint.decode bytes = .error (.tooLarge w) ↔
      (∀ c ∈ bytes.take 9, 0x80 ≤ c.toNat) ∧ bytes[9]? = some 0x01 ∧
        w.toNat = Varint.valueOf (bytes.take 10) :=
  ⟨shape_of_tooLarge bytes w, fun ⟨ha, h9, hw⟩ => tooLarge_of_shape bytes w ha h9 hw⟩

/-- `Uvarint.decode` fails with `tooLarge w` iff 9 continued bytes are followed by `0x01`.

Any other tenth byte yields a different error (`0x00` is padding; `0x02..0x7f` overflow). -/
theorem decode_tooLarge_iff (bytes : List UInt8) (w : UInt64) :
    EthLib.Networking.Encoding.Uvarint.decode bytes =
        .error (EthLib.Networking.Encoding.Uvarint.UvarintError.tooLarge w) ↔
      (∀ c ∈ bytes.take 9, 0x80 ≤ c.toNat) ∧ bytes[9]? = some 0x01 ∧
        w.toNat = EthLib.Networking.Encoding.Varint.valueOf (bytes.take 10) :=
  frontier bytes w

end EthLib.Networking.Proofs.Encoding.Uvarint
