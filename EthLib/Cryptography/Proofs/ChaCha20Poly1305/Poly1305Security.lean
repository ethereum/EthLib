module

public import EthLib.Cryptography.Proofs.ChaCha20Poly1305
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.SetTheory.Cardinal.Finite
import EthLib.Cryptography.Proofs.Pratt
import EthLib.Base.Proofs.ByteOrder
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Proofs: Poly1305 forgery bounds and nonce-reuse key recovery

The modulus `2^130 - 5` of [RFC 8439 §2.5][rfc] is prime, and each tag comes from `2^128` keys.

Two distinct messages get two chosen tags under few keys, Theorem 3.3 of [Poly1305-AES][bern].

The counts are over all 256-bit one-time keys, so they bound probabilities for a uniform key.

RFC 8439 §2.5 requires that key to be unpredictable, and the AEAD derives it with ChaCha20.

Under one key and nonce, two transcripts leave few candidates for the one-time key.

[rfc]: https://www.rfc-editor.org/rfc/rfc8439#section-2.5
[bern]: https://cr.yp.to/mac/poly1305-20050329.pdf
-/

namespace EthLib.Cryptography.ChaCha20Poly1305

/-! ### Primality of `2^130 - 5` -/

private abbrev p130 : Nat := 2 ^ 130 - 5
private abbrev m128 : Nat := 2 ^ 128
private abbrev clampMask : Nat := 0x0ffffffc0ffffffc0ffffffc0fffffff

private theorem prime_32985101 : Nat.Prime 32985101 := by
  refine EthLib.Cryptography.Pratt.prime_of_lucas 32985101 2
    [(2, 2), (5, 2), (17, 1), (19403, 1)] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  rintro ⟨q, e⟩ hq
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hq
  rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num

private theorem prime_3134801 : Nat.Prime 3134801 := by
  refine EthLib.Cryptography.Pratt.prime_of_lucas 3134801 3
    [(2, 4), (5, 2), (17, 1), (461, 1)] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  rintro ⟨q, e⟩ hq
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hq
  rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num

private theorem prime_4024685905107147541 : Nat.Prime 4024685905107147541 := by
  refine EthLib.Cryptography.Pratt.prime_of_lucas 4024685905107147541 2
    [(2, 2), (3, 2), (5, 1), (13, 1), (43, 1), (4889, 1), (37003, 1), (221101, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  rintro ⟨q, e⟩ hq
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hq
  rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num

private theorem prime_897064739519922787230182993783 :
    Nat.Prime 897064739519922787230182993783 := by
  refine EthLib.Cryptography.Pratt.prime_of_lucas 897064739519922787230182993783 5
    [(2, 1), (73, 1), (487, 1), (3134801, 1), (4024685905107147541, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  rintro ⟨q, e⟩ hq
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hq
  rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · norm_num
  · norm_num
  · norm_num
  · exact prime_3134801
  · exact prime_4024685905107147541

private theorem prime_p130 : Nat.Prime p130 := by
  refine EthLib.Cryptography.Pratt.prime_of_lucas p130 2
    [(2, 1), (23, 1), (32985101, 1), (897064739519922787230182993783, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  rintro ⟨q, e⟩ hq
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hq
  rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · norm_num
  · norm_num
  · exact prime_32985101
  · exact prime_897064739519922787230182993783

/-- The Poly1305 modulus `2^130 - 5` of RFC 8439 §2.5 is prime. -/
public theorem prime_poly1305Modulus : Nat.Prime (2 ^ 130 - 5) :=
  prime_p130

/-! ### Keys split by the clamp, and uniform tags -/

private def low16 (k : Key) : Vector UInt8 16 :=
  Vector.ofFn fun i : Fin 16 => k[i.val]'(by omega)

private def high16 (k : Key) : Vector UInt8 16 :=
  Vector.ofFn fun i : Fin 16 => k[16 + i.val]'(by omega)

private theorem ofLE_lt_m128 (v : Vector UInt8 16) :
    EthLib.Base.ByteOrder.ofLE v < m128 := by
  simpa [m128, show (256 : Nat) ^ 16 = 2 ^ 128 by norm_num] using
    EthLib.Base.ByteOrder.ofLE_lt v

private def keyOfHalves (a b : Vector UInt8 16) : Key :=
  Vector.ofFn fun i : Fin 32 =>
    if h : i.val < 16 then a[i.val] else b[i.val - 16]'(by omega)

private theorem low16_keyOfHalves (a b : Vector UInt8 16) :
    low16 (keyOfHalves a b) = a := by
  ext i hi
  simp [low16, keyOfHalves]

private theorem high16_keyOfHalves (a b : Vector UInt8 16) :
    high16 (keyOfHalves a b) = b := by
  ext i hi
  simp [high16, keyOfHalves]

private theorem keyOfHalves_low16_high16 (k : Key) :
    keyOfHalves (low16 k) (high16 k) = k := by
  ext i hi
  simp only [keyOfHalves, Vector.getElem_ofFn]
  split
  · simp [low16]
  · simp only [high16, Vector.getElem_ofFn, show 16 + (i - 16) = i by omega]

private def ofBits (n : Nat) (f : Fin n → Bool) : Nat :=
  ∑ i : Fin n, if f i then 2 ^ i.val else 0

private theorem ofBits_zero (f : Fin 0 → Bool) : ofBits 0 f = 0 := by
  simp [ofBits]

private theorem ofBits_succ (n : Nat) (f : Fin (n + 1) → Bool) :
    ofBits (n + 1) f = (if f 0 then 1 else 0) + 2 * ofBits n (fun i => f i.succ) := by
  rw [ofBits, ofBits, Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ']
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  cases f i.succ <;> simp

private theorem ofBits_lt (n : Nat) (f : Fin n → Bool) : ofBits n f < 2 ^ n := by
  induction n with
  | zero => simp [ofBits_zero]
  | succ n ih =>
    rw [ofBits_succ, Nat.pow_succ]
    have h := ih (fun i => f i.succ)
    cases f 0 <;> (simp; omega)

private theorem testBit_ofBits (n : Nat) (f : Fin n → Bool) (i : Nat) :
    (ofBits n f).testBit i = if h : i < n then f ⟨i, h⟩ else false := by
  induction n generalizing i with
  | zero => simp [ofBits_zero]
  | succ n ih =>
    cases i with
    | zero =>
      rw [ofBits_succ, Nat.testBit_zero]
      simp only [Nat.zero_lt_succ, dite_true]
      cases h0 : f 0 <;> simp [h0]
    | succ i =>
      rw [ofBits_succ, Nat.testBit_succ]
      have hdiv : ((if f 0 then 1 else 0) +
          2 * ofBits n (fun j => f j.succ)) / 2 = ofBits n (fun j => f j.succ) := by
        cases f 0
        · simp
        · simp
          omega
      rw [hdiv, ih (fun j => f j.succ) i]
      by_cases hi : i < n
      · simp [hi, show i + 1 < n + 1 by omega]
      · simp [hi, show ¬(i + 1 < n + 1) by omega]

private theorem ofBits_testBit (n x : Nat) (hx : x < 2 ^ n) :
    ofBits n (fun i => x.testBit i.val) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_ofBits]
  by_cases hi : i < n
  · simp [hi]
  · simp only [hi, dite_false]
    have hlt : x < 2 ^ i :=
      Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
    exact (Nat.testBit_lt_two_pow hlt).symm

private abbrev Kept := {i : Fin 128 // clampMask.testBit i.val = true}
private abbrev Cleared := {i : Fin 128 // clampMask.testBit i.val = false}

private theorem card_kept : Fintype.card Kept = 106 := by decide
private theorem card_cleared : Fintype.card Cleared = 22 := by decide

private theorem nat_card_kept_fun : Nat.card (Kept → Bool) = 2 ^ 106 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, card_kept]

private theorem nat_card_cleared_fun : Nat.card (Cleared → Bool) = 2 ^ 22 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, card_cleared]

private def combineBits (g : Kept → Bool) (h : Cleared → Bool) : Nat :=
  ofBits 128 fun i =>
    if hi : clampMask.testBit i.val = true then g ⟨i, hi⟩
    else h ⟨i, Bool.eq_false_iff.mpr hi⟩

private theorem combineBits_lt (g : Kept → Bool) (h : Cleared → Bool) :
    combineBits g h < m128 :=
  ofBits_lt 128 _

private theorem testBit_combineBits (g : Kept → Bool) (h : Cleared → Bool) (j : Nat) :
    (combineBits g h).testBit j =
      if hj : j < 128 then
        if hi : clampMask.testBit j = true then g ⟨⟨j, hj⟩, hi⟩
        else h ⟨⟨j, hj⟩, Bool.eq_false_iff.mpr hi⟩
      else false := by
  simp [combineBits, testBit_ofBits]

private def keyFullEquiv : Key ≃ (Kept → Bool) × (Cleared → Bool) × Fin m128 where
  toFun k :=
    (fun i => (EthLib.Base.ByteOrder.ofLE (low16 k)).testBit i.1.val,
     fun j => (EthLib.Base.ByteOrder.ofLE (low16 k)).testBit j.1.val,
     ⟨EthLib.Base.ByteOrder.ofLE (high16 k), ofLE_lt_m128 (high16 k)⟩)
  invFun p :=
    keyOfHalves (EthLib.Base.ByteOrder.toLE 16 (combineBits p.1 p.2.1))
      (EthLib.Base.ByteOrder.toLE 16 p.2.2.val)
  left_inv k := by
    have hlow : combineBits
        (fun i : Kept => (EthLib.Base.ByteOrder.ofLE (low16 k)).testBit i.1.val)
        (fun j : Cleared => (EthLib.Base.ByteOrder.ofLE (low16 k)).testBit j.1.val) =
        EthLib.Base.ByteOrder.ofLE (low16 k) := by
      have hfun : (fun i : Fin 128 =>
          if hi : clampMask.testBit i.val = true then
            (EthLib.Base.ByteOrder.ofLE (low16 k)).testBit i.val
          else (EthLib.Base.ByteOrder.ofLE (low16 k)).testBit i.val) =
          (fun i : Fin 128 => (EthLib.Base.ByteOrder.ofLE (low16 k)).testBit i.val) := by
        funext i
        split <;> rfl
      dsimp only [combineBits]
      rw [hfun]
      exact ofBits_testBit 128 _ (ofLE_lt_m128 (low16 k))
    dsimp only
    rw [hlow, EthLib.Base.ByteOrder.toLE_ofLE, EthLib.Base.ByteOrder.toLE_ofLE,
      keyOfHalves_low16_high16]
  right_inv p := by
    rcases p with ⟨g, h, s⟩
    have hpow : (256 : Nat) ^ 16 = m128 := by norm_num
    have hlow : EthLib.Base.ByteOrder.ofLE
        (low16 (keyOfHalves (EthLib.Base.ByteOrder.toLE 16 (combineBits g h))
          (EthLib.Base.ByteOrder.toLE 16 s.val))) = combineBits g h := by
      rw [low16_keyOfHalves, EthLib.Base.ByteOrder.ofLE_toLE, hpow,
        Nat.mod_eq_of_lt (combineBits_lt g h)]
    apply Prod.ext
    · funext i
      dsimp only
      rw [hlow, testBit_combineBits]
      simp [i.1.isLt, i.2]
    · apply Prod.ext
      · funext j
        dsimp only
        rw [hlow, testBit_combineBits]
        simp [j.1.isLt, j.2]
      · apply Fin.ext
        dsimp only
        rw [high16_keyOfHalves, EthLib.Base.ByteOrder.ofLE_toLE, hpow, Nat.mod_eq_of_lt s.isLt]

private theorem keyFullEquiv_snd_snd (k : Key) :
    (keyFullEquiv k).2.2.val = EthLib.Base.ByteOrder.ofLE (high16 k) := by
  simp only [keyFullEquiv, Equiv.coe_fn_mk]

private def valOfKept (g : Kept → Bool) : Nat :=
  ofBits 128 fun i => if h : clampMask.testBit i.val = true then g ⟨i, h⟩ else false

private theorem testBit_valOfKept (g : Kept → Bool) (j : Nat) :
    (valOfKept g).testBit j =
      if hj : j < 128 then
        if h : clampMask.testBit j = true then g ⟨⟨j, hj⟩, h⟩ else false
      else false := by
  simp [valOfKept, testBit_ofBits]

private theorem valOfKept_injective : Function.Injective valOfKept := by
  intro g₁ g₂ h
  funext i
  have hb := congrArg (fun n => n.testBit i.1.val) h
  simpa [testBit_valOfKept, i.1.isLt, i.2] using hb

private theorem clampR_eq_valOfKept (k : Key) :
    clampR k = valOfKept (keyFullEquiv k).1 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [clampR, Nat.testBit_and, testBit_valOfKept]
  by_cases hj : j < 128
  · simp only [hj, dite_true]
    by_cases hm : clampMask.testBit j = true
    · simp [hm, keyFullEquiv, low16]
    · simp [hm]
  · simp only [hj, dite_false]
    have hlt : clampMask < 2 ^ j :=
      Nat.lt_of_lt_of_le (by norm_num : clampMask < 2 ^ 128)
        (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_lt_two_pow hlt]

private theorem mem_range_clampR_iff (r : Nat) :
    r ∈ Set.range clampR ↔ r ∈ Set.range valOfKept := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨(keyFullEquiv k).1, (clampR_eq_valOfKept k).symm⟩
  · rintro ⟨g, rfl⟩
    refine ⟨keyFullEquiv.symm (g, fun _ => false, ⟨0, by norm_num⟩), ?_⟩
    rw [clampR_eq_valOfKept, keyFullEquiv.apply_symm_apply]

private theorem valOfKept_of_and_eq {r : Nat} (h : r &&& clampMask = r) :
    valOfKept (fun i : Kept => r.testBit i.1.val) = r := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_valOfKept]
  have hbit := congrArg (fun n => n.testBit j) h
  rw [Nat.testBit_and] at hbit
  by_cases hj : j < 128
  · simp only [hj, dite_true]
    by_cases hm : clampMask.testBit j = true
    · simp [hm]
    · have hf : clampMask.testBit j = false := Bool.eq_false_iff.mpr hm
      simp only [hm]
      simpa [hf] using hbit
  · simp only [hj, dite_false]
    have hlt : clampMask < 2 ^ j :=
      Nat.lt_of_lt_of_le (by norm_num : clampMask < 2 ^ 128)
        (Nat.pow_le_pow_right (by decide) (by omega))
    simpa [Nat.testBit_lt_two_pow hlt] using hbit

/-- The clamp of RFC 8439 §2.5 takes exactly `2^106` values. -/
public theorem card_range_clampR :
    -- The clamp clears 22 of the 128 bits of `r`.
    Nat.card (Set.range clampR) = 2 ^ 106 := by
  have heq : (Kept → Bool) ≃ Set.range clampR :=
    Equiv.ofBijective (fun g => ⟨valOfKept g, (mem_range_clampR_iff _).mpr ⟨g, rfl⟩⟩)
      ⟨fun _ _ h => valOfKept_injective (Subtype.mk.inj h),
       fun ⟨r, hr⟩ => by
         obtain ⟨g, rfl⟩ := (mem_range_clampR_iff r).mp hr
         exact ⟨g, rfl⟩⟩
  rw [← Nat.card_congr heq, nat_card_kept_fun]

/-- Each value of the clamp comes from exactly `2^150` keys. -/
public theorem card_clampR_fiber_eq {r : Nat}
    -- The value is a clamped `r`.
    (hr : r ∈ Set.range clampR) :
    -- The 22 cleared bits and the 128 bits of `s` are free.
    Nat.card {k : Key // clampR k = r} = 2 ^ 150 := by
  obtain ⟨g₀, rfl⟩ := (mem_range_clampR_iff r).mp hr
  let e : {k : Key // clampR k = valOfKept g₀} ≃ (Cleared → Bool) × Fin m128 :=
    { toFun := fun ⟨k, _⟩ => ((keyFullEquiv k).2.1, (keyFullEquiv k).2.2)
      invFun := fun p =>
        ⟨keyFullEquiv.symm (g₀, p.1, p.2), by
          rw [clampR_eq_valOfKept, keyFullEquiv.apply_symm_apply]⟩
      left_inv := fun ⟨k, hk⟩ => by
        apply Subtype.ext
        have hg : (keyFullEquiv k).1 = g₀ :=
          valOfKept_injective ((clampR_eq_valOfKept k).symm.trans hk)
        change keyFullEquiv.symm (g₀, (keyFullEquiv k).2.1, (keyFullEquiv k).2.2) = k
        rw [← hg]
        exact keyFullEquiv.symm_apply_apply k
      right_inv := fun ⟨h, s⟩ => by
        dsimp only
        rw [keyFullEquiv.apply_symm_apply] }
  rw [Nat.card_congr e, Nat.card_prod, nat_card_cleared_fun, Nat.card_fin]
  norm_num

private def targetPad (r : Nat) (msg : ByteArray) (t : Tag) : Nat :=
  (EthLib.Base.ByteOrder.ofLE t + m128 - poly1305Accumulator r msg % m128) % m128

private theorem targetPad_lt (r : Nat) (msg : ByteArray) (t : Tag) :
    targetPad r msg t < m128 :=
  Nat.mod_lt _ (by norm_num)

private theorem mod_add_eq_iff_targetPad {a s u M : Nat} (hs : s < M) (hu : u < M) :
    (a + s) % M = u ↔ s = (u + M - a % M) % M := by
  have hM : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) hs
  have ham : a % M < M := Nat.mod_lt a hM
  have hmod : (a + s) % M = (a % M + s) % M := (Nat.mod_add_mod a M s).symm
  rw [hmod]
  constructor
  · intro h
    by_cases hle : a % M ≤ u
    · have h1 : a % M + s < M := by
        by_contra hge
        have : (a % M + s) % M = a % M + s - M := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [Nat.mod_eq_of_lt h1] at h
      have h2 : u + M - a % M = (u - a % M) + M := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have h1 : M ≤ a % M + s := by
        by_contra hlt
        rw [Nat.mod_eq_of_lt (by omega)] at h
        omega
      have h2 : (a % M + s) % M = a % M + s - M := by
        rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
      rw [h2] at h
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  · intro h
    rw [h]
    by_cases hle : a % M ≤ u
    · have hs_val : (u + M - a % M) % M = u - a % M := by
        have h1 : u + M - a % M = (u - a % M) + M := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hs_val, show a % M + (u - a % M) = u by omega, Nat.mod_eq_of_lt hu]
    · have hs_val : (u + M - a % M) % M = u + M - a % M := Nat.mod_eq_of_lt (by omega)
      rw [hs_val, show a % M + (u + M - a % M) = u + M by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hu]

private theorem poly1305_eq_toLE (k : Key) (msg : ByteArray) :
    poly1305 k msg =
      EthLib.Base.ByteOrder.toLE 16
        (poly1305Accumulator (clampR k) msg + (keyFullEquiv k).2.2.val) := by
  rw [poly1305, keyFullEquiv_snd_snd]
  rfl

private theorem poly1305_eq_iff (k : Key) (msg : ByteArray) (t : Tag) :
    poly1305 k msg = t ↔ (keyFullEquiv k).2.2.val = targetPad (clampR k) msg t := by
  have hpow : (256 : Nat) ^ 16 = m128 := by norm_num
  have hmod_iff :
      poly1305 k msg = t ↔
        (poly1305Accumulator (clampR k) msg + (keyFullEquiv k).2.2.val) % m128 =
          EthLib.Base.ByteOrder.ofLE t := by
    constructor
    · intro h
      have h' := congrArg EthLib.Base.ByteOrder.ofLE h
      rw [poly1305_eq_toLE, EthLib.Base.ByteOrder.ofLE_toLE, hpow] at h'
      exact h'
    · intro h
      have h' := congrArg (EthLib.Base.ByteOrder.toLE 16) h
      rw [EthLib.Base.ByteOrder.toLE_ofLE] at h'
      rw [poly1305_eq_toLE, ← EthLib.Base.ByteOrder.toLE_mod, hpow]
      exact h'
  rw [hmod_iff, targetPad]
  exact mod_add_eq_iff_targetPad (keyFullEquiv k).2.2.isLt (ofLE_lt_m128 t)

/-- For a clamped `r`, exactly `2^22` keys that clamp to `r` give a message a chosen tag. -/
public theorem card_poly1305_eq_of_clampR (msg : ByteArray) (t : Tag) {r : Nat}
    -- The value is a clamped `r`.
    (hr : r ∈ Set.range clampR) :
    -- The tag fixes `s`, and the 22 cleared bits stay free.
    Nat.card {k : Key // clampR k = r ∧ poly1305 k msg = t} = 2 ^ 22 := by
  obtain ⟨g₀, rfl⟩ := (mem_range_clampR_iff r).mp hr
  let e : {k : Key // clampR k = valOfKept g₀ ∧ poly1305 k msg = t} ≃ (Cleared → Bool) :=
    { toFun := fun ⟨k, _⟩ => (keyFullEquiv k).2.1
      invFun := fun h =>
        ⟨keyFullEquiv.symm
            (g₀, h, ⟨targetPad (valOfKept g₀) msg t, targetPad_lt _ _ _⟩),
          by
            have hr' : clampR (keyFullEquiv.symm
                (g₀, h, ⟨targetPad (valOfKept g₀) msg t, targetPad_lt _ _ _⟩)) =
                valOfKept g₀ := by
              rw [clampR_eq_valOfKept, keyFullEquiv.apply_symm_apply]
            refine ⟨hr', ?_⟩
            rw [poly1305_eq_iff, keyFullEquiv.apply_symm_apply, hr']⟩
      left_inv := fun ⟨k, hk1, hk2⟩ => by
        apply Subtype.ext
        have hg : (keyFullEquiv k).1 = g₀ :=
          valOfKept_injective ((clampR_eq_valOfKept k).symm.trans hk1)
        have hs : (keyFullEquiv k).2.2 =
            ⟨targetPad (valOfKept g₀) msg t, targetPad_lt _ _ _⟩ := by
          apply Fin.ext
          rw [← hk1]
          exact (poly1305_eq_iff k msg t).mp hk2
        change keyFullEquiv.symm
          (g₀, (keyFullEquiv k).2.1, ⟨targetPad (valOfKept g₀) msg t, targetPad_lt _ _ _⟩) = k
        rw [← hs, ← hg]
        exact keyFullEquiv.symm_apply_apply k
      right_inv := fun h => by
        dsimp only
        rw [keyFullEquiv.apply_symm_apply] }
  rw [Nat.card_congr e, nat_card_cleared_fun]

/-- Every tag of a message comes from exactly `2^128` keys, so a uniform key gives a uniform tag. -/
public theorem card_poly1305_eq (msg : ByteArray) (t : Tag) :
    Nat.card {k : Key // poly1305 k msg = t} = 2 ^ 128 := by
  let e : {k : Key // poly1305 k msg = t} ≃ (Kept → Bool) × (Cleared → Bool) :=
    { toFun := fun ⟨k, _⟩ => ((keyFullEquiv k).1, (keyFullEquiv k).2.1)
      invFun := fun p =>
        ⟨keyFullEquiv.symm
            (p.1, p.2, ⟨targetPad (valOfKept p.1) msg t, targetPad_lt _ _ _⟩),
          by
            rw [poly1305_eq_iff, clampR_eq_valOfKept, keyFullEquiv.apply_symm_apply]⟩
      left_inv := fun ⟨k, hk⟩ => by
        apply Subtype.ext
        have hs : (keyFullEquiv k).2.2 =
            ⟨targetPad (valOfKept (keyFullEquiv k).1) msg t, targetPad_lt _ _ _⟩ := by
          apply Fin.ext
          rw [← clampR_eq_valOfKept k]
          exact (poly1305_eq_iff k msg t).mp hk
        change keyFullEquiv.symm
          ((keyFullEquiv k).1, (keyFullEquiv k).2.1,
            ⟨targetPad (valOfKept (keyFullEquiv k).1) msg t, targetPad_lt _ _ _⟩) = k
        rw [← hs]
        exact keyFullEquiv.symm_apply_apply k
      right_inv := fun ⟨g, h⟩ => by
        dsimp only
        rw [keyFullEquiv.apply_symm_apply] }
  rw [Nat.card_congr e, Nat.card_prod, nat_card_kept_fun, nat_card_cleared_fun]
  norm_num

/-! ### Lifts of a tag difference

Accumulators whose tags differ by `δ` modulo `2^128` differ by `δ + k * 2^128` for one `k`.

That `k` is one of the eight integers from `-4` to `3`, since both are below `2^130 - 5`. -/

private def liftVal (δ : Nat) (k : Int) : Nat :=
  (((δ : Int) + k * (m128 : Int)) % (p130 : Int)).toNat

@[irreducible] private def liftSet (δ : Nat) : Finset Nat :=
  (Finset.Ico (-4 : Int) 4).image (liftVal δ)

private theorem card_liftSet_le (δ : Nat) : (liftSet δ).card ≤ 8 := by
  unfold liftSet
  exact Finset.card_image_le.trans (by simp)

private theorem nat_mod_eq_of_int_dvd {x y M : Nat}
    (h : (M : Int) ∣ (x : Int) - (y : Int)) : x % M = y % M :=
  (Nat.modEq_iff_dvd.mpr h).symm

private theorem int_dvd_of_nat_mod_eq {x y M : Nat} (h : x % M = y % M) :
    (M : Int) ∣ (x : Int) - (y : Int) :=
  Nat.modEq_iff_dvd.mp h.symm

private theorem delta_sub_dvd {u₁ u₂ : Nat} (h1 : u₁ < m128) (h2 : u₂ < m128) :
    let δ := (u₁ + m128 - u₂) % m128
    (m128 : Int) ∣ (δ : Int) - ((u₁ : Int) - (u₂ : Int)) := by
  intro δ
  by_cases hle : u₂ ≤ u₁
  · have hδ : δ = u₁ - u₂ := by
      have : u₁ + m128 - u₂ = (u₁ - u₂) + m128 := by omega
      rw [show δ = (u₁ + m128 - u₂) % m128 from rfl, this, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hδ]
    have : ((u₁ - u₂ : Nat) : Int) - ((u₁ : Int) - (u₂ : Int)) = 0 := by omega
    rw [this]
    exact dvd_zero _
  · have hδ : δ = u₁ + m128 - u₂ := by
      rw [show δ = (u₁ + m128 - u₂) % m128 from rfl, Nat.mod_eq_of_lt (by omega)]
    rw [hδ]
    have : ((u₁ + m128 - u₂ : Nat) : Int) - ((u₁ : Int) - (u₂ : Int)) = (m128 : Int) := by omega
    rw [this]

private theorem mem_liftSet {t₁ t₂ : Tag} {a₁ a₂ : Nat} (ha₁ : a₁ < p130) (ha₂ : a₂ < p130)
    (hcong : (a₁ + EthLib.Base.ByteOrder.ofLE t₂) % m128 =
      (a₂ + EthLib.Base.ByteOrder.ofLE t₁) % m128) :
    (a₁ + p130 - a₂) % p130 ∈
      liftSet ((EthLib.Base.ByteOrder.ofLE t₁ + m128 - EthLib.Base.ByteOrder.ofLE t₂) % m128) := by
  set δ := (EthLib.Base.ByteOrder.ofLE t₁ + m128 - EthLib.Base.ByteOrder.ofLE t₂) % m128
  have hδ : δ < m128 := Nat.mod_lt _ (by norm_num)
  have hδdvd := delta_sub_dvd (ofLE_lt_m128 t₁) (ofLE_lt_m128 t₂)
  have hdvd1 : (m128 : Int) ∣
      ((a₁ + EthLib.Base.ByteOrder.ofLE t₂ : Nat) : Int) -
        ((a₂ + EthLib.Base.ByteOrder.ofLE t₁ : Nat) : Int) :=
    int_dvd_of_nat_mod_eq hcong
  have hdvd2 : (m128 : Int) ∣ (a₁ : Int) - (a₂ : Int) - (δ : Int) := by
    have hrew : (a₁ : Int) - (a₂ : Int) - (δ : Int) =
        (((a₁ + EthLib.Base.ByteOrder.ofLE t₂ : Nat) : Int) -
          ((a₂ + EthLib.Base.ByteOrder.ofLE t₁ : Nat) : Int)) -
        ((δ : Int) - ((EthLib.Base.ByteOrder.ofLE t₁ : Int) -
          (EthLib.Base.ByteOrder.ofLE t₂ : Int))) := by
      push_cast
      ring
    rw [hrew]
    exact dvd_sub hdvd1 hδdvd
  rcases hdvd2 with ⟨k, hk_eq⟩
  have hval : (δ : Int) + k * (m128 : Int) = (a₁ : Int) - (a₂ : Int) := by linarith
  have hk : k ∈ Finset.Ico (-4 : Int) 4 := by
    have hp : (p130 : Int) = 4 * (m128 : Int) - 5 := by norm_num
    have hM : (0 : Int) < (m128 : Int) := by norm_num
    have hδI : (δ : Int) < (m128 : Int) := Int.ofNat_lt.mpr hδ
    have h₁ : (a₁ : Int) < (p130 : Int) := Int.ofNat_lt.mpr ha₁
    have h₂ : (a₂ : Int) < (p130 : Int) := Int.ofNat_lt.mpr ha₂
    have hlo : -4 ≤ k := by nlinarith
    have hhi : k ≤ 3 := by nlinarith
    exact Finset.mem_Ico.mpr ⟨hlo, by omega⟩
  unfold liftSet
  refine Finset.mem_image.mpr ⟨k, hk, ?_⟩
  simp only [liftVal, hval]
  have h1 : ((a₁ : Int) - (a₂ : Int)) % (p130 : Int) =
      (((a₁ + p130 - a₂) % p130 : Nat) : Int) := by
    have h2 : (a₁ : Int) - (a₂ : Int) + (p130 : Int) = ((a₁ + p130 - a₂ : Nat) : Int) := by
      omega
    rw [← Int.add_emod_right, h2]
    norm_cast
  rw [h1, Int.toNat_natCast]

/-! ### The polynomial over `ZMod (2^130 - 5)` and the forgery bound -/

private def chunkCoeff (msg : ByteArray) (i : Nat) : Nat :=
  let chunk := msg.extract (16 * i) (16 * i + 16)
  EthLib.Base.ByteOrder.ofLE (⟨chunk.data, rfl⟩ : Vector UInt8 chunk.size) + 256 ^ chunk.size

private noncomputable def poly1305PolyN (msg : ByteArray) : Nat → Polynomial (ZMod p130)
  | 0 => 0
  | n + 1 => (poly1305PolyN msg n + Polynomial.C (chunkCoeff msg n : ZMod p130)) * Polynomial.X

private noncomputable def poly1305Poly (msg : ByteArray) : Polynomial (ZMod p130) :=
  poly1305PolyN msg ((msg.size + 15) / 16)

private theorem eval_poly1305PolyN (msg : ByteArray) (r : Nat) (n : Nat) :
    (poly1305PolyN msg n).eval (r : ZMod p130) =
      (((List.range n).foldl
        (fun acc i => ((acc + chunkCoeff msg i) * r) % p130) 0 : Nat) : ZMod p130) := by
  induction n with
  | zero => simp [poly1305PolyN]
  | succ n ih =>
    rw [poly1305PolyN, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      ih, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add]

private theorem eval_poly1305Poly (msg : ByteArray) (r : Nat) :
    (poly1305Poly msg).eval (r : ZMod p130) = (poly1305Accumulator r msg : ZMod p130) :=
  eval_poly1305PolyN msg r ((msg.size + 15) / 16)

private theorem coeff_poly1305PolyN (msg : ByteArray) (n j : Nat) :
    (poly1305PolyN msg n).coeff j =
      if 1 ≤ j ∧ j ≤ n then (chunkCoeff msg (n - j) : ZMod p130) else 0 := by
  induction n generalizing j with
  | zero =>
    simp only [poly1305PolyN, Polynomial.coeff_zero, show ¬(1 ≤ j ∧ j ≤ 0) by omega, ↓reduceIte]
  | succ n ih =>
    rw [poly1305PolyN]
    cases j with
    | zero =>
      simp
    | succ j =>
      rw [Polynomial.coeff_mul_X, Polynomial.coeff_add, Polynomial.coeff_C, ih j]
      cases j with
      | zero =>
        simp
      | succ j =>
        by_cases hj : j + 1 ≤ n
        · simp [hj, show j + 2 ≤ n + 1 by omega, show n + 1 - (j + 2) = n - (j + 1) by omega]
        · simp [hj, show ¬(j + 2 ≤ n + 1) by omega]

private theorem coeff_zero_poly1305Poly (msg : ByteArray) :
    (poly1305Poly msg).coeff 0 = 0 := by
  simp [poly1305Poly, coeff_poly1305PolyN]

private theorem natDegree_poly1305Poly_le (msg : ByteArray) :
    (poly1305Poly msg).natDegree ≤ (msg.size + 15) / 16 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [poly1305Poly, coeff_poly1305PolyN]
  simp [show ¬(1 ≤ j ∧ j ≤ (msg.size + 15) / 16) by omega]

private theorem chunk_size_bounds (msg : ByteArray) {i : Nat}
    (hi : i < (msg.size + 15) / 16) :
    1 ≤ (msg.extract (16 * i) (16 * i + 16)).size ∧
    (msg.extract (16 * i) (16 * i + 16)).size ≤ 16 := by
  rw [ByteArray.size_extract]
  omega

private theorem chunkCoeff_bounds (msg : ByteArray) {i : Nat}
    (hi : i < (msg.size + 15) / 16) :
    256 ^ (msg.extract (16 * i) (16 * i + 16)).size ≤ chunkCoeff msg i ∧
    chunkCoeff msg i < 2 * 256 ^ (msg.extract (16 * i) (16 * i + 16)).size ∧
    chunkCoeff msg i < p130 := by
  have hsz := chunk_size_bounds msg hi
  have hlt := EthLib.Base.ByteOrder.ofLE_lt
    (⟨(msg.extract (16 * i) (16 * i + 16)).data, rfl⟩ :
      Vector UInt8 (msg.extract (16 * i) (16 * i + 16)).size)
  have hpow : 256 ^ (msg.extract (16 * i) (16 * i + 16)).size ≤ 256 ^ 16 :=
    Nat.pow_le_pow_right (by decide) hsz.2
  have hmax : 2 * 256 ^ 16 < p130 := by norm_num
  have hdef : chunkCoeff msg i =
      EthLib.Base.ByteOrder.ofLE
        (⟨(msg.extract (16 * i) (16 * i + 16)).data, rfl⟩ :
          Vector UInt8 (msg.extract (16 * i) (16 * i + 16)).size) +
      256 ^ (msg.extract (16 * i) (16 * i + 16)).size := rfl
  rw [hdef]
  omega

private theorem chunkCoeff_ne_zero_zmod (msg : ByteArray) {i : Nat}
    (hi : i < (msg.size + 15) / 16) :
    (chunkCoeff msg i : ZMod p130) ≠ 0 := by
  have hb := chunkCoeff_bounds msg hi
  have hpos : 0 < chunkCoeff msg i :=
    Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hb.1
  intro h0
  have hval := congrArg ZMod.val h0
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hb.2.2] at hval
  omega

private theorem byteArray_eq_of_ofLE_eq {a b : ByteArray} (hsz : a.size = b.size)
    (hof : EthLib.Base.ByteOrder.ofLE (⟨a.data, rfl⟩ : Vector UInt8 a.size) =
      EthLib.Base.ByteOrder.ofLE (⟨b.data, rfl⟩ : Vector UInt8 b.size)) : a = b := by
  rcases a with ⟨da⟩
  rcases b with ⟨db⟩
  simp only [ByteArray.size] at hsz
  have hvec : (⟨da, rfl⟩ : Vector UInt8 da.size) = ⟨db, hsz.symm⟩ := by
    rw [← EthLib.Base.ByteOrder.toLE_ofLE (⟨da, rfl⟩ : Vector UInt8 da.size),
      ← EthLib.Base.ByteOrder.toLE_ofLE (⟨db, hsz.symm⟩ : Vector UInt8 da.size)]
    congr 1
  exact ByteArray.ext (congrArg Vector.toArray hvec)

private theorem chunk_eq_of_chunkCoeff_eq {m₁ m₂ : ByteArray} {i : Nat}
    (h1 : i < (m₁.size + 15) / 16) (h2 : i < (m₂.size + 15) / 16)
    (heq : chunkCoeff m₁ i = chunkCoeff m₂ i) :
    m₁.extract (16 * i) (16 * i + 16) = m₂.extract (16 * i) (16 * i + 16) := by
  have hb₁ := chunkCoeff_bounds m₁ h1
  have hb₂ := chunkCoeff_bounds m₂ h2
  have hsz : (m₁.extract (16 * i) (16 * i + 16)).size =
      (m₂.extract (16 * i) (16 * i + 16)).size := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : 2 * 256 ^ (m₁.extract (16 * i) (16 * i + 16)).size ≤
          256 ^ (m₂.extract (16 * i) (16 * i + 16)).size := by
        calc 2 * 256 ^ (m₁.extract (16 * i) (16 * i + 16)).size
            ≤ 256 * 256 ^ (m₁.extract (16 * i) (16 * i + 16)).size :=
              Nat.mul_le_mul_right _ (by decide)
          _ = 256 ^ ((m₁.extract (16 * i) (16 * i + 16)).size + 1) := by
              rw [Nat.pow_succ, Nat.mul_comm]
          _ ≤ 256 ^ (m₂.extract (16 * i) (16 * i + 16)).size :=
              Nat.pow_le_pow_right (by decide) hlt
      omega
    · have hle : 2 * 256 ^ (m₂.extract (16 * i) (16 * i + 16)).size ≤
          256 ^ (m₁.extract (16 * i) (16 * i + 16)).size := by
        calc 2 * 256 ^ (m₂.extract (16 * i) (16 * i + 16)).size
            ≤ 256 * 256 ^ (m₂.extract (16 * i) (16 * i + 16)).size :=
              Nat.mul_le_mul_right _ (by decide)
          _ = 256 ^ ((m₂.extract (16 * i) (16 * i + 16)).size + 1) := by
              rw [Nat.pow_succ, Nat.mul_comm]
          _ ≤ 256 ^ (m₁.extract (16 * i) (16 * i + 16)).size :=
              Nat.pow_le_pow_right (by decide) hgt
      omega
  have hof :
      EthLib.Base.ByteOrder.ofLE
        (⟨(m₁.extract (16 * i) (16 * i + 16)).data, rfl⟩ :
          Vector UInt8 (m₁.extract (16 * i) (16 * i + 16)).size) =
      EthLib.Base.ByteOrder.ofLE
        (⟨(m₂.extract (16 * i) (16 * i + 16)).data, rfl⟩ :
          Vector UInt8 (m₂.extract (16 * i) (16 * i + 16)).size) := by
    have hpow : 256 ^ (m₁.extract (16 * i) (16 * i + 16)).size =
        256 ^ (m₂.extract (16 * i) (16 * i + 16)).size := congrArg (256 ^ ·) hsz
    dsimp only [chunkCoeff] at heq
    omega
  exact byteArray_eq_of_ofLE_eq hsz hof

private theorem poly1305Poly_injective : Function.Injective poly1305Poly := by
  intro m₁ m₂ hpoly
  set L₁ := (m₁.size + 15) / 16 with hL₁_def
  set L₂ := (m₂.size + 15) / 16 with hL₂_def
  have hL : L₁ = L₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hc := congrArg (fun P => P.coeff L₂) hpoly
      rw [poly1305Poly, poly1305Poly, ← hL₁_def, ← hL₂_def,
        coeff_poly1305PolyN, coeff_poly1305PolyN,
        ite_eq_right (by omega : ¬(1 ≤ L₂ ∧ L₂ ≤ L₁)),
        ite_eq_left (by omega : 1 ≤ L₂ ∧ L₂ ≤ L₂), Nat.sub_self] at hc
      exact chunkCoeff_ne_zero_zmod m₂ (by omega) hc.symm
    · have hc := congrArg (fun P => P.coeff L₁) hpoly
      rw [poly1305Poly, poly1305Poly, ← hL₁_def, ← hL₂_def,
        coeff_poly1305PolyN, coeff_poly1305PolyN,
        ite_eq_left (by omega : 1 ≤ L₁ ∧ L₁ ≤ L₁),
        ite_eq_right (by omega : ¬(1 ≤ L₁ ∧ L₁ ≤ L₂)), Nat.sub_self] at hc
      exact chunkCoeff_ne_zero_zmod m₁ (by omega) hc
  have hchunks : ∀ i < L₁,
      m₁.extract (16 * i) (16 * i + 16) = m₂.extract (16 * i) (16 * i + 16) := by
    intro i hi
    have hi₂ : i < (m₂.size + 15) / 16 := by omega
    have hc := congrArg (fun P => P.coeff (L₁ - i)) hpoly
    rw [poly1305Poly, poly1305Poly, ← hL₁_def, ← hL₂_def,
      coeff_poly1305PolyN, coeff_poly1305PolyN,
      ite_eq_left (by omega : 1 ≤ L₁ - i ∧ L₁ - i ≤ L₁),
      ite_eq_left (by omega : 1 ≤ L₁ - i ∧ L₁ - i ≤ L₂),
      show L₁ - (L₁ - i) = i by omega, show L₂ - (L₁ - i) = i by omega] at hc
    have hval := congrArg ZMod.val hc
    have hb₁ := chunkCoeff_bounds m₁ hi
    have hb₂ := chunkCoeff_bounds m₂ hi₂
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hb₁.2.2,
      Nat.mod_eq_of_lt hb₂.2.2] at hval
    exact chunk_eq_of_chunkCoeff_eq hi hi₂ hval
  have hsz : m₁.size = m₂.size := by
    cases hL0 : L₁ with
    | zero =>
      have h1 : m₁.size = 0 := by omega
      have h2 : m₂.size = 0 := by omega
      omega
    | succ k =>
      have hlast := congrArg ByteArray.size (hchunks k (by omega))
      rw [ByteArray.size_extract, ByteArray.size_extract] at hlast
      omega
  apply EthLib.Base.eq_of_byteAtOrZero hsz
  intro j
  by_cases hj : j < m₁.size
  · have hi : j / 16 < L₁ := by omega
    have hcb := congrArg (fun b => EthLib.Base.byteAtOrZero b (j % 16)) (hchunks (j / 16) hi)
    rw [EthLib.Base.byteAtOrZero_extract, EthLib.Base.byteAtOrZero_extract] at hcb
    have h1 : 16 * (j / 16) + j % 16 < min (16 * (j / 16) + 16) m₁.size := by omega
    have h2 : 16 * (j / 16) + j % 16 < min (16 * (j / 16) + 16) m₂.size := by omega
    have hidx : 16 * (j / 16) + j % 16 = j := by omega
    rw [ite_eq_left h1, ite_eq_left h2, hidx] at hcb
    exact hcb
  · rw [EthLib.Base.byteAtOrZero_of_size_le (by omega),
      EthLib.Base.byteAtOrZero_of_size_le (by omega)]

private noncomputable def diffPoly (m₁ m₂ : ByteArray) (d : Nat) : Polynomial (ZMod p130) :=
  poly1305Poly m₁ - poly1305Poly m₂ - Polynomial.C (d : ZMod p130)

private theorem diffPoly_ne_zero {m₁ m₂ : ByteArray} (hne : m₁ ≠ m₂) (d : Nat) :
    diffPoly m₁ m₂ d ≠ 0 := by
  intro h0
  have hpne : poly1305Poly m₁ ≠ poly1305Poly m₂ := fun h => hne (poly1305Poly_injective h)
  have hsub : poly1305Poly m₁ - poly1305Poly m₂ = Polynomial.C (d : ZMod p130) :=
    sub_eq_zero.mp h0
  apply hpne
  ext j
  have hc := congrArg (fun P => P.coeff j) hsub
  cases j with
  | zero =>
    rw [coeff_zero_poly1305Poly, coeff_zero_poly1305Poly]
  | succ j =>
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_succ] at hc
    exact sub_eq_zero.mp hc

private theorem natDegree_diffPoly_le (m₁ m₂ : ByteArray) (d : Nat) :
    (diffPoly m₁ m₂ d).natDegree ≤ max ((m₁.size + 15) / 16) ((m₂.size + 15) / 16) := by
  unfold diffPoly
  refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
  simp only [Polynomial.natDegree_C, Nat.zero_le, max_eq_left]
  exact le_trans (Polynomial.natDegree_sub_le _ _)
    (max_le_max (natDegree_poly1305Poly_le m₁) (natDegree_poly1305Poly_le m₂))

private noncomputable def diffPolyRootsVal (m₁ m₂ : ByteArray) (d : Nat) : Finset Nat :=
  letI : Fact (Nat.Prime p130) := ⟨prime_p130⟩
  (diffPoly m₁ m₂ d).roots.toFinset.image ZMod.val

private noncomputable def candR (m₁ m₂ : ByteArray) (t₁ t₂ : Tag) : Finset Nat :=
  let δ := (EthLib.Base.ByteOrder.ofLE t₁ + m128 - EthLib.Base.ByteOrder.ofLE t₂) % m128
  (liftSet δ).biUnion (diffPolyRootsVal m₁ m₂)

private theorem card_candR_le (m₁ m₂ : ByteArray) (t₁ t₂ : Tag) :
    (candR m₁ m₂ t₁ t₂).card ≤ 8 * max ((m₁.size + 15) / 16) ((m₂.size + 15) / 16) := by
  set δ := (EthLib.Base.ByteOrder.ofLE t₁ + m128 - EthLib.Base.ByteOrder.ofLE t₂) % m128
  have : Fact (Nat.Prime p130) := ⟨prime_p130⟩
  have hstep : ∀ d ∈ liftSet δ,
      (diffPolyRootsVal m₁ m₂ d).card ≤
        max ((m₁.size + 15) / 16) ((m₂.size + 15) / 16) := by
    intro d _
    unfold diffPolyRootsVal
    calc (((diffPoly m₁ m₂ d).roots.toFinset.image ZMod.val)).card
        ≤ (diffPoly m₁ m₂ d).roots.toFinset.card := Finset.card_image_le
      _ ≤ (diffPoly m₁ m₂ d).roots.card := Multiset.toFinset_card_le _
      _ ≤ (diffPoly m₁ m₂ d).natDegree := Polynomial.card_roots' _
      _ ≤ max ((m₁.size + 15) / 16) ((m₂.size + 15) / 16) := natDegree_diffPoly_le m₁ m₂ d
  unfold candR
  calc ((liftSet δ).biUnion (diffPolyRootsVal m₁ m₂)).card
      ≤ ∑ d ∈ liftSet δ, (diffPolyRootsVal m₁ m₂ d).card := Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ liftSet δ, max ((m₁.size + 15) / 16) ((m₂.size + 15) / 16) :=
        Finset.sum_le_sum hstep
    _ = (liftSet δ).card * max ((m₁.size + 15) / 16) ((m₂.size + 15) / 16) := by
        simp
    _ ≤ 8 * max ((m₁.size + 15) / 16) ((m₂.size + 15) / 16) :=
        Nat.mul_le_mul_right _ (card_liftSet_le δ)

private theorem cong_iff_targetPad_eq {a₁ a₂ u₁ u₂ : Nat}
    (hu₁ : u₁ < m128) (hu₂ : u₂ < m128) :
    (a₁ + u₂) % m128 = (a₂ + u₁) % m128 ↔
      (u₁ + m128 - a₁ % m128) % m128 = (u₂ + m128 - a₂ % m128) % m128 := by
  have hMpos : 0 < m128 := by norm_num
  set s := (u₁ + m128 - a₁ % m128) % m128
  have hs : s < m128 := Nat.mod_lt _ hMpos
  have h1 : (a₁ + s) % m128 = u₁ % m128 :=
    ((mod_add_eq_iff_targetPad hs hu₁).mpr rfl).trans (Nat.mod_eq_of_lt hu₁).symm
  constructor
  · intro hcong
    apply (mod_add_eq_iff_targetPad hs hu₂).mp
    rw [← Nat.mod_eq_of_lt hu₂]
    apply nat_mod_eq_of_int_dvd
    have hd1 := int_dvd_of_nat_mod_eq h1
    have hd2 := int_dvd_of_nat_mod_eq hcong
    have hrew : ((a₂ + s : Nat) : Int) - (u₂ : Int) =
        (((a₁ + s : Nat) : Int) - (u₁ : Int)) -
        (((a₁ + u₂ : Nat) : Int) - ((a₂ + u₁ : Nat) : Int)) := by
      push_cast
      ring
    rw [hrew]
    exact dvd_sub hd1 hd2
  · intro hpad
    have h2 : (a₂ + s) % m128 = u₂ % m128 :=
      ((mod_add_eq_iff_targetPad hs hu₂).mpr hpad).trans (Nat.mod_eq_of_lt hu₂).symm
    apply nat_mod_eq_of_int_dvd
    have hd1 := int_dvd_of_nat_mod_eq h1
    have hd2 := int_dvd_of_nat_mod_eq h2
    have hrew : ((a₁ + u₂ : Nat) : Int) - ((a₂ + u₁ : Nat) : Int) =
        (((a₁ + s : Nat) : Int) - (u₁ : Int)) -
        (((a₂ + s : Nat) : Int) - (u₂ : Int)) := by
      push_cast
      ring
    rw [hrew]
    exact dvd_sub hd1 hd2

private theorem clampR_mem_candR {m₁ m₂ : ByteArray} (hne : m₁ ≠ m₂) {t₁ t₂ : Tag}
    {k : Key} (h1 : poly1305 k m₁ = t₁) (h2 : poly1305 k m₂ = t₂) :
    clampR k ∈ candR m₁ m₂ t₁ t₂ := by
  have : Fact (Nat.Prime p130) := ⟨prime_p130⟩
  set r := clampR k
  set a₁ := poly1305Accumulator r m₁
  set a₂ := poly1305Accumulator r m₂
  have ha₁ : a₁ < p130 := poly1305Accumulator_lt r m₁
  have ha₂ : a₂ < p130 := poly1305Accumulator_lt r m₂
  have hs1 := (poly1305_eq_iff k m₁ t₁).mp h1
  have hs2 := (poly1305_eq_iff k m₂ t₂).mp h2
  have hcong :
      (a₁ + EthLib.Base.ByteOrder.ofLE t₂) % m128 =
        (a₂ + EthLib.Base.ByteOrder.ofLE t₁) % m128 :=
    (cong_iff_targetPad_eq (ofLE_lt_m128 t₁) (ofLE_lt_m128 t₂)).mpr (hs1.symm.trans hs2)
  set d := (a₁ + p130 - a₂) % p130
  have hd_mem : d ∈ liftSet
      ((EthLib.Base.ByteOrder.ofLE t₁ + m128 - EthLib.Base.ByteOrder.ofLE t₂) % m128) :=
    mem_liftSet ha₁ ha₂ hcong
  have hd_zmod : (d : ZMod p130) = (a₁ : ZMod p130) - (a₂ : ZMod p130) := by
    have hsum : (d + a₂) % p130 = a₁ := by
      by_cases hle : a₂ ≤ a₁
      · have hd_eq : d = a₁ - a₂ := by
          have : a₁ + p130 - a₂ = (a₁ - a₂) + p130 := by omega
          rw [show d = (a₁ + p130 - a₂) % p130 from rfl, this, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [hd_eq, show a₁ - a₂ + a₂ = a₁ by omega, Nat.mod_eq_of_lt ha₁]
      · have hd_eq : d = a₁ + p130 - a₂ := by
          rw [show d = (a₁ + p130 - a₂) % p130 from rfl, Nat.mod_eq_of_lt (by omega)]
        rw [hd_eq, show a₁ + p130 - a₂ + a₂ = a₁ + p130 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt ha₁]
    have hcast : ((d + a₂ : Nat) : ZMod p130) = (a₁ : ZMod p130) := by
      rw [← ZMod.natCast_mod, hsum]
    push_cast at hcast
    exact eq_sub_of_add_eq hcast
  have heval : (diffPoly m₁ m₂ d).eval (r : ZMod p130) = 0 := by
    simp only [diffPoly, Polynomial.eval_sub, Polynomial.eval_C,
      eval_poly1305Poly, hd_zmod]
    exact sub_self _
  have hroot : (r : ZMod p130) ∈ (diffPoly m₁ m₂ d).roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (diffPoly_ne_zero hne d)]
    exact heval
  have hrlt : r < p130 := Nat.lt_trans (clampR_lt k) (by norm_num)
  refine Finset.mem_biUnion.mpr ⟨d, hd_mem, Finset.mem_image.mpr ⟨(r : ZMod p130), hroot, ?_⟩⟩
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hrlt]

/-- At most `8 * L * 2^22` keys give two distinct messages of at most `L` blocks two chosen tags.

This is Theorem 3.3 of [Poly1305-AES][poly1305], with `L` the blocks of the longer message.

So at most a fraction `8 * L / 2^106` of the `2^128` keys that give the first tag give both.

[poly1305]: https://cr.yp.to/mac/poly1305-20050329.pdf -/
public theorem card_poly1305_pair_le (t₁ t₂ : Tag) {m₁ m₂ : ByteArray}
    -- The two messages are distinct.
    (hne : m₁ ≠ m₂) :
    -- At most 8 keys per block of the longer message for each `r`, times the 22 cleared bits.
    Nat.card {k : Key // poly1305 k m₁ = t₁ ∧ poly1305 k m₂ = t₂} ≤
      8 * max ((m₁.size + 15) / 16) ((m₂.size + 15) / 16) * 2 ^ 22 := by
  let f : {k : Key // poly1305 k m₁ = t₁ ∧ poly1305 k m₂ = t₂} →
      {r : Nat // r ∈ candR m₁ m₂ t₁ t₂} × (Cleared → Bool) :=
    fun ⟨k, h1, h2⟩ => (⟨clampR k, clampR_mem_candR hne h1 h2⟩, (keyFullEquiv k).2.1)
  have hf : Function.Injective f := by
    rintro ⟨k₁, h11, _⟩ ⟨k₂, h21, _⟩ hfeq
    have hr : clampR k₁ = clampR k₂ := congrArg (fun p => p.1.val) hfeq
    have hcl : (keyFullEquiv k₁).2.1 = (keyFullEquiv k₂).2.1 := congrArg Prod.snd hfeq
    have hkp : (keyFullEquiv k₁).1 = (keyFullEquiv k₂).1 :=
      valOfKept_injective (by rw [← clampR_eq_valOfKept, ← clampR_eq_valOfKept, hr])
    have hs : (keyFullEquiv k₁).2.2 = (keyFullEquiv k₂).2.2 := by
      apply Fin.ext
      rw [(poly1305_eq_iff k₁ m₁ t₁).mp h11, (poly1305_eq_iff k₂ m₁ t₁).mp h21, hr]
    apply Subtype.ext
    apply keyFullEquiv.injective
    exact Prod.ext hkp (Prod.ext hcl hs)
  have hle := Nat.card_le_card_of_injective f hf
  have hcard : Nat.card {r : Nat // r ∈ candR m₁ m₂ t₁ t₂} = (candR m₁ m₂ t₁ t₂).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [Nat.card_prod, hcard, nat_card_cleared_fun] at hle
  exact le_trans hle (Nat.mul_le_mul_right (2 ^ 22) (card_candR_le m₁ m₂ t₁ t₂))

/-! ### Two one-block messages reach the bound -/

private def wM1 : ByteArray :=
  ⟨#[149, 246, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 191, 127]⟩

private def wM2 : ByteArray :=
  ⟨#[149, 246, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 191, 255]⟩

private def wT1 : Tag := EthLib.Base.ByteOrder.toLE 16 0xfd57fffffffffffffffffffffffffff6
private def wT2 : Tag := EthLib.Base.ByteOrder.toLE 16 0

private def wR (j : Fin 8) : Nat := 2 * (2 ^ 121 + 2 ^ 117 + 11 - j.val)

private theorem wR_clamped : ∀ j : Fin 8, wR j &&& clampMask = wR j := by
  decide +kernel

private theorem wR_cong :
    ∀ j : Fin 8,
      (poly1305Accumulator (wR j) wM1 + EthLib.Base.ByteOrder.ofLE wT2) % m128 =
        (poly1305Accumulator (wR j) wM2 + EthLib.Base.ByteOrder.ofLE wT1) % m128 := by
  decide +kernel

private theorem wR_injective : Function.Injective wR := by
  intro i j h
  unfold wR at h
  apply Fin.ext
  omega

/-- Two one-block messages get two chosen tags under exactly `8 * 2^22` keys, the bound. -/
public theorem exists_poly1305_pair_sharp :
    -- Two distinct 16-byte messages and two tags.
    ∃ (m₁ m₂ : ByteArray) (t₁ t₂ : Tag),
      m₁ ≠ m₂ ∧ m₁.size = 16 ∧ m₂.size = 16 ∧
      -- Exactly 8 values of `r`, each with `2^22` keys.
      Nat.card {k : Key // poly1305 k m₁ = t₁ ∧ poly1305 k m₂ = t₂} = 8 * 2 ^ 22 := by
  have : Finite Key := Finite.of_equiv _ keyFullEquiv.symm
  have hne : wM1 ≠ wM2 := by decide
  have hsz1 : wM1.size = 16 := rfl
  have hsz2 : wM2.size = 16 := rfl
  refine ⟨wM1, wM2, wT1, wT2, hne, hsz1, hsz2, Nat.le_antisymm ?_ ?_⟩
  · have hub := card_poly1305_pair_le wT1 wT2 hne
    rwa [hsz1, hsz2] at hub
  · let f : Fin 8 × (Cleared → Bool) → {k : Key // poly1305 k wM1 = wT1 ∧ poly1305 k wM2 = wT2} :=
      fun ⟨j, h⟩ =>
        let g : Kept → Bool := fun i => (wR j).testBit i.1.val
        let k := keyFullEquiv.symm (g, h, ⟨targetPad (wR j) wM1 wT1, targetPad_lt _ _ _⟩)
        ⟨k, by
          have hr : clampR k = wR j := by
            rw [clampR_eq_valOfKept, keyFullEquiv.apply_symm_apply]
            exact valOfKept_of_and_eq (wR_clamped j)
          have h1 : poly1305 k wM1 = wT1 := by
            rw [poly1305_eq_iff, hr, keyFullEquiv.apply_symm_apply]
          have h2 : poly1305 k wM2 = wT2 := by
            rw [poly1305_eq_iff, hr, keyFullEquiv.apply_symm_apply]
            exact (cong_iff_targetPad_eq (ofLE_lt_m128 wT1) (ofLE_lt_m128 wT2)).mp (wR_cong j)
          exact ⟨h1, h2⟩⟩
    have hf : Function.Injective f := by
      rintro ⟨j₁, h₁⟩ ⟨j₂, h₂⟩ heq
      have hk := congrArg Subtype.val heq
      have hr₁ : clampR (f (j₁, h₁)).val = wR j₁ := by
        simp only [f]
        rw [clampR_eq_valOfKept, keyFullEquiv.apply_symm_apply]
        exact valOfKept_of_and_eq (wR_clamped j₁)
      have hr₂ : clampR (f (j₂, h₂)).val = wR j₂ := by
        simp only [f]
        rw [clampR_eq_valOfKept, keyFullEquiv.apply_symm_apply]
        exact valOfKept_of_and_eq (wR_clamped j₂)
      have hj : j₁ = j₂ := wR_injective (by rw [← hr₁, ← hr₂, hk])
      have hh : h₁ = h₂ := by
        have h' := congrArg (fun k => (keyFullEquiv k).2.1) hk
        dsimp only [f] at h'
        rw [keyFullEquiv.apply_symm_apply, keyFullEquiv.apply_symm_apply] at h'
        exact h'
      exact Prod.ext hj hh
    have hle := Nat.card_le_card_of_injective f hf
    rw [Nat.card_prod, Nat.card_fin, nat_card_cleared_fun] at hle
    exact hle

/-! ### The MAC input of the AEAD, and nonce reuse -/

private theorem size_pad16 (b : ByteArray) :
    (pad16 b).size = (16 - b.size % 16) % 16 := by
  simp [pad16]

private theorem size_macData (aad ct : ByteArray) :
    (macData aad ct).size =
      16 * ((aad.size + 15) / 16 + (ct.size + 15) / 16 + 1) := by
  unfold macData
  simp only [ByteArray.size_append, size_pad16, EthLib.Base.size_bytesOfVector]
  omega

private theorem blocks_macData (aad ct : ByteArray) :
    ((macData aad ct).size + 15) / 16 =
      (aad.size + 15) / 16 + (ct.size + 15) / 16 + 1 := by
  rw [size_macData]
  omega

private theorem checkLengths_bounds {a c : Nat} (h : checkLengths a c = .ok ()) :
    a < 2 ^ 64 ∧ c ≤ (2 ^ 32 - 1) * 64 := by
  unfold checkLengths at h
  by_cases ha : a ≥ 2 ^ 64
  · rw [ite_eq_left ha] at h
    cases h
  · rw [ite_eq_right ha] at h
    by_cases hc : c > (2 ^ 32 - 1) * 64
    · rw [ite_eq_left hc] at h
      cases h
    · omega

private theorem checkLengths_of_bounds {a c : Nat} (ha : a < 2 ^ 64)
    (hc : c ≤ (2 ^ 32 - 1) * 64) : checkLengths a c = .ok () := by
  unfold checkLengths
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem byteArray_append_eq_iff {a₁ b₁ a₂ b₂ : ByteArray} (hsz : a₁.size = a₂.size)
    (heq : a₁ ++ b₁ = a₂ ++ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := ByteArray.append_inj_left heq hsz
  rw [ha, ByteArray.append_right_inj] at heq
  exact ⟨ha, heq⟩

/-- Within the limits of RFC 8439 §2.8, the MAC input determines the AAD and the ciphertext. -/
public theorem macData_injective {aad₁ ct₁ aad₂ ct₂ : ByteArray}
    -- The first pair meets the limits of RFC 8439 §2.8.
    (h1 : checkLengths aad₁.size ct₁.size = .ok ())
    -- The second pair meets the limits of RFC 8439 §2.8.
    (h2 : checkLengths aad₂.size ct₂.size = .ok ())
    -- The two MAC inputs are equal.
    (heq : macData aad₁ ct₁ = macData aad₂ ct₂) :
    -- Both the AAD and the ciphertext match.
    aad₁ = aad₂ ∧ ct₁ = ct₂ := by
  obtain ⟨ha1, hc1⟩ := checkLengths_bounds h1
  obtain ⟨ha2, hc2⟩ := checkLengths_bounds h2
  have h256 : (256 : Nat) ^ 8 = 2 ^ 64 := by norm_num
  have htot : (macData aad₁ ct₁).size = (macData aad₂ ct₂).size := congrArg ByteArray.size heq
  unfold macData at heq htot
  have hsz_PA :
      (aad₁ ++ pad16 aad₁ ++ ct₁ ++ pad16 ct₁ ++
        EthLib.Base.bytesOfVector (EthLib.Base.ByteOrder.toLE 8 aad₁.size)).size =
      (aad₂ ++ pad16 aad₂ ++ ct₂ ++ pad16 ct₂ ++
        EthLib.Base.bytesOfVector (EthLib.Base.ByteOrder.toLE 8 aad₂.size)).size := by
    simp only [ByteArray.size_append, EthLib.Base.size_bytesOfVector] at htot ⊢
    omega
  obtain ⟨hPA, hC⟩ := byteArray_append_eq_iff hsz_PA heq
  have hsz_P :
      (aad₁ ++ pad16 aad₁ ++ ct₁ ++ pad16 ct₁).size =
      (aad₂ ++ pad16 aad₂ ++ ct₂ ++ pad16 ct₂).size := by
    simp only [ByteArray.size_append, EthLib.Base.size_bytesOfVector] at hsz_PA ⊢
    omega
  obtain ⟨hP, hA⟩ := byteArray_append_eq_iff hsz_P hPA
  have haad_sz : aad₁.size = aad₂.size :=
    EthLib.Base.ByteOrder.toLE_inj (by omega) (by omega)
      (EthLib.Base.bytesOfVector_injective hA)
  have hct_sz : ct₁.size = ct₂.size :=
    EthLib.Base.ByteOrder.toLE_inj (by omega) (by omega)
      (EthLib.Base.bytesOfVector_injective hC)
  have hpad_aad_sz : (pad16 aad₁).size = (pad16 aad₂).size := by
    rw [size_pad16, size_pad16, haad_sz]
  have hsz_mid :
      (aad₁ ++ pad16 aad₁ ++ ct₁).size = (aad₂ ++ pad16 aad₂ ++ ct₂).size := by
    simp only [ByteArray.size_append, haad_sz, hpad_aad_sz, hct_sz]
  obtain ⟨hmid, _⟩ := byteArray_append_eq_iff hsz_mid hP
  have hsz_aadp : (aad₁ ++ pad16 aad₁).size = (aad₂ ++ pad16 aad₂).size := by
    simp only [ByteArray.size_append, haad_sz, hpad_aad_sz]
  obtain ⟨haadp, hct⟩ := byteArray_append_eq_iff hsz_aadp hmid
  obtain ⟨haad, _⟩ := byteArray_append_eq_iff haad_sz haadp
  exact ⟨haad, hct⟩

/-- Two encryptions under one key and nonce fit at most `8 * L` pairs of a clamped `r` and an `s`.

`L` counts the blocks of the longer MAC input, and the real pair of the one-time key is one of them.

So reuse of a nonce, which RFC 8439 §4 forbids, leaves at most `8 * L` tags to try for a forgery. -/
public theorem exists_nonceReuse_keyRecovery {aad₁ ct₁ aad₂ ct₂ : ByteArray}
    -- The tags of the two transcripts.
    (t₁ t₂ : Tag)
    -- The two transcripts differ in AAD or ciphertext.
    (hne : (aad₁, ct₁) ≠ (aad₂, ct₂)) :
    -- A set of candidates for `r` and `s`, chosen from the two transcripts alone.
    ∃ S : Finset (Nat × Nat),
      -- At most 8 candidates per block of the longer MAC input.
      S.card ≤ 8 * max ((aad₁.size + 15) / 16 + (ct₁.size + 15) / 16 + 1)
        ((aad₂.size + 15) / 16 + (ct₂.size + 15) / 16 + 1) ∧
      -- Whatever key and nonce produced both transcripts,
      ∀ (key : Key) (nonce : Nonce) (p₁ p₂ : ByteArray),
        encrypt key nonce aad₁ p₁ = .ok (ct₁, t₁) →
        encrypt key nonce aad₂ p₂ = .ok (ct₂, t₂) →
        ∃ rs ∈ S,
          -- one candidate is the clamped `r` of the one-time key,
          rs.1 = clampR (poly1305Key key nonce) ∧
          -- with the `s` of the one-time key, bytes 16 to 31,
          rs.2 = EthLib.Base.ByteOrder.ofLE
            (Vector.ofFn fun i : Fin 16 => (poly1305Key key nonce)[16 + i.val]'(by omega)) ∧
          -- and its tag on any further transcript within the limits passes decryption.
          ∀ (aad₃ ct₃ : ByteArray),
            checkLengths aad₃.size ct₃.size = .ok () →
            ∃ p₃ : ByteArray,
              decrypt key nonce aad₃ ct₃
                (EthLib.Base.ByteOrder.toLE 16
                  (poly1305Accumulator rs.1 (macData aad₃ ct₃) + rs.2)) = .ok p₃ := by
  set M₁ := macData aad₁ ct₁
  set M₂ := macData aad₂ ct₂
  have hbl₁ : (M₁.size + 15) / 16 = (aad₁.size + 15) / 16 + (ct₁.size + 15) / 16 + 1 :=
    blocks_macData aad₁ ct₁
  have hbl₂ : (M₂.size + 15) / 16 = (aad₂.size + 15) / 16 + (ct₂.size + 15) / 16 + 1 :=
    blocks_macData aad₂ ct₂
  let S : Finset (Nat × Nat) :=
    (candR M₁ M₂ t₁ t₂).image fun r => (r, targetPad r M₁ t₁)
  refine ⟨S, ?_, ?_⟩
  · refine le_trans Finset.card_image_le ?_
    simpa only [hbl₁, hbl₂] using card_candR_le M₁ M₂ t₁ t₂
  · intro key nonce p₁ p₂ henc₁ henc₂
    obtain ⟨ha₁, hp₁, hc₁, _, ht₁⟩ := (encrypt_eq_ok_iff key nonce aad₁ p₁ ct₁ t₁).mp henc₁
    obtain ⟨ha₂, hp₂, hc₂, _, ht₂⟩ := (encrypt_eq_ok_iff key nonce aad₂ p₂ ct₂ t₂).mp henc₂
    have hMne : M₁ ≠ M₂ := fun h => by
      obtain ⟨ha, hc⟩ := macData_injective (checkLengths_of_bounds ha₁ (hc₁ ▸ hp₁))
        (checkLengths_of_bounds ha₂ (hc₂ ▸ hp₂)) h
      exact hne (Prod.ext ha hc)
    have htag₁ : poly1305 (poly1305Key key nonce) M₁ = t₁ := ht₁.symm
    have htag₂ : poly1305 (poly1305Key key nonce) M₂ = t₂ := ht₂.symm
    set otk := poly1305Key key nonce
    set r := clampR otk
    set s := EthLib.Base.ByteOrder.ofLE
      (Vector.ofFn fun i : Fin 16 => otk[16 + i.val]'(by omega))
    have hs_eq : s = (keyFullEquiv otk).2.2.val := by
      rw [keyFullEquiv_snd_snd]
      rfl
    have hs_pad : s = targetPad r M₁ t₁ := by
      rw [hs_eq]
      exact (poly1305_eq_iff otk M₁ t₁).mp htag₁
    have hr_mem : r ∈ candR M₁ M₂ t₁ t₂ := clampR_mem_candR hMne htag₁ htag₂
    have hrs_mem : (r, s) ∈ S := by
      rw [hs_pad]
      exact Finset.mem_image_of_mem (fun x => (x, targetPad x M₁ t₁)) hr_mem
    refine ⟨(r, s), hrs_mem, rfl, ?_, ?_⟩
    · dsimp only [s, otk]
    intro aad₃ ct₃ hlen₃
    obtain ⟨_, hct₃⟩ := checkLengths_bounds hlen₃
    have htag₃ :
        EthLib.Base.ByteOrder.toLE 16 (poly1305Accumulator r (macData aad₃ ct₃) + s) =
          poly1305 otk (macData aad₃ ct₃) := by
      rw [poly1305_eq_toLE, ← hs_eq]
    refine ⟨EthLib.Base.xorByteArray ct₃
        (keyStream key 1 nonce (ct₃.size.ceilDiv 64)), ?_⟩
    unfold decrypt
    rw [hlen₃]
    simp only [bind, Except.bind, htag₃]
    rw [ite_eq_left rfl]
    unfold crypt
    have hcnt : ¬((1 : UInt32).toNat + ct₃.size.ceilDiv 64 > 2 ^ 32) := by
      simp only [UInt32.toNat_one, Nat.ceilDiv]
      omega
    rw [ite_eq_right hcnt]

end EthLib.Cryptography.ChaCha20Poly1305
