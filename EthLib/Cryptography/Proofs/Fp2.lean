module

public import EthLib.Cryptography.Fp2
public import EthLib.Cryptography.Proofs.BaseField
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Proofs: the quadratic extension is a field

The extension `F[i] / (i^2 + 1)` is a field when `F` is one and `-1` is not a square in `F`.

The base field is read through an injective map into a Mathlib field that respects its operations.

Each ring law is then a polynomial identity on the two coordinates, checked in that field.

The norm `c0^2 + c1^2` of `c0 + c1 i` is zero only at zero, so every nonzero element is invertible.

In the integers mod a prime `p = 3 mod 4`, `-1` is not a square, by Euler's criterion.
-/

@[expose] public section

namespace EthLib.Cryptography

namespace Fp2

/-- In the integers mod a prime `p = 3 mod 4`, `-1` is not a square. -/
theorem zmod_mul_self_ne_neg_one {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) (y : ZMod p) :
    y * y ≠ -1 := by
  intro h
  have hp2 : p ≠ 2 := by omega
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  -- Fermat gives `y^(p - 1) = 1`, and `p - 1 = 2 k` with `k` odd.
  have hf := ZMod.pow_card_sub_one_eq_one hy
  rw [show p - 1 = 2 * (2 * (p / 4) + 1) by omega, pow_mul, sq, h, pow_succ, pow_mul, neg_one_sq,
    one_pow, one_mul] at hf
  -- So `-1 = 1`, and `p` divides `2`, which only `2` among the primes does.
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by
    push_cast
    linear_combination -hf
  rw [ZMod.natCast_eq_zero_iff] at h2
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h2)

/-- The derived boolean equality compares both coordinates, so it is equality. -/
instance {F : Type} [BEq F] [LawfulBEq F] : LawfulBEq (Fp2 F) where
  eq_of_beq {a b} h := by
    cases a; cases b
    change (_ && _) = true at h
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
    rw [h.1, h.2]
  rfl {a} := by
    cases a
    change (_ && _) = true
    simp

variable {F K : Type} [FieldOps F] [Field K]

/-! ## Components -/

omit [FieldOps F] in
@[ext]
protected theorem ext {a b : Fp2 F} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) : a = b := by
  cases a; cases b; simp_all

/-! The field operations of the extension are its own operations. -/

@[simp] theorem fieldOps_zero : (FieldOps.zero : Fp2 F) = 0 := rfl
@[simp] theorem fieldOps_one : (FieldOps.one : Fp2 F) = 1 := rfl
@[simp] theorem fieldOps_beq (a b : Fp2 F) : FieldOps.beq a b = a.beq b := rfl
@[simp] theorem fieldOps_isZero (a : Fp2 F) : FieldOps.isZero a = a.isZero := rfl
@[simp] theorem fieldOps_inverse (a : Fp2 F) : FieldOps.inverse a = a.inverse := rfl
@[simp] theorem fieldOps_square (a : Fp2 F) : FieldOps.square a = a.square := rfl

@[simp] theorem zero_c0 : (0 : Fp2 F).c0 = FieldOps.zero := rfl
@[simp] theorem zero_c1 : (0 : Fp2 F).c1 = FieldOps.zero := rfl
@[simp] theorem one_c0 : (1 : Fp2 F).c0 = FieldOps.one := rfl
@[simp] theorem one_c1 : (1 : Fp2 F).c1 = FieldOps.zero := rfl
@[simp] theorem add_c0 (a b : Fp2 F) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] theorem add_c1 (a b : Fp2 F) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] theorem sub_c0 (a b : Fp2 F) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] theorem sub_c1 (a b : Fp2 F) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] theorem neg_c0 (a : Fp2 F) : (-a).c0 = -a.c0 := rfl
@[simp] theorem neg_c1 (a : Fp2 F) : (-a).c1 = -a.c1 := rfl
@[simp] theorem mul_c0 (a b : Fp2 F) : (a * b).c0 = a.c0 * b.c0 - a.c1 * b.c1 := rfl
-- Not a simp lemma: the cross form, proved below through an embedding into a field, is simpler.
theorem mul_c1 (a b : Fp2 F) :
    (a * b).c1 = (a.c0 + a.c1) * (b.c0 + b.c1) - a.c0 * b.c0 - a.c1 * b.c1 := rfl
@[simp] theorem square_c0 (a : Fp2 F) : a.square.c0 = (a.c0 + a.c1) * (a.c0 - a.c1) := rfl
@[simp] theorem square_c1 (a : Fp2 F) : a.square.c1 = a.c0 * a.c1 + a.c0 * a.c1 := rfl
@[simp] theorem mulFp_c0 (a : Fp2 F) (x : F) : (a.mulFp x).c0 = a.c0 * x := rfl
@[simp] theorem mulFp_c1 (a : Fp2 F) (x : F) : (a.mulFp x).c1 = a.c1 * x := rfl

theorem inverse_c0 (a : Fp2 F) :
    a.inverse.c0 = a.c0 * FieldOps.inverse (a.c0 * a.c0 + a.c1 * a.c1) := rfl

theorem inverse_c1 (a : Fp2 F) :
    a.inverse.c1 = -(a.c1 * FieldOps.inverse (a.c0 * a.c0 + a.c1 * a.c1)) := rfl

/-! ## The norm -/

/-- The norm `c0^2 + c1^2` is zero only at zero, when `-1` is not a square. -/
theorem norm_eq_zero (hsq : ∀ y : K, y * y ≠ -1) {c0 c1 : K} (h : c0 * c0 + c1 * c1 = 0) :
    c0 = 0 ∧ c1 = 0 := by
  by_cases hc1 : c1 = 0
  · subst hc1
    exact ⟨mul_self_eq_zero.mp (by simpa using h), rfl⟩
  · -- Division by `c1^2` gives `(c0 / c1)^2 = -1`, which has no solution.
    refine absurd ?_ (hsq (c0 * c1⁻¹))
    have hinv : c1 * c1⁻¹ = 1 := mul_inv_cancel₀ hc1
    linear_combination (c1⁻¹ * c1⁻¹) * h - (c1 * c1⁻¹ + 1) * hinv

/-! ## The laws

Each law holds after the map into the field of Mathlib, coordinate by coordinate. -/

section Laws

variable (e : FieldOps.Embedding F K)
include e

/-- Pushes the map through each operation of the base field. -/
local macro "push_map" : tactic =>
  `(tactic| simp only [zero_c0, zero_c1, one_c0, one_c1, add_c0, add_c1, sub_c0, sub_c1, neg_c0,
    neg_c1, mul_c0, mul_c1, e.map_add, e.map_sub, e.map_mul, e.map_neg, e.map_zero, e.map_one])

protected theorem add_comm (a b : Fp2 F) : a + b = b + a := by
  apply Fp2.ext <;> apply e.injective <;> push_map <;> ring

protected theorem add_assoc (a b c : Fp2 F) : a + b + c = a + (b + c) := by
  apply Fp2.ext <;> apply e.injective <;> push_map <;> ring

protected theorem zero_add (a : Fp2 F) : 0 + a = a := by
  apply Fp2.ext <;> apply e.injective <;> push_map <;> ring

protected theorem add_zero (a : Fp2 F) : a + 0 = a := by
  apply Fp2.ext <;> apply e.injective <;> push_map <;> ring

protected theorem neg_add_cancel (a : Fp2 F) : -a + a = 0 := by
  apply Fp2.ext <;> apply e.injective <;> push_map <;> ring

protected theorem sub_eq_add_neg (a b : Fp2 F) : a - b = a + -b := by
  apply Fp2.ext <;> apply e.injective <;> push_map <;> ring

protected theorem mul_comm (a b : Fp2 F) : a * b = b * a := by
  apply Fp2.ext <;> apply e.injective <;> push_map <;> ring

protected theorem mul_assoc (a b c : Fp2 F) : a * b * c = a * (b * c) := by
  apply Fp2.ext <;> apply e.injective <;> push_map <;> ring

protected theorem one_mul (a : Fp2 F) : 1 * a = a := by
  apply Fp2.ext <;> apply e.injective <;> push_map <;> ring

protected theorem mul_one (a : Fp2 F) : a * 1 = a := by
  apply Fp2.ext <;> apply e.injective <;> push_map <;> ring

protected theorem zero_mul (a : Fp2 F) : 0 * a = 0 := by
  apply Fp2.ext <;> apply e.injective <;> push_map <;> ring

protected theorem mul_zero (a : Fp2 F) : a * 0 = 0 := by
  apply Fp2.ext <;> apply e.injective <;> push_map <;> ring

protected theorem left_distrib (a b c : Fp2 F) : a * (b + c) = a * b + a * c := by
  apply Fp2.ext <;> apply e.injective <;> push_map <;> ring

protected theorem right_distrib (a b c : Fp2 F) : (a + b) * c = a * c + b * c := by
  apply Fp2.ext <;> apply e.injective <;> push_map <;> ring

/-- The coefficient of `i` in a product is `a0 b1 + a1 b0`, through an embedding into a field. -/
theorem mul_c1_eq (a b : Fp2 F) : (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 := by
  apply e.injective
  push_map
  ring

/-- The square is the product of the element by itself. -/
theorem square_eq (a : Fp2 F) : a.square = a * a := by
  apply Fp2.ext <;> apply e.injective <;> simp only [square_c0, square_c1] <;> push_map <;> ring

/-- The product by an element of the base field is the product by its image in the extension. -/
theorem mulFp_eq (a : Fp2 F) (x : F) : a.mulFp x = a * ofFp x := by
  apply Fp2.ext <;> apply e.injective <;> simp only [mulFp_c0, mulFp_c1, ofFp] <;> push_map <;>
    ring

protected theorem zero_ne_one : (0 : Fp2 F) ≠ 1 := fun h => by
  have h0 := congrArg (fun a : Fp2 F => e.toFun a.c0) h
  simp only [zero_c0, one_c0, e.map_zero, e.map_one] at h0
  exact zero_ne_one h0

/-- Every nonzero element times its inverse is one, when `-1` is not a square. -/
theorem mul_inverse_cancel (hsq : ∀ y : K, y * y ≠ -1) {a : Fp2 F} (h : a ≠ 0) :
    a * a.inverse = 1 := by
  have hn : e.toFun (a.c0 * a.c0 + a.c1 * a.c1) ≠ 0 := fun hn => by
    rw [e.map_add, e.map_mul, e.map_mul] at hn
    obtain ⟨h0, h1⟩ := norm_eq_zero hsq hn
    exact h (Fp2.ext (e.injective (h0.trans e.map_zero.symm))
      (e.injective (h1.trans e.map_zero.symm)))
  -- With `w = 1 / N(a)`, the product is `(c0^2 + c1^2) w + (c1 c0 - c0 c1) w i`.
  have hw := mul_inv_cancel₀ hn
  rw [← e.map_inverse, e.map_add, e.map_mul, e.map_mul] at hw
  apply Fp2.ext <;> apply e.injective <;>
    simp only [mul_c0, mul_c1, one_c0, one_c1, inverse_c0, inverse_c1] <;>
    generalize FieldOps.inverse (a.c0 * a.c0 + a.c1 * a.c1) = w at hw ⊢ <;> push_map
  · linear_combination hw
  · ring

/-- The inverse of zero is zero. -/
theorem inverse_zero : (0 : Fp2 F).inverse = 0 := by
  apply Fp2.ext <;> apply e.injective <;> simp only [inverse_c0, inverse_c1] <;> push_map <;>
    ring

/-- The boolean equality of the extension compares both coordinates, so it is equality. -/
theorem beq_iff {a b : Fp2 F} : a.beq b = true ↔ a = b := by
  rw [beq, Bool.and_eq_true, e.beq_iff, e.beq_iff, e.injective.eq_iff, e.injective.eq_iff]
  exact ⟨fun ⟨h0, h1⟩ => Fp2.ext h0 h1, fun h => ⟨congrArg c0 h, congrArg c1 h⟩⟩

/-- The zero test of the extension holds exactly at zero. -/
theorem isZero_iff {a : Fp2 F} : a.isZero = true ↔ a = 0 := by
  rw [isZero, Bool.and_eq_true, e.isZero_iff, e.isZero_iff, ← e.map_zero, e.injective.eq_iff,
    e.injective.eq_iff]
  exact ⟨fun ⟨h0, h1⟩ => Fp2.ext h0 h1, fun h => ⟨congrArg c0 h, congrArg c1 h⟩⟩

end Laws

/-! ## Powers -/

/-- Square and multiply is the power of any monoid on the extension with its one and product. -/
theorem powNat_eq_npow (M : Monoid (Fp2 F)) (hone : M.one = one) (hmul : ∀ a b, M.mul a b = a * b)
    (a : Fp2 F) (n : ℕ) : powNat a n = M.npow n a := by
  let _ := M
  induction n using Nat.strongRecOn generalizing a with
  | _ n ih =>
    rw [powNat]
    split
    · rename_i h
      subst h
      exact hone.symm.trans (M.npow_zero a).symm
    · rename_i h
      rw [ih (n / 2) (by omega)]
      -- `a^n = a^(n mod 2) * (a^2)^(n / 2)`.
      have hsq : M.npow (n / 2) (a * a) = a ^ (2 * (n / 2)) := by
        rw [pow_mul, pow_two, ← hmul]
        rfl
      by_cases h2 : n % 2 = 1
      · rw [ite_eq_left h2, hsq, ← hmul]
        exact (pow_succ' a _).symm.trans (congrArg (a ^ ·) (by omega))
      · rw [ite_eq_right h2, hsq]
        exact congrArg (a ^ ·) (by omega)

section Sqrt

variable {F : Type} [BaseField F]

/-- The cases in which the square root in `Fp2` succeeds, over any base field. -/
theorem sqrt_eq_some_cases
    -- The square root of `a` succeeds with `c`.
    {a c : Fp2 F} (h : Fp2.sqrt a = some c) :
    -- Either the imaginary part `a1` is zero.
    (BaseField.isZero a.c1 = true ∧
      -- Then `r` is the real part `a0` times the candidate inverse root of `a0`.
      let r := a.c0 * BaseField.invSqrtCandidate a.c0
      -- If `r * r` equals `a0`, the output is `r`, with a zero imaginary part.
      (BaseField.beq (r * r) a.c0 = true ∧ c = { c0 := r, c1 := BaseField.zero }) ∨
        -- Otherwise the output is `r i`, with a zero real part.
        (BaseField.beq (r * r) a.c0 = false ∧ c = { c0 := BaseField.zero, c1 := r })) ∨
    -- Or the imaginary part `a1` is not zero.
    (BaseField.isZero a.c1 = false ∧ ∃ s,
      -- Then the base-field square root of the norm `a0^2 + a1^2` returns `s`.
      BaseField.sqrt (a.c0 * a.c0 + a.c1 * a.c1) = some s ∧
      -- The value `u` is `(a0 + s) / 2`.
      let u := (a.c0 + s) * BaseField.inverse (BaseField.ofNat 2 : F)
      -- The value `t` is the candidate inverse root of `u`.
      let t := BaseField.invSqrtCandidate u
      -- The value `r` is `u t`.
      let r := u * t
      -- The value `d` is `a1 r t^2 / 2`.
      let d := a.c1 * (r * (t * t) * BaseField.inverse (BaseField.ofNat 2 : F))
      -- If `r * r` equals `u`, the output is `r + d i`.
      (BaseField.beq (r * r) u = true ∧ c = { c0 := r, c1 := d }) ∨
        -- Otherwise the output is `d + r i`.
        (BaseField.beq (r * r) u = false ∧ c = { c0 := d, c1 := r })) := by
  -- The statement is generic, so the kernel checks the case analysis on variables only.
  by_cases hz : BaseField.isZero a.c1 = true
  · refine Or.inl ⟨hz, ?_⟩
    simp only [Fp2.sqrt, Fp2.sqrtOfNormRoot, hz, ↓reduceIte, Option.some.injEq] at h
    subst h
    split <;> rename_i hc
    · exact Or.inl ⟨hc, rfl⟩
    · exact Or.inr ⟨Bool.eq_false_iff.mpr hc, rfl⟩
  · refine Or.inr ⟨Bool.eq_false_iff.mpr hz, ?_⟩
    simp only [Fp2.sqrt, hz, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
    obtain ⟨s, hs, rfl⟩ := h
    refine ⟨s, hs, ?_⟩
    simp only [Fp2.sqrtOfNormRoot, hz, Bool.false_eq_true, ↓reduceIte]
    split <;> rename_i hc
    · exact Or.inl ⟨hc, rfl⟩
    · exact Or.inr ⟨Bool.eq_false_iff.mpr hc, rfl⟩

/-- The square root in `Fp2` succeeds when the norm has a root, over any base field. -/
theorem sqrt_isSome_of_norm {a : Fp2 F}
    (hn : ∃ s, BaseField.sqrt (a.c0 * a.c0 + a.c1 * a.c1) = some s) :
    ∃ c, Fp2.sqrt a = some c := by
  obtain ⟨s, hs⟩ := hn
  unfold Fp2.sqrt
  split
  · exact ⟨_, rfl⟩
  · rw [hs]
    exact ⟨_, rfl⟩

end Sqrt

end Fp2

end EthLib.Cryptography
