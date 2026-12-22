module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# The 3-isogeny of BLS12-381 G2 as RFC 9380 writes it

The model follows [RFC 9380 Appendix E.3][iso], with the 13 constants as the RFC prints them.

It imports nothing from the implementation, and it takes a point of `E'` as an affine pair.

In a field of the characteristic `p` of [§8.8.2][suite] with `I^2 = -1`, it sends `E'` to `E`.

Where a denominator is `0`, [§6.6.3][ab] asks for the identity point instead.

Another module proves that the map is then a group homomorphism; no theorem states its degree.

[iso]: https://www.rfc-editor.org/rfc/rfc9380#appendix-E.3
[suite]: https://www.rfc-editor.org/rfc/rfc9380#section-8.8.2
[ab]: https://www.rfc-editor.org/rfc/rfc9380#section-6.6.3
-/

@[expose] public section

namespace EthLib.Cryptography.Models.Rfc9380Iso

/-- The characteristic `p` of the base field of BLS12-381, RFC 9380 §8.8.2. -/
def p : ℕ :=
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab

variable {F : Type*} [Field F]

/-! ## The model -/

/-- `c0 + c1 * I`, an element in the basis `(1, I)` of RFC 9380 §8.8.2. -/
def element (I : F) (c0 c1 : ℕ) : F :=
  c0 + c1 * I

/-- `k_(1,0)` of RFC 9380 Appendix E.3. -/
def k10 (I : F) : F := element I
  0x5c759507e8e333ebb5b7a9a47d7ed8532c52d39fd3a042a88b58423c50ae15d5c2638e343d9c71c6238aaaaaaaa97d6
  0x5c759507e8e333ebb5b7a9a47d7ed8532c52d39fd3a042a88b58423c50ae15d5c2638e343d9c71c6238aaaaaaaa97d6

/-- `k_(1,1)` of RFC 9380 Appendix E.3, a multiple of `I`. -/
def k11 (I : F) : F := element I
  0x0
  0x11560bf17baa99bc32126fced787c88f984f87adf7ae0c7f9a208c6b4f20a4181472aaa9cb8d555526a9ffffffffc71a

/-- `k_(1,2)` of RFC 9380 Appendix E.3. -/
def k12 (I : F) : F := element I
  0x11560bf17baa99bc32126fced787c88f984f87adf7ae0c7f9a208c6b4f20a4181472aaa9cb8d555526a9ffffffffc71e
  0x8ab05f8bdd54cde190937e76bc3e447cc27c3d6fbd7063fcd104635a790520c0a395554e5c6aaaa9354ffffffffe38d

/-- `k_(1,3)` of RFC 9380 Appendix E.3, with no part in `I`. -/
def k13 (I : F) : F := element I
  0x171d6541fa38ccfaed6dea691f5fb614cb14b4e7f4e810aa22d6108f142b85757098e38d0f671c7188e2aaaaaaaa5ed1
  0x0

/-- `k_(2,0)` of RFC 9380 Appendix E.3, a multiple of `I`. -/
def k20 (I : F) : F := element I
  0x0
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaa63

/-- `k_(2,1)` of RFC 9380 Appendix E.3. -/
def k21 (I : F) : F := element I
  0xc
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaa9f

/-- `k_(3,0)` of RFC 9380 Appendix E.3. -/
def k30 (I : F) : F := element I
  0x1530477c7ab4113b59a4c18b076d11930f7da5d4a07f649bf54439d87d27e500fc8c25ebf8c92f6812cfc71c71c6d706
  0x1530477c7ab4113b59a4c18b076d11930f7da5d4a07f649bf54439d87d27e500fc8c25ebf8c92f6812cfc71c71c6d706

/-- `k_(3,1)` of RFC 9380 Appendix E.3, a multiple of `I`. -/
def k31 (I : F) : F := element I
  0x0
  0x5c759507e8e333ebb5b7a9a47d7ed8532c52d39fd3a042a88b58423c50ae15d5c2638e343d9c71c6238aaaaaaaa97be

/-- `k_(3,2)` of RFC 9380 Appendix E.3. -/
def k32 (I : F) : F := element I
  0x11560bf17baa99bc32126fced787c88f984f87adf7ae0c7f9a208c6b4f20a4181472aaa9cb8d555526a9ffffffffc71c
  0x8ab05f8bdd54cde190937e76bc3e447cc27c3d6fbd7063fcd104635a790520c0a395554e5c6aaaa9354ffffffffe38f

/-- `k_(3,3)` of RFC 9380 Appendix E.3, with no part in `I`. -/
def k33 (I : F) : F := element I
  0x124c9ad43b6cf79bfbf7043de3811ad0761b0f37a1e26286b0e977c69aa274524e79097a56dc4bd9e1b371c71c718b10
  0x0

/-- `k_(4,0)` of RFC 9380 Appendix E.3. -/
def k40 (I : F) : F := element I
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffa8fb
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffa8fb

/-- `k_(4,1)` of RFC 9380 Appendix E.3, a multiple of `I`. -/
def k41 (I : F) : F := element I
  0x0
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffa9d3

/-- `k_(4,2)` of RFC 9380 Appendix E.3. -/
def k42 (I : F) : F := element I
  0x12
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaa99

/-- `x_num = k_(1,3) * x'^3 + k_(1,2) * x'^2 + k_(1,1) * x' + k_(1,0)`, Appendix E.3. -/
def xNum (I x : F) : F :=
  k13 I * x ^ 3 + k12 I * x ^ 2 + k11 I * x + k10 I

/-- `x_den = x'^2 + k_(2,1) * x' + k_(2,0)`, Appendix E.3. -/
def xDen (I x : F) : F :=
  x ^ 2 + k21 I * x + k20 I

/-- `y_num = k_(3,3) * x'^3 + k_(3,2) * x'^2 + k_(3,1) * x' + k_(3,0)`, Appendix E.3. -/
def yNum (I x : F) : F :=
  k33 I * x ^ 3 + k32 I * x ^ 2 + k31 I * x + k30 I

/-- `y_den = x'^3 + k_(4,2) * x'^2 + k_(4,1) * x' + k_(4,0)`, Appendix E.3. -/
def yDen (I x : F) : F :=
  x ^ 3 + k42 I * x ^ 2 + k41 I * x + k40 I

/-- The isogeny map `iso_map` of RFC 9380 Appendix E.3, from `(x', y')` to `(x, y)`.

`x = x_num / x_den` and `y = y' * y_num / y_den`.

Where a denominator is `0`, §6.6.3 asks for the identity point of `E`: the map returns no point. -/
def isoMap [DecidableEq F] (I : F) (point : F × F) : Option (F × F) :=
  if xDen I point.1 = 0 ∨ yDen I point.1 = 0 then none
  else some (xNum I point.1 / xDen I point.1, point.2 * yNum I point.1 / yDen I point.1)

/-! ## The constants in characteristic `p`

Each constant is a small element of the field divided by 1, 9 or 27.
-/

variable [CharP F p] {I : F}

/-- `k` times an element is `a + b * I` when `k` times its parts is `a` and `b` modulo `p`. -/
private theorem element_eq (I : F) {c0 c1 k : ℕ} {a b : ℤ}
    (h0 : (k * c0 : ℤ) ≡ a [ZMOD p]) (h1 : (k * c1 : ℤ) ≡ b [ZMOD p]) :
    (k : F) * element I c0 c1 = a + b * I := by
  have e0 := (CharP.intCast_eq_intCast F p).mpr h0
  have e1 := (CharP.intCast_eq_intCast F p).mpr h1
  push_cast at e0 e1
  rw [element]
  linear_combination e0 + I * e1

private theorem nine_mul_k10 : 9 * k10 I = 304 + 304 * I := by
  have h : ((9 : ℕ) : F) * k10 I = ((304 : ℤ) : F) + ((304 : ℤ) : F) * I :=
    element_eq I (by decide) (by decide)
  simpa [sub_eq_add_neg] using h

private theorem nine_mul_k11 : 9 * k11 I = -24 * I := by
  have h : ((9 : ℕ) : F) * k11 I = ((0 : ℤ) : F) + ((-24 : ℤ) : F) * I :=
    element_eq I (by decide) (by decide)
  simpa [sub_eq_add_neg] using h

private theorem nine_mul_k12 : 9 * k12 I = 12 - 12 * I := by
  have h : ((9 : ℕ) : F) * k12 I = ((12 : ℤ) : F) + ((-12 : ℤ) : F) * I :=
    element_eq I (by decide) (by decide)
  simpa [sub_eq_add_neg] using h

private theorem nine_mul_k13 : 9 * k13 I = 1 := by
  have h : ((9 : ℕ) : F) * k13 I = ((1 : ℤ) : F) + ((0 : ℤ) : F) * I :=
    element_eq I (by decide) (by decide)
  simpa [sub_eq_add_neg] using h

private theorem k20_eq : k20 I = -72 * I := by
  have h : ((1 : ℕ) : F) * k20 I = ((0 : ℤ) : F) + ((-72 : ℤ) : F) * I :=
    element_eq I (by decide) (by decide)
  simpa [sub_eq_add_neg] using h

private theorem k21_eq : k21 I = 12 - 12 * I := by
  have h : ((1 : ℕ) : F) * k21 I = ((12 : ℤ) : F) + ((-12 : ℤ) : F) * I :=
    element_eq I (by decide) (by decide)
  simpa [sub_eq_add_neg] using h

private theorem twentySeven_mul_k30 : 27 * k30 I = 752 + 752 * I := by
  have h : ((27 : ℕ) : F) * k30 I = ((752 : ℤ) : F) + ((752 : ℤ) : F) * I :=
    element_eq I (by decide) (by decide)
  simpa [sub_eq_add_neg] using h

private theorem twentySeven_mul_k31 : 27 * k31 I = 264 * I := by
  have h : ((27 : ℕ) : F) * k31 I = ((0 : ℤ) : F) + ((264 : ℤ) : F) * I :=
    element_eq I (by decide) (by decide)
  simpa [sub_eq_add_neg] using h

private theorem twentySeven_mul_k32 : 27 * k32 I = -18 + 18 * I := by
  have h : ((27 : ℕ) : F) * k32 I = ((-18 : ℤ) : F) + ((18 : ℤ) : F) * I :=
    element_eq I (by decide) (by decide)
  simpa [sub_eq_add_neg] using h

private theorem twentySeven_mul_k33 : 27 * k33 I = -1 := by
  have h : ((27 : ℕ) : F) * k33 I = ((-1 : ℤ) : F) + ((0 : ℤ) : F) * I :=
    element_eq I (by decide) (by decide)
  simpa [sub_eq_add_neg] using h

private theorem k40_eq : k40 I = -432 - 432 * I := by
  have h : ((1 : ℕ) : F) * k40 I = ((-432 : ℤ) : F) + ((-432 : ℤ) : F) * I :=
    element_eq I (by decide) (by decide)
  simpa [sub_eq_add_neg] using h

private theorem k41_eq : k41 I = -216 * I := by
  have h : ((1 : ℕ) : F) * k41 I = ((0 : ℤ) : F) + ((-216 : ℤ) : F) * I :=
    element_eq I (by decide) (by decide)
  simpa [sub_eq_add_neg] using h

private theorem k42_eq : k42 I = 18 - 18 * I := by
  have h : ((1 : ℕ) : F) * k42 I = ((18 : ℤ) : F) + ((-18 : ℤ) : F) * I :=
    element_eq I (by decide) (by decide)
  simpa [sub_eq_add_neg] using h

/-- `3` is not zero in characteristic `p`. -/
private theorem three_ne_zero_of_charP : (3 : F) ≠ 0 := by
  have h := (CharP.cast_eq_zero_iff F p 3).not.mpr (by decide)
  exact_mod_cast h

/-! ## The map sends `E'` to `E` -/

/-- `x_den` is the square of `x' + 6 - 6 I`, in characteristic `p` with `I^2 = -1`. -/
theorem xDen_eq (hI : I * I = -1) (x : F) : xDen I x = (x + 6 - 6 * I) ^ 2 := by
  rw [xDen, k21_eq, k20_eq]
  linear_combination -36 * hI

/-- `y_den` is the cube of `x' + 6 - 6 I`, in characteristic `p` with `I^2 = -1`. -/
theorem yDen_eq (hI : I * I = -1) (x : F) : yDen I x = (x + 6 - 6 * I) ^ 3 := by
  rw [yDen, k42_eq, k41_eq, k40_eq]
  linear_combination (-108 * x - 648 + 216 * I) * hI

/-- In characteristic `p`, nine times `x_num` is a polynomial with small coefficients. -/
theorem nine_mul_xNum (x : F) :
    9 * xNum I x = x ^ 3 + (12 - 12 * I) * x ^ 2 - 24 * I * x + (304 + 304 * I) := by
  rw [xNum]
  linear_combination x ^ 3 * nine_mul_k13 (F := F) (I := I) +
    x ^ 2 * nine_mul_k12 (F := F) (I := I) + x * nine_mul_k11 (F := F) (I := I) +
    nine_mul_k10 (F := F) (I := I)

/-- In characteristic `p`, twenty-seven times `y_num` is a polynomial with small coefficients. -/
theorem twentySeven_mul_yNum (x : F) :
    27 * yNum I x = -x ^ 3 + (-18 + 18 * I) * x ^ 2 + 264 * I * x + (752 + 752 * I) := by
  rw [yNum]
  linear_combination x ^ 3 * twentySeven_mul_k33 (F := F) (I := I) +
    x ^ 2 * twentySeven_mul_k32 (F := F) (I := I) + x * twentySeven_mul_k31 (F := F) (I := I) +
    twentySeven_mul_k30 (F := F) (I := I)

/-- The identity of polynomials behind the isogeny, with the denominators of the constants cleared.

`g'(x') = x'^3 + 240 I x' + 1012 (1 + I)` is the right side of `E'`, RFC 9380 §8.8.2. -/
private theorem iso_poly (hI : I * I = -1) (x : F) :
    (x ^ 3 + 240 * I * x + 1012 * (1 + I)) * (27 * yNum I x) ^ 2 =
      (9 * xNum I x) ^ 3 + 729 * (4 * (1 + I)) * (x + 6 - 6 * I) ^ 6 := by
  rw [nine_mul_xNum, twentySeven_mul_yNum]
  -- Both sides are polynomials in `x` and `I`, and the powers of `I` reduce by `I^2 = -1`.
  have h2 : I ^ 2 = -1 := by rw [pow_two, hI]
  have h3 : I ^ 3 = -I := by rw [pow_succ, h2]; ring
  have h4 : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2]; ring
  have h5 : I ^ 5 = I := by rw [pow_succ, h4]; ring
  have h6 : I ^ 6 = -1 := by rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, h2]; ring
  have h7 : I ^ 7 = -I := by rw [pow_succ, h6]; ring
  ring_nf
  rw [h2, h3, h4, h5, h6, h7]
  ring

variable [DecidableEq F]

/-- The map returns the identity point exactly at `x' = -6 + 6 I`.

The field has the characteristic `p`, and `I^2 = -1`.

Both denominators are `0` there, and neither is `0` elsewhere. -/
theorem isoMap_eq_none_iff (hI : I * I = -1) (x y : F) :
    isoMap I (x, y) = none ↔ x = -6 + 6 * I := by
  have pole : x + 6 - 6 * I = 0 ↔ x = -6 + 6 * I :=
    ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  simp [isoMap, xDen_eq hI, yDen_eq hI, pole]

/-- The map sends a point of `E'` to a point of `E`, unless `x' = -6 + 6 I`.

`E'` is `y'^2 = x'^3 + 240 I x' + 1012 (1 + I)` and `E` is `y^2 = x^3 + 4 (1 + I)`, §8.8.2.

The field has the characteristic `p`, and `I^2 = -1`. -/
theorem isoMap_curve (hI : I * I = -1) {x y : F}
    (curve : y ^ 2 = x ^ 3 + 240 * I * x + 1012 * (1 + I)) (pole : x ≠ -6 + 6 * I) :
    ∃ a b, isoMap I (x, y) = some (a, b) ∧ b ^ 2 = a ^ 3 + 4 * (1 + I) := by
  have hd : x + 6 - 6 * I ≠ 0 := fun h => pole (by linear_combination h)
  refine ⟨xNum I x / xDen I x, y * yNum I x / yDen I x, ?_, ?_⟩
  · simp [isoMap, xDen_eq hI, yDen_eq hI, hd]
  · -- With the denominators cleared, the equation of `E` is the identity of polynomials.
    have key : (y * yNum I x) ^ 2 = xNum I x ^ 3 + 4 * (1 + I) * (x + 6 - 6 * I) ^ 6 := by
      apply mul_left_cancel₀ (pow_ne_zero 6 (three_ne_zero_of_charP (F := F)))
      linear_combination (27 * yNum I x) ^ 2 * curve + iso_poly hI x
    have sixth : ((x + 6 - 6 * I) ^ 3) ^ 2 = (x + 6 - 6 * I) ^ 6 := by ring
    have sixth' : ((x + 6 - 6 * I) ^ 2) ^ 3 = (x + 6 - 6 * I) ^ 6 := by ring
    rw [xDen_eq hI, yDen_eq hI, div_pow, div_pow, key, sixth, sixth', add_div, mul_div_assoc,
      div_self (pow_ne_zero 6 hd), mul_one]

omit [CharP F p] [DecidableEq F] in
/-- No point of `E'` has the abscissa `-6 + 6 I` when `4 (1 + I)` is not a square.

There the right side of `E'` is `4 (1 + I)`. -/
theorem ne_pole_of_not_isSquare (hI : I * I = -1) (notSquare : ¬IsSquare (4 * (1 + I)))
    {x y : F} (curve : y ^ 2 = x ^ 3 + 240 * I * x + 1012 * (1 + I)) : x ≠ -6 + 6 * I := by
  rintro rfl
  refine notSquare ⟨y, ?_⟩
  linear_combination -curve + (-216 * I - 792) * hI

end EthLib.Cryptography.Models.Rfc9380Iso
