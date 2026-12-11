module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# The simplified SWU map as RFC 9380 writes it

The model follows [RFC 9380 §6.6.2][sswu] over any field, for the curve `y^2 = x^3 + A x + B`.

It covers §6.6.2, and `sgn0` of §4.1 for `m = 2`, and imports nothing from the implementation.

Over a finite field, when `Z` is not a square and `g(B / (Z A))` is, it always finds a point.

The RFC also asks that `A` be nonzero.

At `A = 0` the model divides by zero as Lean does.

[sswu]: https://www.rfc-editor.org/rfc/rfc9380#section-6.6.2
-/

@[expose] public section

namespace EthLib.Cryptography.Models.Rfc9380Sswu

variable {F : Type*} [Field F] [DecidableEq F]

/-! ## The model -/

/-- `g(x) = x^3 + A x + B`, the right-hand side of the curve, RFC 9380 §6.6.2. -/
def g (A B x : F) : F :=
  x ^ 3 + A * x + B

/-- The first abscissa `x1` of RFC 9380 §6.6.2, steps 1 to 3.

`tv1 = inv0(Z^2 u^4 + Z u^2)`, where `inv0` is the inverse with `inv0(0) = 0`, as `⁻¹` is here. -/
def x1 (A B Z u : F) : F :=
  let tv1 := (Z ^ 2 * u ^ 4 + Z * u ^ 2)⁻¹
  -- Step 2: `x1 = (-B / A) * (1 + tv1)`, and step 3: if `tv1 = 0`, then `x1 = B / (Z * A)`.
  if tv1 = 0 then B / (Z * A) else (-B / A) * (1 + tv1)

/-- The second abscissa `x2 = Z u^2 x1` of RFC 9380 §6.6.2, step 5. -/
def x2 (A B Z u : F) : F :=
  Z * u ^ 2 * x1 A B Z u

open Classical in
/-- The abscissa of RFC 9380 §6.6.2, steps 6 to 8: `x1` when `g(x1)` is a square, else `x2`. -/
noncomputable def x (A B Z u : F) : F :=
  if IsSquare (g A B (x1 A B Z u)) then x1 A B Z u else x2 A B Z u

/-- The simplified SWU map of RFC 9380 §6.6.2, with `sqrt` any choice of square root.

Steps 7 and 8 take `y = sqrt(g(x))`, and step 9 makes the sign of `y` that of `u`, by `sgn0`. -/
noncomputable def map (sqrt : F → F) (sgn0 : F → Bool) (A B Z u : F) : F × F :=
  let y := sqrt (g A B (x A B Z u))
  (x A B Z u, if sgn0 u = sgn0 y then y else -y)

/-- `sgn0` of RFC 9380 §4.1 for `m = 2`, on `x = x_0 + x_1 I` with coordinates in `ZMod p`.

Each coordinate's sign is the parity of its representative below `p`. -/
def sgn0Fp2 {p : ℕ} (x0 x1 : ZMod p) : Bool :=
  -- Step 1: `sign_0 = x_0 mod 2`.
  let sign0 := x0.val % 2 == 1
  -- Step 2: `zero_0` is true exactly when `x_0 = 0`.
  let zero0 := x0 == 0
  -- Step 3: `sign_1 = x_1 mod 2`.
  let sign1 := x1.val % 2 == 1
  -- Steps 4 and 5: `s = sign_0 OR (zero_0 AND sign_1)`.
  sign0 || (zero0 && sign1)

/-! ## The map lands on the curve -/

/-- Away from the exceptional case, `g(x2) = Z^3 u^6 g(x1)`, the identity behind RFC 9380 §6.6.2. -/
theorem g_x2 {A B Z u : F} (hA : A ≠ 0) (hden : Z ^ 2 * u ^ 4 + Z * u ^ 2 ≠ 0) :
    g A B (x2 A B Z u) = Z ^ 3 * u ^ 6 * g A B (x1 A B Z u) := by
  -- With `t = Z u^2`, the denominator is `t (t + 1)`.
  have ht : Z * u ^ 2 ≠ 0 := fun h => hden (by linear_combination (Z * u ^ 2 + 1) * h)
  have ht1 : Z * u ^ 2 + 1 ≠ 0 := fun h => hden (by linear_combination (Z * u ^ 2) * h)
  simp only [x2, x1, g, inv_eq_zero, hden, ite_false]
  rw [show Z ^ 2 * u ^ 4 = (Z * u ^ 2) ^ 2 by ring, show Z ^ 3 * u ^ 6 = (Z * u ^ 2) ^ 3 by ring]
  generalize Z * u ^ 2 = t at *
  field_simp
  ring

/-- Over a finite field, the product of two non-squares is a square. -/
theorem isSquare_mul_of_not [Fintype F] {a b : F} (ha : ¬IsSquare a)
    (hb : ¬IsSquare b) : IsSquare (a * b) := by
  have ha0 : a ≠ 0 := fun h => ha (h ▸ IsSquare.zero)
  have hb0 : b ≠ 0 := fun h => hb (h ▸ IsSquare.zero)
  rw [← quadraticChar_one_iff_isSquare (mul_ne_zero ha0 hb0), map_mul,
    (quadraticChar_neg_one_iff_not_isSquare).mpr ha,
    (quadraticChar_neg_one_iff_not_isSquare).mpr hb]
  norm_num

/-- Under the side conditions of RFC 9380 §6.6.2, `g(x1)` or `g(x2)` is a square.

So the map succeeds.

The conditions are that `Z` is not a square and that `g(B / (Z A))` is a square. -/
theorem isSquare_g_x1_or_x2 [Fintype F] {A B Z : F}
    (hZ : ¬IsSquare Z) (hgZ : IsSquare (g A B (B / (Z * A)))) (u : F) :
    IsSquare (g A B (x1 A B Z u)) ∨ IsSquare (g A B (x2 A B Z u)) := by
  by_cases hA : A = 0
  · -- Lean divides by zero to 0, so `x1` is 0, and `g(x1)` is `B`, which is `g(B / (Z A))`.
    subst hA
    left
    simpa [x1, g] using hgZ
  by_cases hden : Z ^ 2 * u ^ 4 + Z * u ^ 2 = 0
  · -- The exceptional case of step 3: `x1 = B / (Z A)`.
    left
    simpa [x1, hden] using hgZ
  by_cases h1 : IsSquare (g A B (x1 A B Z u))
  · exact .inl h1
  right
  rw [g_x2 hA hden]
  have hu : u ≠ 0 := fun h => hden (by simp [h])
  have hZ0 : Z ≠ 0 := fun h => hZ (h ▸ IsSquare.zero)
  -- `Z^3 u^6 = Z (Z u^3)^2` is not a square, since `Z` is not.
  have hc : ¬IsSquare (Z ^ 3 * u ^ 6) := by
    rintro ⟨r, hr⟩
    apply hZ
    refine ⟨r / (Z * u ^ 3), ?_⟩
    field_simp
    linear_combination hr
  exact isSquare_mul_of_not hc h1

/-- The map of RFC 9380 §6.6.2 gives a point `(x, y)` with `y^2 = g(x)`, under its side conditions.

It holds for any choice of square root, and any `sgn0`. -/
theorem map_mul_self [Fintype F] {sqrt : F → F} (hsqrt : ∀ a, IsSquare a → sqrt a * sqrt a = a)
    (sgn0 : F → Bool) {A B Z : F} (hZ : ¬IsSquare Z)
    (hgZ : IsSquare (g A B (B / (Z * A)))) (u : F) :
    (map sqrt sgn0 A B Z u).2 * (map sqrt sgn0 A B Z u).2 = g A B (map sqrt sgn0 A B Z u).1 := by
  -- The abscissa that the map takes has a square `g`, so `y^2 = g(x)` up to the sign of `y`.
  have square : IsSquare (g A B (x A B Z u)) := by
    unfold x
    split
    · assumption
    · exact (isSquare_g_x1_or_x2 hZ hgZ u).resolve_left ‹_›
  have hy := hsqrt _ square
  -- Step 9 only chooses the sign of `y`, which `y^2` does not see.
  have sign : (map sqrt sgn0 A B Z u).2 * (map sqrt sgn0 A B Z u).2 =
      sqrt (g A B (x A B Z u)) * sqrt (g A B (x A B Z u)) := by
    simp only [map]
    split <;> ring
  rw [sign, hy]
  rfl

/-! ## `sgn0` fixes the root -/

/-- Step 9 gives one value for both square roots `y` and `-y`, when `sgn0` tells them apart. -/
theorem signed_neg (sgn0 : F → Bool) (hsgn : ∀ y : F, y ≠ 0 → sgn0 (-y) ≠ sgn0 y) (u y : F) :
    (if sgn0 u = sgn0 (-y) then -y else - -y) = if sgn0 u = sgn0 y then y else -y := by
  by_cases hy : y = 0
  · simp [hy]
  have h := hsgn y hy
  -- `sgn0 u` equals exactly one of `sgn0 y` and `sgn0 (-y)`, which differ.
  cases hu : sgn0 u <;> cases hn : sgn0 (-y) <;> cases hp : sgn0 y <;> simp_all

/-- Two roots of one square give the same value at step 9, when `sgn0` tells `y` from `-y`. -/
theorem signed_eq_of_mul_self_eq (sgn0 : F → Bool) (hsgn : ∀ y : F, y ≠ 0 → sgn0 (-y) ≠ sgn0 y)
    {u y y' : F} (h : y * y = y' * y') :
    (if sgn0 u = sgn0 y then y else -y) = if sgn0 u = sgn0 y' then y' else -y' := by
  rcases mul_self_eq_mul_self_iff.mp h with rfl | rfl
  · rfl
  · exact signed_neg sgn0 hsgn u y'

/-- The map does not depend on the choice of square root, when `sgn0` tells `y` from `-y`.

So the point of RFC 9380 §6.6.2 is unique, though its `sqrt` may return either root. -/
theorem map_eq_of_sqrt [Fintype F] {sqrt sqrt' : F → F}
    (hsqrt : ∀ a, IsSquare a → sqrt a * sqrt a = a)
    (hsqrt' : ∀ a, IsSquare a → sqrt' a * sqrt' a = a)
    (sgn0 : F → Bool) (hsgn : ∀ y : F, y ≠ 0 → sgn0 (-y) ≠ sgn0 y) {A B Z : F}
    (hZ : ¬IsSquare Z) (hgZ : IsSquare (g A B (B / (Z * A)))) (u : F) :
    map sqrt' sgn0 A B Z u = map sqrt sgn0 A B Z u := by
  have square : IsSquare (g A B (x A B Z u)) := by
    unfold x
    split
    · assumption
    · exact (isSquare_g_x1_or_x2 hZ hgZ u).resolve_left ‹_›
  -- Both choices square to `g(x)`, so they are equal or opposite.
  have roots := (hsqrt' _ square).trans (hsqrt _ square).symm
  simp only [map]
  rw [signed_eq_of_mul_self_eq sgn0 hsgn roots]

end EthLib.Cryptography.Models.Rfc9380Sswu
