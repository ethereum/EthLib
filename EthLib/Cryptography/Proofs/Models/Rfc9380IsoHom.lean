module

public import EthLib.Cryptography.Proofs.Models.Rfc9380Iso
public import EthLib.Cryptography.Proofs.ScaledCurve

/-!
# The 3-isogeny of BLS12-381 G2 is a group homomorphism

The field has the characteristic `p` of [§8.8.2][suite], and `I^2 = -1`.

There the map of [Appendix E.3][iso], with the identity at its pole, is a group homomorphism.

[§6.6.3][ab] states this, so a hash may add two points of `E'` before it applies the map.

A second homomorphism from `E` back to `E'` composes with it to tripling, in both orders.

Every fiber has at most 3 points of the field.

The kernel has 3 points when `4 (1 + I)` is a square, and only the identity otherwise.

[iso]: https://www.rfc-editor.org/rfc/rfc9380#appendix-E.3
[suite]: https://www.rfc-editor.org/rfc/rfc9380#section-8.8.2
[ab]: https://www.rfc-editor.org/rfc/rfc9380#section-6.6.3
-/

namespace EthLib.Cryptography.Models.Rfc9380Iso

open EthLib.Cryptography.ShortWeierstrass (curve discriminant_eq negY_eq some_congr)

section

open WeierstrassCurve.Affine

variable {F : Type*} [Field F] {A B a d : F}

private theorem curve_eq {x y : F} (h : (curve A B).Nonsingular x y) :
    y ^ 2 = x ^ 3 + A * x + B := by
  linear_combination (ShortWeierstrass.equation_iff x y).mp h.1

-- On a smooth curve, every solution of the equation is a nonsingular point.
private theorem nonsingular_of_disc_ne_zero (h : (curve A B).Δ ≠ 0) {x y : F}
    (e : y ^ 2 = x ^ 3 + A * x + B) : (curve A B).Nonsingular x y := by
  have : (curve A B).IsElliptic := ⟨isUnit_iff_ne_zero.mpr h⟩
  exact ShortWeierstrass.nonsingular_of_eq (by linear_combination e)

private theorem some_eq_neg_some {x y z w : F} {h : (curve A B).Nonsingular x y}
    {k : (curve A B).Nonsingular z w} (hx : x = z) (hy : y = -w) :
    Point.some x y h = -Point.some z w k := by
  rw [Point.neg_some]
  exact some_congr hx (hy.trans (negY_eq z w).symm) _ _

-- At the pole p, write u = x - p.
--
-- The shifted cubic has coefficients 3p, c and b.
--
-- The flex condition c^2 = 12pb is the only torsion identity needed for the map.
private structure VeluData (A B a d : F) where
  -- The abscissa of the pole, the point of order 3 that spans the kernel.
  pole : F
  c : F
  b : F
  -- The scaling of the coordinates onto the target curve.
  scale : F
  hs : scale ≠ 0
  hb : b ≠ 0
  hc : c = 3 * pole ^ 2 + A
  he : b = pole ^ 3 + A * pole + B
  flex : c ^ 2 = 12 * pole * b
  ha : scale ^ 4 * a = A - 10 * c
  hd : scale ^ 6 * d = B - 14 * (pole * c + 2 * b)
  target_disc_ne_zero : (curve a d).Δ ≠ 0

private def vx (c b u : F) := u + 2 * c / u + 4 * b / u ^ 2
private def vy (c b u : F) := 1 - 2 * c / u ^ 2 - 8 * b / u ^ 3

private theorem shifted_eq {p c b x y : F} (hc : c = 3 * p ^ 2 + A)
    (he : b = p ^ 3 + A * p + B) (h : (curve A B).Nonsingular x y) :
    y ^ 2 = (x - p) ^ 3 + 3 * p * (x - p) ^ 2 + c * (x - p) + b := by
  rw [curve_eq h, hc, he]
  ring

private theorem velu_eq {p c b u : F} (hf : c ^ 2 = 12 * p * b) (hu : u ≠ 0) :
    (u ^ 3 + 3 * p * u ^ 2 + c * u + b) * vy c b u ^ 2 =
      vx c b u ^ 3 + 3 * p * vx c b u ^ 2 - 9 * c * vx c b u - 24 * p * c - 27 * b := by
  unfold vx vy
  field_simp
  linear_combination 2 * u ^ 2 * (-6 * b - 2 * c * u + 3 * u ^ 3) * hf

namespace VeluData

variable (f : VeluData A B a d)

private def X (u : F) := (f.pole + vx f.c f.b u) / f.scale ^ 2
private def Y (u y : F) := y * vy f.c f.b u / f.scale ^ 3

private theorem map_nonsingular {x y : F} (h : (curve A B).Nonsingular x y)
    (hu : x - f.pole ≠ 0) :
    (curve a d).Nonsingular (f.X (x - f.pole)) (f.Y (x - f.pole) y) := by
  apply nonsingular_of_disc_ne_zero f.target_disc_ne_zero
  unfold X Y
  have hs := f.hs
  field_simp
  rw [shifted_eq f.hc f.he h]
  generalize x - f.pole = u at hu ⊢
  linear_combination velu_eq f.flex hu - (f.pole + vx f.c f.b u) * f.ha - f.hd +
    vx f.c f.b u * f.hc + f.he

variable [DecidableEq F]

private def map : (curve A B).Point → (curve a d).Point
  | .zero => 0
  | .some x _ h => if hu : x - f.pole = 0 then 0 else .some _ _ (f.map_nonsingular h hu)

private theorem map_pole {x y : F} (h : (curve A B).Nonsingular x y) (hu : x - f.pole = 0) :
    f.map (.some x y h) = 0 := by
  rw [map, dite_eq_left hu]

private theorem map_off_pole {x y : F} (h : (curve A B).Nonsingular x y) (hu : x - f.pole ≠ 0) :
    f.map (.some x y h) = .some _ _ (f.map_nonsingular h hu) := by
  rw [map, dite_eq_right hu]

private theorem map_neg (P : (curve A B).Point) : f.map (-P) = -f.map P := by
  cases P with
  | zero => rfl
  | some x y h =>
    rw [Point.neg_some]
    by_cases hu : x - f.pole = 0
    · rw [f.map_pole _ hu, f.map_pole _ hu, neg_zero]
    rw [f.map_off_pole _ hu, f.map_off_pole _ hu]
    apply some_eq_neg_some rfl
    rw [negY_eq, Y, Y]
    ring

end VeluData

section
variable [DecidableEq F] {x y z t w r : F}

-- A divided difference of the cubic covers both a chord and a tangent.
private theorem chord_slope (h : (curve A B).Nonsingular x y) (k : (curve A B).Nonsingular z t)
    (hn : ¬(x = z ∧ y = (curve A B).negY z t)) :
    let l := (curve A B).slope x z y t
    l * (x - z) = y - t ∧ l * (y + t) = x ^ 2 + x * z + z ^ 2 + A := by
  dsimp only
  by_cases hx : x = z
  · have hy := fun he => hn ⟨hx, he⟩
    have ht := Y_eq_of_Y_ne h.1 k.1 hx hy
    rw [slope_of_Y_ne hx hy]
    subst z t
    rw [negY_eq, sub_neg_eq_add] at *
    simp only [curve, zero_mul, add_zero, sub_zero, sub_self, mul_zero, true_and]
    rw [div_mul_cancel₀ _ (by rw [← sub_neg_eq_add]; exact sub_ne_zero.mpr hy)]
    ring
  rw [slope_of_X_ne hx]
  have h1 := div_mul_cancel₀ (y - t) (sub_ne_zero.mpr hx)
  refine ⟨h1, mul_right_cancel₀ (sub_ne_zero.mpr hx) ?_⟩
  linear_combination (y + t) * h1 + curve_eq h - curve_eq k

private theorem slope_eq_of_line (h : (curve A B).Nonsingular x y) {l : F}
    (h1 : l * (x - z) = y - t) (h2 : l * (y + t) = x ^ 2 + x * z + z ^ 2 + A) :
    ¬(x = z ∧ y = (curve A B).negY z t) ∧ (curve A B).slope x z y t = l := by
  by_cases hx : x = z
  · subst z
    have ht : y = t := sub_eq_zero.mp (by rw [← h1, sub_self, mul_zero])
    subst t
    have hn : y ≠ (curve A B).negY x y := by
      intro hy
      rw [negY_eq] at hy
      have he : y + y = 0 := by linear_combination hy
      rw [he, mul_zero] at h2
      have hd := ((nonsingular_iff _ _).mp h).2
      simp only [curve, zero_mul, sub_zero] at hd
      exact (hd.resolve_right (not_not.mpr hy)) (by linear_combination h2)
    refine ⟨fun he => hn he.2, ?_⟩
    rw [slope_of_Y_ne rfl hn, div_eq_iff (sub_ne_zero.mpr hn), negY_eq]
    simp only [curve, zero_mul, sub_zero]
    linear_combination -h2
  exact ⟨fun he => hx he.1, by rw [slope_of_X_ne hx, div_eq_iff (sub_ne_zero.mpr hx), h1]⟩

private theorem add_add_eq_zero_of_line (h : (curve A B).Nonsingular x y)
    (k : (curve A B).Nonsingular z t) (j : (curve A B).Nonsingular w r) {l : F}
    (h1 : l * (x - z) = y - t) (h2 : l * (y + t) = x ^ 2 + x * z + z ^ 2 + A)
    (h3 : x + z + w = l ^ 2) (h4 : l * (w - x) = r - y) :
    Point.some x y h + Point.some z t k + Point.some w r j = 0 := by
  obtain ⟨hn, hl⟩ := slope_eq_of_line h h1 h2
  rw [Point.add_some hn, add_eq_zero_iff_eq_neg]
  apply some_eq_neg_some
  · rw [addX, hl]
    simp only [curve, zero_mul, add_zero, sub_zero]
    linear_combination -h3
  · rw [addY, negY_eq, negAddY, addX, hl]
    simp only [curve, zero_mul, add_zero, sub_zero]
    linear_combination l * h3 - h4

-- Unscale the image coordinates and apply the two symmetric sums of the line cubic.
private theorem add_add_eq_zero_of_scaled_line
    -- Three nonsingular points on the target curve.
    (h : (curve A B).Nonsingular x y) (k : (curve A B).Nonsingular z t)
    (j : (curve A B).Nonsingular w r)
    -- The scaling factor is nonzero.
    {s p u v q l m : F} (hs : s ≠ 0)
    -- Scaled abscissas match the shifted line parameters.
    (hx : s ^ 2 * x = p + u) (hz : s ^ 2 * z = p + v) (hw : s ^ 2 * w = p + q)
    -- Scaled ordinates match the shifted line parameters.
    (hy : s ^ 3 * y = l * u + m) (ht : s ^ 3 * t = l * v + m) (hr : s ^ 3 * r = l * q + m)
    -- Sum of the three shifted abscissas.
    (hsum : u + v + q = l ^ 2 - 3 * p)
    -- Pairwise product sum of the three shifted abscissas.
    (hpair : u * v + u * q + v * q = 3 * p ^ 2 + s ^ 4 * A - 2 * l * m) :
    -- The three points sum to zero in the curve group.
    Point.some x y h + Point.some z t k + Point.some w r j = 0 := by
  apply add_add_eq_zero_of_line h k j (l := l / s)
  · field_simp
    apply mul_left_cancel₀ (pow_ne_zero 2 hs)
    linear_combination l * hx - l * hz - hy + ht
  · field_simp
    apply mul_left_cancel₀ (pow_ne_zero 3 hs)
    linear_combination l * hy + l * ht - (s ^ 2 * (x + z) + p + u) * hx -
      (p + u + s ^ 2 * z + p + v) * hz - (u + v) * hsum + hpair
  · field_simp
    linear_combination hx + hz + hw + hsum
  · field_simp
    apply mul_left_cancel₀ (pow_ne_zero 2 hs)
    linear_combination l * hw - l * hx - hr + hy

end

-- Shift a source chord to the pole; the product detects the exceptional lines.
private theorem shifted_vieta {x z w y t p b c l m : F}
    -- Shifted cubic coefficients at the pole.
    (hc : c = 3 * p ^ 2 + A) (he : b = p ^ 3 + A * p + B)
    -- Curve equation and chord slope relation.
    (hy : y ^ 2 = x ^ 3 + A * x + B) (h2 : l * (y + t) = x ^ 2 + x * z + z ^ 2 + A)
    -- Line equations and third intersection abscissa.
    (hm : y = l * (x - p) + m) (ht : t = l * (z - p) + m) (hw : w = l ^ 2 - x - z) :
    -- Sum of shifted abscissas.
    (x - p) + (z - p) + (w - p) = l ^ 2 - 3 * p ∧
    -- Pairwise product sum of shifted abscissas.
    (x - p) * (z - p) + (x - p) * (w - p) + (z - p) * (w - p) = c - 2 * l * m ∧
    -- Product of shifted abscissas.
    (x - p) * (z - p) * (w - p) = m ^ 2 - b := by
  rw [hm] at hy h2
  rw [ht] at h2
  subst w c b
  refine ⟨by ring, ?_, ?_⟩
  · linear_combination h2
  · linear_combination (x - p) * h2 - hy

-- Transform the line cubic in reciprocal coordinates.
private def newSlope (c b l m : F) := l + (4 * b * l - 2 * c * m) / (m ^ 2 - b)

private def newConst (p c b l m : F) :=
  m + (l - newSlope c b l m) * (l ^ 2 - 3 * p) - 8 * b * m / (m ^ 2 - b)

private theorem image_y_on_line {p c b u y l m : F} (hf : c ^ 2 = 12 * p * b)
    (he : y ^ 2 = u ^ 3 + 3 * p * u ^ 2 + c * u + b) (hy : y = l * u + m)
    (hu : u ≠ 0) (ht : m ^ 2 - b ≠ 0) :
    y * vy c b u = newSlope c b l m * vx c b u + newConst p c b l m := by
  subst y
  unfold vy vx newConst newSlope
  field_simp
  linear_combination 2 * (2 * b * l * u - 4 * b * m - c * m * u) * he + 2 * m * u ^ 2 * hf

private theorem reciprocal_sums {u v w S R T : F} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hs : u + v + w = S) (hr : u * v + u * w + v * w = R) (ht : u * v * w = T) :
    u⁻¹ + v⁻¹ + w⁻¹ = R / T ∧
    u⁻¹ * v⁻¹ + u⁻¹ * w⁻¹ + v⁻¹ * w⁻¹ = S / T ∧
    u⁻¹ * v⁻¹ * w⁻¹ = 1 / T := by
  subst S R T
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    ring
  · field_simp

private def quad (S i j z : F) := S + i * z + j * z ^ 2

private theorem vx_eq_quad {c b u v w S R T : F} (hu : u ≠ 0)
    (hs : u + v + w = S) (hr : u * v + u * w + v * w = R) (ht : u * v * w = T) :
    vx c b u = quad S (2 * c - R) (T + 4 * b) u⁻¹ := by
  subst S R T
  unfold vx quad
  field_simp
  ring

private theorem quad_symmetric_sums (S i j x y z : F) :
    -- Elementary symmetric polynomials of the three inputs.
    let e := x + y + z
    let f := x * y + x * z + y * z
    let g := x * y * z
    let t := i * e + j * (e ^ 2 - 2 * f)
    -- Sum of the three quadratic images.
    quad S i j x + quad S i j y + quad S i j z = 3 * S + t ∧
    -- Pairwise product sum of the three quadratic images.
    quad S i j x * quad S i j y + quad S i j x * quad S i j z +
      quad S i j y * quad S i j z = 3 * S ^ 2 + 2 * S * t + i ^ 2 * f +
        i * j * (e * f - 3 * g) + j ^ 2 * (f ^ 2 - 2 * e * g) := by
  dsimp only [quad]
  constructor <;> ring

private theorem new_line_sums {p c b l m : F}
    -- The flex condition at the pole.
    (hf : c ^ 2 = 12 * p * b)
    -- The line does not pass through the pole.
    (ht : m ^ 2 - b ≠ 0) :
    -- Shifted symmetric parameters of the transformed line cubic.
    let S := l ^ 2 - 3 * p
    let R := c - 2 * l * m
    let T := m ^ 2 - b
    let i := 2 * c - R
    let j := T + 4 * b
    let e := R / T
    let f := S / T
    let g := 1 / T
    let t := i * e + j * (e ^ 2 - 2 * f)
    -- Sum identity for the image abscissas.
    3 * S + t = newSlope c b l m ^ 2 - 3 * p ∧
    -- Pairwise product identity for the image abscissas.
    3 * S ^ 2 + 2 * S * t + i ^ 2 * f + i * j * (e * f - 3 * g) +
      j ^ 2 * (f ^ 2 - 2 * e * g) = -9 * c - 2 * newSlope c b l m * newConst p c b l m := by
  dsimp only [newConst, newSlope]
  constructor
  · field_simp
    linear_combination -2 * (m ^ 2 - b) * hf
  · field_simp
    linear_combination 2 * (3 * b - m ^ 2) * (l ^ 2 - 3 * p) * hf

private theorem image_x_sums {p c b u v w l m : F} (hf : c ^ 2 = 12 * p * b)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (ht : m ^ 2 - b ≠ 0)
    (hs : u + v + w = l ^ 2 - 3 * p)
    (hr : u * v + u * w + v * w = c - 2 * l * m) (hg : u * v * w = m ^ 2 - b) :
    vx c b u + vx c b v + vx c b w = newSlope c b l m ^ 2 - 3 * p ∧
    vx c b u * vx c b v + vx c b u * vx c b w + vx c b v * vx c b w =
      -9 * c - 2 * newSlope c b l m * newConst p c b l m := by
  obtain ⟨h1, h2, h3⟩ := reciprocal_sums hu hv hw hs hr hg
  rw [vx_eq_quad hu hs hr hg, vx_eq_quad hv (v := w) (w := u) (by linear_combination hs :
        v + w + u = l ^ 2 - 3 * p) (by linear_combination hr :
        v * w + v * u + w * u = c - 2 * l * m) (by linear_combination hg :
        v * w * u = m ^ 2 - b), vx_eq_quad hw (v := u) (w := v) (by linear_combination hs :
        w + u + v = l ^ 2 - 3 * p) (by linear_combination hr :
        w * u + w * v + u * v = c - 2 * l * m) (by linear_combination hg :
        w * u * v = m ^ 2 - b)]
  have h := quad_symmetric_sums (l ^ 2 - 3 * p) (2 * c - (c - 2 * l * m))
    (m ^ 2 - b + 4 * b) u⁻¹ v⁻¹ w⁻¹
  dsimp only at h
  rw [h1, h2, h3] at h
  exact ⟨h.1.trans (new_line_sums (l := l) hf ht).1, h.2.trans (new_line_sums (l := l) hf ht).2⟩

-- A line through a point above the pole meets the curve at two other points.
--
-- Away from the pole, their images have equal X and opposite Y.
private theorem pole_line_images {p c b l m u v : F} (hf : c ^ 2 = 12 * p * b)
    (hu : u ≠ 0) (hv : v ≠ 0) (hs : u + v = l ^ 2 - 3 * p)
    (hr : u * v = c - 2 * l * m) (hb : m ^ 2 = b) :
    vx c b u = vx c b v ∧ (l * u + m) * vy c b u = -((l * v + m) * vy c b v) := by
  subst b
  have hI : (u * v) ^ 2 - 2 * c * (u * v) - 4 * m ^ 2 * (u + v) = 0 := by
    rw [hr, hs]
    linear_combination -hf
  have hj : (l * (u + v) + 2 * m) * (u * v) ^ 3 - 2 * c * l * (u + v) * (u * v) ^ 2 -
      (2 * c * m + 8 * m ^ 2 * l) * (u * v) * ((u + v) ^ 2 - 2 * (u * v)) -
      8 * m ^ 3 * ((u + v) ^ 3 - 3 * (u * v) * (u + v)) = 0 := by
    rw [hr, hs]
    linear_combination -(c * l ^ 3 - 3 * c * l * p - 6 * c * m - 6 * l ^ 2 * m * p +
      12 * l * m ^ 2 + 18 * m * p ^ 2) * hf
  unfold vx vy
  constructor
  · field_simp
    linear_combination (u - v) * hI
  · field_simp
    linear_combination hj

namespace VeluData

variable [DecidableEq F] (f : VeluData A B a d) {x y z t w r l m : F}

private theorem map_add_add_regular
    -- Three collinear nonsingular points on the source curve.
    (h : (curve A B).Nonsingular x y) (k : (curve A B).Nonsingular z t)
    (j : (curve A B).Nonsingular w r)
    -- All three lie on the line `y = l (x - p) + m`.
    (hy : y = l * (x - f.pole) + m) (ht : t = l * (z - f.pole) + m) (hr : r = l * (w - f.pole) + m)
    -- Sum of the three shifted abscissas.
    (hs : x - f.pole + (z - f.pole) + (w - f.pole) = l ^ 2 - 3 * f.pole)
    -- Pairwise product sum of the three shifted abscissas.
    (hp : (x - f.pole) * (z - f.pole) + (x - f.pole) * (w - f.pole) +
      (z - f.pole) * (w - f.pole) = f.c - 2 * l * m)
    -- Product of the three shifted abscissas.
    (hg : (x - f.pole) * (z - f.pole) * (w - f.pole) = m ^ 2 - f.b)
    -- The line avoids the pole.
    (hn : m ^ 2 - f.b ≠ 0) :
    -- The three image points sum to zero.
    f.map (.some x y h) + f.map (.some z t k) + f.map (.some w r j) = 0 := by
  have hu : x - f.pole ≠ 0 := fun e => hn (by rw [← hg, e, zero_mul, zero_mul])
  have hv : z - f.pole ≠ 0 := fun e => hn (by rw [← hg, e, mul_zero, zero_mul])
  have hw : w - f.pole ≠ 0 := fun e => hn (by rw [← hg, e, mul_zero])
  rw [f.map_off_pole h hu, f.map_off_pole k hv, f.map_off_pole j hw]
  obtain ⟨h1, h2⟩ := image_x_sums f.flex hu hv hw hn hs hp hg
  have h3 : -9 * f.c = 3 * f.pole ^ 2 + f.scale ^ 4 * a := by rw [f.ha]; linear_combination f.hc
  rw [h3] at h2
  refine add_add_eq_zero_of_scaled_line _ _ _ f.hs ?_ ?_ ?_ ?_ ?_ ?_ h1 h2
  · exact mul_div_cancel₀ _ (pow_ne_zero 2 f.hs)
  · exact mul_div_cancel₀ _ (pow_ne_zero 2 f.hs)
  · exact mul_div_cancel₀ _ (pow_ne_zero 2 f.hs)
  · rw [Y, mul_div_cancel₀ _ (pow_ne_zero 3 f.hs)]
    exact image_y_on_line f.flex (shifted_eq f.hc f.he h) hy hu hn
  · rw [Y, mul_div_cancel₀ _ (pow_ne_zero 3 f.hs)]
    exact image_y_on_line f.flex (shifted_eq f.hc f.he k) ht hv hn
  · rw [Y, mul_div_cancel₀ _ (pow_ne_zero 3 f.hs)]
    exact image_y_on_line f.flex (shifted_eq f.hc f.he j) hr hw hn

variable [NeZero (2 : F)]

private theorem map_add_exceptional (h : (curve A B).Nonsingular x y)
    (k : (curve A B).Nonsingular z t)
    (hy : y = l * (x - f.pole) + m) (ht : t = l * (z - f.pole) + m)
    (hs : x - f.pole + (z - f.pole) = l ^ 2 - 3 * f.pole)
    (hp : (x - f.pole) * (z - f.pole) = f.c - 2 * l * m) (hm : m ^ 2 = f.b) :
    f.map (.some x y h) + f.map (.some z t k) = 0 := by
  by_cases hn : f.c - 2 * l * m = 0
  · have hs0 : l ^ 2 - 3 * f.pole = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (two_ne_zero (α := F))) f.hb)
      rw [mul_zero]
      linear_combination f.flex - (f.c + 2 * l * m) * hn - 4 * l ^ 2 * hm
    rw [hs0] at hs
    rw [hn] at hp
    have hx : x - f.pole = 0 := by
      rcases mul_eq_zero.mp hp with e | e
      · exact e
      · rwa [e, add_zero] at hs
    rw [hx, zero_add] at hs
    rw [f.map_pole h hx, f.map_pole k hs, add_zero]
  have hu : x - f.pole ≠ 0 := fun e => hn (by rw [← hp, e, zero_mul])
  have hv : z - f.pole ≠ 0 := fun e => hn (by rw [← hp, e, mul_zero])
  obtain ⟨h1, h2⟩ := pole_line_images f.flex hu hv hs hp hm
  rw [f.map_off_pole h hu, f.map_off_pole k hv, add_eq_zero_iff_eq_neg]
  apply some_eq_neg_some
  · rw [X, X, h1]
  · rw [Y, Y, hy, ht, h2, neg_div]

private theorem map_add_add_triangle (h : (curve A B).Nonsingular x y)
    (k : (curve A B).Nonsingular z t) (j : (curve A B).Nonsingular w r)
    (h1 : l * (x - z) = y - t) (h2 : l * (y + t) = x ^ 2 + x * z + z ^ 2 + A)
    (hw : w = l ^ 2 - x - z) (hr : r = l * (w - x) + y) :
    f.map (.some x y h) + f.map (.some z t k) + f.map (.some w r j) = 0 := by
  let m := y - l * (x - f.pole)
  have hy : y = l * (x - f.pole) + m := by unfold m; ring
  have ht : t = l * (z - f.pole) + m := by unfold m; linear_combination h1
  have hw' : r = l * (w - f.pole) + m := by unfold m; rw [hr]; ring
  obtain ⟨hs, hp, hg⟩ := shifted_vieta f.hc f.he (curve_eq h) h2 hy ht hw
  by_cases hm : m ^ 2 - f.b = 0
  · rw [hm] at hg
    have hb := sub_eq_zero.mp hm
    rcases mul_eq_zero.mp hg with huv | e
    · rcases mul_eq_zero.mp huv with e | e
      · rw [f.map_pole h e, zero_add]
        rw [e, zero_add] at hs
        rw [e, zero_mul, zero_mul, zero_add, zero_add] at hp
        exact f.map_add_exceptional k j ht hw' hs hp hb
      rw [f.map_pole k e, add_zero]
      rw [e, add_zero] at hs
      rw [e, mul_zero, zero_mul, zero_add, add_zero] at hp
      exact f.map_add_exceptional h j hy hw' hs hp hb
    rw [f.map_pole j e, add_zero]
    rw [e, add_zero] at hs
    rw [e, mul_zero, mul_zero, add_zero, add_zero] at hp
    exact f.map_add_exceptional h k hy ht hs hp hb
  exact f.map_add_add_regular h k j hy ht hw' hs hp hg hm

private theorem map_add (P Q : (curve A B).Point) : f.map (P + Q) = f.map P + f.map Q := by
  cases P with
  | zero => exact (zero_add _).symm
  | some x y h =>
    cases Q with
    | zero => exact (add_zero _).symm
    | some z t k =>
      by_cases hn : x = z ∧ y = (curve A B).negY z t
      · have he : Point.some x y h = -Point.some z t k :=
          some_eq_neg_some hn.1 (hn.2.trans (negY_eq z t))
        rw [he, neg_add_cancel, f.map_neg, neg_add_cancel]
        rfl
      have he : Point.some x y h + Point.some z t k =
          -Point.some _ _ (nonsingular_negAdd h k hn) := Point.add_some hn
      rw [he, f.map_neg, eq_comm, ← add_eq_zero_iff_eq_neg]
      obtain ⟨h1, h2⟩ := chord_slope h k hn
      apply f.map_add_add_triangle h k _ h1 h2 _ rfl
      simp only [addX, curve, zero_mul, add_zero, sub_zero]

private def hom : (curve A B).Point →+ (curve a d).Point where
  toFun := f.map
  map_zero' := rfl
  map_add' := f.map_add

end VeluData

-- The numerator of the abscissa of 3P, with no division.
--
-- D vanishes exactly at a flex.
private def numer (g H D : F) := 8 * g ^ 2 - 3 * D * H

section
variable [NeZero (3 : F)] {x y z t H D : F}

private theorem three_pow_ne_zero (n : ℕ) : (3 : F) ^ n ≠ 0 := pow_ne_zero n three_ne_zero

private theorem nine_ne_zero : (9 : F) ≠ 0 := by
  rw [show (9 : F) = 3 ^ 2 by ring]
  exact three_pow_ne_zero 2

private theorem twenty_seven_ne_zero : (27 : F) ≠ 0 := by
  rw [show (27 : F) = 3 ^ 3 by ring]
  exact three_pow_ne_zero 3

variable [NeZero (2 : F)]

-- l is the tangent slope, k the slope from the point to its double.
private theorem chord_third_point {l k : F} (hy : y ≠ 0) (hd : D ≠ 0) (hl : 2 * y * l = H)
    (hk : 3 * D * (k + l) = 8 * y ^ 3)
    (hz : 9 * D ^ 2 * (z - x) = 8 * y ^ 2 * numer (y ^ 2) H D)
    (ht : 27 * D ^ 3 * (t + y) = y * (12 * D * H - 64 * (y ^ 2) ^ 2) * numer (y ^ 2) H D) :
    k ^ 2 - l ^ 2 = z - x ∧ -(k * (z - x) + y) = t := by
  have h6 : 6 * y * D ≠ 0 := by
    rw [show (6 : F) = 2 * 3 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero three_ne_zero) hy) hd
  have he : 6 * y * D * k = 16 * y ^ 4 - 3 * D * H := by
    linear_combination 2 * y * hk - 3 * D * hl
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 2 h6)
    unfold numer at hz
    linear_combination (6 * y * D * k + 16 * y ^ 4 - 3 * D * H) * he -
      9 * D ^ 2 * (2 * y * l + H) * hl - 4 * y ^ 2 * hz
  · apply mul_left_cancel₀ (mul_ne_zero h6 (pow_ne_zero 2 hd))
    apply mul_left_cancel₀ (nine_ne_zero (F := F))
    linear_combination -9 * D ^ 2 * (z - x) * he - (16 * y ^ 4 - 3 * D * H) * hz -
      2 * y * ht

variable [DecidableEq F]

omit [NeZero (3 : F)] in
private theorem double_data (h : (curve A B).Nonsingular x y) (hy : y ≠ 0)
    (hh : H = 3 * x ^ 2 + A) (hd : H ^ 2 - 12 * x * y ^ 2 = -3 * D) :
    ∃ (l u v : F) (j : (curve A B).Nonsingular u v),
      Point.some x y h + Point.some x y h = .some u v j ∧ 2 * y * l = H ∧
      u = l ^ 2 - x - x ∧ v = -(l * (u - x) + y) ∧ 4 * y ^ 2 * (x - u) = 3 * D := by
  have hn : y ≠ (curve A B).negY x y := by
    rw [negY_eq]
    intro he
    exact mul_ne_zero two_ne_zero hy (by linear_combination he)
  let l := (curve A B).slope x x y y
  have hl : 2 * y * l = H := by
    have he := (chord_slope h h (fun e => hn e.2)).2
    unfold l
    linear_combination he - hh
  refine ⟨l, _, _, _, Point.add_self_of_Y_ne hn, hl, ?_, ?_, ?_⟩
  · simp only [l, addX, curve, zero_mul, add_zero, sub_zero]
  · rw [addY, negY_eq, negAddY]
  · change 4 * y ^ 2 * (x - (l ^ 2 + 0 * l - 0 - x - x)) = 3 * D
    linear_combination -hd - (2 * y * l + H) * hl

omit [NeZero (3 : F)] in
private theorem three_nsmul_flex (h : (curve A B).Nonsingular x y)
    (hh : H = 3 * x ^ 2 + A) (he : H ^ 2 - 12 * x * y ^ 2 = -3 * D) (hd : D = 0) :
    3 • Point.some x y h = 0 := by
  have hy : y ≠ 0 := by
    intro h0
    have hz : H ^ 2 = 0 := by rw [h0, hd] at he; simpa using he
    have hv := ((nonsingular_iff _ _).mp h).2
    simp only [curve, h0, zero_mul, sub_zero, neg_zero, ne_eq, not_true_eq_false,
      or_false] at hv
    exact hv (by linear_combination hh - sq_eq_zero_iff.mp hz)
  obtain ⟨l, u, v, j, h2, _, _, hv, hu⟩ := double_data h hy hh he
  have hx : x = u := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero two_ne_zero hy))
    linear_combination hu + 3 * hd
  rw [three_nsmul, h2, add_eq_zero_iff_eq_neg]
  exact some_eq_neg_some hx (by rw [hv, hx]; ring)

private theorem three_nsmul_finite (h : (curve A B).Nonsingular x y)
    (j : (curve A B).Nonsingular z t)
    (hh : H = 3 * x ^ 2 + A) (he : H ^ 2 - 12 * x * y ^ 2 = -3 * D) (hd : D ≠ 0)
    (hz : 9 * D ^ 2 * (z - x) = 8 * y ^ 2 * numer (y ^ 2) H D)
    (ht : 27 * D ^ 3 * (t + y) = y * (12 * D * H - 64 * (y ^ 2) ^ 2) * numer (y ^ 2) H D) :
    3 • Point.some x y h = Point.some z t j := by
  rw [three_nsmul]
  by_cases hy : y = 0
  · subst y
    rw [Point.add_self_of_Y_eq (by rw [negY_eq, neg_zero]), add_zero]
    apply some_congr
    · apply mul_left_cancel₀ (mul_ne_zero nine_ne_zero (pow_ne_zero 2 hd))
      linear_combination -hz
    · apply mul_left_cancel₀ (mul_ne_zero twenty_seven_ne_zero (pow_ne_zero 3 hd))
      linear_combination -ht
  obtain ⟨l, u, v, k, h2, hl, hu, hv, hd2⟩ := double_data h hy hh he
  have hx : x ≠ u := fun e =>
    mul_ne_zero three_ne_zero hd (by rw [← hd2, e, sub_self, mul_zero])
  let m := (curve A B).slope x u y v
  have hm : 3 * D * (m + l) = 8 * y ^ 3 := by
    have hc := (chord_slope h k (fun e => hx e.1)).1
    unfold m
    linear_combination 4 * y ^ 2 * (hc - hv) - ((curve A B).slope x u y v + l) * hd2
  obtain ⟨h3, h4⟩ := chord_third_point hy hd hl hm hz ht
  have hX : (curve A B).addX x u m = z := by
    simp only [addX, curve, zero_mul, add_zero, sub_zero]
    linear_combination h3 - hu
  rw [h2, Point.add_of_X_ne hx]
  apply some_congr hX
  rw [addY, negY_eq, negAddY, hX]
  exact h4

end

-- N/u^2 is the abscissa relative to the second pole, before rescaling.
--
-- u*N is a third of the 3-division polynomial in the shifted coordinate.
private def cubicN (p c b u : F) := u ^ 3 + 4 * p * u ^ 2 + 2 * c * u + 4 * b
private def backC (p c : F) := 24 * p ^ 2 - 9 * c
private def backB (p c b : F) := -16 * p ^ 3 + 12 * p * c - 27 * b

private theorem div_poly_three {p c b u y : F} (hf : c ^ 2 = 12 * p * b)
    (he : y ^ 2 = u ^ 3 + 3 * p * u ^ 2 + c * u + b) :
    (3 * u ^ 2 + 6 * p * u + c) ^ 2 - 12 * (p + u) * y ^ 2 = -3 * (u * cubicN p c b u) := by
  unfold cubicN
  rw [he]
  linear_combination hf

private def backX (p c b u N : F) :=
  N ^ 3 - (12 * p + 9 * u) * u ^ 2 * N ^ 2 + 2 * backC p c * u ^ 4 * N +
    4 * backB p c b * u ^ 6

private def backY (p c b u N : F) :=
  (u ^ 3 - 2 * c * u - 8 * b) *
    (N ^ 3 - 2 * backC p c * u ^ 4 * N - 8 * backB p c b * u ^ 6) + 27 * (u * N) ^ 3

private theorem back_x_eq {p c b u y : F} (hf : c ^ 2 = 12 * p * b)
    (he : y ^ 2 = u ^ 3 + 3 * p * u ^ 2 + c * u + b) :
    backX p c b u (cubicN p c b u) =
      8 * y ^ 2 * numer (y ^ 2) (3 * u ^ 2 + 6 * p * u + c) (u * cubicN p c b u) := by
  unfold backX backC backB numer cubicN
  rw [he]
  linear_combination -4 * u ^ 3 * (2 * c + 12 * p * u + 9 * u ^ 2) * hf

private theorem back_y_eq {p c b u y : F} (hf : c ^ 2 = 12 * p * b)
    (he : y ^ 2 = u ^ 3 + 3 * p * u ^ 2 + c * u + b) :
    let H := 3 * u ^ 2 + 6 * p * u + c
    let D := u * cubicN p c b u
    backY p c b u (cubicN p c b u) = (12 * D * H - 64 * (y ^ 2) ^ 2) * numer (y ^ 2) H D := by
  dsimp only [backY, backC, backB, numer, cubicN]
  rw [he]
  linear_combination 8 * u ^ 2 * (24 * b ^ 2 + 20 * b * c * u - 42 * b * u ^ 3 +
    8 * c ^ 2 * u ^ 2 + 36 * c * p * u ^ 3 + 2 * c * u ^ 4 + 72 * p ^ 2 * u ^ 4 +
    54 * p * u ^ 5 + 15 * u ^ 6) * hf

namespace VeluData

variable (f : VeluData A B a d) (g : VeluData a d A B)

private theorem x_sub_pole_eq (hp : f.scale ^ 2 * g.pole = -3 * f.pole) {u : F} (hu : u ≠ 0) :
    f.scale ^ 2 * u ^ 2 * (f.X u - g.pole) = cubicN f.pole f.c f.b u := by
  unfold X vx cubicN
  have hs := f.hs
  field_simp
  linear_combination -u ^ 2 * hp

private theorem back_coeffs (hp : f.scale ^ 2 * g.pole = -3 * f.pole) :
    f.scale ^ 4 * g.c = backC f.pole f.c ∧ f.scale ^ 6 * g.b = backB f.pole f.c f.b := by
  unfold backC backB
  constructor
  · rw [g.hc]
    linear_combination 3 * (f.scale ^ 2 * g.pole - 3 * f.pole) * hp + f.ha - f.hc
  · rw [g.he]
    linear_combination ((f.scale ^ 2 * g.pole) ^ 2 - 3 * f.pole * f.scale ^ 2 * g.pole +
      9 * f.pole ^ 2 +
      f.scale ^ 4 * a) * hp - 3 * f.pole * f.ha + f.hd + 4 * f.pole * f.hc - f.he

-- Keep the two rescaling cancellations separate from the large polynomial identities.
private theorem compose_x (hp : f.scale ^ 2 * g.pole = -3 * f.pole) (hs : f.scale * g.scale = 3)
    {u v N : F} (hv : v ≠ 0) (hn : f.scale ^ 2 * u ^ 2 * v = N) :
    9 * (u * N) ^ 2 * (g.X v - (f.pole + u)) = backX f.pole f.c f.b u N := by
  have h9 : (9 : F) = f.scale ^ 2 * g.scale ^ 2 := by rw [← mul_pow, hs]; ring
  obtain ⟨hc, hb⟩ := f.back_coeffs g hp
  have he : 9 * g.X v = f.scale ^ 2 * (g.pole + vx g.c g.b v) := by
    rw [h9, X, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 g.hs)]
  unfold backX
  rw [← hb, ← hc, ← hn]
  unfold vx at he
  suffices h : 9 * (g.X v - (f.pole + u)) * v ^ 2 =
      f.scale ^ 2 * (v ^ 3 + 2 * g.c * v + 4 * g.b) - (12 * f.pole + 9 * u) * v ^ 2 by
    linear_combination f.scale ^ 4 * u ^ 6 * h
  field_simp at he
  linear_combination he + v ^ 2 * hp

private theorem compose_y (hp : f.scale ^ 2 * g.pole = -3 * f.pole) (hs : f.scale * g.scale = 3)
    {u v N : F} (y : F) (hu : u ≠ 0) (hv : v ≠ 0) (hn : f.scale ^ 2 * u ^ 2 * v = N) :
    27 * (u * N) ^ 3 * (g.Y v (f.Y u y) + y) = y * backY f.pole f.c f.b u N := by
  have h27 : (27 : F) = f.scale ^ 3 * g.scale ^ 3 := by rw [← mul_pow, hs]; ring
  have he : 27 * g.Y v (f.Y u y) = y * vy f.c f.b u * vy g.c g.b v := by
    rw [h27, Y, Y, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 3 g.hs),
      ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 3 f.hs)]
  obtain ⟨hc, hb⟩ := f.back_coeffs g hp
  unfold backY
  rw [← hb, ← hc, ← hn]
  unfold vy at he
  field_simp at he
  linear_combination f.scale ^ 6 * u ^ 6 * he

variable [DecidableEq F] [NeZero (2 : F)] [NeZero (3 : F)]

private theorem comp_map (hp : f.scale ^ 2 * g.pole = -3 * f.pole) (hs : f.scale * g.scale = 3)
    (P : (curve A B).Point) : g.map (f.map P) = 3 • P := by
  cases P with
  | zero => exact (smul_zero _).symm
  | some x y h =>
    have he := shifted_eq f.hc f.he h
    have hd := div_poly_three f.flex he
    have hx : f.pole + (x - f.pole) = x := by ring
    rw [hx] at hd
    have hh : 3 * (x - f.pole) ^ 2 + 6 * f.pole * (x - f.pole) + f.c = 3 * x ^ 2 + A := by
      rw [f.hc]; ring
    symm
    by_cases hu : x - f.pole = 0
    · rw [f.map_pole h hu]
      exact three_nsmul_flex h hh hd (by rw [hu, zero_mul])
    rw [f.map_off_pole h hu]
    have hn := f.x_sub_pole_eq g hp hu
    by_cases hv : f.X (x - f.pole) - g.pole = 0
    · rw [g.map_pole _ hv]
      exact three_nsmul_flex h hh hd (by rw [← hn, hv, mul_zero, mul_zero])
    rw [g.map_off_pole _ hv]
    have hm := mul_ne_zero (pow_ne_zero 2 f.hs) (pow_ne_zero 2 hu)
    have hN : cubicN f.pole f.c f.b (x - f.pole) ≠ 0 := hn ▸ mul_ne_zero hm hv
    apply three_nsmul_finite h _ hh hd (mul_ne_zero hu hN)
    · have hX := f.compose_x g hp hs hv hn
      rw [hx] at hX
      exact hX.trans (back_x_eq f.flex he)
    · rw [f.compose_y g hp hs y hu hv hn, back_y_eq f.flex he, mul_assoc y]

end VeluData

section
variable [CharP F Rfc9380Iso.p] {I : F}

private theorem ne_zero_of_charP (n : ℕ) [n.AtLeastTwo] (h : ¬Rfc9380Iso.p ∣ n) :
    (OfNat.ofNat n : F) ≠ 0 := by
  exact (CharP.cast_eq_zero_iff F Rfc9380Iso.p n).not.mpr h

private theorem ne_zero_of_sq_eq_neg_one (hI : I * I = -1) : I ≠ 0 ∧ 1 + I ≠ 0 := by
  constructor
  · intro h
    rw [h, zero_mul] at hI
    exact neg_ne_zero.mpr one_ne_zero hI.symm
  · intro h
    exact ne_zero_of_charP (F := F) 2 (by decide) (by linear_combination hI - (I - 1) * h)

private theorem iso_discriminant_ne_zero (hI : I * I = -1) :
    (curve (240 * I) (1012 * (1 + I))).Δ ≠ 0 := by
  have hd : (curve (240 * I) (1012 * (1 + I))).Δ = -124416 * I := by
    rw [discriminant_eq]
    linear_combination (-884736000 * I - 442430208) * hI
  rw [hd]
  exact mul_ne_zero (neg_ne_zero.mpr (ne_zero_of_charP 124416 (by decide)))
    (ne_zero_of_sq_eq_neg_one hI).1

private theorem twist_discriminant_ne_zero (hI : I * I = -1) :
    (curve 0 (4 * (1 + I))).Δ ≠ 0 := by
  have hd : (curve 0 (4 * (1 + I))).Δ = -13824 * I := by
    rw [discriminant_eq]
    linear_combination -6912 * hI
  rw [hd]
  exact mul_ne_zero (neg_ne_zero.mpr (ne_zero_of_charP 13824 (by decide)))
    (ne_zero_of_sq_eq_neg_one hI).1

-- The scaling factors are -3 forward and -1 back; their product is 3.
private def isoData (hI : I * I = -1) : VeluData (240 * I) (1012 * (1 + I)) 0 (4 * (1 + I)) where
  pole := -6 + 6 * I
  c := 24 * I
  b := 4 * (1 + I)
  scale := -3
  hs := neg_ne_zero.mpr (ne_zero_of_charP 3 (by decide))
  hb := mul_ne_zero (ne_zero_of_charP 4 (by decide)) (ne_zero_of_sq_eq_neg_one hI).2
  hc := by linear_combination -108 * hI
  he := by linear_combination (-216 * I - 792) * hI
  flex := by linear_combination 288 * hI
  ha := by ring
  hd := by linear_combination 2016 * hI
  target_disc_ne_zero := twist_discriminant_ne_zero hI

private def dualData (hI : I * I = -1) : VeluData 0 (4 * (1 + I)) (240 * I) (1012 * (1 + I)) where
  pole := 2 - 2 * I
  c := -24 * I
  b := -12 * (1 + I)
  scale := -1
  hs := neg_ne_zero.mpr one_ne_zero
  hb := mul_ne_zero (neg_ne_zero.mpr (ne_zero_of_charP 12 (by decide)))
    (ne_zero_of_sq_eq_neg_one hI).2
  hc := by linear_combination -12 * hI
  he := by linear_combination (8 * I - 24) * hI
  flex := by linear_combination 288 * hI
  ha := by ring
  hd := by linear_combination 672 * hI
  target_disc_ne_zero := iso_discriminant_ne_zero hI

variable [DecidableEq F]

-- Away from its pole, the map with the 13 constants of the RFC is the forward map.
private theorem isoMap_eq_isoData (hI : I * I = -1) (x y : F) (hx : x - (-6 + 6 * I) ≠ 0) :
    Rfc9380Iso.isoMap I (x, y) = some ((isoData hI).X (x - (-6 + 6 * I)),
      (isoData hI).Y (x - (-6 + 6 * I)) y) := by
  have hn : (9 : F) ≠ 0 := ne_zero_of_charP 9 (by decide)
  have ht : (27 : F) ≠ 0 := ne_zero_of_charP 27 (by decide)
  have e : x + 6 - 6 * I = x - (-6 + 6 * I) := by ring
  have ex : Rfc9380Iso.xNum I x =
      (x * (x - (-6 + 6 * I)) ^ 2 + 2 * (24 * I) * (x - (-6 + 6 * I)) +
        4 * (4 * (1 + I))) / 9 := by
    rw [eq_div_iff hn, mul_comm, Rfc9380Iso.nine_mul_xNum]
    linear_combination (288 - 36 * x) * hI
  have ey : Rfc9380Iso.yNum I x =
      -((x - (-6 + 6 * I)) ^ 3 - 2 * (24 * I) * (x - (-6 + 6 * I)) -
        8 * (4 * (1 + I))) / 27 := by
    rw [eq_div_iff ht, mul_comm, Rfc9380Iso.twentySeven_mul_yNum]
    linear_combination (-216 * I + 108 * x + 936) * hI
  simp only [Rfc9380Iso.isoMap, Rfc9380Iso.xDen_eq hI, Rfc9380Iso.yDen_eq hI, e, ex, ey,
    pow_ne_zero 2 hx, pow_ne_zero 3 hx, or_self, ↓reduceIte,
    Option.some.injEq, Prod.mk.injEq, VeluData.X, VeluData.Y, isoData, vx, vy]
  rw [show (-3 : F) ^ 2 = 9 by ring, show (-3 : F) ^ 3 = -27 by ring]
  generalize hu : x - (-6 + 6 * I) = u at hx ⊢
  constructor
  · field_simp
    linear_combination u ^ 2 * hu
  · field_simp

private theorem isoMap_agreement (hI : I * I = -1) (x y : F)
    (h : (curve (240 * I) (1012 * (1 + I))).Nonsingular x y) :
    (Rfc9380Iso.isoMap I (x, y) = none → (isoData hI).map (.some x y h) = 0) ∧
    (∀ a b : F, Rfc9380Iso.isoMap I (x, y) = some (a, b) →
      ∃ k : (curve 0 (4 * (1 + I))).Nonsingular a b,
        (isoData hI).map (.some x y h) = .some a b k) := by
  constructor
  · intro he
    exact (isoData hI).map_pole h (sub_eq_zero.mpr ((Rfc9380Iso.isoMap_eq_none_iff hI x y).mp he))
  intro a b he
  have hx : x - (-6 + 6 * I) ≠ 0 := by
    intro hx
    rw [(Rfc9380Iso.isoMap_eq_none_iff hI x y).mpr (sub_eq_zero.mp hx)] at he
    contradiction
  rw [isoMap_eq_isoData hI x y hx, Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨_, (isoData hI).map_off_pole h hx⟩

end

namespace VeluData
variable [DecidableEq F] [NeZero (2 : F)] (f : VeluData A B a d)

private theorem map_eq_zero_iff (P : (curve A B).Point) : f.hom P = 0 ↔
    P = 0 ∨ ∃ (y : F) (h : (curve A B).Nonsingular f.pole y),
      y ^ 2 = f.b ∧ P = .some f.pole y h := by
  constructor
  · intro hz
    cases P with
    | zero => exact Or.inl rfl
    | some x y h =>
      change f.map (.some x y h) = 0 at hz
      by_cases hx : x - f.pole = 0
      · have he := sub_eq_zero.mp hx
        subst x
        exact Or.inr ⟨y, h, (curve_eq h).trans f.he.symm, rfl⟩
      rw [f.map_off_pole h hx] at hz
      exact (Point.some_ne_zero _ hz).elim
  rintro (rfl | ⟨y, h, _, rfl⟩)
  · exact map_zero _
  · exact f.map_pole h (sub_self _)

private theorem map_injective (hn : ¬IsSquare f.b) : Function.Injective f.hom := by
  apply (injective_iff_map_eq_zero f.hom).mpr
  intro P h
  rcases (f.map_eq_zero_iff P).mp h with e | ⟨y, _, hy, _⟩
  · exact e
  · exact (hn ⟨y, hy.symm.trans (pow_two y)⟩).elim

private theorem card_ker_eq_one (hn : ¬IsSquare f.b) : Nat.card f.hom.ker = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨0, fun P => Subtype.ext (f.map_injective hn ?_)⟩
  exact P.property.trans (map_zero f.hom).symm

private theorem card_ker_eq_three (hd : (curve A B).Δ ≠ 0) (hs : IsSquare f.b) :
    Nat.card f.hom.ker = 3 := by
  obtain ⟨y, hy⟩ := hs
  have he : y ^ 2 = f.b := (pow_two y).trans hy.symm
  have hj : (-y) ^ 2 = f.b := (neg_sq y).trans he
  have hn : y ≠ 0 := fun e => f.hb (by rw [hy, e, zero_mul])
  have hne : y ≠ -y := fun e => mul_ne_zero two_ne_zero hn (by linear_combination e)
  have h := nonsingular_of_disc_ne_zero hd (he.trans f.he)
  have j := nonsingular_of_disc_ne_zero hd (hj.trans f.he)
  change {P | f.hom P = 0}.ncard = 3
  refine Set.ncard_eq_three.mpr ⟨0, .some f.pole y h, .some f.pole (-y) j,
    (Point.some_ne_zero h).symm, (Point.some_ne_zero j).symm, ?_, ?_⟩
  · exact fun e => hne (Point.some.inj e).2
  ext P
  simp only [Set.mem_ofPred_eq, f.map_eq_zero_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  apply or_congr_right
  constructor
  · rintro ⟨z, k, hz, rfl⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hz.trans he.symm) with e | e
    · exact Or.inl (some_congr rfl e _ _)
    · exact Or.inr (some_congr rfl e _ _)
  rintro (rfl | rfl)
  · exact ⟨y, h, he, rfl⟩
  · exact ⟨-y, j, hj, rfl⟩

private theorem fiber_card_le (hd : (curve A B).Δ ≠ 0) (Q : (curve a d).Point) :
    Finite {P // f.hom P = Q} ∧ Nat.card {P // f.hom P = Q} ≤ 3 := by
  by_cases hh : ∃ P, f.hom P = Q
  · obtain ⟨P, rfl⟩ := hh
    have he : Nat.card {R // f.hom R = f.hom P} = Nat.card f.hom.ker :=
      Nat.card_congr (f.hom.fiberEquivKer P)
    have hk : Nat.card f.hom.ker = 1 ∨ Nat.card f.hom.ker = 3 := by
      by_cases hs : IsSquare f.b
      · exact Or.inr (f.card_ker_eq_three hd hs)
      exact Or.inl (f.card_ker_eq_one hs)
    exact ⟨Nat.finite_of_card_ne_zero (by omega), by omega⟩
  have hempty : IsEmpty {P // f.hom P = Q} := ⟨fun P => hh ⟨P.val, P.property⟩⟩
  exact ⟨inferInstance, (Nat.card_eq_zero.mpr (Or.inl hempty)).le.trans (Nat.zero_le _)⟩

end VeluData

end

public section

/-- The curve `E' : y^2 = x^3 + 240 I x + 1012 (1 + I)` of RFC 9380 §8.8.2. -/
abbrev isoCurve {F : Type*} [Field F] (I : F) : WeierstrassCurve.Affine F :=
  curve (240 * I) (1012 * (1 + I))

/-- The curve `E : y^2 = x^3 + 4 (1 + I)` of `G2`, RFC 9380 §8.8.2. -/
abbrev twistCurve {F : Type*} [Field F] (I : F) : WeierstrassCurve.Affine F :=
  curve 0 (4 * (1 + I))

section PublicAPI

variable {F : Type*} [Field F] [CharP F Rfc9380Iso.p]

private theorem neZero_two : NeZero (2 : F) := ⟨ne_zero_of_charP 2 (by decide)⟩

private theorem neZero_three : NeZero (3 : F) := ⟨ne_zero_of_charP 3 (by decide)⟩

attribute [local instance] neZero_two neZero_three

variable [DecidableEq F] {I : F}

/-- The 3-isogeny of RFC 9380 Appendix E.3, as a group homomorphism from `E'` to `E`. -/
def isoHom (hI : I * I = -1) : (isoCurve I).Point →+ (twistCurve I).Point :=
  (isoData hI).hom

/-- A group homomorphism from `E` to `E'` whose composition with the 3-isogeny is tripling. -/
def dualHom (hI : I * I = -1) : (twistCurve I).Point →+ (isoCurve I).Point :=
  (dualData hI).hom

/-- Where the formula of Appendix E.3 gives no point, the homomorphism gives the identity. -/
theorem isoHom_eq_zero_of_isoMap_eq_none (hI : I * I = -1) {x y : F}
    (h : (isoCurve I).Nonsingular x y) (hpole : isoMap I (x, y) = none) :
    isoHom hI (.some x y h) = 0 :=
  (isoMap_agreement hI x y h).1 hpole

/-- Where the formula of Appendix E.3 gives a point, the homomorphism gives the same point. -/
theorem isoHom_eq_some_of_isoMap_eq_some (hI : I * I = -1) {x y a b : F}
    (h : (isoCurve I).Nonsingular x y) (hsome : isoMap I (x, y) = some (a, b)) :
    ∃ hE : (twistCurve I).Nonsingular a b, isoHom hI (.some x y h) = .some a b hE :=
  (isoMap_agreement hI x y h).2 a b hsome

/-- A point is in the kernel exactly when it is `0` or a point of `E'` above `x' = -6 + 6 I`.

Such a point has `y'^2 = 4 (1 + I)`. -/
theorem isoHom_eq_zero_iff (hI : I * I = -1) (P : (isoCurve I).Point) :
    isoHom hI P = 0 ↔
      P = 0 ∨ ∃ (y : F) (h : (isoCurve I).Nonsingular (-6 + 6 * I) y),
        y * y = 4 * (1 + I) ∧ P = .some (-6 + 6 * I) y h := by
  rw [isoHom, (isoData hI).map_eq_zero_iff P]
  refine or_congr_right (exists_congr fun y => exists_congr fun h => and_congr_left fun _ => ?_)
  dsimp only [isoData]
  constructor <;> intro hy <;> linear_combination hy

/-- When `4 (1 + I)` is a square in the field, the kernel has 3 points of the field. -/
theorem card_ker_isoHom_of_isSquare (hI : I * I = -1) (hs : IsSquare (4 * (1 + I))) :
    Nat.card (isoHom hI).ker = 3 :=
  (isoData hI).card_ker_eq_three (iso_discriminant_ne_zero hI) hs

/-- When `4 (1 + I)` is not a square in the field, as in `Fp2`, the homomorphism is injective. -/
theorem isoHom_injective (hI : I * I = -1) (hn : ¬IsSquare (4 * (1 + I))) :
    Function.Injective (isoHom hI) :=
  (isoData hI).map_injective hn

/-- Every fiber of the 3-isogeny has at most 3 points of the field. -/
theorem encard_fiber_isoHom_le (hI : I * I = -1) (Q : (twistCurve I).Point) :
    {P | isoHom hI P = Q}.encard ≤ 3 := by
  obtain ⟨hfin, hcard⟩ := (isoData hI).fiber_card_le (iso_discriminant_ne_zero hI) Q
  have hS : {P | isoHom hI P = Q}.Finite := Set.finite_coe_iff.mp hfin
  rw [← hS.cast_ncard_eq, ← Nat.card_coe_set_eq]
  exact_mod_cast hcard

/-- The second homomorphism sends a point of `E` above `x = 2 - 2 I` to the identity. -/
theorem dualHom_some_eq_zero (hI : I * I = -1) {y : F}
    (h : (twistCurve I).Nonsingular (2 - 2 * I) y) : dualHom hI (.some (2 - 2 * I) y h) = 0 :=
  (dualData hI).map_pole h (sub_self _)

/-- Away from `x = 2 - 2 I`, the second homomorphism is a rational map with these coordinates. -/
theorem dualHom_some_eq_some (hI : I * I = -1) {x y : F}
    (h : (twistCurve I).Nonsingular x y) (hx : x ≠ 2 - 2 * I) :
    ∃ hE : (isoCurve I).Nonsingular
        (x - 48 * I / (x - (2 - 2 * I)) - 48 * (1 + I) / (x - (2 - 2 * I)) ^ 2)
        (-y * (1 + 48 * I / (x - (2 - 2 * I)) ^ 2 + 96 * (1 + I) / (x - (2 - 2 * I)) ^ 3)),
      dualHom hI (.some x y h) = .some _ _ hE := by
  have hu : x - (dualData hI).pole ≠ 0 := sub_ne_zero.mpr hx
  have hX : (2 - 2 * I + vx (-24 * I) (-12 * (1 + I)) (x - (2 - 2 * I))) / (-1) ^ 2 =
      x - 48 * I / (x - (2 - 2 * I)) - 48 * (1 + I) / (x - (2 - 2 * I)) ^ 2 := by
    unfold vx; ring
  have hY : y * vy (-24 * I) (-12 * (1 + I)) (x - (2 - 2 * I)) / (-1) ^ 3 =
      -y * (1 + 48 * I / (x - (2 - 2 * I)) ^ 2 + 96 * (1 + I) / (x - (2 - 2 * I)) ^ 3) := by
    unfold vy; ring
  rw [← hX, ← hY]
  exact ⟨(dualData hI).map_nonsingular h hu, (dualData hI).map_off_pole h hu⟩

/-- A point is in the kernel of the second homomorphism exactly when it is `0` or above `2 - 2 I`.

Such a point has `y^2 = -12 (1 + I)`. -/
theorem dualHom_eq_zero_iff (hI : I * I = -1) (Q : (twistCurve I).Point) :
    dualHom hI Q = 0 ↔
      Q = 0 ∨ ∃ (y : F) (h : (twistCurve I).Nonsingular (2 - 2 * I) y),
        y * y = -12 * (1 + I) ∧ Q = .some (2 - 2 * I) y h := by
  rw [dualHom, (dualData hI).map_eq_zero_iff Q]
  refine or_congr_right (exists_congr fun y => exists_congr fun h => and_congr_left fun _ => ?_)
  dsimp only [dualData]
  constructor <;> intro hy <;> linear_combination hy

/-- The second homomorphism after the 3-isogeny is tripling on `E'`. -/
theorem dualHom_comp_isoHom (hI : I * I = -1) (P : (isoCurve I).Point) :
    dualHom hI (isoHom hI P) = 3 • P :=
  (isoData hI).comp_map (dualData hI)
    (by dsimp only [isoData, dualData]; ring) (by dsimp only [isoData, dualData]; ring) P

/-- The 3-isogeny after the second homomorphism is tripling on `E`. -/
theorem isoHom_comp_dualHom (hI : I * I = -1) (Q : (twistCurve I).Point) :
    isoHom hI (dualHom hI Q) = 3 • Q :=
  (dualData hI).comp_map (isoData hI)
    (by dsimp only [isoData, dualData]; ring) (by dsimp only [isoData, dualData]; ring) Q

end PublicAPI

end

end EthLib.Cryptography.Models.Rfc9380Iso
