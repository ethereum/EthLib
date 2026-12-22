module

public import EthLib.Cryptography.Proofs.Models.Rfc9380Iso
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Group homomorphism, dual, and degree of the RFC 9380 G2 3-isogeny

Over a field of characteristic `p` with `I^2 = -1`, the [RFC 9380][iso] map is a homomorphism.

An explicit dual 3-isogeny composes with it to tripling in both directions.

Every fiber has at most three points, and the rational kernel has size three or one.

[iso]: https://www.rfc-editor.org/rfc/rfc9380#appendix-E.3
-/

namespace EthLib.Cryptography.Models.Rfc9380Iso

open EthLib.Cryptography.Models

section

open WeierstrassCurve.Affine

variable {F : Type} [Field F] {A B a d : F}

private def short (A B : F) : WeierstrassCurve.Affine F :=
  ⟨0, 0, 0, A, B⟩

private theorem eqn {x y : F} (h : (short A B).Nonsingular x y) :
    y ^ 2 = x ^ 3 + A * x + B := by
  simpa only [equation_iff, short, zero_mul, add_zero] using h.1

private theorem disc (A B : F) :
    (short A B).Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, short]
  ring

-- At a singular point A and B can be eliminated directly, in short coordinates.
private theorem smooth (h : (short A B).Δ ≠ 0) {x y : F}
    (e : y ^ 2 = x ^ 3 + A * x + B) : (short A B).Nonsingular x y := by
  rw [nonsingular_iff, equation_iff]
  simp only [short, zero_mul, mul_zero, add_zero, sub_zero]
  refine ⟨e, or_iff_not_imp_left.mpr ?_⟩
  intro hx hy
  have ha : A = -3 * x ^ 2 := by linear_combination -(not_not.mp hx)
  have hb : B = y ^ 2 + 2 * x ^ 3 := by rw [ha] at e; linear_combination -e
  apply h
  rw [disc, ha, hb]
  linear_combination -216 * y * (y ^ 2 + 4 * x ^ 3) * hy

private theorem negYshort (A B x y : F) : (short A B).negY x y = -y := by
  simp only [negY, short, zero_mul, sub_zero]

private theorem samePoint {x y z w : F} {h : (short A B).Nonsingular x y}
    {k : (short A B).Nonsingular z w} (hx : x = z) (hy : y = w) :
    Point.some x y h = .some z w k := by
  subst z w
  rfl

private theorem opposite {x y z w : F} {h : (short A B).Nonsingular x y}
    {k : (short A B).Nonsingular z w} (hx : x = z) (hy : y = -w) :
    Point.some x y h = -Point.some z w k := by
  rw [Point.neg_some]
  exact samePoint hx (hy.trans (negYshort A B z w).symm)

-- At the pole p write u = x - p. The shifted cubic has coefficients 3p, c, b.
--
-- The flex condition c^2 = 12pb is the only torsion identity needed for the map.
private structure Step (A B a d : F) where
  p : F
  c : F
  b : F
  s : F
  hs : s ≠ 0
  hb : b ≠ 0
  hc : c = 3 * p ^ 2 + A
  he : b = p ^ 3 + A * p + B
  flex : c ^ 2 = 12 * p * b
  ha : s ^ 4 * a = A - 10 * c
  hd : s ^ 6 * d = B - 14 * (p * c + 2 * b)
  good : (short a d).Δ ≠ 0

private def vx (c b u : F) := u + 2 * c / u + 4 * b / u ^ 2
private def vy (c b u : F) := 1 - 2 * c / u ^ 2 - 8 * b / u ^ 3

private theorem shifted {p c b x y : F} (hc : c = 3 * p ^ 2 + A)
    (he : b = p ^ 3 + A * p + B) (h : (short A B).Nonsingular x y) :
    y ^ 2 = (x - p) ^ 3 + 3 * p * (x - p) ^ 2 + c * (x - p) + b := by
  rw [eqn h, hc, he]
  ring

private theorem veluEq {p c b u : F} (hf : c ^ 2 = 12 * p * b) (hu : u ≠ 0) :
    (u ^ 3 + 3 * p * u ^ 2 + c * u + b) * vy c b u ^ 2 =
      vx c b u ^ 3 + 3 * p * vx c b u ^ 2 - 9 * c * vx c b u - 24 * p * c - 27 * b := by
  unfold vx vy
  field_simp
  linear_combination 2 * u ^ 2 * (-6 * b - 2 * c * u + 3 * u ^ 3) * hf

namespace Step

variable (f : Step A B a d)

private def X (u : F) := (f.p + vx f.c f.b u) / f.s ^ 2
private def Y (u y : F) := y * vy f.c f.b u / f.s ^ 3

private theorem lands {x y : F} (h : (short A B).Nonsingular x y) (hu : x - f.p ≠ 0) :
    (short a d).Nonsingular (f.X (x - f.p)) (f.Y (x - f.p) y) := by
  apply smooth f.good
  unfold X Y
  have hs := f.hs
  field_simp
  rw [shifted f.hc f.he h]
  generalize x - f.p = u at hu ⊢
  linear_combination veluEq f.flex hu - (f.p + vx f.c f.b u) * f.ha - f.hd +
    vx f.c f.b u * f.hc + f.he

variable [DecidableEq F]

private def send : (short A B).Point → (short a d).Point
  | .zero => 0
  | .some x _ h => if hu : x - f.p = 0 then 0 else .some _ _ (f.lands h hu)

private theorem pole {x y : F} (h : (short A B).Nonsingular x y) (hu : x - f.p = 0) :
    f.send (.some x y h) = 0 := by
  rw [send, dite_eq_left hu]

private theorem off {x y : F} (h : (short A B).Nonsingular x y) (hu : x - f.p ≠ 0) :
    f.send (.some x y h) = .some _ _ (f.lands h hu) := by
  rw [send, dite_eq_right hu]

private theorem neg (P : (short A B).Point) : f.send (-P) = -f.send P := by
  cases P with
  | zero => rfl
  | some x y h =>
    rw [Point.neg_some]
    by_cases hu : x - f.p = 0
    · rw [f.pole _ hu, f.pole _ hu, neg_zero]
    rw [f.off _ hu, f.off _ hu]
    apply opposite rfl
    rw [negYshort, Y, Y]
    ring

end Step

section
variable [DecidableEq F] {x y z t w r : F}

-- A divided difference of the cubic covers both a chord and a tangent.
private theorem chord (h : (short A B).Nonsingular x y) (k : (short A B).Nonsingular z t)
    (hn : ¬(x = z ∧ y = (short A B).negY z t)) :
    let l := (short A B).slope x z y t
    l * (x - z) = y - t ∧ l * (y + t) = x ^ 2 + x * z + z ^ 2 + A := by
  dsimp only
  by_cases hx : x = z
  · have hy := fun he => hn ⟨hx, he⟩
    have ht := Y_eq_of_Y_ne h.1 k.1 hx hy
    rw [slope_of_Y_ne hx hy]
    subst z t
    rw [negYshort, sub_neg_eq_add] at *
    simp only [short, zero_mul, add_zero, sub_zero, sub_self, mul_zero, true_and]
    rw [div_mul_cancel₀ _ (by rw [← sub_neg_eq_add]; exact sub_ne_zero.mpr hy)]
    ring
  rw [slope_of_X_ne hx]
  have h1 := div_mul_cancel₀ (y - t) (sub_ne_zero.mpr hx)
  refine ⟨h1, mul_right_cancel₀ (sub_ne_zero.mpr hx) ?_⟩
  linear_combination (y + t) * h1 + eqn h - eqn k

private theorem slopeLine (h : (short A B).Nonsingular x y) {l : F}
    (h1 : l * (x - z) = y - t) (h2 : l * (y + t) = x ^ 2 + x * z + z ^ 2 + A) :
    ¬(x = z ∧ y = (short A B).negY z t) ∧ (short A B).slope x z y t = l := by
  by_cases hx : x = z
  · subst z
    have ht : y = t := sub_eq_zero.mp (by rw [← h1, sub_self, mul_zero])
    subst t
    have hn : y ≠ (short A B).negY x y := by
      intro hy
      rw [negYshort] at hy
      have he : y + y = 0 := by linear_combination hy
      rw [he, mul_zero] at h2
      have hd := ((nonsingular_iff _ _).mp h).2
      simp only [short, zero_mul, sub_zero] at hd
      exact (hd.resolve_right (not_not.mpr hy)) (by linear_combination h2)
    refine ⟨fun he => hn he.2, ?_⟩
    rw [slope_of_Y_ne rfl hn, div_eq_iff (sub_ne_zero.mpr hn), negYshort]
    simp only [short, zero_mul, sub_zero]
    linear_combination -h2
  exact ⟨fun he => hx he.1, by rw [slope_of_X_ne hx, div_eq_iff (sub_ne_zero.mpr hx), h1]⟩

private theorem threeLine (h : (short A B).Nonsingular x y)
    (k : (short A B).Nonsingular z t) (j : (short A B).Nonsingular w r) {l : F}
    (h1 : l * (x - z) = y - t) (h2 : l * (y + t) = x ^ 2 + x * z + z ^ 2 + A)
    (h3 : x + z + w = l ^ 2) (h4 : l * (w - x) = r - y) :
    Point.some x y h + Point.some z t k + Point.some w r j = 0 := by
  obtain ⟨hn, hl⟩ := slopeLine h h1 h2
  rw [Point.add_some hn, add_eq_zero_iff_eq_neg]
  apply opposite
  · rw [addX, hl]
    simp only [short, zero_mul, add_zero, sub_zero]
    linear_combination -h3
  · rw [addY, negYshort, negAddY, addX, hl]
    simp only [short, zero_mul, add_zero, sub_zero]
    linear_combination l * h3 - h4

-- Unscale the image coordinates and apply the two symmetric sums of the line cubic.
private theorem scaledLine
    -- Three nonsingular points on the target curve.
    (h : (short A B).Nonsingular x y) (k : (short A B).Nonsingular z t)
    (j : (short A B).Nonsingular w r)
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
  apply threeLine h k j (l := l / s)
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
private theorem vieta {x z w y t p b c l m : F}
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

private theorem imageY {p c b u y l m : F} (hf : c ^ 2 = 12 * p * b)
    (he : y ^ 2 = u ^ 3 + 3 * p * u ^ 2 + c * u + b) (hy : y = l * u + m)
    (hu : u ≠ 0) (ht : m ^ 2 - b ≠ 0) :
    y * vy c b u = newSlope c b l m * vx c b u + newConst p c b l m := by
  subst y
  unfold vy vx newConst newSlope
  field_simp
  linear_combination 2 * (2 * b * l * u - 4 * b * m - c * m * u) * he + 2 * m * u ^ 2 * hf

private theorem reciprocal {u v w S R T : F} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hs : u + v + w = S) (hr : u * v + u * w + v * w = R) (ht : u * v * w = T) :
    u⁻¹ + v⁻¹ + w⁻¹ = R / T ∧ u⁻¹ * v⁻¹ + u⁻¹ * w⁻¹ + v⁻¹ * w⁻¹ = S / T ∧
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

private theorem asQuad {c b u v w S R T : F} (hu : u ≠ 0)
    (hs : u + v + w = S) (hr : u * v + u * w + v * w = R) (ht : u * v * w = T) :
    vx c b u = quad S (2 * c - R) (T + 4 * b) u⁻¹ := by
  subst S R T
  unfold vx quad
  field_simp
  ring

private theorem symmetric (S i j x y z : F) :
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

private theorem newSums {p c b l m : F}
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

private theorem imageX {p c b u v w l m : F} (hf : c ^ 2 = 12 * p * b)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (ht : m ^ 2 - b ≠ 0)
    (hs : u + v + w = l ^ 2 - 3 * p)
    (hr : u * v + u * w + v * w = c - 2 * l * m) (hg : u * v * w = m ^ 2 - b) :
    vx c b u + vx c b v + vx c b w = newSlope c b l m ^ 2 - 3 * p ∧
    vx c b u * vx c b v + vx c b u * vx c b w + vx c b v * vx c b w =
      -9 * c - 2 * newSlope c b l m * newConst p c b l m := by
  obtain ⟨h1, h2, h3⟩ := reciprocal hu hv hw hs hr hg
  rw [asQuad hu hs hr hg, asQuad hv (v := w) (w := u) (by linear_combination hs :
        v + w + u = l ^ 2 - 3 * p) (by linear_combination hr :
        v * w + v * u + w * u = c - 2 * l * m) (by linear_combination hg :
        v * w * u = m ^ 2 - b), asQuad hw (v := u) (w := v) (by linear_combination hs :
        w + u + v = l ^ 2 - 3 * p) (by linear_combination hr :
        w * u + w * v + u * v = c - 2 * l * m) (by linear_combination hg :
        w * u * v = m ^ 2 - b)]
  have h := symmetric (l ^ 2 - 3 * p) (2 * c - (c - 2 * l * m))
    (m ^ 2 - b + 4 * b) u⁻¹ v⁻¹ w⁻¹
  dsimp only at h
  rw [h1, h2, h3] at h
  exact ⟨h.1.trans (newSums (l := l) hf ht).1, h.2.trans (newSums (l := l) hf ht).2⟩

-- A line through the pole either meets it three times or has two other intersections.
--
-- In the latter case the two finite images have equal X and opposite Y.
private theorem polePair {p c b l m u v : F} (hf : c ^ 2 = 12 * p * b)
    (hu : u ≠ 0) (hv : v ≠ 0) (hs : u + v = l ^ 2 - 3 * p)
    (hr : u * v = c - 2 * l * m) (hb : m ^ 2 = b) :
    vx c b u = vx c b v ∧ (l * u + m) * vy c b u = -((l * v + m) * vy c b v) := by
  subst b
  have hi : (u * v) ^ 2 - 2 * c * (u * v) - 4 * m ^ 2 * (u + v) = 0 := by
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
    linear_combination (u - v) * hi
  · field_simp
    linear_combination hj

namespace Step

variable [DecidableEq F] (f : Step A B a d) {x y z t w r l m : F}

private theorem regular
    -- Three collinear nonsingular points on the source curve.
    (h : (short A B).Nonsingular x y) (k : (short A B).Nonsingular z t)
    (j : (short A B).Nonsingular w r)
    -- All three lie on the line `y = l (x - p) + m`.
    (hy : y = l * (x - f.p) + m) (ht : t = l * (z - f.p) + m) (hr : r = l * (w - f.p) + m)
    -- Sum of the three shifted abscissas.
    (hs : x - f.p + (z - f.p) + (w - f.p) = l ^ 2 - 3 * f.p)
    -- Pairwise product sum of the three shifted abscissas.
    (hp : (x - f.p) * (z - f.p) + (x - f.p) * (w - f.p) +
      (z - f.p) * (w - f.p) = f.c - 2 * l * m)
    -- Product of the three shifted abscissas.
    (hg : (x - f.p) * (z - f.p) * (w - f.p) = m ^ 2 - f.b)
    -- The line avoids the pole.
    (hn : m ^ 2 - f.b ≠ 0) :
    -- The three image points sum to zero.
    f.send (.some x y h) + f.send (.some z t k) + f.send (.some w r j) = 0 := by
  have hu : x - f.p ≠ 0 := fun e => hn (by rw [← hg, e, zero_mul, zero_mul])
  have hv : z - f.p ≠ 0 := fun e => hn (by rw [← hg, e, mul_zero, zero_mul])
  have hw : w - f.p ≠ 0 := fun e => hn (by rw [← hg, e, mul_zero])
  rw [f.off h hu, f.off k hv, f.off j hw]
  obtain ⟨h1, h2⟩ := imageX f.flex hu hv hw hn hs hp hg
  have h3 : -9 * f.c = 3 * f.p ^ 2 + f.s ^ 4 * a := by rw [f.ha]; linear_combination f.hc
  rw [h3] at h2
  refine scaledLine _ _ _ f.hs ?_ ?_ ?_ ?_ ?_ ?_ h1 h2
  · exact mul_div_cancel₀ _ (pow_ne_zero 2 f.hs)
  · exact mul_div_cancel₀ _ (pow_ne_zero 2 f.hs)
  · exact mul_div_cancel₀ _ (pow_ne_zero 2 f.hs)
  · rw [Y, mul_div_cancel₀ _ (pow_ne_zero 3 f.hs)]
    exact imageY f.flex (shifted f.hc f.he h) hy hu hn
  · rw [Y, mul_div_cancel₀ _ (pow_ne_zero 3 f.hs)]
    exact imageY f.flex (shifted f.hc f.he k) ht hv hn
  · rw [Y, mul_div_cancel₀ _ (pow_ne_zero 3 f.hs)]
    exact imageY f.flex (shifted f.hc f.he j) hr hw hn

variable [NeZero (2 : F)]

private theorem exceptional (h : (short A B).Nonsingular x y) (k : (short A B).Nonsingular z t)
    (hy : y = l * (x - f.p) + m) (ht : t = l * (z - f.p) + m)
    (hs : x - f.p + (z - f.p) = l ^ 2 - 3 * f.p)
    (hp : (x - f.p) * (z - f.p) = f.c - 2 * l * m) (hm : m ^ 2 = f.b) :
    f.send (.some x y h) + f.send (.some z t k) = 0 := by
  by_cases hn : f.c - 2 * l * m = 0
  · have hs0 : l ^ 2 - 3 * f.p = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (two_ne_zero (α := F))) f.hb)
      rw [mul_zero]
      linear_combination f.flex - (f.c + 2 * l * m) * hn - 4 * l ^ 2 * hm
    rw [hs0] at hs
    rw [hn] at hp
    have hx : x - f.p = 0 := by
      rcases mul_eq_zero.mp hp with e | e
      · exact e
      · rwa [e, add_zero] at hs
    rw [hx, zero_add] at hs
    rw [f.pole h hx, f.pole k hs, add_zero]
  have hu : x - f.p ≠ 0 := fun e => hn (by rw [← hp, e, zero_mul])
  have hv : z - f.p ≠ 0 := fun e => hn (by rw [← hp, e, mul_zero])
  obtain ⟨h1, h2⟩ := polePair f.flex hu hv hs hp hm
  rw [f.off h hu, f.off k hv, add_eq_zero_iff_eq_neg]
  apply opposite
  · rw [X, X, h1]
  · rw [Y, Y, hy, ht, h2, neg_div]

private theorem triangle (h : (short A B).Nonsingular x y)
    (k : (short A B).Nonsingular z t) (j : (short A B).Nonsingular w r)
    (h1 : l * (x - z) = y - t) (h2 : l * (y + t) = x ^ 2 + x * z + z ^ 2 + A)
    (hw : w = l ^ 2 - x - z) (hr : r = l * (w - x) + y) :
    f.send (.some x y h) + f.send (.some z t k) + f.send (.some w r j) = 0 := by
  let m := y - l * (x - f.p)
  have hy : y = l * (x - f.p) + m := by unfold m; ring
  have ht : t = l * (z - f.p) + m := by unfold m; linear_combination h1
  have hw' : r = l * (w - f.p) + m := by unfold m; rw [hr]; ring
  obtain ⟨hs, hp, hg⟩ := vieta f.hc f.he (eqn h) h2 hy ht hw
  by_cases hm : m ^ 2 - f.b = 0
  · rw [hm] at hg
    have hb := sub_eq_zero.mp hm
    rcases mul_eq_zero.mp hg with huv | e
    · rcases mul_eq_zero.mp huv with e | e
      · rw [f.pole h e, zero_add]
        rw [e, zero_add] at hs
        rw [e, zero_mul, zero_mul, zero_add, zero_add] at hp
        exact f.exceptional k j ht hw' hs hp hb
      rw [f.pole k e, add_zero]
      rw [e, add_zero] at hs
      rw [e, mul_zero, zero_mul, zero_add, add_zero] at hp
      exact f.exceptional h j hy hw' hs hp hb
    rw [f.pole j e, add_zero]
    rw [e, add_zero] at hs
    rw [e, mul_zero, mul_zero, add_zero, add_zero] at hp
    exact f.exceptional h k hy ht hs hp hb
  exact f.regular h k j hy ht hw' hs hp hg hm

private theorem add (P Q : (short A B).Point) : f.send (P + Q) = f.send P + f.send Q := by
  cases P with
  | zero => exact (zero_add _).symm
  | some x y h =>
    cases Q with
    | zero => exact (add_zero _).symm
    | some z t k =>
      by_cases hn : x = z ∧ y = (short A B).negY z t
      · have he : Point.some x y h = -Point.some z t k :=
          opposite hn.1 (hn.2.trans (negYshort A B z t))
        rw [he, neg_add_cancel, f.neg, neg_add_cancel]
        rfl
      have he : Point.some x y h + Point.some z t k =
          -Point.some _ _ (nonsingular_negAdd h k hn) := Point.add_some hn
      rw [he, f.neg, eq_comm, ← add_eq_zero_iff_eq_neg]
      obtain ⟨h1, h2⟩ := chord h k hn
      apply f.triangle h k _ h1 h2 _ rfl
      simp only [addX, short, zero_mul, add_zero, sub_zero]

private def hom : (short A B).Point →+ (short a d).Point where
  toFun := f.send
  map_zero' := rfl
  map_add' := f.add

end Step

-- A denominator-free specification of tripling. D vanishes at a flex.
private def numer (g H D : F) := 8 * g ^ 2 - 3 * D * H

section
variable [NeZero (3 : F)] {x y z t H D : F}

private theorem threePow (n : ℕ) : (3 : F) ^ n ≠ 0 := pow_ne_zero n three_ne_zero

private theorem nzNine : (9 : F) ≠ 0 := by
  rw [show (9 : F) = 3 ^ 2 by ring]
  exact threePow 2

private theorem nzTwentySeven : (27 : F) ≠ 0 := by
  rw [show (27 : F) = 3 ^ 3 by ring]
  exact threePow 3

variable [NeZero (2 : F)]

-- l is the tangent slope, k the slope from the point to its double.
private theorem chordThird {l k : F} (hy : y ≠ 0) (hd : D ≠ 0) (hl : 2 * y * l = H)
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
    apply mul_left_cancel₀ (nzNine (F := F))
    linear_combination -9 * D ^ 2 * (z - x) * he - (16 * y ^ 4 - 3 * D * H) * hz -
      2 * y * ht

variable [DecidableEq F]

omit [NeZero (3 : F)] in
private theorem doubleData (h : (short A B).Nonsingular x y) (hy : y ≠ 0)
    (hh : H = 3 * x ^ 2 + A) (hd : H ^ 2 - 12 * x * y ^ 2 = -3 * D) :
    ∃ (l u v : F) (j : (short A B).Nonsingular u v),
      Point.some x y h + Point.some x y h = .some u v j ∧ 2 * y * l = H ∧
      u = l ^ 2 - x - x ∧ v = -(l * (u - x) + y) ∧ 4 * y ^ 2 * (x - u) = 3 * D := by
  have hn : y ≠ (short A B).negY x y := by
    rw [negYshort]
    intro he
    exact mul_ne_zero two_ne_zero hy (by linear_combination he)
  let l := (short A B).slope x x y y
  have hl : 2 * y * l = H := by
    have he := (chord h h (fun e => hn e.2)).2
    unfold l
    linear_combination he - hh
  refine ⟨l, _, _, _, Point.add_self_of_Y_ne hn, hl, ?_, ?_, ?_⟩
  · simp only [l, addX, short, zero_mul, add_zero, sub_zero]
  · rw [addY, negYshort, negAddY]
  · change 4 * y ^ 2 * (x - (l ^ 2 + 0 * l - 0 - x - x)) = 3 * D
    linear_combination -hd - (2 * y * l + H) * hl

omit [NeZero (3 : F)] in
private theorem flexThree (h : (short A B).Nonsingular x y)
    (hh : H = 3 * x ^ 2 + A) (he : H ^ 2 - 12 * x * y ^ 2 = -3 * D) (hd : D = 0) :
    3 • Point.some x y h = 0 := by
  have hy : y ≠ 0 := by
    intro h0
    have hz : H ^ 2 = 0 := by rw [h0, hd] at he; simpa using he
    have hv := ((nonsingular_iff _ _).mp h).2
    simp only [short, h0, zero_mul, sub_zero, neg_zero, ne_eq, not_true_eq_false,
      or_false] at hv
    exact hv (by linear_combination hh - sq_eq_zero_iff.mp hz)
  obtain ⟨l, u, v, j, h2, _, _, hv, hu⟩ := doubleData h hy hh he
  have hx : x = u := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero two_ne_zero hy))
    linear_combination hu + 3 * hd
  rw [three_nsmul, h2, add_eq_zero_iff_eq_neg]
  exact opposite hx (by rw [hv, hx]; ring)

private theorem finiteThree (h : (short A B).Nonsingular x y) (j : (short A B).Nonsingular z t)
    (hh : H = 3 * x ^ 2 + A) (he : H ^ 2 - 12 * x * y ^ 2 = -3 * D) (hd : D ≠ 0)
    (hz : 9 * D ^ 2 * (z - x) = 8 * y ^ 2 * numer (y ^ 2) H D)
    (ht : 27 * D ^ 3 * (t + y) = y * (12 * D * H - 64 * (y ^ 2) ^ 2) * numer (y ^ 2) H D) :
    3 • Point.some x y h = Point.some z t j := by
  rw [three_nsmul]
  by_cases hy : y = 0
  · subst y
    rw [Point.add_self_of_Y_eq (by rw [negYshort, neg_zero]), add_zero]
    apply samePoint
    · apply mul_left_cancel₀ (mul_ne_zero nzNine (pow_ne_zero 2 hd))
      linear_combination -hz
    · apply mul_left_cancel₀ (mul_ne_zero nzTwentySeven (pow_ne_zero 3 hd))
      linear_combination -ht
  obtain ⟨l, u, v, k, h2, hl, hu, hv, hd2⟩ := doubleData h hy hh he
  have hx : x ≠ u := fun e => mul_ne_zero three_ne_zero hd (by rw [← hd2, e, sub_self, mul_zero])
  let m := (short A B).slope x u y v
  have hm : 3 * D * (m + l) = 8 * y ^ 3 := by
    have hc := (chord h k (fun e => hx e.1)).1
    unfold m
    linear_combination 4 * y ^ 2 * (hc - hv) - ((short A B).slope x u y v + l) * hd2
  obtain ⟨h3, h4⟩ := chordThird hy hd hl hm hz ht
  have hX : (short A B).addX x u m = z := by
    simp only [addX, short, zero_mul, add_zero, sub_zero]
    linear_combination h3 - hu
  rw [h2, Point.add_of_X_ne hx]
  apply samePoint hX
  rw [addY, negYshort, negAddY, hX]
  exact h4

end

-- N/u^2 is the abscissa relative to the second pole, before rescaling.
--
-- Thus u*N is a division polynomial for 3, with both exceptional fibers visible.
private def cubicN (p c b u : F) := u ^ 3 + 4 * p * u ^ 2 + 2 * c * u + 4 * b
private def backC (p c : F) := 24 * p ^ 2 - 9 * c
private def backB (p c b : F) := -16 * p ^ 3 + 12 * p * c - 27 * b

private theorem divThree {p c b u y : F} (hf : c ^ 2 = 12 * p * b)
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

private theorem polyX {p c b u y : F} (hf : c ^ 2 = 12 * p * b)
    (he : y ^ 2 = u ^ 3 + 3 * p * u ^ 2 + c * u + b) :
    backX p c b u (cubicN p c b u) =
      8 * y ^ 2 * numer (y ^ 2) (3 * u ^ 2 + 6 * p * u + c) (u * cubicN p c b u) := by
  unfold backX backC backB numer cubicN
  rw [he]
  linear_combination -4 * u ^ 3 * (2 * c + 12 * p * u + 9 * u ^ 2) * hf

private theorem polyY {p c b u y : F} (hf : c ^ 2 = 12 * p * b)
    (he : y ^ 2 = u ^ 3 + 3 * p * u ^ 2 + c * u + b) :
    let H := 3 * u ^ 2 + 6 * p * u + c
    let D := u * cubicN p c b u
    backY p c b u (cubicN p c b u) = (12 * D * H - 64 * (y ^ 2) ^ 2) * numer (y ^ 2) H D := by
  dsimp only [backY, backC, backB, numer, cubicN]
  rw [he]
  linear_combination 8 * u ^ 2 * (24 * b ^ 2 + 20 * b * c * u - 42 * b * u ^ 3 +
    8 * c ^ 2 * u ^ 2 + 36 * c * p * u ^ 3 + 2 * c * u ^ 4 + 72 * p ^ 2 * u ^ 4 +
    54 * p * u ^ 5 + 15 * u ^ 6) * hf

namespace Step

variable (f : Step A B a d) (g : Step a d A B)

private theorem relative (hp : f.s ^ 2 * g.p = -3 * f.p) {u : F} (hu : u ≠ 0) :
    f.s ^ 2 * u ^ 2 * (f.X u - g.p) = cubicN f.p f.c f.b u := by
  unfold X vx cubicN
  have hs := f.hs
  field_simp
  linear_combination -u ^ 2 * hp

private theorem backCoeffs (hp : f.s ^ 2 * g.p = -3 * f.p) :
    f.s ^ 4 * g.c = backC f.p f.c ∧ f.s ^ 6 * g.b = backB f.p f.c f.b := by
  unfold backC backB
  constructor
  · rw [g.hc]
    linear_combination 3 * (f.s ^ 2 * g.p - 3 * f.p) * hp + f.ha - f.hc
  · rw [g.he]
    linear_combination ((f.s ^ 2 * g.p) ^ 2 - 3 * f.p * f.s ^ 2 * g.p + 9 * f.p ^ 2 +
      f.s ^ 4 * a) * hp - 3 * f.p * f.ha + f.hd + 4 * f.p * f.hc - f.he

-- Keep the two rescaling cancellations separate from the large polynomial identities.
private theorem composeX (hp : f.s ^ 2 * g.p = -3 * f.p) (hs : f.s * g.s = 3)
    {u v N : F} (hv : v ≠ 0) (hn : f.s ^ 2 * u ^ 2 * v = N) :
    9 * (u * N) ^ 2 * (g.X v - (f.p + u)) = backX f.p f.c f.b u N := by
  have h9 : (9 : F) = f.s ^ 2 * g.s ^ 2 := by rw [← mul_pow, hs]; ring
  obtain ⟨hc, hb⟩ := f.backCoeffs g hp
  have he : 9 * g.X v = f.s ^ 2 * (g.p + vx g.c g.b v) := by
    rw [h9, X, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 g.hs)]
  unfold backX
  rw [← hb, ← hc, ← hn]
  unfold vx at he
  suffices h : 9 * (g.X v - (f.p + u)) * v ^ 2 =
      f.s ^ 2 * (v ^ 3 + 2 * g.c * v + 4 * g.b) - (12 * f.p + 9 * u) * v ^ 2 by
    linear_combination f.s ^ 4 * u ^ 6 * h
  field_simp at he
  linear_combination he + v ^ 2 * hp

private theorem composeY (hp : f.s ^ 2 * g.p = -3 * f.p) (hs : f.s * g.s = 3)
    {u v N : F} (y : F) (hu : u ≠ 0) (hv : v ≠ 0) (hn : f.s ^ 2 * u ^ 2 * v = N) :
    27 * (u * N) ^ 3 * (g.Y v (f.Y u y) + y) = y * backY f.p f.c f.b u N := by
  have h27 : (27 : F) = f.s ^ 3 * g.s ^ 3 := by rw [← mul_pow, hs]; ring
  have he : 27 * g.Y v (f.Y u y) = y * vy f.c f.b u * vy g.c g.b v := by
    rw [h27, Y, Y, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 3 g.hs),
      ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 3 f.hs)]
  obtain ⟨hc, hb⟩ := f.backCoeffs g hp
  unfold backY
  rw [← hb, ← hc, ← hn]
  unfold vy at he
  field_simp at he
  linear_combination f.s ^ 6 * u ^ 6 * he

variable [DecidableEq F] [NeZero (2 : F)] [NeZero (3 : F)]

private theorem compose (hp : f.s ^ 2 * g.p = -3 * f.p) (hs : f.s * g.s = 3)
    (P : (short A B).Point) : g.send (f.send P) = 3 • P := by
  cases P with
  | zero => exact (smul_zero _).symm
  | some x y h =>
    have he := shifted f.hc f.he h
    have hd := divThree f.flex he
    have hx : f.p + (x - f.p) = x := by ring
    rw [hx] at hd
    have hh : 3 * (x - f.p) ^ 2 + 6 * f.p * (x - f.p) + f.c = 3 * x ^ 2 + A := by
      rw [f.hc]; ring
    symm
    by_cases hu : x - f.p = 0
    · rw [f.pole h hu]
      exact flexThree h hh hd (by rw [hu, zero_mul])
    rw [f.off h hu]
    have hn := f.relative g hp hu
    by_cases hv : f.X (x - f.p) - g.p = 0
    · rw [g.pole _ hv]
      exact flexThree h hh hd (by rw [← hn, hv, mul_zero, mul_zero])
    rw [g.off _ hv]
    have hm := mul_ne_zero (pow_ne_zero 2 f.hs) (pow_ne_zero 2 hu)
    have hN : cubicN f.p f.c f.b (x - f.p) ≠ 0 := hn ▸ mul_ne_zero hm hv
    apply finiteThree h _ hh hd (mul_ne_zero hu hN)
    · have hX := f.composeX g hp hs hv hn
      rw [hx] at hX
      exact hX.trans (polyX f.flex he)
    · rw [f.composeY g hp hs y hu hv hn, polyY f.flex he, mul_assoc y]

end Step

section
variable [CharP F Rfc9380Iso.p] {I : F}

private theorem small (n : ℕ) [n.AtLeastTwo] (h : ¬Rfc9380Iso.p ∣ n) :
    (OfNat.ofNat n : F) ≠ 0 := by
  exact (CharP.cast_eq_zero_iff F Rfc9380Iso.p n).not.mpr h

private theorem notZeroI (hi : I * I = -1) : I ≠ 0 ∧ 1 + I ≠ 0 := by
  constructor
  · intro h
    rw [h, zero_mul] at hi
    exact neg_ne_zero.mpr one_ne_zero hi.symm
  · intro h
    exact small (F := F) 2 (by decide) (by linear_combination hi - (I - 1) * h)

private theorem sourceGood (hi : I * I = -1) :
    (short (240 * I) (1012 * (1 + I))).Δ ≠ 0 := by
  have hd : (short (240 * I) (1012 * (1 + I))).Δ = -124416 * I := by
    rw [disc]
    linear_combination (-884736000 * I - 442430208) * hi
  rw [hd]
  exact mul_ne_zero (neg_ne_zero.mpr (small 124416 (by decide))) (notZeroI hi).1

private theorem twistGood (hi : I * I = -1) : (short 0 (4 * (1 + I))).Δ ≠ 0 := by
  have hd : (short 0 (4 * (1 + I))).Δ = -13824 * I := by
    rw [disc]
    linear_combination -6912 * hi
  rw [hd]
  exact mul_ne_zero (neg_ne_zero.mpr (small 13824 (by decide))) (notZeroI hi).1

-- The scaling parameters are denominators: the product of the two is +3.
private def forward (hi : I * I = -1) : Step (240 * I) (1012 * (1 + I)) 0 (4 * (1 + I)) where
  p := -6 + 6 * I
  c := 24 * I
  b := 4 * (1 + I)
  s := -3
  hs := neg_ne_zero.mpr (small 3 (by decide))
  hb := mul_ne_zero (small 4 (by decide)) (notZeroI hi).2
  hc := by linear_combination -108 * hi
  he := by linear_combination (-216 * I - 792) * hi
  flex := by linear_combination 288 * hi
  ha := by ring
  hd := by linear_combination 2016 * hi
  good := twistGood hi

private def backward (hi : I * I = -1) : Step 0 (4 * (1 + I)) (240 * I) (1012 * (1 + I)) where
  p := 2 - 2 * I
  c := -24 * I
  b := -12 * (1 + I)
  s := -1
  hs := neg_ne_zero.mpr one_ne_zero
  hb := mul_ne_zero (neg_ne_zero.mpr (small 12 (by decide))) (notZeroI hi).2
  hc := by linear_combination -12 * hi
  he := by linear_combination (8 * I - 24) * hi
  flex := by linear_combination 288 * hi
  ha := by ring
  hd := by linear_combination 672 * hi
  good := sourceGood hi

variable [DecidableEq F]

-- Match the two small numerators against all thirteen RFC coefficients via the model.
private theorem modelXY (hi : I * I = -1) (x y : F) (hx : x - (-6 + 6 * I) ≠ 0) :
    Rfc9380Iso.isoMap I (x, y) = some ((forward hi).X (x - (-6 + 6 * I)),
      (forward hi).Y (x - (-6 + 6 * I)) y) := by
  have hn : (9 : F) ≠ 0 := small 9 (by decide)
  have ht : (27 : F) ≠ 0 := small 27 (by decide)
  have e : x + 6 - 6 * I = x - (-6 + 6 * I) := by ring
  have ex : Rfc9380Iso.xNum I x =
      (x * (x - (-6 + 6 * I)) ^ 2 + 2 * (24 * I) * (x - (-6 + 6 * I)) +
        4 * (4 * (1 + I))) / 9 := by
    rw [eq_div_iff hn, mul_comm, Rfc9380Iso.nine_mul_xNum]
    linear_combination (288 - 36 * x) * hi
  have ey : Rfc9380Iso.yNum I x =
      -((x - (-6 + 6 * I)) ^ 3 - 2 * (24 * I) * (x - (-6 + 6 * I)) -
        8 * (4 * (1 + I))) / 27 := by
    rw [eq_div_iff ht, mul_comm, Rfc9380Iso.twentySeven_mul_yNum]
    linear_combination (-216 * I + 108 * x + 936) * hi
  simp only [Rfc9380Iso.isoMap, Rfc9380Iso.xDen_eq hi, Rfc9380Iso.yDen_eq hi, e, ex, ey,
    pow_ne_zero 2 hx, pow_ne_zero 3 hx, or_self, ↓reduceIte,
    Option.some.injEq, Prod.mk.injEq, Step.X, Step.Y, forward, vx, vy]
  rw [show (-3 : F) ^ 2 = 9 by ring, show (-3 : F) ^ 3 = -27 by ring]
  generalize hu : x - (-6 + 6 * I) = u at hx ⊢
  constructor
  · field_simp
    linear_combination u ^ 2 * hu
  · field_simp

private theorem agreement (hi : I * I = -1) (x y : F)
    (h : (short (240 * I) (1012 * (1 + I))).Nonsingular x y) :
    (Rfc9380Iso.isoMap I (x, y) = none → (forward hi).send (.some x y h) = 0) ∧
    (∀ a b : F, Rfc9380Iso.isoMap I (x, y) = some (a, b) →
      ∃ k : (short 0 (4 * (1 + I))).Nonsingular a b,
        (forward hi).send (.some x y h) = .some a b k) := by
  constructor
  · intro he
    exact (forward hi).pole h (sub_eq_zero.mpr ((Rfc9380Iso.isoMap_eq_none_iff hi x y).mp he))
  intro a b he
  have hx : x - (-6 + 6 * I) ≠ 0 := by
    intro hx
    rw [(Rfc9380Iso.isoMap_eq_none_iff hi x y).mpr (sub_eq_zero.mp hx)] at he
    contradiction
  rw [modelXY hi x y hx, Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨_, (forward hi).off h hx⟩

private theorem dualFormula
    -- The square root of `-1` and an affine point on the twist curve.
    (hi : I * I = -1) (x y : F) (h : (short 0 (4 * (1 + I))).Nonsingular x y) :
    -- At `2 - 2 I` the dual gives zero; otherwise it gives the explicit rational point.
    if x = 2 - 2 * I then (backward hi).send (.some x y h) = 0
    else
      let u := x - (2 - 2 * I)
      let X := x - 48 * I / u - 48 * (1 + I) / u ^ 2
      let Y := -y * (1 + 48 * I / u ^ 2 + 96 * (1 + I) / u ^ 3)
      ∃ k : (short (240 * I) (1012 * (1 + I))).Nonsingular X Y,
        (backward hi).send (.some x y h) = .some X Y k := by
  split_ifs with hx
  · exact (backward hi).pole h (sub_eq_zero.mpr hx)
  have hu : x - (backward hi).p ≠ 0 := sub_ne_zero.mpr hx
  rw [(backward hi).off h hu]
  dsimp only
  have hX : (2 - 2 * I + vx (-24 * I) (-12 * (1 + I)) (x - (2 - 2 * I))) / (-1) ^ 2 =
      x - 48 * I / (x - (2 - 2 * I)) - 48 * (1 + I) / (x - (2 - 2 * I)) ^ 2 := by
    unfold vx; ring
  have hY : y * vy (-24 * I) (-12 * (1 + I)) (x - (2 - 2 * I)) / (-1) ^ 3 =
      -y * (1 + 48 * I / (x - (2 - 2 * I)) ^ 2 + 96 * (1 + I) / (x - (2 - 2 * I)) ^ 3) := by
    unfold vy; ring
  rw [← hX, ← hY]
  exact ⟨(backward hi).lands h hu, rfl⟩

end

namespace Step
variable [DecidableEq F] [NeZero (2 : F)] (f : Step A B a d)

private theorem kernel (P : (short A B).Point) : f.hom P = 0 ↔
    P = 0 ∨ ∃ (y : F) (h : (short A B).Nonsingular f.p y),
      y ^ 2 = f.b ∧ P = .some f.p y h := by
  constructor
  · intro hz
    cases P with
    | zero => exact Or.inl rfl
    | some x y h =>
      change f.send (.some x y h) = 0 at hz
      by_cases hx : x - f.p = 0
      · have he := sub_eq_zero.mp hx
        subst x
        exact Or.inr ⟨y, h, (eqn h).trans f.he.symm, rfl⟩
      rw [f.off h hx] at hz
      exact (Point.some_ne_zero _ hz).elim
  rintro (rfl | ⟨y, h, _, rfl⟩)
  · exact map_zero _
  · exact f.pole h (sub_self _)

private theorem injective (hn : ¬IsSquare f.b) : Function.Injective f.hom := by
  apply (injective_iff_map_eq_zero f.hom).mpr
  intro P h
  rcases (f.kernel P).mp h with e | ⟨y, _, hy, _⟩
  · exact e
  · exact (hn ⟨y, hy.symm.trans (pow_two y)⟩).elim

private theorem cardOne (hn : ¬IsSquare f.b) : Nat.card f.hom.ker = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨0, fun P => Subtype.ext (f.injective hn ?_)⟩
  exact P.property.trans (map_zero f.hom).symm

private theorem cardThree (hd : (short A B).Δ ≠ 0) (hs : IsSquare f.b) :
    Nat.card f.hom.ker = 3 := by
  obtain ⟨y, hy⟩ := hs
  have he : y ^ 2 = f.b := (pow_two y).trans hy.symm
  have hj : (-y) ^ 2 = f.b := (neg_sq y).trans he
  have hn : y ≠ 0 := fun e => f.hb (by rw [hy, e, zero_mul])
  have hne : y ≠ -y := fun e => mul_ne_zero two_ne_zero hn (by linear_combination e)
  have h := smooth hd (he.trans f.he)
  have j := smooth hd (hj.trans f.he)
  change {P | f.hom P = 0}.ncard = 3
  refine Set.ncard_eq_three.mpr ⟨0, .some f.p y h, .some f.p (-y) j,
    (Point.some_ne_zero h).symm, (Point.some_ne_zero j).symm, ?_, ?_⟩
  · exact fun e => hne (Point.some.inj e).2
  ext P
  simp only [Set.mem_ofPred_eq, f.kernel, Set.mem_insert_iff, Set.mem_singleton_iff]
  apply or_congr_right
  constructor
  · rintro ⟨z, k, hz, rfl⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hz.trans he.symm) with e | e
    · exact Or.inl (samePoint rfl e)
    · exact Or.inr (samePoint rfl e)
  rintro (rfl | rfl)
  · exact ⟨y, h, he, rfl⟩
  · exact ⟨-y, j, hj, rfl⟩

private theorem fibers (hd : (short A B).Δ ≠ 0) (Q : (short a d).Point) :
    Finite {P // f.hom P = Q} ∧ Nat.card {P // f.hom P = Q} ≤ 3 := by
  by_cases hh : ∃ P, f.hom P = Q
  · obtain ⟨P, rfl⟩ := hh
    have he : Nat.card {R // f.hom R = f.hom P} = Nat.card f.hom.ker :=
      Nat.card_congr (f.hom.fiberEquivKer P)
    have hk : Nat.card f.hom.ker = 1 ∨ Nat.card f.hom.ker = 3 := by
      by_cases hs : IsSquare f.b
      · exact Or.inr (f.cardThree hd hs)
      exact Or.inl (f.cardOne hs)
    exact ⟨Nat.finite_of_card_ne_zero (by omega), by omega⟩
  have hempty : IsEmpty {P // f.hom P = Q} := ⟨fun P => hh ⟨P.val, P.property⟩⟩
  exact ⟨inferInstance, (Nat.card_eq_zero.mpr (Or.inl hempty)).le.trans (Nat.zero_le _)⟩

end Step

section

end

end

public section

/-- The auxiliary curve `E' : y^2 = x^3 + 240 I x + 1012 (1 + I)` of RFC 9380 Appendix E.3. -/
@[expose] def isoCurve {F : Type} [Field F] (I : F) : WeierstrassCurve.Affine F :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 240 * I, a₆ := 1012 * (1 + I) }

/-- The sextic twist `E : y^2 = x^3 + 4 (1 + I)` of BLS12-381 G2, RFC 9380 §8.8.2. -/
@[expose] def twistCurve {F : Type} [Field F] (I : F) : WeierstrassCurve.Affine F :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := 4 * (1 + I) }

section PublicAPI

variable {F : Type} [Field F] [DecidableEq F] [CharP F Rfc9380Iso.p] {I : F}

/-- The RFC 9380 Appendix E.3 3-isogeny as an additive group homomorphism `E' →+ E`. -/
noncomputable def isoHom (hi : I * I = -1) : (isoCurve I).Point →+ (twistCurve I).Point :=
  have : NeZero (2 : F) := ⟨small 2 (by decide)⟩
  have : NeZero (3 : F) := ⟨small 3 (by decide)⟩
  (forward hi).hom

/-- The explicit dual 3-isogeny as an additive group homomorphism `E →+ E'`. -/
noncomputable def dualHom (hi : I * I = -1) : (twistCurve I).Point →+ (isoCurve I).Point :=
  have : NeZero (2 : F) := ⟨small 2 (by decide)⟩
  have : NeZero (3 : F) := ⟨small 3 (by decide)⟩
  (backward hi).hom

/-- Where the affine formula hits a pole, the group homomorphism sends the point to zero. -/
theorem isoHom_eq_zero_of_isoMap_eq_none (hi : I * I = -1)
    {x y : F} (h : (isoCurve I).Nonsingular x y)
    (hpole : isoMap I (x, y) = none) :
    isoHom hi (.some x y h) = .zero := by
  have : NeZero (2 : F) := ⟨small 2 (by decide)⟩
  have : NeZero (3 : F) := ⟨small 3 (by decide)⟩
  exact (agreement hi x y h).1 hpole

/-- Away from the pole, the group homomorphism agrees with the affine formula. -/
theorem isoHom_eq_some_of_isoMap_eq_some (hi : I * I = -1)
    {x y a b : F} (h : (isoCurve I).Nonsingular x y)
    (hsome : isoMap I (x, y) = some (a, b)) :
    ∃ hE : (twistCurve I).Nonsingular a b, isoHom hi (.some x y h) = .some a b hE := by
  have : NeZero (2 : F) := ⟨small 2 (by decide)⟩
  have : NeZero (3 : F) := ⟨small 3 (by decide)⟩
  exact (agreement hi x y h).2 a b hsome

/-- A point lies in the kernel of the 3-isogeny exactly when it is zero or sits over `-6 + 6 I`. -/
theorem isoHom_eq_zero_iff (hi : I * I = -1) (P : (isoCurve I).Point) :
    isoHom hi P = .zero ↔
      P = .zero ∨ ∃ (y : F) (h : (isoCurve I).Nonsingular (-6 + 6 * I) y),
        y * y = 4 * (1 + I) ∧ P = .some (-6 + 6 * I) y h := by
  have : NeZero (2 : F) := ⟨small 2 (by decide)⟩
  have : NeZero (3 : F) := ⟨small 3 (by decide)⟩
  have hk := (forward hi).kernel P
  constructor
  · intro hp
    rcases hk.mp hp with rfl | ⟨y, hy, hsq, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨y, hy, by dsimp only [forward] at *; linear_combination hsq, rfl⟩
  · rintro (rfl | ⟨y, hy, hsq, rfl⟩)
    · exact hk.mpr (Or.inl rfl)
    · exact hk.mpr (Or.inr ⟨y, hy, by dsimp only [forward] at *; linear_combination hsq, rfl⟩)

/-- When `4 (1 + I)` is a square in the field, the rational kernel of the 3-isogeny has size 3. -/
theorem card_ker_isoHom_of_isSquare (hi : I * I = -1) (hs : IsSquare (4 * (1 + I))) :
    Nat.card (isoHom hi).ker = 3 := by
  have : NeZero (2 : F) := ⟨small 2 (by decide)⟩
  have : NeZero (3 : F) := ⟨small 3 (by decide)⟩
  exact (forward hi).cardThree (sourceGood hi) hs

/-- When `4 (1 + I)` is not a square in the field, the rational kernel has size 1. -/
theorem card_ker_isoHom_of_not_isSquare (hi : I * I = -1) (hn : ¬IsSquare (4 * (1 + I))) :
    Nat.card (isoHom hi).ker = 1 := by
  have : NeZero (2 : F) := ⟨small 2 (by decide)⟩
  have : NeZero (3 : F) := ⟨small 3 (by decide)⟩
  exact (forward hi).cardOne hn

/-- At its pole `X = 2 - 2 I`, the dual 3-isogeny sends the point to zero. -/
theorem dualHom_eq_zero_of_eq (hi : I * I = -1)
    {X Y : F} (h : (twistCurve I).Nonsingular X Y) (hx : X = 2 - 2 * I) :
    dualHom hi (.some X Y h) = .zero := by
  have : NeZero (2 : F) := ⟨small 2 (by decide)⟩
  have : NeZero (3 : F) := ⟨small 3 (by decide)⟩
  have hd := dualFormula hi X Y h
  subst hx
  simp only [↓reduceIte] at hd
  exact hd

/-- Away from `X = 2 - 2 I`, the dual 3-isogeny satisfies its explicit rational formula. -/
theorem dualHom_affine (hi : I * I = -1)
    -- An affine point on the twist curve away from the dual pole.
    {X Y : F} (h : (twistCurve I).Nonsingular X Y) (hne : X - (2 - 2 * I) ≠ 0) :
    -- The shifted coordinate and its square.
    let d := X - (2 - 2 * I)
    let d2 := d * d
    -- The image coordinates satisfy the cleared-denominator dual formulas.
    ∃ x' y' : F,
      d2 * x' = d2 * X - 48 * I * d - 48 * (1 + I) ∧
      (d2 * d) * y' = -Y * ((d2 * d) + 48 * I * d + 96 * (1 + I)) ∧
      ∃ hE' : (isoCurve I).Nonsingular x' y', dualHom hi (.some X Y h) = .some x' y' hE' := by
  have : NeZero (2 : F) := ⟨small 2 (by decide)⟩
  have : NeZero (3 : F) := ⟨small 3 (by decide)⟩
  have hx : X ≠ 2 - 2 * I := fun eq => hne (by rw [eq, sub_self])
  have hd := dualFormula hi X Y h
  simp only [hx, ↓reduceIte] at hd
  rcases hd with ⟨hE', hval⟩
  refine ⟨_, _, ?_, ?_, hE', hval⟩
  · generalize X - (2 - 2 * I) = d at hne ⊢
    field_simp [hne]
  · generalize X - (2 - 2 * I) = d at hne ⊢
    field_simp [hne]

/-- A point lies in the kernel of the dual 3-isogeny iff it is zero or sits over `2 - 2 I`. -/
theorem dualHom_eq_zero_iff (hi : I * I = -1) (Q : (twistCurve I).Point) :
    dualHom hi Q = .zero ↔
      Q = .zero ∨ ∃ (Y : F) (h : (twistCurve I).Nonsingular (2 - 2 * I) Y),
        Y * Y = -12 * (1 + I) ∧ Q = .some (2 - 2 * I) Y h := by
  have : NeZero (2 : F) := ⟨small 2 (by decide)⟩
  have : NeZero (3 : F) := ⟨small 3 (by decide)⟩
  have hk := (backward hi).kernel Q
  constructor
  · intro hq
    rcases hk.mp hq with rfl | ⟨Y, hY, hsq, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨Y, hY, by dsimp only [backward] at *; linear_combination hsq, rfl⟩
  · rintro (rfl | ⟨Y, hY, hsq, rfl⟩)
    · exact hk.mpr (Or.inl rfl)
    · exact hk.mpr (Or.inr ⟨Y, hY, by dsimp only [backward] at *; linear_combination hsq, rfl⟩)

/-- Composing the 3-isogeny with its dual yields tripling on the auxiliary curve. -/
theorem dualHom_comp_isoHom (hi : I * I = -1) (P : (isoCurve I).Point) :
    dualHom hi (isoHom hi P) = (3 : ℕ) • P := by
  have : NeZero (2 : F) := ⟨small 2 (by decide)⟩
  have : NeZero (3 : F) := ⟨small 3 (by decide)⟩
  exact (forward hi).compose (backward hi)
    (by dsimp only [forward, backward]; ring) (by dsimp only [forward, backward]; ring) P

/-- Composing the dual with the 3-isogeny yields tripling on the twist curve. -/
theorem isoHom_comp_dualHom (hi : I * I = -1) (Q : (twistCurve I).Point) :
    isoHom hi (dualHom hi Q) = (3 : ℕ) • Q := by
  have : NeZero (2 : F) := ⟨small 2 (by decide)⟩
  have : NeZero (3 : F) := ⟨small 3 (by decide)⟩
  exact (backward hi).compose (forward hi)
    (by dsimp only [forward, backward]; ring) (by dsimp only [forward, backward]; ring) Q

/-- Every fiber of the 3-isogeny is finite. -/
theorem finite_fiber_isoHom (hi : I * I = -1) (Q : (twistCurve I).Point) :
    Finite { P : (isoCurve I).Point // isoHom hi P = Q } := by
  have : NeZero (2 : F) := ⟨small 2 (by decide)⟩
  have : NeZero (3 : F) := ⟨small 3 (by decide)⟩
  exact ((forward hi).fibers (sourceGood hi) Q).1

/-- Every fiber of the 3-isogeny has at most 3 rational points. -/
theorem card_fiber_isoHom_le (hi : I * I = -1) (Q : (twistCurve I).Point) :
    Nat.card { P : (isoCurve I).Point // isoHom hi P = Q } ≤ 3 := by
  have : NeZero (2 : F) := ⟨small 2 (by decide)⟩
  have : NeZero (3 : F) := ⟨small 3 (by decide)⟩
  exact ((forward hi).fibers (sourceGood hi) Q).2

end PublicAPI

end

end EthLib.Cryptography.Models.Rfc9380Iso
