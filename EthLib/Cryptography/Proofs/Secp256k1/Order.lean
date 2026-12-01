module

public import EthLib.Cryptography.Proofs.Secp256k1.Curve
public import EthLib.Cryptography.Proofs.Pratt
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Proofs: the order of secp256k1

The group of secp256k1 has exactly `n` points, and `G` generates it.

So `n X = 0` for every point, and the scalars of `Fn` act on the group.

Source: SEC 2 v2 §2.4.1, the order `n` of `G` and the cofactor `h = 1`.
-/

@[expose] public section

namespace EthLib.Cryptography.Secp256k1

open WeierstrassCurve

-- The kernel computes powers and multiples of 256-bit numbers, deeper than the default.
set_option maxRecDepth 8000

namespace Point

/-! ## The order of `G` -/

/-- The base point is on the curve. -/
theorem isOnCurve_generator : generator.isOnCurve = true := by decide +kernel

/-- `n G = O`, as the kernel computes it by the scalar product. -/
theorem mulNat_order_generator : mulNat Fn.modulus generator = infinity := by
  rw [mulNat_eq_jacobian]
  decide +kernel

/-- `G` is not the point at infinity. -/
theorem toPoint_generator_ne_zero : toPoint generator ≠ 0 := fun h =>
  absurd ((toPoint_eq_zero isOnCurve_generator).mp h) (by decide)

/-- `G` has order `n`, a prime. -/
theorem addOrderOf_generator : addOrderOf (toPoint generator) = Fn.modulus := by
  refine addOrderOf_eq_prime ?_ toPoint_generator_ne_zero
  rw [← toPoint_mulNat _ isOnCurve_generator, mulNat_order_generator]
  rfl

end Point

/-! ## At most `2 p + 1` points

Over the field `ZMod p`, a point is fixed by its `x` and the parity of its `y`.

The equation leaves two roots `y` and `-y`, and they have opposite parities, since `p` is odd. -/

/-- `y` and `-y` have opposite parities, unless `y = 0`. -/
theorem val_neg_mod_two {y : ZMod Fp.modulus} (hy : y ≠ 0) : (-y).val % 2 ≠ y.val % 2 :=
  ShortWeierstrass.val_neg_mod_two (by decide) hy

/-- Two points of the curve with the same `x` and the same parity of `y` are equal. -/
theorem y_eq_of_parity {x y1 y2 : ZMod Fp.modulus} (h1 : y1 * y1 = x * x * x + 7)
    (h2 : y2 * y2 = x * x * x + 7) (hpar : y1.val % 2 = y2.val % 2) : y1 = y2 := by
  -- The two points share `x` and the parity of `y`, so they are equal, and so are their `y`.
  have h := ShortWeierstrass.pointCode_injective (a := 0) (b := 7) (by decide : Fp.modulus % 2 = 1)
    (a₁ := .some x y1 (nonsingular_of h1)) (a₂ := .some x y2 (nonsingular_of h2))
    (by simp only [ShortWeierstrass.pointCode, hpar])
  exact (WeierstrassCurve.Affine.Point.some.inj h).2

/-- A group element as its `x` and the parity of its `y`, or `none` for `0`. -/
def pointCode : curve.Point → Option (ZMod Fp.modulus × Bool)
  | 0 => none
  | .some x y _ => some (x, decide (y.val % 2 = 1))

theorem pointCode_injective : Function.Injective pointCode := by
  rw [show pointCode = ShortWeierstrass.pointCode (a := 0) (b := 7) by
    funext p; cases p <;> rfl]
  exact ShortWeierstrass.pointCode_injective (by decide)

instance : Finite curve.Point :=
  inferInstanceAs (Finite (ShortWeierstrass.curve (0 : ZMod Fp.modulus) 7).Point)

theorem card_point_le : Nat.card curve.Point ≤ 2 * Fp.modulus + 1 :=
  ShortWeierstrass.card_point_le (a := 0) (b := 7) (by decide)

/-! ## No point of order 2 -/

/-- `-7` is not a cube mod `p`, so `x^3 + 7` has no root in `Fp`. -/
theorem cube_ne_neg_seven (x : ZMod Fp.modulus) : x * x * x ≠ -7 := by
  intro h
  have hx : x ≠ 0 := by
    rintro rfl
    exact absurd h (by decide)
  -- The kernel checks that `-7` is not a cube by Euler's criterion, since `p = 1 mod 3`.
  --
  -- A cube `-7 = x^3` gives `(-7)^((p - 1) / 3) = x^(p - 1) = 1`.
  have hpow : ((Fp.modulus - 7 : Nat) : ZMod Fp.modulus) ^ ((Fp.modulus - 1) / 3) = 1 := by
    rw [show ((Fp.modulus - 7 : Nat) : ZMod Fp.modulus) = -7 by decide, ← h, show x * x * x = x ^ 3 by ring,
      ← pow_mul,
      show 3 * ((Fp.modulus - 1) / 3) = Fp.modulus - 1 by decide]
    exact ZMod.pow_card_sub_one_eq_one hx
  -- The kernel computes that power, and it is not `1`.
  rw [PowMod.natCast_pow_eq_one_iff] at hpow
  exact absurd hpow (by decide)

/-- No point has order 2. -/
theorem addOrderOf_ne_two (X : curve.Point) : addOrderOf X ≠ 2 := by
  -- A point of order 2 is `(x, 0)` with `x^3 = -7`, and `-7` is not a cube.
  refine ShortWeierstrass.addOrderOf_ne_two (a := 0) (b := 7) (by decide) ?_ X
  simpa only [zero_mul, add_zero, ne_eq, add_eq_zero_iff_eq_neg] using cube_ne_neg_seven

/-! ## Exactly `n` points -/

/-- The group of secp256k1 has `n` points: the cofactor is 1. -/
theorem card_point : Nat.card curve.Point = Fn.modulus := by
  -- `G` has order `n`, `2 p + 1 < 3 n`, and `x^3 + 7` has no root, so there are `n` points.
  refine ShortWeierstrass.card_point_eq (a := 0) (b := 7) (by decide) ?_
    Point.addOrderOf_generator (by decide)
  simpa only [zero_mul, add_zero, ne_eq, add_eq_zero_iff_eq_neg] using cube_ne_neg_seven

/-- `n X = 0` for every point `X`. -/
theorem nsmul_order (X : curve.Point) : Fn.modulus • X = 0 :=
  card_point ▸ card_nsmul_eq_zero'

/-- The scalars `ZMod n` act on the group, since `n X = 0`. -/
instance : Module (ZMod Fn.modulus) curve.Point := AddCommGroup.zmodModule nsmul_order

/-- A scalar acts through its value. -/
theorem smul_eq_val_nsmul (k : ZMod Fn.modulus) (X : curve.Point) : k • X = k.val • X := rfl

namespace Point

/-- `mul k P` is `k P`, with `k` in `ZMod n`. -/
theorem toPoint_mul' (k : Fn) {p : Point} (hp : p.isOnCurve = true) :
    toPoint (mul k p) = Fn.toZMod k • toPoint p :=
  toPoint_mul k hp

/-- Every point on the curve is `k G` for one scalar `k`: every public key has a private key. -/
theorem exists_eq_mul_generator {p : Point} (hp : p.isOnCurve = true) : ∃ k : Fn, p = mul k generator := by
  -- `G` has order `n`, the size of the group, so its multiples are the whole group.
  have htop : AddSubgroup.zmultiples (toPoint generator) = ⊤ :=
    AddSubgroup.eq_top_of_card_eq _ (by rw [Nat.card_zmultiples, addOrderOf_generator, card_point])
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (htop ▸ AddSubgroup.mem_top (toPoint p))
  refine ⟨Fn.toZMod.symm k, ((toPoint_inj hp (isOnCurve_mul _ isOnCurve_generator)).mp ?_)⟩
  rw [toPoint_mul' _ isOnCurve_generator, RingEquiv.apply_symm_apply, ← hk]
  exact (Int.cast_smul_eq_zsmul (ZMod Fn.modulus) k _).symm

end Point

end EthLib.Cryptography.Secp256k1
