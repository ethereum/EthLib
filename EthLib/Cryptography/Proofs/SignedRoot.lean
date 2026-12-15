module

public import Mathlib.Algebra.Ring.Commute

/-!
# Proofs: a root chosen by its sign

A map to a curve takes a square root `y`, then keeps `y` or `-y` so that its sign is that of `u`.

When the sign tells each nonzero `y` from `-y`, both roots of one square give the same value.

The simplified SWU map of RFC 9380 §6.6.2 does this at step 9, with the sign `sgn0` of §4.1.
-/

@[expose] public section

namespace EthLib.Cryptography.SignedRoot

variable {F : Type*} [CommRing F]

/-- `y` and `-y` give the same value, when the sign tells each nonzero element from its negation. -/
theorem signed_neg (sgn0 : F → Bool) (hsgn : ∀ y : F, y ≠ 0 → sgn0 (-y) ≠ sgn0 y) (u y : F) :
    (if sgn0 u = sgn0 (-y) then -y else - -y) = if sgn0 u = sgn0 y then y else -y := by
  by_cases hy : y = 0
  · simp [hy]
  have h := hsgn y hy
  -- `sgn0 u` equals exactly one of `sgn0 y` and `sgn0 (-y)`, which differ.
  cases hu : sgn0 u <;> cases hn : sgn0 (-y) <;> cases hp : sgn0 y <;> simp_all

/-- Two roots of one square give the same value, when the sign tells `y` from `-y`. -/
theorem signed_eq_of_mul_self_eq [NoZeroDivisors F] (sgn0 : F → Bool)
    (hsgn : ∀ y : F, y ≠ 0 → sgn0 (-y) ≠ sgn0 y) {u y y' : F} (h : y * y = y' * y') :
    (if sgn0 u = sgn0 y then y else -y) = if sgn0 u = sgn0 y' then y' else -y' := by
  rcases mul_self_eq_mul_self_iff.mp h with rfl | rfl
  · rfl
  · exact signed_neg sgn0 hsgn u y'

end EthLib.Cryptography.SignedRoot
