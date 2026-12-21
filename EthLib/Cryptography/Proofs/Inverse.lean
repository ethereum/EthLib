module

public import EthLib.Cryptography.Inverse
public import EthLib.Cryptography.SafeGcd
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Proofs: the Euclidean inverse is the inverse of `ZMod m`

Each coefficient times `a` equals its remainder mod `m`, at every step.

So at the end, the result times `a` is the gcd of `a` and `m`.

The run on `a` and `m` computes Mathlib's coefficient of `a` in the extended gcd.

So for every modulus the result is the inverse in `ZMod m`.

When `a` is coprime to `m`, as a nonzero `a` is for a prime `m`, the result times `a` is `1`.

For `a = 0` the result is `0`, as for the inverse of `ZMod m`.

For every modulus, the inverse by divsteps checks its candidate, so it is the Euclidean inverse.
-/

@[expose] public section

namespace EthLib.Cryptography

/-- If each coefficient times `a` equals its remainder mod `m`, the result times `a` is the gcd. -/
theorem euclid_mul {m : Nat} (a : ZMod m) (r r' : Nat) (s s' : Int)
    (h : (r : ZMod m) = s * a) (h' : (r' : ZMod m) = s' * a) :
    ((Nat.gcd r r' : Nat) : ZMod m) = (euclid r r' s s' : ZMod m) * a := by
  fun_induction euclid r r' s s' with
  | case1 r s => simpa using h
  | case2 r r' s s' h0 ih =>
    rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    refine ih h' ?_
    -- `r = r' * (r / r') + r mod r'`, so the new remainder is `r - (r / r') * r'`.
    have hdiv := congrArg (fun n : Nat => (n : ZMod m)) (Nat.div_add_mod r r')
    simp only [Nat.cast_add, Nat.cast_mul] at hdiv
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    linear_combination hdiv + h - ((r / r' : Nat) : ZMod m) * h'

/-- The inverse of `0` is `0`. -/
theorem Fin.inverse_zero {m : Nat} [NeZero m] : Fin.inverse (0 : Fin m) = 0 := by
  have hm : m ≠ 0 := NeZero.ne m
  -- One step turns `(0, m)` into `(m, 0)`, with the coefficients `(0, 1)`.
  simp [Fin.inverse, euclid, hm]

/-- The inverse of `1` is `1`. -/
theorem Fin.inverse_one {m : Nat} [NeZero m] : Fin.inverse (1 : Fin m) = 1 := by
  rcases Nat.lt_or_ge 1 m with hm | hm
  · -- Two steps turn `(1, m)` into `(m, 1)`, then `(1, 0)`, with the coefficient `1`.
    have e : euclid 1 m 1 0 = 1 := by
      rw [euclid, ite_eq_right (by omega), Nat.mod_eq_of_lt hm, euclid,
        ite_eq_right one_ne_zero, Nat.mod_one, euclid, ite_eq_left rfl]
      simp
    apply Fin.ext
    rw [Fin.inverse, Fin.val_one', Nat.mod_eq_of_lt hm, e, Fin.val_ofNat,
      Int.emod_eq_of_lt (by decide) (by exact_mod_cast hm)]
    exact Nat.mod_eq_of_lt hm
  · -- `Fin 1` has one element.
    have : m = 1 := by have := NeZero.ne m; omega
    subst this
    exact Subsingleton.elim _ _

/-- `euclid r r' s s'` is the first coefficient of Mathlib's extended gcd on `r'` and `r`. -/
private theorem euclid_eq_xgcdAux (r r' : Nat) (s s' t t' : Int) :
    euclid r r' s s' = (Nat.xgcdAux r' s' t' r s t).2.1 := by
  induction r' using Nat.strong_induction_on generalizing r s s' t t' with
  | _ r' ih =>
    rcases Nat.eq_zero_or_pos r' with rfl | hpos
    · simp [euclid, Nat.xgcd_zero_left]
    · rw [euclid, ite_eq_right (by omega), Nat.xgcdAux_rec hpos]
      exact ih _ (Nat.mod_lt _ hpos) _ _ _ _ _

/-- For `a < m`, the Euclidean coefficient of `a` is Mathlib's Bezout coefficient of `a`. -/
theorem euclid_eq_gcdA {a m : Nat} (h : a < m) : euclid a m 1 0 = Nat.gcdA a m := by
  rw [euclid_eq_xgcdAux a m 1 0 0 1]
  have hm : 0 < m := by omega
  -- With `a < m`, the first step has quotient `0` and swaps the two inputs.
  have hq : (a : Int) / (m : Int) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  rw [Nat.xgcdAux_rec hm, Nat.mod_eq_of_lt h, hq]
  simp [Nat.gcdA, Nat.xgcd]

/-- For every modulus, the Euclidean inverse is the inverse of `ZMod m`. -/
theorem Fin.inverse_val {m : Nat} [NeZero m] (a : Fin m) :
    ((Fin.inverse a).val : ZMod m) = (a.val : ZMod m)⁻¹ := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := NeZero.ne m; omega⟩
  have hnn : 0 ≤ Nat.gcdA a.val (n + 1) % ((n + 1 : Nat) : Int) :=
    Int.emod_nonneg _ (by omega)
  -- The result is `gcdA a m mod m`, which casts to `gcdA a m` in `ZMod m`.
  rw [Fin.inverse, euclid_eq_gcdA a.isLt, Fin.val_ofNat, ZMod.natCast_mod, ← Int.cast_natCast,
    Int.toNat_of_nonneg hnn, ZMod.intCast_mod]
  -- The inverse of `ZMod m` is `gcdA` of the value, and the value of `a` is `a`.
  show _ = (Nat.gcdA (ZMod.val (a.val : ZMod (n + 1))) (n + 1) : ZMod (n + 1))
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt]

/-- The same fact through any map that agrees with the cast of the value. -/
theorem Fin.inverse_map {m : Nat} [NeZero m] (f : Fin m → ZMod m)
    (hf : ∀ x, f x = (x.val : ZMod m)) (a : Fin m) : f (Fin.inverse a) = (f a)⁻¹ := by
  rw [hf, hf, Fin.inverse_val]

/-- Two elements of `Fin m` are equal when their values are equal in `ZMod m`. -/
private theorem Fin.eq_of_natCast_val_eq {m : Nat} {a b : Fin m}
    (h : (a.val : ZMod m) = (b.val : ZMod m)) : a = b := by
  apply Fin.ext
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using
    congrArg ZMod.val h

/-- For every modulus, the Euclidean inverse is zero exactly when the input is zero. -/
theorem Fin.inverse_eq_zero_iff {m : Nat} [NeZero m] (a : Fin m) :
    Fin.inverse a = 0 ↔ a = 0 := by
  refine ⟨fun zero => ?_, fun h => h ▸ Fin.inverse_zero⟩
  by_contra nonzero
  have apos : 0 < a.val := Nat.pos_of_ne_zero fun h => nonzero (Fin.ext h)
  -- `a` times its inverse is `gcd(a, m)` in `ZMod m`, so `m` divides `gcd(a, m)`.
  have hdvd : m ∣ Nat.gcd a.val m := by
    have hg := ZMod.mul_inv_eq_gcd (a.val : ZMod m)
    rw [← Fin.inverse_val, zero, Fin.val_zero, Nat.cast_zero, mul_zero, ZMod.val_natCast,
      Nat.mod_eq_of_lt a.isLt, eq_comm, ZMod.natCast_eq_zero_iff] at hg
    exact hg
  -- But `0 < gcd(a, m) ≤ a < m`.
  have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left m apos) hdvd
  have hlt := Nat.lt_of_le_of_lt (Nat.gcd_le_left m apos) a.isLt
  omega

/-- For `a` coprime to the modulus, the inverse of the Euclidean inverse of `a` is `a`. -/
theorem Fin.inverse_inverse_of_coprime {m : Nat} [NeZero m] {a : Fin m}
    -- The element `a` is coprime to the modulus `m`.
    (coprime : Nat.Coprime a.val m) :
    -- Applying the Euclidean inverse twice returns `a`.
    Fin.inverse (Fin.inverse a) = a := by
  refine Fin.eq_of_natCast_val_eq ?_
  -- `a` is a unit of `ZMod m`, so `a` is the inverse of `a⁻¹`.
  have unit := (ZMod.isUnit_iff_coprime a.val m).mpr coprime
  rw [Fin.inverse_val, Fin.inverse_val]
  exact ZMod.inv_eq_of_mul_eq_one m _ _ (ZMod.inv_mul_of_unit _ unit)

/-- For every modulus, the checked candidate is the Euclidean inverse. -/
theorem SafeGcd.checkedInverse_eq {m : Nat} [NeZero m] (c : Option Nat) (a : Fin m) :
    -- Checking any candidate returns the Euclidean inverse of `a`.
    SafeGcd.checkedInverse c a = Fin.inverse a := by
  cases c with
  | none => rfl
  | some c =>
    simp only [SafeGcd.checkedInverse]
    split
    · rename_i h
      -- `a c = 1` in `ZMod m`, so `c` is the inverse of `a`, as is the Euclidean inverse.
      have hmul : (a.val : ZMod m) * (c : ZMod m) = 1 := by
        rw [← Nat.cast_mul, Nat.mul_comm, ← ZMod.natCast_mod (c * a.val) m, h.2, Nat.cast_one]
      refine Fin.eq_of_natCast_val_eq ?_
      rw [Fin.inverse_val]
      exact (ZMod.inv_eq_of_mul_eq_one m _ _ hmul).symm
    · rfl

/-- For every modulus, the inverse by divsteps is the Euclidean inverse, for every input. -/
theorem SafeGcd.inverseFin_eq {m : Nat} [NeZero m] (a : Fin m) :
    -- The divsteps inverse equals the Euclidean inverse of `a`.
    SafeGcd.inverseFin a = Fin.inverse a :=
  SafeGcd.checkedInverse_eq _ a

end EthLib.Cryptography
