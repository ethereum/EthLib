module

public import EthLib.Cryptography.Inverse
public import EthLib.Cryptography.SafeGcd
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Proofs: the Euclidean inverse is the field inverse

Each coefficient times `a` equals its remainder mod `m`, at every step.

So at the end, the result times `a` is the gcd of `a` and `m`.

For a prime `m` and a nonzero `a` the gcd is `1`, so the result is the inverse in `ZMod m`.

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

/-- For every modulus, `a` times its Euclidean inverse is `gcd(a, m)` modulo `m`. -/
theorem Fin.mul_inverse_val {m : Nat} [NeZero m] (a : Fin m) :
    -- The product of `a` and its Euclidean inverse is `gcd(a, m)` modulo `m`.
    a.val * (Fin.inverse a).val % m = Nat.gcd a.val m % m := by
  have hm : 0 < (m : Int) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hmul := euclid_mul (a.val : ZMod m) a.val m 1 0 (by simp) (by simp)
  set s := euclid a.val m 1 0
  have hres : ((Fin.inverse a).val : ZMod m) = (s : ZMod m) := by
    have hnn : 0 ≤ s % m := Int.emod_nonneg _ hm.ne'
    rw [Fin.inverse, Fin.val_ofNat, ZMod.natCast_mod, ← Int.cast_natCast,
      Int.toNat_of_nonneg hnn, ZMod.intCast_mod]
  have hz : ((a.val * (Fin.inverse a).val : Nat) : ZMod m) =
      ((Nat.gcd a.val m : Nat) : ZMod m) := by
    rw [Nat.cast_mul, hres, mul_comm, ← hmul]
  have hv := congrArg ZMod.val hz
  simpa only [ZMod.val_natCast] using hv

/-- For every modulus, the Euclidean inverse is zero exactly when the input is zero. -/
theorem Fin.inverse_eq_zero_iff {m : Nat} [NeZero m] (a : Fin m) :
    -- The Euclidean inverse vanishes iff `a` is zero.
    Fin.inverse a = 0 ↔ a = 0 := by
  constructor
  · intro zero
    by_contra nonzero
    have apos : 0 < a.val := Nat.pos_of_ne_zero fun h => nonzero (Fin.ext h)
    have gpos : 0 < Nat.gcd a.val m := Nat.gcd_pos_of_pos_left m apos
    have glt : Nat.gcd a.val m < m := Nat.lt_of_le_of_lt (Nat.gcd_le_left m apos) a.isLt
    have hprod := Fin.mul_inverse_val a
    rw [zero, Fin.val_zero, Nat.mul_zero, Nat.zero_mod, Nat.mod_eq_of_lt glt] at hprod
    omega
  · rintro rfl
    exact Fin.inverse_zero

/-- Any element coprime to the modulus is its own double Euclidean inverse. -/
theorem Fin.inverse_involutive {m : Nat} [NeZero m] {a : Fin m}
    -- The element `a` is coprime to the modulus `m`.
    (coprime : Nat.gcd a.val m = 1) :
    -- Applying the Euclidean inverse twice returns `a`.
    Fin.inverse (Fin.inverse a) = a := by
  have h1 : (a.val : ZMod m) * ((Fin.inverse a).val : ZMod m) = 1 := by
    rw [← Nat.cast_mul, ← ZMod.natCast_mod, Fin.mul_inverse_val, coprime,
      ZMod.natCast_mod, Nat.cast_one]
  have hcop : Nat.gcd (Fin.inverse a).val m = 1 := by
    by_cases hm1 : m = 1
    · subst hm1
      exact Nat.gcd_one_right _
    · refine Nat.eq_one_of_dvd_one ?_
      have hmod : a.val * (Fin.inverse a).val % m = 1 := by
        have hm := NeZero.ne m
        rw [Fin.mul_inverse_val, coprime, Nat.mod_eq_of_lt (by omega)]
      have hdvd1 : Nat.gcd (Fin.inverse a).val m ∣ a.val * (Fin.inverse a).val :=
        Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_left _ _)
      have hdvd2 : Nat.gcd (Fin.inverse a).val m ∣ m * (a.val * (Fin.inverse a).val / m) :=
        Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_right _ _)
      have hdm := Nat.div_add_mod (a.val * (Fin.inverse a).val) m
      rw [hmod] at hdm
      rw [← hdm] at hdvd1
      exact (Nat.dvd_add_iff_right hdvd2).mpr hdvd1
  have h2 : ((Fin.inverse a).val : ZMod m) * ((Fin.inverse (Fin.inverse a)).val : ZMod m) = 1 := by
    rw [← Nat.cast_mul, ← ZMod.natCast_mod, Fin.mul_inverse_val, hcop,
      ZMod.natCast_mod, Nat.cast_one]
  have heq : ((Fin.inverse (Fin.inverse a)).val : ZMod m) = (a.val : ZMod m) := by
    calc ((Fin.inverse (Fin.inverse a)).val : ZMod m)
        = ((a.val : ZMod m) * ((Fin.inverse a).val : ZMod m)) *
            ((Fin.inverse (Fin.inverse a)).val : ZMod m) := by rw [h1, one_mul]
      _ = (a.val : ZMod m) * (((Fin.inverse a).val : ZMod m) *
            ((Fin.inverse (Fin.inverse a)).val : ZMod m)) := by ring
      _ = (a.val : ZMod m) := by rw [h2, mul_one]
  apply Fin.ext
  have hv := congrArg ZMod.val heq
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (Fin.inverse (Fin.inverse a)).isLt,
    Nat.mod_eq_of_lt a.isLt] using hv

/-- For a prime `m`, the Euclidean inverse is the inverse of `ZMod m`. -/
theorem Fin.inverse_val {m : Nat} [NeZero m] [Fact m.Prime] (a : Fin m) :
    ((Fin.inverse a).val : ZMod m) = (a.val : ZMod m)⁻¹ := by
  by_cases ha : a = 0
  · subst ha
    simp [Fin.inverse_zero]
  have hm : 0 < (m : Int) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  -- `a` is below the prime `m` and not zero, so it is coprime to `m`.
  have hcop : Nat.gcd a.val m = 1 := by
    rw [Nat.gcd_comm]
    refine (Nat.coprime_comm.mp ?_).symm
    refine (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr fun hd => ha (Fin.ext ?_)
    exact Nat.eq_zero_of_dvd_of_lt hd a.isLt
  have hmul := euclid_mul (a.val : ZMod m) a.val m 1 0 (by simp) (by simp)
  rw [hcop] at hmul
  set s := euclid a.val m 1 0
  -- The result is `s mod m`, which casts to `s` in `ZMod m`.
  have hres : ((Fin.inverse a).val : ZMod m) = (s : ZMod m) := by
    have hnn : 0 ≤ s % m := Int.emod_nonneg _ hm.ne'
    rw [Fin.inverse, Fin.val_ofNat, ZMod.natCast_mod, ← Int.cast_natCast,
      Int.toNat_of_nonneg hnn, ZMod.intCast_mod]
  rw [hres]
  exact (eq_inv_of_mul_eq_one_left (by simpa using hmul.symm))

/-- The same fact through any map that agrees with the cast of the value. -/
theorem Fin.inverse_map {m : Nat} [NeZero m] [Fact m.Prime] (f : Fin m → ZMod m)
    (hf : ∀ x, f x = (x.val : ZMod m)) (a : Fin m) : f (Fin.inverse a) = (f a)⁻¹ := by
  rw [hf, hf, Fin.inverse_val]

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
      -- `c * a ≡ 1 (mod m)` implies `gcd(a, m) = 1`, so `c` and the Euclidean inverse agree.
      have hgcd : Nat.gcd a.val m = 1 := by
        refine Nat.eq_one_of_dvd_one ?_
        have hdvd1 : Nat.gcd a.val m ∣ c * a.val :=
          Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_left _ _)
        have hdvd2 : Nat.gcd a.val m ∣ m * (c * a.val / m) :=
          Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_right _ _)
        have hdm := Nat.div_add_mod (c * a.val) m
        rw [h.2] at hdm
        rw [← hdm] at hdvd1
        exact (Nat.dvd_add_iff_right hdvd2).mpr hdvd1
      have hca : (c : ZMod m) * (a.val : ZMod m) = 1 := by
        rw [← Nat.cast_mul, ← ZMod.natCast_mod (c * a.val) m, h.2, Nat.cast_one]
      have hai : (a.val : ZMod m) * ((Fin.inverse a).val : ZMod m) = 1 := by
        rw [← Nat.cast_mul, ← ZMod.natCast_mod, Fin.mul_inverse_val, hgcd,
          ZMod.natCast_mod, Nat.cast_one]
      have he : (c : ZMod m) = ((Fin.inverse a).val : ZMod m) := by
        calc (c : ZMod m)
            = (c : ZMod m) * ((a.val : ZMod m) * ((Fin.inverse a).val : ZMod m)) := by
              rw [hai, mul_one]
          _ = ((c : ZMod m) * (a.val : ZMod m)) * ((Fin.inverse a).val : ZMod m) := by ring
          _ = ((Fin.inverse a).val : ZMod m) := by rw [hca, one_mul]
      apply Fin.ext
      have hv := congrArg ZMod.val he
      simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt h.1,
        Nat.mod_eq_of_lt (Fin.inverse a).isLt] using hv
    · rfl

/-- For every modulus, the inverse by divsteps is the Euclidean inverse, for every input. -/
theorem SafeGcd.inverseFin_eq {m : Nat} [NeZero m] (a : Fin m) :
    -- The divsteps inverse equals the Euclidean inverse of `a`.
    SafeGcd.inverseFin a = Fin.inverse a :=
  SafeGcd.checkedInverse_eq _ a

end EthLib.Cryptography
