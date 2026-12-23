module

public import EthLib.Cryptography.Proofs.Bls.MapToG1
public import EthLib.Cryptography.Proofs.Models.Rfc9380Sswu

/-!
# Proofs: the simplified SWU map of G1 matches RFC 9380

Source: RFC 9380 §4.1, §6.6.2, and §8.8.1.

For every square-root function on `Fp`, the executable map gives the RFC 9380 model point.

The sign of the model is `sgn0` of §4.1 for `m = 1`, the parity of the value in `ZMod p`.
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.MapToCurve

open EthLib.Cryptography.Bls
open EthLib.Cryptography.Models
open scoped EthLib.Cryptography.Bls.Fp

private theorem cubic_eq_g (t : Fp) :
    t * t * t + Aprime * t + Bprime = Rfc9380Sswu.g Aprime Bprime t := by
  rw [Rfc9380Sswu.g, pow_succ, pow_two]

private theorem isSome_sqrt_iff (a : Fp) : (BaseField.sqrt a).isSome = true ↔ IsSquare a := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, (Fp.baseField_sqrt_mul_self hy).symm⟩
  · rintro ⟨y, hy⟩
    exact ⟨_, Fp.baseField_sqrt_complete hy.symm⟩

/-- The parity of a nonzero element of `Fp` differs from that of its negation. -/
private theorem sgn0_neg_ne (y : Fp) (hy : y ≠ 0) :
    ((-y).val % 2 == 1) ≠ (y.val % 2 == 1) := by
  have h := HashToCurve.fp_sgn0_neg hy
  rw [Fp.baseField_sgn0, Fp.baseField_sgn0] at h
  rw [h]
  cases y.val % 2 == 1 <;> decide

private theorem first_candidate_eq_x1 (u : Fp) :
    let t := Z * (u * u)
    let d := t * t + t
    (if BaseField.isZero d then Bprime * BaseField.inverse (Z * Aprime)
     else (-Bprime * BaseField.inverse Aprime) * (BaseField.one + BaseField.inverse d)) =
      Rfc9380Sswu.x1 Aprime Bprime Z u := by
  have hd : Z * (u * u) * (Z * (u * u)) + Z * (u * u) = (Z : Fp) ^ 2 * u ^ 4 + Z * u ^ 2 := by
    ring
  simp only [Rfc9380Sswu.x1, hd, Fp.baseField_isZero, Fp.isZero_iff, inv_eq_zero,
    Fp.baseField_inverse, Fp.inverse_eq_inv, Fp.div_eq_mul_inv', Fp.baseField_one]

private theorem selected_candidate_eq_x (u : Fp) :
    let a := Rfc9380Sswu.x1 Aprime Bprime Z u
    let b := Z * (u * u) * a
    (if (BaseField.sqrt (a * a * a + Aprime * a + Bprime)).isSome then a else b) =
      Rfc9380Sswu.x Aprime Bprime Z u := by
  simp only [cubic_eq_g, isSome_sqrt_iff, Rfc9380Sswu.x, Rfc9380Sswu.x2, pow_two]
  split <;> rfl

private theorem simpleSwuG1_eq_ok_of_steps {F : Type} [BaseField F] (u a b y : F)
    -- First candidate abscissa.
    (ha : let t := Z * (u * u)
          let d := t * t + t
          (if BaseField.isZero d then Bprime * BaseField.inverse (Z * Aprime)
           else (-Bprime * BaseField.inverse Aprime) * (BaseField.one + BaseField.inverse d)) = a)
    -- Selected abscissa after the first square-root test.
    (hb : (if (BaseField.sqrt (a * a * a + Aprime * a + Bprime)).isSome then a
           else Z * (u * u) * a) = b)
    -- Extracted square root of the right-hand side at the selected abscissa.
    (hy : BaseField.sqrt (b * b * b + Aprime * b + Bprime) = some y) :
    -- The executable map succeeds with the sign-adjusted root.
    simpleSwuG1 u = .ok (b, if BaseField.sgn0 u = BaseField.sgn0 y then y else -y) := by
  unfold simpleSwuG1
  dsimp only at ha ⊢
  rw [ha, hb, hy]
  rfl

/-- The executable G1 map matches the RFC 9380 §6.6.2 model for every square root on `Fp`. -/
theorem simpleSwuG1_eq_map_of_sqrt
    -- Any square-root function on `Fp`.
    {sqrt : Fp → Fp} (hsqrt : ∀ a, IsSquare a → sqrt a * sqrt a = a)
    -- Input field element.
    (u : Fp) :
    -- The map succeeds with the model's point, with `sgn0` the parity of the value in `ZMod p`.
    simpleSwuG1 u = .ok (Rfc9380Sswu.map sqrt (fun a : Fp => (Fp.toZMod a).val % 2 == 1)
      Aprime Bprime Z u) := by
  -- The parity of the value in `ZMod p` is the parity of the library's representative.
  have hparity : (fun a : Fp => (Fp.toZMod a).val % 2 == 1) = fun a => a.val % 2 == 1 :=
    funext fun a => by rw [← Fp.val_eq]
  rw [hparity]
  have hsq : IsSquare (Rfc9380Sswu.g Aprime Bprime (Rfc9380Sswu.x Aprime Bprime Z u)) := by
    apply Rfc9380Sswu.isSquare_g_x
    · exact Z_not_isSquare
    · exact isSquare_g_exceptional
  have hroot := hsqrt _ hsq
  rw [← isSome_sqrt_iff, Option.isSome_iff_exists] at hsq
  obtain ⟨y, hy⟩ := hsq
  have heq := (Fp.baseField_sqrt_mul_self hy).trans hroot.symm
  rw [← cubic_eq_g] at hy
  have hok := simpleSwuG1_eq_ok_of_steps u _ _ y
    (first_candidate_eq_x1 u) (selected_candidate_eq_x u) hy
  rw [hok, Rfc9380Sswu.map]
  exact congrArg (fun z => Except.ok (Rfc9380Sswu.x Aprime Bprime Z u, z))
    (SignedRoot.signed_eq_of_mul_self_eq (fun a : Fp => a.val % 2 == 1) sgn0_neg_ne
      (u := u) heq)

end EthLib.Cryptography.Bls.MapToCurve
