module

public import EthLib.Cryptography.Proofs.Bls.MapToG1
public import EthLib.Cryptography.Proofs.Models.Rfc9380Sswu

/-!
# Proofs: the map to G1 matches the simplified SWU map of RFC 9380

Source: RFC 9380 §4.1, §6.6.2, and §8.8.1.

The parameter `Z = 11` is not a square in `Fp`, and `g(B' / (Z A'))` is a square in `Fp`.

For every square-root function on `Fp`, the executable map gives the RFC 9380 model point.
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.MapToCurve

open EthLib.Cryptography.Bls
open EthLib.Cryptography.Models
open scoped EthLib.Cryptography.Bls.Fp

/-- The constant `Z = 11` of RFC 9380 §8.8.1 is not a square in `Fp`. -/
theorem Z_not_isSquare : ¬IsSquare (Z : Fp) := by
  -- A square root of `11` scaled by a square root of `2 / 11` would give a square root of `2`.
  let k : Nat := 0x14ae072cb4e28a673ea108ffdf9b03ba39544c873210849c * 2 ^ 192 +
    0x799abbc519534c2ad0f2442a115b584233a6d9ee66e1f804
  have hk : (11 : ZMod Fp.modulus) * (↑k * ↑k) = 2 := by
    unfold k
    decide
  rintro ⟨y, hy⟩
  have he := congrArg Fp.toZMod hy
  rw [Z, Fp.baseField_ofNat, Fp.toZMod_ofNat, Nat.cast_ofNat, Fp.toZMod_mul] at he
  apply Fp.sq_ne_two (Fp.toZMod y * k)
  rw [mul_mul_mul_comm, ← he, hk]

private theorem cubic_eq_g (t : Fp) :
    t * t * t + Aprime * t + Bprime = Rfc9380Sswu.g Aprime Bprime t := by
  rw [Rfc9380Sswu.g, pow_succ, pow_two]

/-- The exceptional point `B' / (Z A')` of RFC 9380 §6.6.2 has a square right-hand side. -/
theorem isSquare_g_exceptional :
    IsSquare (Rfc9380Sswu.g (Aprime : Fp) Bprime (Bprime / (Z * Aprime))) := by
  -- Certify the quotient `x0 = B' / (Z A')` and a square root `y0` of `g(x0)` in `Fp`.
  let x0 := Fp.ofNat (0x123939a31626a32de772bc7a591ea140683bca0c62efb105 * 2 ^ 192 +
    0x310d5ce1d27d1aadf79a5d5cbe8e2c4ff7d4816af76d2814)
  let y0 := Fp.ofNat (0x5be3446f07e910e291153e84f1dabd3dfe5c2b1080d8b6a * 2 ^ 192 +
    0x640425c3826f2a429373f9bab7e8308f6dd10ffa11124dbc)
  have hd : (Z : Fp) * Aprime ≠ 0 := by
    apply Fp.ne_of_model
    simp only [Z, Aprime, Fp.baseField_ofNat, Fp.toModel_mul, Fp.toModel_ofNat, Fp.toModel_zero']
    decide
  have hx : Bprime / (Z * Aprime) = x0 := by
    apply (div_eq_iff hd).mpr
    apply Fp.eq_of_model
    simp only [x0, Bprime, Z, Aprime, Fp.baseField_ofNat, Fp.toModel_mul, Fp.toModel_ofNat]
    decide
  refine ⟨y0, ?_⟩
  rw [hx, ← cubic_eq_g]
  apply Fp.eq_of_model
  simp only [x0, y0, Aprime, Bprime, Fp.baseField_ofNat, Fp.toModel_add, Fp.toModel_mul,
    Fp.toModel_ofNat]
  decide

private theorem isSome_sqrt_iff (a : Fp) : (BaseField.sqrt a).isSome = true ↔ IsSquare a := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, (Fp.baseField_sqrt_mul_self hy).symm⟩
  · rintro ⟨y, hy⟩
    exact ⟨_, Fp.baseField_sqrt_complete hy.symm⟩

private theorem sgn0_neg_ne (y : Fp) (hy : y ≠ 0) :
    ((-y).val % 2 == 1) ≠ (y.val % 2 == 1) := by
  have hn : y.val ≠ 0 := fun h => hy (Fp.ext (h.trans Fp.val_zero.symm))
  have lt := Fp.val_lt y
  have odd : Fp.modulus % 2 = 1 := by decide
  rw [Fp.val_neg, Nat.mod_eq_of_lt (show Fp.modulus - y.val < Fp.modulus by omega)]
  intro he
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq] at he
  omega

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
    -- The executable map succeeds and matches the RFC 9380 model with odd-parity sign.
    simpleSwuG1 u = .ok (Rfc9380Sswu.map sqrt (fun a : Fp => a.val % 2 == 1)
      Aprime Bprime Z u) := by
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
