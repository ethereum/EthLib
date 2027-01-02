module

public import EthLib.Cryptography.Proofs.Ecdsa.Curve
public import EthLib.Cryptography.Proofs.Secp256r1.Order

/-!
# Proofs: ECDSA verification over secp256r1

A signature from the signing operation of SEC 1 v2 §4.1.3 verifies.

A valid signature has `r` and `s` in `[1, n - 1]`, under a key on the curve other than `O`.

`(r, s)` and `(r, n - s)` are valid together.

When `p <= r + n`, they are the only valid signatures with that `r`, key and message.

The verifier rebuilds the point `R = (e / s) G + (r / s) Q`, and checks that `x_R mod n = r`.

Verification is exactly the range checks, the key checks and that check of `R`, in the group.
-/

@[expose] public section

namespace EthLib.Cryptography.Secp256r1

open Point

/-- P-256 satisfies the laws from which the facts of ECDSA follow.

Each fact below is then that of every curve that satisfies these laws. -/
theorem laws : domain.Laws toPoint Fn.toZMod where
  isOnCurve_generator := isOnCurve_generator
  toPoint_generator_ne_zero := toPoint_generator_ne_zero
  isOnCurve_mul k _ hP := isOnCurve_mul k hP
  toPoint_mul k _ hP := toPoint_mul' k hP
  mulAdd_eq k l _ _ hP hQ := mulAdd_eq k l hP hQ
  isOnCurve_add := isOnCurve_add
  toPoint_add := toPoint_add
  isOnCurve_neg := ShortWeierstrass.Point.isOnCurve_neg embedding
  toPoint_neg := ShortWeierstrass.Point.toPoint_neg embedding
  toPoint_inj := toPoint_inj
  toPoint_infinity := rfl
  y_eq_or_eq_neg {x y y'} hc hc' := by
    -- The two `y` square to the same value, so they agree up to sign.
    rcases mul_self_eq_mul_self_iff.mp (((isOnCurve_affine _ _).mp hc').trans
      ((isOnCurve_affine _ _).mp hc).symm) with h | h
    · exact Or.inl (Fp.toZMod.injective h)
    · exact Or.inr (Fp.toZMod.injective (h.trans (Fp.toZMod_neg y).symm))
  toZMod_inv := Fn.toZMod_inv

/-- Multiplying by `e`, then by `d`, multiplies by `d e`, for a point on the curve. -/
theorem Point.mul_mul (d e : Fn) {p : Point} (hp : p.isOnCurve = true) :
    mul d (mul e p) = mul (d * e) p :=
  laws.mul_mul d e hp

/-- `k P` is not `O`, for a nonzero `k` and a point `P` of the curve other than `O`. -/
theorem Point.mul_ne_infinity {k : Fn} (hk : k ≠ 0) {p : Point} (hp : p.isOnCurve = true)
    (hinf : p ≠ .infinity) : mul k p ≠ .infinity :=
  laws.mul_ne_infinity hk hp hinf

/-- `k (-P) = -(k P)`, for a point `P` on the curve. -/
theorem Point.mul_neg_eq_neg_mul (k : Fn) {p : Point} (hp : p.isOnCurve = true) :
    mul k (-p) = -mul k p :=
  laws.mul_neg_eq_neg_mul k hp

/-- `k P = k Q` exactly when `P = Q`, for a nonzero `k` and points on the curve. -/
theorem Point.mul_inj {k : Fn} (hk : k ≠ 0) {p q : Point} (hp : p.isOnCurve = true)
    (hq : q.isOnCurve = true) : mul k p = mul k q ↔ p = q :=
  laws.mul_inj hk hp hq

/-- A valid signature has `r` and `s` in `[1, n - 1]`. -/
theorem verify_range {q : Point} {e r s : Nat} (h : verify q e r s = true) :
    (0 < r ∧ r < Fn.modulus) ∧ (0 < s ∧ s < Fn.modulus) :=
  domain.verify_range h

/-- The point at infinity is no public key, and verifies nothing. -/
theorem verify_infinity (e r s : Nat) : verify .infinity e r s = false :=
  domain.verify_infinity e r s

/-- A point off the curve is no public key, and verifies nothing. -/
theorem verify_of_not_isOnCurve {q : Point} (hq : q.isOnCurve = false) (e r s : Nat) :
    verify q e r s = false :=
  domain.verify_of_not_isOnCurve hq e r s

/-- A key that verifies is never `(0, 0)`, since that point is off the curve. -/
theorem verify_affine_ne_zero {qx qy : Fp} {e r s : Nat}
    (h : verify (.affine qx qy) e r s = true) : ¬(qx.val = 0 ∧ qy.val = 0) := by
  rintro ⟨hx, hy⟩
  rw [show qx = 0 from Fin.ext hx, show qy = 0 from Fin.ext hy,
    verify_of_not_isOnCurve isOnCurve_affine_zero_zero] at h
  cases h

/-- Completeness: a signature from the signing operation of SEC 1 v2 §4.1.3 verifies.

The signer has a nonzero private key `d` and the nonce `k`.

`R = k G` has coordinate `x`, `r = x mod n`, and `s = k^(-1) (e + r d)`.

Neither `r` nor `s` is zero. -/
theorem verify_sign (d k : Fn) (e : Nat) (hd : d ≠ 0) {x y : Fp}
    (hR : mul k generator = .affine x y) (hr : x.val % Fn.modulus ≠ 0)
    (hs : Fn.inv k * (Fin.ofNat _ e + Fin.ofNat _ (x.val % Fn.modulus) * d) ≠ 0) :
    verify (mul d generator) e (x.val % Fn.modulus)
      (Fn.inv k * (Fin.ofNat _ e + Fin.ofNat _ (x.val % Fn.modulus) * d)).val = true :=
  laws.verify_sign d k e hd hR hr hs

/-- A point on the curve other than `O` is `k G` for a nonzero nonce `k`. -/
private theorem exists_nonce {x y : Fp} (hp : (affine x y).isOnCurve = true) :
    ∃ k : Fn, k ≠ 0 ∧ mul k generator = affine x y := by
  obtain ⟨k, hk⟩ := exists_eq_mul_generator hp
  refine ⟨k, ?_, hk.symm⟩
  rintro rfl
  -- The scalar 0 gives `O`, which is not affine.
  have hzero : mul 0 generator = infinity :=
    (toPoint_eq_zero (isOnCurve_mul 0 isOnCurve_generator)).mp
      (by rw [toPoint_mul 0 isOnCurve_generator]; exact zero_nsmul _)
  rw [hzero] at hk
  cases hk

/-- Every nonzero key has a valid signature of every hash, whatever the RFC 6979 signer returns.

The nonce of `G` or the nonce of `2 G` gives a nonzero `s`, since their `x` differ modulo `n`. -/
theorem exists_verify {d : Fn} (hd : d ≠ 0) (e : Nat) :
    ∃ r s : Nat, verify (mul d generator) e r s = true := by
  have injective := Fn.toZMod.injective
  -- One nonce gives a signature when its `r` and its `s` are nonzero.
  have signs : ∀ {x y : Fp} {k : Fn}, mul k generator = affine x y →
      x.val % Fn.modulus ≠ 0 →
      Fn.inv k * (Fin.ofNat _ e + Fin.ofNat _ (x.val % Fn.modulus) * d) ≠ 0 →
      ∃ r s : Nat, verify (mul d generator) e r s = true :=
    fun hR hr hs => ⟨_, _, verify_sign d _ e hd hR hr hs⟩
  -- The nonce of the generator `G`.
  obtain ⟨k1, hk1, hR1⟩ := exists_nonce
    (x := 0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296)
    (y := 0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5) isOnCurve_generator
  -- The nonce of `2 G`.
  obtain ⟨k2, hk2, hR2⟩ := exists_nonce
    (x := 0x7CF27B188D034F7E8A52380304B51AC3C08969E277F21B35A60B48FC47669978)
    (y := 0x07775510DB8ED040293D9AC69F7430DBBA7DADE63CE982299E04B79D227873D1)
    (by decide +kernel)
  by_cases h1 : Fn.inv k1 * (Fin.ofNat _ e + Fin.ofNat _
      ((0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296 : Fp).val
        % Fn.modulus) * d) = 0
  · by_cases h2 : Fn.inv k2 * (Fin.ofNat _ e + Fin.ofNat _
        ((0x7CF27B188D034F7E8A52380304B51AC3C08969E277F21B35A60B48FC47669978 : Fp).val
          % Fn.modulus) * d) = 0
    · -- Both `s` are zero, so `(r1 - r2) d = 0`, with `r1 ≠ r2` and `d ≠ 0`.
      exfalso
      have t1 := congrArg Fn.toZMod h1
      have t2 := congrArg Fn.toZMod h2
      rw [map_mul, Fn.toZMod_inv, map_zero, mul_eq_zero,
        or_iff_right (inv_ne_zero ((map_ne_zero_iff _ injective).mpr hk1))] at t1
      rw [map_mul, Fn.toZMod_inv, map_zero, mul_eq_zero,
        or_iff_right (inv_ne_zero ((map_ne_zero_iff _ injective).mpr hk2))] at t2
      rw [map_add, map_mul] at t1 t2
      have hdiff : (Fn.toZMod (Fin.ofNat _
          ((0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296 : Fp).val
            % Fn.modulus)) - Fn.toZMod (Fin.ofNat _
          ((0x7CF27B188D034F7E8A52380304B51AC3C08969E277F21B35A60B48FC47669978 : Fp).val
            % Fn.modulus))) * Fn.toZMod d = 0 := by
        linear_combination t1 - t2
      rcases mul_eq_zero.mp hdiff with h0 | h0
      · exact absurd (injective (sub_eq_zero.mp h0)) (by decide +kernel)
      · exact hd ((map_eq_zero_iff _ injective).mp h0)
    · exact signs hR2 (by decide +kernel) h2
  · exact signs hR1 (by decide +kernel) h1

/-- `(r, s)` and `(r, n - s)` are valid together: `n - s` rebuilds `-R`, which has the same `x`. -/
theorem verify_neg_s (q : Point) (e r : Nat) {s : Nat} (hs : 0 < s ∧ s < Fn.modulus) :
    verify q e r (Fn.modulus - s) = verify q e r s :=
  laws.verify_neg_s q e r hs

/-- A valid signature has `r` and `s` in `[1, n - 1]`, under a key on the curve other than `O`.

Its rebuilt point `R` is affine, with `x_R mod n = r`. -/
theorem verify_rebuilt {q : Point} {e r s : Nat} (hv : verify q e r s = true) :
    ∃ (hr : 0 < r ∧ r < Fn.modulus) (hs : 0 < s ∧ s < Fn.modulus),
      q ≠ .infinity ∧ q.isOnCurve = true ∧
      ∃ x y : Fp, mul (Fin.ofNat _ e * Fn.inv ⟨s, hs.2⟩) generator
        + mul ((⟨r, hr.2⟩ : Fn) * Fn.inv ⟨s, hs.2⟩) q = .affine x y ∧ x.val % Fn.modulus = r :=
  laws.verify_rebuilt hv

/-- Two signatures with the same `r`, key and message verify only if their `s` agree up to sign.

The bound `p <= r + n` makes both rebuilt points have `x = r`, so they are equal or opposite. -/
theorem verify_s_eq_or_neg {q : Point} {e r s s' : Nat}
    (hv : verify q e r s = true) (hv' : verify q e r s' = true)
    (hp : Fp.modulus ≤ r + Fn.modulus) : s' = s ∨ s' = Fn.modulus - s :=
  laws.verify_s_eq_or_neg hv hv' hp

/-- Let `(r, s)` be a valid signature under a key and a message, with `p <= r + n`.

Then `(r, s')` is valid under the same key and message exactly when `s'` is `s` or `n - s`.

Below that bound, the rebuilt point `R` may also have `x = r + n`.

Then up to four values of `s` may verify. -/
theorem verify_iff_s_eq_or_neg {q : Point} {e r s s' : Nat} (hv : verify q e r s = true)
    (hp : Fp.modulus ≤ r + Fn.modulus) :
    verify q e r s' = true ↔ s' = s ∨ s' = Fn.modulus - s :=
  laws.verify_iff_s_eq_or_neg hv hp

/-- Verification is the verifying operation of SEC 1 v2 §4.1.4, read in the group of the curve. -/
theorem verify_eq_true_iff {q : Point} {e r s : Nat} :
    -- The signature `(r, s)` of any natural number `e` is valid under `Q` exactly when these hold.
    verify q e r s = true ↔
      -- The scalars `r` and `s` lie in `[1, n - 1]`.
      (0 < r ∧ r < Fn.modulus) ∧ (0 < s ∧ s < Fn.modulus) ∧
        -- The key `Q` is not `O`.
        q ≠ .infinity ∧
        -- The key `Q` lies on the curve.
        q.isOnCurve = true ∧
        -- Some affine point `(x, y)`, so other than `O`, lies on the curve.
        ∃ x y : Fp, (affine x y).isOnCurve = true ∧
          -- It is `R = (e / s) G + (r / s) Q`, with the scalars taken modulo `n`.
          toPoint (affine x y) = ((e : ZMod Fn.modulus) / s) • toPoint generator
            + ((r : ZMod Fn.modulus) / s) • toPoint q ∧
          -- Its coordinate `x` reduced modulo `n` is `r`.
          x.val % Fn.modulus = r :=
  laws.verify_eq_true_iff

end EthLib.Cryptography.Secp256r1
