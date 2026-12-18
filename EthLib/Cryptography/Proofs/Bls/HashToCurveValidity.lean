module

public import EthLib.Cryptography.Proofs.Bls.Isogeny
public import EthLib.Cryptography.Proofs.Bls.HashToCurveMap
public import EthLib.Base.Proofs.Except

/-!
# Proofs: the hash to G2 returns a valid point

Source: RFC 9380 §8.8.2 and Appendix G.3.

The endomorphisms and the cofactor clearing keep a point on the twist.

So the hash to G2 succeeds on every nonempty tag and returns a nonsingular point.

It rejects an empty tag, as RFC 9380 §3.1 requires.

Subgroup membership is proved elsewhere.
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.HashToCurve

open EthLib.Cryptography.Bls


/-- The constant of `psi2` is a cube root of unity. -/
theorem c1Psi2_cube : (c1Psi2 : Fp2) ^ 3 = 1 := by
  decide_eq_at_model [map_c1Psi2]

/-- The cube of the first constant of `psi` is the square of the second. -/
theorem c1Psi_cube : (c1Psi : Fp2) ^ 3 = c2Psi ^ 2 := by
  decide_eq_at_model [map_c1Psi, map_c2Psi]

/-- The square of the second constant of `psi` times the conjugate of `b'` is `b'`.

Here `b' = 4 (1 + i)` is the coefficient of the twist. -/
theorem c2Psi_twist : (c2Psi : Fp2) ^ 2 * G2.bTwist.conjugate = G2.bTwist := by
  decide_eq_at_model [map_c2Psi, G2.map_bTwist]

private theorem toAffine_equation {P : G2} (hP : G2.Valid P)
    (hz : P.z.isZero = false) :
    P.toAffine.2 * P.toAffine.2 = P.toAffine.1 * P.toAffine.1 * P.toAffine.1 + G2.bTwist := by
  have heq := G2.valid_equation hP
  simp only [G2.rep_x, G2.rep_y, G2.rep_z] at heq
  have hn : P.z ≠ 0 := by
    intro h
    have := Fp2.isZero_iff.mpr h
    rw [hz] at this
    cases this
  simp only [G1.toAffine, Fp2.fieldOps_isZero, hz, Bool.false_eq_true, ↓reduceIte]
  change (P.y * (P.z⁻¹ * P.z⁻¹ * P.z⁻¹)) * (P.y * (P.z⁻¹ * P.z⁻¹ * P.z⁻¹)) =
    (P.x * (P.z⁻¹ * P.z⁻¹)) * (P.x * (P.z⁻¹ * P.z⁻¹)) * (P.x * (P.z⁻¹ * P.z⁻¹)) + G2.bTwist
  field_simp
  linear_combination heq

open WeierstrassCurve.Jacobian in
/-- On a finite point, `psi` rescales the image of the affine form by the conjugate of `Z`. -/
theorem rep_psi (P : G2) (hz : P.z.isZero = false) :
    G2.rep (psi P) = P.z.conjugate •
      G2.rep { x := c1Psi * P.toAffine.1.conjugate
               y := c2Psi * P.toAffine.2.conjugate
               z := Fp2.one } := by
  have hc : P.z.conjugate ≠ 0 := fun h0 => by
    rw [← Fp2.conjugate_isZero, Fp2.isZero_iff.mpr h0] at hz
    cases hz
  have hi := mul_inv_cancel₀ hc
  unfold psi
  simp only [hz, Bool.false_eq_true, ↓reduceIte]
  rw [G2.toAffine_eq_mul_inv P hz]
  apply G2.rep_eq_smul <;> simp only [Fp2.conjugate_mul, Fp2.conjugate_inv]
  · linear_combination
      (-(c1Psi * P.x.conjugate) * (P.z.conjugate * P.z.conjugate⁻¹ + 1)) * hi
  · linear_combination (-(c2Psi * P.y.conjugate) *
      ((P.z.conjugate * P.z.conjugate⁻¹) ^ 2 + P.z.conjugate * P.z.conjugate⁻¹ + 1)) * hi

open WeierstrassCurve.Jacobian in
private theorem rep_psi2 (P : G2) (hz : P.z.isZero = false) :
    G2.rep (psi2 P) =
        P.z • G2.rep { x := c1Psi2 * P.toAffine.1, y := -P.toAffine.2, z := Fp2.one } := by
  have hz0 : P.z ≠ 0 := fun h0 => by rw [Fp2.isZero_iff.mpr h0] at hz; cases hz
  have hi := mul_inv_cancel₀ hz0
  unfold psi2
  simp only [hz, Bool.false_eq_true, ↓reduceIte]
  rw [G2.toAffine_eq_mul_inv P hz]
  apply G2.rep_eq_smul
  · linear_combination (-(c1Psi2 * P.x) * (P.z * P.z⁻¹ + 1)) * hi
  · linear_combination (P.y * ((P.z * P.z⁻¹) ^ 2 + P.z * P.z⁻¹ + 1)) * hi

/-- `psi` preserves `G2.Valid` (`RFC 9380 Appendix G.3`). -/
theorem psi_valid {P : G2} (hP : G2.Valid P) : G2.Valid (psi P) := by
  cases hz : P.z.isZero
  · have hu : IsUnit P.z.conjugate := by
      refine IsUnit.mk0 _ (G1.Law.z_ne_zero Fp2.embedding fun h => ?_)
      have h' : P.z.conjugate.isZero = true := h
      rw [Fp2.conjugate_isZero, hz] at h'
      cases h'
    show G2.curve.Nonsingular (G2.rep (psi P))
    rw [rep_psi P hz, WeierstrassCurve.Jacobian.nonsingular_smul _ hu]
    apply G2.valid_of_affine_equation
    have heq := congrArg Fp2.conjugate (toAffine_equation hP hz)
    simp only [Fp2.conjugate_mul, Fp2.conjugate_add] at heq
    have hc := c1Psi_cube
    have hb := c2Psi_twist
    linear_combination c2Psi ^ 2 * heq - P.toAffine.1.conjugate ^ 3 * hc + hb
  · simpa [psi, hz] using hP

/-- `psi2` preserves `G2.Valid` (`RFC 9380 Appendix G.3`). -/
theorem psi2_valid {P : G2} (hP : G2.Valid P) : G2.Valid (psi2 P) := by
  cases hz : P.z.isZero
  · have hu : IsUnit P.z := IsUnit.mk0 _ (G1.Law.z_ne_zero Fp2.embedding (by simp [Fp2.fieldOps_isZero, hz]))
    show G2.curve.Nonsingular (G2.rep (psi2 P))
    rw [rep_psi2 P hz, WeierstrassCurve.Jacobian.nonsingular_smul _ hu]
    apply G2.valid_of_affine_equation
    have heq := toAffine_equation hP hz
    linear_combination heq - P.toAffine.1 ^ 3 * c1Psi2_cube
  · simpa [psi2, hz] using hP

/-- Multiplication by the negative BLS parameter preserves `G2.Valid`. -/
theorem mulNegX_valid {P : G2} (hP : G2.Valid P) : G2.Valid (mulNegX P) :=
  G2.valid_neg (G2.valid_mulNat hP blsX)

/-- `clearCofactor` preserves `G2.Valid` (`RFC 9380 Appendix G.3`). -/
theorem clearCofactor_valid {P : G2} (hP : G2.Valid P) : G2.Valid (clearCofactor P) := by
  unfold clearCofactor
  apply G2.valid_add
  · apply G2.valid_add
    · apply G2.valid_add
      · exact G2.valid_add (psi2_valid (G2.valid_double hP)) (G2.valid_neg (psi_valid hP))
      · exact mulNegX_valid (G2.valid_add (mulNegX_valid hP) (psi_valid hP))
    · exact G2.valid_neg (mulNegX_valid hP)
  · exact G2.valid_neg hP

/-! ## Twist endomorphism identities at infinity and negation -/

/-- `psi` fixes the point at infinity. -/
@[simp]
theorem psi_zero : psi (G2.zero : G2) = G2.zero := by
  unfold psi
  have hz : (G2.zero : G2).z.isZero = true := Fp2.isZero_iff.mpr rfl
  simp [hz]

/-- `psi2` fixes the point at infinity. -/
@[simp]
theorem psi2_zero : psi2 (G2.zero : G2) = G2.zero := by
  unfold psi2
  have hz : (G2.zero : G2).z.isZero = true := Fp2.isZero_iff.mpr rfl
  simp [hz]

/-- On finite points, `psi2` negates the Jacobian `y` coordinate. -/
theorem psi2_neg_y (P : G2) (hp : P.z.isZero = false) :
    (psi2 P).y = -P.y := by
  unfold psi2
  simp [hp]

/-- `psi2` commutes with curve negation. -/
theorem psi2_neg (P : G2) : psi2 (G2.neg P) = G2.neg (psi2 P) := by
  unfold psi2 G2.neg
  dsimp only
  by_cases hp : P.z.isZero = true
  · simp [hp]
  · simp [hp]

/-- Every successful `hashToG2` output clears the cofactor of a nonsingular point on the twist. -/
theorem hashToG2_eq_clearCofactor {msg dst : ByteArray} {P : G2}
    (h : hashToG2 msg dst = .ok P) : ∃ Q : G2, G2.Valid Q ∧ P = clearCofactor Q := by
  -- Each step is rewritten, never reduced, so the kernel never evaluates field arithmetic.
  rw [hashToG2] at h
  cases hf : (hashToFieldFp2 msg dst 2 : Except BlsError (Vector Fp2 2)) with
  | error e => rw [hf] at h; cases h
  | ok us =>
    rw [hf, Base.ok_bind] at h
    exact ⟨_, G2.valid_add (simpleSwu_isoMapG2_valid _) (simpleSwu_isoMapG2_valid _),
      (Except.ok.inj h).symm⟩

/-- Every successful `hashToG2` output is a nonsingular point on the BLS12-381 twist. -/
theorem hashToG2_valid {msg dst : ByteArray} {P : G2}
    (h : hashToG2 msg dst = .ok P) : G2.Valid P := by
  obtain ⟨Q, hQ, hP⟩ := hashToG2_eq_clearCofactor h
  rw [hP]
  exact clearCofactor_valid hQ

/-- The message expansion rejects an empty tag, which RFC 9380 §3.1 forbids. -/
theorem expandMessageXmd_of_size_eq_zero (msg dst : ByteArray) (lenInBytes : Nat)
    (hdst : dst.size = 0) :
    expandMessageXmd msg dst lenInBytes = .error .expandMessageEmptyDst := by
  unfold expandMessageXmd
  simp only [hdst, ↓reduceIte]
  rfl

/-- The message expansion succeeds on every message and nonempty tag, for 256 bytes. -/
theorem expandMessageXmd_256_ok (msg dst : ByteArray) (hdst : dst.size ≠ 0) :
    ∃ uniform, expandMessageXmd msg dst 256 = .ok uniform := by
  unfold expandMessageXmd
  dsimp only [bind, Except.bind, pure, Except.pure]
  rw [ite_eq_right hdst, ite_eq_right (by decide), ite_eq_right (by decide),
    Std.Legacy.Range.forIn_eq_forIn_range']
  exact ⟨_, rfl⟩

/-- The hash to the field succeeds on every message and nonempty tag, for two elements. -/
theorem hashToFieldFp2_two_ok (msg dst : ByteArray) (hdst : dst.size ≠ 0) :
    ∃ us : Vector Fp2 2, hashToFieldFp2 msg dst 2 = .ok us := by
  obtain ⟨uniform, hunif⟩ := expandMessageXmd_256_ok msg dst hdst
  unfold hashToFieldFp2
  rw [show 2 * 2 * 64 = 256 from rfl, hunif]
  dsimp only [bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl⟩

/-- The hash to `G2` succeeds on every message and nonempty tag, with a valid point. -/
theorem hashToG2_total (msg dst : ByteArray) (hdst : dst.size ≠ 0) :
    ∃ P : G2, hashToG2 msg dst = .ok P ∧ G2.Valid P := by
  obtain ⟨us, hus⟩ := hashToFieldFp2_two_ok msg dst hdst
  refine ⟨_, ?_, clearCofactor_valid (G2.valid_add (simpleSwu_isoMapG2_valid us[0])
    (simpleSwu_isoMapG2_valid us[1]))⟩
  rw [hashToG2, hus, Base.ok_bind]
  rfl

/-- The hash to `G2` rejects an empty tag, which RFC 9380 §3.1 forbids. -/
theorem hashToG2_of_size_eq_zero (msg dst : ByteArray) (hdst : dst.size = 0) :
    (hashToG2 msg dst : Except BlsError G2) = .error .expandMessageEmptyDst := by
  unfold hashToG2 hashToFieldFp2
  rw [expandMessageXmd_of_size_eq_zero msg dst _ hdst]
  rfl

end EthLib.Cryptography.Bls.HashToCurve
