module

public import EthLib.Cryptography.Proofs.AltBn128.G2Torsion
import EthLib.Cryptography.Proofs.ScaledCurve

/-!
# Proofs: the order of the alt_bn128 twist and fast checks of `G_2`

The twist over `Fp2` is cyclic, with `q (2 p - q)` points.

`pi` is the Frobenius map of the twist, and `u` is the BN parameter.

On every point, `pi^2 - (6 u^2 + 1) pi + p = 0`.

Here `6 u^2 + 1` is the trace of the curve over `Fp`.

So three checks that read `pi` and multiples by short scalars accept exactly the points of `G_2`.

Sources: El Housni, Guillevic and Piellard, [ePrint 2022/352][ehgp], §4.2 and §4.3, Example 1.

Dai, Lin, Zhao and Zhou, [ePrint 2022/348][dlzz], §2.2, §3, Example 1 and Remark 2.

[ehgp]: https://eprint.iacr.org/2022/352
[dlzz]: https://eprint.iacr.org/2022/348
-/

@[expose] public section

namespace EthLib.Cryptography.AltBn128.Point2

open EthLib.Cryptography EthLib.Cryptography.AltBn128 WeierstrassCurve
open scoped Fin.CommRing

-- The kernel computes multiples of points over `Fp2`, deeper than the default.
set_option maxRecDepth 8000

-- Lucas certificates for the three other prime factors of the cofactor, and the factors they need.

private theorem prime_133769 : Nat.Prime 133769 :=
  Pratt.prime_of_lucas 133769 3 [(2, 3), (23, 1), (727, 1)] (by decide)
    (by
      simp only [List.forall_mem_cons]
      norm_num)
    (by decide) (by decide)

private theorem prime_268721 : Nat.Prime 268721 :=
  Pratt.prime_of_lucas 268721 3 [(2, 4), (5, 1), (3359, 1)] (by decide)
    (by
      simp only [List.forall_mem_cons]
      norm_num)
    (by decide) (by decide)

private theorem prime_601379 : Nat.Prime 601379 :=
  Pratt.prime_of_lucas 601379 2 [(2, 1), (199, 1), (1511, 1)] (by decide)
    (by
      simp only [List.forall_mem_cons]
      norm_num)
    (by decide) (by decide)

private theorem prime_1233079 : Nat.Prime 1233079 :=
  Pratt.prime_of_lucas 1233079 11 [(2, 1), (3, 1), (7, 1), (11, 1), (17, 1), (157, 1)] (by decide)
    (by
      simp only [List.forall_mem_cons]
      norm_num)
    (by decide) (by decide)

private theorem prime_1612327 : Nat.Prime 1612327 :=
  Pratt.prime_of_lucas 1612327 5 [(2, 1), (3, 1), (268721, 1)] (by decide)
    (by
      simp only [List.forall_mem_cons, prime_268721]
      norm_num)
    (by decide) (by decide)

private theorem prime_5835139 : Nat.Prime 5835139 :=
  Pratt.prime_of_lucas 5835139 3 [(2, 1), (3, 1), (61, 1), (107, 1), (149, 1)] (by decide)
    (by
      simp only [List.forall_mem_cons]
      norm_num)
    (by decide) (by decide)

private theorem prime_5864401 : Nat.Prime 5864401 :=
  Pratt.prime_of_lucas 5864401 38 [(2, 4), (3, 4), (5, 2), (181, 1)] (by decide)
    (by
      simp only [List.forall_mem_cons]
      norm_num)
    (by decide) (by decide)

private theorem prime_758568071 : Nat.Prime 758568071 :=
  Pratt.prime_of_lucas 758568071 14 [(2, 1), (5, 1), (13, 1), (5835139, 1)] (by decide)
    (by
      simp only [List.forall_mem_cons, prime_5835139]
      norm_num)
    (by decide) (by decide)

private theorem prime_17367825521 : Nat.Prime 17367825521 :=
  Pratt.prime_of_lucas 17367825521 3 [(2, 4), (5, 1), (19, 2), (601379, 1)] (by decide)
    (by
      simp only [List.forall_mem_cons, prime_601379]
      norm_num)
    (by decide) (by decide)

private theorem prime_1875725156269 : Nat.Prime 1875725156269 :=
  Pratt.prime_of_lucas 1875725156269 2 [(2, 2), (3, 3), (17367825521, 1)] (by decide)
    (by
      simp only [List.forall_mem_cons, prime_17367825521]
      norm_num)
    (by decide) (by decide)

private theorem prime_677736056450657 : Nat.Prime 677736056450657 :=
  Pratt.prime_of_lucas 677736056450657 3
    [(2, 5), (7, 1), (23, 1), (83, 1), (983, 1), (1612327, 1)] (by decide)
    (by
      simp only [List.forall_mem_cons, prime_1612327]
      norm_num)
    (by decide) (by decide)

private theorem prime_1309000310535827101 : Nat.Prime 1309000310535827101 :=
  Pratt.prime_of_lucas 1309000310535827101 2
    [(2, 2), (3, 1), (5, 2), (43, 1), (133769, 1), (758568071, 1)] (by decide)
    (by
      simp only [List.forall_mem_cons, prime_133769, prime_758568071]
      norm_num)
    (by decide) (by decide)

private theorem prime_209661715479349446893 : Nat.Prime 209661715479349446893 :=
  Pratt.prime_of_lucas 209661715479349446893 2
    [(2, 2), (77339, 1), (677736056450657, 1)] (by decide)
    (by
      simp only [List.forall_mem_cons, prime_677736056450657]
      norm_num)
    (by decide) (by decide)

private theorem prime_3458579658547348475946929 : Nat.Prime 3458579658547348475946929 :=
  Pratt.prime_of_lucas 3458579658547348475946929 3
    [(2, 4), (1031, 1), (209661715479349446893, 1)] (by decide)
    (by
      simp only [List.forall_mem_cons, prime_209661715479349446893]
      norm_num)
    (by decide) (by decide)

private theorem prime_213235097339095295568608163219551 :
    Nat.Prime 213235097339095295568608163219551 :=
  Pratt.prime_of_lucas 213235097339095295568608163219551 31
    [(2, 1), (5, 2), (1233079, 1), (3458579658547348475946929, 1)] (by decide)
    (by
      simp only [List.forall_mem_cons, prime_1233079, prime_3458579658547348475946929]
      norm_num)
    (by decide) (by decide)

private theorem prime_cofactorLarge :
    Nat.Prime 197620364512881247228717050342013327560683201906968909 :=
  Pratt.prime_of_lucas 197620364512881247228717050342013327560683201906968909 2
    [(2, 2), (3, 1), (59, 1), (1309000310535827101, 1),
     (213235097339095295568608163219551, 1)] (by decide)
    (by
      simp only [List.forall_mem_cons, prime_1309000310535827101,
        prime_213235097339095295568608163219551]
      norm_num)
    (by decide) (by decide)

-- Points whose prime orders are the three other factors of the cofactor.

private def cofactorPoint5864401 : Point2 :=
  Point2.affine
    { c0 := 18955405118131101697116283396115891806145826911743518979387621833630729329614
      c1 := 21377081038842675669857789698049804165397426417220946536639695353671416232086 }
    { c0 := 16886283992862380408087094046130554144163949442248644564049584810439117684228
      c1 := 2491507067080218051777633643289271283467487800244844795958777403201851547615 }

private def cofactorPoint1875725156269 : Point2 :=
  Point2.affine
    { c0 := 10470272995261841415081498998365080866046383964588849056818807291678014048191
      c1 := 14419841837922638529458842928725115535131559433265608643035153376100529921986 }
    { c0 := 2592885344596110987799855596237078262807469410580298326981217206445639883842
      c1 := 6099001338483660186621932182371464548825686997307443912747284980255617794845 }

private def cofactorPointLarge : Point2 :=
  Point2.affine
    { c0 := 9569397976107563889958027173034394709813551130825186993847156175151206676456
      c1 := 15753690145218912522702586020435557263063884943551849752203722385013808099739 }
    { c0 := 6930363500161554166945952610551657805650371160456698984812020476102288475965
      c1 := 12882090005462363451988998229180682894727222032581310259089618339991816497194 }

-- Unfold the recursive field power and Euclidean inverse for the coordinate checks.
private theorem isOnCurve_cofactorPoint5864401 : cofactorPoint5864401.isOnCurve = true := by
  rw [instTwistParams_eq_euclidTwist]
  with_unfolding_all decide

private theorem isOnCurve_cofactorPoint1875725156269 :
    cofactorPoint1875725156269.isOnCurve = true := by
  rw [instTwistParams_eq_euclidTwist]
  with_unfolding_all decide

private theorem isOnCurve_cofactorPointLarge : cofactorPointLarge.isOnCurve = true := by
  rw [instTwistParams_eq_euclidTwist]
  with_unfolding_all decide

private theorem mulNat_cofactorPoint5864401 :
    Point2.mulNat 5864401 cofactorPoint5864401 = Point2.infinity := by
  decide

private theorem mulNat_cofactorPoint1875725156269 :
    Point2.mulNat 1875725156269 cofactorPoint1875725156269 = Point2.infinity := by
  decide

private theorem mulNat_cofactorPointLarge :
    Point2.mulNat 197620364512881247228717050342013327560683201906968909 cofactorPointLarge =
      Point2.infinity := by
  decide

private theorem frobenius_torsionWitness :
    AltBn128.frobenius Point2.torsionWitness = Point2.mulNat 5166 Point2.torsionWitness := by
  unfold Point2.mulNat Fp2.inv
  rw [instFieldOps_eq_euclidOps]
  with_unfolding_all decide

private theorem frobenius_cofactorPoint5864401 :
    AltBn128.frobenius cofactorPoint5864401 = Point2.mulNat 5415174 cofactorPoint5864401 := by
  unfold Point2.mulNat Fp2.inv
  rw [instFieldOps_eq_euclidOps]
  with_unfolding_all decide

private theorem frobenius_cofactorPoint1875725156269 :
    AltBn128.frobenius cofactorPoint1875725156269 =
      Point2.mulNat 1368874307508 cofactorPoint1875725156269 := by
  unfold Point2.mulNat Fp2.inv
  rw [instFieldOps_eq_euclidOps]
  with_unfolding_all decide

private theorem frobenius_cofactorPointLarge :
    AltBn128.frobenius cofactorPointLarge =
      Point2.mulNat 158432335229605513038047029902729871849380703471871696 cofactorPointLarge := by
  unfold Point2.mulNat Fp2.inv
  rw [instFieldOps_eq_euclidOps]
  with_unfolding_all decide

-- On the quadratic field the Frobenius map of the twist is conjugation followed by scaling.

private def conjHom : Fp2 →+* Fp2 where
  toFun := Fp2.conj
  map_one' := by apply AltBn128.Fp2.ext <;> simp [Fp2.conj, EthLib.Cryptography.Fp2.conjugate]
  map_mul' a b := by
    apply AltBn128.Fp2.ext <;> simp [Fp2.conj, EthLib.Cryptography.Fp2.conjugate]
    ring
  map_zero' := by apply AltBn128.Fp2.ext <;> simp [Fp2.conj, EthLib.Cryptography.Fp2.conjugate]
  map_add' a b := by
    apply AltBn128.Fp2.ext <;> simp [Fp2.conj, EthLib.Cryptography.Fp2.conjugate]
    ring

-- The scaling factor is a sixth root of `9 + i`, whose square and cube are the two multipliers.

private theorem frobeniusGamma_ne_zero : Fp12.frobeniusGamma ≠ 0 := by
  intro h
  have h1 : Fp12.frobeniusGamma = { c0 := 0, c1 := 0 } := h
  revert h1
  with_unfolding_all decide

private theorem frobeniusGamma_sq : Fp12.frobeniusGamma ^ 2 = frobeniusX := by
  rw [Fp12.frobeniusGamma, frobeniusX, Fp2.powNat_eq_pow, Fp2.powNat_eq_pow, ← pow_mul]
  congr 1

private theorem frobeniusGamma_cube : Fp12.frobeniusGamma ^ 3 = frobeniusY := by
  rw [Fp12.frobeniusGamma, frobeniusY, Fp2.powNat_eq_pow, Fp2.powNat_eq_pow, ← pow_mul]
  congr 1

private theorem conj_b2_mul_frobeniusGamma6 : conjHom b2 * Fp12.frobeniusGamma ^ 6 = b2 := by
  change b2.conj * Fp12.frobeniusGamma ^ 6 = b2
  unfold b2 Fp2.inv
  rw [instFieldOps_eq_euclidOps]
  with_unfolding_all decide

private noncomputable def frobHom : twist.Point →+ twist.Point :=
  ShortWeierstrass.scaledHom conjHom frobeniusGamma_ne_zero conj_b2_mul_frobeniusGamma6

private theorem toPoint_frobenius {Q : Point2} (hQ : Q.isOnCurve = true) :
    (frobenius Q).isOnCurve = true ∧ (frobenius Q).toPoint = frobHom Q.toPoint := by
  cases Q with
  | infinity => exact ⟨rfl, rfl⟩
  | affine x y =>
    have hns := ShortWeierstrass.scaled_nonsingular conjHom Fp12.frobeniusGamma
      frobeniusGamma_ne_zero conj_b2_mul_frobeniusGamma6
      (twist_nonsingular_of ((Point2.isOnCurve_affine x y).mp hQ))
    rw [frobeniusGamma_sq, frobeniusGamma_cube] at hns
    have hc : (Point2.affine (x.conj * frobeniusX) (y.conj * frobeniusY)).isOnCurve = true :=
      (Point2.isOnCurve_affine _ _).mpr ((twist_equation_iff _ _).mp hns.1)
    refine ⟨hc, ?_⟩
    rw [AltBn128.frobenius, Point2.toPoint_affine hc, Point2.toPoint_affine hQ]
    change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    exact ⟨by rw [frobeniusGamma_sq]; rfl, by rw [frobeniusGamma_cube]; rfl⟩

-- A cube root would force the cubic residue test to return one.
private theorem cube_ne_neg_b2 (x : Fp2) : x * x * x ≠ -b2 := by
  intro h
  have hx0 : x ≠ 0 := by
    intro hx
    rw [hx, zero_mul, zero_mul] at h
    exact b2_ne_zero (neg_eq_zero.mp h.symm)
  have h1 : x ^ (Fp.modulus ^ 2 - 1) = 1 := by
    rw [← card_fp2]
    exact FiniteField.pow_card_sub_one_eq_one x hx0
  have hdiv : Fp.modulus ^ 2 - 1 = 3 * ((Fp.modulus + 1) * ((Fp.modulus - 1) / 3)) := by decide
  have h2 : ((-b2) ^ (Fp.modulus + 1)) ^ ((Fp.modulus - 1) / 3) = 1 := by
    rw [← pow_mul, ← h, show x * x * x = x ^ 3 by ring, ← pow_mul, ← hdiv, h1]
  rw [← Fp2.powNat_eq_pow, ← Fp2.powNat_eq_pow] at h2
  have hne : Fp2.powNat (Fp2.powNat (-b2) (Fp.modulus + 1)) ((Fp.modulus - 1) / 3) ≠ 1 := by
    unfold b2 Fp2.inv
    rw [instFieldOps_eq_euclidOps]
    with_unfolding_all decide
  exact hne h2

private def twistSize : Nat := Fr.modulus * (2 * Fp.modulus - Fr.modulus)

-- This Chinese remainder representative need not be trusted.

-- We check its residue separately on every summand of the proposed generator.
private def frobScalar : Nat :=
  0x57d0fa1e08ad95dbd3d02ac59d97c67e5665db452744eb5e7039e622aab3003 * 2 ^ 256 +
  0x28fe0afaa9015425f88bee43e285a6b8c3481c163bc54cf1a6b2de9f8cf76753

private theorem addOrderOf_of_prime {P : Point2} {n : Nat} (hn : Nat.Prime n)
    (hp : P.isOnCurve = true) (h0 : P ≠ infinity) (hm : mulNat n P = infinity) :
    addOrderOf P.toPoint = n := by
  have : Fact n.Prime := ⟨hn⟩
  refine addOrderOf_eq_prime ?_ (fun h ↦ h0 ((toPoint_eq_zero hp).mp h))
  rw [← toPoint_mulNat n hp, hm, toPoint_infinity]

private theorem frobHom_eigen {P : Point2} {n k : Nat} (hp : P.isOnCurve = true)
    (ho : addOrderOf P.toPoint = n) (hf : frobenius P = mulNat k P)
    (hk : k ≡ frobScalar [MOD n]) :
    addOrderOf P.toPoint = n ∧ frobHom P.toPoint = frobScalar • P.toPoint := by
  refine ⟨ho, ?_⟩
  rw [← (toPoint_frobenius hp).2, hf, toPoint_mulNat k hp, nsmul_eq_nsmul_iff_modEq, ho]
  exact hk

private theorem frobHom_eigen_add {X Y : twist.Point} {m n : Nat}
    (hx : addOrderOf X = m ∧ frobHom X = frobScalar • X)
    (hy : addOrderOf Y = n ∧ frobHom Y = frobScalar • Y) (h : Nat.Coprime m n) :
    addOrderOf (X + Y) = m * n ∧ frobHom (X + Y) = frobScalar • (X + Y) := by
  have hc : Nat.Coprime (addOrderOf X) (addOrderOf Y) := by rwa [hx.1, hy.1]
  constructor
  · rw [(AddCommute.all X Y).addOrderOf_add_eq_mul_addOrderOf_of_coprime hc, hx.1, hy.1]
  · rw [map_add, hx.2, hy.2, nsmul_add]

private noncomputable def fullGenerator : twist.Point :=
  generator.toPoint + torsionWitness.toPoint + cofactorPoint5864401.toPoint +
    cofactorPoint1875725156269.toPoint + cofactorPointLarge.toPoint

private theorem fullGenerator_spec :
    addOrderOf fullGenerator = twistSize ∧
      frobHom fullGenerator = frobScalar • fullGenerator := by
  have h0 := frobHom_eigen isOnCurve_generator addOrderOf_generator frobenius_generator
    (by decide)
  have h1 := frobHom_eigen isOnCurve_torsionWitness addOrderOf_torsionWitness
    frobenius_torsionWitness (by decide)
  have h2 := frobHom_eigen isOnCurve_cofactorPoint5864401
    (addOrderOf_of_prime prime_5864401 isOnCurve_cofactorPoint5864401 (by decide)
      mulNat_cofactorPoint5864401) frobenius_cofactorPoint5864401 (by decide)
  have h3 := frobHom_eigen isOnCurve_cofactorPoint1875725156269
    (addOrderOf_of_prime prime_1875725156269 isOnCurve_cofactorPoint1875725156269 (by decide)
      mulNat_cofactorPoint1875725156269) frobenius_cofactorPoint1875725156269 (by decide)
  have h4 := frobHom_eigen isOnCurve_cofactorPointLarge
    (addOrderOf_of_prime prime_cofactorLarge isOnCurve_cofactorPointLarge (by decide)
      mulNat_cofactorPointLarge) frobenius_cofactorPointLarge (by decide)
  have h01 := frobHom_eigen_add h0 h1 (by decide)
  have h012 := frobHom_eigen_add h01 h2 (by decide)
  have h0123 := frobHom_eigen_add h012 h3 (by decide)
  have h := frobHom_eigen_add h0123 h4 (by decide)
  exact ⟨h.1.trans (by decide), h.2⟩

-- At most `2 p^2 + 1` points leaves room for twice the proposed order, but not three times.
private theorem twist_card : Nat.card twist.Point = twistSize := by
  obtain ⟨m, hm⟩ : twistSize ∣ Nat.card twist.Point :=
    fullGenerator_spec.1 ▸ addOrderOf_dvd_natCard fullGenerator
  have hlt : m < 3 := by
    apply Nat.lt_of_mul_lt_mul_left (a := twistSize)
    rw [← hm]
    exact lt_of_le_of_lt card_point_le (by decide)
  have h0 : m ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hm
    exact Nat.card_pos.ne' hm
  rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
  · simpa only [mul_one] using hm
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨X, hX⟩ := exists_prime_addOrderOf_dvd_card' 2 (hm ▸ dvd_mul_left 2 _)
    exfalso
    refine ShortWeierstrass.addOrderOf_ne_two (a := 0) (b := b2) fp2_two_ne_zero ?_ X hX
    simpa only [zero_mul, add_zero, ne_eq, add_eq_zero_iff_eq_neg] using cube_ne_neg_b2

-- The generator spans the entire group, so its scalar describes the map on every point.
private theorem frob_eq_smul (X : twist.Point) : frobHom X = frobScalar • X := by
  have htop : AddSubgroup.zmultiples fullGenerator = ⊤ :=
    AddSubgroup.eq_top_of_card_eq _
      (by rw [Nat.card_zmultiples, fullGenerator_spec.1, twist_card])
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (htop ▸ AddSubgroup.mem_top X)
  rw [map_zsmul, fullGenerator_spec.2]
  exact (map_zsmul (nsmulAddMonoidHom frobScalar) k fullGenerator).symm

private theorem order_dvd (X : twist.Point) : addOrderOf X ∣ twistSize :=
  twist_card ▸ addOrderOf_dvd_natCard X

-- Equality of two multiples tests divisibility of their difference by the point order.

-- That order divides the group order, so the gcd with the group order keeps the divisibility.
private theorem scalar_test (X : twist.Point) {a b : Nat} (hle : a ≤ b)
    (hg : Nat.gcd (b - a) twistSize = Fr.modulus) :
    Fr.modulus • X = 0 ↔ a • X = b • X := by
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_nsmul_iff_modEq,
    Nat.modEq_iff_dvd' hle, ← hg, Nat.dvd_gcd_iff, and_iff_left (order_dvd X)]

private theorem trace_eq (X : twist.Point) :
    frobHom (frobHom X) + Fp.modulus • X = (6 * BN_U ^ 2 + 1) • frobHom X := by
  simp only [frob_eq_smul, ← mul_smul, ← add_nsmul, nsmul_eq_nsmul_iff_modEq]
  exact Nat.ModEq.of_dvd (order_dvd X) (by decide)

private theorem square_seed_test (X : twist.Point) :
    Fr.modulus • X = 0 ↔ frobHom X = (6 * BN_U ^ 2) • X := by
  rw [frob_eq_smul]
  exact (scalar_test X (by decide) (by decide)).trans eq_comm

private theorem ate_test (X : twist.Point) :
    Fr.modulus • X = 0 ↔
      (6 * BN_U + 2) • X + frobHom X + frobHom (frobHom (frobHom X)) = frobHom (frobHom X) := by
  simp only [frob_eq_smul, ← mul_smul, ← add_nsmul]
  exact (scalar_test X (by decide) (by decide)).trans eq_comm

private theorem seed_test (X : twist.Point) :
    Fr.modulus • X = 0 ↔
      (BN_U + 1) • X + frobHom (BN_U • X) + frobHom (frobHom (BN_U • X)) =
        frobHom (frobHom (frobHom ((2 * BN_U) • X))) := by
  simp only [frob_eq_smul, ← mul_smul, ← add_nsmul]
  exact scalar_test X (by decide) (by decide)

/-- The alt_bn128 twist over `Fp2` has exactly `q (2 p - q)` points.

Source: [ePrint 2022/352](https://eprint.iacr.org/2022/352), §4.3, Example 1, the cofactor `c2`. -/
theorem card_twist_point :
    -- The number of points on the twist is the subgroup order times the cofactor `2 p - q`.
    Nat.card twist.Point = Fr.modulus * (2 * Fp.modulus - Fr.modulus) :=
  twist_card

/-- The alt_bn128 twist over `Fp2` is a cyclic group. -/
instance isAddCyclic_twist_point : IsAddCyclic twist.Point :=
  isAddCyclic_of_addOrderOf_eq_card fullGenerator (fullGenerator_spec.1.trans twist_card.symm)

/-- On every twist point, the Frobenius map `pi` satisfies `pi^2 - t pi + p = 0`, `t = 6 u^2 + 1`.

`t` is the trace of the curve over `Fp`, so `t = p + 1 - q`.

Source: [ePrint 2022/348](https://eprint.iacr.org/2022/348), §2.2, equation (2). -/
theorem frobenius_charpoly {Q : Point2}
    -- The point lies on the twist curve.
    (hQ : Q.isOnCurve = true) :
    -- `pi^2(Q) + p Q = (6 u^2 + 1) pi(Q)`.
    frobenius (frobenius Q) + mulNat Fp.modulus Q = mulNat (6 * BN_U ^ 2 + 1) (frobenius Q) := by
  obtain ⟨h1, e1⟩ := toPoint_frobenius hQ
  obtain ⟨h2, e2⟩ := toPoint_frobenius h1
  have hp := isOnCurve_mulNat Fp.modulus hQ
  have ht := isOnCurve_mulNat (6 * BN_U ^ 2 + 1) h1
  rw [← toPoint_inj (isOnCurve_add h2 hp) ht, toPoint_add h2 hp,
    toPoint_mulNat _ hQ, toPoint_mulNat _ h1, e2, e1]
  exact trace_eq Q.toPoint

/-- Fast `G_2` subgroup check `pi(Q) = (6 u^2) Q`.

Source: [ePrint 2022/352](https://eprint.iacr.org/2022/352), §4.3, Proposition 3. -/
theorem mulNat_order_eq_infinity_iff_frobenius {Q : Point2}
    -- The point lies on the twist curve.
    (hQ : Q.isOnCurve = true) :
    -- `q Q = O` exactly when the Frobenius map acts on `Q` as `6 u^2`.
    mulNat Fr.modulus Q = infinity ↔ frobenius Q = mulNat (6 * BN_U ^ 2) Q := by
  obtain ⟨h1, e1⟩ := toPoint_frobenius hQ
  rw [mulNat_order_eq_infinity_iff hQ, ← toPoint_inj h1 (isOnCurve_mulNat _ hQ),
    toPoint_mulNat _ hQ, e1]
  exact square_seed_test Q.toPoint

/-- Fast `G_2` subgroup check `(6 u + 2) Q + pi(Q) + pi^3(Q) = pi^2(Q)`.

`6 u + 2` is the count of the Miller loop.

Source: [ePrint 2022/348](https://eprint.iacr.org/2022/348), §3, Remark 2, the vector `V2`. -/
theorem mulNat_order_eq_infinity_iff_ate {Q : Point2}
    -- The point lies on the twist curve.
    (hQ : Q.isOnCurve = true) :
    -- `q Q = O` exactly when `Q` passes the check.
    mulNat Fr.modulus Q = infinity ↔
      mulNat (6 * BN_U + 2) Q + frobenius Q + frobenius (frobenius (frobenius Q)) =
        frobenius (frobenius Q) := by
  obtain ⟨h1, e1⟩ := toPoint_frobenius hQ
  obtain ⟨h2, e2⟩ := toPoint_frobenius h1
  obtain ⟨h3, e3⟩ := toPoint_frobenius h2
  have hs := isOnCurve_mulNat (6 * BN_U + 2) hQ
  have hsum := isOnCurve_add hs h1
  rw [mulNat_order_eq_infinity_iff hQ, ← toPoint_inj (isOnCurve_add hsum h3) h2,
    toPoint_add hsum h3, toPoint_add hs h1, toPoint_mulNat _ hQ, e3, e2, e1]
  exact ate_test Q.toPoint

/-- Fast `G_2` subgroup check `(u + 1) Q + pi(u Q) + pi^2(u Q) = pi^3(2 u Q)`.

Source: [ePrint 2022/348](https://eprint.iacr.org/2022/348), §3, Example 1. -/
theorem mulNat_order_eq_infinity_iff_seed {Q : Point2}
    -- The point lies on the twist curve.
    (hQ : Q.isOnCurve = true) :
    -- `q Q = O` exactly when `Q` passes the check.
    mulNat Fr.modulus Q = infinity ↔
      mulNat (BN_U + 1) Q + frobenius (mulNat BN_U Q) + frobenius (frobenius (mulNat BN_U Q)) =
        frobenius (frobenius (frobenius (mulNat (2 * BN_U) Q))) := by
  have hu := isOnCurve_mulNat BN_U hQ
  obtain ⟨h1, e1⟩ := toPoint_frobenius hu
  obtain ⟨h2, e2⟩ := toPoint_frobenius h1
  obtain ⟨g1, f1⟩ := toPoint_frobenius (isOnCurve_mulNat (2 * BN_U) hQ)
  obtain ⟨g2, f2⟩ := toPoint_frobenius g1
  obtain ⟨g3, f3⟩ := toPoint_frobenius g2
  have hs := isOnCurve_mulNat (BN_U + 1) hQ
  have hs1 := isOnCurve_add hs h1
  rw [mulNat_order_eq_infinity_iff hQ, ← toPoint_inj (isOnCurve_add hs1 h2) g3,
    toPoint_add hs1 h2, toPoint_add hs h1, f3, f2, f1, e2, e1, toPoint_mulNat (BN_U + 1) hQ,
    toPoint_mulNat BN_U hQ, toPoint_mulNat (2 * BN_U) hQ]
  exact seed_test Q.toPoint

end EthLib.Cryptography.AltBn128.Point2
