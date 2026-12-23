module

public import EthLib.Cryptography.Proofs.AltBn128.G2Torsion
import EthLib.Cryptography.Proofs.ScaledCurve

/-!
# Order, Frobenius law, and fast subgroup checks on the alt_bn128 twist

Proves the cyclic order `q * (2 * p - q)` and Frobenius law of the alt_bn128 sextic twist.

Also proves three fast `G_2` subgroup checks (Dai et al., ePrint 2021/1130) and cofactor fibers.
-/

namespace EthLib.Cryptography.AltBn128.Point2

open EthLib.Cryptography EthLib.Cryptography.AltBn128 WeierstrassCurve
open scoped Fin.CommRing

set_option maxRecDepth 8000

-- Lucas certificates for the three additional prime orders in the cofactor.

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

private theorem prime_r4 :
    Nat.Prime 197620364512881247228717050342013327560683201906968909 :=
  Pratt.prime_of_lucas 197620364512881247228717050342013327560683201906968909 2
    [(2, 2), (3, 1), (59, 1), (1309000310535827101, 1),
     (213235097339095295568608163219551, 1)] (by decide)
    (by
      simp only [List.forall_mem_cons, prime_1309000310535827101,
        prime_213235097339095295568608163219551]
      norm_num)
    (by decide) (by decide)

-- The three factors beyond the order of torsionWitness.

private def w2 : Point2 :=
  Point2.affine
    { c0 := 18955405118131101697116283396115891806145826911743518979387621833630729329614
      c1 := 21377081038842675669857789698049804165397426417220946536639695353671416232086 }
    { c0 := 16886283992862380408087094046130554144163949442248644564049584810439117684228
      c1 := 2491507067080218051777633643289271283467487800244844795958777403201851547615 }

private def w3 : Point2 :=
  Point2.affine
    { c0 := 10470272995261841415081498998365080866046383964588849056818807291678014048191
      c1 := 14419841837922638529458842928725115535131559433265608643035153376100529921986 }
    { c0 := 2592885344596110987799855596237078262807469410580298326981217206445639883842
      c1 := 6099001338483660186621932182371464548825686997307443912747284980255617794845 }

private def w4 : Point2 :=
  Point2.affine
    { c0 := 9569397976107563889958027173034394709813551130825186993847156175151206676456
      c1 := 15753690145218912522702586020435557263063884943551849752203722385013808099739 }
    { c0 := 6930363500161554166945952610551657805650371160456698984812020476102288475965
      c1 := 12882090005462363451988998229180682894727222032581310259089618339991816497194 }

-- Unfold the recursive field power and Euclidean inverse for the coordinate checks.
private theorem isOnCurve_w2 : w2.isOnCurve = true := by
  rw [instTwistParams_eq_euclidTwist]
  with_unfolding_all decide

private theorem isOnCurve_w3 : w3.isOnCurve = true := by
  rw [instTwistParams_eq_euclidTwist]
  with_unfolding_all decide

private theorem isOnCurve_w4 : w4.isOnCurve = true := by
  rw [instTwistParams_eq_euclidTwist]
  with_unfolding_all decide

private theorem mulNat_w2 : Point2.mulNat 5864401 w2 = Point2.infinity := by
  decide

private theorem mulNat_w3 : Point2.mulNat 1875725156269 w3 = Point2.infinity := by
  decide

private theorem mulNat_w4 :
    Point2.mulNat 197620364512881247228717050342013327560683201906968909 w4 = Point2.infinity := by
  decide

private theorem frob_w1 :
    AltBn128.frobenius Point2.torsionWitness = Point2.mulNat 5166 Point2.torsionWitness := by
  unfold Point2.mulNat Fp2.inv
  rw [instFieldOps_eq_euclidOps]
  with_unfolding_all decide

private theorem frob_w2 :
    AltBn128.frobenius w2 = Point2.mulNat 5415174 w2 := by
  unfold Point2.mulNat Fp2.inv
  rw [instFieldOps_eq_euclidOps]
  with_unfolding_all decide

private theorem frob_w3 :
    AltBn128.frobenius w3 = Point2.mulNat 1368874307508 w3 := by
  unfold Point2.mulNat Fp2.inv
  rw [instFieldOps_eq_euclidOps]
  with_unfolding_all decide

private theorem frob_w4 :
    AltBn128.frobenius w4 =
      Point2.mulNat 158432335229605513038047029902729871849380703471871696 w4 := by
  unfold Point2.mulNat Fp2.inv
  rw [instFieldOps_eq_euclidOps]
  with_unfolding_all decide

-- On the quadratic field the twist map is conjugation followed by scaling.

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

-- Its square and cube are exactly the two coordinate multipliers.
private def gamma : Fp2 := Fp2.powNat { c0 := 9, c1 := 1 } ((Fp.modulus - 1) / 6)

private theorem gamma_ne_zero : gamma ≠ 0 := by
  intro h
  have h1 : gamma = { c0 := 0, c1 := 0 } := h
  revert h1
  with_unfolding_all decide

private theorem gamma_sq : gamma ^ 2 = frobeniusX := by
  rw [gamma, frobeniusX, Fp2.powNat_eq_pow, Fp2.powNat_eq_pow, ← pow_mul]
  congr 1

private theorem gamma_cube : gamma ^ 3 = frobeniusY := by
  rw [gamma, frobeniusY, Fp2.powNat_eq_pow, Fp2.powNat_eq_pow, ← pow_mul]
  congr 1

private theorem conj_b2_mul_gamma6 : conjHom b2 * gamma ^ 6 = b2 := by
  change b2.conj * gamma ^ 6 = b2
  unfold b2 Fp2.inv
  rw [instFieldOps_eq_euclidOps]
  with_unfolding_all decide

private noncomputable def frobHom : twist.Point →+ twist.Point :=
  ShortWeierstrass.scaledHom conjHom gamma_ne_zero conj_b2_mul_gamma6

private theorem toPoint_frobenius {Q : Point2} (hQ : Q.isOnCurve = true) :
    (frobenius Q).isOnCurve = true ∧ (frobenius Q).toPoint = frobHom Q.toPoint := by
  cases Q with
  | infinity => exact ⟨rfl, rfl⟩
  | affine x y =>
    have hns := ShortWeierstrass.scaled_nonsingular conjHom gamma
      gamma_ne_zero conj_b2_mul_gamma6
      (twist_nonsingular_of ((Point2.isOnCurve_affine x y).mp hQ))
    rw [gamma_sq, gamma_cube] at hns
    have hc : (Point2.affine (x.conj * frobeniusX) (y.conj * frobeniusY)).isOnCurve = true :=
      (Point2.isOnCurve_affine _ _).mpr ((twist_equation_iff _ _).mp hns.1)
    refine ⟨hc, ?_⟩
    rw [AltBn128.frobenius, Point2.toPoint_affine hc, Point2.toPoint_affine hQ]
    change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    exact ⟨by rw [gamma_sq]; rfl, by rw [gamma_cube]; rfl⟩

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

open AltBn128.Point2

private def cofactor : Nat := 2 * Fp.modulus - Fr.modulus

private def twistSize : Nat := Fr.modulus * cofactor

-- This Chinese remainder representative need not be trusted.

-- We check its residue separately on every summand of the proposed generator.
private def frobScalar : Nat :=
  0x57d0fa1e08ad95dbd3d02ac59d97c67e5665db452744eb5e7039e622aab3003 * 2 ^ 256 +
  0x28fe0afaa9015425f88bee43e285a6b8c3481c163bc54cf1a6b2de9f8cf76753

private theorem frob_generator :
    frobenius generator = mulNat (Fp.modulus % Fr.modulus) generator := by
  unfold Point2.mulNat Fp2.inv
  rw [instFieldOps_eq_euclidOps]
  with_unfolding_all decide

private theorem prime_order {P : Point2} {n : Nat} (hn : Nat.Prime n)
    (hp : P.isOnCurve = true) (h0 : P ≠ infinity) (hm : mulNat n P = infinity) :
    addOrderOf P.toPoint = n := by
  have : Fact n.Prime := ⟨hn⟩
  refine addOrderOf_eq_prime ?_ (fun h ↦ h0 ((toPoint_eq_zero hp).mp h))
  rw [← toPoint_mulNat n hp, hm, toPoint_infinity]

private theorem component {P : Point2} {n k : Nat} (hp : P.isOnCurve = true)
    (ho : addOrderOf P.toPoint = n) (hf : frobenius P = mulNat k P)
    (hk : k ≡ frobScalar [MOD n]) :
    addOrderOf P.toPoint = n ∧ frobHom P.toPoint = frobScalar • P.toPoint := by
  refine ⟨ho, ?_⟩
  rw [← (toPoint_frobenius hp).2, hf, toPoint_mulNat k hp, nsmul_eq_nsmul_iff_modEq, ho]
  exact hk

private theorem combine {X Y : twist.Point} {m n : Nat}
    (hx : addOrderOf X = m ∧ frobHom X = frobScalar • X)
    (hy : addOrderOf Y = n ∧ frobHom Y = frobScalar • Y) (h : Nat.Coprime m n) :
    addOrderOf (X + Y) = m * n ∧ frobHom (X + Y) = frobScalar • (X + Y) := by
  have hc : Nat.Coprime (addOrderOf X) (addOrderOf Y) := by rwa [hx.1, hy.1]
  constructor
  · rw [(AddCommute.all X Y).addOrderOf_add_eq_mul_addOrderOf_of_coprime hc, hx.1, hy.1]
  · rw [map_add, hx.2, hy.2, nsmul_add]

private noncomputable def fullGenerator : twist.Point :=
  generator.toPoint + torsionWitness.toPoint + w2.toPoint + w3.toPoint + w4.toPoint

private theorem generator_spec :
    addOrderOf fullGenerator = twistSize ∧ frobHom fullGenerator = frobScalar • fullGenerator := by
  have h0 := component isOnCurve_generator addOrderOf_generator frob_generator (by decide)
  have h1 := component isOnCurve_torsionWitness addOrderOf_torsionWitness frob_w1 (by decide)
  have h2 := component isOnCurve_w2
    (prime_order prime_5864401 isOnCurve_w2 (by decide) mulNat_w2) frob_w2 (by decide)
  have h3 := component isOnCurve_w3
    (prime_order prime_1875725156269 isOnCurve_w3 (by decide) mulNat_w3) frob_w3 (by decide)
  have h4 := component isOnCurve_w4
    (prime_order prime_r4 isOnCurve_w4 (by decide) mulNat_w4) frob_w4 (by decide)
  have h01 := combine h0 h1 (by decide)
  have h012 := combine h01 h2 (by decide)
  have h0123 := combine h012 h3 (by decide)
  have h := combine h0123 h4 (by decide)
  exact ⟨h.1.trans (by decide), h.2⟩

-- The elementary point bound leaves room for twice the proposed order, but not three times.
private theorem twist_card : Nat.card twist.Point = twistSize := by
  obtain ⟨m, hm⟩ : twistSize ∣ Nat.card twist.Point :=
    generator_spec.1 ▸ addOrderOf_dvd_natCard fullGenerator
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
    AddSubgroup.eq_top_of_card_eq _ (by rw [Nat.card_zmultiples, generator_spec.1, twist_card])
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (htop ▸ AddSubgroup.mem_top X)
  rw [map_zsmul, generator_spec.2]
  exact (map_zsmul (nsmulAddMonoidHom frobScalar) k fullGenerator).symm

private theorem order_dvd (X : twist.Point) : addOrderOf X ∣ twistSize :=
  twist_card ▸ addOrderOf_dvd_natCard X

-- Equality of two multiples tests divisibility of their difference by the point order.

-- Taking the gcd with the group order preserves this divisibility, including at zero.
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
      ATE_LOOP_COUNT • X + frobHom X + frobHom (frobHom (frobHom X)) = frobHom (frobHom X) := by
  simp only [frob_eq_smul, ← mul_smul, ← add_nsmul]
  exact (scalar_test X (by decide) (by decide)).trans eq_comm

private theorem seed_test (X : twist.Point) :
    Fr.modulus • X = 0 ↔
      let X1 := frobHom X
      let X2 := frobHom X1
      let X3 := frobHom X2
      BN_U • (X + X1 + X2 + -(X3 + X3)) + X = 0 := by
  let k := frobScalar
  have h := scalar_test X (a := BN_U * (1 + k + k * k) + 1)
    (b := BN_U * (k * (k * k) + k * (k * k))) (by decide) (by decide)
  dsimp only
  rw [← sub_eq_add_neg, nsmul_sub, sub_add_eq_add_sub, sub_eq_zero]
  simpa only [k, frob_eq_smul, add_nsmul, one_nsmul, mul_smul] using h

private theorem toPoint_neg {Q : Point2} (h : Q.isOnCurve = true) :
    toPoint (-Q) = -toPoint Q :=
  ShortWeierstrass.Point.toPoint_neg Point2.embedding h

-- Clearing sends the full generator to a generator of the q-torsion.
private theorem clearing :
    (∀ X : twist.Point, cofactor • X ∈ torsion) ∧
    (∀ Y ∈ torsion, Nat.card { X : twist.Point // cofactor • X = Y } = cofactor) := by
  let f : twist.Point →+ twist.Point := nsmulAddMonoidHom cofactor
  have lands (X : twist.Point) : cofactor • X ∈ torsion := by
    rw [mem_torsion, ← mul_smul]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (order_dvd X)
  have hgen : Nat.card (AddSubgroup.zmultiples (f fullGenerator)) = Fr.modulus := by
    rw [Nat.card_zmultiples, show f fullGenerator = cofactor • fullGenerator from rfl,
      addOrderOf_nsmul, generator_spec.1]
    decide
  have image : f.range = torsion := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨X, rfl⟩
      exact lands X
    · rw [torsion_eq_zmultiples_generator, ← eq_zmultiples_generator_of_card_eq _ hgen]
      exact AddSubgroup.zmultiples_le_of_mem ⟨fullGenerator, rfl⟩
  have hker : Nat.card f.ker = cofactor := by
    have h := f.ker.card_eq_card_quotient_mul_card_addSubgroup
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv, image,
      torsion_eq_zmultiples_generator, Nat.card_zmultiples, addOrderOf_generator, twist_card] at h
    exact Nat.mul_left_cancel Fr.modulus_prime.pos h.symm
  refine ⟨lands, ?_⟩
  intro Y hY
  rw [← image] at hY
  obtain ⟨X, rfl⟩ := AddMonoidHom.mem_range.mp hY
  exact (Nat.card_congr (f.fiberEquivKer X)).trans hker

/-- The alt_bn128 sextic twist has exact order `q * (2 * p - q)`. -/
public theorem card_twist_point :
    -- The number of points on the twist is the subgroup order times the cofactor.
    Nat.card AltBn128.twist.Point =
      AltBn128.Fr.modulus * (2 * AltBn128.Fp.modulus - AltBn128.Fr.modulus) :=
  twist_card

/-- The alt_bn128 sextic twist is cyclic of order `q * (2 * p - q)`. -/
public theorem exists_addOrderOf_eq_card_twist :
    -- Some point on the twist generates the entire group.
    ∃ G : AltBn128.twist.Point,
      addOrderOf G = AltBn128.Fr.modulus * (2 * AltBn128.Fp.modulus - AltBn128.Fr.modulus) :=
  ⟨fullGenerator, generator_spec.1⟩

/-- The Frobenius map satisfies its characteristic polynomial on every point of the twist. -/
public theorem frobenius_charpoly {Q : AltBn128.Point2}
    -- The point lies on the twist curve.
    (hQ : Q.isOnCurve = true) :
    -- `pi^2(Q) + p Q = (6 u^2 + 1) pi(Q)` on every twist point.
    AltBn128.frobenius (AltBn128.frobenius Q) + AltBn128.Point2.mulNat AltBn128.Fp.modulus Q =
      AltBn128.Point2.mulNat (6 * AltBn128.BN_U ^ 2 + 1) (AltBn128.frobenius Q) := by
  obtain ⟨h1, e1⟩ := toPoint_frobenius hQ
  obtain ⟨h2, e2⟩ := toPoint_frobenius h1
  have hp := isOnCurve_mulNat Fp.modulus hQ
  have ht := isOnCurve_mulNat (6 * BN_U ^ 2 + 1) h1
  rw [← toPoint_inj (isOnCurve_add h2 hp) ht, toPoint_add h2 hp,
    toPoint_mulNat _ hQ, toPoint_mulNat _ h1, e2, e1]
  exact trace_eq Q.toPoint

/-- Fast `G_2` subgroup check via `pi(Q) = (6 u^2) Q` (Dai et al., ePrint 2021/1130). -/
public theorem mulNat_order_eq_infinity_iff_frobenius {Q : AltBn128.Point2}
    -- The point lies on the twist curve.
    (hQ : Q.isOnCurve = true) :
    -- A twist point has order dividing `q` exactly when Frobenius acts as `6 u^2`.
    AltBn128.Point2.mulNat AltBn128.Fr.modulus Q = AltBn128.Point2.infinity ↔
      AltBn128.frobenius Q = AltBn128.Point2.mulNat (6 * AltBn128.BN_U ^ 2) Q := by
  obtain ⟨h1, e1⟩ := toPoint_frobenius hQ
  rw [mulNat_order_eq_infinity_iff hQ, ← toPoint_inj h1 (isOnCurve_mulNat _ hQ),
    toPoint_mulNat _ hQ, e1]
  exact square_seed_test Q.toPoint

/-- Fast `G_2` subgroup check via the ate loop count `(6 u + 2) Q + pi(Q) + pi^3(Q) = pi^2(Q)`. -/
public theorem mulNat_order_eq_infinity_iff_ate {Q : AltBn128.Point2}
    -- The point lies on the twist curve.
    (hQ : Q.isOnCurve = true) :
    -- A twist point has order dividing `q` exactly when it passes the ate-loop Frobenius check.
    AltBn128.Point2.mulNat AltBn128.Fr.modulus Q = AltBn128.Point2.infinity ↔
      AltBn128.Point2.mulNat AltBn128.ATE_LOOP_COUNT Q + AltBn128.frobenius Q +
          AltBn128.frobenius (AltBn128.frobenius (AltBn128.frobenius Q)) =
        AltBn128.frobenius (AltBn128.frobenius Q) := by
  obtain ⟨h1, e1⟩ := toPoint_frobenius hQ
  obtain ⟨h2, e2⟩ := toPoint_frobenius h1
  obtain ⟨h3, e3⟩ := toPoint_frobenius h2
  have hs := isOnCurve_mulNat ATE_LOOP_COUNT hQ
  have hsum := isOnCurve_add hs h1
  rw [mulNat_order_eq_infinity_iff hQ, ← toPoint_inj (isOnCurve_add hsum h3) h2,
    toPoint_add hsum h3, toPoint_add hs h1, toPoint_mulNat _ hQ, e3, e2, e1]
  exact ate_test Q.toPoint

/-- Fast `G_2` subgroup check via the BN seed `u` and three Frobenius maps. -/
public theorem mulNat_order_eq_infinity_iff_seed {Q : AltBn128.Point2}
    -- The point lies on the twist curve.
    (hQ : Q.isOnCurve = true) :
    -- A twist point has order dividing `q` exactly when it passes the seed-length Frobenius check.
    AltBn128.Point2.mulNat AltBn128.Fr.modulus Q = AltBn128.Point2.infinity ↔
      let q1 := AltBn128.frobenius Q
      let q2 := AltBn128.frobenius q1
      let q3 := AltBn128.frobenius q2
      AltBn128.Point2.mulNat AltBn128.BN_U (Q + q1 + q2 + -(q3 + q3)) + Q =
        AltBn128.Point2.infinity := by
  obtain ⟨h1, e1⟩ := toPoint_frobenius hQ
  obtain ⟨h2, e2⟩ := toPoint_frobenius h1
  obtain ⟨h3, e3⟩ := toPoint_frobenius h2
  have h01 := isOnCurve_add hQ h1
  have h012 := isOnCurve_add h01 h2
  have hd := isOnCurve_add h3 h3
  have hn := ShortWeierstrass.Point.isOnCurve_neg Point2.embedding hd
  have ha := isOnCurve_add h012 hn
  have hu := isOnCurve_mulNat BN_U ha
  dsimp only
  rw [mulNat_order_eq_infinity_iff hQ, ← toPoint_eq_zero (isOnCurve_add hu hQ),
    toPoint_add hu hQ, toPoint_mulNat _ ha, toPoint_add h012 hn, toPoint_add h01 h2,
    toPoint_add hQ h1, toPoint_neg hd, toPoint_add h3 h3, e3, e2, e1]
  exact seed_test Q.toPoint

/-- Multiplying any point on the alt_bn128 twist by the cofactor lands in `G_2`. -/
public theorem cofactor_nsmul_mem_torsion (X : AltBn128.twist.Point) :
    -- Clearing by `2 * p - q` lands in `G_2`.
    (2 * AltBn128.Fp.modulus - AltBn128.Fr.modulus) • X ∈ AltBn128.Point2.torsion :=
  clearing.1 X

/-- Every point in `G_2` has exactly `2 * p - q` preimages under cofactor clearing on the twist. -/
public theorem card_cofactor_fiber {Y : AltBn128.twist.Point}
    -- The target point lies in the `q`-torsion subgroup.
    (hY : Y ∈ AltBn128.Point2.torsion) :
    -- Cofactor clearing has uniform fiber size `2 * p - q`.
    Nat.card { X : AltBn128.twist.Point //
      (2 * AltBn128.Fp.modulus - AltBn128.Fr.modulus) • X = Y } =
      2 * AltBn128.Fp.modulus - AltBn128.Fr.modulus :=
  clearing.2 Y hY

end EthLib.Cryptography.AltBn128.Point2
