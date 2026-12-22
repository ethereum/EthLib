module

public import EthLib.Cryptography.Proofs.X25519.Agreement
public import EthLib.Cryptography.Proofs.X25519.Torsion
import EthLib.Cryptography.Proofs.Pratt
import EthLib.Cryptography.Proofs.ShortWeierstrass
import Mathlib.GroupTheory.Sylow

/-!
# Proofs: the group orders of Curve25519 and its twist, and their consequences for X25519

Curve25519 has `8 ℓ` points, for the prime order `ℓ` of the base point, [RFC 7748 §4.1][rfc4].

Its quadratic twist has `4 ℓ'` points, for the prime `ℓ'` of [the Curve25519 paper, §3][c25519].

So X25519 returns the all-zero output of [§6.1][rfc6] exactly on the five small-order u-coordinates.

Two keys share a public key exactly when their clamped scalars are equal or sum to `8 ℓ`.

The paper's §3 notes this symmetry of `n / 8` and `ℓ - n / 8`.

[rfc4]: https://www.rfc-editor.org/rfc/rfc7748#section-4.1
[rfc6]: https://www.rfc-editor.org/rfc/rfc7748#section-6.1
[c25519]: https://cr.yp.to/ecdh/curve25519-20060209.pdf
-/

@[expose] public section

namespace EthLib.Cryptography.X25519

open MontgomeryCurve WeierstrassCurve.Affine

/-! ## The prime subgroup order of the twist -/

/-- The prime `ℓ' = 2^253 - 55484635554744707071703875581767296995`.

The twist of Curve25519 has `4 ℓ'` points, by §3 of the Curve25519 paper (Bernstein, PKC 2006). -/
def twistSubgroupOrder : Nat := 2 ^ 253 - 55484635554744707071703875581767296995

-- The certificates compute powers mod 253-bit numbers, deeper than the default.
set_option maxRecDepth 8000

/-- `6418733` is prime, by Lucas' test with witness `2`. -/
private theorem prime_6418733 : Nat.Prime 6418733 :=
  Pratt.prime_of_lucas 6418733 2
    [(2, 2), (19, 1), (84457, 1)]
    (by decide)
    (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num)
    (by decide) (by decide)

/-- `1110318119` is prime, by Lucas' test with witness `7`. -/
private theorem prime_1110318119 : Nat.Prime 1110318119 :=
  Pratt.prime_of_lucas 1110318119 7
    [(2, 1), (7, 1), (13, 1), (487, 1), (12527, 1)]
    (by decide)
    (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num)
    (by decide) (by decide)

/-- `2220636239` is prime, by Lucas' test with witness `23`. -/
private theorem prime_2220636239 : Nat.Prime 2220636239 :=
  Pratt.prime_of_lucas 2220636239 23
    [(2, 1), (1110318119, 1)]
    (by decide)
    (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact prime_1110318119)
    (by decide) (by decide)

/-- `743104567` is prime, by Lucas' test with witness `6`. -/
private theorem prime_743104567 : Nat.Prime 743104567 :=
  Pratt.prime_of_lucas 743104567 6
    [(2, 1), (3, 2), (3637, 1), (11351, 1)]
    (by decide)
    (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num)
    (by decide) (by decide)

/-- `1013266244677` is prime, by Lucas' test with witness `2`. -/
private theorem prime_1013266244677 : Nat.Prime 1013266244677 :=
  Pratt.prime_of_lucas 1013266244677 2
    [(2, 2), (3, 1), (7, 1), (383, 1), (3911, 1), (8053, 1)]
    (by decide)
    (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num)
    (by decide) (by decide)

/-- `5171003929967` is prime, by Lucas' test with witness `5`. -/
private theorem prime_5171003929967 : Nat.Prime 5171003929967 :=
  Pratt.prime_of_lucas 5171003929967 5
    [(2, 1), (7, 1), (31, 1), (181, 1), (2281, 1), (28859, 1)]
    (by decide)
    (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num)
    (by decide) (by decide)

/-- `22561162540501040539` is prime, by Lucas' test with witness `3`. -/
private theorem prime_22561162540501040539 : Nat.Prime 22561162540501040539 :=
  Pratt.prime_of_lucas 22561162540501040539 3
    [(2, 1), (3, 1), (727169, 1), (5171003929967, 1)]
    (by decide)
    (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_5171003929967)
    (by decide) (by decide)

/-- `203852586375664218368381551393371968928013` is prime, by Lucas' test with witness `2`. -/
private theorem prime_203852586375664218368381551393371968928013 :
    Nat.Prime 203852586375664218368381551393371968928013 :=
  Pratt.prime_of_lucas 203852586375664218368381551393371968928013 2
    [(2, 2), (3, 1), (743104567, 1), (1013266244677, 1), (22561162540501040539, 1)]
    (by decide)
    (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_743104567
    · exact prime_1013266244677
    · exact prime_22561162540501040539)
    (by decide) (by decide)

/-- `104719073621178708975837602950775180438320278101` is prime, by Lucas' test with witness `2`. -/
private theorem prime_104719073621178708975837602950775180438320278101 :
    Nat.Prime 104719073621178708975837602950775180438320278101 :=
  Pratt.prime_of_lucas 104719073621178708975837602950775180438320278101 2
    [(2, 2), (5, 2), (11, 1), (467, 1), (203852586375664218368381551393371968928013, 1)]
    (by decide)
    (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_203852586375664218368381551393371968928013)
    (by decide) (by decide)

/-- `27413359092552162435694767700453926735143482401279781` is prime, with witness `2`. -/
private theorem prime_27413359092552162435694767700453926735143482401279781 :
    Nat.Prime 27413359092552162435694767700453926735143482401279781 :=
  Pratt.prime_of_lucas 27413359092552162435694767700453926735143482401279781 2
    [(2, 2), (3, 1), (5, 1), (4363, 1), (104719073621178708975837602950775180438320278101, 1)]
    (by decide)
    (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_104719073621178708975837602950775180438320278101)
    (by decide) (by decide)

/-- `ℓ'` is prime, by Lucas' test with witness `2` on a factored `ℓ' - 1`. -/
theorem twistSubgroupOrder_prime : Nat.Prime twistSubgroupOrder :=
  Pratt.prime_of_lucas twistSubgroupOrder 2
    [(2, 2), (79, 1), (117223, 1), (6418733, 1), (2220636239, 1),
      (27413359092552162435694767700453926735143482401279781, 1)]
    (by decide)
    (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_6418733
    · exact prime_2220636239
    · exact prime_27413359092552162435694767700453926735143482401279781)
    (by decide) (by decide)

/-! ## Counting points -/

/-- A curve with `a₁ = a₃ = 0` over `ZMod p`, `p` odd, has at most `2 p + 1` points. -/
private theorem natCard_point_le {p : ℕ} [Fact p.Prime] (hp : p % 2 = 1)
    {W : WeierstrassCurve.Affine (ZMod p)} (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) :
    Nat.card W.Point ≤ 2 * p + 1 := by
  have := Nat.card_le_card_of_injective _ (ShortWeierstrass.pointCode_injective hp h₁ h₃)
  simpa [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_prod, ZMod.card,
    mul_comm] using this

private theorem mod_two_modulus : modulus % 2 = 1 := by decide

private theorem finite_curve25519 : Finite curve25519.Point :=
  Finite.of_injective _ (ShortWeierstrass.pointCode_injective mod_two_modulus rfl rfl)

private theorem finite_curve25519Twist : Finite curve25519Twist.Point :=
  Finite.of_injective _ (ShortWeierstrass.pointCode_injective mod_two_modulus rfl rfl)

/-- A prime `q` divides the group order if some element is killed by `c q` but not by `c`. -/
private theorem prime_dvd_natCard {G : Type*} [AddCommGroup G] [Finite G] {c q : ℕ}
    (hq : q.Prime) (R : G) (hcq : (c * q) • R = 0) (hc : ¬ c • R = 0) : q ∣ Nat.card G := by
  by_cases hdvd : q ∣ addOrderOf R
  · exact hdvd.trans (addOrderOf_dvd_natCard R)
  · exfalso
    have hcop : Nat.Coprime (addOrderOf R) q :=
      Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr hdvd)
    exact hc (addOrderOf_dvd_iff_nsmul_eq_zero.mp
      (hcop.dvd_of_dvd_mul_right (addOrderOf_dvd_of_nsmul_eq_zero hcq)))

/-- A positive multiple `n` of `m` below `2 m` is `m`. -/
private theorem eq_of_dvd_of_le {n m B : ℕ} (hd : m ∣ n) (hpos : 0 < n) (hB : B < 2 * m)
    (hle : n ≤ B) : n = m := by
  obtain ⟨c, rfl⟩ := hd
  have hc : c < 2 := Nat.lt_of_mul_lt_mul_left (hle.trans_lt (by rw [mul_comm]; exact hB))
  interval_cases c
  · simp at hpos
  · simp

/-- A positive multiple `n` of `m` below `3 m` is `m` or `2 m`. -/
private theorem eq_or_eq_of_dvd_of_le {n m B : ℕ} (hd : m ∣ n) (hpos : 0 < n) (hB : B < 3 * m)
    (hle : n ≤ B) : n = m ∨ n = 2 * m := by
  obtain ⟨c, rfl⟩ := hd
  have hc : c < 3 := Nat.lt_of_mul_lt_mul_left (hle.trans_lt (by rw [mul_comm]; exact hB))
  interval_cases c
  · simp at hpos
  · simp
  · right; ring

/-! ## The order of Curve25519 -/

/-- Curve25519 over `F_p` has exactly `8 ℓ` points. -/
theorem natCard_curve25519 : Nat.card curve25519.Point = 8 * order := by
  have := finite_curve25519
  -- A point of order 8 and the base point of order `ℓ` make `8 ℓ` divide the number of points.
  obtain ⟨P₈, hP₈⟩ := exists_uCoord_eq_of_isSquare (u := orderEightU₁)
    ⟨25869741026945134960544184956460972567356779614910045322022475500191642319642, by decide⟩
  have h8 : 8 ∣ Nat.card curve25519.Point := by
    rw [← addOrderOf_eq_eight_of_uCoord_mem (P := P₈) (by simp [hP₈])]
    exact addOrderOf_dvd_natCard P₈
  have hl : order ∣ Nat.card curve25519.Point :=
    addOrderOf_basePoint ▸ addOrderOf_dvd_natCard basePoint
  have hd : 8 * order ∣ Nat.card curve25519.Point :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h8 hl
  -- There are at most `2 p + 1` points, fewer than `16 ℓ`.
  exact eq_of_dvd_of_le hd Nat.card_pos (by decide)
    (natCard_point_le mod_two_modulus (W := curve25519) rfl rfl)

/-! ## The order of the quadratic twist -/

/-- The twist has a point with u-coordinate `2`, since `2^3 + A 2^2 + 2 = 2 s^2` is not a square. -/
private theorem exists_twistUCoord_eq_two : ∃ R : curve25519Twist.Point, twistUCoord 2 R = 2 :=
  exists_twistUCoord_eq_of_not_isSquare (not_isSquare_of_eq_two_mul_mul_self
    (s := 4223447040077256670426501770309319836476532498809736252754842869144583685664)
    (by decide) (by decide))

/-- The ladder for `4 ℓ'` on the u-coordinate `2` ends with the projective denominator `0`. -/
private theorem ladder_four_twistSubgroupOrder_z2 :
    (conditionalSwap (ladder (4 * twistSubgroupOrder) 2).swap
      (ladder (4 * twistSubgroupOrder) 2)).z2 = 0 := by
  decide

/-- `[4 ℓ'] R` is the point at infinity, for a point `R` of the twist at `u = 2`.

The ladder theorem reduces this to one run of the ladder, which the kernel evaluates. -/
private theorem four_twistSubgroupOrder_smul {R : curve25519Twist.Point}
    (hR : twistUCoord 2 R = 2) : (4 * twistSubgroupOrder) • R = 0 := by
  have h := (ladder_twistRepresents zmod_two_ne_zero (4 * twistSubgroupOrder) (by decide) R
    (by rw [hR]; exact zmod_two_ne_zero)).1
  rw [hR, show toZMod.symm (2 : ZMod modulus) = 2 from rfl,
    ladder_four_twistSubgroupOrder_z2] at h
  exact (h.eq_zero_iff zmod_two_ne_zero).mpr (map_zero _)

/-- The twist has `4 ℓ'` or `8 ℓ'` points. -/
private theorem natCard_curve25519Twist_mem :
    Nat.card curve25519Twist.Point = 4 * twistSubgroupOrder ∨
      Nat.card curve25519Twist.Point = 8 * twistSubgroupOrder := by
  have := finite_curve25519Twist
  -- The point at `u = -1` has order 4.
  obtain ⟨Q, hQ⟩ := exists_twistUCoord_eq_neg_one
  have hQ4 : 2 ^ (1 + 1) • Q = 0 :=
    four_smul_eq_zero_of_eight_smul_eq_zero_twist
      ((eight_smul_eq_zero_iff_twistUCoord_mem Q).mpr (by simp [hQ]))
  have hQ2 : ¬ 2 ^ 1 • Q = 0 := by
    rw [pow_one, two_nsmul_eq_zero_iff_twistUCoord_eq_zero zmod_four_ne_zero zmod_two_ne_zero
      sq_add_mul_add_one_ne_zero, hQ]
    decide
  have h4 : 4 ∣ Nat.card curve25519Twist.Point := by
    have := addOrderOf_eq_prime_pow (p := 2) (hp := ⟨Nat.prime_two⟩) hQ2 hQ4
    rw [show (4 : ℕ) = 2 ^ (1 + 1) by norm_num, ← this]
    exact addOrderOf_dvd_natCard Q
  -- The point at `u = 2` is killed by `4 ℓ'` but not by `4`, so `ℓ'` divides the order.
  obtain ⟨R, hR⟩ := exists_twistUCoord_eq_two
  have hR8 : ¬ 8 • R = 0 := by
    rw [eight_smul_eq_zero_iff_twistUCoord_mem, hR]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨by decide, by decide⟩
  have hl := prime_dvd_natCard twistSubgroupOrder_prime R (four_twistSubgroupOrder_smul hR)
    (fun h => hR8 (by rw [show (8 : ℕ) = 2 * 4 from rfl, mul_smul, h, smul_zero]))
  have hd : 4 * twistSubgroupOrder ∣ Nat.card curve25519Twist.Point :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h4 hl
  -- There are at most `2 p + 1` points, fewer than `12 ℓ'`.
  rcases eq_or_eq_of_dvd_of_le hd Nat.card_pos (by decide)
    (natCard_point_le mod_two_modulus (W := curve25519Twist) rfl rfl) with h | h
  · exact .inl h
  · right; rw [h]; ring

/-- A point of the twist killed by `8` is the point at infinity, or has `x = 0` or `x = -2`. -/
private theorem pointCode_mem_of_eight_smul {Q : curve25519Twist.Point} (h : 8 • Q = 0) :
    ShortWeierstrass.pointCode Q ∈ ([none, some ((0 : ZMod modulus), true), some (0, false),
      some (-2, true), some (-2, false)] : List (Option (ZMod modulus × Bool))).toFinset := by
  have hu := (eight_smul_eq_zero_iff_twistUCoord_mem Q).mp h
  cases Q with
  | zero => simp [ShortWeierstrass.pointCode]
  | some x y hxy =>
    simp only [twistUCoord, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    have hx : x = 0 ∨ x = -2 := by
      rcases hu with hu | hu
      · left
        rwa [div_eq_zero_iff, or_iff_left zmod_two_ne_zero] at hu
      · right
        rw [div_eq_iff zmod_two_ne_zero] at hu
        rw [hu]; ring
    have hb := Bool.eq_false_or_eq_true (decide (y.val % 2 = 1))
    rcases hx with rfl | rfl <;> rcases hb with hb | hb <;>
      simp only [ShortWeierstrass.pointCode, hb] <;> simp

/-- The quadratic twist of Curve25519 over `F_p` has exactly `4 ℓ'` points. -/
theorem natCard_curve25519Twist : Nat.card curve25519Twist.Point = 4 * twistSubgroupOrder := by
  rcases natCard_curve25519Twist_mem with h | h
  · exact h
  -- With `8 ℓ'` points, a subgroup of order 8 would sit among at most five codes.
  exfalso
  have := finite_curve25519Twist
  have hfin : Finite (Multiplicative curve25519Twist.Point) :=
    Finite.of_equiv _ Multiplicative.ofAdd
  have h8 : 2 ^ 3 ∣ Nat.card (Multiplicative curve25519Twist.Point) := by
    rw [Nat.card_congr Multiplicative.toAdd, h]
    exact Dvd.dvd.mul_right (by norm_num) _
  obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime 2 h8
  have hk : ∀ x : H, 8 • Multiplicative.toAdd (x : Multiplicative curve25519Twist.Point) = 0 := by
    intro x
    have ho : orderOf x ∣ 8 := by
      have := orderOf_dvd_natCard x
      rwa [hH] at this
    have hpow : x ^ 8 = 1 := orderOf_dvd_iff_pow_eq_one.mp ho
    rw [← toAdd_pow, ← Subgroup.coe_pow, hpow, Subgroup.coe_one, toAdd_one]
  set S : Finset (Option (ZMod modulus × Bool)) :=
    ([none, some ((0 : ZMod modulus), true), some (0, false), some (-2, true),
      some (-2, false)] : List (Option (ZMod modulus × Bool))).toFinset with hS
  let f : H → S := fun x =>
    ⟨ShortWeierstrass.pointCode (Multiplicative.toAdd (x : Multiplicative curve25519Twist.Point)),
      pointCode_mem_of_eight_smul (hk x)⟩
  have hf : Function.Injective f := by
    intro a b hab
    have := congrArg Subtype.val hab
    exact Subtype.ext (Multiplicative.toAdd.injective
      (ShortWeierstrass.pointCode_injective mod_two_modulus rfl rfl this))
  have hle := Nat.card_le_card_of_injective f hf
  rw [hH, Nat.card_eq_fintype_card, Fintype.card_coe] at hle
  have h5 := List.toFinset_card_le ([none, some ((0 : ZMod modulus), true), some (0, false),
    some (-2, true), some (-2, false)] : List (Option (ZMod modulus × Bool)))
  rw [← hS] at h5
  simp only [List.length_cons, List.length_nil] at h5
  omega

/-! ## The all-zero output -/

/-- A prime `q ≥ 2^252` divides no `2 k` for a clamped scalar `k`. -/
private theorem not_dvd_two_mul_decodeScalar {q : ℕ} (hq : q.Prime) (hq252 : 2 ^ 252 ≤ q)
    (key : Key) : ¬ q ∣ 2 * decodeScalar key := by
  intro h
  obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero (decodeScalar_mod_eight key)
  have hlt := decodeScalar_lt key
  have hge := le_decodeScalar key
  rw [hj, ← mul_assoc] at h
  rcases (Nat.Prime.dvd_mul hq).mp h with h16 | hj'
  · have := Nat.le_of_dvd (by norm_num) h16
    omega
  · have hj0 : 0 < j := by omega
    have := Nat.le_of_dvd hj0 hj'
    omega

/-- In a group of order dividing `8 q` (`q` prime), `k • P = 0` with `q ∤ k` gives `8 • P = 0`. -/
private theorem eight_smul_eq_zero_of_nsmul {G : Type*} [AddCommGroup G] [Finite G] {q : ℕ}
    (hq : q.Prime) (hcard : Nat.card G ∣ 8 * q) {k : ℕ} (hk : ¬ q ∣ k) {P : G}
    (h : k • P = 0) : 8 • P = 0 := by
  have h1 := addOrderOf_dvd_of_nsmul_eq_zero h
  have h2 := (addOrderOf_dvd_natCard P).trans hcard
  have hcop : Nat.Coprime (addOrderOf P) q :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr (fun hd => hk (hd.trans h1)))
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (hcop.dvd_of_dvd_mul_right h2)

/-- X25519 returns 32 zero bytes exactly when the decoded input is one of five u-coordinates.

They are the u-coordinates of the points of order dividing 8 on the curve and on the twist. -/
theorem x25519_eq_encodeUCoordinate_zero_iff (key u : Key) :
    x25519 key u = encodeUCoordinate 0 ↔
      toZMod (decodeUCoordinate u) ∈
        ({0, 1, -1, orderEightU₁, orderEightU₂} : Set (ZMod modulus)) := by
  refine ⟨fun h => ?_, x25519_eq_encodeUCoordinate_zero_of_mem key u⟩
  rcases x25519_eq_curve_or_twist key u with ⟨-, P, hP, hx⟩ | ⟨-, Q, hQ, hx⟩
  · have := finite_curve25519
    rw [hx] at h
    -- A zero u-coordinate makes `[2 k] P` zero, and the clamped `k` is prime to `ℓ`.
    have h0 : uCoord (decodeScalar key • P) = 0 :=
      (map_eq_zero_iff _ toZMod.symm.injective).mp (encodeUCoordinate_injective h)
    have h2 := two_nsmul_eq_zero_of_uCoord_eq_zero h0
    rw [smul_smul] at h2
    have h8 := eight_smul_eq_zero_of_nsmul order_prime (by rw [natCard_curve25519])
      (not_dvd_two_mul_decodeScalar order_prime (by decide) key) h2
    have hm := (eight_smul_eq_zero_iff_uCoord_mem P).mp h8
    rw [hP] at hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm ⊢
    rcases hm with hm | hm | hm | hm
    · exact .inl hm
    · exact .inr (.inl hm)
    · exact .inr (.inr (.inr (.inl hm)))
    · exact .inr (.inr (.inr (.inr hm)))
  · have := finite_curve25519Twist
    rw [hx] at h
    -- The same on the twist, with `ℓ'`.
    have h0 : twistUCoord (2 : ZMod modulus) (decodeScalar key • Q) = 0 :=
      (map_eq_zero_iff _ toZMod.symm.injective).mp (encodeUCoordinate_injective h)
    have h2 := two_nsmul_eq_zero_of_twistUCoord_eq_zero zmod_two_ne_zero h0
    rw [smul_smul] at h2
    have h8 := eight_smul_eq_zero_of_nsmul twistSubgroupOrder_prime
      (by rw [natCard_curve25519Twist]; exact Dvd.intro_left 2 (by ring))
      (not_dvd_two_mul_decodeScalar twistSubgroupOrder_prime (by decide) key) h2
    have hm := (eight_smul_eq_zero_iff_twistUCoord_mem Q).mp h8
    rw [hQ] at hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm ⊢
    rcases hm with hm | hm
    · exact .inl hm
    · exact .inr (.inr (.inl hm))

/-! ## Public keys -/

/-- Two points that share a nonzero u-coordinate are equal or opposite, when `a₁ = a₃ = 0`. -/
private theorem eq_or_eq_neg_of_twistUCoord_eq {B : ZMod modulus} (hB : B ≠ 0)
    {W : WeierstrassCurve.Affine (ZMod modulus)} (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) {P Q : W.Point}
    (h : twistUCoord B P = twistUCoord B Q) (h0 : twistUCoord B P ≠ 0) : P = Q ∨ P = -Q := by
  cases P with
  | zero => exact absurd rfl h0
  | some x₁ y₁ h₁ => cases Q with
    | zero => exact absurd h h0
    | some x₂ y₂ h₂ =>
      simp only [twistUCoord] at h
      have hx : x₁ = x₂ := (div_left_inj₀ hB).mp h
      subst hx
      rcases Y_eq_of_X_eq h₁.1 h₂.1 rfl with hy | hy
      · left; subst hy; rfl
      · right
        rw [negY, h1, h3] at hy
        simp only [zero_mul, sub_zero] at hy
        subst hy
        rw [Point.neg_some]
        simp [negY, h1, h3]

/-- `8 B` has order `ℓ`, since `8` is prime to `ℓ`. -/
private theorem addOrderOf_eight_smul_basePoint : addOrderOf (8 • basePoint) = order := by
  rw [Nat.Coprime.addOrderOf_nsmul (by rw [addOrderOf_basePoint]; decide), addOrderOf_basePoint]

/-- Let `H` have order `L` in `[2^252, 2^253)`, and let `j, j'` lie in `[2^251, 2^252)`.

If `[j] H` has a nonzero u-coordinate, `[j'] H` shares it exactly when `j = j'` or `j + j' = L`. -/
private theorem uCoord_nsmul_eq_iff {L : ℕ} (hL1 : 2 ^ 252 ≤ L) (hL2 : L < 2 ^ 253)
    {H : curve25519.Point} (hH : addOrderOf H = L) {j j' : ℕ} (h0 : uCoord (j • H) ≠ 0)
    (hj1 : 2 ^ 251 ≤ j) (hj2 : j < 2 ^ 252) (hj1' : 2 ^ 251 ≤ j') (hj2' : j' < 2 ^ 252) :
    uCoord (j • H) = uCoord (j' • H) ↔ j = j' ∨ j + j' = L := by
  have hjl : j < L := by omega
  have hjl' : j' < L := by omega
  rw [← twistUCoord_one, ← twistUCoord_one]
  rw [← twistUCoord_one] at h0
  constructor
  · intro hu
    -- Points that share a nonzero u-coordinate are equal or opposite.
    rcases eq_or_eq_neg_of_twistUCoord_eq one_ne_zero rfl rfl hu h0 with h1 | h1
    · left
      have hmod := (nsmul_eq_nsmul_iff_modEq (n := j) (m := j')).mp h1
      rw [hH] at hmod
      exact Nat.ModEq.eq_of_lt_of_lt hmod hjl hjl'
    · right
      have h2 : (j + j') • H = 0 := by rw [add_nsmul, h1, neg_add_cancel]
      have hd := addOrderOf_dvd_of_nsmul_eq_zero h2
      rw [hH] at hd
      obtain ⟨c, hc⟩ := hd
      rcases c with _ | _ | c
      · omega
      · omega
      · have : L * 2 ≤ L * (c + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
        omega
  · rintro (h | h)
    · rw [h]
    · have h1 : j • H = -(j' • H) := by
        rw [eq_neg_iff_add_eq_zero, ← add_nsmul, h, ← hH]
        exact addOrderOf_nsmul_eq_zero _
      rw [h1, twistUCoord_neg]

/-- Two keys give one X25519 public key exactly when their clamped scalars match or sum to `8 ℓ`. -/
theorem publicKey_eq_iff (key key' : Key) :
    publicKey key = publicKey key' ↔
      decodeScalar key = decodeScalar key' ∨ decodeScalar key + decodeScalar key' = 8 * order := by
  -- Each clamped scalar is `8 j` with `2^251 ≤ j < 2^252`, and `[8 j] B = [j] (8 B)`.
  obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero (decodeScalar_mod_eight key)
  obtain ⟨j', hj'⟩ := Nat.dvd_of_mod_eq_zero (decodeScalar_mod_eight key')
  have l1 := decodeScalar_lt key
  have l2 := le_decodeScalar key
  have l3 := decodeScalar_lt key'
  have l4 := le_decodeScalar key'
  have e : ∀ (k : Key) (i : ℕ), decodeScalar k = 8 * i →
      decodeScalar k • basePoint = i • (8 • basePoint) := by
    intro k i hk
    rw [hk, mul_comm, mul_smul]
  have h0 := uCoord_decodeScalar_smul_ne_zero key
  rw [e key j hj] at h0
  rw [publicKey_eq, publicKey_eq, e key j hj, e key' j' hj', hj, hj']
  have hiff := uCoord_nsmul_eq_iff (by decide) (by decide) addOrderOf_eight_smul_basePoint h0
    (j' := j') (by omega) (by omega) (by omega) (by omega)
  constructor
  · intro h
    rcases hiff.mp (toZMod.symm.injective (encodeUCoordinate_injective h)) with h1 | h1
    · left; rw [h1]
    · right; rw [← mul_add, h1]
  · intro h
    rw [hiff.mpr (by omega)]

end EthLib.Cryptography.X25519
