module

public import EthLib.Cryptography.Proofs.X25519.Ladder
public import EthLib.Cryptography.Proofs.X25519.Torsion
public import EthLib.Cryptography.Proofs.X25519.Twist
import EthLib.Cryptography.Proofs.PowMod
import EthLib.Cryptography.Proofs.Pratt
import Mathlib.GroupTheory.Sylow

/-!
# Proofs: Curve25519 group orders, exact small-order zeros, and public-key equivalence

Curve25519 has `8 * ℓ` points and its quadratic twist has `4 * ℓ'` points for prime `ℓ` and `ℓ'`.

X25519 outputs 32 zero bytes exactly on the small-order u-coordinates.

Two keys yield the same public key exactly when their clamped scalars are equal or sum to `8 * ℓ`.

Source: [RFC 7748 §4.1][rfc4] and [§6.1][rfc6].

[rfc4]: https://www.rfc-editor.org/rfc/rfc7748#section-4.1
[rfc6]: https://www.rfc-editor.org/rfc/rfc7748#section-6.1
-/

@[expose] public section

namespace EthLib.Cryptography.X25519

open EthLib.Cryptography
open EthLib.Cryptography.MontgomeryCurve
open WeierstrassCurve WeierstrassCurve.Affine


-- The kernel evaluates each power check by `decide`, which recurses deeply.
set_option maxRecDepth 8000

/-- `14741173` is prime, by Lucas' test with witness `2`. -/
private theorem prime_14741173 : Nat.Prime 14741173 :=
  Pratt.prime_of_lucas 14741173 2
    [(2, 2), (3, 2), (409477, 1)]
    (by decide)
    (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num)
    (by decide) (by decide)

/-- `58964693` is prime, by Lucas' test with witness `2`. -/
private theorem prime_58964693 : Nat.Prime 58964693 :=
  Pratt.prime_of_lucas 58964693 2
    [(2, 2), (14741173, 1)]
    (by decide)
    (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact prime_14741173)
    (by decide) (by decide)

/-- `3044861653679985063343` is prime, by Lucas' test with witness `5`. -/
private theorem prime_3044861653679985063343 : Nat.Prime 3044861653679985063343 :=
  Pratt.prime_of_lucas 3044861653679985063343 5
    [(2, 1), (3, 1), (11, 1), (30703, 1), (82163, 1), (132667, 1), (137849, 1)]
    (by decide)
    (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num)
    (by decide) (by decide)

/-- `198211423230930754013084525763697` is prime, by Lucas' test with witness `5`. -/
private theorem prime_198211423230930754013084525763697 :
    Nat.Prime 198211423230930754013084525763697 :=
  Pratt.prime_of_lucas 198211423230930754013084525763697 5
    [(2, 4), (3, 1), (23, 1), (58964693, 1), (3044861653679985063343, 1)]
    (by decide)
    (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_58964693
    · exact prime_3044861653679985063343)
    (by decide) (by decide)

/-- `292386187` is prime, by Lucas' test with witness `2`. -/
private theorem prime_292386187 : Nat.Prime 292386187 :=
  Pratt.prime_of_lucas 292386187 2
    [(2, 1), (3, 4), (307, 1), (5879, 1)]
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

/-- `213441916511` is prime, by Lucas' test with witness `13`. -/
private theorem prime_213441916511 : Nat.Prime 213441916511 :=
  Pratt.prime_of_lucas 213441916511 13
    [(2, 1), (5, 1), (73, 1), (292386187, 1)]
    (by decide)
    (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_292386187)
    (by decide) (by decide)

/-- `1224481` is prime, by Lucas' test with witness `13`. -/
private theorem prime_1224481 : Nat.Prime 1224481 :=
  Pratt.prime_of_lucas 1224481 13
    [(2, 5), (3, 1), (5, 1), (2551, 1)]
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

/-- `1257559732178653` is prime, by Lucas' test with witness `2`. -/
private theorem prime_1257559732178653 : Nat.Prime 1257559732178653 :=
  Pratt.prime_of_lucas 1257559732178653 2
    [(2, 2), (3, 1), (7, 1), (23, 1), (531581, 1), (1224481, 1)]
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
    · exact prime_1224481)
    (by decide) (by decide)

/-- `4434155615661930479` is prime, by Lucas' test with witness `17`. -/
private theorem prime_4434155615661930479 : Nat.Prime 4434155615661930479 :=
  Pratt.prime_of_lucas 4434155615661930479 17
    [(2, 1), (41, 1), (43, 1), (1257559732178653, 1)]
    (by decide)
    (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1257559732178653)
    (by decide) (by decide)

/-- `172054593956031949258510691` is prime, by Lucas' test with witness `2`. -/
private theorem prime_172054593956031949258510691 : Nat.Prime 172054593956031949258510691 :=
  Pratt.prime_of_lucas 172054593956031949258510691 2
    [(2, 1), (5, 1), (1361, 1), (2851, 1), (4434155615661930479, 1)]
    (by decide)
    (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4434155615661930479)
    (by decide) (by decide)

/-- `19757330305831588566944191468367130476339` is prime, by Lucas' test with witness `2`. -/
private theorem prime_19757330305831588566944191468367130476339 :
    Nat.Prime 19757330305831588566944191468367130476339 :=
  Pratt.prime_of_lucas 19757330305831588566944191468367130476339 2
    [(2, 1), (269, 1), (213441916511, 1), (172054593956031949258510691, 1)]
    (by decide)
    (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_213441916511
    · exact prime_172054593956031949258510691)
    (by decide) (by decide)

/-- `276602624281642239937218680557139826668747` is prime, by Lucas' test with witness `2`. -/
private theorem prime_276602624281642239937218680557139826668747 :
    Nat.Prime 276602624281642239937218680557139826668747 :=
  Pratt.prime_of_lucas 276602624281642239937218680557139826668747 2
    [(2, 1), (7, 1), (19757330305831588566944191468367130476339, 1)]
    (by decide)
    (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_19757330305831588566944191468367130476339)
    (by decide) (by decide)

/-- The Curve25519 subgroup order is prime, by Lucas' test with witness `2`. -/
private theorem prime_ell_nat :
    Nat.Prime 7237005577332262213973186563042994240857116359379907606001950938285454250989 :=
  Pratt.prime_of_lucas
    7237005577332262213973186563042994240857116359379907606001950938285454250989 2
    [(2, 2), (3, 1), (11, 1), (198211423230930754013084525763697, 1),
      (276602624281642239937218680557139826668747, 1)]
    (by decide)
    (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_198211423230930754013084525763697
    · exact prime_276602624281642239937218680557139826668747)
    (by decide) (by decide)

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

/-- `27413359092552162435694767700453926735143482401279781` is prime, by Lucas' test. -/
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

/-- The Curve25519 twist subgroup order is prime, by Lucas' test with witness `2`. -/
private theorem prime_ellTwist_nat :
    Nat.Prime 14474011154664524427946373126085988481603263447650325797860494125407373907997 :=
  Pratt.prime_of_lucas
    14474011154664524427946373126085988481603263447650325797860494125407373907997 2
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


/-! ## Points of a curve `y^2 = x^3 + a₂ x^2 + a₄ x + a₆` over `ZMod p` -/

/-- A point as an optional pair: its abscissa and the parity of its ordinate. -/
private def pointCode {p : ℕ} [NeZero p] {W : WeierstrassCurve.Affine (ZMod p)} :
    W.Point → Option (ZMod p × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (y.val % 2 = 0))

/-- Two ordinates of one abscissa are equal or opposite, and nonzero opposites differ in parity. -/
private theorem pointCode_injective {p : ℕ} [Fact p.Prime] (hp : p % 2 = 1)
    {W : WeierstrassCurve.Affine (ZMod p)} (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) :
    Function.Injective (pointCode (W := W)) := by
  intro P Q hPQ
  cases P with
  | zero => cases Q with
    | zero => rfl
    | some x y h => simp [pointCode] at hPQ
  | some x₁ y₁ h₁ => cases Q with
    | zero => simp [pointCode] at hPQ
    | some x₂ y₂ h₂ =>
      simp only [pointCode, Option.some.injEq, Prod.mk.injEq] at hPQ
      obtain ⟨hx, hy⟩ := hPQ
      subst hx
      rcases Y_eq_of_X_eq h₁.1 h₂.1 rfl with hy' | hy'
      · subst hy'; rfl
      · by_cases heq : y₁ = y₂
        · subst heq; rfl
        exfalso
        rw [negY, h1, h3] at hy'
        simp only [zero_mul, sub_zero] at hy'
        have hlt₂ := ZMod.val_lt y₂
        have hz : y₂ ≠ 0 := by
          rintro rfl
          exact heq (by simpa using hy')
        have hv : y₁.val = p - y₂.val := by
          rw [hy', ZMod.neg_val]
          simp [hz]
        have hv0 : y₂.val ≠ 0 := by
          rwa [Ne, ZMod.val_eq_zero]
        have hpar : (y₁.val % 2 = 0) ↔ (y₂.val % 2 = 0) := by
          simpa using hy
        rw [hv] at hpar
        omega

private theorem finite_point {p : ℕ} [Fact p.Prime] (hp : p % 2 = 1)
    {W : WeierstrassCurve.Affine (ZMod p)} (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) : Finite W.Point :=
  Finite.of_injective _ (pointCode_injective hp h1 h3)

/-- A curve with `a₁ = a₃ = 0` over `ZMod p`, `p` odd, has at most `2 p + 1` points. -/
private theorem natCard_point_le {p : ℕ} [Fact p.Prime] (hp : p % 2 = 1)
    {W : WeierstrassCurve.Affine (ZMod p)} (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) :
    Nat.card W.Point ≤ 2 * p + 1 := by
  have := Nat.card_le_card_of_injective _ (pointCode_injective hp h1 h3)
  simpa [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_prod, ZMod.card,
    mul_comm] using this

/-- A prime `q` divides the group order if some element is killed by `c q` but not by `c`. -/
private theorem prime_dvd_natCard {G : Type*} [AddCommGroup G] [Finite G] {c q : ℕ}
    (hq : q.Prime) (R : G)
    (hcq : (c * q) • R = 0) (hc : ¬ c • R = 0) : q ∣ Nat.card G := by
  by_cases hdvd : q ∣ addOrderOf R
  · exact hdvd.trans (addOrderOf_dvd_natCard R)
  · exfalso
    have hcop : Nat.Coprime (addOrderOf R) q :=
      Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr hdvd)
    exact hc (addOrderOf_dvd_iff_nsmul_eq_zero.mp
      (hcop.dvd_of_dvd_mul_right (addOrderOf_dvd_of_nsmul_eq_zero hcq)))

private theorem mod_two_modulus : modulus % 2 = 1 := by decide

/-! ## The two group orders are prime -/

theorem ell_prime : Nat.Prime (2 ^ 252 + 27742317777372353535851937790883648493) := by
  rw [show 2 ^ 252 + 27742317777372353535851937790883648493 =
    7237005577332262213973186563042994240857116359379907606001950938285454250989 by norm_num]
  exact prime_ell_nat

theorem ellTwist_prime : Nat.Prime (2 ^ 253 - 55484635554744707071703875581767296995) := by
  rw [show 2 ^ 253 - 55484635554744707071703875581767296995 =
    14474011154664524427946373126085988481603263447650325797860494125407373907997 by norm_num]
  exact prime_ellTwist_nat

private theorem modulus_eq : modulus =
    57896044618658097711785492504343953926634992332820282019728792003956564819949 := by
  decide

/-! ## Two points with one u-coordinate are equal or opposite -/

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

/-- Equal or opposite `k₁` and `k₁ + 8` multiples imply `(k₁ + k₂) • R = 0` unless `8 • R = 0`. -/
private theorem nsmul_add_eq_zero {G : Type*} [AddCommGroup G] {R : G} {k₁ k₂ : ℕ}
    (h : k₁ • R = k₂ • R ∨ k₁ • R = -(k₂ • R)) (h8 : k₂ = k₁ + 8) (hR : ¬ 8 • R = 0) :
    (k₁ + k₂) • R = 0 := by
  rcases h with h | h
  · rw [h8, add_nsmul] at h
    exact absurd (by simpa using h) hR
  · rw [add_nsmul, h, neg_add_cancel]

private theorem encodeUCoordinate_injective : Function.Injective encodeUCoordinate := by
  intro a b h
  simpa using congrArg decodeUCoordinate h

/-! ## Kernel evaluations of the ladder -/

private theorem decodeScalar_k₁ : decodeScalar (EthLib.Base.ByteOrder.toLE 32
    28948022309329048855892746252171976963428465437519630424007803753141817003952) =
    28948022309329048855892746252171976963428465437519630424007803753141817003952 := by
  decide +kernel

private theorem decodeScalar_k₂ : decodeScalar (EthLib.Base.ByteOrder.toLE 32
    28948022309329048855892746252171976963428465437519630424007803753141817003960) =
    28948022309329048855892746252171976963428465437519630424007803753141817003960 := by
  decide +kernel

/-- Two clamped scalars `k₁` and `k₂ = k₁ + 8` with `k₁ + k₂ = 8 ℓ` give one output at `u = 9`. -/
private theorem curve_collision :
    x25519 (EthLib.Base.ByteOrder.toLE 32
      28948022309329048855892746252171976963428465437519630424007803753141817003952)
      (encodeUCoordinate (toZMod.symm 9)) =
    x25519 (EthLib.Base.ByteOrder.toLE 32
      28948022309329048855892746252171976963428465437519630424007803753141817003960)
      (encodeUCoordinate (toZMod.symm 9)) := by
  decide +kernel

private theorem curve_collision_ne :
    x25519 (EthLib.Base.ByteOrder.toLE 32
      28948022309329048855892746252171976963428465437519630424007803753141817003952)
      (encodeUCoordinate (toZMod.symm 9)) ≠ encodeUCoordinate 0 := by
  decide +kernel

/-! ## Arithmetic of the two orders -/

private theorem eq_of_dvd_of_le {n m B : ℕ} (hd : m ∣ n) (hpos : 0 < n) (hB : B < 2 * m)
    (hle : n ≤ B) :
    n = m := by
  obtain ⟨c, rfl⟩ := hd
  have hc : c < 2 := Nat.lt_of_mul_lt_mul_left (hle.trans_lt (by rw [mul_comm]; exact hB))
  interval_cases c
  · simp at hpos
  · simp

private theorem eq_or_eq_of_dvd_of_le {n m B : ℕ} (hd : m ∣ n) (hpos : 0 < n) (hB : B < 3 * m)
    (hle : n ≤ B) : n = m ∨ n = 2 * m := by
  obtain ⟨c, rfl⟩ := hd
  have hc : c < 3 := Nat.lt_of_mul_lt_mul_left (hle.trans_lt (by rw [mul_comm]; exact hB))
  interval_cases c
  · simp at hpos
  · simp
  · right; ring

/-! ## The order of Curve25519 -/

private theorem finite_curve25519 : Finite curve25519.Point := finite_point mod_two_modulus rfl rfl

private theorem finite_curve25519Twist : Finite curve25519Twist.Point :=
  finite_point mod_two_modulus rfl rfl

/-- The base point `u = 9` of RFC 7748 is on the curve. -/
private theorem exists_uCoord_eq_nine : ∃ G : curve25519.Point, uCoord G = 9 :=
  exists_uCoord_eq_of_isSquare
    ⟨14781619447589544791020593568409986887264606134616475288964881837755586237401, by decide⟩

/-- `8 ℓ` kills the base point. -/
private theorem eight_ell_smul_eq_zero {G : curve25519.Point} (hG : uCoord G = 9) :
    (8 * (2 ^ 252 + 27742317777372353535851937790883648493)) • G = 0 := by
  have e₁ := x25519_encodeUCoordinate (EthLib.Base.ByteOrder.toLE 32
    28948022309329048855892746252171976963428465437519630424007803753141817003952) G
  have e₂ := x25519_encodeUCoordinate (EthLib.Base.ByteOrder.toLE 32
    28948022309329048855892746252171976963428465437519630424007803753141817003960) G
  rw [hG, decodeScalar_k₁] at e₁
  rw [hG, decodeScalar_k₂] at e₂
  have hne := curve_collision_ne
  have hc := curve_collision
  rw [e₁, e₂] at hc
  rw [e₁] at hne
  have hu := toZMod.symm.injective (encodeUCoordinate_injective hc)
  have h0 :
      uCoord (28948022309329048855892746252171976963428465437519630424007803753141817003952 • G)
      ≠ 0 := by
    intro h
    apply hne
    rw [h, map_zero]
  rw [← twistUCoord_one, ← twistUCoord_one] at hu
  rw [← twistUCoord_one] at h0
  have h8 : ¬ 8 • G = 0 := by
    rw [eight_smul_eq_zero_iff_uCoord_mem, hG]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨by decide, by decide, by decide, by decide⟩
  have := nsmul_add_eq_zero (eq_or_eq_neg_of_twistUCoord_eq one_ne_zero rfl rfl hu h0) rfl h8
  rwa [show 28948022309329048855892746252171976963428465437519630424007803753141817003952 +
    (28948022309329048855892746252171976963428465437519630424007803753141817003952 + 8) =
    8 * (2 ^ 252 + 27742317777372353535851937790883648493) by norm_num] at this

/-- Curve25519 over `F_p` has exactly `8 ℓ` points. -/
theorem natCard_curve25519 :
    Nat.card curve25519.Point = 8 * (2 ^ 252 + 27742317777372353535851937790883648493) := by
  have := finite_curve25519
  have hle := natCard_point_le mod_two_modulus (W := curve25519) rfl rfl
  obtain ⟨P₈, hP₈⟩ := exists_uCoord_eq_of_isSquare (u := orderEightU₁)
    ⟨25869741026945134960544184956460972567356779614910045322022475500191642319642, by decide⟩
  have h8 : 8 ∣ Nat.card curve25519.Point := by
    rw [← addOrderOf_eq_eight_of_uCoord_mem (P := P₈) (by simp [hP₈])]
    exact addOrderOf_dvd_natCard P₈
  obtain ⟨G, hG⟩ := exists_uCoord_eq_nine
  have hl := prime_dvd_natCard ell_prime G (eight_ell_smul_eq_zero hG) (by
    rw [eight_smul_eq_zero_iff_uCoord_mem, hG]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨by decide, by decide, by decide, by decide⟩)
  have hd : 8 * (2 ^ 252 + 27742317777372353535851937790883648493) ∣ Nat.card curve25519.Point :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h8 hl
  exact eq_of_dvd_of_le hd Nat.card_pos (by rw [modulus_eq]; norm_num) hle

/-! ## The order of the quadratic twist -/

private theorem not_isSquare_of_powMod (c : ℕ) (hc0 : (c : ZMod modulus) ≠ 0)
    (h : Nat.powMod c ((modulus - 1) / 2) modulus ≠ 1 % modulus) :
    ¬ IsSquare (c : ZMod modulus) := by
  rintro ⟨y, hy⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hc0 (by simpa using hy)
  apply h
  rw [← PowMod.natCast_pow_eq_one_iff, hy, ← pow_two, ← pow_mul,
    show 2 * ((modulus - 1) / 2) = modulus - 1 by decide]
  exact ZMod.pow_card_sub_one_eq_one hy0

/-- `u^2 + 486662 u + 1` has no root modulo `p`, since `486662^2 - 4` is not a square. -/
private theorem quadratic_ne_zero (u : ZMod modulus) : u ^ 2 + 486662 * u + 1 ≠ 0 := by
  intro h
  apply not_isSquare_of_powMod 236839902240 (by decide) (by decide)
  refine ⟨2 * u + 486662, ?_⟩
  rw [show ((236839902240 : ℕ) : ZMod modulus) = 486662 ^ 2 - 4 by decide]
  linear_combination (-4 : ZMod modulus) * h

/-- The point `u = 2` of the twist. -/
private theorem exists_twistUCoord_eq_two : ∃ R : curve25519Twist.Point, twistUCoord 2 R = 2 := by
  apply exists_twistUCoord_eq_of_not_isSquare
  rw [show (2 : ZMod modulus) * 2 * 2 + 486662 * 2 * 2 + 2 =
      ((1946658 : ℕ) : ZMod modulus) by decide]
  exact not_isSquare_of_powMod 1946658 (by decide) (by decide)

private theorem decodeScalar_t₁ : decodeScalar (EthLib.Base.ByteOrder.toLE 32
    57896044618658097711785492504343953926413053790601303191441976501629495631984) =
    57896044618658097711785492504343953926413053790601303191441976501629495631984 := by
  decide +kernel

private theorem decodeScalar_t₂ : decodeScalar (EthLib.Base.ByteOrder.toLE 32
    57896044618658097711785492504343953926413053790601303191441976501629495631992) =
    57896044618658097711785492504343953926413053790601303191441976501629495631992 := by
  decide +kernel

/-- Two clamped scalars `t₁` and `t₂ = t₁ + 8` with `t₁ + t₂ = 8 ℓ'` give one output at `u = 2`. -/
private theorem twist_collision :
    x25519 (EthLib.Base.ByteOrder.toLE 32
      57896044618658097711785492504343953926413053790601303191441976501629495631984)
      (encodeUCoordinate (toZMod.symm 2)) =
    x25519 (EthLib.Base.ByteOrder.toLE 32
      57896044618658097711785492504343953926413053790601303191441976501629495631992)
      (encodeUCoordinate (toZMod.symm 2)) := by
  decide +kernel

private theorem twist_collision_ne :
    x25519 (EthLib.Base.ByteOrder.toLE 32
      57896044618658097711785492504343953926413053790601303191441976501629495631984)
      (encodeUCoordinate (toZMod.symm 2)) ≠ encodeUCoordinate 0 := by
  decide +kernel

private theorem eight_ellTwist_smul_eq_zero {R : curve25519Twist.Point} (hR : twistUCoord 2 R = 2) :
    (8 * (2 ^ 253 - 55484635554744707071703875581767296995)) • R = 0 := by
  have e₁ := x25519_encodeUCoordinate_twist zmod_two_ne_zero (EthLib.Base.ByteOrder.toLE 32
    57896044618658097711785492504343953926413053790601303191441976501629495631984) R
  have e₂ := x25519_encodeUCoordinate_twist zmod_two_ne_zero (EthLib.Base.ByteOrder.toLE 32
    57896044618658097711785492504343953926413053790601303191441976501629495631992) R
  rw [hR, decodeScalar_t₁] at e₁
  rw [hR, decodeScalar_t₂] at e₂
  have hne := twist_collision_ne
  have hc := twist_collision
  rw [e₁, e₂] at hc
  rw [e₁] at hne
  have hu := toZMod.symm.injective (encodeUCoordinate_injective hc)
  have h0 : twistUCoord (2 : ZMod modulus)
      (57896044618658097711785492504343953926413053790601303191441976501629495631984 • R) ≠ 0 := by
    intro h
    apply hne
    rw [h, map_zero]
  have h8 : ¬ 8 • R = 0 := by
    rw [eight_smul_eq_zero_iff_twistUCoord_mem, hR]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨by decide, by decide⟩
  have := nsmul_add_eq_zero (eq_or_eq_neg_of_twistUCoord_eq zmod_two_ne_zero rfl rfl hu h0) rfl h8
  rwa [show 57896044618658097711785492504343953926413053790601303191441976501629495631984 +
    (57896044618658097711785492504343953926413053790601303191441976501629495631984 + 8) =
    8 * (2 ^ 253 - 55484635554744707071703875581767296995) by norm_num] at this

/-- The twist has `4 ℓ'` or `8 ℓ'` points, so its order divides `8 ℓ'`. -/
private theorem natCard_twist_mem :
    Nat.card curve25519Twist.Point = 4 * (2 ^ 253 - 55484635554744707071703875581767296995) ∨
    Nat.card curve25519Twist.Point = 8 * (2 ^ 253 - 55484635554744707071703875581767296995) := by
  have := finite_curve25519Twist
  have hle := natCard_point_le mod_two_modulus (W := curve25519Twist) rfl rfl
  obtain ⟨Q, hQ⟩ := exists_twistUCoord_eq_neg_one
  have hQ4 : 2 ^ (1 + 1) • Q = 0 :=
    four_smul_eq_zero_of_eight_smul_eq_zero_twist
      ((eight_smul_eq_zero_iff_twistUCoord_mem Q).mpr (by simp [hQ]))
  have hQ2 : ¬ 2 ^ 1 • Q = 0 := by
    rw [pow_one, two_nsmul_eq_zero_iff_twistUCoord_eq_zero zmod_four_ne_zero zmod_two_ne_zero
      quadratic_ne_zero, hQ]
    decide
  have h4 : 4 ∣ Nat.card curve25519Twist.Point := by
    have := addOrderOf_eq_prime_pow (p := 2) (hp := ⟨Nat.prime_two⟩) hQ2 hQ4
    rw [show (4 : ℕ) = 2 ^ (1 + 1) by norm_num, ← this]
    exact addOrderOf_dvd_natCard Q
  obtain ⟨R, hR⟩ := exists_twistUCoord_eq_two
  have hl := prime_dvd_natCard ellTwist_prime R (eight_ellTwist_smul_eq_zero hR) (by
    rw [eight_smul_eq_zero_iff_twistUCoord_mem, hR]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨by decide, by decide⟩)
  have hd : 4 * (2 ^ 253 - 55484635554744707071703875581767296995) ∣
      Nat.card curve25519Twist.Point :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h4 hl
  rcases eq_or_eq_of_dvd_of_le hd Nat.card_pos (by rw [modulus_eq]; norm_num) hle with h | h
  · exact .inl h
  · right; rw [h]; ring

/-! ## The all-zero output -/

/-- A prime `q ≥ 2^252` divides no `2 k` for a clamped scalar `k`. -/
private theorem not_dvd_two_mul_decodeScalar {q : ℕ} (hq : q.Prime) (hq252 : 2 ^ 252 ≤ q)
    (key : Key) :
    ¬ q ∣ 2 * decodeScalar key := by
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
    (hq : q.Prime)
    (hcard : Nat.card G ∣ 8 * q) {k : ℕ} (hk : ¬ q ∣ k) {P : G} (h : k • P = 0) : 8 • P = 0 := by
  have h1 := addOrderOf_dvd_of_nsmul_eq_zero h
  have h2 := (addOrderOf_dvd_natCard P).trans hcard
  have hcop : Nat.Coprime (addOrderOf P) q :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr (fun hd => hk (hd.trans h1)))
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (hcop.dvd_of_dvd_mul_right h2)

private theorem natCard_twist_dvd :
    Nat.card curve25519Twist.Point ∣ 8 * (2 ^ 253 - 55484635554744707071703875581767296995) := by
  rcases natCard_twist_mem with h | h
  · rw [h]; exact ⟨2, by ring⟩
  · rw [h]

/-- X25519 returns 32 zero bytes exactly on the inputs of small order, for every key. -/
theorem x25519_eq_zero_iff (key u : Key) :
    x25519 key u = encodeUCoordinate 0 ↔
      toZMod (decodeUCoordinate u) ∈
        ({0, 1, -1, orderEightU₁, orderEightU₂} : Set (ZMod modulus)) := by
  refine ⟨fun h => ?_, x25519_eq_encodeUCoordinate_zero_of_mem key u⟩
  rcases x25519_eq_curve_or_twist key u with ⟨-, P, hP, hx⟩ | ⟨-, Q, hQ, hx⟩
  · have := finite_curve25519
    rw [hx] at h
    have h0 : uCoord (decodeScalar key • P) = 0 :=
      (map_eq_zero_iff _ toZMod.symm.injective).mp (encodeUCoordinate_injective h)
    have h2 := two_nsmul_eq_zero_of_uCoord_eq_zero h0
    rw [smul_smul] at h2
    have h8 := eight_smul_eq_zero_of_nsmul ell_prime (by rw [natCard_curve25519])
      (not_dvd_two_mul_decodeScalar ell_prime (by norm_num) key) h2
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
    have h0 : twistUCoord (2 : ZMod modulus) (decodeScalar key • Q) = 0 :=
      (map_eq_zero_iff _ toZMod.symm.injective).mp (encodeUCoordinate_injective h)
    have h2 := two_nsmul_eq_zero_of_twistUCoord_eq_zero zmod_two_ne_zero h0
    rw [smul_smul] at h2
    have h8 := eight_smul_eq_zero_of_nsmul ellTwist_prime natCard_twist_dvd
      (not_dvd_two_mul_decodeScalar ellTwist_prime (by norm_num) key) h2
    have hm := (eight_smul_eq_zero_iff_twistUCoord_mem Q).mp h8
    rw [hQ] at hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm ⊢
    rcases hm with hm | hm
    · exact .inl hm
    · exact .inr (.inr (.inl hm))

/-! ## The exact order of the twist -/

/-- An element of the twist killed by `8` has code `none`, or abscissa `0` or `-2`. -/
private theorem pointCode_mem_of_eight_smul {Q : curve25519Twist.Point} (h : 8 • Q = 0) :
    pointCode Q ∈ ([none, some ((0 : ZMod modulus), true), some (0, false), some (-2, true),
      some (-2, false)] : List (Option (ZMod modulus × Bool))).toFinset := by
  have hu := (eight_smul_eq_zero_iff_twistUCoord_mem Q).mp h
  cases Q with
  | zero => simp [pointCode]
  | some x y hxy =>
    simp only [twistUCoord, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    have hx : x = 0 ∨ x = -2 := by
      rcases hu with hu | hu
      · left
        rwa [div_eq_zero_iff, or_iff_left zmod_two_ne_zero] at hu
      · right
        rw [div_eq_iff zmod_two_ne_zero] at hu
        rw [hu]; ring
    have hb := Bool.eq_false_or_eq_true (decide (y.val % 2 = 0))
    rcases hx with rfl | rfl <;> rcases hb with hb | hb <;> simp only [pointCode, hb] <;> simp

/-- The quadratic twist of Curve25519 over `F_p` has exactly `4 ℓ'` points.

Otherwise it has `8 ℓ'` points and an order-8 subgroup, while at most five codes are killed by 8. -/

theorem natCard_twist :
    Nat.card curve25519Twist.Point = 4 * (2 ^ 253 - 55484635554744707071703875581767296995) := by
  rcases natCard_twist_mem with h | h
  · exact h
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
    ⟨pointCode (Multiplicative.toAdd (x : Multiplicative curve25519Twist.Point)),
      pointCode_mem_of_eight_smul (hk x)⟩
  have hf : Function.Injective f := by
    intro a b hab
    have := congrArg Subtype.val hab
    exact Subtype.ext (Multiplicative.toAdd.injective
      (pointCode_injective mod_two_modulus rfl rfl this))
  have hle := Nat.card_le_card_of_injective f hf
  rw [hH, Nat.card_eq_fintype_card, Fintype.card_coe] at hle
  have h5 := List.toFinset_card_le ([none, some ((0 : ZMod modulus), true), some (0, false),
    some (-2, true), some (-2, false)] : List (Option (ZMod modulus × Bool)))
  rw [← hS] at h5
  simp only [List.length_cons, List.length_nil] at h5
  omega

/-! ## Public keys -/

private theorem uCoord_neg (P : curve25519.Point) : uCoord (-P) = uCoord P := by
  cases P with
  | zero => rfl
  | some x y h => rfl

private theorem toLE_nine :
    EthLib.Base.ByteOrder.toLE 32 9 = encodeUCoordinate (toZMod.symm 9) := by
  decide +kernel

/-- `8 G` has order `ℓ` for the base point `G` (`u = 9`). -/
private theorem addOrderOf_eight_smul {G : curve25519.Point} (hG : uCoord G = 9) :
    addOrderOf (8 • G) = 2 ^ 252 + 27742317777372353535851937790883648493 := by
  have hf : Fact (Nat.Prime (2 ^ 252 + 27742317777372353535851937790883648493)) := ⟨ell_prime⟩
  apply addOrderOf_eq_prime
  · rw [← mul_nsmul, mul_comm]
    exact eight_ell_smul_eq_zero hG
  · rw [Ne, eight_smul_eq_zero_iff_uCoord_mem, hG]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨by decide, by decide, by decide, by decide⟩

/-- A multiple `j • H` of a point of prime order `L` with `0 < j < L` has a nonzero u-coordinate. -/
private theorem uCoord_nsmul_ne_zero {L : ℕ} (hLp : L.Prime) (hL : 2 < L) {H : curve25519.Point}
    (hH : addOrderOf H = L) {j : ℕ} (hj0 : 0 < j) (hjl : j < L) : uCoord (j • H) ≠ 0 := by
  intro h
  have h2 := two_nsmul_eq_zero_of_uCoord_eq_zero h
  rw [smul_smul] at h2
  have hd := addOrderOf_dvd_of_nsmul_eq_zero h2
  rw [hH] at hd
  rcases (Nat.Prime.dvd_mul hLp).mp hd with h2' | hj'
  · have := Nat.le_of_dvd (by norm_num) h2'
    omega
  · have := Nat.le_of_dvd hj0 hj'
    omega

/-- For `H` of prime order `L` in `[2^252, 2^253)` and `j, j'` in `[2^251, 2^252)`.

Their u-coordinates agree iff `j = j'` or `j + j' = L`. -/
private theorem uCoord_nsmul_eq_iff {L : ℕ} (hLp : L.Prime) (hL1 : 2 ^ 252 ≤ L) (hL2 : L < 2 ^ 253)
    {H : curve25519.Point} (hH : addOrderOf H = L) {j j' : ℕ} (hj1 : 2 ^ 251 ≤ j)
    (hj2 : j < 2 ^ 252)
    (hj1' : 2 ^ 251 ≤ j') (hj2' : j' < 2 ^ 252) :
    uCoord (j • H) = uCoord (j' • H) ↔ j = j' ∨ j + j' = L := by
  have hjl : j < L := by omega
  have hjl' : j' < L := by omega
  constructor
  · intro hu
    rw [← twistUCoord_one, ← twistUCoord_one] at hu
    have h0 := uCoord_nsmul_ne_zero hLp (by omega) hH (by omega) hjl
    rw [← twistUCoord_one] at h0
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
      rw [h1, uCoord_neg]

/-- Two keys give one X25519 public key exactly when their clamped scalars match or sum to `8 ℓ`. -/
theorem publicKey_eq_iff (key key' : Key) :
    publicKey key = publicKey key' ↔
      decodeScalar key = decodeScalar key' ∨
        decodeScalar key + decodeScalar key' =
          8 * (2 ^ 252 + 27742317777372353535851937790883648493) := by
  obtain ⟨G, hG⟩ := exists_uCoord_eq_nine
  have hH := addOrderOf_eight_smul hG
  obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero (decodeScalar_mod_eight key)
  obtain ⟨j', hj'⟩ := Nat.dvd_of_mod_eq_zero (decodeScalar_mod_eight key')
  have l1 := decodeScalar_lt key
  have l2 := le_decodeScalar key
  have l3 := decodeScalar_lt key'
  have l4 := le_decodeScalar key'
  have e : ∀ (k : Key) (i : ℕ), decodeScalar k = 8 * i →
      publicKey k = encodeUCoordinate (toZMod.symm (uCoord (i • (8 • G)))) := by
    intro k i hk
    have := x25519_encodeUCoordinate k G
    rw [hG, ← toLE_nine, hk, show 8 * i = i * 8 from Nat.mul_comm 8 i, ← smul_smul] at this
    exact this
  rw [e key j hj, e key' j' hj', hj, hj']
  have hiff := uCoord_nsmul_eq_iff ell_prime (by norm_num) (by norm_num) hH
    (j := j) (j' := j') (by omega) (by omega) (by omega) (by omega)
  constructor
  · intro h
    rcases hiff.mp (toZMod.symm.injective (encodeUCoordinate_injective h)) with h1 | h1
    · left; rw [h1]
    · right; rw [← mul_add, h1]
  · intro h
    have : uCoord (j • (8 • G)) = uCoord (j' • (8 • G)) := by
      apply hiff.mpr
      rcases h with h1 | h1
      · left; omega
      · right; omega
    rw [this]


end EthLib.Cryptography.X25519
