module

public import EthLib.Cryptography.Bls.Fp
public import EthLib.Cryptography.Proofs.Pratt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.FieldTheory.Finite.Basic
public import EthLib.Cryptography.Proofs.Montgomery.ZMod
public import EthLib.Cryptography.Proofs.BaseField

/-!
# Proofs: `Fp` as a Mathlib finite field

This file maps `Fp`, held in Montgomery form, to Mathlib's `ZMod p`, as the scalar field proofs do.

The notes of the scalar field proofs on the scoped field instance apply here too.

The square root is not treated here, but with the decompression proofs that need it.
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.Fp

-- The `decide`-checked powers and factorization identities exceed the default depth.
set_option maxRecDepth 8000

/-! ## The Lucas certificate chain (Pratt tree) for `p` -/

-- The factors of `p - 1` reach 234 bits, beyond the range of `norm_num`.
--
-- So the primality of `p` is a chain of Lucas certificates, a Pratt tree.
--
-- The factorization is `p - 1 = 2 * 3^2 * 11 * 23 * 47 * 10177 * 859267 * 52437899 * q1 * q2`.
--
-- The two large primes are these:
-- - `q1 = 2584487767265781317813`.
-- - `q2 = 15778400344354997994418419698270088123916926905054652752758194827714659`.
--
-- Each of the two large factors carries its own certificate, with ten auxiliary primes in total.
--
-- The kernel checks every modular power, so the whole tree needs no compiled code.

/-- Pratt-tree node: `9272813673901` is prime (Lucas certificate, witness `2`). -/
private theorem prime_9272813673901 : Nat.Prime 9272813673901 :=
  Pratt.prime_of_lucas 9272813673901 2
    [(2, 2), (3, 1), (5, 2), (7, 1), (7577, 1), (582767, 1)]
    (by decide)
    (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide) (by decide)

/-- Pratt-tree node: `1928745244171409` is prime (Lucas certificate, witness `3`). -/
private theorem prime_1928745244171409 : Nat.Prime 1928745244171409 :=
  Pratt.prime_of_lucas 1928745244171409 3 [(2, 4), (13, 1), (9272813673901, 1)] (by decide)
    (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;>
        first
        | exact prime_9272813673901
        | norm_num)
    (by decide) (by decide)

/-- Pratt-tree node: `7259797099061183477` is prime (Lucas certificate, witness `2`). -/
private theorem prime_7259797099061183477 : Nat.Prime 7259797099061183477 :=
  Pratt.prime_of_lucas 7259797099061183477 2 [(2, 2), (941, 1), (1928745244171409, 1)] (by decide)
    (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;>
        first
        | exact prime_1928745244171409
        | norm_num)
    (by decide) (by decide)

/-- Pratt-tree node: `2584487767265781317813` is prime (Lucas certificate, witness `2`). -/
private theorem prime_2584487767265781317813 : Nat.Prime 2584487767265781317813 :=
  Pratt.prime_of_lucas 2584487767265781317813 2
    [(2, 2), (89, 1), (7259797099061183477, 1)]
    (by decide)
    (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;>
        first
        | exact prime_7259797099061183477
        | norm_num)
    (by decide) (by decide)

/-- Pratt-tree node: `64881703735777` is prime (Lucas certificate, witness `5`). -/
private theorem prime_64881703735777 : Nat.Prime 64881703735777 :=
  Pratt.prime_of_lucas 64881703735777 5 [(2, 5), (3, 7), (927093389, 1)] (by decide)
    (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> norm_num)
    (by decide) (by decide)

/-- Pratt-tree node: `92691255082156974996979` is prime (Lucas certificate, witness `3`). -/
private theorem prime_92691255082156974996979 : Nat.Prime 92691255082156974996979 :=
  Pratt.prime_of_lucas 92691255082156974996979 3
    [(2, 1), (3, 1), (31, 1), (467, 1), (16447, 1), (64881703735777, 1)]
    (by decide)
    (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact prime_64881703735777
        | norm_num)
    (by decide) (by decide)

/-- Pratt-tree node: `43670061551` is prime (Lucas certificate, witness `7`). -/
private theorem prime_43670061551 : Nat.Prime 43670061551 :=
  Pratt.prime_of_lucas 43670061551 7 [(2, 1), (5, 2), (17, 1), (51376543, 1)] (by decide)
    (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> norm_num)
    (by decide) (by decide)

/-- Pratt-tree node: `13090036741` is prime (Lucas certificate, witness `10`). -/
private theorem prime_13090036741 : Nat.Prime 13090036741 :=
  Pratt.prime_of_lucas 13090036741 10
    [(2, 2), (3, 1), (5, 1), (11, 1), (47, 1), (421987, 1)]
    (by decide)
    (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide) (by decide)

/-- Pratt-tree node: `3819663927398918131021` is prime (Lucas certificate, witness `6`). -/
private theorem prime_3819663927398918131021 : Nat.Prime 3819663927398918131021 :=
  Pratt.prime_of_lucas 3819663927398918131021 6
    [(2, 2), (3, 2), (5, 1), (19, 1), (113, 1), (755057, 1), (13090036741, 1)]
    (by decide)
    (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact prime_13090036741
        | norm_num)
    (by decide) (by decide)

/-- Pratt-tree node: `1125266252156850182658904441386709967` is prime (Lucas certificate, witness `5`). -/
private theorem prime_1125266252156850182658904441386709967 : Nat.Prime 1125266252156850182658904441386709967 :=
  Pratt.prime_of_lucas 1125266252156850182658904441386709967 5
    [(2, 1), (3373, 1), (43670061551, 1), (3819663927398918131021, 1)]
    (by decide)
    (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;>
        first
        | exact prime_43670061551
        | exact prime_3819663927398918131021
        | norm_num)
    (by decide) (by decide)

/-- Pratt-tree node: `15778400344354997994418419698270088123916926905054652752758194827714659` is prime (Lucas certificate, witness `2`). -/
private theorem prime_15778400344354997994418419698270088123916926905054652752758194827714659 : Nat.Prime 15778400344354997994418419698270088123916926905054652752758194827714659 :=
  Pratt.prime_of_lucas 15778400344354997994418419698270088123916926905054652752758194827714659 2
    [(2, 1), (3, 1), (53, 1), (475709467, 1), (92691255082156974996979, 1),
     (1125266252156850182658904441386709967, 1)]
    (by decide)
    (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact prime_92691255082156974996979
        | exact prime_1125266252156850182658904441386709967
        | norm_num)
    (by decide) (by decide)

/-- The BLS12-381 base field modulus is below `2^381`. -/
theorem modulus_lt_two_pow_381 : modulus < 2 ^ 381 := by
  -- Writing `2^381` as `(2^127)^3` keeps each power below the evaluation threshold of `decide`.
  rw [show 381 = 127 * 3 from rfl, pow_mul]
  decide

/-- The BLS12-381 base field modulus is prime, by a Lucas certificate chain (Pratt tree).

Every prime factor of `p - 1` beyond `norm_num` range carries its own certificate above.

Witness: `2` is a primitive root mod `p`. -/
theorem modulus_prime : Nat.Prime modulus :=
  Pratt.prime_of_lucas modulus 2
    [(2, 1), (3, 2), (11, 1), (23, 1), (47, 1), (10177, 1), (859267, 1), (52437899, 1),
     (2584487767265781317813, 1),
     (15778400344354997994418419698270088123916926905054652752758194827714659, 1)]
    (by decide)
    (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact prime_2584487767265781317813
        | exact prime_15778400344354997994418419698270088123916926905054652752758194827714659
        | norm_num)
    (by decide) (by decide)

instance : Fact (Nat.Prime modulus) := ⟨modulus_prime⟩

open EthLib.Cryptography.Montgomery (toZMod_injective toZMod_pow toZMod_inv toZMod_natCast)

instance : Fact (Nat.Prime params.p) := ⟨modulus_prime⟩

instance : Fact (1 < params.p) := ⟨by decide⟩

/-- `2` is not a square modulo `p`. -/
theorem sq_ne_two (z : ZMod modulus) : z * z ≠ 2 := fun h =>
  -- The kernel computes `2^((p - 1) / 2) ≠ 1`, so `2` is not a square.
  PowMod.pow_ne_natCast 2 2 (by decide) (by decide) (by decide +kernel) z
    (by rw [Nat.cast_ofNat, ← h]; ring)

/-! ## The map to `ZMod p` -/

/-- `Fp` and Mathlib's `ZMod p` are isomorphic rings.

The map sends an element to the integer mod `p` that it stands for. -/
def toZMod : Fp ≃+* ZMod modulus := Montgomery.toZModEquiv

/-- The isomorphism is the map of the Montgomery form. -/
theorem toZMod_apply (a : Fp) : toZMod a = Montgomery.toZMod a := rfl

/-- The map to `ZMod p` sends a sum to the sum. -/
@[simp] theorem toZMod_add (a b : Fp) : toZMod (a + b) = toZMod a + toZMod b :=
  Montgomery.toZMod_add a b

/-- The map to `ZMod p` sends a product to the product. -/
@[simp] theorem toZMod_mul (a b : Fp) : toZMod (a * b) = toZMod a * toZMod b :=
  Montgomery.toZMod_mul a b

/-- The map to `ZMod p` sends a difference to the difference. -/
@[simp] theorem toZMod_sub (a b : Fp) : toZMod (a - b) = toZMod a - toZMod b :=
  Montgomery.toZMod_sub a b

/-- The map to `ZMod p` sends a negation to the negation. -/
@[simp] theorem toZMod_neg (a : Fp) : toZMod (-a) = -toZMod a :=
  Montgomery.toZMod_neg a

/-- The map to `ZMod p` sends zero to zero. -/
@[simp] theorem toZMod_zero : toZMod (0 : Fp) = 0 := by
  rw [toZMod_apply, Montgomery.toZMod_zero]
  rfl

/-- The map to `ZMod p` sends one to one. -/
@[simp] theorem toZMod_one : toZMod (1 : Fp) = 1 := by
  rw [toZMod_apply, Montgomery.toZMod_one]
  rfl

/-- Two elements with the same image in `ZMod p` are equal. -/
theorem toZMod_inj {a b : Fp} : toZMod a = toZMod b ↔ a = b :=
  toZMod.injective.eq_iff

/-- The map to `ZMod p` sends the element of `n` to the cast of `n`. -/
theorem toZMod_ofNat (n : Nat) : toZMod (Fp.ofNat n) = n := by
  rw [toZMod_apply]
  exact Montgomery.toZMod_ofNat n

/-- `Fp` has `p` elements. -/
theorem card_eq : Fintype.card Fp = modulus := Montgomery.card_eq

/-! ## The integer of an element

These lemmas give the integer of each result, so a proof does not need the representation of `Fp`.
-/

/-- The integer of an element is its value in `ZMod p`. -/
theorem val_eq (a : Fp) : a.val = (toZMod a).val := by
  unfold val
  exact Montgomery.toNat_eq a

/-- The integer of an element is below `p`. -/
theorem val_lt (a : Fp) : a.val < modulus := by
  unfold val
  exact Montgomery.toNat_lt a

/-- Two elements with the same integer are equal. -/
theorem ext {a b : Fp} (h : a.val = b.val) : a = b := by
  rw [val_eq, val_eq] at h
  exact toZMod.injective (ZMod.val_injective _ h)

/-- The element of `n` has the integer `n mod p`. -/
theorem val_ofNat (n : Nat) : (ofNat n).val = n % modulus := by
  rw [val_eq, toZMod_ofNat]
  exact ZMod.val_natCast _ n

/-- The element of an integer below `p` has that integer. -/
theorem val_ofNat_of_lt {n : Nat} (h : n < modulus) : (ofNat n).val = n := by
  rw [val_ofNat, Nat.mod_eq_of_lt h]

/-- Zero has the integer `0`. -/
@[simp] theorem val_zero : (0 : Fp).val = 0 := by
  rw [val_eq, toZMod_apply, Montgomery.toZMod_zero]
  exact ZMod.val_zero

/-- One has the integer `1`. -/
@[simp] theorem val_one : (1 : Fp).val = 1 := by
  rw [val_eq, toZMod_apply, Montgomery.toZMod_one]
  exact ZMod.val_one _

/-- The integer of a sum is the sum mod `p`. -/
theorem val_add (a b : Fp) : (a + b).val = (a.val + b.val) % modulus := by
  rw [val_eq, val_eq, val_eq, map_add]
  exact ZMod.val_add _ _

/-- The integer of a product is the product mod `p`. -/
theorem val_mul (a b : Fp) : (a * b).val = a.val * b.val % modulus := by
  rw [val_eq, val_eq, val_eq, map_mul]
  exact ZMod.val_mul _ _

/-- The integer of a negation is `p` minus the integer, mod `p`. -/
theorem val_neg (a : Fp) : (-a).val = (modulus - a.val) % modulus := by
  have hneg : toZMod (-a) = -toZMod a := Montgomery.toZMod_neg a
  rw [val_eq, val_eq, hneg, ZMod.neg_val]
  split_ifs with h
  · rw [h, ZMod.val_zero, Nat.sub_zero, Nat.mod_self]
  · have h0 : (toZMod a).val ≠ 0 := fun h0 => h ((ZMod.val_eq_zero _).mp h0)
    have hlt := ZMod.val_lt (toZMod a)
    rw [Nat.mod_eq_of_lt (by omega)]

/-- The integer of a difference is `p` minus the second integer, plus the first, mod `p`. -/
theorem val_sub (a b : Fp) : (a - b).val = (modulus - b.val + a.val) % modulus := by
  have h : a - b = a + -b :=
    toZMod.injective (by rw [toZMod_sub, toZMod_add, toZMod_neg, sub_eq_add_neg])
  rw [h, val_add, val_neg, Nat.add_mod_mod, Nat.add_comm]

/-- The Boolean equality of `Fp` is equality.

Proofs use it instead of unifying with the Boolean equality, which would compute its arguments. -/
theorem beq_iff {a b : Fp} : a.beq b = true ↔ a = b := beq_iff_eq

/-- The zero test reads the integer. -/
theorem isZero_eq (a : Fp) : a.isZero = (a.val == 0) := by
  have h0 : (zero : Fp).val = 0 := val_zero
  unfold isZero
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨fun h => h ▸ h0, fun h => ext (h.trans h0.symm)⟩

/-- The zero test of `Fp` holds exactly at zero. -/
theorem isZero_iff {a : Fp} : a.isZero = true ↔ a = 0 := by
  rw [isZero_eq, beq_iff_eq]
  exact ⟨fun h => ext (h.trans val_zero.symm), fun h => h ▸ val_zero⟩

/-- Zero passes the zero test. -/
theorem zero_isZero : Fp.zero.isZero = true :=
  (isZero_eq 0).trans (by rw [val_zero]; rfl)

/-- One fails the zero test. -/
theorem one_isZero : Fp.one.isZero = false :=
  (isZero_eq 1).trans (by rw [val_one]; rfl)

/-! ## The base-field operations of `Fp` -/

/-- The extensions read the equality of `Fp` as its boolean equality. -/
@[simp] theorem baseField_beq (a b : Fp) : BaseField.beq a b = a.beq b := rfl

/-- The extensions read the zero test of `Fp` as its own. -/
@[simp] theorem baseField_isZero (a : Fp) : BaseField.isZero a = a.isZero := rfl

/-- The extensions read the inverse of `Fp` as its own. -/
@[simp] theorem baseField_inverse (a : Fp) : BaseField.inverse a = a.inverse := rfl

/-- The zero that the extensions read is the zero of `Fp`. -/
@[simp] theorem baseField_zero : (BaseField.zero : Fp) = 0 := rfl

/-- The one that the extensions read is the one of `Fp`. -/
@[simp] theorem baseField_one : (BaseField.one : Fp) = 1 := rfl

/-- The curves read the natural numbers in `Fp` through its own map. -/
@[simp] theorem baseField_ofNat (n : Nat) : (BaseField.ofNat n : Fp) = Fp.ofNat n := rfl

/-- Hash-to-curve raises `Fp` to a natural power through its own map. -/
@[simp] theorem baseField_powNat (a : Fp) (n : Nat) : BaseField.powNat a n = Fp.powNat a n := rfl

/-- The sign of an `Fp` element is the parity of its value. -/
@[simp] theorem baseField_sgn0 (a : Fp) : BaseField.sgn0 a = (a.val % 2 == 1) := rfl

/-- The square root that the extensions read from `Fp` is its own square root, as an option. -/
theorem baseField_sqrt (a : Fp) : BaseField.sqrt a = (Fp.sqrt a).toOption := rfl

/-- The candidate inverse root that the extensions read from `Fp` is its own candidate. -/
@[simp] theorem baseField_invSqrtCandidate (a : Fp) :
    BaseField.invSqrtCandidate a = Fp.invSqrtCandidate a := rfl

/-- The candidate root is the input times its candidate inverse root. -/
theorem mul_invSqrtCandidate (a : Fp) : a * Fp.invSqrtCandidate a = Fp.sqrtCandidate a := rfl

-- The bound `2^384` of twelve limbs is a numeral that the elaborator compares.
set_option exponentiation.threshold 400 in
/-- The map to `ZMod p` sends a power to the power. -/
theorem toZMod_powNat (a : Fp) (n : Nat) : toZMod (a.powNat n) = toZMod a ^ n := by
  unfold powNat
  split
  · rename_i h
    have hl := Montgomery.toZMod_powLimbs a (Montgomery.Limbs.ofNat n : Montgomery.Limbs.T 12)
    rw [Montgomery.Limbs.val_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans h Fp.params.lt_radix)] at hl
    exact hl
  · exact toZMod_pow a n

/-- The limbs of the exponent write `(p - 3) / 4`. -/
theorem val_invSqrtExponent : Montgomery.Limbs.val invSqrtExponent = (modulus - 3) / 4 := by
  decide

/-- The candidate inverse root is the power by `(p - 3) / 4`. -/
theorem invSqrtCandidate_eq_powNat (a : Fp) :
    Fp.invSqrtCandidate a = powNat a ((modulus - 3) / 4) := by
  apply toZMod_injective
  have hl := Montgomery.toZMod_powLimbs a invSqrtExponent
  rw [val_invSqrtExponent] at hl
  exact hl.trans (toZMod_powNat a _).symm

/-- The candidate root is the power by `(p + 1) / 4`. -/
theorem sqrtCandidate_eq_powNat (a : Fp) :
    Fp.sqrtCandidate a = powNat a ((modulus + 1) / 4) := by
  apply toZMod.injective
  rw [← mul_invSqrtCandidate, toZMod_mul, invSqrtCandidate_eq_powNat, toZMod_powNat,
    toZMod_powNat, ← pow_succ', show (modulus - 3) / 4 + 1 = (modulus + 1) / 4 by decide]

/-! ## Bridge: spec operations = Mathlib operations -/

/-- The inverse is the inverse of `ZMod p`, and both send `0` to `0`. -/
theorem toZMod_inverse (a : Fp) : toZMod a.inverse = (toZMod a)⁻¹ :=
  Montgomery.toZMod_inv a

/-- The inverse of twice the candidate root takes no inversion but that of 2.

With `r` the candidate inverse root of `a`, the inverse of `a r` is `a r r^2`, and zero for `0`. -/
theorem inverse_two_mul_sqrtCandidate (a : Fp) :
    (Fp.ofNat 2 * Fp.sqrtCandidate a).inverse =
      Fp.sqrtCandidate a * (Fp.invSqrtCandidate a * Fp.invSqrtCandidate a) *
        (Fp.ofNat 2).inverse := by
  apply toZMod.injective
  rw [← mul_invSqrtCandidate, invSqrtCandidate_eq_powNat]
  simp only [toZMod_inverse, toZMod_mul, toZMod_powNat, mul_inv]
  rw [mul_comm]
  congr 1
  -- `p - 1 = 4 k + 2` for the exponent `k = (p - 3) / 4`.
  have hk : modulus - 1 = 4 * ((modulus - 3) / 4) + 2 := by decide
  have hk0 : (modulus - 3) / 4 ≠ 0 := by decide
  generalize (modulus - 3) / 4 = k at hk hk0
  generalize toZMod a = x
  by_cases hx : x = 0
  · subst hx
    simp [zero_pow hk0]
  · -- `(x r) (x r r^2) = x^(4 k + 2) = x^(p - 1) = 1`.
    have h1 : x * x ^ k * (x * x ^ k * (x ^ k * x ^ k)) = 1 := by
      rw [← ZMod.pow_card_sub_one_eq_one hx, hk]
      ring
    rw [← mul_inv]
    exact inv_eq_of_mul_eq_one_right h1

/-- The field structure of `ZMod p`, carried to `Fp` by the isomorphism.

Activate it with `open scoped EthLib.Cryptography.Bls.Fp`. -/
scoped instance instField : Field Fp :=
  -- The sum, the product, the power and the division are those of the specification.
  --
  -- The inverse is the one of the Montgomery form, equal to the inverse of the specification.
  --
  -- It is scoped, since its division is the one of this specification.
  Montgomery.field fun (a b : Fp) => by
    change Montgomery.toZMod (a * b.inverse) = _
    rw [Montgomery.toZMod_mul, ← toZMod_apply b.inverse, toZMod_inverse, div_eq_mul_inv]
    rfl

@[simp] theorem zero_def : Fp.zero = (0 : Fp) := rfl

@[simp] theorem one_def : Fp.one = (1 : Fp) := rfl

/-- The spec's `Fp.ofNat` is Mathlib's `Nat.cast`. -/
theorem ofNat_eq_natCast (n : Nat) : Fp.ofNat n = (n : Fp) := rfl

/-- The map to `ZMod p` sends a numeral to the same numeral. -/
@[simp] theorem toZMod_numeral (n : Nat) [n.AtLeastTwo] :
    toZMod (no_index (OfNat.ofNat n : Fp)) = OfNat.ofNat n :=
  map_ofNat toZMod n

/-- The spec's `Fp.powNat` is Mathlib's monoid power. -/
theorem powNat_eq_pow (a : Fp) (n : Nat) : a.powNat n = a ^ n :=
  toZMod_injective ((toZMod_powNat a n).trans (map_pow toZMod a n).symm)

/-- The inverse of the specification is the field inverse, and both send `0` to `0`.

The field instance inverts as the Montgomery form does, so the two agree by definition. -/
theorem inverse_eq_inv (a : Fp) : a.inverse = a⁻¹ := rfl

/-- The spec's division, a product by the inverse, is field division. -/
theorem div_eq_mul_inv' (a b : Fp) : a / b = a * b⁻¹ := by
  show a * b.inverse = a * b⁻¹
  rw [inverse_eq_inv]

/-- Push the map to `ZMod p` through the ring operations and the numerals.

The algebra then runs in `ZMod p`. -/
macro "push_toZMod" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Fp.toZMod_add, Fp.toZMod_mul, Fp.toZMod_sub, Fp.toZMod_neg,
    Fp.toZMod_ofNat, Fp.toZMod_one, Fp.toZMod_zero, Nat.cast_ofNat] $[$loc]?)

-- Smoke tests: the lemmas of the scoped field apply to the operations of the specification.
example (a b : Fp) : a * b = b * a := mul_comm a b
example (a b : Fp) : a - b = a + -b := sub_eq_add_neg a b
-- The lemma is elaborated first, so its instance is known before the unifier meets the inverse.
example (a : Fp) (h : a ≠ 0) : a * a⁻¹ = 1 := (mul_inv_cancel₀ h :)

/-- `Fp` maps into `ZMod p`, injectively and respecting each field operation. -/
def embedding : FieldOps.Embedding Fp (ZMod modulus) where
  toFun := toZMod
  injective := toZMod.injective
  map_add := toZMod_add
  map_sub := toZMod_sub
  map_mul := toZMod_mul
  map_neg := toZMod_neg
  map_zero := toZMod_zero
  map_one := toZMod_one
  map_inverse := toZMod_inverse
  map_square a := toZMod_mul a a
  beq_iff _ _ := beq_iff.trans toZMod_inj.symm
  isZero_iff _ := isZero_iff.trans (by rw [← toZMod_zero, toZMod_inj])

end EthLib.Cryptography.Bls.Fp
