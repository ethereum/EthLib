module

public import EthLib.Cryptography.Proofs.Hash.Keccak.Permutation
public import EthLib.Cryptography.Proofs.Hash.Keccak.Steps
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Proofs: the linear part of a round is linear over GF(2)

λ is linear, each output bit reads eleven input bits, and weights move back by its transpose.

χ and ι are also stated bit by bit.

The source of λ is [the Keccak reference][ref], version 3.0, §2.4.1.

[ref]: https://keccak.team/files/Keccak-reference-3.0.pdf
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Keccak

open Finset

/-! ## λ is linear -/

/-- θ commutes with the XOR of states. -/
theorem theta_xor (A B : State) : theta (A ^^^ B) = theta A ^^^ theta B := by
  ext i
  simp only [State.get_xor, get_theta, State.column_xor, rotl_xor _ _ 1 (by decide)]
  ac_rfl

/-- ρ commutes with the XOR of states. -/
theorem rho_xor (A B : State) : rho (A ^^^ B) = rho A ^^^ rho B := by
  ext i
  simp only [State.get_xor, get_rho, rotl_xor _ _ _ (RHO_le _ _)]

/-- π commutes with the XOR of states. -/
theorem pi_xor (A B : State) : pi (A ^^^ B) = pi A ^^^ pi B := by
  ext i
  simp only [State.get_xor, get_pi]

/-- λ commutes with the XOR of states: it is linear over GF(2). -/
theorem lambda_xor (A B : State) : lambda (A ^^^ B) = lambda A ^^^ lambda B := by
  rw [lambda, theta_xor, rho_xor, pi_xor, lambda, lambda]

/-- λ maps the zero state to the zero state. -/
@[simp] theorem lambda_zero : lambda State.zero = State.zero := by
  -- The zero state is the XOR of two zero states, and λ commutes with that XOR.
  simpa using lambda_xor State.zero State.zero

/-! ## The bits that λ reads -/

/-- The input bits that output bit `j` of λ reads: the eleven bits that θ adds up. -/
def lambdaSupport (j : Fin 1600) : Finset (Fin 1600) :=
  -- The lane that π moves to lane `j / 64`, and its rotation offset in ρ.
  let s := piSource ⟨j.val / 64, by omega⟩
  let x : Fin 5 := ⟨s.val % 5, by omega⟩
  let y : Fin 5 := ⟨s.val / 5, by omega⟩
  -- ρ reads bit `(j mod 64 - r) mod 64` of the lane, for the offset `r` of the lane.
  let z : Fin 64 := ⟨(j.val % 64 + 64 - (RHO[s.val]'(by simp only [LANES]; omega)).toNat) % 64,
    by omega⟩
  -- θ: the bit itself, column `x - 1` at bit `z`, and column `x + 1` at bit `z - 1`.
  insert (bitIndex x y z)
    ((univ.image fun v => bitIndex (x - 1) v z) ∪
      univ.image fun v => bitIndex (x + 1) v ⟨(z.val + 63) % 64, by omega⟩)

/-- In characteristic 2, the XOR of two bits is their sum. -/
private theorem toNat_xor_cast {R : Type*} [Semiring R] [CharP R 2] (a b : Bool) :
    ((a ^^ b).toNat : R) = a.toNat + b.toNat := by
  have h2 : (2 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 2
  cases a <;> cases b <;> simp [one_add_one_eq_two, h2]

/-- Two bit indices are equal only for the same coordinates. -/
private theorem bitIndex_inj {x x' y y' : Fin 5} {z z' : Fin 64}
    (h : bitIndex x y z = bitIndex x' y' z') : x = x' ∧ y = y' ∧ z = z' := by
  simpa [Prod.ext_iff] using
    bitIndex_injective (a₁ := (x, y, z)) (a₂ := (x', y', z')) h

/-- The columns `x - 1`, `x` and `x + 1` are three distinct columns. -/
private theorem fin5_ne (x : Fin 5) : x - 1 ≠ x ∧ x + 1 ≠ x ∧ x - 1 ≠ x + 1 := by
  revert x
  decide

/-- A sum over the eleven bits that θ adds splits into the bit and its two columns. -/
private theorem sum_thetaBits {M : Type*} [AddCommMonoid M] (f : Fin 1600 → M) (x y : Fin 5)
    (z : Fin 64) :
    ∑ i ∈ insert (bitIndex x y z) ((univ.image fun v => bitIndex (x - 1) v z) ∪
        univ.image fun v => bitIndex (x + 1) v ⟨(z.val + 63) % 64, by omega⟩), f i =
      f (bitIndex x y z) + ((∑ v, f (bitIndex (x - 1) v z)) +
        ∑ v, f (bitIndex (x + 1) v ⟨(z.val + 63) % 64, by omega⟩)) := by
  obtain ⟨h1, h2, h3⟩ := fin5_ne x
  -- The bit itself lies in column `x`, outside the two other columns.
  have hnot : bitIndex x y z ∉ (univ.image fun v => bitIndex (x - 1) v z) ∪
      univ.image fun v => bitIndex (x + 1) v ⟨(z.val + 63) % 64, by omega⟩ := by
    simp only [mem_union, mem_image, mem_univ, true_and]
    rintro (⟨v, h⟩ | ⟨v, h⟩)
    · exact h1 (bitIndex_inj h).1
    · exact h2 (bitIndex_inj h).1
  -- The columns `x - 1` and `x + 1` share no bit.
  have hdisj : Disjoint (univ.image fun v => bitIndex (x - 1) v z)
      (univ.image fun v => bitIndex (x + 1) v ⟨(z.val + 63) % 64, by omega⟩) := by
    rw [disjoint_left]
    simp only [mem_image, mem_univ, true_and]
    rintro _ ⟨v, rfl⟩ ⟨w, h⟩
    exact h3 (bitIndex_inj h).1.symm
  -- Within a column, distinct rows give distinct bits.
  rw [sum_insert hnot, sum_union hdisj, sum_image fun v _ w _ h => (bitIndex_inj h).2.1,
    sum_image fun v _ w _ h => (bitIndex_inj h).2.1]

/-- Over characteristic 2, bit `z` of lane `s` of θ is the sum of the eleven bits θ adds. -/
private theorem toNat_getLsbD_theta {R : Type*} [Semiring R] [CharP R 2] (A : State)
    (s : Fin 25) (z : Fin 64) :
    ((((theta A).get s).toBitVec.getLsbD z.val).toNat : R) =
      (A.bit (bitIndex ⟨s.val % 5, by omega⟩ ⟨s.val / 5, by omega⟩ z)).toNat +
        ((∑ v, ((A.bit (bitIndex (⟨s.val % 5, by omega⟩ - 1) v z)).toNat : R)) +
          ∑ v, ((A.bit (bitIndex (⟨s.val % 5, by omega⟩ + 1) v
            ⟨(z.val + 63) % 64, by omega⟩)).toNat : R)) := by
  -- The rotation by one reads bit `z - 1` of the parity of column `x + 1`.
  have hz : (z.val + 64 - (1 : UInt64).toNat % 64) % 64 = (z.val + 63) % 64 := by simp
  rw [get_theta, A.get_eq_lane s]
  simp only [UInt64.toBitVec_xor, BitVec.getLsbD_xor, getLsbD_rotl _ 1 (by decide) _ z.isLt, hz,
    State.column, State.bit_bitIndex, toNat_xor_cast, Fin.sum_univ_five]

/-- Each output bit of λ reads eleven input bits. -/
theorem card_lambdaSupport (j : Fin 1600) : (lambdaSupport j).card = 11 := by
  rw [card_eq_sum_ones, lambdaSupport, sum_thetaBits]
  simp

/-- Over a ring of characteristic 2, an output bit of λ is the sum of the bits it reads. -/
theorem toNat_bit_lambda {R : Type*} [Semiring R] [CharP R 2] (A : State) (j : Fin 1600) :
    (((lambda A).bit j).toNat : R) = ∑ i ∈ lambdaSupport j, ((A.bit i).toNat : R) := by
  simp only [lambdaSupport]
  -- Output bit `j` is bit `j mod 64 - r` of the lane of θ that π moves to lane `j / 64`.
  rw [sum_thetaBits, State.bit, get_lambda,
    getLsbD_rotl _ _ (RHO_le _ _) _ (Nat.mod_lt _ (by omega)), Nat.mod_eq_of_lt (RHO_lt _ _)]
  exact toNat_getLsbD_theta A _ ⟨_, Nat.mod_lt _ (by omega)⟩

/-- **Over characteristic 2, a weighted sum of the output bits of λ is one of its input bits.**

Input bit `i` carries the sum of the weights of the output bits that read it. -/
theorem sum_mul_bit_lambda {R : Type*} [Semiring R] [CharP R 2] (w : Fin 1600 → R)
    (A : State) :
    ∑ j, w j * ((lambda A).bit j).toNat =
      ∑ i, (∑ j ∈ univ.filter (fun j => i ∈ lambdaSupport j), w j) * ((A.bit i).toNat : R) := by
  simp only [toNat_bit_lambda, mul_sum, sum_mul]
  -- Swap the two sums: output bit `j` reads bit `i` exactly when `i` is in its support.
  exact sum_comm' fun j i => by simp

/-! ## χ and ι by bits -/

/-- χ on bit `(x, y, z)`: `A'[x, y, z] = A[x, y, z] ^ ((A[x + 1, y, z] ^ 1) & A[x + 2, y, z])`.

The source is FIPS 202 §3.2.4. -/
theorem bit_chi (A : State) (x y : Fin 5) (z : Fin 64) :
    (chi A).bit (bitIndex x y z) =
      (A.bit (bitIndex x y z) ^^
        (!A.bit (bitIndex (x + 1) y z) && A.bit (bitIndex (x + 2) y z))) := by
  -- Lane `x + 5y` sits at column `x` and row `y`.
  have hx : (⟨(laneIndex x y).val % 5, by omega⟩ : Fin 5) = x :=
    Fin.ext (by simp only [laneIndex_val]; omega)
  have hy : (⟨(laneIndex x y).val / 5, by omega⟩ : Fin 5) = y :=
    Fin.ext (by simp only [laneIndex_val]; omega)
  simp only [State.bit_bitIndex, State.lane_eq_get, get_chi, hx, hy, UInt64.toBitVec_xor,
    UInt64.toBitVec_and, UInt64.toBitVec_not, BitVec.getLsbD_xor, BitVec.getLsbD_and,
    BitVec.getLsbD_not, z.isLt, decide_true, Bool.true_and]

/-- ι with the constant `rc` XORs its bits into bits 0 to 63 and leaves the others. -/
theorem bit_iotaWith (rc : UInt64) (A : State) (j : Fin 1600) :
    (iotaWith rc A).bit j = (A.bit j ^^ (decide (j.val < 64) && rc.toBitVec.getLsbD j.val)) := by
  simp only [State.bit, get_iotaWith]
  -- Bit `j` lies in lane 0 exactly when `j < 64`.
  split_ifs with h0
  · have h : j.val < 64 := by omega
    simp [h, Nat.mod_eq_of_lt h]
  · have h : ¬ j.val < 64 := by omega
    simp [h]

end EthLib.Cryptography.Hash.Keccak
