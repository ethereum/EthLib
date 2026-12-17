module

public import EthLib.Cryptography.Proofs.Kzg.Polynomials
public import EthLib.Cryptography.Proofs.Bls.FrZMod
public import EthLib.Cryptography.Proofs.Bls.FrBatchInverse
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Proofs: barycentric evaluation in Mathlib form

The slow path of evaluation in evaluation form is the barycentric formula.

This file restates it with Mathlib operations only.

The fold becomes a finite sum, and the powers and the inverse become Mathlib's.

The width becomes a cast of a natural number.

That form feeds the proof that evaluation is Lagrange interpolation.

It uses the scoped field instance on `Fr` of the BLS proofs.
-/

@[expose] public section

namespace EthLib.Cryptography.Kzg

open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg.Constants
open scoped EthLib.Cryptography.Bls.Fr

/-- The batch inverses of the barycentric denominators are their inverses. -/
theorem getElem!_batchInverse_denominators (domain : Array Fr) (z : Fr) (width k : Nat)
    (hk : k < width) :
    (Fr.batchInverse (Array.ofFn (n := width) fun i => z - domain[i.val]!))[k]! =
      (z - domain[k]!).inverse := by
  rw [Fr.batchInverse_eq_map, getElem!_pos _ k (by simpa using hk)]
  simp

/-- When `z` is not in `domain`, evaluation is the barycentric sum with the batch inverses. -/
theorem evaluatePolynomialInEvaluationFormAux_of_idxOf?_none
    -- The values of a polynomial, the points of its domain, and a point `z`.
    (polynomial domain : Array Fr) (z : Fr)
    -- There are as many values as points.
    (hsize : polynomial.size = domain.size)
    -- The point `z` is not in the domain.
    (h : domain.idxOf? z = none) :
    -- The evaluation at `z` is a sum, times `z^W - 1`, times the inverse of the width `W`.
    evaluatePolynomialInEvaluationFormAux polynomial domain z =
      -- The sum adds each value times its point times the batch inverse of `z - D[i]`.
      barycentricSumInvAux polynomial domain
        (Fr.batchInverse ((polynomial.zip domain).map fun x => z - x.2)) Fr.zero 0
          polynomial.size *
        -- The factor `z^W - 1`, then the inverse of the width `W`.
        (z ^ (Fr.ofNat polynomial.size) - Fr.one) * (Fr.ofNat polynomial.size).inverse := by
  have hz : z ∉ domain := Array.idxOf?_eq_none_iff.mp h
  have hfind : (polynomial.zip domain).find? (·.2 == z) = none := by
    rw [Array.find?_eq_none]
    intro x hx hxz
    exact hz (beq_iff_eq.mp hxz ▸ (Array.of_mem_zip hx).2)
  rw [evaluatePolynomialInEvaluationFormAux]
  simp only [hfind]
  rw [foldl_zip_zip_eq_barycentricSumInvAux _ _ _ hsize (by simp [Fr.batchInverse_eq_map, hsize])]

/-- The batch inverses of the denominators, read from the pairs of values and points. -/
theorem getElem!_batchInverse_zip_denominators (polynomial domain : Array Fr) (z : Fr) (k : Nat)
    (hsize : polynomial.size = domain.size) (hk : k < polynomial.size) :
    (Fr.batchInverse ((polynomial.zip domain).map fun x => z - x.2))[k]! =
      (z - domain[k]!).inverse := by
  rw [Fr.batchInverse_eq_map, getElem!_pos _ k (by simp; omega),
    getElem!_pos domain k (by omega)]
  simp [Array.getElem_zip]

/-- When `z` is not in the domain, evaluation follows the barycentric formula. -/
theorem evaluatePolynomialInEvaluationFormAux_slowPath
    -- The values of a polynomial, the points of its domain, and a point `z`.
    (polynomial domain : Array Fr) (z : Fr)
    -- There are as many values as points.
    (hsize : polynomial.size = domain.size)
    -- The point `z` is not in the domain.
    (h : domain.idxOf? z = none) :
    -- The evaluation at `z` is the sum of `f(D[i]) D[i] / (z - D[i])` for `i` below the width `W`.
    evaluatePolynomialInEvaluationFormAux polynomial domain z =
      barycentricRefSum polynomial domain z polynomial.size *
      -- It is multiplied by `z^W - 1`.
      (z ^ (Fr.ofNat polynomial.size) - Fr.one) *
      -- It is divided by `W`.
      (Fr.ofNat polynomial.size).inverse := by
  -- This is the formula of the evaluation's docstring, and it mirrors the fast path.
  rw [evaluatePolynomialInEvaluationFormAux_of_idxOf?_none _ _ _ hsize h,
    barycentricSumInvAux_eq _ _ _ z _ 0 _
      (fun k _ hk => getElem!_batchInverse_zip_denominators _ domain z k hsize (by omega)),
    barycentricSumAux_zero_eq_refSum]

/-- Off the evaluation domain, evaluating the polynomial at `z` follows the barycentric formula. -/
theorem evaluatePolynomialInEvaluationForm_slowPath
    -- A polynomial in evaluation form and a point `z`.
    (polynomial : Polynomial) (z : Fr)
    -- The polynomial has the full width of a blob.
    (hsize : polynomial.size = FIELD_ELEMENTS_PER_BLOB)
    -- The point `z` is not among the bit-reversed roots of unity.
    (h : (rootsOfUnityBrp FIELD_ELEMENTS_PER_BLOB).idxOf? z = none) :
    -- The evaluation succeeds with the sum of `f(D[i]) D[i] / (z - D[i])` over the roots `D`.
    evaluatePolynomialInEvaluationForm polynomial z =
      .ok (barycentricRefSum polynomial (rootsOfUnityBrp FIELD_ELEMENTS_PER_BLOB)
        z polynomial.size *
      -- It is multiplied by `z^W - 1`, for the width `W`.
      (z ^ (Fr.ofNat polynomial.size) - Fr.one) *
      -- It is divided by `W`.
      (Fr.ofNat polynomial.size).inverse) := by
  rw [evaluatePolynomialInEvaluationForm, ite_eq_right (by simp [hsize])]
  exact congrArg Except.ok
    (evaluatePolynomialInEvaluationFormAux_slowPath polynomial _ z
      (by rw [hsize, size_rootsOfUnityBrp]) h)

/-- The barycentric sum as a `Finset.sum`, with the spec's division. -/
theorem barycentricRefSum_eq_sum_div (p D : Array Fr) (z : Fr) (n : Nat) :
    barycentricRefSum p D z n
      = ∑ i ∈ Finset.range n, p[i]! * D[i]! / (z - D[i]!) := by
  induction n with
  | zero => simp [barycentricRefSum]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    show barycentricRefSum p D z n + _ = _
    rfl

/-- The barycentric sum as a `Finset.sum` over field operations only.

The spec division is unfolded to `* _⁻¹`. -/
theorem barycentricRefSum_eq_sum (p D : Array Fr) (z : Fr) (n : Nat) :
    barycentricRefSum p D z n
      = ∑ i ∈ Finset.range n, p[i]! * D[i]! * (z - D[i]!)⁻¹ := by
  rw [barycentricRefSum_eq_sum_div]
  exact Finset.sum_congr rfl fun i _ => Bls.Fr.div_eq_mul_inv' _ _

/-- The blob width is nonzero in `Fr` (it is `4096`, far below `r`).

So dividing by it in the barycentric formula is meaningful. -/
theorem natCast_field_elements_per_blob_ne_zero :
    ((FIELD_ELEMENTS_PER_BLOB : Nat) : Fr) ≠ 0 := by
  exact Bls.Fr.natCast_ne_zero (by decide) (by decide)

/-- Slow path of `evaluatePolynomialInEvaluationFormAux` in Mathlib operations.

Needs the width to be canonical (`p.size < r`).

Then the spec's detour of the exponent through `Fr` is invisible. -/
theorem evaluatePolynomialInEvaluationFormAux_slowPath_sum
    (p D : Array Fr) (z : Fr) (hw : p.size < Fr.modulus) (hsize : p.size = D.size)
    (h : D.idxOf? z = none) :
    evaluatePolynomialInEvaluationFormAux p D z =
      (∑ i ∈ Finset.range p.size, p[i]! * D[i]! * (z - D[i]!)⁻¹)
        * (z ^ p.size - 1) * ((p.size : Nat) : Fr)⁻¹ := by
  rw [evaluatePolynomialInEvaluationFormAux_slowPath p D z hsize h,
      barycentricRefSum_eq_sum, Bls.Fr.hpow_ofNat_eq_pow z hw,
      Bls.Fr.inverse_eq_inv, Bls.Fr.ofNat_eq_natCast, Bls.Fr.one_def]

/-- Off the evaluation domain, evaluation of a blob polynomial in plain field operations. -/
theorem evaluatePolynomialInEvaluationForm_slowPath_sum
    -- A polynomial in evaluation form and a point `z`.
    (p : Polynomial) (z : Fr)
    -- The polynomial has the full width of a blob, 4096 values.
    (hsize : p.size = FIELD_ELEMENTS_PER_BLOB)
    -- The point `z` is not among the bit-reversed 4096th roots of unity `D`.
    (h : (rootsOfUnityBrp FIELD_ELEMENTS_PER_BLOB).idxOf? z = none) :
    -- The evaluation succeeds with the sum of `p[i] D[i] / (z - D[i])` over the 4096 roots.
    evaluatePolynomialInEvaluationForm p z =
      .ok ((∑ i ∈ Finset.range FIELD_ELEMENTS_PER_BLOB,
          p[i]! * (rootsOfUnityBrp FIELD_ELEMENTS_PER_BLOB)[i]!
            * (z - (rootsOfUnityBrp FIELD_ELEMENTS_PER_BLOB)[i]!)⁻¹)
        -- It is multiplied by `z^4096 - 1`.
        * (z ^ FIELD_ELEMENTS_PER_BLOB - 1)
        -- It is divided by 4096.
        * ((FIELD_ELEMENTS_PER_BLOB : Nat) : Fr)⁻¹) := by
  rw [evaluatePolynomialInEvaluationForm, ite_eq_right (by simp [hsize])]
  have hw : p.size < Fr.modulus := by rw [hsize]; decide
  have := evaluatePolynomialInEvaluationFormAux_slowPath_sum p
    (rootsOfUnityBrp FIELD_ELEMENTS_PER_BLOB) z hw (by rw [hsize, size_rootsOfUnityBrp]) h
  rw [hsize] at this
  exact congrArg Except.ok this

end EthLib.Cryptography.Kzg
