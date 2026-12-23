module

public import EthLib.Cryptography.Proofs.Kzg.RecoveryCoset

/-!
# Proofs: missing cells are roots of the vanishing polynomial

Cells live in bit-reversed order, while FFT positions are in natural order.

This file connects the two orders.

So every FFT position that belongs to a missing cell is a root of the vanishing polynomial.
-/

@[expose] public section

namespace EthLib.Cryptography.Kzg
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg.Constants
open EthLib.Cryptography.Kzg.BitReversal
open scoped EthLib.Cryptography.Bls.Fr

/-- Cell-level bit reversal selects the low seven bits of the natural FFT index. -/
theorem reverseBits_cellOfRoot (j : Nat) :
    reverseBits (reverseBits j FIELD_ELEMENTS_PER_EXT_BLOB / FIELD_ELEMENTS_PER_CELL)
      CELLS_PER_EXT_BLOB = j % CELLS_PER_EXT_BLOB := by
  change reverseBits (reverseBits j (2 ^ 13) / 2 ^ 6) (2 ^ 7) = j % 2 ^ 7
  apply Nat.eq_of_testBit_eq
  intro t
  rw [testBit_reverseBits, Nat.testBit_mod_two_pow]
  by_cases ht : t < 7
  · rw [ite_eq_left ht, Nat.testBit_div_two_pow, testBit_reverseBits,
      ite_eq_left (by omega)]
    simp only [decide_eq_true ht, Bool.true_and]
    congr 1
    omega
  · rw [ite_eq_right ht]
    simp [ht]

/-- The extended-domain generator maps to the cell-domain generator by a 64th power. -/
theorem domainRoot_extended_pow_cell :
    domainRoot FIELD_ELEMENTS_PER_EXT_BLOB ^ FIELD_ELEMENTS_PER_CELL =
      domainRoot CELLS_PER_EXT_BLOB := by
  unfold domainRoot
  rw [Bls.Fr.hpow_eq_pow, Bls.Fr.hpow_eq_pow]
  have h1 : (Fr.ofNat ((BLS_MODULUS - 1) / FIELD_ELEMENTS_PER_EXT_BLOB)).val =
      (BLS_MODULUS - 1) / FIELD_ELEMENTS_PER_EXT_BLOB :=
    Bls.Fr.val_ofNat_of_lt (by decide)
  have h2 : (Fr.ofNat ((BLS_MODULUS - 1) / CELLS_PER_EXT_BLOB)).val =
      (BLS_MODULUS - 1) / CELLS_PER_EXT_BLOB :=
    Bls.Fr.val_ofNat_of_lt (by decide)
  rw [h1, h2]
  have hpow (x : Fr) (a b : Nat) : (x ^ a) ^ b = x ^ (a * b) := (pow_mul x a b).symm
  rw [hpow]
  congr 1

/-- Natural FFT roots have the cell powers expected by the vanishing-polynomial constructor. -/
theorem extendedRoot_cellPower (j : Nat) :
    Fr.powNat (domainRoot FIELD_ELEMENTS_PER_EXT_BLOB ^ j) FIELD_ELEMENTS_PER_CELL =
      (computeRootsOfUnity CELLS_PER_EXT_BLOB)[reverseBits
        (reverseBits j FIELD_ELEMENTS_PER_EXT_BLOB / FIELD_ELEMENTS_PER_CELL)
        CELLS_PER_EXT_BLOB]! := by
  rw [reverseBits_cellOfRoot]
  have hj : j % CELLS_PER_EXT_BLOB < (computeRootsOfUnity CELLS_PER_EXT_BLOB).size := by
    rw [size_computeRootsOfUnity]
    exact Nat.mod_lt _ (by decide)
  rw [getElem!_pos (computeRootsOfUnity CELLS_PER_EXT_BLOB) _ hj,
    getElem_computeRootsOfUnity, Bls.Fr.powNat_eq_pow]
  have hp (x : Fr) (a b : Nat) : (x ^ a) ^ b = (x ^ b) ^ a := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [hp, domainRoot_extended_pow_cell]
  have hω : domainRoot CELLS_PER_EXT_BLOB ^ CELLS_PER_EXT_BLOB = (1 : Fr) :=
    (isPrimitiveRoot_domainRoot
      (Nat.dvd_of_mod_eq_zero (by decide) : CELLS_PER_EXT_BLOB ∣ BLS_MODULUS - 1)).pow_eq_one
  have hadd (x : Fr) (a b : Nat) : x ^ (a + b) = x ^ a * x ^ b := pow_add x a b
  have hmul (x : Fr) (a b : Nat) : x ^ (a * b) = (x ^ a) ^ b := pow_mul x a b
  conv_lhs => rw [← Nat.mod_add_div j CELLS_PER_EXT_BLOB]
  rw [hadd, hmul, hω]
  have hone (n : Nat) : (1 : Fr) ^ n = 1 := one_pow n
  rw [hone]
  exact mul_one _

/-- An erased cell's natural-order FFT positions are zeros of the constructed vanishing polynomial. -/
theorem constructVanishingPolynomial_missing_root
    {missing : Array CellIndex} {z : PolynomialCoeff}
    (hz : constructVanishingPolynomial missing = .ok z) (j : Nat)
    (hm : reverseBits j FIELD_ELEMENTS_PER_EXT_BLOB / FIELD_ELEMENTS_PER_CELL ∈ missing.toList) :
    evalPolyAt z (domainRoot FIELD_ELEMENTS_PER_EXT_BLOB ^ j) = Fr.zero :=
  constructVanishingPolynomial_eval_eq_zero hz hm (extendedRoot_cellPower j)

/-- A monic linear factor evaluates to the point minus its root. -/
private theorem evalPolyAt_linear (root x : Fr) :
    evalPolyAt #[-root, Fr.one] x = x - root := by
  show Fr.zero + (-root * Fr.powNat x 0) + Fr.one * Fr.powNat x 1 = x - root
  rw [Fr.powNat_zero, Fr.powNat_succ, Fr.powNat_zero, Fr.mul_one, Fr.mul_one,
    Fr.zero_add, Fr.one_mul]
  rw [add_comm, sub_eq_add_neg]

/-- The constant polynomial one evaluates to one everywhere. -/
private theorem evalPolyAt_one (x : Fr) : evalPolyAt #[Fr.one] x = Fr.one := by
  show Fr.zero + Fr.one * Fr.powNat x 0 = Fr.one
  rw [Fr.powNat_zero, Fr.mul_one, Fr.zero_add]

/-- Multiplying linear factors left-to-right evaluates to the starting value times their product. -/
private theorem evalPolyAt_foldlM_linear (roots : List Fr) (init poly : PolynomialCoeff) (x : Fr)
    (folded : roots.foldlM (fun acc r => multiplyPolynomialcoeff acc #[-r, Fr.one]) init =
      .ok poly) :
    evalPolyAt poly x = evalPolyAt init x * (roots.map fun r => x - r).foldr (· * ·) Fr.one := by
  induction roots generalizing init with
  | nil =>
    cases folded
    exact (Fr.mul_one _).symm
  | cons root rest ih =>
    cases step : multiplyPolynomialcoeff init #[-root, Fr.one] with
    | error _ =>
      simp only [List.foldlM_cons, step, Bind.bind, Except.bind] at folded
      cases folded
    | ok next =>
      have tail : rest.foldlM (fun acc r => multiplyPolynomialcoeff acc #[-r, Fr.one]) next =
          .ok poly := by
        simpa only [List.foldlM_cons, step, Bind.bind, Except.bind] using folded
      rw [ih next tail, evalPolyAt_mulPoly x step, evalPolyAt_linear, List.map_cons,
        List.foldr_cons, Fr.mul_assoc]

/-- The vanishing polynomial over a root array evaluates to the product of its linear factors. -/
private theorem evalPolyAt_vanishing (roots : Array Fr) (poly : PolynomialCoeff) (x : Fr)
    (built : vanishingPolynomialcoeff roots = .ok poly) :
    evalPolyAt poly x = (roots.toList.map fun r => x - r).foldr (· * ·) Fr.one := by
  rw [vanishingPolynomialcoeff, ← Array.foldlM_toList] at built
  rw [evalPolyAt_foldlM_linear _ _ _ _ built, evalPolyAt_one, Fr.one_mul]

/-- Scaling both evaluation point and every root multiplies the linear-factor product by a power. -/
private theorem foldr_sub_scale (roots : List Fr) (scale x : Fr) :
    ((roots.map (scale * ·)).map fun r => scale * x - r).foldr (· * ·) Fr.one =
      scale ^ roots.length * (roots.map fun r => x - r).foldr (· * ·) Fr.one := by
  induction roots with
  | nil =>
    simp
  | cons root rest ih =>
    simp only [List.map_cons, List.foldr_cons, List.length_cons, ih]
    have factor : scale * x - scale * root = scale * (x - root) := (mul_sub scale x root).symm
    change (scale * x - scale * root) *
        (scale ^ rest.length * (rest.map fun r => x - r).foldr (· * ·) Fr.one) =
      scale ^ (rest.length + 1) * ((x - root) * (rest.map fun r => x - r).foldr (· * ·) Fr.one)
    rw [factor, pow_succ']
    ac_rfl

/-- Permuting the factors of a field product leaves the product unchanged. -/
private theorem foldr_mul_perm {left right : List Fr} (perm : left.Perm right) :
    left.foldr (· * ·) Fr.one = right.foldr (· * ·) Fr.one := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldr_cons, ih]
  | swap a b _ =>
    simp only [List.foldr_cons]
    rw [← Fr.mul_assoc, Fr.mul_comm b a, Fr.mul_assoc]
  | trans _ _ one two => exact one.trans two

/-- Scaling the cell roots of a recovery vanishing polynomial scales its evaluation at `b * x`. -/
theorem evalPolyAt_constructVanishingPolynomial_scale
    -- The source and scaled missing-cell masks.
    {source target : Array CellIndex}
    -- Their constructed vanishing polynomials.
    {p q : PolynomialCoeff}
    -- The point scaling factor.
    (b : Fr)
    -- The source mask builds the vanishing polynomial `p`.
    (hp : constructVanishingPolynomial source = .ok p)
    -- The target mask builds the vanishing polynomial `q`.
    (hq : constructVanishingPolynomial target = .ok q)
    -- The target cell roots are a permutation of the source cell roots scaled by `b ^ 64`.
    (hroots : List.Perm
      (target.toList.map fun j =>
        (computeRootsOfUnity CELLS_PER_EXT_BLOB)[reverseBits j CELLS_PER_EXT_BLOB]!)
      (source.toList.map fun j =>
        b ^ FIELD_ELEMENTS_PER_CELL *
          (computeRootsOfUnity CELLS_PER_EXT_BLOB)[reverseBits j CELLS_PER_EXT_BLOB]!))
    -- Any evaluation point in the scalar field.
    (x : Fr) :
    -- Evaluating `q` at `b * x` scales `evalPolyAt p x` by `(b ^ 64) ^ source.size`.
    evalPolyAt q (b * x) =
      (b ^ FIELD_ELEMENTS_PER_CELL) ^ source.size * evalPolyAt p x := by
  obtain ⟨p', hp', heq⟩ := evalPolyAt_constructVanishingPolynomial hp x
  obtain ⟨q', hq', heq'⟩ := evalPolyAt_constructVanishingPolynomial hq (b * x)
  rw [heq', heq, Bls.Fr.powNat_eq_pow, Bls.Fr.powNat_eq_pow, mul_pow,
    evalPolyAt_vanishing _ _ _ hq', evalPolyAt_vanishing _ _ _ hp']
  simp only [Array.toList_map]
  rw [foldr_mul_perm (hroots.map _)]
  simpa only [List.map_map, Function.comp_def, List.length_map, Array.length_toList] using
    foldr_sub_scale
      (source.toList.map fun j =>
        (computeRootsOfUnity CELLS_PER_EXT_BLOB)[reverseBits j CELLS_PER_EXT_BLOB]!)
      (b ^ FIELD_ELEMENTS_PER_CELL) (x ^ FIELD_ELEMENTS_PER_CELL)

/-- Reducing an exponent modulo a period preserves powers of any root with that period. -/
private theorem pow_mod_eq {w : Fr} {n : Nat} (period : w ^ n = 1) (i : Nat) :
    w ^ (i % n) = w ^ i := by
  conv_rhs => rw [← Nat.mod_add_div i n]
  rw [pow_add, pow_mul, period, one_pow, mul_one]

/-- The extended-domain generator has order dividing `FIELD_ELEMENTS_PER_EXT_BLOB`. -/
private theorem domainRoot_extended_pow :
    domainRoot FIELD_ELEMENTS_PER_EXT_BLOB ^ FIELD_ELEMENTS_PER_EXT_BLOB = (1 : Fr) :=
  (isPrimitiveRoot_domainRoot
    (Nat.dvd_of_mod_eq_zero (by decide) :
      FIELD_ELEMENTS_PER_EXT_BLOB ∣ BLS_MODULUS - 1)).pow_eq_one

/-- The cell-domain generator has order dividing `CELLS_PER_EXT_BLOB`. -/
private theorem domainRoot_cells_pow :
    domainRoot CELLS_PER_EXT_BLOB ^ CELLS_PER_EXT_BLOB = (1 : Fr) :=
  (isPrimitiveRoot_domainRoot
    (Nat.dvd_of_mod_eq_zero (by decide) : CELLS_PER_EXT_BLOB ∣ BLS_MODULUS - 1)).pow_eq_one

/-- Indexing `computeRootsOfUnity` in range returns the corresponding power of `domainRoot`. -/
private theorem getElem!_computeRootsOfUnity {n i : Nat} (hi : i < n) :
    (computeRootsOfUnity n)[i]! = domainRoot n ^ i := by
  rw [getElem!_pos _ _ (by rw [size_computeRootsOfUnity]; exact hi), getElem_computeRootsOfUnity]

/-- Rotating a cell index in root-exponent order scales its cell root by the shift power. -/
private theorem cellRoot_rotate (j shift : Nat) :
    (computeRootsOfUnity CELLS_PER_EXT_BLOB)[reverseBits
      (reverseBits ((reverseBits j CELLS_PER_EXT_BLOB + shift) % CELLS_PER_EXT_BLOB)
        CELLS_PER_EXT_BLOB) CELLS_PER_EXT_BLOB]! =
      (domainRoot FIELD_ELEMENTS_PER_EXT_BLOB ^ shift) ^ FIELD_ELEMENTS_PER_CELL *
        (computeRootsOfUnity CELLS_PER_EXT_BLOB)[reverseBits j CELLS_PER_EXT_BLOB]! := by
  have hmod : (reverseBits j CELLS_PER_EXT_BLOB + shift) % CELLS_PER_EXT_BLOB <
      CELLS_PER_EXT_BLOB := Nat.mod_lt _ (by decide)
  have hrev : reverseBits j CELLS_PER_EXT_BLOB < CELLS_PER_EXT_BLOB :=
    reverseBits_lt_two_pow j 7
  have htwice : reverseBits
      (reverseBits ((reverseBits j CELLS_PER_EXT_BLOB + shift) % CELLS_PER_EXT_BLOB)
        CELLS_PER_EXT_BLOB) CELLS_PER_EXT_BLOB =
      (reverseBits j CELLS_PER_EXT_BLOB + shift) % CELLS_PER_EXT_BLOB :=
    reverseBits_reverseBits (k := 7) hmod
  rw [htwice, getElem!_computeRootsOfUnity hmod, getElem!_computeRootsOfUnity hrev,
    pow_mod_eq domainRoot_cells_pow, Nat.add_comm, pow_add, ← pow_mul, Nat.mul_comm shift,
    pow_mul, domainRoot_extended_pow_cell]

/-- A recovery vanishing polynomial on any coset depends only on the index modulo 128. -/
private theorem evalPolyAt_constructVanishingPolynomial_mod_cells {mask : Array CellIndex}
    {p : PolynomialCoeff} (hp : constructVanishingPolynomial mask = .ok p)
    (coset : Fr) {i : Nat} (hi : i < FIELD_ELEMENTS_PER_EXT_BLOB) :
    evalPolyAt p (coset * (computeRootsOfUnity FIELD_ELEMENTS_PER_EXT_BLOB)[i]!) =
      evalPolyAt p (coset *
        (computeRootsOfUnity FIELD_ELEMENTS_PER_EXT_BLOB)[i % CELLS_PER_EXT_BLOB]!) := by
  have hm : i % CELLS_PER_EXT_BLOB < FIELD_ELEMENTS_PER_EXT_BLOB :=
    lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
  rw [getElem!_computeRootsOfUnity hi, getElem!_computeRootsOfUnity hm]
  obtain ⟨r, hr, he⟩ := evalPolyAt_constructVanishingPolynomial hp
    (coset * domainRoot FIELD_ELEMENTS_PER_EXT_BLOB ^ i)
  obtain ⟨s, hs, hf⟩ := evalPolyAt_constructVanishingPolynomial hp
    (coset * domainRoot FIELD_ELEMENTS_PER_EXT_BLOB ^ (i % CELLS_PER_EXT_BLOB))
  have hrs := Except.ok.inj (hr.symm.trans hs)
  subst s
  rw [he, hf, Bls.Fr.powNat_eq_pow, Bls.Fr.powNat_eq_pow, mul_pow, mul_pow,
    ← pow_mul, ← pow_mul, Nat.mul_comm i, Nat.mul_comm (i % CELLS_PER_EXT_BLOB),
    pow_mul, pow_mul, domainRoot_extended_pow_cell, pow_mod_eq domainRoot_cells_pow]

/-- Rotating a missing-cell mask cyclically in root-exponent order scales the divisor table.

So a precomputed EIP-7594 recovery divisor reuses across cyclic rotations on any FFT coset. -/
theorem evalPolyAt_constructVanishingPolynomial_rotate
    -- The source and rotated missing-cell masks.
    {source target : Array CellIndex}
    -- Their constructed vanishing polynomials.
    {p q : PolynomialCoeff}
    -- The cyclic rotation shift in root-exponent order and the FFT coset factor.
    (shift : Nat) (coset : Fr)
    -- The source mask builds the vanishing polynomial `p`.
    (hp : constructVanishingPolynomial source = .ok p)
    -- The target mask builds the vanishing polynomial `q`.
    (hq : constructVanishingPolynomial target = .ok q)
    -- The target mask is a permutation of the source mask rotated by `shift`.
    (hmasks : List.Perm target.toList (source.toList.map fun j =>
      reverseBits ((reverseBits j CELLS_PER_EXT_BLOB + shift) % CELLS_PER_EXT_BLOB)
        CELLS_PER_EXT_BLOB))
    -- Any FFT position in the extended blob domain.
    {i : Nat} (hi : i < FIELD_ELEMENTS_PER_EXT_BLOB) :
    -- Evaluating `q` at the shifted position equals a root-of-unity power times `p` at `i % 128`.
    evalPolyAt q (coset *
      (computeRootsOfUnity FIELD_ELEMENTS_PER_EXT_BLOB)[(i + shift) %
        FIELD_ELEMENTS_PER_EXT_BLOB]!) =
      ((computeRootsOfUnity CELLS_PER_EXT_BLOB)[shift % CELLS_PER_EXT_BLOB]!) ^ source.size *
        evalPolyAt p (coset *
          (computeRootsOfUnity FIELD_ELEMENTS_PER_EXT_BLOB)[i % CELLS_PER_EXT_BLOB]!) := by
  rw [← evalPolyAt_constructVanishingPolynomial_mod_cells hp coset hi]
  have hmodExt : (i + shift) % FIELD_ELEMENTS_PER_EXT_BLOB < FIELD_ELEMENTS_PER_EXT_BLOB :=
    Nat.mod_lt _ (by decide)
  have hmodCells : shift % CELLS_PER_EXT_BLOB < CELLS_PER_EXT_BLOB :=
    Nat.mod_lt _ (by decide)
  have hroots := hmasks.map fun j =>
    (computeRootsOfUnity CELLS_PER_EXT_BLOB)[reverseBits j CELLS_PER_EXT_BLOB]!
  simp only [List.map_map, Function.comp_def, cellRoot_rotate] at hroots
  rw [getElem!_computeRootsOfUnity hmodExt, pow_mod_eq domainRoot_extended_pow,
    Nat.add_comm i shift, pow_add, getElem!_computeRootsOfUnity hmodCells,
    pow_mod_eq domainRoot_cells_pow, getElem!_computeRootsOfUnity hi]
  have hpoint : coset * (domainRoot FIELD_ELEMENTS_PER_EXT_BLOB ^ shift *
      domainRoot FIELD_ELEMENTS_PER_EXT_BLOB ^ i) =
      domainRoot FIELD_ELEMENTS_PER_EXT_BLOB ^ shift *
        (coset * domainRoot FIELD_ELEMENTS_PER_EXT_BLOB ^ i) := by ac_rfl
  rw [hpoint]
  have hscale := evalPolyAt_constructVanishingPolynomial_scale
    (domainRoot FIELD_ELEMENTS_PER_EXT_BLOB ^ shift) hp hq hroots
    (coset * domainRoot FIELD_ELEMENTS_PER_EXT_BLOB ^ i)
  have hshift : (domainRoot FIELD_ELEMENTS_PER_EXT_BLOB ^ shift) ^ FIELD_ELEMENTS_PER_CELL =
      domainRoot CELLS_PER_EXT_BLOB ^ shift := by
    rw [← pow_mul, Nat.mul_comm shift, pow_mul, domainRoot_extended_pow_cell]
  simpa only [hshift] using hscale

end EthLib.Cryptography.Kzg
