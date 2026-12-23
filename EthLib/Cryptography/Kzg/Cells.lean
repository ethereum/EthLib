module

public import EthLib.Cryptography.Bls
public import EthLib.Cryptography.Kzg.Constants
public import EthLib.Cryptography.Kzg.BitReversal
public import EthLib.Cryptography.Kzg.Polynomials
public import EthLib.Cryptography.Kzg.Fft
public import EthLib.Cryptography.Kzg.Core
public import EthLib.Cryptography.Kzg.TrustedSetup
public import EthLib.Cryptography.Kzg.Errors
public import EthLib.Base.ByteOrder
public import EthLib.Base.List

/-!
# `Cells`

Cell proofs over a blob extended by a Reed-Solomon code.

EIP-7594 adds these operations at the Fusaka fork.

The values of the extended polynomial split into 128 cosets of 64 values each.

Each cell carries its own KZG multi-evaluation proof.

So a verifier can sample any set of cells without downloading the whole blob.

[EIP-7594, Networking][eip-7594] adds cell proofs: a commitment opens to a cell at its index.

[eip-7594]: https://eips.ethereum.org/EIPS/eip-7594#networking
-/

@[expose] public section

namespace EthLib.Cryptography.Kzg

open EthLib.Cryptography.Kzg.Constants
open EthLib.Cryptography.Kzg.BitReversal
open EthLib.Cryptography.Bls (G1 G2 Fr)

/-! ## Type aliases -/

/-- A cell: 64 field elements of 32 bytes each. -/
abbrev Cell             := Vector UInt8 BYTES_PER_CELL
abbrev CellIndex        := Nat
abbrev CommitmentIndex  := Nat
abbrev Coset            := Array Fr
abbrev CosetEvals       := Array Fr

/-- Convert an untrusted `Cell` into a trusted `CosetEvals`. -/
def cellToCosetEvals (cell : Cell) : Except KzgError CosetEvals :=
  -- Value `i` is bytes `32 i` to `32 i + 31` of the cell, read as an element of `Fr`, for `i < 64`.
  bytesToBlsFields (k := FIELD_ELEMENTS_PER_CELL) cell

/-- Convert a trusted `CosetEvals` back into an untrusted `Cell`.

Every caller passes 64 values; a value past the end of a shorter array encodes as zero. -/
def cosetEvalsToCell (cosetEvals : CosetEvals) : Cell :=
  -- The cell is the 32-byte big-endian encodings of the 64 values, in order.
  (Vector.ofFn (n := FIELD_ELEMENTS_PER_CELL) fun i =>
    blsFieldToBytes (if h : i.val < cosetEvals.size then cosetEvals[i.val] else Fr.zero)).flatten

/-! ## Cell cosets -/

/-- Value `j` of cell `ci` lies inside the extended blob. -/
theorem cell_slot_lt {ci j : Nat} (hci : ci < CELLS_PER_EXT_BLOB)
    (hj : j < FIELD_ELEMENTS_PER_CELL) :
    ci * FIELD_ELEMENTS_PER_CELL + j < FIELD_ELEMENTS_PER_EXT_BLOB := by
  have h1 : CELLS_PER_EXT_BLOB = 128 := rfl
  have h2 : FIELD_ELEMENTS_PER_EXT_BLOB = 8192 := rfl
  have h3 : FIELD_ELEMENTS_PER_CELL = 64 := rfl
  rw [h1] at hci
  rw [h3] at hj ⊢
  rw [h2]
  omega


/-- The coset of a cell.

Let `G = {1, g, g^2, ...}` be the subgroup of order 64 of the 8192-th roots of unity.

The coset is `h * G = {h, hg, hg^2, ...}` for a shift `h`.

It is block `i` of 64 points of the bit-reversed domain, for the cell index `i`. -/
def cosetForCell (cellIndex : CellIndex) : Except KzgError Coset := do
  -- The cell index must be below 128.
  if hci : cellIndex ≥ CELLS_PER_EXT_BLOB then
    throw (.cellIndexOutOfBounds cellIndex)
  else
    -- The domain is the 8192-th roots of unity in bit-reversed order.
    let domain := rootsOfUnityBrp FIELD_ELEMENTS_PER_EXT_BLOB
    -- The coset of cell `i` is points `64 i` to `64 i + 63` of that domain.
    return Array.ofFn (n := FIELD_ELEMENTS_PER_CELL) fun i =>
      domain[FIELD_ELEMENTS_PER_CELL * cellIndex + i.val]'(by
        rw [size_rootsOfUnityBrp, Nat.mul_comm]
        exact cell_slot_lt (Nat.lt_of_not_le hci) i.isLt)

/-- Interpolate one cell: the polynomial `I` of degree below 64 with the values on the coset.

The coset has the shift `h`, and the values are in bit-reversed order.

It returns the same polynomial as Lagrange interpolation. -/
def interpolateCosetEvals (h : Fr) (evals : CosetEvals) : Except KzgError PolynomialCoeff := do
  -- There must be as many values as points, the 64 points of a coset.
  if hsize : evals.size ≠ FIELD_ELEMENTS_PER_CELL then
    throw (.inputLengthMismatch "ys" FIELD_ELEMENTS_PER_CELL evals.size)
  else
  -- The coset has the shift `h`, and it is a shifted FFT domain, in bit-reversed order.
  --
  -- - Point `j` is `h * v^(rev(j))`, for a 64-th root of unity `v` and the 6-bit reversal `rev`.
  -- - `J(Y) = I(h * Y)` takes the cell's values on the 64-th roots of unity.
  -- - So `J` is the inverse FFT of the bit-reversed values.
  --
  -- An inverse FFT on the coset, in place of Lagrange interpolation on its points.
  --
  -- Lagrange needs `64 * 63` field inversions.
  --
  -- This needs one inverse FFT and one inversion.
  let brp := bitReversalPermutation evals (by rw [Decidable.of_not_not hsize]; decide)
  let j := fftField brp (computeRootsOfUnity FIELD_ELEMENTS_PER_CELL) (inv := true)
  -- Then `I_i = J_i * h^(-i)`.
  return shiftVals j h.inverse

/-- The values of a polynomial on the extended domain, in bit-reversed order.

The values are the 64 of cell 0, then the 64 of cell 1, up to cell 127.

The polynomial has at most 8192 coefficients. -/
def extendedEvaluations (polynomialCoeff : PolynomialCoeff)
    (hsize : polynomialCoeff.size ≤ FIELD_ELEMENTS_PER_EXT_BLOB) : Array Fr :=
  let padded := polynomialCoeff ++
    Array.replicate (FIELD_ELEMENTS_PER_EXT_BLOB - polynomialCoeff.size) Fr.zero
  -- One FFT of size 8192 gives every value, in `O(n log n)` field operations.
  --
  -- Horner's rule at each point would take `O(n^2)`.
  --
  -- Cell `i` holds the values on its coset.
  --
  -- That coset is the `i`-th block of 64 points of the bit-reversed domain.
  bitReversalPermutation (fftField padded (computeRootsOfUnity FIELD_ELEMENTS_PER_EXT_BLOB))
    (by
      rw [size_fftField, Array.size_append, Array.size_replicate, Nat.add_sub_of_le hsize]
      decide)

/-- The cells of the extended blob, cut from its values in bit-reversed order. -/
def cellsOfExtendedEvaluations (evals : Array Fr) : Array Cell :=
  -- The values split into 128 cells of 64 values each, one cell per coset.
  (Array.range CELLS_PER_EXT_BLOB).map fun i =>
    cosetEvalsToCell (evals.extract (i * FIELD_ELEMENTS_PER_CELL) ((i + 1) * FIELD_ELEMENTS_PER_CELL))

/-- Reed-Solomon-extend `blob` and return its cells. -/
def computeCells (blob : Blob) : Except KzgError (Array Cell) := do
  -- The blob is decoded into its 4096 values in `Fr`.
  --
  -- The blob has 131072 bytes by its type.
  let polynomial ← blobToPolynomial blob
  -- The decoding gives 4096 values, so this check never fails.
  if hsize : polynomial.size ≠ FIELD_ELEMENTS_PER_BLOB then
    throw (.badPolynomialSize polynomial.size)
  else
  -- The values are converted to coefficient form.
  --
  -- One FFT evaluates the polynomial on every coset at once.
  let hsize := Decidable.of_not_not hsize
  return cellsOfExtendedEvaluations (extendedEvaluations (polynomialEvalToCoeff polynomial hsize)
    (by rw [size_polynomialEvalToCoeff, hsize]; decide))

/-- With at most 8192 coefficients, FK20 needs no more shifts than the 128 cells. -/
theorem shifts_le_cells_per_ext_blob {sz : Nat} (hsz : sz ≤ FIELD_ELEMENTS_PER_EXT_BLOB) :
    sz.ceilDiv FIELD_ELEMENTS_PER_CELL - 1 ≤ CELLS_PER_EXT_BLOB := by
  have hbound : sz ≤ 8192 := hsz
  show (sz + 64 - 1) / 64 - 1 ≤ 128
  omega

/-- Compute cells and proofs for a polynomial in coefficient form.

It rejects a polynomial of more than 4160 coefficients.

The proofs use the FK20 method.

See Feist and Khovratovich, "Fast amortized KZG proofs", <https://eprint.iacr.org/2023/033>. -/
def computeCellsAndKzgProofsPolynomialcoeff (setup : TrustedSetup)
    (polynomialCoeff : PolynomialCoeff) : Except KzgError (Array Cell × Array KZGProof) := do
  let n := FIELD_ELEMENTS_PER_CELL
  let size := polynomialCoeff.size
  -- The quotient for a cell has `size - 64` coefficients when `size` is at least 64.
  --
  -- The source combines it with the 4096 points of the monomial setup.
  --
  -- Its length check fails for a longer quotient.
  if hsize : FIELD_ELEMENTS_PER_BLOB + n < size then
    throw (.lincombLengthMismatch FIELD_ELEMENTS_PER_BLOB (size - n))
  else
  -- The direct method computes and proves each cell on its own.
  --
  -- Here one FFT gives all the cells, and the FK20 method below gives all the proofs.
  let cells := cellsOfExtendedEvaluations
    (extendedEvaluations polynomialCoeff (by
      simp only [size, n, FIELD_ELEMENTS_PER_EXT_BLOB, FIELD_ELEMENTS_PER_BLOB,
        FIELD_ELEMENTS_PER_CELL] at hsize ⊢; omega))

  -- The direct method divides the polynomial `f` by the cell's vanishing polynomial.
  --
  -- It then commits to the quotient.
  --
  -- That costs one multi-scalar multiplication of 4032 points per cell.
  --
  -- The 128 quotients share their structure, so this computes them together.
  --
  -- - Cell `k` is the coset `h_k * mu_64`.
  -- - Its vanishing polynomial is `Z_k = X^64 - c_k`, with `c_k = h_k^64`.
  -- - The quotient is `q_k = f / Z_k = sum_{d >= 1} c_k^(d - 1) * (f >> 64 d)`.
  -- - Here `(f >> m)_i = f_(i + m)`.
  -- - The proof is `[q_k(s)] = sum_{d = 1}^{63} c_k^(d - 1) * H_d`.
  -- - The point `H_d` is `sum_i f_(i + 64 d) * [s^i]`.
  --
  -- The points `H_d` do not depend on the cell.
  --
  -- So 63 multi-scalar multiplications serve all 128 proofs.
  --
  -- This is the Toeplitz structure of FK20.
  --
  -- Phase 1: `H_d` for each shift `d` that leaves a coefficient.
  --
  -- With 4096 coefficients, `d` runs from 1 to 63, and `H_d` sums `4096 - 64 d` points.
  --
  -- The sums are independent, so each runs as its own task.
  --
  -- Both slices have `size - n * d` entries, so the lengths of the sum agree.
  --
  -- Both phases run inside one task.
  --
  -- Lean's pool starts a new worker only when no worker is idle.
  --
  -- Spawned from a busy worker, the inner tasks then grow the pool.
  let shifts := size.ceilDiv n - 1
  let proofs := (Task.spawn fun _ =>
    let tasks := (Array.range shifts).map fun e => Task.spawn fun _ =>
      let d := e + 1
      Bls.G1.msm (setup.g1Monomial.toArray.extract 0 (size - n * d))
        (polynomialCoeff.extract (n * d) size)
    let hs := tasks.map Task.get

    -- Phase 2: evaluate sum_d H_d * Y^(d - 1) at the 128-th roots of unity.
    --
    -- Each `c_k` is a 128-th root of unity, taken in bit-reversed order.
    --
    -- So the proofs are the values of `sum_d H_d * Y^(d - 1)` at those roots.
    --
    -- One FFT in G1 computes them all.
    --
    -- The bit reversal puts the proofs in cell order.
    let padded := hs ++ Array.replicate (CELLS_PER_EXT_BLOB - hs.size) Bls.G1.zero
    bitReversalPermutation (fftG1 padded (computeRootsOfUnity CELLS_PER_EXT_BLOB))
      (by
        have hshifts : shifts ≤ CELLS_PER_EXT_BLOB := shifts_le_cells_per_ext_blob (by
          simp only [size, n, FIELD_ELEMENTS_PER_EXT_BLOB, FIELD_ELEMENTS_PER_BLOB,
            FIELD_ELEMENTS_PER_CELL] at hsize ⊢
          omega)
        simp only [padded, hs, tasks, size_fftG1, Array.size_append, Array.size_map,
          Array.size_range, Array.size_replicate, Nat.add_sub_of_le hshifts]
        decide)).get
  return (cells, proofs.map fun proof => ⟨compressG1 proof⟩)

/-- Compute the cells of a blob and their proofs.

The proofs come together, by the FK20 method. -/
def computeCellsAndKzgProofs (setup : TrustedSetup)
    (blob : Blob) : Except KzgError (Array Cell × Array KZGProof) := do
  -- The blob is decoded into its 4096 values in `Fr`.
  let polynomial ← blobToPolynomial blob
  -- The decoding gives 4096 values, so this check never fails.
  if hsize : polynomial.size ≠ FIELD_ELEMENTS_PER_BLOB then
    throw (.badPolynomialSize polynomial.size)
  else
  -- The values are converted to coefficient form.
  let polynomialCoeff := polynomialEvalToCoeff polynomial (Decidable.of_not_not hsize)
  -- Every cell and every proof, computed from that polynomial.
  computeCellsAndKzgProofsPolynomialcoeff setup polynomialCoeff

/-- The bytes that the random challenge of a batch of cells hashes. -/
def cellBatchChallengeInput
    (commitments : Array KZGCommitment)
    (commitmentIndices : Array CommitmentIndex)
    (cellIndices : Array CellIndex)
    (cosetsEvals : Array CosetEvals)
    (proofs : Array KZGProof) : ByteArray :=
  -- The hash input starts with the 16 ASCII bytes `RCKZGCBATCH__V1_`.
  --
  -- Then come 8 big-endian bytes each of the blob size 4096 and the cell size 64.
  --
  -- Then 8 big-endian bytes each of the number of commitments and the number of cells.
  let h := RANDOM_CHALLENGE_KZG_CELL_BATCH_DOMAIN
    ++ ⟨(Base.ByteOrder.toBE 8 FIELD_ELEMENTS_PER_BLOB).toArray⟩
    ++ ⟨(Base.ByteOrder.toBE 8 FIELD_ELEMENTS_PER_CELL).toArray⟩
    ++ ⟨(Base.ByteOrder.toBE 8 commitments.size).toArray⟩
    ++ ⟨(Base.ByteOrder.toBE 8 cellIndices.size).toArray⟩
  -- Then each commitment, in order.
  let h := commitments.foldl (init := h) fun h c => h ++ ⟨c.bytes.toArray⟩
  -- One entry per cell, from four arrays of one length, which the callers check.
  let cells := (commitmentIndices.zip cellIndices).zip (cosetsEvals.zip proofs)
  -- For each cell, in order: its commitment index and its cell index, as 8 big-endian bytes each.
  --
  -- Then its 64 values, as 32 big-endian bytes each, and its 48-byte proof.
  cells.foldl (init := h) fun h ((commitmentIndex, cellIndex), (evals, proof)) =>
    let h := h ++ ⟨(Base.ByteOrder.toBE 8 commitmentIndex).toArray⟩
    let h := h ++ ⟨(Base.ByteOrder.toBE 8 cellIndex).toArray⟩
    let h := evals.foldl (init := h) fun h ce =>
      h ++ ⟨(blsFieldToBytes ce).toArray⟩
    h ++ ⟨proof.bytes.toArray⟩

/-- Random challenge `r` used in the universal verification equation. -/
def computeVerifyCellKzgProofBatchChallenge
    (commitments : Array KZGCommitment)
    (commitmentIndices : Array CommitmentIndex)
    (cellIndices : Array CellIndex)
    (cosetsEvals : Array CosetEvals)
    (proofs : Array KZGProof) : Fr :=
  -- The challenge is the SHA-256 of the hash input, read as a big-endian integer.
  --
  -- It is reduced modulo the modulus of `Fr`.
  Fr.hashToBlsField
    (cellBatchChallengeInput commitments commitmentIndices cellIndices cosetsEvals proofs)

/-- Verify that a set of cells belong to their commitments, given distinct commitments.

Each cell comes with a commitment index, a cell index, its values and a proof.

The proof shows that the values are those of the polynomial of the indexed commitment.

The values are taken over the coset of the cell index.

It is the core of the batch check of cell proofs. -/
def verifyCellKzgProofBatchImpl (setup : TrustedSetup)
    (commitments : Array KZGCommitment)
    (commitmentIndices : Array CommitmentIndex)
    (cellIndices : Array CellIndex)
    (cosetsEvals : Array CosetEvals)
    (proofs : Array KZGProof) : Except KzgError Bool := do
  -- There must be as many cell indices, cell values and proofs as commitment indices.
  if cellIndices.size ≠ commitmentIndices.size then
    throw (.inputLengthMismatch "cellIndices" commitmentIndices.size cellIndices.size)
  if cosetsEvals.size ≠ commitmentIndices.size then
    throw (.inputLengthMismatch "cosetsEvals" commitmentIndices.size cosetsEvals.size)
  if proofs.size ≠ commitmentIndices.size then
    throw (.inputLengthMismatch "proofs" commitmentIndices.size proofs.size)
  -- Each commitment index is below the number of commitments.
  if commitmentIndices.any (· ≥ commitments.size) then
    let index := (commitmentIndices.find? (· ≥ commitments.size)).getD 0
    throw (.commitmentIndexOutOfBounds index commitments.size)
  -- The commitments are distinct, checked here after the indices.
  --
  -- One pass names the first commitment that repeats an earlier one.
  if let some index := Base.firstRepeatIndex commitments.toList then
    throw (.duplicateCommitments index)

  -- The check is `e(LL, LR) = e(RL, [1])`, for the points `LL`, `LR` and `RL` defined below.
  --
  -- Cell `k` has the shift `h_k` and the proof `pi_k`.
  --
  -- Its values have the interpolation polynomial `I_k`.
  --
  -- Commitment `i` has the weight `w_i`, the sum of `r^k` over its cells.
  --
  -- `r` hashes all the inputs, `s` is the secret of the setup, and `n` is 64, the size of a cell.

  let numCells := cellIndices.size
  let n := FIELD_ELEMENTS_PER_CELL
  let numCommitments := commitments.size

  -- A challenge `r` and its powers `r^0, ..., r^(m - 1)`, for `m` cells.
  let r := computeVerifyCellKzgProofBatchChallenge
            commitments commitmentIndices cellIndices cosetsEvals proofs
  let rPowers := computePowers r numCells

  -- `LL = sum_k r^k pi_k`.
  --
  -- The proofs are decoded once, for this sum and for `RLP` below.
  let proofsG1 ← proofs.mapM (uncompressG1 ·.bytes)
  let ll : G1 ← g1LincombPoints proofsG1 rPowers

  -- The weight `w_i`, the sum of all `r^k` for which cell `k` has commitment `i`.
  --
  -- Each commitment index is checked above, so no `r^k` is lost.
  let weights : Array Fr := (commitmentIndices.zip rPowers).foldl
    (init := Array.replicate numCommitments Fr.zero)
    fun weights (i, rPower) => weights.modify i (· + rPower)

  -- `RLC = sum_i w_i C_i`, for commitment `C_i`.
  let rlc : G1 ← g1LincombPoints (← commitments.mapM (uncompressG1 ·.bytes)) weights

  -- The coset shift `h_k` of every cell `k`.
  --
  -- The domain is computed once, not once per cell.
  let domain := rootsOfUnityBrp FIELD_ELEMENTS_PER_EXT_BLOB
  -- The shift of cell `i` is entry `64 i` of the domain, which exists exactly when `i < 128`.
  let shifts : Array Fr ← cellIndices.mapM fun cellIndex =>
    if h : n * cellIndex < domain.size then pure domain[n * cellIndex]
    else throw (.cellIndexOutOfBounds cellIndex)

  -- `RLI = [sum_k r^k I_k(s)]`.
  --
  -- Each `I_k` comes from one inverse FFT over its coset, not from Lagrange interpolation.
  --
  -- The post on the universal verification equation suggests field IDFTs adjusted to cosets.
  let sumInterp : PolynomialCoeff ← (shifts.zip (cosetsEvals.zip rPowers)).foldlM
    (init := Array.replicate n Fr.zero)
    fun sumInterp (shift, evals, rPower) => do
      let interp ← interpolateCosetEvals shift evals
      let scaled ← multiplyPolynomialcoeff #[rPower] interp
      pure (addPolynomialcoeff sumInterp scaled)
  let rli : G1 ← g1LincombPoints (setup.g1Monomial.toArray.extract 0 n) sumInterp

  -- `RLP = sum_k (r^k h_k^n) pi_k`.
  let weightedRPowers : Array Fr :=
    Array.zipWith (fun rPower shift => rPower * shift ^ (Fr.ofNat n)) rPowers shifts
  let rlp : G1 ← g1LincombPoints proofsG1 weightedRPowers

  -- `RL = RLC - RLI + RLP`.
  let rl : G1 := Bls.G1.add (Bls.G1.add rlc (Bls.G1.neg rli)) rlp

  -- The check `e(LL, LR) = e(RL, [1])`, as `e(LL, LR) * e(RL, -[1]) = 1`, for `LR = [s^n]`.
  --
  -- Both points of `G2` are fixed, so the setup holds their lines.
  return Bls.pairingCheckLines #[(ll, setup.sPow64Lines), (rl, setup.negOneLines)]

/-- Verify that a set of cells belong to their commitments.

Each cell comes with a commitment, a cell index and a proof.

The proof shows that the cell holds the values of the committed polynomial on its coset.

The check is the [universal verification equation][uve] of data availability sampling.

It removes repeated commitments, then runs the core check.

[uve]: https://ethresear.ch/t/a-universal-verification-equation-for-data-availability-sampling/13240
-/
def verifyCellKzgProofBatch (setup : TrustedSetup)
    (commitmentsBytes : Array Bytes48)
    (cellIndices : Array CellIndex)
    (cells : Array Cell)
    (proofsBytes : Array Bytes48) : Except KzgError Bool := do
  -- There must be as many cells, proofs and cell indices as commitments.
  --
  -- The byte lengths of commitments, cells and proofs hold by their types.
  if cells.size ≠ commitmentsBytes.size then
    throw (.inputLengthMismatch "cells" commitmentsBytes.size cells.size)
  if proofsBytes.size ≠ commitmentsBytes.size then
    throw (.inputLengthMismatch "proofsBytes" commitmentsBytes.size proofsBytes.size)
  if cellIndices.size ≠ commitmentsBytes.size then
    throw (.inputLengthMismatch "cellIndices" commitmentsBytes.size cellIndices.size)

  -- Each cell index is below 128.
  if cellIndices.any (· ≥ CELLS_PER_EXT_BLOB) then
    throw (.cellIndexOutOfBounds ((cellIndices.find? (· ≥ CELLS_PER_EXT_BLOB)).getD 0))

  -- Every commitment is validated as a `G1` point, repeated or not, and a failure names its index.
  --
  -- A repeated entry has the same bytes, so it gives the same result.
  let commitments : Array KZGCommitment ← commitmentsBytes.zipIdx.mapM fun (cb, i) =>
    match bytesToKzgCommitment cb with
    | .ok c    => pure c
    | .error _ => throw (.invalidCommitment (some i))

  -- The distinct commitments and the index of each cell's commitment among them, in one scan.
  --
  -- Remove repeated commitments, keeping the first index.
  let (deduped, commitmentIndices) := Base.distinctPlaces commitments.toList

  -- Each cell is decoded into its 64 values in `Fr`.
  let cosetsEvals : Array CosetEvals ← cells.mapM fun c =>
    cellToCosetEvals c

  -- Each proof is validated as a `G1` point, and a failure names its index.
  let proofs : Array KZGProof ← proofsBytes.zipIdx.mapM fun (pb, i) =>
    match bytesToKzgProof pb with
    | .ok p    => pure p
    | .error _ => throw (.invalidProof (some i))

  -- The core check, on the distinct commitments.
  verifyCellKzgProofBatchImpl setup deduped commitmentIndices cellIndices cosetsEvals proofs

/-- Decode a buffer of packed indices.

The buffer holds the indices one after another, each as 8 big-endian bytes.

The Python binding packs index arrays this way, so the C exports take only byte arrays.

It is pure parsing, so it lives in the specification, where the proofs can reach it.

A length that is not a multiple of 8 is rejected, never truncated.
-/
def unpackIndicesBE (b : ByteArray) : Except KzgError (Array Nat) := do
  -- A partial last index means a malformed buffer.
  if b.size % 8 != 0 then
    throw (.badIndicesBytesSize b.size)
  let n := b.size / 8
  let mut out : Array Nat := Array.mkEmpty n
  for i in [:n] do
    out := out.push (Base.ByteOrder.ofBE (b.extract (i*8) ((i+1)*8)).data.toList)
  return out

end EthLib.Cryptography.Kzg
