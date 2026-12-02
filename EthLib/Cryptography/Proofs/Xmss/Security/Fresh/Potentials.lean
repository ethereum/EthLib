module

public import EthLib.Cryptography.Proofs.Xmss.Security.Fresh.Games

/-!
# Fresh leanXMSS proof, slice 0: the selection potentials

The quantities `n`, `V`, `S`, `K`, `W`, `H` and `Phi` of a slice of slot `bd(a)` (blueprint L12).

They read the snapshot of `bd(a)` once `a` is requested, and the live slice before.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.Fresh

/-- `N = 2^128`, the number of digests. -/
noncomputable def digestCount : ℝ≥0∞ := ((2 ^ 128 : Nat) : ℝ≥0∞)

/-- A digest is a codeword. -/
def IsCodewordDigest (d : Digest) : Bool := (TargetSum.decodeDigest d).isSome

/-- `p = |C| / N`: the probability that a uniform answer truncates to a codeword. -/
noncomputable def codewordRate : ℝ≥0∞ :=
  ((Finset.univ.filter fun d : Digest => IsCodewordDigest d = true).card : ℝ≥0∞) / digestCount

/-- `kappa = 2^-40`, the split of the cross term in L15. -/
noncomputable def kappa : ℝ≥0∞ := 2⁻¹ ^ 40

/-- `theta'` of L15 at the cap `q'`. -/
noncomputable def theta (q' : Nat) : ℝ≥0∞ :=
  ((2 - codewordRate) * q' + (3 / 2) * kappa * q' +
    (1 + 3 / (2 * kappa)) * (1 - codewordRate) / codewordRate) / digestCount

namespace Slice

variable (sl : Slice)

/-- The digest of a cached cell. -/
def digest (u : Message × Randomness) : Option Digest := (sl u).map truncateHash

/-- The cached cells. -/
noncomputable def cells : Finset (Message × Randomness) :=
  Finset.univ.filter fun u => (sl u).isSome

/-- The cached cells whose digest is a codeword. -/
noncomputable def codewordCells : Finset (Message × Randomness) :=
  Finset.univ.filter fun u => ∃ d ∈ sl.digest u, IsCodewordDigest d = true

/-- `n_a`: the number of cached cells. -/
noncomputable def n : Nat := sl.cells.card

/-- `V_a`: the number of codeword cells. -/
noncomputable def V : Nat := sl.codewordCells.card

/-- `S_a`: the codeword digests. -/
noncomputable def S : Finset Digest := sl.codewordCells.biUnion fun u => (sl.digest u).toFinset

/-- `K_a`: the codeword cells that share their digest with another codeword cell. -/
noncomputable def K : Finset (Message × Randomness) :=
  sl.codewordCells.filter fun u => ∃ u' ∈ sl.codewordCells, u' ≠ u ∧ sl.digest u' = sl.digest u

/-- `f(u)`: 1 for a cached non-codeword, 0 for a cached codeword, `1 - p` for an empty cell. -/
noncomputable def passFactor (u : Message × Randomness) : ℝ≥0∞ :=
  match sl.digest u with
  | some d => if IsCodewordDigest d then 0 else 1
  | none => 1 - codewordRate

/-- `W(u) = sum_{d < 2^32} prod_{k = 1..d} f(u - k)`: the chance, summed over starts, of reaching `u`. -/
noncomputable def W (u : Message × Randomness) : ℝ≥0∞ :=
  ∑ d ∈ Finset.range signingAttemptLimit, ∏ k ∈ Finset.Icc 1 d,
    sl.passFactor (u.1, u.2 - BitVec.ofNat randomnessBits k)

/-- `H_a`: the weight of the codeword cells. -/
noncomputable def H : ℝ≥0∞ := ∑ u ∈ sl.codewordCells, sl.W u

/-- `Phi_a`: the weight of the partnered codeword cells. -/
noncomputable def Phi : ℝ≥0∞ := ∑ u ∈ sl.K, sl.W u

end Slice

/-- The slice that the potentials of leaf `a` read: the snapshot, or the live slice before it. -/
def RunState.slice (g : Table) (s : RunState) (a : LeafIndex) : Slice :=
  (s.snap a).getD (sliceOf (readParameter (M := Id) g) a s.cache)

/-- The slice of leaf `a` in an outcome of `G2`. -/
def Outcome.slice (z : Outcome) (a : LeafIndex) : Slice := z.2.2.1.slice z.1 a

end XmssSecurity.Fresh
