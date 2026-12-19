module

public import EthLib.Cryptography.Proofs.Kzg.CellBinding

/-!
# Proofs: the outer batch check of cells

The outer check takes one commitment per cell, as bytes.

It keeps the first copy of each commitment, and gives each cell the index of its commitment.

It then decodes the cells and runs the core check on these inputs.

So an accepted outer check is an accepted core check.

The theorems of the core check then hold for the outer check, each cell with its own commitment.

- On well-formed input, the outer check returns a verdict, with no error.
- The empty batch verifies, for every setup.
- The verdict is true exactly when the challenge is a root of the error polynomial of the batch.
- An accepted batch has every cell valid, or its challenge is a root of a nonzero polynomial.
- Two cells at one index, with commitments of one scalar, are equal.
  Otherwise a search returns a bilinear strong Diffie–Hellman solution, or the challenge is a root.
- With the hash a random oracle, the root case has probability at most `(q + 1) (n - 1) / r`.
-/

@[expose] public section

namespace EthLib.Cryptography.Kzg

open EthLib.Base (array_mapM_ok array_mapM_exists_ok array_mapM_ne_error)
open EthLib.Cryptography.Bls (G1 G2 Fr TargetGroup)
open EthLib.Cryptography.Kzg.Constants
open scoped EthLib.Cryptography.Bls.Fr
open Polynomial

/-! ## The removal of repeated commitments -/

/-- One step of the removal of repeated commitments. -/
def dedupStep (acc : Array KZGCommitment × Array CommitmentIndex) (b : Bytes48) :
    Array KZGCommitment × Array CommitmentIndex :=
  match acc.1.idxOf? ⟨b⟩ with
  | some j => (acc.1, acc.2.push j)
  | none => (acc.1.push ⟨b⟩, acc.2.push acc.1.size)

/-- The removal of repeated commitments.

It returns the commitments in order of first appearance, and the index of each input among them. -/
def dedupCommitments (bs : Array Bytes48) : Array KZGCommitment × Array CommitmentIndex :=
  bs.foldl dedupStep (#[], #[])

/-- An index found by the search holds the searched commitment. -/
private theorem idxOf?_eq_some_spec {d : Array KZGCommitment} {b : KZGCommitment} {j : Nat}
    (h : d.idxOf? b = some j) : j < d.size ∧ d[j]! = b := by
  rw [Array.idxOf?_eq_map_finIdxOf?_val] at h
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
  have := (Array.finIdxOf?_eq_some_iff.mp hi).1
  exact ⟨i.isLt, by rw [getElem!_pos d i.val i.isLt]; exact this⟩

/-- Entry `i` of an array with one more element. -/
private theorem getElem!_push' {α : Type} [Inhabited α] (xs : Array α) (x : α) (i : Nat) :
    (xs.push x)[i]! = if i = xs.size then x else xs[i]! := by
  simp only [getElem!_def, Array.getElem?_push]
  by_cases h : i = xs.size <;> simp [h]

/-- The removal keeps one index per commitment, and each index points to that commitment.

Each kept commitment is also one of the input commitments. -/
theorem dedupCommitments_spec (bs : Array Bytes48) :
    (dedupCommitments bs).2.size = bs.size ∧
      (∀ k < bs.size, (dedupCommitments bs).2[k]! < (dedupCommitments bs).1.size ∧
        (dedupCommitments bs).1[(dedupCommitments bs).2[k]!]! = KZGCommitment.mk bs[k]!) ∧
      ∀ i < (dedupCommitments bs).1.size, ∃ k < bs.size,
        KZGCommitment.mk bs[k]! = (dedupCommitments bs).1[i]! := by
  unfold dedupCommitments
  refine Array.foldl_induction
    (motive := fun n (acc : Array KZGCommitment × Array CommitmentIndex) =>
      acc.2.size = n ∧
        (∀ k < n, acc.2[k]! < acc.1.size ∧ acc.1[acc.2[k]!]! = KZGCommitment.mk bs[k]!) ∧
        ∀ i < acc.1.size, ∃ k < n, KZGCommitment.mk bs[k]! = acc.1[i]!)
    ⟨rfl, by simp, by simp⟩ ?_
  intro n acc ⟨hsz, hidx, hmem⟩
  have hbn : bs[n] = bs[n.val]! := (getElem!_pos bs n.val n.isLt).symm
  unfold dedupStep
  split
  · rename_i j hj
    obtain ⟨hj, hjb⟩ := idxOf?_eq_some_spec hj
    refine ⟨by simp [hsz], fun k hk => ?_, fun i hi => ?_⟩
    · rw [getElem!_push']
      split
      · exact ⟨hj, by rw [hjb, hbn]; congr; omega⟩
      · exact hidx k (by omega)
    · obtain ⟨k, hk, h⟩ := hmem i hi
      exact ⟨k, by omega, h⟩
  · refine ⟨by simp [hsz], fun k hk => ?_, fun i hi => ?_⟩
    · rw [getElem!_push', Array.size_push]
      by_cases hkn : k = acc.2.size
      · rw [ite_eq_left hkn, getElem!_push', ite_eq_left rfl, hbn, hkn, hsz]
        exact ⟨Nat.lt_succ_self _, rfl⟩
      · obtain ⟨h1, h2⟩ := hidx k (by omega)
        have hne : acc.2[k]! ≠ acc.1.size := Nat.ne_of_lt h1
        rw [ite_eq_right hkn, getElem!_push', ite_eq_right hne]
        exact ⟨Nat.lt_succ_of_lt h1, h2⟩
    · rw [getElem!_push']
      rw [Array.size_push] at hi
      split
      · exact ⟨n, by omega, by rw [hbn]⟩
      · obtain ⟨k, hk, h⟩ := hmem i (by omega)
        exact ⟨k, by omega, h⟩

/-- The removal keeps no commitment twice. -/
theorem dedupCommitments_distinct (bs : Array Bytes48) :
    ∀ i < (dedupCommitments bs).1.size, ∀ j < i,
      (dedupCommitments bs).1[j]! ≠ (dedupCommitments bs).1[i]! := by
  unfold dedupCommitments
  refine Array.foldl_induction
    (motive := fun _ (acc : Array KZGCommitment × Array CommitmentIndex) =>
      ∀ i < acc.1.size, ∀ j < i, acc.1[j]! ≠ acc.1[i]!)
    (fun i hi => by simp at hi) ?_
  intro n acc hacc
  unfold dedupStep
  split
  · exact hacc
  · rename_i hnone
    have hnot : KZGCommitment.mk bs[n] ∉ acc.1 := Array.idxOf?_eq_none_iff.mp hnone
    intro i hi j hji
    rw [Array.size_push] at hi
    rw [getElem!_push', getElem!_push', ite_eq_right (by omega)]
    by_cases hin : i = acc.1.size
    · rw [ite_eq_left hin, getElem!_pos acc.1 j (by omega)]
      exact fun h => hnot (h ▸ Array.getElem_mem _)
    · rw [ite_eq_right hin]
      exact hacc i (by omega) j hji

/-- The core check finds no repeated commitment among the commitments that the removal keeps. -/
theorem any_idxOf?_dedupCommitments (bs : Array Bytes48) :
    ((dedupCommitments bs).1.zipIdx.any fun (c, i) =>
      (dedupCommitments bs).1.idxOf? c ≠ some i) = false := by
  refine Array.any_eq_false'.mpr fun p hp => ?_
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hp
  have hi' : i < (dedupCommitments bs).1.size := by rwa [Array.size_zipIdx] at hi
  rw [Array.getElem_zipIdx]
  simp only [ne_eq, decide_eq_true_eq, Decidable.not_not, Nat.zero_add]
  rw [Array.idxOf?_eq_map_finIdxOf?_val, Option.map_eq_some_iff]
  refine ⟨⟨i, hi'⟩, Array.finIdxOf?_eq_some_iff.mpr ⟨rfl, fun j hj => ?_⟩, rfl⟩
  have := dedupCommitments_distinct bs i hi' j hj
  rwa [getElem!_pos _ j.1 j.isLt, getElem!_pos _ i hi'] at this

/-! ## The outer check as the core check -/

/-- A fold that fails or takes the step of the removal returns the removal. -/
theorem foldlM_eq_ok_dedup {ε : Type}
    {f : Array KZGCommitment × Array CommitmentIndex → Bytes48 × Nat →
      Except ε (Array KZGCommitment × Array CommitmentIndex)}
    (hf : ∀ acc p r, f acc p = .ok r → r = dedupStep acc p.1) :
    ∀ (L : List (Bytes48 × Nat)) init r, L.foldlM f init = .ok r →
      r = L.foldl (fun acc p => dedupStep acc p.1) init
  | [], init, r, h => by cases h; rfl
  | p :: L, init, r, h => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    cases hp : f init p with
    | error e => rw [hp] at h; cases h
    | ok r' =>
      rw [hp] at h
      rw [List.foldl_cons, ← hf init p r' hp]
      exact foldlM_eq_ok_dedup hf L r' r h

/-- A fold over bytes and their places that fails or removes a repeat returns the removal. -/
theorem zipIdx_foldlM_eq_ok_dedup {ε : Type}
    {f : Array KZGCommitment × Array CommitmentIndex → Bytes48 × Nat →
      Except ε (Array KZGCommitment × Array CommitmentIndex)}
    (hf : ∀ acc p r, f acc p = .ok r → r = dedupStep acc p.1) {bs : Array Bytes48}
    {r : Array KZGCommitment × Array CommitmentIndex}
    (h : bs.zipIdx.foldlM f (#[], #[]) = .ok r) : r = dedupCommitments bs := by
  rw [← Array.foldlM_toList] at h
  rw [foldlM_eq_ok_dedup hf _ _ r h, dedupCommitments, ← Array.foldl_toList,
    Array.toList_zipIdx, ← List.foldl_map (f := Prod.fst) (g := dedupStep), List.zipIdx_map_fst]

/-- A map that validates each proof and returns it gives back the proofs. -/
theorem zipIdx_mapM_eq_ok {ε : Type} {g : Bytes48 × Nat → Except ε KZGProof}
    (hg : ∀ p r, g p = .ok r → r = ⟨p.1⟩) {ps : Array Bytes48} {qs : Array KZGProof}
    (h : ps.zipIdx.mapM g = .ok qs) : qs = ps.map KZGProof.mk := by
  obtain ⟨hsz, hk⟩ := array_mapM_ok h
  rw [Array.size_zipIdx] at hsz
  refine Array.ext (by rw [Array.size_map]; exact hsz) fun i hi hi' => ?_
  have := hg _ _ (hk i (by rw [Array.size_zipIdx]; exact hsz ▸ hi) hi)
  rw [this, Array.getElem_zipIdx, Array.getElem_map]

/-- A map that validates each commitment from its bytes gives the commitments of the bytes. -/
private theorem zipIdx_mapM_commitments_eq_ok {ε : Type}
    {g : Bytes48 × Nat → Except ε KZGCommitment} (hg : ∀ p r, g p = .ok r → r = ⟨p.1⟩)
    {bs : Array Bytes48} {cs : Array KZGCommitment} (h : bs.zipIdx.mapM g = .ok cs) :
    cs = bs.map KZGCommitment.mk := by
  obtain ⟨hsz, hk⟩ := array_mapM_ok h
  rw [Array.size_zipIdx] at hsz
  refine Array.ext (by rw [Array.size_map]; exact hsz) fun i hi hi' => ?_
  have := hg _ _ (hk i (by rw [Array.size_zipIdx]; exact hsz ▸ hi) hi)
  rw [this, Array.getElem_zipIdx, Array.getElem_map]

/-- The one-pass removal over the commitments of some bytes is the removal of repeats. -/
private theorem distinctPlaces_map_mk (bs : Array Bytes48) :
    Base.distinctPlaces (bs.map KZGCommitment.mk).toList = dedupCommitments bs := by
  -- Both are the same fold, once over the commitments and once over their bytes.
  rw [Base.distinctPlaces_eq_foldl, Array.toList_map, List.foldl_map, dedupCommitments,
    ← Array.foldl_toList]
  rfl

/-- Each commitment that validates holds the bytes it was read from. -/
private theorem commitment_of_validate (p : Bytes48 × Nat) (r : KZGCommitment)
    (hr : (match bytesToKzgCommitment p.1 with
      | .ok c => pure c
      | .error _ => throw (KzgError.invalidCommitment (some p.2)) : Except KzgError KZGCommitment)
      = .ok r) : r = ⟨p.1⟩ := by
  cases hb : bytesToKzgCommitment p.1 with
  | error e => simp [hb, throw, throwThe, MonadExceptOf.throw] at hr
  | ok c =>
    obtain ⟨-, rfl⟩ := bytesToKzgCommitment_ok_iff.mp hb
    -- An accepted commitment holds the bytes it was read from.
    simp [hb, pure, Except.pure] at hr
    exact hr.symm

/-- **An accepted outer check is an accepted core check.** -/
theorem verifyCellKzgProofBatch_eq_ok
    -- A setup, the commitment bytes of each cell, the cell indices, the cells and the proofs.
    {setup : TrustedSetup} {bs : Array Bytes48}
    {cellIndices : Array CellIndex} {cells : Array Cell} {ps : Array Bytes48} {b : Bool}
    -- The outer check returns the verdict `b`.
    (h : verifyCellKzgProofBatch setup bs cellIndices cells ps = .ok b) :
    -- The cells are as many as the commitments.
    cells.size = bs.size ∧
      -- The proofs are as many as the commitments.
      ps.size = bs.size ∧
      -- The cell indices are as many as the commitments.
      cellIndices.size = bs.size ∧
      -- Each cell index is below 128.
      (∀ k < cellIndices.size, cellIndices[k]! < CELLS_PER_EXT_BLOB) ∧
      -- Each cell decodes to field elements.
      ∃ evals, cells.mapM cellToCosetEvals = .ok evals ∧
        -- The core check returns `b` on the distinct commitments and each cell's commitment index.
        verifyCellKzgProofBatchImpl setup (dedupCommitments bs).1 (dedupCommitments bs).2
          cellIndices evals (ps.map KZGProof.mk) = .ok b := by
  unfold verifyCellKzgProofBatch at h
  by_cases h₁ : cells.size ≠ bs.size
  · simp [h₁, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  by_cases h₂ : ps.size ≠ bs.size
  · simp [h₁, h₂, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  by_cases h₃ : cellIndices.size ≠ bs.size
  · simp [h₁, h₂, h₃, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  by_cases h₄ : cellIndices.any (· ≥ CELLS_PER_EXT_BLOB) = true
  · simp [h₁, h₂, h₃, h₄, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  simp only [ne_eq, Decidable.not_not, Bool.not_eq_true] at h₁ h₂ h₃ h₄
  simp only [h₄, Bool.false_eq_true, ↓reduceIte] at h
  simp only [h₁, h₂, h₃, ne_eq, not_true_eq_false, ↓reduceIte, bind, Except.bind] at h
  split at h
  · cases h
  rename_i dd hdd
  split at h
  · cases h
  rename_i evals hevals
  split at h
  · cases h
  rename_i qs hqs
  -- The validated commitments hold their bytes, and the one pass is the removal of repeats.
  have hdd' := zipIdx_mapM_commitments_eq_ok commitment_of_validate hdd
  subst hdd'
  rw [distinctPlaces_map_mk] at h
  have hqs' := zipIdx_mapM_eq_ok (fun p r hr => by
    cases hb : bytesToKzgProof p.1 <;>
      simp [hb, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hr
    rw [← hr]
    unfold bytesToKzgProof at hb
    split at hb <;> cases hb
    rfl) hqs
  subst hqs'
  refine ⟨h₁, h₂, h₃, fun k hk => ?_, evals, hevals, h⟩
  have hk' := Array.any_eq_false'.mp h₄ _ (Array.getElem_mem hk)
  rw [getElem!_pos cellIndices k hk]
  simpa using hk'

/-- A core check that returns decodes its commitments and its proofs. -/
theorem verifyCellKzgProofBatchImpl_decodes {s : TrustedSetup}
    {commitments : Array KZGCommitment} {commitmentIndices : Array CommitmentIndex}
    {cellIndices : Array CellIndex} {cosetsEvals : Array CosetEvals} {proofs : Array KZGProof}
    {b : Bool} (h : verifyCellKzgProofBatchImpl s commitments commitmentIndices cellIndices
      cosetsEvals proofs = .ok b) :
    (∃ G, commitments.mapM (uncompressG1 ·.bytes) = .ok G) ∧
      ∃ G, proofs.mapM (uncompressG1 ·.bytes) = .ok G := by
  unfold verifyCellKzgProofBatchImpl at h
  constructor
  · cases hC : commitments.mapM (uncompressG1 ·.bytes) with
    | ok G => exact ⟨G, rfl⟩
    | error e =>
      exfalso
      simp only [hC, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
      repeat' split at h
      all_goals cases h
  · cases hP : proofs.mapM (uncompressG1 ·.bytes) with
    | ok G => exact ⟨G, rfl⟩
    | error e =>
      exfalso
      simp only [hP, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
      repeat' split at h
      all_goals cases h

/-! ## The core check returns a verdict -/

/-- The interpolation of 64 values on a coset succeeds. -/
theorem interpolateCosetEvals_ok {h : Fr} {evals : CosetEvals}
    (hsz : evals.size = FIELD_ELEMENTS_PER_CELL) :
    ∃ p, interpolateCosetEvals h evals = .ok p := by
  unfold interpolateCosetEvals
  rw [dite_eq_right (not_not.mpr hsz)]
  exact ⟨_, rfl⟩

/-- The sum of the interpolations succeeds when every cell has 64 values. -/
theorem sumInterp_ok :
    ∀ (L : List (Fr × CosetEvals × Fr)) (init : PolynomialCoeff),
      init.size = FIELD_ELEMENTS_PER_CELL → (∀ e ∈ L, e.2.1.size = FIELD_ELEMENTS_PER_CELL) →
      ∃ acc, L.foldlM (fun sumInterp (e : Fr × CosetEvals × Fr) => do
          let interp ← interpolateCosetEvals e.1 e.2.1
          let scaled ← multiplyPolynomialcoeff #[e.2.2] interp
          pure (addPolynomialcoeff sumInterp scaled)) init = .ok acc
  | [], init, _, _ => ⟨init, rfl⟩
  | e :: L, init, hinit, hL => by
    obtain ⟨interp, hi⟩ := interpolateCosetEvals_ok (h := e.1) (hL e List.mem_cons_self)
    obtain ⟨hisz, -⟩ := size_of_interpolateCosetEvals hi
    obtain ⟨scaled, hs, hssz⟩ := multiplyPolynomialcoeff_ok_of_le (a := #[e.2.2]) (b := interp)
      (by simp [hisz]; decide)
    have hnext : (addPolynomialcoeff init scaled).size = FIELD_ELEMENTS_PER_CELL := by
      rw [size_addPolynomialcoeff, hinit, hssz, hisz]
      simp; decide
    obtain ⟨acc, hacc⟩ := sumInterp_ok L _ hnext fun e' he' => hL e' (List.mem_cons_of_mem e he')
    refine ⟨acc, ?_⟩
    simp only [List.foldlM_cons, bind, Except.bind, hi, hs, pure, Except.pure]
    exact hacc

/-- Commitments that no search finds at a later place have no first repeat. -/
private theorem firstRepeatIndex_eq_none_of_any {commitments : Array KZGCommitment}
    (h : (commitments.zipIdx.any fun (c, i) => commitments.idxOf? c ≠ some i) = false) :
    Base.firstRepeatIndex commitments.toList = none := by
  rw [Base.firstRepeatIndex_eq_find?, ← Array.toList_zipIdx, Array.find?_toList,
    Option.map_eq_none_iff, Array.find?_eq_none]
  -- The search of the array is the search of its list.
  intro p hp
  simpa [Array.idxOf?_toList] using Array.any_eq_false'.mp h p hp

/-- **The core check returns a verdict.** -/
theorem verifyCellKzgProofBatchImpl_ok
    -- A setup, the commitments, and per cell a commitment index, a cell index, values and a proof.
    {s : TrustedSetup} {commitments : Array KZGCommitment}
    {commitmentIndices : Array CommitmentIndex} {cellIndices : Array CellIndex}
    {cosetsEvals : Array CosetEvals} {proofs : Array KZGProof} {G Q : Array G1}
    -- The cell indices are as many as the commitment indices.
    (h₁ : cellIndices.size = commitmentIndices.size)
    -- The values are as many as the commitment indices.
    (h₂ : cosetsEvals.size = commitmentIndices.size)
    -- The proofs are as many as the commitment indices.
    (h₃ : proofs.size = commitmentIndices.size)
    -- Each commitment index names a commitment.
    (h₄ : ∀ i ∈ commitmentIndices, i < commitments.size)
    -- No commitment repeats.
    (h₅ : (commitments.zipIdx.any fun (c, i) => commitments.idxOf? c ≠ some i) = false)
    -- The commitments decode to the points `G`.
    (hG : commitments.mapM (uncompressG1 ·.bytes) = .ok G)
    -- The proofs decode to the points `Q`.
    (hQ : proofs.mapM (uncompressG1 ·.bytes) = .ok Q)
    -- Each cell index is below 128.
    (hci : ∀ i ∈ cellIndices, i < CELLS_PER_EXT_BLOB)
    -- Each cell has 64 values.
    (hev : ∀ e ∈ cosetsEvals, e.size = FIELD_ELEMENTS_PER_CELL) :
    -- The core check returns a verdict, with no error.
    ∃ b, verifyCellKzgProofBatchImpl s commitments commitmentIndices cellIndices cosetsEvals
      proofs = .ok b := by
  have h₄' : commitmentIndices.any (· ≥ commitments.size) = false :=
    Array.any_eq_false'.mpr fun i hi => by simpa using h₄ i hi
  cases hI : verifyCellKzgProofBatchImpl s commitments commitmentIndices cellIndices cosetsEvals
    proofs with
  | ok b => exact ⟨b, rfl⟩
  | error e =>
  exfalso
  unfold verifyCellKzgProofBatchImpl at hI
  simp only [h₁, h₂, h₃, h₄', firstRepeatIndex_eq_none_of_any h₅, ne_eq, not_true_eq_false,
    ↓reduceIte, Bool.false_eq_true, bind, Except.bind, hG, hQ] at hI
  set n := commitmentIndices.size
  set r := computeVerifyCellKzgProofBatchChallenge commitments commitmentIndices cellIndices
    cosetsEvals proofs
  have hrp : (computePowers r n).size = n := size_computePowers r n
  obtain ⟨hQsz, -⟩ := array_mapM_ok hQ
  obtain ⟨hGsz, -⟩ := array_mapM_ok hG
  have hWsz : (Array.foldl (fun weights (e : Nat × Fr) => weights.modify e.1 (· + e.2))
      (Array.replicate commitments.size Fr.zero) (commitmentIndices.zip (computePowers r n))).size =
      commitments.size := by
    rw [← Array.foldl_toList]
    generalize (commitmentIndices.zip (computePowers r n)).toList = L
    suffices ∀ (L : List (Nat × Fr)) (W : Array Fr),
        (L.foldl (fun weights (e : Nat × Fr) => weights.modify e.1 (· + e.2)) W).size = W.size by
      rw [this, Array.size_replicate]
    intro L
    induction L with
    | nil => intro W; rfl
    | cons e L ih => intro W; rw [List.foldl_cons, ih, Array.size_modify]
  have lincomb : ∀ {P : Array G1} {a : Array Fr}, P.size = a.size →
      g1LincombPoints P a = .ok (G1.msm P a) := fun h => g1LincombPoints_eq_msm h
  rw [lincomb (hQsz.trans (h₃.trans hrp.symm)), lincomb (hGsz.trans hWsz.symm)] at hI
  dsimp only at hI
  -- The shifts exist, since every cell index is below 128.
  split at hI
  · rename_i err hsh
    refine array_mapM_ne_error (fun i hi => ?_) hsh
    have hlt :
        FIELD_ELEMENTS_PER_CELL * i < (rootsOfUnityBrp FIELD_ELEMENTS_PER_EXT_BLOB).size := by
      have := hci i hi
      rw [size_rootsOfUnityBrp]
      change 64 * i < 8192
      change i < 128 at this
      omega
    exact ⟨_, by simp only [hlt, ↓reduceDIte]; rfl⟩
  rename_i shifts hsh
  have hshsz : shifts.size = n := (array_mapM_ok hsh).1.trans h₁
  -- The sum of the interpolations exists, since every cell has 64 values.
  have hall : ∀ e ∈ (shifts.zip (cosetsEvals.zip (computePowers r n))).toList,
      e.2.1.size = FIELD_ELEMENTS_PER_CELL := fun e he =>
    hev _ (Array.of_mem_zip (Array.of_mem_zip (Array.mem_toList_iff.mp he)).2).1
  split at hI
  · rename_i err hsum
    obtain ⟨acc, hacc⟩ := sumInterp_ok _ (Array.replicate FIELD_ELEMENTS_PER_CELL Fr.zero)
      Array.size_replicate hall
    rw [Array.foldlM_toList] at hacc
    exact absurd (hsum.symm.trans hacc) fun h => nomatch h
  rename_i sumInterp hsum
  obtain ⟨hsisz, -, -⟩ := sumInterp_spec 0 (shifts.zip (cosetsEvals.zip (computePowers r n))).toList
    (Array.replicate FIELD_ELEMENTS_PER_CELL Fr.zero) sumInterp Array.size_replicate
    (by rw [Array.foldlM_toList]; exact hsum)
  have hmono : (s.g1Monomial.toArray.extract 0 FIELD_ELEMENTS_PER_CELL).size = sumInterp.size := by
    rw [hsisz, Array.size_extract, Vector.size_toArray]
    rfl
  have hwrp : Q.size =
      (Array.zipWith (fun rPower shift => rPower * shift ^ Fr.ofNat FIELD_ELEMENTS_PER_CELL)
        (computePowers r n) shifts).size := by
    rw [Array.size_zipWith, hrp, hshsz, hQsz, h₃, Nat.min_self]
  rw [lincomb hmono, lincomb hwrp] at hI
  cases hI

/-! ## The decoding of cells -/

/-- A decoded field element encodes back to its bytes. -/
theorem blsFieldToBytes_of_bytesToBlsField {b : Base.Bytes32} {f : Fr}
    (h : bytesToBlsField b = .ok f) : blsFieldToBytes f = b := by
  have hval := (bytesToBlsField_ok h).1
  have hval' := (bytesToBlsField_ok (bytesToBlsField_blsFieldToBytes f)).1
  -- Both byte strings have 32 bytes and decode to the value of `f`.
  apply Vector.toList_inj.mp
  exact Base.ByteOrder.ofBE_inj (by simp) (hval'.symm.trans hval)

/-- Two byte strings with the same field-element chunks are equal. -/
theorem eq_of_fieldElementBytes {k : Nat} {x y : Vector UInt8 (k * BYTES_PER_FIELD_ELEMENT)}
    (h : ∀ i, fieldElementBytes x i = fieldElementBytes y i) : x = y := by
  apply Vector.ext
  intro j hj
  have hi : j / BYTES_PER_FIELD_ELEMENT < k := by
    simp only [BYTES_PER_FIELD_ELEMENT] at hj ⊢
    omega
  have hm : j % BYTES_PER_FIELD_ELEMENT < BYTES_PER_FIELD_ELEMENT := Nat.mod_lt _ (by decide)
  have hj' := congrArg (fun v : Base.Bytes32 => v[j % BYTES_PER_FIELD_ELEMENT]'hm) (h ⟨_, hi⟩)
  simp only [fieldElementBytes, Vector.getElem_ofFn, Nat.div_add_mod'] at hj'
  exact hj'

/-- A cell is the encoding of the values it decodes to. -/
theorem cosetEvalsToCell_of_cellToCosetEvals {a : Cell} {e : CosetEvals}
    (h : cellToCosetEvals a = .ok e) : cosetEvalsToCell e = a := by
  have hsz := size_bytesToBlsFields h
  apply eq_of_fieldElementBytes (k := FIELD_ELEMENTS_PER_CELL)
  intro i
  rw [cosetEvalsToCell, fieldElementBytes_flatten]
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  rw [dite_eq_left (by rw [hsz]; exact i.isLt)]
  exact blsFieldToBytes_of_bytesToBlsField (getElem_bytesToBlsFields h i)

/-- Two cells that decode to the same values are equal. -/
theorem cellToCosetEvals_inj {a a' : Cell} {e : CosetEvals} (h : cellToCosetEvals a = .ok e)
    (h' : cellToCosetEvals a' = .ok e) : a = a' :=
  (cosetEvalsToCell_of_cellToCosetEvals h).symm.trans (cosetEvalsToCell_of_cellToCosetEvals h')

/-! ## The outer check returns a verdict -/

/-- **The outer check returns a verdict.** -/
theorem verifyCellKzgProofBatch_exists_ok
    -- A setup, the commitment bytes of each cell, the cell indices, the cells and the proofs.
    {s : TrustedSetup} {bs : Array Bytes48}
    {cellIndices : Array CellIndex} {cells : Array Cell} {ps : Array Bytes48}
    -- The cells are as many as the commitments.
    (h₁ : cells.size = bs.size)
    -- The proofs are as many as the commitments.
    (h₂ : ps.size = bs.size)
    -- The cell indices are as many as the commitments.
    (h₃ : cellIndices.size = bs.size)
    -- Each cell index is below 128.
    (hci : ∀ i ∈ cellIndices, i < CELLS_PER_EXT_BLOB)
    -- Each commitment passes KZG validation.
    (hbs : ∀ b ∈ bs, validateKzgG1 b = true)
    -- Each proof passes KZG validation.
    (hps : ∀ p ∈ ps, validateKzgG1 p = true)
    -- Each cell decodes to field elements.
    (hcells : ∀ c ∈ cells, ∃ e, cellToCosetEvals c = .ok e) :
    -- The outer check returns a verdict, with no error.
    ∃ b, verifyCellKzgProofBatch s bs cellIndices cells ps = .ok b := by
  have h₄ : cellIndices.any (· ≥ CELLS_PER_EXT_BLOB) = false :=
    Array.any_eq_false'.mpr fun i hi => by simpa using hci i hi
  cases hO : verifyCellKzgProofBatch s bs cellIndices cells ps with
  | ok b => exact ⟨b, rfl⟩
  | error err =>
  exfalso
  unfold verifyCellKzgProofBatch at hO
  simp only [h₄, Bool.false_eq_true, ↓reduceIte] at hO
  simp only [h₁, h₂, h₃, ne_eq, not_true_eq_false, ↓reduceIte, bind, Except.bind] at hO
  -- The validation of the commitments returns, since every commitment is valid.
  split at hO
  · rename_i e hdd
    refine array_mapM_ne_error (fun p hp => ?_) hdd
    have hv := hbs _ (Array.fst_mem_of_mem_zipIdx hp)
    have hb : bytesToKzgCommitment p.1 = .ok ⟨p.1⟩ :=
      bytesToKzgCommitment_ok_iff.mpr ⟨hv, rfl⟩
    simp only [hb, pure, Except.pure]
    exact ⟨_, rfl⟩
  rename_i dd hdd
  -- The cells decode.
  split at hO
  · rename_i e hev
    exact array_mapM_ne_error hcells hev
  rename_i evals hev
  -- The proofs are valid.
  split at hO
  · rename_i e hqs
    refine array_mapM_ne_error (fun p hp => ?_) hqs
    have hv := hps _ (Array.fst_mem_of_mem_zipIdx hp)
    have hb : bytesToKzgProof p.1 = .ok ⟨p.1⟩ := by
      unfold bytesToKzgProof
      rw [ite_eq_left hv]
    simp only [hb, pure, Except.pure]
    exact ⟨_, rfl⟩
  rename_i qs hqs
  -- The inputs of the core check are the removal and the proofs, as in an accepted check.
  have hdd' := zipIdx_mapM_commitments_eq_ok commitment_of_validate hdd
  subst hdd'
  rw [distinctPlaces_map_mk] at hO
  have hqs' := zipIdx_mapM_eq_ok (fun p r hr => by
    cases hb : bytesToKzgProof p.1 <;>
      simp [hb, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hr
    rw [← hr]
    unfold bytesToKzgProof at hb
    split at hb <;> cases hb
    rfl) hqs
  rw [hqs'] at hO
  obtain ⟨hdsz, hdidx, hdmem⟩ := dedupCommitments_spec bs
  obtain ⟨hevsz, hevk⟩ := array_mapM_ok hev
  have hdec : ∀ b ∈ bs, ∃ P, uncompressG1 b = .ok P := fun b hb => by
    obtain ⟨P, hP⟩ := exists_validateKzgG1Point_of_validateKzgG1 (hbs b hb)
    exact ⟨P, uncompressG1_of_validateKzgG1Point hP⟩
  obtain ⟨G, hG⟩ := array_mapM_exists_ok (f := (uncompressG1 ·.bytes))
    (xs := (dedupCommitments bs).1) fun x hx => by
      obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hx
      obtain ⟨k, hk, hkd⟩ := hdmem i hi
      rw [← getElem!_pos _ i hi, ← hkd, getElem!_pos bs k hk]
      exact hdec _ (Array.getElem_mem hk)
  obtain ⟨Q, hQ⟩ := array_mapM_exists_ok (f := (uncompressG1 ·.bytes))
    (xs := ps.map KZGProof.mk) fun x hx => by
      obtain ⟨p, hp, rfl⟩ := Array.mem_map.mp hx
      obtain ⟨P, hP⟩ := exists_validateKzgG1Point_of_validateKzgG1 (hps p hp)
      exact ⟨P, uncompressG1_of_validateKzgG1Point hP⟩
  obtain ⟨b, hb⟩ := verifyCellKzgProofBatchImpl_ok (s := s) (h₃.trans hdsz.symm)
    (hevsz.trans (h₁.trans hdsz.symm))
    (by rw [Array.size_map]; exact h₂.trans hdsz.symm)
    (fun i hi => by
      obtain ⟨k, hk, rfl⟩ := Array.getElem_of_mem hi
      rw [← getElem!_pos _ k hk]
      exact (hdidx k (hdsz ▸ hk)).1)
    (any_idxOf?_dedupCommitments bs) hG hQ hci
    (fun e he => by
      obtain ⟨k, hk, rfl⟩ := Array.getElem_of_mem he
      have := hevk k (hevsz ▸ hk) hk
      exact size_bytesToBlsFields this)
  rw [hb] at hO
  cases hO

/-- With every scalar zero, the linear combination is the point at infinity, whatever the points. -/
private theorem g1LincombPoints_replicate_zero (points : Array G1) :
    g1LincombPoints points (Array.replicate points.size 0) = .ok G1.zero := by
  rw [g1LincombPoints_eq_msm (by simp)]
  -- Every scalar is zero, so the multiplication finds no bit and returns the point at infinity.
  have hbits : ∀ {n : Nat} (vals : Vector Nat n), (∀ j : Fin n, vals[j.val] = 0) →
      Bls.G1.msmMaxBits vals = 0 := by
    intro n vals hv
    unfold Bls.G1.msmMaxBits
    generalize List.finRange n = l
    induction l with
    | nil => rfl
    | cons j l ih => simpa [hv j] using ih
  unfold Bls.G1.msm
  by_cases h0 : min points.size (Array.replicate points.size (0 : Fr)).size = 0
  · simp only [h0, ↓reduceIte]
    rfl
  · rw [ite_eq_right h0, ite_eq_left (hbits _ fun j => by simp)]
    rfl

/-- **The empty batch verifies.**

With no commitment, no cell index, no cell and no proof, the batch check of cells returns true.

It holds for every setup, with no assumption on the pairing. -/
theorem verifyCellKzgProofBatch_empty (s : TrustedSetup) :
    verifyCellKzgProofBatch s #[] #[] #[] #[] = .ok true := by
  -- With no commitment, the removal of repeats keeps nothing, and finds no repeat.
  have hd : Base.distinctPlaces ([] : List KZGCommitment) = (#[], #[]) := rfl
  have hr : Base.firstRepeatIndex ([] : List KZGCommitment) = none := rfl
  -- The sum of the interpolants starts at zero, so the interpolation term is at infinity.
  have hli : g1LincombPoints (s.g1Monomial.toArray.extract 0 FIELD_ELEMENTS_PER_CELL)
      (Array.replicate FIELD_ELEMENTS_PER_CELL 0) = .ok G1.zero := by
    have hsz : (s.g1Monomial.toArray.extract 0 FIELD_ELEMENTS_PER_CELL).size =
        FIELD_ELEMENTS_PER_CELL := by
      simp [FIELD_ELEMENTS_PER_CELL, FIELD_ELEMENTS_PER_BLOB]
    simpa only [hsz] using g1LincombPoints_replicate_zero
      (s.g1Monomial.toArray.extract 0 FIELD_ELEMENTS_PER_CELL)
  have hpowers : computePowers
      (computeVerifyCellKzgProofBatchChallenge #[] #[] #[] #[] #[]) 0 = #[] :=
    Array.eq_empty_of_size_eq_zero (size_computePowers _ 0)
  -- With no cell, every other array is empty, and every sum over them is the identity.
  simp [verifyCellKzgProofBatch, verifyCellKzgProofBatchImpl, hd, hr, hpowers, hli,
    g1LincombPoints_empty]
  rw [s.sPow64Lines_eq, s.negOneLines_eq, Bls.pairingCheckLines_pair]
  -- Both pairs hold the point at infinity, so the pairing check sees an empty product.
  have hinf : ∀ pq ∈ #[((G1.zero : G1), s.g2Monomial[FIELD_ELEMENTS_PER_CELL]'(by decide)),
      (((G1.zero : G1).add G1.zero.neg).add G1.zero, Bls.G1.neg (s.g2Monomial[0]'(by decide)))],
      (pq.1.isInfinity || pq.2.isInfinity) = true := by
    simp [Bls.G1.add, Bls.G1.neg, Bls.G1.isInfinity, Bls.G1.zero, Bls.Fp.isZero]
  rw [← Array.empty_append (xs := #[_, _]), Bls.pairingCheck_append_infinity _ _ hinf,
    Bls.pairingCheck_eq_finalExp_prod]
  simp only [List.filterMap_nil, List.foldl_nil, Bls.finalExponentiation_eq_pow,
    Bls.Fp12.one_eq_one, one_pow]
  exact Bls.Fp12.isOne_iff.mpr rfl

/-! ## Validity and binding of the outer check -/

/-- The inputs of the outer batch check of cells, as the caller gives them. -/
structure CellBatchInput where
  commitments : Array Bytes48
  cellIndices : Array CellIndex
  cells : Array Cell
  proofs : Array Bytes48

/-- The values of the cells, or no values if some cell does not decode. -/
def decodeCells (cells : Array Cell) : Array CosetEvals :=
  match cells.mapM cellToCosetEvals with
  | .ok evals => evals
  | .error _ => #[]

/-- Cells that decode have their values as their decoding.

It is stated on variable cells, so the kernel never evaluates the decoding. -/
theorem decodeCells_of_ok {cells : Array Cell} {evals : Array CosetEvals}
    (h : cells.mapM cellToCosetEvals = .ok evals) : decodeCells cells = evals := by
  simp only [decodeCells, h]

/-- The inputs that the outer check passes to the core check, which hashes them. -/
def CellBatchInput.toCellBatch (y : CellBatchInput) : CellBatch where
  commitments := (dedupCommitments y.commitments).1
  commitmentIndices := (dedupCommitments y.commitments).2
  cellIndices := y.cellIndices
  cosetsEvals := decodeCells y.cells
  proofs := y.proofs.map KZGProof.mk

/-- The challenge of the batch check of cells. -/
def CellBatch.challenge (x : CellBatch) : Fr :=
  computeVerifyCellKzgProofBatchChallenge x.commitments x.commitmentIndices x.cellIndices
    x.cosetsEvals x.proofs

/-- The error polynomial of a batch, where `c` and `w` give the scalars of the points.

Cell `k` has the scalar of its commitment's bytes and the scalar of its proof's bytes. -/
noncomputable def CellBatch.errorPoly (x : CellBatch) (τ : Fr) (c w : Bytes48 → Fr) : Fr[X] :=
  cellErrorPoly τ (fun i => c x.commitments[i]!.bytes) (fun k => w x.proofs[k]!.bytes)
    x.commitmentIndices x.cellIndices x.cosetsEvals

/-- **The verdict of the outer check, as a root.** -/
theorem verifyCellKzgProofBatch_ok_iff_root
    -- A trusted setup of a secret `τ`.
    {s : TrustedSetup} {τ : Fr}
    -- The setup is well formed for the secret `τ`.
    (hs : s.WellFormed τ)
    -- The inputs of the outer check, and the scalars of commitment and proof bytes.
    (y : CellBatchInput) {c w : Bytes48 → Fr}
    -- Each commitment that decodes gives a point that represents the scalar `c` of its bytes.
    (hC : ∀ k < y.commitments.size, ∀ P, uncompressG1 y.commitments[k]! = .ok P →
      G1.Represents P (c y.commitments[k]!))
    -- Each proof that decodes gives a point that represents the scalar `w` of its bytes.
    (hP : ∀ k < y.proofs.size, ∀ P, uncompressG1 y.proofs[k]! = .ok P →
      G1.Represents P (w y.proofs[k]!))
    -- A verdict.
    {b : Bool}
    -- The outer check returns the verdict `b`.
    (h : verifyCellKzgProofBatch s y.commitments y.cellIndices y.cells y.proofs = .ok b) :
    -- The verdict is true exactly when the challenge is a root of the error polynomial.
    b = true ↔ (y.toCellBatch.errorPoly τ c w).eval y.toCellBatch.challenge = 0 := by
  obtain ⟨-, -, -, -, evals, hev, hI⟩ := verifyCellKzgProofBatch_eq_ok h
  have hx : decodeCells y.cells = evals := decodeCells_of_ok hev
  obtain ⟨⟨G, hG⟩, ⟨Q, hQ⟩⟩ := verifyCellKzgProofBatchImpl_decodes hI
  obtain ⟨-, -, hdmem⟩ := dedupCommitments_spec y.commitments
  obtain ⟨hGsz, hGk⟩ := array_mapM_ok hG
  obtain ⟨hQsz, hQk⟩ := array_mapM_ok hQ
  have hC' : ∀ i < G.size,
      G1.Represents G[i]! ((fun i => c (dedupCommitments y.commitments).1[i]!.bytes) i) := by
    intro i hi
    obtain ⟨k, hk, hkd⟩ := hdmem i (hGsz ▸ hi)
    have hGk' := hGk i (hGsz ▸ hi) hi
    rw [← getElem!_pos _ i (hGsz ▸ hi), ← getElem!_pos G i hi, ← hkd] at hGk'
    -- The kept commitment holds the bytes of input commitment `k`.
    show G1.Represents G[i]! (c (dedupCommitments y.commitments).1[i]!.bytes)
    rw [← hkd]
    exact hC k hk _ hGk'
  have hP' : ∀ k < Q.size, G1.Represents Q[k]!
      ((fun k => w (y.proofs.map KZGProof.mk)[k]!.bytes) k) :=
    fun k hk => by
      show G1.Represents Q[k]! (w (y.proofs.map KZGProof.mk)[k]!.bytes)
      rw [bytes_getElem!_map_mk_proof]
      have hk' : k < y.proofs.size := by simpa [hQsz] using hk
      exact hP k hk' _ (by
        have hQk' := hQk k (hQsz ▸ hk) hk
        rw [← getElem!_pos _ k (hQsz ▸ hk), ← getElem!_pos Q k hk,
          bytes_getElem!_map_mk_proof] at hQk'
        exact hQk')
  have := verifyCellKzgProofBatchImpl_ok_iff_root hs hG hQ hC' hP' hI
  simpa only [CellBatch.errorPoly, CellBatch.challenge, CellBatchInput.toCellBatch, hx] using this

/-- **An accepted batch of cells is valid, or its challenge is a root.** -/
theorem verifyCellKzgProofBatch_valid_or_root
    -- A trusted setup of a secret `τ`.
    {s : TrustedSetup} {τ : Fr}
    -- The setup is well formed for the secret `τ`.
    (hs : s.WellFormed τ)
    -- The inputs of the outer check, and the scalars of commitment and proof bytes.
    (y : CellBatchInput) {c w : Bytes48 → Fr}
    -- Each commitment that decodes gives a point that represents the scalar `c` of its bytes.
    (hC : ∀ k < y.commitments.size, ∀ P, uncompressG1 y.commitments[k]! = .ok P →
      G1.Represents P (c y.commitments[k]!))
    -- Each proof that decodes gives a point that represents the scalar `w` of its bytes.
    (hP : ∀ k < y.proofs.size, ∀ P, uncompressG1 y.proofs[k]! = .ok P →
      G1.Represents P (w y.proofs[k]!))
    -- The outer check accepts.
    (h : verifyCellKzgProofBatch s y.commitments y.cellIndices y.cells y.proofs = .ok true) :
    -- Either every cell `k` is valid for its own commitment.
    (∀ k < y.cells.size,
        -- Its commitment minus its interpolant at `τ` is `w (τ^64 - h^64)`, for its shift `h`.
        c y.commitments[k]! - (cellInterpolant y.cellIndices[k]!
          y.toCellBatch.cosetsEvals[k]!).eval τ =
        w y.proofs[k]! * (τ ^ FIELD_ELEMENTS_PER_CELL -
          cellShift y.cellIndices[k]! ^ FIELD_ELEMENTS_PER_CELL)) ∨
      -- Or the error polynomial of the batch is not zero.
      (y.toCellBatch.errorPoly τ c w ≠ 0 ∧
        -- And the challenge is one of its roots.
        (y.toCellBatch.errorPoly τ c w).eval y.toCellBatch.challenge = 0) := by
  by_cases hzero : y.toCellBatch.errorPoly τ c w = 0
  · obtain ⟨h₁, -, h₃, -⟩ := verifyCellKzgProofBatch_eq_ok h
    obtain ⟨-, hdidx, -⟩ := dedupCommitments_spec y.commitments
    refine Or.inl fun k hk => ?_
    have hv := (cellErrorPoly_eq_zero_iff τ _ _ _ _ _).mp hzero k (by
      simp only [CellBatchInput.toCellBatch]
      omega)
    have hd := (hdidx k (by omega)).2
    simp only [CellBatchInput.toCellBatch, bytes_getElem!_map_mk_proof] at hv ⊢
    rwa [hd] at hv
  · exact Or.inr ⟨hzero, (verifyCellKzgProofBatch_ok_iff_root hs y hC hP h).mp rfl⟩

/-- **Binding of the outer batch check of cells.** -/
theorem verifyCellKzgProofBatch_binding
    -- A model `M` of the target group.
    {GT : Type} [CommMonoid GT] (M : TargetGroup GT)
    -- A trusted setup of a secret `τ`.
    {s : TrustedSetup} {τ : Fr}
    -- The setup is well formed for the secret `τ`.
    (hs : s.WellFormed τ)
    -- The inputs of the outer check, and the scalars of commitment and proof bytes.
    (y : CellBatchInput) {c w : Bytes48 → Fr}
    -- Each commitment that decodes gives a point that represents the scalar `c` of its bytes.
    (hC : ∀ k < y.commitments.size, ∀ P, uncompressG1 y.commitments[k]! = .ok P →
      G1.Represents P (c y.commitments[k]!))
    -- Each proof that decodes gives a point that represents the scalar `w` of its bytes.
    (hP : ∀ k < y.proofs.size, ∀ P, uncompressG1 y.proofs[k]! = .ok P →
      G1.Represents P (w y.proofs[k]!))
    -- The outer check accepts.
    (h : verifyCellKzgProofBatch s y.commitments y.cellIndices y.cells y.proofs = .ok true)
    -- The index `k` is a cell of the batch.
    {k k' : Nat} (hk : k < y.cells.size)
    -- The index `k'` is a cell of the batch.
    (hk' : k' < y.cells.size)
    -- Their commitments have one scalar.
    (hc : c y.commitments[k]! = c y.commitments[k']!)
    -- They have one cell index, and two points `P` and `P'`.
    (hj : y.cellIndices[k]! = y.cellIndices[k']!) {P P' : G1}
    -- The proof of cell `k` decodes to `P`.
    (hPk : uncompressG1 y.proofs[k]! = .ok P)
    -- The proof of cell `k'` decodes to `P'`.
    (hPk' : uncompressG1 y.proofs[k']! = .ok P') :
    -- Either the two cells are equal.
    y.cells[k]! = y.cells[k']! ∨
      -- Or the search on the two cells returns a bilinear strong Diffie-Hellman solution for `τ`.
      (∃ sol, findBsdh M s y.cellIndices[k]! y.toCellBatch.cosetsEvals[k]!
        y.toCellBatch.cosetsEvals[k']! P P' = some sol ∧ IsBsdhSolution M τ sol) ∨
      -- Or the error polynomial of the batch is not zero.
      (y.toCellBatch.errorPoly τ c w ≠ 0 ∧
        -- And the challenge is one of its roots.
        (y.toCellBatch.errorPoly τ c w).eval y.toCellBatch.challenge = 0) := by
  obtain ⟨h₁, h₂, h₃, hci, evals, hev, -⟩ := verifyCellKzgProofBatch_eq_ok h
  have hx : y.toCellBatch.cosetsEvals = evals := decodeCells_of_ok hev
  obtain ⟨hesz, hek⟩ := array_mapM_ok hev
  have hdec := hek k hk (by omega)
  have hdec' := hek k' hk' (by omega)
  rw [← getElem!_pos y.cells k hk, ← getElem!_pos evals k (by omega)] at hdec
  rw [← getElem!_pos y.cells k' hk', ← getElem!_pos evals k' (by omega)] at hdec'
  by_cases hne : y.cells[k]! = y.cells[k']!
  · exact Or.inl hne
  have hne' : evals[k]! ≠ evals[k']! := fun heq =>
    hne (cellToCosetEvals_inj hdec (heq ▸ hdec'))
  rcases verifyCellKzgProofBatch_valid_or_root hs y hC hP h with hall | hroot
  · have hv := hall k hk
    have hv' := hall k' hk'
    rw [← hc, ← hj] at hv'
    rw [hx] at hv hv' ⊢
    exact Or.inr (Or.inl (findBsdh_valid M hs (hci k (by omega)) (size_bytesToBlsFields hdec)
      (size_bytesToBlsFields hdec') hne' (hP k (by omega) P hPk) (hP k' (by omega) P' hPk') hv
      hv'))
  · exact Or.inr (Or.inr hroot)

/-! ## The challenge from a random oracle -/

/-- The game of the batch challenge for the outer check.

The adversary queries the oracle as it likes, then outputs the inputs of the outer check.

The verifier hashes the inputs of the core check that the outer check builds. -/
def cellInputRomExperiment (adversary : OracleComp (CellBatch →ₒ Fr) CellBatchInput) :
    OracleComp (CellBatch →ₒ Fr) (CellBatchInput × Fr) := do
  let y ← adversary
  let r ← liftM ((CellBatch →ₒ Fr).query y.toCellBatch)
  return (y, r)

/-- **The bound for outer batches of at most `n` cells.**

The hash of the batch check is a random oracle on the inputs of the core check.

The adversary makes `q` queries, then outputs the inputs of an outer batch of at most `n` cells.

The event is that the challenge of that batch is a root of its error polynomial, which is not zero.

Its probability is at most `(q + 1) (n - 1) / r`, where `r` is the order of `Fr`.

The event does not ask that the check accepts.

An accepted batch with an invalid cell is in this event, by the theorem on accepted batches.

So the bound also covers such a batch. -/
theorem prEvent_cellInput_root_le (τ : Fr) (c w : Bytes48 → Fr) {n : Nat}
    (adversary : OracleComp (CellBatch →ₒ Fr) CellBatchInput) {q : Nat}
    (hq : OracleComp.IsTotalQueryBound adversary q) :
    Pr{let p ← (simulateQ OracleSpec.randomOracle (cellInputRomExperiment adversary)).run' ∅}[
        p.1.cellIndices.size ≤ n ∧ p.1.toCellBatch.errorPoly τ c w ≠ 0 ∧
        (p.1.toCellBatch.errorPoly τ c w).eval p.2 = 0] ≤
      (q + 1) * ((n - 1 : Nat) / Fr.modulus) := by
  have hq' : OracleComp.IsTotalQueryBound (CellBatchInput.toCellBatch <$> adversary) q := by
    rw [map_eq_bind_pure_comp, ← Nat.add_zero q]
    exact OracleComp.isTotalQueryBound_bind hq fun _ => trivial
  have hexp : batchRomExperiment (CellBatchInput.toCellBatch <$> adversary) =
      Prod.map CellBatchInput.toCellBatch id <$> cellInputRomExperiment adversary := by
    simp [batchRomExperiment, cellInputRomExperiment]
  have h := prEvent_cellErrorPoly_root_le τ (fun x i => c x.commitments[i]!.bytes)
    (fun x k => w x.proofs[k]!.bytes) (n := n) _ hq'
  rw [hexp, simulateQ_map, StateT.run'_map', prEvent_map] at h
  exact h

end EthLib.Cryptography.Kzg
