module

public import EthLib.Serialization.Proofs.Ssz.Merkle.Multiproof
public import EthLib.Serialization.Proofs.Ssz.Merkle.CommitmentTree
import EthLib.Serialization.Proofs.Ssz.Merkle.ClaimChecks

/-! When a multiproof is accepted, answers false, or refuses its input, and with which error. -/

@[expose] public section

namespace EthLib.Serialization.Ssz

/-- Acceptance validates every node width and reconstructs exactly the expected root. -/
theorem verifyMerkleMultiproof_eq_true_iff (leaves proof : List Bytes)
    (indices : List Nat) (root : Bytes) :
    verifyMerkleMultiproof leaves proof indices root = .ok true ↔
      (∀ node ∈ leaves, node.size = bytesPerChunk) ∧
      (∀ node ∈ proof, node.size = bytesPerChunk) ∧
      calculateMultiMerkleRootUnchecked leaves proof indices = .ok root := by
  -- Reconstruction runs first, then the claimed and helper widths, then the comparison.
  simp only [verifyMerkleMultiproof, calculateMultiMerkleRoot, ← checkChunks_ok_iff]
  cases calculateMultiMerkleRootUnchecked leaves proof indices <;> cases checkChunks leaves <;>
    cases checkChunks proof <;>
    simp_all [Bind.bind, Except.bind, pure, Except.pure]

/-- A multiproof answers false exactly when its 32-byte leaves and helpers rebuild another root.

The expected root itself can have any width. -/
theorem verifyMerkleMultiproof_eq_false_iff {leaves proof : List Bytes}
    {indices : List Nat} {root : Bytes} :
    verifyMerkleMultiproof leaves proof indices root = .ok false ↔
      (∀ node ∈ leaves, node.size = bytesPerChunk) ∧
      (∀ node ∈ proof, node.size = bytesPerChunk) ∧
      ∃ rebuilt, calculateMultiMerkleRootUnchecked leaves proof indices = .ok rebuilt ∧
        rebuilt ≠ root := by
  simp only [verifyMerkleMultiproof, calculateMultiMerkleRoot, ← checkChunks_ok_iff]
  cases calculateMultiMerkleRootUnchecked leaves proof indices <;> cases checkChunks leaves <;>
    cases checkChunks proof <;>
    simp [bind, Except.bind, pure, Except.pure, beq_eq_false_iff_ne]

/-- A multiproof root rebuilt from 32-byte nodes is 32 bytes wide. -/
theorem calculateMultiMerkleRootUnchecked_size {leaves proof : List Bytes} {indices : List Nat}
    {root : Bytes} (built : calculateMultiMerkleRootUnchecked leaves proof indices = .ok root)
    (leafWidths : ∀ n ∈ leaves, n.size = bytesPerChunk)
    (proofWidths : ∀ n ∈ proof, n.size = bytesPerChunk) : root.size = bytesPerChunk := by
  obtain ⟨_, _, _, _, rebuilt⟩ := calculateMultiMerkleRootUnchecked_shape built
  -- Supplied nodes have the checked width and each computed parent is a SHA-256 digest.
  refine Cryptography.Merkle.rebuild_go_induction sszNodeHash
    (fun _ n => n.size = bytesPerChunk) ?_ (fun _ a b _ _ _ => combine_size a b) _ 0 _ rebuilt
  intro e member
  rcases List.mem_append.mp (List.of_mem_zip member).2 with leaf | node
  · exact leafWidths _ leaf
  · exact proofWidths _ node

/-- With valid counts, indices and nodes, an expected root of the wrong width gives false. -/
theorem verifyMerkleMultiproof_eq_false_of_root_size_ne {leaves proof : List Bytes}
    {indices helpers : List Nat} {root : Bytes}
    (valid : getHelperIndices indices = .ok helpers) (count : leaves.length = indices.length)
    (length : proof.length = helpers.length) (leafWidths : ∀ n ∈ leaves, n.size = bytesPerChunk)
    (proofWidths : ∀ n ∈ proof, n.size = bytesPerChunk) (wrong : root.size ≠ bytesPerChunk) :
    verifyMerkleMultiproof leaves proof indices root = .ok false := by
  obtain ⟨rebuilt, ok⟩ := calculateMultiMerkleRootUnchecked_complete valid count length
  refine verifyMerkleMultiproof_eq_false_iff.mpr ⟨leafWidths, proofWidths, rebuilt, ok, ?_⟩
  rintro rfl
  exact wrong (calculateMultiMerkleRootUnchecked_size ok leafWidths proofWidths)

/-- A multiproof reports the first failure of the leaf count, indices, proof length or widths. -/
theorem verifyMerkleMultiproof_eq_error_iff
    -- Fix the leaves, the proof nodes, the claimed indices, the root and the error.
    {leaves proof : List Bytes}
    {indices : List Nat} {root : Bytes} {fault : Err} :
    -- The multiproof check fails with `fault` exactly when the case below holds.
    verifyMerkleMultiproof leaves proof indices root = .error fault ↔
      -- When the leaf count differs from the index count, `fault` is the leaf count error.
      if leaves.length ≠ indices.length then .leafCount indices.length leaves.length = fault
      else match getHelperIndices indices with
        -- Otherwise, when the helper indices fail, `fault` is their error.
        | .error e => e = fault
        | .ok helpers =>
          -- Otherwise, when the proof and helper counts differ, `fault` is the proof length error.
          if proof.length ≠ helpers.length then .proofLength helpers.length proof.length = fault
          -- Otherwise some node is not one chunk, searched in all leaves before the proof nodes.
          else ∃ node, (leaves ++ proof).find? (fun n => n.size != bytesPerChunk) = some node ∧
            -- And `fault` is the width error of the first such node.
            .count bytesPerChunk node.size = fault := by
  by_cases count : leaves.length = indices.length
  · -- Every index check precedes the proof length check.
    cases valid : rejectRelated indices with
    | error e =>
      simp [verifyMerkleMultiproof, calculateMultiMerkleRoot, calculateMultiMerkleRootUnchecked,
        count, getHelperIndices, claimPositions, valid, bind, Except.bind]
    | ok u =>
      have built := getHelperIndices_of_rejectRelated valid
      simp only [count, ne_eq, not_true_eq_false, ↓reduceIte, built, List.length_map]
      split
      · next wrong =>
        simp [verifyMerkleMultiproof, calculateMultiMerkleRoot, calculateMultiMerkleRootUnchecked,
          count, claimPositions_ok valid, wrong, bind, Except.bind, throw, throwThe,
          MonadExceptOf.throw]
      · next right =>
        -- With one node per claim and helper, reconstruction cannot fail.
        obtain ⟨rebuilt, ok⟩ := calculateMultiMerkleRootUnchecked_complete built count
          (by simpa using right)
        rw [← checkChunks_eq_error_iff, checkChunks_append]
        cases hl : checkChunks leaves <;> cases hp : checkChunks proof <;>
          simp [verifyMerkleMultiproof, calculateMultiMerkleRoot, ok, hl, hp, bind, Except.bind,
            pure, Except.pure]
  · simp [verifyMerkleMultiproof, calculateMultiMerkleRoot, calculateMultiMerkleRootUnchecked,
      count, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- The verifier never reports an incomplete reconstruction, even on malformed input. -/
theorem verifyMerkleMultiproof_ne_proofIncomplete (leaves proof : List Bytes)
    (indices : List Nat) (root : Bytes) :
    verifyMerkleMultiproof leaves proof indices root ≠ .error .proofIncomplete := by
  rw [Ne, verifyMerkleMultiproof_eq_error_iff]
  cases built : getHelperIndices indices with
  | error e =>
    have ne : e ≠ .proofIncomplete := fun same =>
      getHelperIndices_ne_proofIncomplete indices (same ▸ built)
    simp [ne]
  | ok helpers => split <;> simp

end EthLib.Serialization.Ssz
