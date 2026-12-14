module

public import EthLib.Serialization.Proofs.Ssz.Merkle.Multiproof
public import EthLib.Serialization.Proofs.Ssz.Merkle.CommitmentTree
import EthLib.Serialization.Proofs.Ssz.Merkle.ClaimChecks

/-! The conditions for accepting a multiproof, missing the root or refusing malformed input. -/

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

/-- A multiproof returns false exactly when all nodes have 32 bytes and rebuild another root.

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
  obtain ⟨_, _, _, _, built⟩ := calculateMultiMerkleRootUnchecked_shape ok
  -- Supplied nodes have the checked width and each computed parent is a SHA-256 digest.
  apply wrong
  refine Cryptography.Merkle.rebuild_go_induction sszNodeHash
    (fun _ n => n.size = bytesPerChunk) ?_ (fun _ a b _ _ _ => combine_size a b) _ 0 _ built
  intro e member
  rcases List.mem_append.mp (List.of_mem_zip member).2 with leaf | node
  · exact leafWidths _ leaf
  · exact proofWidths _ node

/-- Two width checks in sequence report the first wrong width in the joined list. -/
private theorem checkChunks_pair_error_iff (leaves proof : List Bytes) (fault : Err) :
    (do checkChunks leaves; checkChunks proof) = .error fault ↔
      ∃ node, (leaves ++ proof).find? (fun n => n.size != bytesPerChunk) = some node ∧
        .count bytesPerChunk node.size = fault := by
  induction leaves with
  | nil =>
    induction proof with
    | nil => simp [checkChunks, bind, Except.bind]
    | cons head rest ih =>
      by_cases good : head.size = bytesPerChunk <;>
        simp_all [checkChunks, checkChunk_eq, bind, Except.bind]
  | cons head rest ih =>
    by_cases good : head.size = bytesPerChunk <;>
      simp_all [checkChunks, checkChunk_eq, bind, Except.bind]

/-- A multiproof reports the first failure of the leaf count, indices, proof length or widths.

The width check reads all leaves before any helper. -/
theorem verifyMerkleMultiproof_eq_error_iff {leaves proof : List Bytes}
    {indices : List Nat} {root : Bytes} {fault : Err} :
    verifyMerkleMultiproof leaves proof indices root = .error fault ↔
      if leaves.length ≠ indices.length then .leafCount indices.length leaves.length = fault
      else match getHelperIndices indices with
        | .error e => e = fault
        | .ok helpers =>
          if proof.length ≠ helpers.length then .proofLength helpers.length proof.length = fault
          else ∃ node, (leaves ++ proof).find? (fun n => n.size != bytesPerChunk) = some node ∧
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
        rw [← checkChunks_pair_error_iff]
        cases hl : checkChunks leaves <;> cases hp : checkChunks proof <;>
          simp [verifyMerkleMultiproof, calculateMultiMerkleRoot, ok, hl, hp, bind, Except.bind,
            pure, Except.pure]
  · simp [verifyMerkleMultiproof, calculateMultiMerkleRoot, calculateMultiMerkleRootUnchecked,
      count, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- The index checks can fail only for the shape of the request. -/
private theorem getHelperIndices_ne_proofIncomplete (indices : List Nat) :
    getHelperIndices indices ≠ .error .proofIncomplete := by
  -- Each path check rejects a bad index or a nested claim, or continues to the next claim.
  have paths (rest : List Nat) : rejectClaimPaths indices rest ≠ .error .proofIncomplete := by
    induction rest with
    | nil => simp [rejectClaimPaths]
    | cons claim rest ih =>
      rw [rejectClaimPaths_cons]
      repeat' split
      all_goals simp [ih]
  have valid : rejectRelated indices ≠ .error .proofIncomplete := by
    rw [rejectRelated_eq]
    split
    · simp
    split
    · simp
    exact paths indices
  cases checked : rejectRelated indices <;>
    simp_all [getHelperIndices, claimPositions, bind, Except.bind, pure, Except.pure]

/-- No multiproof can report an incomplete reconstruction, even with malformed inputs. -/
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
