module

public import EthLib.Consensus.DataAvailability.Column

/-!
# Proofs: the shape check of a column sidecar

The check passes exactly when each of its conditions holds, at every fork.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

/-- The shape check of a sidecar passes exactly when the following hold.

Its index names a column, and it answers to one or more commitments.

From Gloas they are the commitments given with it, which gossip takes from the bid of its block.

Before Gloas their count stays within the blob limit at the epoch of the slot of its header.

It has one cell and one proof for each commitment. -/
theorem verifyDataColumnSidecar_eq_true_iff {preset : Preset} {config : Config} {fork : Fork}
    {sidecar : DataColumnSidecar preset fork}
    {bidCommitments : Since .glamsterdam fork (BlobKZGCommitments preset fork)} :
    verifyDataColumnSidecar preset config sidecar bidCommitments = true ↔
      sidecar.index < preset.NUMBER_OF_COLUMNS ∧
        (sidecar.commitments bidCommitments).data.size ≠ 0 ∧
        (∀ beforeGloas : fork < .glamsterdam,
          (sidecar.commitments bidCommitments).data.size ≤
            (config.getBlobParameters (computeEpochAtSlot preset
              (sidecar.signedBlockHeader beforeGloas).message.slot)).maxBlobsPerBlock.toNat) ∧
        sidecar.column.data.size = (sidecar.commitments bidCommitments).data.size ∧
        sidecar.kzgProofs.data.size = (sidecar.commitments bidCommitments).data.size := by
  by_cases beforeGloas : fork < .glamsterdam
  · simp only [verifyDataColumnSidecar, dite_eq_left beforeGloas, Bool.and_eq_true,
      decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq]
    constructor
    · rintro ⟨⟨⟨⟨index, nonzero⟩, limit⟩, column⟩, proofs⟩
      exact ⟨index, nonzero, fun _ => limit, column, by omega⟩
    · rintro ⟨index, nonzero, limit, column, proofs⟩
      exact ⟨⟨⟨⟨index, nonzero⟩, limit beforeGloas⟩, column⟩, by omega⟩
  · simp only [verifyDataColumnSidecar, dite_eq_right beforeGloas, Bool.and_eq_true,
      decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq, and_true]
    constructor
    · rintro ⟨⟨⟨index, nonzero⟩, column⟩, proofs⟩
      exact ⟨index, nonzero, fun before => absurd before beforeGloas, column, by omega⟩
    · rintro ⟨index, nonzero, -, column, proofs⟩
      exact ⟨⟨⟨index, nonzero⟩, column⟩, by omega⟩

end EthLib.Consensus
