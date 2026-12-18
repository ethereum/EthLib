module

public import EthLib.Consensus.Proofs.DataAvailability.Column
public import EthLib.Consensus.Proofs.Gossip.Sidecar

/-!
# Proofs: the commitment roots that a valid sidecar binds to the block of its header

A sidecar travels without its block, so its commitments come with a branch.

The branch climbs from the commitments to the body root of the signed header.

Take a body whose root is the body root of the header, and the branch that a full node builds.

Suppose the body and the sidecar have different roots of commitments.

Then a search over the two climbs names two different 64-byte messages with one hash.

So the theorems take no assumption on the hash.

Blob sidecars come from [EIP-4844], and column sidecars from [EIP-7594].

[EIP-4844]: https://eips.ethereum.org/EIPS/eip-4844#consensus-layer-validation
[EIP-7594]: https://eips.ethereum.org/EIPS/eip-7594#specification
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Kzg Networking.Gossip Networking.Gossip.ValidationResult Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {setup : TrustedSetup} {seen : Seen} {store : Store preset}
  {currentTimeMs subnetId : UInt64}
  [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] [NeZero preset.PTC_SIZE.toNat]
  [NeZero preset.MAX_COMMITTEES_PER_SLOT_PQ.toNat]

/-- A valid blob sidecar carries the root of the commitment at its index in a matching body. -/
theorem validateBlobSidecar_accept_body
    -- The fork is Deneb or later and before Fulu, so Deneb or Electra.
    {blobs : .dencun ≤ fork ∧ fork < .fusaka}
    {sidecar : BlobSidecar preset}
    -- The gossip check accepts the blob sidecar.
    (accepted : validateBlobSidecar config checks setup seen store blobs sidecar currentTimeMs
      subnetId = .ok accept)
    {body : BeaconBlockBody preset fork}
    -- Take a body whose root is the body root of the header.
    (rooted : SszType.hashTreeRoot body = .ok sidecar.signedBlockHeader.message.bodyRoot)
    {commitment : KZGCommitment}
    -- The body has a commitment at the index of the sidecar.
    (chosen : (body.blobKzgCommitments ⟨blobs.1, Nat.lt_trans blobs.2 (by decide)⟩).data[
      sidecar.index.toNat]? = some commitment)
    {branch : Vector Bytes32 preset.KZG_COMMITMENT_INCLUSION_PROOF_DEPTH.toNat}
    -- Take the branch that the full node builds for that commitment, as it does at both presets.
    (built : blobKzgCommitmentInclusionProof body sidecar.index.toNat = .ok branch) :
    -- There are a generalized index `gindex` and two roots `leaf` and `other`.
    ∃ (gindex : Nat) (leaf other : Bytes32),
      -- The generalized index of the commitment at the index of the sidecar is `gindex`.
      blobKzgCommitmentGindex preset fork sidecar.index.toNat = .ok gindex ∧
      -- The root of the commitment of the sidecar is `leaf`.
      SszType.hashTreeRoot sidecar.kzgCommitment = .ok leaf ∧
      -- The root of the commitment of the body is `other`.
      SszType.hashTreeRoot commitment = .ok other ∧
      -- That commitment has the root of the sidecar's commitment.
      (leaf = other ∨
        -- Otherwise the search over the two climbs names two messages `a` and `b`.
        ∃ a b, findBranchCollision gindex 0 ⟨leaf.toArray⟩ ⟨other.toArray⟩
          (sidecar.kzgCommitmentInclusionProof.toList.map fun node => ⟨node.toArray⟩)
          (branch.toList.map fun node => ⟨node.toArray⟩) = some (a, b) ∧
        -- Both messages are 64 bytes long.
        a.size = 64 ∧ b.size = 64 ∧
        -- The two messages differ.
        a ≠ b ∧
        -- The two messages have one SHA-256 hash.
        Cryptography.Hash.Sha256.hash a = Cryptography.Hash.Sha256.hash b) :=
  verifyBlobSidecarInclusionProof_body _ (validateBlobSidecar_accept accepted).2.2.1 rooted chosen
    built

/-- A valid column sidecar carries the root of the commitments of a matching body. -/
theorem validateDataColumnSidecar_accept_body
    -- The fork is Fulu or later and before Gloas, so Fulu or a BPO fork.
    {columns : .fusaka ≤ fork ∧ fork < .glamsterdam}
    {sidecar : DataColumnSidecar preset fork}
    -- The gossip check accepts the data column sidecar.
    (accepted : validateDataColumnSidecar config checks setup seen store columns sidecar
      currentTimeMs subnetId = .ok accept)
    {body : BeaconBlockBody preset fork}
    -- Take a body whose root is the body root of the header.
    (rooted : SszType.hashTreeRoot body =
      .ok (sidecar.signedBlockHeader columns.2).message.bodyRoot)
    {branch : Vector Bytes32 preset.KZG_COMMITMENTS_INCLUSION_PROOF_DEPTH.toNat}
    -- Take the branch that the full node builds for the list of commitments of that body.
    (built : blobKzgCommitmentsInclusionProof body = .ok branch) :
    -- There are two roots `leaf` and `other`.
    ∃ (leaf other : Bytes32),
      -- The root of the list of commitments of the sidecar is `leaf`.
      SszType.hashTreeRoot (sidecar.kzgCommitments columns.2) = .ok leaf ∧
      -- The root of the list of commitments of the body is `other`.
      SszType.hashTreeRoot (body.blobKzgCommitments ⟨Nat.le_trans (by decide) columns.1,
        columns.2⟩) = .ok other ∧
      -- That list has the root of the sidecar's list.
      (leaf = other ∨
        -- Otherwise the search over the two climbs names two messages `a` and `b`.
        ∃ a b, findBranchCollision 27 0 ⟨leaf.toArray⟩ ⟨other.toArray⟩
          ((sidecar.kzgCommitmentsInclusionProof columns.2).toList.map fun node => ⟨node.toArray⟩)
          (branch.toList.map fun node => ⟨node.toArray⟩) = some (a, b) ∧
        -- Both messages are 64 bytes long.
        a.size = 64 ∧ b.size = 64 ∧
        -- The two messages differ.
        a ≠ b ∧
        -- The two messages have one SHA-256 hash.
        Cryptography.Hash.Sha256.hash a = Cryptography.Hash.Sha256.hash b) :=
  verifyDataColumnSidecarInclusionProof_body columns.1 columns.2
    (validateDataColumnSidecar_accept accepted).2.2.1 rooted built

end EthLib.Consensus
