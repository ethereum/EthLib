module

public import EthLib.Consensus.DataAvailability.Blob
public import EthLib.Consensus.Proofs.Containers.Block
public import EthLib.Consensus.Proofs.Containers.Misc
public import EthLib.Serialization.Proofs.Ssz.Typed.Basic
import EthLib.Serialization.Proofs.Ssz.Typed.Bounds
public import EthLib.Serialization.Proofs.Ssz.Typed.Collections
public import EthLib.Serialization.Proofs.Ssz.Typed.Container
public import EthLib.Serialization.Proofs.Ssz.Merkle.Branch
public import EthLib.Serialization.Proofs.Ssz.Typed.Gindex
public import EthLib.Serialization.Proofs.Ssz.Codec.PathValues
public import EthLib.Serialization.Proofs.Ssz.Typed.ForkKind
import EthLib.Base.Proofs.Bytes
import EthLib.Base.Proofs.Uint64

/-!
# Proofs: the blob sidecars

Two sidecars whose branches verify for one blob of one block carry one commitment root.

Every sidecar built from a block passes the inclusion check.

For both presets, a block gives sidecars exactly when it has enough commitments and proofs.

The limit of a request is the exact product of the most blocks and the most blobs of a block.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

-- Each container has distinct field names, and converts to and from its fields.
--
-- So its bytes decode back to it.
instance {preset : Preset} [NeZero preset.KZG_COMMITMENT_INCLUSION_PROOF_DEPTH.toNat] :
    LawfulSszType (BlobSidecar preset) :=
  .container ⟨rfl, by simp, by decide⟩ (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType BlobIdentifier := .container (by decide) (fun _ => rfl) (fun _ => rfl)

/-- The limit of a request is the exact product of the most blocks and the most blobs of a block. -/
theorem computeMaxRequestBlobSidecars_eq {config : Config} {fork : Fork} :
    computeMaxRequestBlobSidecars config fork =
      config.MAX_REQUEST_BLOCKS_DENEB.toNat * (maxBlobSidecarsPerBlock config fork).toNat :=
  rfl

/-- The checked 64-bit product gives `c` exactly when the limit is below `2^64` and equals `c`. -/
theorem mulChecked_eq_ok_iff_computeMaxRequestBlobSidecars {config : Config} {fork : Fork}
    {c : UInt64} :
    Uint64.mulChecked config.MAX_REQUEST_BLOCKS_DENEB (maxBlobSidecarsPerBlock config fork) =
        .ok c ↔
      computeMaxRequestBlobSidecars config fork < 2 ^ 64 ∧
        c.toNat = computeMaxRequestBlobSidecars config fork :=
  Uint64.mulChecked_ok_iff

/-- Two sidecars that verify for one blob index and one body root have one commitment root. -/
theorem verifyBlobSidecarInclusionProof_binding {preset : Preset} {fork : Fork}
    {first second : BlobSidecar preset}
    -- The two sidecars have one blob index.
    (sameIndex : first.index = second.index)
    -- The headers of the two sidecars have one body root.
    (sameRoot :
      first.signedBlockHeader.message.bodyRoot = second.signedBlockHeader.message.bodyRoot)
    -- The inclusion check accepts the first sidecar.
    (firstValid : verifyBlobSidecarInclusionProof preset fork first = true)
    -- The inclusion check accepts the second sidecar.
    (secondValid : verifyBlobSidecarInclusionProof preset fork second = true) :
    -- Both climbs follow one `index`, and the commitment of the first sidecar has the root `leaf`.
    ∃ leaf other index, SszType.hashTreeRoot first.kzgCommitment = .ok leaf ∧
      -- That of the second sidecar has the root `other`.
      SszType.hashTreeRoot second.kzgCommitment = .ok other ∧
      -- The two commitment roots are equal.
      (leaf = other ∨
        -- Otherwise the first climb hashes some message `a`.
        ∃ a ∈ branchMessages index 0 ⟨leaf.toArray⟩
          (first.kzgCommitmentInclusionProof.toList.map fun node => ⟨node.toArray⟩),
        -- And the second climb hashes some message `b`.
        ∃ b ∈ branchMessages index 0 ⟨other.toArray⟩
          (second.kzgCommitmentInclusionProof.toList.map fun node => ⟨node.toArray⟩),
          -- The two messages are of 64 bytes each.
          a.size = 64 ∧ b.size = 64 ∧
          -- The two messages differ.
          a ≠ b ∧
          -- They have one SHA-256 output.
          Cryptography.Hash.Sha256.hash a = Cryptography.Hash.Sha256.hash b) := by
  unfold verifyBlobSidecarInclusionProof at firstValid secondValid
  rw [← sameIndex] at secondValid
  cases gindex : blobKzgCommitmentGindex preset fork first.index.toNat with
  | error fault => simp [gindex] at firstValid
  | ok g =>
    cases leafRoot : SszType.hashTreeRoot first.kzgCommitment with
    | error fault => simp [gindex, leafRoot] at firstValid
    | ok leaf =>
      cases otherRoot : SszType.hashTreeRoot second.kzgCommitment with
      | error fault => simp [gindex, otherRoot] at secondValid
      | ok other =>
        cases subtree : getSubtreeIndex g with
        | error fault => simp [gindex, leafRoot, subtree] at firstValid
        | ok index =>
          simp only [gindex, leafRoot, subtree] at firstValid
          simp only [gindex, otherRoot, subtree, ← sameRoot] at secondValid
          exact ⟨leaf, other, index, rfl, rfl, isValidMerkleBranch_binding firstValid secondValid⟩

section Inclusion

open Cryptography.Kzg

variable {preset : Preset} {fork : Fork}

/-- From Deneb to Fulu, the commitments are field 11 of a body of 12 or 13 fields.

The Deneb and Electra beacon chain specifications give these fields, §Modified containers. -/
private theorem body_desc (deneb : .dencun ≤ fork ∧ fork < .glamsterdam) :
    (BeaconBlockBody.names fork).idxOf? "blob_kzg_commitments" = some 11 ∧
      ∃ fields, SszType.desc (BeaconBlockBody preset fork) =
          .container (BeaconBlockBody.names fork) fields ∧
        (fields.length = 12 ∨ fields.length = 13) ∧
        fields[11]? = some (SszType.desc (BlobKZGCommitments preset fork)) := by
  obtain ⟨low, high⟩ := deneb
  cases fork <;>
    first
    | exact absurd low (by decide)
    | exact absurd high (by decide)
    | exact ⟨rfl, _, rfl, by first | exact .inl rfl | exact .inr rfl, rfl⟩

/-- From Deneb to Fulu, the commitments are field 11 of the value of a body.

The Deneb and Electra beacon chain specifications give these fields, §Modified containers. -/
private theorem body_values (deneb : .dencun ≤ fork ∧ fork < .glamsterdam)
    (body : BeaconBlockBody preset fork) :
    ∃ values, SszType.toValue body = .seq values ∧
      values[11]? = some (SszType.toValue (body.blobKzgCommitments deneb)) := by
  obtain ⟨low, high⟩ := deneb
  cases fork <;>
    first | exact absurd low (by decide) | exact absurd high (by decide) | exact ⟨_, rfl, rfl⟩

/-- Before Gloas, the commitments of a block form a list bounded by the preset. -/
private theorem commitments_desc (beforeGloas : fork < .glamsterdam) :
    SszType.desc (BlobKZGCommitments preset fork) =
      .list (SszType.desc KZGCommitment) preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat := by
  simp [SszType.desc, not_switch_of_lt beforeGloas]

/-- Before Gloas, the commitments of a block are sized, since the preset bounds their count. -/
theorem BlobKZGCommitments.sized_of_lt (beforeGloas : fork < .glamsterdam)
    (commitments : BlobKZGCommitments preset fork) : SszType.Sized commitments := by
  apply SszType.sized_of_countsBounded
  rw [commitments_desc beforeGloas]
  simp only [Desc.countsBounded, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨Nat.lt_of_lt_of_le (UInt64.toNat_lt _) (by decide), rfl⟩

/-- Field 11 of a container of 12 or 13 fields is leaf 11 of a tree of 16 leaves. -/
private theorem resolveStep_field_eleven {fields : List Desc} {names : List String} {field : Desc}
    (named : names.idxOf? "blob_kzg_commitments" = some 11)
    (count : fields.length = 12 ∨ fields.length = 13) (chosen : fields[11]? = some field) :
    (Desc.container names fields).resolveStep (.field "blob_kzg_commitments")
      = .ok (27, some field) := by
  have leaves : nextPow2 fields.length = 16 := by
    rcases count with count | count <;> rw [count] <;> simp [nextPow2, depthFor, Nat.ceilDiv]
  simp [Desc.resolveStep, Desc.resolveChild, Desc.chunkPosition, Desc.elementType, fieldType,
    fieldOrdinal, Desc.chunkCount, named, chosen, leaves, Bind.bind, Except.bind, Pure.pure,
    Except.pure]

/-- From Deneb to the forks before Gloas, the commitments of a body are node 27 of its tree.

This holds for every preset.

They are field 11, so node `16 + 11`.

The Deneb and Electra beacon chain specifications give the fields, §Modified containers. -/
theorem blobKzgCommitmentsField_gindex (deneb : .dencun ≤ fork ∧ fork < .glamsterdam) :
    SszType.getGeneralizedIndex (BeaconBlockBody preset fork)
      [.field "blob_kzg_commitments"] = .ok 27 := by
  obtain ⟨position, fields, desc, count, chosen⟩ := body_desc (preset := preset) deneb
  unfold SszType.getGeneralizedIndex
  rw [desc]
  exact getGeneralizedIndex_step (resolveStep_field_eleven position count chosen)
    (getGeneralizedIndex_nil _) (gindexConcat_root_right (by decide))

/-- Element `index` of a list of 32-byte composite elements is leaf `index` below the length. -/
private theorem getGeneralizedIndex_listElement {element : Desc} {limit index : Nat}
    (composite : element.isBasic = false) (inside : index < limit) :
    getGeneralizedIndex (.list element limit) [.position index] =
      .ok (2 * nextPow2 limit + index) := by
  have resolved : (Desc.list element limit).resolveStep (.position index) =
      .ok (2 * nextPow2 limit + index, some element) := by
    rw [resolveStep_list element limit index inside, Desc.itemLength_composite composite]
    have nodes : (limit * bytesPerChunk).ceilDiv bytesPerChunk = limit := by
      unfold Nat.ceilDiv bytesPerChunk; omega
    have position : index * bytesPerChunk / bytesPerChunk = index := by
      unfold bytesPerChunk; omega
    rw [nodes, position, gindexConcat_mixed_leaf inside]
    rfl
  exact getGeneralizedIndex_step resolved (getGeneralizedIndex_nil element)
    (gindexConcat_root_right (by unfold nextPow2; have := Nat.two_pow_pos (depthFor limit); omega))

/-- From Deneb to Fulu, the generalized index of a commitment of a body.

The list is field 11 of 16 leaves, so node 27 of the body.

The Deneb and Electra beacon chain specifications give the fields, §Modified containers.

Below it, one level passes the length of the list.

The list has as many leaves as the least power of two at or above its limit. -/
theorem blobKzgCommitmentGindex_eq (deneb : .dencun ≤ fork ∧ fork < .glamsterdam) {index : Nat}
    (inside : index < preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat) :
    blobKzgCommitmentGindex preset fork index =
      .ok (27 * (2 * nextPow2 preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat) + index) := by
  obtain ⟨named, fields, desc, count, chosen⟩ := body_desc (preset := preset) deneb
  rw [commitments_desc deneb.2] at chosen
  unfold blobKzgCommitmentGindex SszType.getGeneralizedIndex
  rw [desc]
  refine getGeneralizedIndex_step (resolveStep_field_eleven named count chosen)
    (getGeneralizedIndex_listElement rfl inside) ?_
  have wide := Nat.two_pow_pos (depthFor preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat)
  rw [gindexConcat_eq (by decide) (by unfold nextPow2; omega)]
  have room := le_two_pow_depthFor preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat
  have depth : Nat.log2 (2 * nextPow2 preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat + index) =
      depthFor preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat + 1 := by
    apply (Nat.log2_eq_iff (by unfold nextPow2; omega)).mpr
    simp only [nextPow2, Nat.pow_succ]
    constructor <;> omega
  rw [depth]
  congr 1
  simp only [nextPow2, Nat.pow_succ]
  omega

/-- Both presets allow 4096 commitments in a block, with proofs of depth 17.

The Deneb beacon chain specification sets 4096, §Presets, Execution.

The Deneb networking specification sets 17, §Presets.

The minimal Deneb preset sets the same values. -/
private theorem named_limits (named : preset = .mainnet ∨ preset = .minimal) :
    preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat = 2 ^ 12 ∧
      preset.KZG_COMMITMENT_INCLUSION_PROOF_DEPTH.toNat = 17 := by
  rcases named with rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- The depth of the inclusion proof is the one the specification derives from the body type.

It is the depth of the commitment list in the body, plus one level for the length of the list.

Then it adds the base-2 logarithm of the most commitments, rounded up.

This holds from Deneb to the forks before Gloas, for both presets. -/
theorem kzgCommitmentInclusionProofDepth_eq (named : preset = .mainnet ∨ preset = .minimal)
    (deneb : .dencun ≤ fork ∧ fork < .glamsterdam) :
    ∃ gindex, SszType.getGeneralizedIndex (BeaconBlockBody preset fork)
        [.field "blob_kzg_commitments"] = .ok gindex ∧
      preset.KZG_COMMITMENT_INCLUSION_PROOF_DEPTH.toNat =
        Nat.log2 gindex + 1 + depthFor preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat := by
  refine ⟨27, blobKzgCommitmentsField_gindex deneb, ?_⟩
  · rw [named_limits named |>.1, named_limits named |>.2, depthFor_pow]
    decide

/-- From Deneb to Fulu, every commitment of a body sits at the depth of the inclusion proof.

This holds for every index below the most commitments of a block, for both presets. -/
theorem blobKzgCommitmentGindex_depth (named : preset = .mainnet ∨ preset = .minimal)
    (deneb : .dencun ≤ fork ∧ fork < .glamsterdam) {index : Nat}
    (inside : index < preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat) :
    ∃ gindex, blobKzgCommitmentGindex preset fork index = .ok gindex ∧
      Nat.log2 gindex = preset.KZG_COMMITMENT_INCLUSION_PROOF_DEPTH.toNat := by
  refine ⟨_, blobKzgCommitmentGindex_eq deneb inside, ?_⟩
  have room := le_two_pow_depthFor preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat
  have depth :
      Nat.log2 (27 * (2 * nextPow2 preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat) + index) =
        depthFor preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat + 5 := by
    apply (Nat.log2_eq_iff (by unfold nextPow2; omega)).mpr
    simp only [nextPow2, Nat.pow_succ]
    constructor <;> omega
  rw [depth, named_limits named |>.1, named_limits named |>.2, depthFor_pow]

/-- The signed header of a block carries the root of its body and the signature of the block.

Its other fields are those of the block. -/
theorem signedHeader_eq_ok_iff {signed : SignedBeaconBlock preset fork}
    {header : SignedBeaconBlockHeader} :
    -- The signed header of the block is `header` exactly when the two facts below hold.
    signed.signedHeader = .ok header ↔
      -- The body of the block has the body root of `header` as its root.
      SszType.hashTreeRoot signed.message.body = .ok header.message.bodyRoot ∧
        -- The message has the other fields of the block, and the signature is that of the block.
        header =
          { message :=
              { slot := signed.message.slot
                proposerIndex := signed.message.proposerIndex
                parentRoot := signed.message.parentRoot
                stateRoot := signed.message.stateRoot
                bodyRoot := header.message.bodyRoot }
            signature := signed.signature } := by
  unfold SignedBeaconBlock.signedHeader
  cases rooted : SszType.hashTreeRoot signed.message.body with
  | error e => simp [bind, Except.bind]
  | ok bodyRoot =>
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq]
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, eq⟩
      exact eq.symm

variable [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] [NeZero preset.PTC_SIZE.toNat]

/-- The generic branch of commitment `index` of a body climbs from its root to that of the body. -/
private theorem inclusion_branch
    -- The fork is Deneb or later and before Gloas.
    (deneb : .dencun ≤ fork ∧ fork < .glamsterdam)
    {body : BeaconBlockBody preset fork} {index : Nat} {commitment : KZGCommitment}
    -- The commitment is the one at the index in the body.
    (chosen : (body.blobKzgCommitments deneb).data[index]? = some commitment) :
    -- The index has a generalized index in the body, and the commitment and the body have roots.
    ∃ gindex leaf root nodes, blobKzgCommitmentGindex preset fork index = .ok gindex ∧
      SszType.hashTreeRoot commitment = .ok leaf ∧ SszType.hashTreeRoot body = .ok root ∧
      -- The generic proof builder gives the branch `nodes` for that generalized index.
      buildProof (SszType.desc (BeaconBlockBody preset fork)) (SszType.toValue body) gindex =
        .ok (nodes.map fun node => ⟨node.toArray⟩) ∧
      -- The branch climbs from the root of the commitment to the body root.
      isValidMerkleBranch leaf nodes (Nat.log2 gindex) (gindex % 2 ^ Nat.log2 gindex) root =
        true := by
  have inside : index < preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat :=
    Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp (by simpa using chosen)).1
      ((body.blobKzgCommitments deneb).size_le deneb.2)
  obtain ⟨position, fields, desc, count, field⟩ := body_desc (preset := preset) deneb
  obtain ⟨values, valued, commitments⟩ := body_values deneb body
  obtain ⟨leaf, rooted⟩ := SszType.hashTreeRoot_total (SszType.AlwaysSized.sized commitment)
  -- The commitment is the node that the path names in the tree of the body.
  have element : PathSelects (SszType.desc (BlobKZGCommitments preset fork))
      (SszType.toValue (body.blobKzgCommitments deneb)) [.position index] ⟨leaf.toArray⟩ := by
    have fits := LawfulSszType.fits (body.blobKzgCommitments deneb)
    rw [commitments_desc deneb.2] at fits ⊢
    -- The preset bounds the count of commitments below 2^256.
    have count : ((body.blobKzgCommitments deneb).data.toList.map SszType.toValue).length
        < 2 ^ 256 := by
      simpa using Nat.lt_of_le_of_lt ((body.blobKzgCommitments deneb).size_le deneb.2)
        (Nat.lt_of_lt_of_le (UInt64.toNat_lt _) (by decide))
    exact PathSelects.listElement fits count rfl (by simp [SszType.toValue, chosen])
      (PathSelects.root (SszType.hashTreeRoot_ok_iff.mp rooted))
  have selects : PathSelects (SszType.desc (BeaconBlockBody preset fork))
      (SszType.toValue body) [.field "blob_kzg_commitments", .position index]
      ⟨leaf.toArray⟩ := by
    have sound := LawfulSszType.wellFormed (α := BeaconBlockBody preset fork)
    have fits := LawfulSszType.fits body
    -- Before Gloas the preset bounds every count of the body.
    have sized : CommitmentSized _ _ := BeaconBlockBody.sized_of_lt deneb.2 body
    rw [desc] at sound fits sized ⊢
    rw [valued] at fits sized ⊢
    exact PathSelects.containerField sound fits sized position field commitments element
  obtain ⟨gindex, located, read⟩ := selects.reads
  have named : blobKzgCommitmentGindex preset fork index = .ok gindex := by
    unfold blobKzgCommitmentGindex SszType.getGeneralizedIndex
    exact located
  have deep : 2 ≤ gindex := by
    rw [blobKzgCommitmentGindex_eq deneb inside] at named
    cases named
    unfold nextPow2
    have := Nat.two_pow_pos (depthFor preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat)
    omega
  obtain ⟨root, nodes, bodyRoot, proved, valid⟩ :=
    SszType.buildProof_isValidMerkleBranch body (BeaconBlockBody.sized_of_lt deneb.2 body) deep read
  exact ⟨gindex, leaf, root, nodes, named, rooted, bodyRoot, proved, valid⟩

/-- Nodes of 32 bytes convert back to the vectors they came from. -/
theorem mapM_toChunk (nodes : List Bytes32) :
    (nodes.map fun node => ⟨node.toArray⟩).mapM toChunk = .ok nodes := by
  induction nodes with
  | nil => rfl
  | cons node rest ih => exact Base.mapM_cons_ok.mpr ⟨node, rest, toChunk_ok_iff.mpr rfl, ih, rfl⟩

/-- A built inclusion proof climbs from its commitment to the root of the body. -/
theorem blobKzgCommitmentInclusionProof_valid
    -- The fork is Deneb or later and before Gloas.
    (deneb : .dencun ≤ fork ∧ fork < .glamsterdam)
    {body : BeaconBlockBody preset fork} {index : Nat} {commitment : KZGCommitment}
    -- The commitment is the one at the index in the body.
    (chosen : (body.blobKzgCommitments deneb).data[index]? = some commitment)
    {branch : Vector Bytes32 preset.KZG_COMMITMENT_INCLUSION_PROOF_DEPTH.toNat}
    -- The inclusion proof built for that index is `branch`.
    (built : blobKzgCommitmentInclusionProof body index = .ok branch) :
    -- The index has a generalized index in the body, and the commitment and the body have roots.
    ∃ gindex leaf root, blobKzgCommitmentGindex preset fork index = .ok gindex ∧
      SszType.hashTreeRoot commitment = .ok leaf ∧ SszType.hashTreeRoot body = .ok root ∧
      -- The level of the generalized index is the depth of the inclusion proof.
      Nat.log2 gindex = preset.KZG_COMMITMENT_INCLUSION_PROOF_DEPTH.toNat ∧
      -- The proof climbs at that depth and at the index within its level to the body root.
      isValidMerkleBranch leaf branch.toList preset.KZG_COMMITMENT_INCLUSION_PROOF_DEPTH.toNat
        (gindex % 2 ^ Nat.log2 gindex) root = true := by
  obtain ⟨gindex, leaf, root, nodes, named, rooted, bodyRoot, proved, valid⟩ :=
    inclusion_branch deneb chosen
  -- The built proof is the branch that the generic construction gives.
  unfold blobKzgCommitmentInclusionProof at built
  simp only [named, proved, mapM_toChunk, bind, Except.bind] at built
  -- The branch holds the nodes, so it has their number.
  have listed : branch.toList = nodes := by
    have same := congrArg Array.toList (Base.exactArray_eq_ok_iff.mp built)
    exact same
  have length : nodes.length = preset.KZG_COMMITMENT_INCLUSION_PROOF_DEPTH.toNat := by
    rw [← listed, Vector.length_toList]
  have depth : Nat.log2 gindex = preset.KZG_COMMITMENT_INCLUSION_PROOF_DEPTH.toNat := by
    have := (Bool.and_eq_true_iff.mp valid).1
    simp only [beq_iff_eq] at this
    omega
  refine ⟨gindex, leaf, root, named, rooted, bodyRoot, depth, ?_⟩
  rw [listed, ← depth]
  exact valid

/-- For both presets, the inclusion proof of every commitment of a body is built. -/
theorem blobKzgCommitmentInclusionProof_ok (named : preset = .mainnet ∨ preset = .minimal)
    (deneb : .dencun ≤ fork ∧ fork < .glamsterdam) {body : BeaconBlockBody preset fork}
    {index : Nat} {commitment : KZGCommitment}
    (chosen : (body.blobKzgCommitments deneb).data[index]? = some commitment) :
    ∃ branch, blobKzgCommitmentInclusionProof body index = .ok branch := by
  have inside : index < preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat :=
    Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp (by simpa using chosen)).1
      ((body.blobKzgCommitments deneb).size_le deneb.2)
  obtain ⟨gindex, _, _, nodes, located, _, _, proved, valid⟩ := inclusion_branch deneb chosen
  obtain ⟨other, located', depth⟩ := blobKzgCommitmentGindex_depth named deneb inside
  rw [located] at located'
  cases located'
  have length : nodes.length = preset.KZG_COMMITMENT_INCLUSION_PROOF_DEPTH.toNat := by
    have := (Bool.and_eq_true_iff.mp valid).1
    simp only [beq_iff_eq] at this
    omega
  unfold blobKzgCommitmentInclusionProof
  simp only [located, proved, mapM_toChunk, bind, Except.bind]
  exact ⟨_, Base.exactArray_of_size_eq _ (by simpa using length)⟩

/-- Every sidecar built from a signed block passes the inclusion check of its commitment.

This holds from Deneb to the forks before Gloas, for every preset. -/
theorem getBlobSidecars_verify (deneb : .dencun ≤ fork ∧ fork < .glamsterdam)
    {signed : SignedBeaconBlock preset fork} {blobs : List Blob} {proofs : List KZGProof}
    {sidecars : List (BlobSidecar preset)}
    (made : getBlobSidecars deneb signed blobs proofs = .ok sidecars) :
    ∀ sidecar ∈ sidecars, verifyBlobSidecarInclusionProof preset fork sidecar = true := by
  unfold getBlobSidecars at made
  obtain ⟨header, headed, mapped⟩ := Base.bind_ok_iff.mp made
  intro sidecar member
  obtain ⟨⟨blob, index⟩, _, step⟩ := Base.mapM_ok_mem mapped sidecar member
  cases chosen : (signed.message.body.blobKzgCommitments deneb).data[index]? with
  | none => simp [chosen, throw, throwThe, MonadExceptOf.throw] at step
  | some commitment =>
  cases proven : proofs[index]? with
  | none => simp [chosen, proven, throw, throwThe, MonadExceptOf.throw] at step
  | some proof =>
  cases built : blobKzgCommitmentInclusionProof signed.message.body index with
  | error fault => simp [chosen, proven, built, bind, Except.bind] at step
  | ok branch =>
  simp only [chosen, proven, built, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at step
  subst step
  obtain ⟨gindex, leaf, root, named, rooted, bodyRoot, depth, valid⟩ :=
    blobKzgCommitmentInclusionProof_valid deneb chosen built
  -- The header names the root of the body.
  unfold SignedBeaconBlock.signedHeader at headed
  simp only [bodyRoot, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at headed
  subst headed
  have small : index < 2 ^ 64 :=
    Nat.lt_trans (List.getElem?_eq_some_iff.mp (by simpa using chosen)).1
      (Nat.lt_of_le_of_lt ((signed.message.body.blobKzgCommitments deneb).size_le deneb.2)
        (UInt64.toNat_lt _))
  have positive : 1 ≤ gindex := getGeneralizedIndex_positive _ _ _ named
  have below : getSubtreeIndex gindex = .ok (gindex % 2 ^ Nat.log2 gindex) := by
    simp [getSubtreeIndex, gindexDepth, gindexBelow, Nat.not_lt.mpr positive, bind,
      Except.bind, pure, Except.pure]
  unfold verifyBlobSidecarInclusionProof
  simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' small, named, rooted, below]
  exact valid

/-- Before Gloas, every signed block has a signed header. -/
private theorem signedHeader_exists_ok_of_lt (beforeGloas : fork < .glamsterdam)
    (signed : SignedBeaconBlock preset fork) :
    ∃ header, signed.signedHeader = .ok header := by
  obtain ⟨root, rooted⟩ :=
    SszType.hashTreeRoot_total (BeaconBlockBody.sized_of_lt beforeGloas signed.message.body)
  exact ⟨⟨⟨signed.message.slot, signed.message.proposerIndex, signed.message.parentRoot,
    signed.message.stateRoot, root⟩, signed.signature⟩,
    signedHeader_eq_ok_iff.mpr ⟨rooted, rfl⟩⟩

/-- For both presets, a signed block gives one sidecar per blob. -/
theorem getBlobSidecars_ok
    -- The preset is mainnet or minimal.
    (named : preset = .mainnet ∨ preset = .minimal)
    -- The fork is Deneb or later and before Gloas.
    (deneb : .dencun ≤ fork ∧ fork < .glamsterdam)
    -- A signed block, the blobs and their proofs.
    {signed : SignedBeaconBlock preset fork}
    {blobs : List Blob} {proofs : List KZGProof}
    -- The block holds a commitment for each blob.
    (enoughCommitments :
      blobs.length ≤ (signed.message.body.blobKzgCommitments deneb).data.size)
    -- The list of proofs holds a proof for each blob.
    (enoughProofs : blobs.length ≤ proofs.length) :
    -- The builder succeeds with a list of sidecars.
    ∃ sidecars, getBlobSidecars deneb signed blobs proofs = .ok sidecars ∧
      -- There are as many sidecars as blobs.
      sidecars.length = blobs.length := by
  obtain ⟨_, headed⟩ := signedHeader_exists_ok_of_lt deneb.2 signed
  have mapped : ∀ {f : Blob × Nat → Except Err (BlobSidecar preset)},
      (∀ x ∈ blobs.zipIdx, ∃ y, f x = .ok y) →
      ∃ ys, blobs.zipIdx.mapM f = .ok ys ∧ ys.length = blobs.length := fun each => by
    obtain ⟨ys, made⟩ := Base.mapM_exists_ok each
    exact ⟨ys, made, by rw [Base.mapM_ok_length made, List.length_zipIdx]⟩
  unfold getBlobSidecars
  rw [headed]
  apply mapped
  rintro ⟨blob, index⟩ member
  have inside := (List.mem_zipIdx member).2.1
  simp only [Nat.zero_add] at inside
  have chosen : (signed.message.body.blobKzgCommitments deneb).data[index]? =
      some (signed.message.body.blobKzgCommitments deneb).data[index] :=
    Array.getElem?_eq_getElem (by omega)
  have proven : proofs[index]? = some proofs[index] := List.getElem?_eq_getElem (by omega)
  obtain ⟨branch, built⟩ := blobKzgCommitmentInclusionProof_ok named deneb chosen
  simp only [chosen, proven, built, bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl⟩

omit [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] [NeZero preset.PTC_SIZE.toNat] in
/-- A successful build had a commitment and a proof for blob `i`, and gave its sidecar index `i`. -/
private theorem getBlobSidecars_ok_getElem (deneb : .dencun ≤ fork ∧ fork < .glamsterdam)
    {signed : SignedBeaconBlock preset fork} {blobs : List Blob} {proofs : List KZGProof}
    {sidecars : List (BlobSidecar preset)}
    (made : getBlobSidecars deneb signed blobs proofs = .ok sidecars)
    (i : Nat) (inside : i < blobs.length) :
    i < (signed.message.body.blobKzgCommitments deneb).data.size ∧ i < proofs.length ∧
      ∃ sidecar, sidecars[i]? = some sidecar ∧ sidecar.index = i.toUInt64 := by
  unfold getBlobSidecars at made
  obtain ⟨header, -, mapped⟩ := Base.bind_ok_iff.mp made
  have length : sidecars.length = blobs.length := by
    rw [Base.mapM_ok_length mapped, List.length_zipIdx]
  have step := Base.mapM_ok_getElem mapped i (by simpa using inside)
  simp only [List.getElem_zipIdx, Nat.zero_add] at step
  cases chosen : (signed.message.body.blobKzgCommitments deneb).data[i]? with
  | none => simp [chosen, throw, throwThe, MonadExceptOf.throw] at step
  | some commitment =>
  cases proven : proofs[i]? with
  | none => simp [chosen, proven, throw, throwThe, MonadExceptOf.throw] at step
  | some proof =>
  cases built : blobKzgCommitmentInclusionProof signed.message.body i with
  | error fault => simp [chosen, proven, built, bind, Except.bind] at step
  | ok branch =>
  simp only [chosen, proven, built, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at step
  refine ⟨(Array.getElem?_eq_some_iff.mp chosen).1, (List.getElem?_eq_some_iff.mp proven).1,
    _, List.getElem?_eq_getElem (by omega), ?_⟩
  rw [← step]

omit [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] [NeZero preset.PTC_SIZE.toNat] in
/-- A successful build had a commitment and a proof for each blob.

This holds from Deneb to the forks before Gloas, for every preset. -/
theorem getBlobSidecars_length_le_of_ok (deneb : .dencun ≤ fork ∧ fork < .glamsterdam)
    {signed : SignedBeaconBlock preset fork} {blobs : List Blob} {proofs : List KZGProof}
    {sidecars : List (BlobSidecar preset)}
    (made : getBlobSidecars deneb signed blobs proofs = .ok sidecars) :
    blobs.length ≤ (signed.message.body.blobKzgCommitments deneb).data.size ∧
      blobs.length ≤ proofs.length := by
  cases blobs with
  | nil => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | cons blob rest =>
    obtain ⟨commitment, proof, -⟩ := getBlobSidecars_ok_getElem deneb made rest.length (by simp)
    simp only [List.length_cons]
    exact ⟨commitment, proof⟩

omit [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] [NeZero preset.PTC_SIZE.toNat] in
/-- Sidecar `i` of a successful build has index `i`. -/
theorem getBlobSidecars_index (deneb : .dencun ≤ fork ∧ fork < .glamsterdam)
    {signed : SignedBeaconBlock preset fork} {blobs : List Blob} {proofs : List KZGProof}
    {sidecars : List (BlobSidecar preset)}
    (made : getBlobSidecars deneb signed blobs proofs = .ok sidecars)
    (i : Nat) (inside : i < sidecars.length) :
    sidecars[i].index = i.toUInt64 := by
  have length : sidecars.length = blobs.length := by
    unfold getBlobSidecars at made
    obtain ⟨_, -, mapped⟩ := Base.bind_ok_iff.mp made
    rw [Base.mapM_ok_length mapped, List.length_zipIdx]
  obtain ⟨-, -, sidecar, found, indexed⟩ := getBlobSidecars_ok_getElem deneb made i (by omega)
  rw [List.getElem?_eq_getElem inside, Option.some.injEq] at found
  rw [found, indexed]

/-- Too few commitments or proofs give a count error. -/
theorem getBlobSidecars_error_count
    -- The preset is mainnet or minimal.
    (named : preset = .mainnet ∨ preset = .minimal)
    -- The fork is Deneb or later and before Gloas.
    (deneb : .dencun ≤ fork ∧ fork < .glamsterdam)
    -- A signed block, the blobs and their proofs.
    {signed : SignedBeaconBlock preset fork}
    {blobs : List Blob} {proofs : List KZGProof}
    -- The block holds fewer commitments, or the list fewer proofs, than there are blobs.
    (short : min (signed.message.body.blobKzgCommitments deneb).data.size proofs.length <
      blobs.length) :
    -- The error carries the count of the blobs and the smaller of the two other counts.
    getBlobSidecars deneb signed blobs proofs =
      .error (.count blobs.length
        (min (signed.message.body.blobKzgCommitments deneb).data.size proofs.length)) := by
  let commitments := (signed.message.body.blobKzgCommitments deneb).data
  let cutoff := min commitments.size proofs.length
  change cutoff < blobs.length at short
  change getBlobSidecars deneb signed blobs proofs = .error (.count blobs.length cutoff)
  obtain ⟨_, headed⟩ := signedHeader_exists_ok_of_lt deneb.2 signed
  unfold getBlobSidecars
  rw [headed]
  -- Every blob before the cutoff has a commitment and a proof, and the blob at it lacks one.
  apply Base.mapM_eq_error_of_getElem (i := cutoff) (by simpa using short)
  · intro index inside
    simp only [List.getElem_zipIdx, Nat.zero_add]
    have inCommitments := Nat.lt_of_lt_of_le inside (Nat.min_le_left commitments.size proofs.length)
    have inProofs := Nat.lt_of_lt_of_le inside (Nat.min_le_right commitments.size proofs.length)
    have chosen : (signed.message.body.blobKzgCommitments deneb).data[index]? =
        some commitments[index] :=
      Array.getElem?_eq_getElem inCommitments
    have proven : proofs[index]? = some proofs[index] := List.getElem?_eq_getElem inProofs
    obtain ⟨branch, built⟩ := blobKzgCommitmentInclusionProof_ok named deneb chosen
    simp only [chosen, proven, built, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl⟩
  · simp only [List.getElem_zipIdx, Nat.zero_add]
    by_cases commitmentsFirst : commitments.size ≤ proofs.length
    · have atCommitments : cutoff = commitments.size := Nat.min_eq_left commitmentsFirst
      have missing : (signed.message.body.blobKzgCommitments deneb).data[cutoff]? = none :=
        Array.getElem?_eq_none (Nat.le_of_eq atCommitments.symm)
      simp only [missing]
      rw [atCommitments]
      rfl
    · have fewerProofs : proofs.length < commitments.size := Nat.lt_of_not_ge commitmentsFirst
      have atProofs : cutoff = proofs.length := Nat.min_eq_right (Nat.le_of_lt fewerProofs)
      have inside : cutoff < commitments.size := by rw [atProofs]; exact fewerProofs
      have chosen : (signed.message.body.blobKzgCommitments deneb).data[cutoff]? =
          some commitments[cutoff] := Array.getElem?_eq_getElem inside
      have missing : proofs[cutoff]? = none :=
        List.getElem?_eq_none (Nat.le_of_eq atProofs.symm)
      simp only [chosen, missing]
      rw [atProofs]
      rfl

/-- For both presets, a build succeeds exactly when each blob has a commitment and a proof. -/
theorem getBlobSidecars_exists_ok_iff (named : preset = .mainnet ∨ preset = .minimal)
    (deneb : .dencun ≤ fork ∧ fork < .glamsterdam) {signed : SignedBeaconBlock preset fork}
    {blobs : List Blob} {proofs : List KZGProof} :
    (∃ sidecars, getBlobSidecars deneb signed blobs proofs = .ok sidecars) ↔
      blobs.length ≤ (signed.message.body.blobKzgCommitments deneb).data.size ∧
        blobs.length ≤ proofs.length := by
  constructor
  · rintro ⟨_, made⟩
    exact getBlobSidecars_length_le_of_ok deneb made
  · rintro ⟨enoughCommitments, enoughProofs⟩
    obtain ⟨sidecars, made, -⟩ := getBlobSidecars_ok named deneb enoughCommitments enoughProofs
    exact ⟨sidecars, made⟩

/-- The builder returns no sidecars when given no blobs. -/
theorem getBlobSidecars_nil (deneb : .dencun ≤ fork ∧ fork < .glamsterdam)
    (signed : SignedBeaconBlock preset fork) (proofs : List KZGProof) :
    getBlobSidecars deneb signed [] proofs = .ok [] := by
  obtain ⟨_, headed⟩ := signedHeader_exists_ok_of_lt deneb.2 signed
  unfold getBlobSidecars
  rw [headed]
  rfl

/-- The list of commitments of a body is node 27 of its tree, with a branch to the body root. -/
theorem blobKzgCommitments_branch
    -- The fork is Deneb or later and before Gloas, for every preset.
    (deneb : .dencun ≤ fork ∧ fork < .glamsterdam)
    (body : BeaconBlockBody preset fork) :
    -- Some nodes of 32 bytes join the root of the list to the root of the body.
    ∃ (leaf root : Bytes32) (nodes : List Bytes32),
      -- The list of commitments has the root `leaf`.
      SszType.hashTreeRoot (body.blobKzgCommitments deneb) = .ok leaf ∧
      -- The body has the root `root`.
      SszType.hashTreeRoot body = .ok root ∧
      -- The branch that the full node builds for node 27 is `nodes`.
      buildProof (SszType.desc (BeaconBlockBody preset fork)) (SszType.toValue body) 27 =
        .ok (nodes.map fun node => ⟨node.toArray⟩) ∧
      -- That branch climbs from the list at node 27 to the root of the body.
      isValidMerkleBranch leaf nodes (Nat.log2 27) (27 % 2 ^ Nat.log2 27) root = true := by
  obtain ⟨position, fields, desc, count, field⟩ := body_desc (preset := preset) deneb
  obtain ⟨values, valued, commitments⟩ := body_values deneb body
  -- Before Gloas the preset bounds every count of the body.
  have bodySized := BeaconBlockBody.sized_of_lt deneb.2 body
  obtain ⟨leaf, rooted⟩ := SszType.hashTreeRoot_total
    (BlobKZGCommitments.sized_of_lt deneb.2 (body.blobKzgCommitments deneb))
  -- The list of commitments is the node that its field names in the tree of the body.
  have selects : PathSelects (SszType.desc (BeaconBlockBody preset fork))
      (SszType.toValue body) [.field "blob_kzg_commitments"] ⟨leaf.toArray⟩ := by
    have sound := LawfulSszType.wellFormed (α := BeaconBlockBody preset fork)
    have fits := LawfulSszType.fits body
    have sized : CommitmentSized _ _ := bodySized
    rw [desc] at sound fits sized ⊢
    rw [valued] at fits sized ⊢
    exact PathSelects.containerField sound fits sized position field commitments
      (PathSelects.root (SszType.hashTreeRoot_ok_iff.mp rooted))
  obtain ⟨gindex, located, read⟩ := selects.reads
  have same : gindex = 27 := by
    have named := blobKzgCommitmentsField_gindex (preset := preset) deneb
    unfold SszType.getGeneralizedIndex at named
    rw [named] at located
    exact (Except.ok.inj located).symm
  subst same
  obtain ⟨root, nodes, bodyRoot, built, valid⟩ :=
    SszType.buildProof_isValidMerkleBranch body bodySized (by decide) read
  exact ⟨leaf, root, nodes, rooted, bodyRoot, built, valid⟩

/-- A sidecar whose inclusion check passes carries the root of the commitment at its index. -/
theorem verifyBlobSidecarInclusionProof_body
    -- The fork is Deneb or later, and before Gloas.
    (deneb : .dencun ≤ fork ∧ fork < .glamsterdam)
    {sidecar : BlobSidecar preset}
    -- The inclusion check accepts the sidecar.
    (valid : verifyBlobSidecarInclusionProof preset fork sidecar = true)
    {body : BeaconBlockBody preset fork}
    -- Take a body whose root is the body root of the header.
    (rooted : SszType.hashTreeRoot body = .ok sidecar.signedBlockHeader.message.bodyRoot)
    {commitment : KZGCommitment}
    -- The body has the commitment `commitment` at the sidecar's index.
    (chosen : (body.blobKzgCommitments deneb).data[sidecar.index.toNat]? = some commitment)
    {branch : Vector Bytes32 preset.KZG_COMMITMENT_INCLUSION_PROOF_DEPTH.toNat}
    -- The full node builds the branch `branch` for that commitment, at either preset.
    (built : blobKzgCommitmentInclusionProof body sidecar.index.toNat = .ok branch) :
    -- Some generalized index and two commitment roots exist.
    ∃ (gindex : Nat) (leaf other : Bytes32),
      -- The commitment at the sidecar's index has the generalized index `gindex` in the body.
      blobKzgCommitmentGindex preset fork sidecar.index.toNat = .ok gindex ∧
      -- The commitment of the sidecar has the root `leaf`.
      SszType.hashTreeRoot sidecar.kzgCommitment = .ok leaf ∧
      -- The commitment of the body has the root `other`.
      SszType.hashTreeRoot commitment = .ok other ∧
      -- That commitment has the root of the sidecar's commitment.
      (leaf = other ∨
        -- Otherwise the search over both climbs names two messages `a` and `b`.
        ∃ a b, findBranchCollision gindex 0 ⟨leaf.toArray⟩ ⟨other.toArray⟩
          (sidecar.kzgCommitmentInclusionProof.toList.map fun node => ⟨node.toArray⟩)
          (branch.toList.map fun node => ⟨node.toArray⟩) = some (a, b) ∧
        -- The two messages are of 64 bytes each.
        a.size = 64 ∧ b.size = 64 ∧
        -- The two messages differ.
        a ≠ b ∧
        -- They have one SHA-256 output.
        Cryptography.Hash.Sha256.hash a = Cryptography.Hash.Sha256.hash b) := by
  obtain ⟨gindex, other, root, located, otherRooted, bodyRoot, depth, honest⟩ :=
    blobKzgCommitmentInclusionProof_valid deneb chosen built
  rw [rooted] at bodyRoot
  cases bodyRoot
  obtain ⟨leaf, leafRooted⟩ :=
    SszType.hashTreeRoot_total (SszType.AlwaysSized.sized sidecar.kzgCommitment)
  have inside : sidecar.index.toNat < preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat :=
    Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp (by simpa using chosen)).1
      ((body.blobKzgCommitments deneb).size_le deneb.2)
  have deep : 2 ≤ gindex := by
    have explicit := located
    rw [blobKzgCommitmentGindex_eq deneb inside] at explicit
    cases explicit
    unfold nextPow2
    have := Nat.two_pow_pos (depthFor preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat)
    omega
  have below : getSubtreeIndex gindex = .ok (gindex % 2 ^ Nat.log2 gindex) := by
    simp [getSubtreeIndex, gindexDepth, gindexBelow, Nat.not_lt.mpr (by omega : 1 ≤ gindex),
      bind, Except.bind, pure, Except.pure]
  -- The sidecar's branch and the built branch climb at one depth and index to one root.
  unfold verifyBlobSidecarInclusionProof at valid
  simp only [located, leafRooted, below] at valid
  rw [depth] at valid honest
  exact ⟨gindex, leaf, other, located, leafRooted, otherRooted,
    isValidMerkleBranch_findBranchCollision deep depth valid honest⟩

end Inclusion


/-- The fixed SSZ byte width of a blob sidecar. -/
def blobSidecarSize (preset : Preset) : Nat :=
  131384 + 32 * preset.KZG_COMMITMENT_INCLUSION_PROOF_DEPTH.toNat

/-- Every blob sidecar has one fixed SSZ byte width. -/
theorem blobSidecar_fixedSize (preset : Preset) :
    (SszType.desc (BlobSidecar preset)).fixedSize = some (blobSidecarSize preset) := by
  simp [blobSidecarSize, SszType.desc, Desc.fixedSize, SszFields.descs, Desc.fieldsFixedSize,
    Desc.uint64,
    EthLib.Cryptography.Kzg.Constants.BYTES_PER_BLOB,
    EthLib.Cryptography.Kzg.Constants.BYTES_PER_FIELD_ELEMENT,
    EthLib.Cryptography.Kzg.Constants.FIELD_ELEMENTS_PER_BLOB]
  omega

/-- Every blob sidecar serializes to its fixed SSZ byte width. -/
theorem blobSidecar_serialize_exists (preset : Preset)
    [NeZero preset.KZG_COMMITMENT_INCLUSION_PROOF_DEPTH.toNat]
    -- The fixed sidecar width fits in the 32-bit SSZ offset space.
    (small : blobSidecarSize preset < 2 ^ 32)
    (sidecar : BlobSidecar preset) :
    -- Some byte array is the SSZ encoding of the sidecar, with the fixed width.
    ∃ bytes, SszType.serialize sidecar = .ok bytes ∧ bytes.size = blobSidecarSize preset := by
  obtain ⟨bytes, wrote⟩ := SszType.serialize_exists_ok_of_maxSize sidecar
    (bounds_of_fixedSize _ (blobSidecar_fixedSize preset)).2 small
  exact ⟨bytes, wrote, SszType.serialize_size (blobSidecar_fixedSize preset) wrote⟩

/-- A list of blob sidecars serializes chunk by chunk to the exact multiple of the fixed width. -/
theorem blobSidecars_serialize_exists (preset : Preset)
    [NeZero preset.KZG_COMMITMENT_INCLUSION_PROOF_DEPTH.toNat]
    -- The fixed sidecar width fits in the 32-bit SSZ offset space.
    (small : blobSidecarSize preset < 2 ^ 32)
    (sidecars : List (BlobSidecar preset)) :
    -- Some list of chunks encodes the sidecars one by one.
    ∃ chunks : List ByteArray,
      -- One serialized chunk per sidecar.
      chunks.length = sidecars.length ∧
      -- Each chunk serializes its sidecar to the fixed width.
      (∀ pair ∈ sidecars.zip chunks,
        SszType.serialize pair.1 = .ok pair.2 ∧ pair.2.size = blobSidecarSize preset) ∧
      -- The total byte count is the fixed width times the number of sidecars.
      (chunks.map ByteArray.size).sum = blobSidecarSize preset * sidecars.length := by
  induction sidecars with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons head rest ih =>
    obtain ⟨chunks, count, each, total⟩ := ih
    obtain ⟨bytes, wrote, sized⟩ := blobSidecar_serialize_exists preset small head
    refine ⟨bytes :: chunks, by simp [count], ?_, ?_⟩
    · intro pair mem
      simp only [List.zip_cons_cons, List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact ⟨wrote, sized⟩
      · exact each pair mem
    · simp only [List.map_cons, List.sum_cons, sized, total, List.length_cons, Nat.mul_succ]
      omega

/-- On mainnet, every blob sidecar is 131,928 bytes. -/
theorem blobSidecarSize_mainnet : blobSidecarSize Preset.mainnet = 131928 := rfl

/-- On mainnet, a full by-range blob sidecar response has an exact byte count. -/
theorem blobSidecarSize_mul_maxRequest_mainnet (fork : Fork) :
    blobSidecarSize Preset.mainnet * computeMaxRequestBlobSidecars Config.mainnet fork =
      if Fork.pectra ≤ fork then 151981056 else 101320704 := by
  simp [blobSidecarSize_mainnet, computeMaxRequestBlobSidecars, maxBlobSidecarsPerBlock,
    Config.mainnet]
  split <;> rfl

end EthLib.Consensus
