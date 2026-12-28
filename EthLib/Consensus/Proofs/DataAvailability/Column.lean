module

public import EthLib.Consensus.DataAvailability.Column
public import EthLib.Consensus.Proofs.DataAvailability.ColumnShape
public import EthLib.Consensus.Proofs.Containers.Block
public import EthLib.Consensus.Proofs.DataAvailability.Blob
public import EthLib.Consensus.Proofs.ForkSchedule
public import EthLib.Serialization.Proofs.Ssz.Typed.ForkKind
public import EthLib.Serialization.Proofs.Ssz.Typed.Since
public import EthLib.Cryptography.Proofs.Kzg.RecoveryRoundTrip
public import EthLib.Cryptography.Proofs.Kzg.PeerDasColumnGames
import EthLib.Base.Proofs.Bytes
import EthLib.Base.Proofs.Except
import EthLib.Base.Proofs.Uint64
import EthLib.Serialization.Proofs.Ssz.Typed.Bounds

/-!
# Proofs: the data column sidecars

Each container has distinct field names, and converts to and from its fields.

So its bytes decode back to it.

It also bounds the size of a sidecar, checks inclusion and builds the sidecars of a block.

It relates the proof check to the batch check of a column.

It shows that a gossip group ID decodes to exactly the group that mints it.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

instance : NeZero Cryptography.Kzg.Constants.BYTES_PER_CELL := ⟨by decide⟩

/-- The field names of a sidecar are distinct at every fork. -/
theorem DataColumnSidecar.names_nodup {fork : Fork} : (DataColumnSidecar.names fork).Nodup := by
  have all : (["index", "column", "kzg_commitments", "kzg_proofs", "signed_block_header",
      "kzg_commitments_inclusion_proof", "slot", "beacon_block_root"] : List String).Nodup := by
    decide
  refine all.sublist ?_
  unfold DataColumnSidecar.names
  exact ((((List.Sublist.refl ["index", "column"]).append (untilNames_sublist _)).append
    (List.Sublist.refl _)).append (untilNames_sublist _)).append (sinceNames_sublist _)

instance {preset : Preset} {fork : Fork}
    [NeZero preset.KZG_COMMITMENTS_INCLUSION_PROOF_DEPTH.toNat] :
    LawfulSszType (DataColumnSidecar preset fork) :=
  .container
    ⟨by
      by_cases before : fork < Fork.glamsterdam
      · simp [DataColumnSidecar.names, sinceNames, untilNames, SszFields.descs, before,
          not_glamsterdam_le before]
      · simp [DataColumnSidecar.names, sinceNames, untilNames, SszFields.descs, before,
          not_lt_glamsterdam before],
     by simp [DataColumnSidecar.names],
     DataColumnSidecar.names_nodup⟩
    (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType MatrixEntry := .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance {preset : Preset} : LawfulSszType (DataColumnsByRootIdentifier preset) :=
  .container ⟨rfl, by simp, by decide⟩ (fun _ => rfl) (fun _ => rfl)

/-- Two lists of commitments whose branches verify for one body root have one root. -/
theorem verifyKzgCommitmentsInclusionProof_binding {preset : Preset} {fork : Fork}
    -- Two lists of blob commitments, each with a branch of the depth of the inclusion proof.
    {first second : BlobKZGCommitments preset fork}
    {firstBranch secondBranch : Vector Bytes32 preset.KZG_COMMITMENTS_INCLUSION_PROOF_DEPTH.toNat}
    -- The root of a block body.
    {bodyRoot : Root}
    -- The first branch climbs from the first list to the body root.
    (firstValid : verifyKzgCommitmentsInclusionProof preset first firstBranch bodyRoot = true)
    -- The second branch climbs from the second list to the same body root.
    (secondValid : verifyKzgCommitmentsInclusionProof preset second secondBranch bodyRoot = true) :
    -- Both climbs start at one position `index`, and the first list has the root `leaf`.
    ∃ leaf other index, SszType.hashTreeRoot first = .ok leaf ∧
      -- The second list has the root `other`.
      SszType.hashTreeRoot second = .ok other ∧
      -- The two roots are equal.
      (leaf = other ∨
        -- Otherwise the first climb hashes some message `a`.
        ∃ a ∈ branchMessages index 0 ⟨leaf.toArray⟩
          (firstBranch.toList.map fun node => ⟨node.toArray⟩),
        -- And the second climb hashes some message `b`.
        ∃ b ∈ branchMessages index 0 ⟨other.toArray⟩
          (secondBranch.toList.map fun node => ⟨node.toArray⟩),
          -- The first message is a pair of 32-byte nodes.
          a.size = 64 ∧
          -- The second message is a pair of 32-byte nodes.
          b.size = 64 ∧
          -- The two messages differ.
          a ≠ b ∧
          -- They have one SHA-256 output.
          Cryptography.Hash.Sha256.hash a = Cryptography.Hash.Sha256.hash b) := by
  unfold verifyKzgCommitmentsInclusionProof at firstValid secondValid
  cases gindex : blobKzgCommitmentsGindex preset fork with
  | error fault => simp [gindex] at firstValid
  | ok g =>
    cases leafRoot : SszType.hashTreeRoot first with
    | error fault => simp [gindex, leafRoot] at firstValid
    | ok leaf =>
      cases otherRoot : SszType.hashTreeRoot second with
      | error fault => simp [gindex, otherRoot] at secondValid
      | ok other =>
        cases subtree : getSubtreeIndex g with
        | error fault => simp [gindex, leafRoot, subtree] at firstValid
        | ok index =>
          simp only [gindex, leafRoot, subtree] at firstValid
          simp only [gindex, otherRoot, subtree] at secondValid
          exact ⟨leaf, other, index, rfl, rfl, isValidMerkleBranch_binding firstValid secondValid⟩

/-- Two sidecars that verify for one body root carry one root of commitments. -/
theorem verifyDataColumnSidecarInclusionProof_binding {preset : Preset} {fork : Fork}
    -- The fork is before Gloas, and the sidecars carry their commitments and a signed header.
    {beforeGloas : fork < .glamsterdam} {first second : DataColumnSidecar preset fork}
    -- The headers of the two sidecars name one body root.
    (sameRoot : (first.signedBlockHeader beforeGloas).message.bodyRoot =
      (second.signedBlockHeader beforeGloas).message.bodyRoot)
    -- The branch of the first sidecar climbs from its commitments to its body root.
    (firstValid : verifyDataColumnSidecarInclusionProof preset beforeGloas first = true)
    -- The branch of the second sidecar climbs from its commitments to its body root.
    (secondValid : verifyDataColumnSidecarInclusionProof preset beforeGloas second = true) :
    -- Both climbs start at one position `index`, and the first list has the root `leaf`.
    ∃ leaf other index, SszType.hashTreeRoot (first.kzgCommitments beforeGloas) = .ok leaf ∧
      -- The second list has the root `other`.
      SszType.hashTreeRoot (second.kzgCommitments beforeGloas) = .ok other ∧
      -- The two roots are equal.
      (leaf = other ∨
        -- Otherwise the first climb hashes some message `a`.
        ∃ a ∈ branchMessages index 0 ⟨leaf.toArray⟩
          ((first.kzgCommitmentsInclusionProof beforeGloas).toList.map
            fun node => ⟨node.toArray⟩),
        -- And the second climb hashes some message `b`.
        ∃ b ∈ branchMessages index 0 ⟨other.toArray⟩
          ((second.kzgCommitmentsInclusionProof beforeGloas).toList.map
            fun node => ⟨node.toArray⟩),
          -- The first message is a pair of 32-byte nodes.
          a.size = 64 ∧
          -- The second message is a pair of 32-byte nodes.
          b.size = 64 ∧
          -- The two messages differ.
          a ≠ b ∧
          -- They have one SHA-256 output.
          Cryptography.Hash.Sha256.hash a = Cryptography.Hash.Sha256.hash b) := by
  unfold verifyDataColumnSidecarInclusionProof at firstValid secondValid
  rw [sameRoot] at firstValid
  exact verifyKzgCommitmentsInclusionProof_binding firstValid secondValid

/-- Two partial headers that verify for one body root carry one root of commitments. -/
theorem verifyPartialDataColumnHeaderInclusionProof_binding {preset : Preset} {fork : Fork}
    -- Two headers of partial sidecars, each with commitments, a branch and a signed header.
    {first second : PartialDataColumnHeader preset fork}
    -- The signed headers of the two name one body root.
    (sameRoot : first.signedBlockHeader.message.bodyRoot =
      second.signedBlockHeader.message.bodyRoot)
    -- The branch of the first header climbs from its commitments to its body root.
    (firstValid : verifyPartialDataColumnHeaderInclusionProof preset first = true)
    -- The branch of the second header climbs from its commitments to its body root.
    (secondValid : verifyPartialDataColumnHeaderInclusionProof preset second = true) :
    -- Both climbs start at one position `index`, and the first list has the root `leaf`.
    ∃ leaf other index, SszType.hashTreeRoot first.kzgCommitments = .ok leaf ∧
      -- The second list has the root `other`.
      SszType.hashTreeRoot second.kzgCommitments = .ok other ∧
      -- The two roots are equal.
      (leaf = other ∨
        -- Otherwise the first climb hashes some message `a`.
        ∃ a ∈ branchMessages index 0 ⟨leaf.toArray⟩
          (first.kzgCommitmentsInclusionProof.toList.map fun node => ⟨node.toArray⟩),
        -- And the second climb hashes some message `b`.
        ∃ b ∈ branchMessages index 0 ⟨other.toArray⟩
          (second.kzgCommitmentsInclusionProof.toList.map fun node => ⟨node.toArray⟩),
          -- The first message is a pair of 32-byte nodes.
          a.size = 64 ∧
          -- The second message is a pair of 32-byte nodes.
          b.size = 64 ∧
          -- The two messages differ.
          a ≠ b ∧
          -- They have one SHA-256 output.
          Cryptography.Hash.Sha256.hash a = Cryptography.Hash.Sha256.hash b) := by
  unfold verifyPartialDataColumnHeaderInclusionProof at firstValid secondValid
  rw [sameRoot] at firstValid
  exact verifyKzgCommitmentsInclusionProof_binding firstValid secondValid

instance {preset : Preset} {fork : Fork}
    [NeZero preset.KZG_COMMITMENTS_INCLUSION_PROOF_DEPTH.toNat] :
    LawfulSszType (PartialDataColumnHeader preset fork) :=
  .container ⟨rfl, by simp, by decide⟩ (fun _ => rfl) (fun _ => rfl)

/-- The field names of a partial sidecar are distinct at every fork. -/
theorem PartialDataColumnSidecar.names_nodup {fork : Fork} :
    (PartialDataColumnSidecar.names fork).Nodup := by
  have all : (["cells_present_bitmap", "partial_column", "kzg_proofs", "header"] :
      List String).Nodup := by decide
  exact all.sublist ((List.Sublist.refl _).append (untilNames_sublist _))

/-- A partial sidecar is lawful if its inclusion proof depth is positive at forks with a header. -/
theorem PartialDataColumnSidecar.lawful_of_depth {preset : Preset} {fork : Fork}
    (positiveDepth :
      fork < .glamsterdam → NeZero preset.KZG_COMMITMENTS_INCLUSION_PROOF_DEPTH.toNat) :
    LawfulSszType (PartialDataColumnSidecar preset fork) :=
  have : LawfulSszFields (Until .glamsterdam fork
      (SszList (PartialDataColumnHeader preset fork) 1)) :=
    lawful_presentFields_of_imp fun before =>
      have := positiveDepth before
      inferInstance
  .container
    ⟨by
      by_cases before : fork < Fork.glamsterdam
      · simp [PartialDataColumnSidecar.names, untilNames, SszFields.descs, before]
      · simp [PartialDataColumnSidecar.names, untilNames, SszFields.descs, before],
     by simp [PartialDataColumnSidecar.names],
     PartialDataColumnSidecar.names_nodup⟩
    (fun _ => rfl) (fun _ => rfl)

instance {preset : Preset} {fork : Fork}
    [NeZero preset.KZG_COMMITMENTS_INCLUSION_PROOF_DEPTH.toNat] :
    LawfulSszType (PartialDataColumnSidecar preset fork) :=
  PartialDataColumnSidecar.lawful_of_depth fun _ => inferInstance

instance {preset : Preset} {fork : Fork} :
    LawfulSszType (PartialDataColumnPartsMetadata preset fork) :=
  .container ⟨rfl, by simp, by decide⟩ (fun _ => rfl) (fun _ => rfl)

/-- The field names of a group are distinct at every fork. -/
theorem PartialDataColumnGroupID.names_nodup {fork : Fork} :
    (PartialDataColumnGroupID.names fork).Nodup := by
  have all : (["beacon_block_root", "slot"] : List String).Nodup := by decide
  exact all.sublist ((List.Sublist.refl _).append (sinceNames_sublist _))

instance {fork : Fork} : LawfulSszType (PartialDataColumnGroupID fork) :=
  .container
    ⟨by
      by_cases before : fork < Fork.glamsterdam
      · simp [PartialDataColumnGroupID.names, sinceNames, SszFields.descs,
          not_glamsterdam_le before]
      · simp [PartialDataColumnGroupID.names, sinceNames, SszFields.descs,
          not_lt_glamsterdam before],
     by simp [PartialDataColumnGroupID.names],
     PartialDataColumnGroupID.names_nodup⟩
    (fun _ => rfl) (fun _ => rfl)

/-- Before Gloas, the version byte of a group ID is 0. -/
theorem PartialDataColumnGroupID.version_of_lt_glamsterdam {fork : Fork}
    (before : fork < .glamsterdam) :
    PartialDataColumnGroupID.version fork = 0 := by
  simp [PartialDataColumnGroupID.version, before]

/-- From Gloas, the version byte of a group ID is 1. -/
theorem PartialDataColumnGroupID.version_of_glamsterdam_le {fork : Fork}
    (after : .glamsterdam ≤ fork) :
    PartialDataColumnGroupID.version fork = 1 := by
  simp [PartialDataColumnGroupID.version, show ¬fork < .glamsterdam from Nat.not_lt.mpr after]

/-- Reading back the group ID of a group gives that group. -/
theorem PartialDataColumnGroupID.ofGroupId_toGroupId {fork : Fork}
    {group : PartialDataColumnGroupID fork} {bytes : ByteArray}
    (h : group.toGroupId = .ok bytes) :
    PartialDataColumnGroupID.ofGroupId fork bytes = some group := by
  unfold PartialDataColumnGroupID.toGroupId at h
  cases hs : SszType.serialize group with
  | error e => simp [hs, bind, Except.bind] at h
  | ok data =>
    simp only [hs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hd := Serialization.Ssz.SszType.deserialize_serialize hs
    have he : (ByteArray.mk #[PartialDataColumnGroupID.version fork] ++ data).extract 1
        (ByteArray.mk #[PartialDataColumnGroupID.version fork] ++ data).size = data := by
      apply ByteArray.ext
      simp [ByteArray.data_append, ByteArray.data_extract]
    have hc : (ByteArray.mk #[PartialDataColumnGroupID.version fork] ++ data).data[0]? =
        some (PartialDataColumnGroupID.version fork) := by
      simp [ByteArray.data_append]
    unfold PartialDataColumnGroupID.ofGroupId
    simp only [hc, ↓reduceIte, he, hd]
    rfl

/-- A group ID whose first byte is not the version of the fork names no group. -/
theorem PartialDataColumnGroupID.ofGroupId_version {fork : Fork} {bytes : ByteArray}
    (h : bytes.data[0]? ≠ some (PartialDataColumnGroupID.version fork)) :
    PartialDataColumnGroupID.ofGroupId fork bytes = none := by
  simp [PartialDataColumnGroupID.ofGroupId, h]

namespace PartialDataColumnGroupID

variable {fork : Fork}

/-- A group has a fixed SSZ width of 32 bytes before Gloas and 40 bytes from Gloas.

It is a root, and from Gloas also an 8-byte slot.

The Fulu and Gloas partial columns networking specifications give the fields, §Containers. -/
theorem desc_fixedSize :
    (SszType.desc (PartialDataColumnGroupID fork)).fixedSize =
      some (if fork < .glamsterdam then 32 else 40) := by
  by_cases before : fork < .glamsterdam
  · simp [SszType.desc, names, sinceNames, SszFields.descs, not_glamsterdam_le before, before]
    rfl
  · simp [SszType.desc, names, sinceNames, SszFields.descs, not_lt_glamsterdam before, before]
    rfl

/-- Minting the group ID of a group never fails. -/
theorem exists_toGroupId_eq_ok (group : PartialDataColumnGroupID fork) :
    ∃ bytes, group.toGroupId = .ok bytes := by
  have small : (if fork < .glamsterdam then 32 else 40) < 2 ^ 32 := by
    split
    · decide
    · decide
  obtain ⟨data, wrote⟩ := SszType.serialize_exists_ok_of_maxSize group
    (bounds_of_fixedSize _ desc_fixedSize).2 small
  exact ⟨ByteArray.mk #[version fork] ++ data,
    by simp only [toGroupId, wrote, bind, Except.bind, pure, Except.pure]⟩

/-- A minted group ID has 33 bytes before Gloas and 41 bytes from Gloas.

The Fulu and Gloas partial columns networking specifications add a version byte, §Blob subnets. -/
theorem size_of_toGroupId_eq_ok {group : PartialDataColumnGroupID fork} {bytes : ByteArray}
    (minted : group.toGroupId = .ok bytes) :
    bytes.size = (if fork < .glamsterdam then 33 else 41) := by
  unfold toGroupId at minted
  cases wrote : SszType.serialize group with
  | error _ => simp [wrote, bind, Except.bind] at minted
  | ok data =>
    simp only [wrote, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at minted
    subst minted
    simp only [ByteArray.size_append, Base.byteArray_size_mk, Array.size_singleton,
      SszType.serialize_size desc_fixedSize wrote]
    split <;> rfl

/-- The first byte of a minted group ID is the version byte of its fork. -/
theorem toGroupId_first_byte {group : PartialDataColumnGroupID fork} {bytes : ByteArray}
    (minted : group.toGroupId = .ok bytes) : bytes.data[0]? = some (version fork) := by
  unfold toGroupId at minted
  cases wrote : SszType.serialize group with
  | error _ => simp [wrote, bind, Except.bind] at minted
  | ok data =>
    simp only [wrote, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at minted
    subst minted
    simp [ByteArray.data_append]

/-- Decoding names a group exactly when the group mints the ID. -/
theorem ofGroupId_eq_some_iff {group : PartialDataColumnGroupID fork} {bytes : ByteArray} :
    ofGroupId fork bytes = some group ↔ group.toGroupId = .ok bytes := by
  refine ⟨fun named => ?_, ofGroupId_toGroupId⟩
  unfold ofGroupId at named
  split at named
  next first =>
    have wrote := SszType.serialize_deserialize (Base.toOption_eq_some named)
    calc
      group.toGroupId = .ok (ByteArray.mk #[version fork] ++ bytes.extract 1 bytes.size) := by
        simp only [toGroupId, wrote, bind, Except.bind, pure, Except.pure]
      _ = .ok bytes := congrArg Except.ok (Base.byteArray_singleton_append_extract_one first)
  next => cases named

/-- Two groups at one fork with the same group ID are equal. -/
theorem toGroupId_injective : Function.Injective (toGroupId (fork := fork)) := by
  intro group other same
  obtain ⟨bytes, minted⟩ := exists_toGroupId_eq_ok group
  exact Option.some.inj
    ((ofGroupId_toGroupId minted).symm.trans (ofGroupId_toGroupId (same ▸ minted)))

/-- An accepted group ID has 33 bytes before Gloas and 41 bytes from Gloas.

The Fulu and Gloas partial columns networking specifications add a version byte, §Blob subnets. -/
theorem size_of_ofGroupId_eq_some {group : PartialDataColumnGroupID fork} {bytes : ByteArray}
    (named : ofGroupId fork bytes = some group) :
    bytes.size = (if fork < .glamsterdam then 33 else 41) :=
  size_of_toGroupId_eq_ok (ofGroupId_eq_some_iff.mp named)

/-- An ID minted at one fork names no group at a fork with another version byte. -/
theorem ofGroupId_eq_none_of_version_ne {other : Fork} (separated : version other ≠ version fork)
    {group : PartialDataColumnGroupID fork} {bytes : ByteArray}
    (minted : group.toGroupId = .ok bytes) : ofGroupId other bytes = none :=
  ofGroupId_version (by
    rw [toGroupId_first_byte minted]
    exact fun equal => separated (Option.some.inj equal).symm)

/-- The empty byte string names no group. -/
theorem ofGroupId_empty : ofGroupId fork ByteArray.empty = none :=
  ofGroupId_version (by simp)

end PartialDataColumnGroupID

/-- A blob index is among the present-cell blob indices exactly when its bit in the bitmap is set.

An index past the end of the bitmap has no bit, so it is never listed. -/
theorem PartialDataColumnSidecar.mem_blobIndices_iff {preset : Preset} {fork : Fork}
    {sidecar : PartialDataColumnSidecar preset fork} {i : Nat} :
    i ∈ sidecar.blobIndices ↔ sidecar.cellsPresentBitmap.bits[i]? = some true := by
  unfold PartialDataColumnSidecar.blobIndices
  rw [← Array.mem_toList_iff]
  simp only [Array.toList_map, Array.toList_filter, Array.toList_zipIdx,
    List.mem_map, List.mem_filter, Prod.exists, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨bit, index, ⟨found, rfl⟩, rfl⟩
    simpa using found
  · intro found
    exact ⟨true, i, ⟨by simpa using found, rfl⟩, rfl⟩

/-- The present-cell blob indices are strictly increasing. -/
theorem PartialDataColumnSidecar.blobIndices_pairwise_lt {preset : Preset} {fork : Fork}
    (sidecar : PartialDataColumnSidecar preset fork) :
    sidecar.blobIndices.toList.Pairwise (· < ·) := by
  unfold PartialDataColumnSidecar.blobIndices
  simp only [Array.toList_map, Array.toList_filter, Array.toList_zipIdx]
  -- The kept positions are a sublist of all positions, which increase.
  have kept := (List.filter_sublist (p := (·.1))
    (l := sidecar.cellsPresentBitmap.bits.toList.zipIdx)).map Prod.snd
  rw [List.zipIdx_map_snd] at kept
  exact (List.pairwise_lt_range' 1 (by omega)).sublist kept

/-- There are as many present-cell blob indices as set bits in the bitmap. -/
theorem PartialDataColumnSidecar.blobIndices_size {preset : Preset} {fork : Fork}
    (sidecar : PartialDataColumnSidecar preset fork) :
    sidecar.blobIndices.size = sidecar.cellsPresentBitmap.bits.count true := by
  unfold PartialDataColumnSidecar.blobIndices
  rw [Array.size_map, Array.size_eq_length_toList, Array.toList_filter, Array.toList_zipIdx,
    ← Array.count_toList, List.count_eq_length_filter]
  -- Keeping the pairs whose bit is set, then their bits, keeps the set bits.
  have bits := congrArg List.length (List.filter_map (f := Prod.fst) (p := id)
    (l := sidecar.cellsPresentBitmap.bits.toList.zipIdx))
  simp only [List.length_map, List.zipIdx_map_fst] at bits
  exact bits.symm

/-- The present-cell blob indices are every bitmap position exactly when every bit is set.

The positions then come in increasing order. -/
theorem PartialDataColumnSidecar.blobIndices_eq_range_iff {preset : Preset} {fork : Fork}
    {sidecar : PartialDataColumnSidecar preset fork} :
    sidecar.blobIndices = Array.range sidecar.cellsPresentBitmap.bits.size ↔
      ∀ bit ∈ sidecar.cellsPresentBitmap.bits, bit = true := by
  constructor
  · -- Each bit sits at a position below the size, which the range and so the index list contain.
    --
    -- That position is listed, so its bit is set.
    intro full bit member
    obtain ⟨position, found⟩ := Array.mem_iff_getElem?.mp member
    have named : position ∈ sidecar.blobIndices := by
      rw [full, Array.mem_range]
      exact (Array.getElem?_eq_some_iff.mp found).1
    rw [PartialDataColumnSidecar.mem_blobIndices_iff, found] at named
    exact Option.some.inj named
  · -- With every bit set, the filter keeps every position.
    intro all
    unfold PartialDataColumnSidecar.blobIndices
    rw [Array.filter_eq_self.mpr fun x member => all x.1 (Array.fst_mem_of_mem_zipIdx member)]
    exact Array.ext (by simp) fun i _ _ => by simp

/-- A check that returns true reads as true once its errors read as false. -/
private theorem getD_toOption_of_ok {ε : Type} {result : Except ε Bool}
    (checked : result = .ok true) : result.toOption.getD false = true := by
  rw [checked]
  rfl

/-- With every bit set and one bit per blob, the partial check is the check of a whole column. -/
theorem verifyPartialDataColumnSidecarKzgProofs_of_all {preset : Preset} {fork : Fork}
    -- A trusted setup, a partial sidecar, the commitments of the block and a column index.
    {setup : Cryptography.Kzg.TrustedSetup} {sidecar : PartialDataColumnSidecar preset fork}
    {commitments : BlobKZGCommitments preset fork} {columnIndex : DataAvailability.ColumnIndex}
    -- Every bit of the bitmap of present cells is set.
    (all : ∀ bit ∈ sidecar.cellsPresentBitmap.bits, bit = true)
    -- The bitmap has one bit per commitment.
    (oneEach : sidecar.cellsPresentBitmap.bits.size = commitments.data.size) :
    -- So a partial sidecar that carries every cell passes exactly when the full column would.
    verifyPartialDataColumnSidecarKzgProofs setup sidecar commitments columnIndex =
      -- That is the batch check of every commitment at the column, an error reading as false.
      (Cryptography.Kzg.verifyCellKzgProofBatch setup (commitments.data.map (·.bytes))
        (Array.replicate commitments.data.size columnIndex.toNat) sidecar.partialColumn.data
        (sidecar.kzgProofs.data.map (·.bytes))).toOption.getD false := by
  unfold verifyPartialDataColumnSidecarKzgProofs
  rw [PartialDataColumnSidecar.blobIndices_eq_range_iff.mpr all, oneEach]
  -- Every index below the count has its commitment, so the lookup gives the list back.
  have fetched : ∀ indices : List Nat, (∀ i ∈ indices, i < commitments.data.size) →
      indices.mapM (commitments.data[·]?) = some (indices.map fun i => commitments.data[i]!) := by
    intro indices inside
    induction indices with
    | nil => rfl
    | cons i rest ih =>
      have here : i < commitments.data.size := inside i (by simp)
      rw [List.mapM_cons, ih fun j member => inside j (by simp [member])]
      simp [here, getElem!_pos]
  have whole : (List.range commitments.data.size).map (fun i => commitments.data[i]!) =
      commitments.data.toList :=
    List.ext_getElem (by simp) fun i inside _ => by
      simp only [List.length_map, List.length_range] at inside
      simp [getElem!_pos commitments.data i inside]
  simp only [Array.mapM_eq_mapM_toList, Array.toList_range, Array.size_range]
  rw [fetched _ fun i member => List.mem_range.mp member, whole]
  rfl

/-- A partial sidecar with a set bit that has no commitment fails its proof check.

The source catches the failed lookup, so the check gives false. -/
theorem verifyPartialDataColumnSidecarKzgProofs_of_missing {preset : Preset} {fork : Fork}
    {setup : Cryptography.Kzg.TrustedSetup} {sidecar : PartialDataColumnSidecar preset fork}
    {commitments : BlobKZGCommitments preset fork} {columnIndex : DataAvailability.ColumnIndex}
    {index : Nat} (set : index ∈ sidecar.blobIndices) (missing : commitments.data.size ≤ index) :
    verifyPartialDataColumnSidecarKzgProofs setup sidecar commitments columnIndex = false := by
  -- The lookup of that index fails, so the lookup of all of them fails.
  have none : sidecar.blobIndices.mapM (commitments.data[·]?) = none := by
    rw [Array.mapM_eq_mapM_toList]
    suffices listNone : sidecar.blobIndices.toList.mapM (commitments.data[·]?) = none by
      rw [listNone]
      rfl
    have member : index ∈ sidecar.blobIndices.toList := Array.mem_toList_iff.mpr set
    generalize sidecar.blobIndices.toList = indices at member
    induction indices with
    | nil => simp at member
    | cons i rest ih =>
      rw [List.mapM_cons]
      rcases List.mem_cons.mp member with rfl | later
      · simp [Array.getElem?_eq_none missing]
      · cases commitments.data[i]? <;> simp [ih later]
  unfold verifyPartialDataColumnSidecarKzgProofs
  simp only [none]

/-- At Fulu and the BPO forks, the depth of the inclusion proof is that of the commitment list.

The depth of a node is the floor of the base-2 logarithm of its generalized index.

The generalized index comes from the type of the body at the fork. -/
theorem kzgCommitmentsInclusionProofDepth_eq {preset : Preset} {fork : Fork}
    (named : preset = .mainnet ∨ preset = .minimal) (fulu : .fusaka ≤ fork)
    (beforeGloas : fork < .glamsterdam) :
    ∃ gindex, blobKzgCommitmentsGindex preset fork = .ok gindex ∧
      Nat.log2 gindex = preset.KZG_COMMITMENTS_INCLUSION_PROOF_DEPTH.toNat := by
  suffices computed : (blobKzgCommitmentsGindex preset fork).toOption = some 27 by
    refine ⟨27, ?_, ?_⟩
    · cases h : blobKzgCommitmentsGindex preset fork <;> simp_all [Except.toOption]
    · rcases named with rfl | rfl <;> rfl
  rcases named with rfl | rfl <;> cases fork <;> first
    | exact absurd fulu (by decide) | exact absurd beforeGloas (by decide) | decide +kernel

open Cryptography.Kzg.Constants in
/-- The largest size of a sidecar, as a natural number, held to the largest 64-bit integer.

It adds a cell and a proof for each blob of the largest blob limit to the fewest bytes. -/
theorem toNat_computeMaxDataColumnSidecarSize {preset : Preset} {config : Config} :
    (computeMaxDataColumnSidecarSize preset config).toNat =
      min ((SszType.desc (DataColumnSidecar preset .glamsterdam)).minSize +
        config.largestBlobLimit.toNat * (BYTES_PER_CELL + BYTES_PER_PROOF)) UINT64_MAX.toNat := by
  have max : UINT64_MAX.toNat < 2 ^ 64 := by decide
  unfold computeMaxDataColumnSidecarSize
  -- The size is at most the largest 64-bit integer, so it converts back without loss.
  exact UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) max)

open Cryptography.Kzg.Constants in
/-- The largest size of a sidecar covers the blob limit at every epoch. -/
theorem size_le_computeMaxDataColumnSidecarSize {preset : Preset} {config : Config}
    -- An epoch and a count of blobs.
    (epoch : Epoch) {blobs : Nat}
    -- The count is at most the blob limit at that epoch.
    (within : blobs ≤ (config.getBlobParameters epoch).maxBlobsPerBlock.toNat)
    -- This holds when the sum below fits in 64 bits.
    (fits : (SszType.desc (DataColumnSidecar preset .glamsterdam)).minSize +
      blobs * (BYTES_PER_CELL + BYTES_PER_PROOF) ≤ UINT64_MAX.toNat) :
    -- The fewest bytes of a sidecar, with a cell and a proof per blob, are within the largest size.
    (SszType.desc (DataColumnSidecar preset .glamsterdam)).minSize +
        blobs * (BYTES_PER_CELL + BYTES_PER_PROOF) ≤
      (computeMaxDataColumnSidecarSize preset config).toNat := by
  have largest := UInt64.le_iff_toNat_le.mp
    (Config.getBlobParameters_le_largestBlobLimit (config := config) epoch)
  have more := Nat.mul_le_mul_right (BYTES_PER_CELL + BYTES_PER_PROOF) (within.trans largest)
  rw [toNat_computeMaxDataColumnSidecarSize]
  exact Nat.le_min.mpr ⟨Nat.add_le_add_left more _, fits⟩

/-- From the switch, a fork-chosen list of fixed-size elements takes their width per element. -/
private theorem size_serialize_forkList_of_fixed {α : Type} [SszType α] [LawfulSszType α]
    {width : Nat} (fixed : (SszType.desc α).fixedSize = some width)
    {switch fork : Fork} {limit : Nat} (after : switch ≤ fork)
    {l : ForkList switch fork α limit (some limit)} {data : ByteArray}
    (encoded : SszType.serialize l = .ok data) :
    data.size = l.data.size * width := by
  have descShape : SszType.desc (ForkList switch fork α limit (some limit)) =
      .progressiveList (SszType.desc α) (some limit) := by
    simp [SszType.desc, after]
  rw [SszType.serialize_ok_iff, descShape] at encoded
  have represented := representable_of_serialize _ _ _ encoded
  generalize data.size = size at represented
  cases represented with
  | progressiveList each bounded =>
    rename_i sizes
    have widths : ∀ value ∈ l.data.toList.map SszType.toValue,
        fieldSize (SszType.desc α) (sizes value) = width := by
      intro value member
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp member
      obtain ⟨part, partWrote, sized⟩ := (each _ member).serialize (LawfulSszType.fits a)
      rw [fieldSize, offsetWidth_of_fixedSize fixed, ← sized]
      exact serialize_size_of_wellFormed LawfulSszType.wellFormed
        (LawfulSszType.fits a) fixed partWrote
    rw [List.map_congr_left widths]
    simp [Function.comp_def, List.sum_replicate]

open Cryptography.Kzg.Constants in
/-- From Gloas, a serialized column sidecar has the exact size of its head, cells and proofs. -/
theorem size_serialize_dataColumnSidecar_of_gloas {preset : Preset} {fork : Fork}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- A full column sidecar and its SSZ serialization.
    {sidecar : DataColumnSidecar preset fork} {bytes : ByteArray}
    -- Serialization succeeds with these bytes.
    (wrote : SszType.serialize sidecar = .ok bytes) :
    -- The byte count is the fixed head plus the cell and proof arrays.
    bytes.size = (SszType.desc (DataColumnSidecar preset .glamsterdam)).minSize +
      sidecar.column.data.size * BYTES_PER_CELL +
      sidecar.kzgProofs.data.size * BYTES_PER_PROOF := by
  have absent : ¬fork < .glamsterdam := not_lt_of_switch gloas
  change encodeStruct (sidecar.index, sidecar.column, sidecar.kzgCommitments, sidecar.kzgProofs,
    sidecar.signedBlockHeader, sidecar.kzgCommitmentsInclusionProof, sidecar.slot,
    sidecar.beaconBlockRoot) = _ at wrote
  simp only [encodeStruct, SszFields.encodes, SszFields.descs,
    absent, gloas, ↓reduceDIte, ↓reduceIte] at wrote
  cases indexWrote : SszType.encode sidecar.index with
  | error _ => simp [indexWrote, bind, Except.bind] at wrote
  | ok indexBytes =>
  cases cellsWrote : SszType.encode sidecar.column with
  | error _ => simp [indexWrote, cellsWrote, bind, Except.bind] at wrote
  | ok cellsBytes =>
  cases proofsWrote : SszType.encode sidecar.kzgProofs with
  | error _ => simp [indexWrote, cellsWrote, proofsWrote, bind, Except.bind] at wrote
  | ok proofsBytes =>
  cases slotWrote : SszType.encode (sidecar.slot gloas) with
  | error _ => simp [indexWrote, cellsWrote, proofsWrote, slotWrote, bind, Except.bind] at wrote
  | ok slotBytes =>
  cases rootWrote : SszType.encode (sidecar.beaconBlockRoot gloas) with
  | error _ =>
    simp [indexWrote, cellsWrote, proofsWrote, slotWrote, rootWrote, bind, Except.bind] at wrote
  | ok rootBytes =>
  simp only [indexWrote, cellsWrote, proofsWrote, slotWrote, rootWrote,
    bind, Except.bind, pure, Except.pure] at wrote
  have indexFixed : (SszType.desc DataAvailability.ColumnIndex).isFixed = true := rfl
  have cellsVary : (SszType.desc (ForkList Fork.glamsterdam fork Cryptography.Kzg.Cell
      preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat
      (some preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat))).isFixed = false := by
    simp [SszType.desc, gloas, Desc.isFixed, Desc.fixedSize]
  have proofsVary : (SszType.desc (ForkList Fork.glamsterdam fork Cryptography.Kzg.KZGProof
      preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat
      (some preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat))).isFixed = false := by
    simp [SszType.desc, gloas, Desc.isFixed, Desc.fixedSize]
  have rootFixed : (SszType.desc Root).isFixed = true := rfl
  have size := assemble_size _ _ _ wrote
  simp only [List.map_cons, List.map_nil, indexFixed, cellsVary, proofsVary, rootFixed,
    List.zip_cons_cons, List.zip_nil_right, headWidth_cons, bodyWidth_cons_inline,
    bodyWidth_cons_variable, headWidth_nil, bodyWidth_nil, Bool.false_eq_true, ↓reduceIte,
    bytesPerOffset] at size
  have indexSer := indexWrote
  rw [LawfulSszType.encode_eq] at indexSer
  have indexSize : indexBytes.size = 8 :=
    serialize_size_of_wellFormed LawfulSszType.wellFormed
      (LawfulSszType.fits sidecar.index) rfl indexSer
  have cellsSize := size_serialize_forkList_of_fixed (width := BYTES_PER_CELL) rfl gloas cellsWrote
  have proofsSize :=
    size_serialize_forkList_of_fixed (width := BYTES_PER_PROOF) rfl gloas proofsWrote
  have slotSer := slotWrote
  rw [LawfulSszType.encode_eq] at slotSer
  have slotSize : slotBytes.size = 8 :=
    serialize_size_of_wellFormed LawfulSszType.wellFormed
      (LawfulSszType.fits (sidecar.slot gloas)) rfl slotSer
  have rootSer := rootWrote
  rw [LawfulSszType.encode_eq] at rootSer
  have rootSize : rootBytes.size = 32 :=
    serialize_size_of_wellFormed LawfulSszType.wellFormed
      (LawfulSszType.fits (sidecar.beaconBlockRoot gloas)) rfl rootSer
  have minSize : (SszType.desc (DataColumnSidecar preset .glamsterdam)).minSize = 56 := rfl
  omega

open Cryptography.Kzg.Constants in
/-- From Gloas, a shape-valid column sidecar has exact size determined by its bid commitments. -/
theorem size_serialize_dataColumnSidecar_of_verifyDataColumnSidecar {preset : Preset}
    {config : Config} {fork : Fork}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- A full column sidecar, its bid commitments and its SSZ serialization.
    {sidecar : DataColumnSidecar preset fork}
    {bidCommitments : Since .glamsterdam fork (BlobKZGCommitments preset fork)}
    {bytes : ByteArray}
    -- Serialization succeeds with these bytes.
    (wrote : SszType.serialize sidecar = .ok bytes)
    -- The sidecar passes the shape check against those bid commitments.
    (shape : verifyDataColumnSidecar preset config sidecar bidCommitments = true) :
    -- The byte count is the fixed head plus one cell and one proof per bid commitment.
    bytes.size = (SszType.desc (DataColumnSidecar preset .glamsterdam)).minSize +
      (bidCommitments gloas).data.size * (BYTES_PER_CELL + BYTES_PER_PROOF) := by
  have exact := size_serialize_dataColumnSidecar_of_gloas gloas wrote
  obtain ⟨-, -, -, cellsCount, proofsCount⟩ := verifyDataColumnSidecar_eq_true_iff.mp shape
  have absent : ¬fork < .glamsterdam := not_lt_of_switch gloas
  have commitmentsEq : sidecar.commitments bidCommitments = bidCommitments gloas := by
    unfold DataColumnSidecar.commitments
    simp only [absent, ↓reduceDIte]
  rw [commitmentsEq] at cellsCount proofsCount
  rw [exact, cellsCount, proofsCount, Nat.mul_add, Nat.add_assoc]

open Cryptography.Kzg.Constants in
/-- From Gloas, a shape-valid column sidecar fits the max size iff its bid fits the blob limit. -/
theorem size_serialize_dataColumnSidecar_le_max_iff {preset : Preset} {config : Config}
    {fork : Fork}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- A full column sidecar, its bid commitments and its SSZ serialization.
    {sidecar : DataColumnSidecar preset fork}
    {bidCommitments : Since .glamsterdam fork (BlobKZGCommitments preset fork)}
    {bytes : ByteArray}
    -- Serialization succeeds with these bytes.
    (wrote : SszType.serialize sidecar = .ok bytes)
    -- The sidecar passes the shape check against those bid commitments.
    (shape : verifyDataColumnSidecar preset config sidecar bidCommitments = true)
    -- The configured largest sidecar size fits in 64 bits.
    (fits : (SszType.desc (DataColumnSidecar preset .glamsterdam)).minSize +
      config.largestBlobLimit.toNat * (BYTES_PER_CELL + BYTES_PER_PROOF) ≤ UINT64_MAX.toNat) :
    -- The serialized bytes fit the network size cap iff the bid stays within the blob limit.
    bytes.size ≤ (computeMaxDataColumnSidecarSize preset config).toNat ↔
      (bidCommitments gloas).data.size ≤ config.largestBlobLimit.toNat := by
  rw [size_serialize_dataColumnSidecar_of_verifyDataColumnSidecar gloas wrote shape,
    toNat_computeMaxDataColumnSidecarSize, Nat.min_eq_left fits]
  have stepPos : 0 < BYTES_PER_CELL + BYTES_PER_PROOF := by decide
  constructor <;> intro h
  · exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left h) stepPos
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

open Cryptography.Kzg.Constants in
/-- The largest size of a partial sidecar, as a natural number, held to the largest 64-bit integer.

It adds the bitmap, cell and proof bytes of the largest blob limit to the fewest bytes. -/
theorem toNat_computeMaxPartialDataColumnSidecarSize {preset : Preset} {config : Config} :
    (computeMaxPartialDataColumnSidecarSize preset config).toNat =
      min ((SszType.desc (PartialDataColumnSidecar preset .glamsterdam)).minSize +
        config.largestBlobLimit.toNat / 8 +
        config.largestBlobLimit.toNat * (BYTES_PER_CELL + BYTES_PER_PROOF)) UINT64_MAX.toNat := by
  have max : UINT64_MAX.toNat < 2 ^ 64 := by decide
  unfold computeMaxPartialDataColumnSidecarSize
  -- The size is at most the largest 64-bit integer, so it converts back without loss.
  exact UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) max)

open Cryptography.Kzg.Constants in
/-- The largest size of a partial sidecar covers the blob limit at every epoch. -/
theorem size_le_computeMaxPartialDataColumnSidecarSize {preset : Preset} {config : Config}
    -- An epoch and a count of blobs.
    (epoch : Epoch) {blobs : Nat}
    -- The count is at most the blob limit at that epoch.
    (within : blobs ≤ (config.getBlobParameters epoch).maxBlobsPerBlock.toNat)
    -- This holds when the sum below fits in 64 bits.
    (fits : (SszType.desc (PartialDataColumnSidecar preset .glamsterdam)).minSize +
      blobs / 8 + blobs * (BYTES_PER_CELL + BYTES_PER_PROOF) ≤ UINT64_MAX.toNat) :
    -- The fewest bytes, with the bitmap, cells and proofs of that count, fit the largest size.
    (SszType.desc (PartialDataColumnSidecar preset .glamsterdam)).minSize +
        blobs / 8 + blobs * (BYTES_PER_CELL + BYTES_PER_PROOF) ≤
      (computeMaxPartialDataColumnSidecarSize preset config).toNat := by
  have largest := UInt64.le_iff_toNat_le.mp
    (Config.getBlobParameters_le_largestBlobLimit (config := config) epoch)
  have bound := within.trans largest
  have more := Nat.mul_le_mul_right (BYTES_PER_CELL + BYTES_PER_PROOF) bound
  have moreBits := Nat.div_le_div_right (c := 8) bound
  rw [toNat_computeMaxPartialDataColumnSidecarSize]
  exact Nat.le_min.mpr ⟨Nat.add_le_add (Nat.add_le_add_left moreBits _) more, fits⟩

open Cryptography.Kzg in
/-- A build of the sidecars that succeeds has as many rows as commitments. -/
theorem getDataColumnSidecars_length_of_lt_glamsterdam {preset : Preset} {fork : Fork}
    -- Before Gloas, the signed header, the commitments and their branch of the block.
    {header : Until .glamsterdam fork SignedBeaconBlockHeader}
    {commitments : Until .glamsterdam fork (BlobKZGCommitments preset fork)}
    {branch : Until .glamsterdam fork
      (Vector Bytes32 preset.KZG_COMMITMENTS_INCLUSION_PROOF_DEPTH.toNat)}
    -- From Gloas, the root and the slot of the block.
    {root : Since .glamsterdam fork Root} {slot : Since .glamsterdam fork Slot}
    -- The cells and proofs of each blob, one row per blob, and the sidecars built from them.
    {rows : List (Array Cell × Array KZGProof)} {sidecars : List (DataColumnSidecar preset fork)}
    -- The fork is before Gloas, where the sidecars carry the commitments.
    (beforeGloas : fork < .glamsterdam)
    -- The build of the sidecars succeeds.
    (built : getDataColumnSidecars preset header commitments branch root slot rows = .ok sidecars) :
    -- The rows number as many as the commitments.
    rows.length = (commitments beforeGloas).data.size := by
  unfold getDataColumnSidecars at built
  dsimp only at built
  simp only [beforeGloas, ↓reduceDIte] at built
  split at built
  · cases built
  · rename_i same
    exact Classical.not_not.mp same

open Cryptography.Kzg in
/-- Before Gloas, any difference between the row and commitment counts gives a count error. -/
theorem getDataColumnSidecars_error_count_of_ne {preset : Preset} {fork : Fork}
    -- Before Gloas, the signed header, the commitments and their branch of the block.
    {header : Until .glamsterdam fork SignedBeaconBlockHeader}
    {commitments : Until .glamsterdam fork (BlobKZGCommitments preset fork)}
    {branch : Until .glamsterdam fork
      (Vector Bytes32 preset.KZG_COMMITMENTS_INCLUSION_PROOF_DEPTH.toNat)}
    -- From Gloas, the root and the slot of the block.
    {root : Since .glamsterdam fork Root} {slot : Since .glamsterdam fork Slot}
    -- The cells and proofs of each blob, one row per blob.
    {rows : List (Array Cell × Array KZGProof)}
    -- The fork is before Gloas.
    (beforeGloas : fork < .glamsterdam)
    -- The rows and the commitments differ in number.
    (different : rows.length ≠ (commitments beforeGloas).data.size) :
    -- The build fails with an error that holds the count of commitments, then of rows.
    getDataColumnSidecars preset header commitments branch root slot rows =
      .error (.count (commitments beforeGloas).data.size rows.length) := by
  unfold getDataColumnSidecars
  dsimp only
  simp only [beforeGloas, ↓reduceDIte]
  split
  · rfl
  · contradiction

open Cryptography.Kzg in
/-- The built sidecars of a block number one per column, or none with no row. -/
theorem getDataColumnSidecars_spec {preset : Preset} {fork : Fork}
    -- Before Gloas, the signed header, the commitments and their branch of the block.
    {header : Until .glamsterdam fork SignedBeaconBlockHeader}
    {commitments : Until .glamsterdam fork (BlobKZGCommitments preset fork)}
    {branch : Until .glamsterdam fork
      (Vector Bytes32 preset.KZG_COMMITMENTS_INCLUSION_PROOF_DEPTH.toNat)}
    -- From Gloas, the root and the slot of the block.
    {root : Since .glamsterdam fork Root} {slot : Since .glamsterdam fork Slot}
    -- Any rows, at every preset and fork, and the sidecars built from them.
    {rows : List (Array Cell × Array KZGProof)} {sidecars : List (DataColumnSidecar preset fork)}
    -- The build of the sidecars succeeds.
    (built : getDataColumnSidecars preset header commitments branch root slot rows = .ok sidecars) :
    -- There is one sidecar per column, or none with no row.
    sidecars.length = (if rows = [] then 0 else preset.NUMBER_OF_COLUMNS.toNat) ∧
      -- Entry `i` holds column `i`.
      ∀ (i : Nat) (inside : i < sidecars.length),
        -- Entry `i` has index `i`.
        sidecars[i].index = i.toUInt64 ∧
        -- Its cells are those at position `i` of every row, in row order.
        sidecars[i].column.data.toList.map some = rows.map (·.1[i]?) ∧
        -- Its proofs are those at position `i` of every row, in row order.
        sidecars[i].kzgProofs.data.toList.map some = rows.map (·.2[i]?) ∧
        -- Every entry carries the given header, commitments, branch, slot and root.
        sidecars[i].kzgCommitments = commitments ∧
        sidecars[i].signedBlockHeader = header ∧
        sidecars[i].kzgCommitmentsInclusionProof = branch ∧
        sidecars[i].slot = slot ∧
        sidecars[i].beaconBlockRoot = root := by
  unfold getDataColumnSidecars at built
  dsimp only at built
  -- With no row the build gives no sidecar.
  by_cases empty : rows = []
  · subst empty
    have none : sidecars = [] := by
      split at built <;> split at built <;>
        simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    subst none
    simp
  have filled : rows.isEmpty = false := by simpa using empty
  simp only [filled, Bool.false_eq_true, ↓reduceIte] at built
  -- Every branch that does not fail is the map over the column indices.
  split at built <;> try split at built
  case isTrue.isTrue => cases built
  all_goals
    have parts := map_of_mapM_ok
      (p := fun (s : DataColumnSidecar preset fork) => (s.index, s.column.data.toList.map some,
        s.kzgProofs.data.toList.map some, s.kzgCommitments, s.signedBlockHeader,
        s.kzgCommitmentsInclusionProof, s.slot, s.beaconBlockRoot))
      (q := fun i => (i.toUInt64, rows.map (·.1[i]?), rows.map (·.2[i]?), commitments, header,
        branch, slot, root))
      (fun i s made => by
        obtain ⟨cells, picked, made⟩ := bind_ok_iff.mp made
        obtain ⟨proofs, proved, made⟩ := bind_ok_iff.mp made
        split at made
        · split at made
          · cases made
            -- Each row gives its entry at the index of the column, or the build fails.
            have cellsOf := map_of_mapM_ok (p := some) (q := fun row => row.1[i]?)
              (fun row cell step => by
                obtain ⟨cs, ps⟩ := row
                simp only at step
                split at step
                · rename_i found
                  cases step
                  exact found.symm
                · cases step) picked
            have proofsOf := map_of_mapM_ok (p := some) (q := fun row => row.2[i]?)
              (fun row proof step => by
                obtain ⟨cs, ps⟩ := row
                simp only at step
                split at step
                · rename_i found
                  cases step
                  exact found.symm
                · cases step) proved
            simp [cellsOf, proofsOf]
          · cases made
        · cases made)
      built
    have lengths : sidecars.length = preset.NUMBER_OF_COLUMNS.toNat := by
      simpa using congrArg List.length parts
    refine ⟨by simpa [empty] using lengths, fun i inside => ?_⟩
    have entry := congrArg (·[i]?) parts
    simp only [List.getElem?_map, List.getElem?_eq_getElem inside,
      List.getElem?_range (lengths ▸ inside), Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at entry
    exact entry

open Cryptography.Kzg in
/-- Each sidecar built from a block names the block by its root and its slot.

It needs a fork from Gloas on. -/
theorem getDataColumnSidecarsFromBlock_root {preset : Preset} {fork : Fork}
    (deneb : .dencun ≤ fork) (gloas : .glamsterdam ≤ fork) {signed : SignedBeaconBlock preset fork}
    {rows : List (Array Cell × Array KZGProof)} {sidecars : List (DataColumnSidecar preset fork)}
    (built : getDataColumnSidecarsFromBlock deneb signed rows = .ok sidecars) :
    ∀ sidecar ∈ sidecars,
      SszType.hashTreeRoot signed.message = .ok (sidecar.beaconBlockRoot gloas) ∧
        sidecar.slot gloas = signed.message.slot := by
  have later : ¬fork < .glamsterdam := fun before => not_glamsterdam_le before gloas
  unfold getDataColumnSidecarsFromBlock at built
  simp only [later, ↓reduceDIte] at built
  obtain ⟨root, rooted, built⟩ := bind_ok_iff.mp built
  obtain ⟨-, entries⟩ := getDataColumnSidecars_spec built
  intro sidecar member
  obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem member
  obtain ⟨-, -, -, -, -, -, slots, roots⟩ := entries i inside
  rw [slots, roots]
  exact ⟨rooted, rfl⟩

open Cryptography.Kzg in
/-- A built sidecar comes from one or more rows, and its index names a column. -/
theorem shape_of_mem_getDataColumnSidecars {preset : Preset} {fork : Fork}
    -- Before Gloas, the signed header, the commitments and their branch of the block.
    {header : Until .glamsterdam fork SignedBeaconBlockHeader}
    {commitments : Until .glamsterdam fork (BlobKZGCommitments preset fork)}
    {branch : Until .glamsterdam fork
      (Vector Bytes32 preset.KZG_COMMITMENTS_INCLUSION_PROOF_DEPTH.toNat)}
    -- From Gloas, the root and the slot of the block.
    {root : Since .glamsterdam fork Root} {slot : Since .glamsterdam fork Slot}
    -- The cells and proofs of each blob, one row per blob, and the sidecars built from them.
    {rows : List (Array Cell × Array KZGProof)} {sidecars : List (DataColumnSidecar preset fork)}
    -- The build of the sidecars succeeds.
    (built : getDataColumnSidecars preset header commitments branch root slot rows = .ok sidecars)
    -- The sidecar is one of those built.
    {sidecar : DataColumnSidecar preset fork} (member : sidecar ∈ sidecars) :
    -- There is at least one row.
    rows ≠ [] ∧
      -- The index of the sidecar names a column.
      sidecar.index < preset.NUMBER_OF_COLUMNS ∧
      -- It holds one cell and one proof of each row.
      sidecar.column.data.size = rows.length ∧
      sidecar.kzgProofs.data.size = rows.length := by
  obtain ⟨lengths, entries⟩ := getDataColumnSidecars_spec built
  obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem member
  obtain ⟨indexed, cellsOf, proofsOf, -⟩ := entries i inside
  -- A sidecar exists, so there is a row, and `i` is a column index.
  have filled : rows ≠ [] := fun empty => by
    simp only [lengths, empty, ↓reduceIte] at inside
    exact Nat.not_lt_zero _ inside
  have column : i < preset.NUMBER_OF_COLUMNS.toNat := by
    simpa only [lengths, filled, ↓reduceIte] using inside
  -- The column has one cell and one proof per row.
  have cells := congrArg List.length cellsOf
  have proofs := congrArg List.length proofsOf
  simp only [List.length_map, Array.length_toList] at cells proofs
  refine ⟨filled, ?_, cells, proofs⟩
  rw [indexed, UInt64.lt_iff_toNat_lt,
    Uint64.toNat_toUInt64 (Nat.lt_trans column (UInt64.toNat_lt preset.NUMBER_OF_COLUMNS))]
  exact column

open Cryptography.Kzg in
/-- A sidecar of the column builder passes its shape check exactly when two conditions hold. -/
theorem verifyDataColumnSidecar_eq_true_iff_of_getDataColumnSidecars {preset : Preset}
    {config : Config} {fork : Fork} {header : Until .glamsterdam fork SignedBeaconBlockHeader}
    {commitments : Until .glamsterdam fork (BlobKZGCommitments preset fork)}
    {branch : Until .glamsterdam fork
      (Vector Bytes32 preset.KZG_COMMITMENTS_INCLUSION_PROOF_DEPTH.toNat)}
    {root : Since .glamsterdam fork Root} {slot : Since .glamsterdam fork Slot}
    {bidCommitments : Since .glamsterdam fork (BlobKZGCommitments preset fork)}
    {rows : List (Array Cell × Array KZGProof)} {sidecars : List (DataColumnSidecar preset fork)}
    -- The column builder makes the sidecars `sidecars` from its inputs and the rows `rows`.
    (built : getDataColumnSidecars preset header commitments branch root slot rows = .ok sidecars)
    -- The sidecar `sidecar` is one of them.
    {sidecar : DataColumnSidecar preset fork} (member : sidecar ∈ sidecars) :
    -- Its shape check, with the commitments of the bid, passes exactly when both facts below hold.
    verifyDataColumnSidecar preset config sidecar bidCommitments = true ↔
      -- Before Gloas, the rows number at most the blob limit at the epoch of the header.
      (∀ beforeGloas : fork < .glamsterdam, rows.length ≤
        (config.getBlobParameters
          (computeEpochAtSlot preset (header beforeGloas).message.slot)).maxBlobsPerBlock.toNat) ∧
      -- From Gloas, the bid holds one commitment per row.
      (∀ gloas : .glamsterdam ≤ fork, (bidCommitments gloas).data.size = rows.length) := by
  obtain ⟨filled, index, cells, proofs⟩ := shape_of_mem_getDataColumnSidecars built member
  have positive : rows.length ≠ 0 := by simpa using filled
  rw [verifyDataColumnSidecar_eq_true_iff, cells, proofs]
  unfold DataColumnSidecar.commitments
  by_cases beforeGloas : fork < .glamsterdam
  · -- Before Gloas the sidecar carries the commitments of the build, one per row.
    obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem member
    obtain ⟨-, -, -, carriedOf, headerOf, -⟩ := (getDataColumnSidecars_spec built).2 i inside
    have count : (commitments beforeGloas).data.size = rows.length :=
      (getDataColumnSidecars_length_of_lt_glamsterdam beforeGloas built).symm
    have later : ¬.glamsterdam ≤ fork := not_glamsterdam_le beforeGloas
    simp [beforeGloas, carriedOf, headerOf, count, positive, later, index]
  · -- From Gloas the check counts the commitments of the bid, with no limit.
    have gloas := not_lt_glamsterdam beforeGloas
    simp only [beforeGloas, ↓reduceDIte, IsEmpty.forall_iff, true_and, index]
    constructor
    · rintro ⟨-, same, -⟩ _
      exact same.symm
    · intro same
      rw [same gloas]
      exact ⟨positive, rfl, rfl⟩

open Cryptography.Kzg in
/-- Each sidecar built from a block passes its shape check when its rows fit the block. -/
theorem verifyDataColumnSidecar_of_getDataColumnSidecarsFromBlock {preset : Preset}
    {config : Config} {fork : Fork}
    -- The fork is Deneb or later.
    (deneb : .dencun ≤ fork)
    {signed : SignedBeaconBlock preset fork} {rows : List (Array Cell × Array KZGProof)}
    {sidecars : List (DataColumnSidecar preset fork)}
    -- Before Gloas, the rows number at most the blob limit at the epoch of the block.
    (limit : fork < .glamsterdam → rows.length ≤
      (config.getBlobParameters
        (computeEpochAtSlot preset signed.message.slot)).maxBlobsPerBlock.toNat)
    -- From Gloas, the bid of the block holds one commitment per row.
    (bid : ∀ gloas : .glamsterdam ≤ fork,
      (signed.message.bidCommitments gloas).data.size = rows.length)
    -- The build of the sidecars `sidecars` from the block and the rows succeeds.
    (built : getDataColumnSidecarsFromBlock deneb signed rows = .ok sidecars) :
    -- Each sidecar passes its shape check, which from Gloas reads the commitments of the bid.
    ∀ sidecar ∈ sidecars,
      verifyDataColumnSidecar preset config sidecar signed.message.bidCommitments = true := by
  unfold getDataColumnSidecarsFromBlock at built
  split at built
  · rename_i beforeGloas
    obtain ⟨header, headed, built⟩ := bind_ok_iff.mp built
    obtain ⟨_, -, built⟩ := bind_ok_iff.mp built
    -- The header carries the slot of the block.
    have slot : header.message.slot = signed.message.slot := by
      rw [(signedHeader_eq_ok_iff.mp headed).2]
    exact fun _ member =>
      (verifyDataColumnSidecar_eq_true_iff_of_getDataColumnSidecars built member).mpr
        ⟨fun _ => slot ▸ limit beforeGloas, bid⟩
  · rename_i later
    obtain ⟨_, -, built⟩ := bind_ok_iff.mp built
    exact fun _ member =>
      (verifyDataColumnSidecar_eq_true_iff_of_getDataColumnSidecars built member).mpr
        ⟨fun before => absurd before later, bid⟩

section Inclusion

variable {preset : Preset} {fork : Fork}
  [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] [NeZero preset.PTC_SIZE.toNat]

/-- A built branch of the list of commitments of a body climbs from its root to that of the body. -/
theorem blobKzgCommitmentsInclusionProof_valid
    -- This holds from Deneb to the forks before Gloas, for every preset.
    (deneb : .dencun ≤ fork ∧ fork < .glamsterdam)
    -- A block body.
    {body : BeaconBlockBody preset fork}
    {branch : Vector Bytes32 preset.KZG_COMMITMENTS_INCLUSION_PROOF_DEPTH.toNat}
    -- The branch `branch` is built for the list of commitments of that body.
    (built : blobKzgCommitmentsInclusionProof body = .ok branch) :
    -- The list has a root `leaf`.
    ∃ leaf root, SszType.hashTreeRoot (body.blobKzgCommitments deneb) = .ok leaf ∧
      -- The body has a root `root`.
      SszType.hashTreeRoot body = .ok root ∧
      -- The list is node 27 of the tree of the body, so the branch has the depth of that node.
      Nat.log2 27 = preset.KZG_COMMITMENTS_INCLUSION_PROOF_DEPTH.toNat ∧
      -- The branch climbs from `leaf`, at the position of node 27 in its level, to `root`.
      isValidMerkleBranch leaf branch.toList preset.KZG_COMMITMENTS_INCLUSION_PROOF_DEPTH.toNat
        (27 % 2 ^ Nat.log2 27) root = true := by
  obtain ⟨leaf, root, nodes, rooted, bodyRoot, proved, valid⟩ :=
    blobKzgCommitments_branch deneb body
  -- The built branch is the branch that the generic construction gives.
  unfold blobKzgCommitmentsInclusionProof blobKzgCommitmentsGindex at built
  simp only [blobKzgCommitmentsField_gindex deneb, proved, mapM_toChunk, bind,
    Except.bind] at built
  -- The branch holds the nodes, so it has their number.
  have listed : branch.toList = nodes := by
    have same := congrArg Array.toList (Base.exactArray_eq_ok_iff.mp built)
    exact same
  have length : nodes.length = preset.KZG_COMMITMENTS_INCLUSION_PROOF_DEPTH.toNat := by
    rw [← listed, Vector.length_toList]
  have depth : Nat.log2 27 = preset.KZG_COMMITMENTS_INCLUSION_PROOF_DEPTH.toNat := by
    have := (Bool.and_eq_true_iff.mp valid).1
    simp only [beq_iff_eq] at this
    omega
  refine ⟨leaf, root, rooted, bodyRoot, depth, ?_⟩
  rw [listed, ← depth]
  exact valid

/-- For both presets, the branch of the list of commitments of a body is built.

This holds at Fulu and the BPO forks. -/
theorem blobKzgCommitmentsInclusionProof_ok (named : preset = .mainnet ∨ preset = .minimal)
    (fulu : .fusaka ≤ fork) (beforeGloas : fork < .glamsterdam)
    (body : BeaconBlockBody preset fork) :
    ∃ branch, blobKzgCommitmentsInclusionProof body = .ok branch := by
  have deneb : .dencun ≤ fork ∧ fork < .glamsterdam := ⟨Nat.le_trans (by decide) fulu, beforeGloas⟩
  obtain ⟨_, _, nodes, -, -, proved, valid⟩ := blobKzgCommitments_branch deneb body
  obtain ⟨gindex, located, depth⟩ := kzgCommitmentsInclusionProofDepth_eq named fulu beforeGloas
  unfold blobKzgCommitmentsGindex at located
  rw [blobKzgCommitmentsField_gindex deneb] at located
  cases located
  have length : nodes.length = preset.KZG_COMMITMENTS_INCLUSION_PROOF_DEPTH.toNat := by
    have := (Bool.and_eq_true_iff.mp valid).1
    simp only [beq_iff_eq] at this
    omega
  unfold blobKzgCommitmentsInclusionProof blobKzgCommitmentsGindex
  simp only [blobKzgCommitmentsField_gindex deneb, proved, mapM_toChunk, bind, Except.bind]
  exact ⟨_, Base.exactArray_of_size_eq _ (by simpa using length)⟩

/-- A column sidecar whose inclusion check passes carries the root of the commitments of a body. -/
theorem verifyDataColumnSidecarInclusionProof_body
    -- This holds at Fulu and the BPO forks.
    (fulu : .fusaka ≤ fork)
    -- The fork is before Gloas.
    (beforeGloas : fork < .glamsterdam)
    {sidecar : DataColumnSidecar preset fork}
    -- The inclusion check of the sidecar passes.
    (valid : verifyDataColumnSidecarInclusionProof preset beforeGloas sidecar = true)
    {body : BeaconBlockBody preset fork}
    -- Take a body whose root is the body root of the header of the sidecar.
    (rooted : SszType.hashTreeRoot body =
      .ok (sidecar.signedBlockHeader beforeGloas).message.bodyRoot)
    -- Take the branch that the full node builds for the list of commitments of that body.
    {branch : Vector Bytes32 preset.KZG_COMMITMENTS_INCLUSION_PROOF_DEPTH.toNat}
    -- The full node builds that branch for the body, as it does at both presets.
    (built : blobKzgCommitmentsInclusionProof body = .ok branch) :
    -- The list of the sidecar has a root `leaf`.
    ∃ (leaf other : Bytes32),
      SszType.hashTreeRoot (sidecar.kzgCommitments beforeGloas) = .ok leaf ∧
      -- The list of the body has a root `other`.
      SszType.hashTreeRoot (body.blobKzgCommitments ⟨Nat.le_trans (by decide) fulu,
        beforeGloas⟩) = .ok other ∧
      -- That list has the root of the sidecar's list.
      (leaf = other ∨
        -- Otherwise the search over the two climbs names two messages, `a` and `b`.
        ∃ a b, findBranchCollision 27 0 ⟨leaf.toArray⟩ ⟨other.toArray⟩
          ((sidecar.kzgCommitmentsInclusionProof beforeGloas).toList.map
            fun node => ⟨node.toArray⟩)
          (branch.toList.map fun node => ⟨node.toArray⟩) = some (a, b) ∧
        -- The first message has 64 bytes.
        a.size = 64 ∧
        -- The second message has 64 bytes.
        b.size = 64 ∧
        -- The two messages differ.
        a ≠ b ∧
        -- They have one SHA-256 output.
        Cryptography.Hash.Sha256.hash a = Cryptography.Hash.Sha256.hash b) := by
  have deneb : .dencun ≤ fork ∧ fork < .glamsterdam := ⟨Nat.le_trans (by decide) fulu, beforeGloas⟩
  obtain ⟨other, root, otherRooted, bodyRoot, depth, honest⟩ :=
    blobKzgCommitmentsInclusionProof_valid deneb built
  rw [rooted] at bodyRoot
  cases bodyRoot
  obtain ⟨leaf, leafRooted⟩ := SszType.hashTreeRoot_total
    (BlobKZGCommitments.sized_of_lt beforeGloas (sidecar.kzgCommitments beforeGloas))
  have below : getSubtreeIndex 27 = .ok (27 % 2 ^ Nat.log2 27) := by
    simp [getSubtreeIndex, gindexDepth, gindexBelow, bind, Except.bind, pure, Except.pure]
  -- The sidecar's branch and the built branch climb at one depth and index to one root.
  unfold verifyDataColumnSidecarInclusionProof verifyKzgCommitmentsInclusionProof
    blobKzgCommitmentsGindex at valid
  simp only [blobKzgCommitmentsField_gindex deneb, leafRooted, below] at valid
  rw [depth] at valid honest
  exact ⟨leaf, other, leafRooted, otherRooted,
    isValidMerkleBranch_findBranchCollision (by decide) depth valid honest⟩

/-- The inclusion check of the commitments of a body passes with their built branch.

It checks against the root of that body.

This holds from Deneb to the forks before Gloas, for every preset. -/
theorem verifyKzgCommitmentsInclusionProof_built (deneb : .dencun ≤ fork ∧ fork < .glamsterdam)
    {body : BeaconBlockBody preset fork} {root : Root}
    (rooted : SszType.hashTreeRoot body = .ok root)
    {branch : Vector Bytes32 preset.KZG_COMMITMENTS_INCLUSION_PROOF_DEPTH.toNat}
    (built : blobKzgCommitmentsInclusionProof body = .ok branch) :
    verifyKzgCommitmentsInclusionProof preset (body.blobKzgCommitments deneb) branch root =
      true := by
  obtain ⟨leaf, other, leafRooted, bodyRoot, depth, honest⟩ :=
    blobKzgCommitmentsInclusionProof_valid deneb built
  rw [rooted] at bodyRoot
  cases bodyRoot
  have below : getSubtreeIndex 27 = .ok (27 % 2 ^ Nat.log2 27) := by
    simp [getSubtreeIndex, gindexDepth, gindexBelow, bind, Except.bind, pure, Except.pure]
  unfold verifyKzgCommitmentsInclusionProof blobKzgCommitmentsGindex
  simp only [blobKzgCommitmentsField_gindex deneb, leafRooted, below]
  exact honest

open Cryptography.Kzg in
/-- Each sidecar built from a block passes its inclusion check. -/
theorem getDataColumnSidecarsFromBlock_valid
    -- The fork is Deneb or later, and the claim holds for every preset.
    (deneb : .dencun ≤ fork)
    -- The fork is before Gloas.
    (beforeGloas : fork < .glamsterdam)
    -- A signed block, the cells and proofs of each of its blobs, and the sidecars built from them.
    {signed : SignedBeaconBlock preset fork}
    {rows : List (Array Cell × Array KZGProof)} {sidecars : List (DataColumnSidecar preset fork)}
    -- The build of the sidecars from the block succeeds.
    (built : getDataColumnSidecarsFromBlock deneb signed rows = .ok sidecars) :
    -- Each sidecar carries the signed header of the block.
    ∀ sidecar ∈ sidecars, signed.signedHeader = .ok (sidecar.signedBlockHeader beforeGloas) ∧
      -- It carries the commitments of the body of the block.
      sidecar.kzgCommitments beforeGloas =
        signed.message.body.blobKzgCommitments ⟨deneb, beforeGloas⟩ ∧
      -- It passes its inclusion check.
      verifyDataColumnSidecarInclusionProof preset beforeGloas sidecar = true := by
  unfold getDataColumnSidecarsFromBlock at built
  simp only [beforeGloas, ↓reduceDIte] at built
  obtain ⟨header, headed, built⟩ := bind_ok_iff.mp built
  obtain ⟨branch, proved, built⟩ := bind_ok_iff.mp built
  obtain ⟨-, entries⟩ := getDataColumnSidecars_spec built
  intro sidecar member
  obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem member
  obtain ⟨-, -, -, commits, heads, branches, -, -⟩ := entries i inside
  have rooted := (signedHeader_eq_ok_iff.mp headed).1
  unfold verifyDataColumnSidecarInclusionProof
  rw [commits, heads, branches]
  exact ⟨headed, rfl, verifyKzgCommitmentsInclusionProof_built ⟨deneb, beforeGloas⟩ rooted proved⟩

end Inclusion

section Matrix

open Cryptography.Kzg Cryptography.Kzg.Constants

/-- A computed blob gives the cells and proofs of a polynomial of 4096 coefficients.

The Deneb beacon chain specification sets 4096, §Presets, Blob. -/
theorem computeCellsAndKzgProofs_ok_fk20 {setup : TrustedSetup} {blob : Blob}
    {result : Array Cell × Array KZGProof}
    (computed : computeCellsAndKzgProofs setup blob = .ok result) :
    ∃ p : PolynomialCoeff, p.size = FIELD_ELEMENTS_PER_BLOB ∧
      result = fk20CellsAndProofs setup p := by
  cases decoded : blobToPolynomial blob with
  | error e =>
    unfold computeCellsAndKzgProofs at computed
    rw [decoded] at computed
    cases computed
  | ok poly =>
    rw [computeCellsAndKzgProofs_ok_eq setup decoded] at computed
    refine ⟨polynomialEvalToCoeff poly (size_blobToPolynomial blob poly decoded), ?_,
      (Except.ok.inj computed).symm⟩
    rw [size_polynomialEvalToCoeff, size_blobToPolynomial blob poly decoded]

/-- A computed row has the 128 cells and the 128 proofs of an extended blob.

The Fulu data availability sampling core specification gives 128, §Size parameters. -/
theorem size_computeCellsAndKzgProofs {setup : TrustedSetup} {blob : Blob}
    {row : Array Cell × Array KZGProof}
    (computed : computeCellsAndKzgProofs setup blob = .ok row) :
    row.1.size = CELLS_PER_EXT_BLOB ∧ row.2.size = CELLS_PER_EXT_BLOB := by
  obtain ⟨p, size, rfl⟩ := computeCellsAndKzgProofs_ok_fk20 computed
  exact size_fk20CellsAndProofs setup (by rw [size]; decide)

/-- The flattened list of rows that are empty except one is that one row. -/
theorem flatten_map_range_ite {α : Type} (row : List α) {i n : Nat} (inside : i < n) :
    ((List.range n).map fun j => if j = i then row else []).flatten = row := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatten_append]
    by_cases last : i = n
    · subst last
      have empty : ((List.range i).map fun j => if j = i then row else []).flatten = [] := by
        rw [List.flatten_eq_nil_iff]
        intro l member
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp member
        simp [Nat.ne_of_lt (List.mem_range.mp hj)]
      simp [empty]
    · rw [ih (by omega)]
      simp [Ne.symm last]

/-- A strictly ascending list of indices passes the order check of recovery. -/
theorem ascending_check_false {indices : List Nat} (sorted : indices.Pairwise (· < ·)) :
    (Array.range (indices.toArray.size - 1)).any
      (fun i => indices.toArray[i + 1]! ≤ indices.toArray[i]!) = false := by
  rw [Array.any_eq_false]
  intro i hi
  simp only [Array.size_range, List.size_toArray] at hi
  have hlt := List.pairwise_iff_getElem.mp sorted i (i + 1) (by omega) (by omega) (by omega)
  simp only [Array.getElem_range, decide_eq_true_eq, not_le]
  rw [getElem!_pos _ i (by simp; omega), getElem!_pos _ (i + 1) (by simp; omega)]
  simpa using hlt

/-- The entries of a row of 128 cells and 128 proofs: one for each column, in order.

The Fulu data availability sampling core specification gives 128, §Size parameters. -/
theorem matrixRowOfCells_eq_finRange (row : RowIndex) {cells : Array Cell} {proofs : Array KZGProof}
    -- The row has 128 cells.
    (cellsSize : cells.size = CELLS_PER_EXT_BLOB)
    -- The row has 128 proofs.
    (proofsSize : proofs.size = CELLS_PER_EXT_BLOB) :
    -- The entries of the row are one for each column, in order.
    matrixRowOfCells row cells proofs =
      (List.finRange CELLS_PER_EXT_BLOB).map fun c =>
        -- The entry of column `c` holds the cell and the proof at `c`, the index `c` and the row.
        { cell := cells[c.val]'(by simp [cellsSize])
          kzgProof := proofs[c.val]'(by simp [proofsSize])
          columnIndex := c.val.toUInt64
          rowIndex := row } := by
  unfold matrixRowOfCells
  apply List.ext_getElem (by simp [cellsSize, proofsSize])
  intro i _ _
  simp

/-- The entries of a row that a filter of columns keeps: one for each kept column, in order.

The row has 128 cells and 128 proofs.

The Fulu data availability sampling core specification gives 128, §Size parameters. -/
theorem filter_matrixRowOfCells (keep : DataAvailability.ColumnIndex → Bool) (row : RowIndex)
    {cells : Array Cell} {proofs : Array KZGProof}
    -- The row has 128 cells.
    (cellsSize : cells.size = CELLS_PER_EXT_BLOB)
    -- The row has 128 proofs.
    (proofsSize : proofs.size = CELLS_PER_EXT_BLOB) :
    -- The entries that the filter keeps are one for each kept column, in order.
    (matrixRowOfCells row cells proofs).filter (fun e => keep e.columnIndex) =
      ((List.finRange CELLS_PER_EXT_BLOB).filter fun c => keep c.val.toUInt64).map fun c =>
        -- The entry of column `c` holds the cell and the proof at `c`, the index `c` and the row.
        { cell := cells[c.val]'(by simp [cellsSize])
          kzgProof := proofs[c.val]'(by simp [proofsSize])
          columnIndex := c.val.toUInt64
          rowIndex := row } := by
  rw [matrixRowOfCells_eq_finRange row cellsSize proofsSize, List.filter_map]
  rfl

/-- Appending two pieces of a row shifts the column indices of the second by the size of the first.

The first piece must have one proof per cell.

The shift is 64-bit addition, because an entry stores its column index in 64 bits. -/
theorem matrixRowOfCells_append (row : RowIndex) (left right : Array Cell)
    (leftProofs rightProofs : Array KZGProof) (aligned : left.size = leftProofs.size) :
    matrixRowOfCells row (left ++ right) (leftProofs ++ rightProofs) =
      matrixRowOfCells row left leftProofs ++
        (matrixRowOfCells row right rightProofs).map fun entry =>
          { entry with columnIndex := entry.columnIndex + left.size.toUInt64 } := by
  -- The cells and the proofs of the first piece pair up with none left over.
  have len : left.toList.length = leftProofs.toList.length := by
    simpa only [Array.length_toList] using aligned
  simp only [matrixRowOfCells, Array.toList_append, List.zip_append len, List.zipIdx_append,
    List.map_append, List.length_zip, len.symm, Nat.min_self, Array.length_toList, Nat.zero_add]
  -- Number the second piece from zero, then add the size of the first.
  rw [List.zipIdx_eq_map_add (i := left.size), List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨⟨cell, proof⟩, column⟩ _
  -- Converting a sum to 64 bits gives the 64-bit sum of the converted parts.
  simp only [Function.comp_apply, Nat.add_comm left.size column, Nat.toUInt64_eq,
    UInt64.ofNat_add]

/-- The matrix of some blobs is computed exactly when their rows are, and is those rows in turn. -/
theorem computeMatrix_eq_ok_iff {setup : TrustedSetup} {blobs : List Blob}
    {matrix : List MatrixEntry} :
    computeMatrix setup blobs = .ok matrix ↔
      ∃ rows, blobs.zipIdx.mapM (fun (blob, row) => computeMatrixRow setup blob row) = .ok rows ∧
        matrix = rows.flatten := by
  unfold computeMatrix
  cases blobs.zipIdx.mapM fun (blob, row) => computeMatrixRow setup blob row with
  | error e => simp [bind, Except.bind]
  | ok rows => simp [bind, Except.bind, pure, Except.pure, eq_comm]

/-- The kept entries of a row that FK20 computes, read by column index. -/
private theorem filter_matrixRowOfCells_fk20
    -- A filter on the column indices.
    (keep : DataAvailability.ColumnIndex → Bool)
    -- A row index, a trusted setup and a polynomial.
    (row : RowIndex) (setup : TrustedSetup) {p : PolynomialCoeff}
    -- The polynomial has the 4096 coefficients of a blob.
    --
    -- The Deneb beacon chain specification sets 4096, §Presets, Blob.
    (hp : p.size = FIELD_ELEMENTS_PER_BLOB) :
    -- The kept entries of the row of the cells and proofs that FK20 computes for the polynomial.
    (matrixRowOfCells row (fk20CellsAndProofs setup p).1 (fk20CellsAndProofs setup p).2).filter
        (fun e => keep e.columnIndex) =
      -- They are cell `c` and proof `c` at column `c` of the row, for each kept `c` in order.
      ((List.range CELLS_PER_EXT_BLOB).filter fun c => keep c.toUInt64).map fun c =>
        { cell := (fk20CellsAndProofs setup p).1[c]!
          kzgProof := (fk20CellsAndProofs setup p).2[c]!
          columnIndex := c.toUInt64
          rowIndex := row } := by
  obtain ⟨cellsSize, proofsSize⟩ :=
    size_fk20CellsAndProofs setup (polynomialCoeff := p) (by rw [hp]; decide)
  have range : List.range CELLS_PER_EXT_BLOB = (List.finRange CELLS_PER_EXT_BLOB).map Fin.val :=
    List.ext_getElem (by simp) (by simp)
  rw [filter_matrixRowOfCells keep row cellsSize proofsSize, range, List.filter_map, List.map_map]
  apply List.map_congr_left
  intro c _
  simp [getElem!_pos, cellsSize, proofsSize]

/-- The `n` rows from row `row` on are those of the `n` indices from `row`, recovered in turn. -/
theorem recoverMatrix_rows_eq (setup : TrustedSetup) (partialMatrix : List MatrixEntry)
    (row n : Nat) :
    recoverMatrix.rows setup partialMatrix row n =
      (fun rows => rows.flatten) <$>
        (List.range' row n).mapM (recoverMatrixRow setup partialMatrix) := by
  induction n generalizing row with
  | zero => rfl
  | succ n ih =>
    rw [recoverMatrix.rows, ih, List.range'_succ, List.mapM_cons]
    cases recoverMatrixRow setup partialMatrix row with
    | error e => rfl
    | ok first =>
      cases (List.range' (row + 1) n).mapM (recoverMatrixRow setup partialMatrix) with
      | error e => rfl
      | ok rest => rfl

/-- The recovered matrix is the flattened list of its rows, each recovered in turn. -/
theorem recoverMatrix_eq (setup : TrustedSetup) (partialMatrix : List MatrixEntry)
    (count : UInt64) :
    recoverMatrix setup partialMatrix count =
      (fun rows => rows.flatten) <$>
        (List.range count.toNat).mapM (recoverMatrixRow setup partialMatrix) := by
  rw [recoverMatrix, recoverMatrix_rows_eq, List.range_eq_range']

/-- Recovering the matrix of some blobs from the columns that a filter keeps gives the matrix.

A row has 128 columns: Fulu data availability sampling core specification, §Size parameters.

It recovers the matrix from at least half of them, §Reconstruction and cross-seeding. -/
theorem recoverMatrix_computeMatrix {setup : TrustedSetup} {blobs : List Blob}
    -- The matrix of the blobs is computed.
    {matrix : List MatrixEntry} (computed : computeMatrix setup blobs = .ok matrix)
    -- A filter on the column indices.
    (keep : DataAvailability.ColumnIndex → Bool)
    -- The filter must keep at least half of the 128 columns.
    (enough : CELLS_PER_EXT_BLOB / 2 ≤
      ((List.range CELLS_PER_EXT_BLOB).filter fun c => keep c.toUInt64).length)
    -- The number of blobs fits in 64 bits, the type of a row index.
    (fits : blobs.length < 2 ^ 64) :
    -- The recovery from the kept entries, with one row per blob, gives the whole matrix.
    recoverMatrix setup (matrix.filter fun e => keep e.columnIndex) blobs.length.toUInt64 =
      .ok matrix := by
  obtain ⟨rows, computedRows, rfl⟩ := computeMatrix_eq_ok_iff.mp computed
  -- Each row of the matrix holds the cells and proofs of a polynomial of 4096 coefficients.
  --
  -- A blob has 4096 coefficients: Deneb beacon chain specification, §Presets, Blob.
  have hlen : rows.length = blobs.length := by
    have := Base.mapM_ok_length computedRows
    simp only [List.length_zipIdx] at this
    omega
  have hrow : ∀ i (hi : i < blobs.length), ∃ p : PolynomialCoeff,
      p.size = FIELD_ELEMENTS_PER_BLOB ∧
      rows[i]'(hlen ▸ hi) =
        matrixRowOfCells i.toUInt64 (fk20CellsAndProofs setup p).1
            (fk20CellsAndProofs setup p).2 := by
    intro i hi
    have step := Base.mapM_ok_getElem computedRows i (by rw [List.length_zipIdx]; exact hi)
    simp only [List.getElem_zipIdx, Nat.zero_add, computeMatrixRow] at step
    cases computedCp : computeCellsAndKzgProofs setup blobs[i] with
    | error e =>
      rw [computedCp] at step
      cases step
    | ok cp =>
      rw [computedCp] at step
      obtain ⟨p, hp, rfl⟩ := computeCellsAndKzgProofs_ok_fk20 computedCp
      exact ⟨p, hp, (Except.ok.inj step).symm⟩
  -- Row `j` of the kept entries is the part of row `j` of the matrix that the filter keeps.
  have hselect : ∀ j < blobs.length,
      ((rows.flatten.filter fun e => keep e.columnIndex).filter
          fun e => decide (e.rowIndex = j.toUInt64)) =
        rows[j]!.filter fun e => keep e.columnIndex := by
    intro j hj
    have hrows : rows.flatten = ((List.range blobs.length).map fun k => rows[k]!).flatten := by
      congr 1
      apply List.ext_getElem (by simp [hlen])
      intro k h₁ h₂
      simp only [List.getElem_map, List.getElem_range]
      rw [getElem!_pos rows k h₁]
    rw [hrows, List.filter_flatten, List.filter_flatten, List.map_map, List.map_map]
    rw [← flatten_map_range_ite (rows[j]!.filter fun e => keep e.columnIndex) hj]
    congr 1
    apply List.map_congr_left
    intro k hk
    have hk' := List.mem_range.mp hk
    obtain ⟨p, hp, hpk⟩ := hrow k hk'
    simp only [Function.comp, getElem!_pos rows k (hlen ▸ hk'), hpk,
        filter_matrixRowOfCells_fk20 _ _ _ hp]
    by_cases same : k = j
    · subst same
      simp only [↓reduceIte]
      rw [getElem!_pos rows k (hlen ▸ hk'), hpk,
        filter_matrixRowOfCells_fk20 _ _ _ hp, List.filter_eq_self.mpr]
      intro e he
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp he
      simp
    · simp only [same, ↓reduceIte]
      rw [List.filter_eq_nil_iff]
      intro e he
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp he
      have differ : k.toUInt64 ≠ j.toUInt64 := fun eq => same (by
        have := congrArg UInt64.toNat eq
        rwa [Uint64.toNat_toUInt64 (by omega), Uint64.toNat_toUInt64 (by omega)] at this)
      simpa using differ
  -- The kept columns are ascending and below 128.
  have hkeptlt : ∀ c ∈ (List.range CELLS_PER_EXT_BLOB).filter (fun c => keep c.toUInt64),
      c < CELLS_PER_EXT_BLOB := fun c hc => List.mem_range.mp (List.mem_filter.mp hc).1
  have hsorted : ((List.range CELLS_PER_EXT_BLOB).filter fun c => keep c.toUInt64).Pairwise
      (· < ·) := List.pairwise_lt_range.filter _
  rw [recoverMatrix_eq, Uint64.toNat_toUInt64 fits]
  rw [Base.mapM_eq_ok_map (g := fun j => rows[j]!) ?_]
  · have hrows : ((List.range blobs.length).map fun j => rows[j]!) = rows := by
      apply List.ext_getElem (by simp [hlen])
      intro k h₁ h₂
      simp only [List.getElem_map, List.getElem_range]
      rw [getElem!_pos rows k h₂]
    rw [hrows]
    rfl
  intro j hj
  have hj' := List.mem_range.mp hj
  obtain ⟨p, hp, hpj⟩ := hrow j hj'
  unfold recoverMatrixRow
  simp only [hselect j hj', getElem!_pos rows j (hlen ▸ hj'), hpj,
      filter_matrixRowOfCells_fk20 _ _ _ hp,
    List.map_map]
  have hidx : List.map ((fun x => UInt64.toNat x.columnIndex) ∘ fun c =>
      (⟨(fk20CellsAndProofs setup p).1[c]!, (fk20CellsAndProofs setup p).2[c]!, c.toUInt64,
        j.toUInt64⟩ : MatrixEntry))
      ((List.range CELLS_PER_EXT_BLOB).filter fun c => keep c.toUInt64) =
      (List.range CELLS_PER_EXT_BLOB).filter fun c => keep c.toUInt64 := by
    conv_rhs => rw [← List.map_id ((List.range CELLS_PER_EXT_BLOB).filter fun c => keep c.toUInt64)]
    apply List.map_congr_left
    intro c hc
    exact Uint64.toNat_toUInt64 (Nat.lt_trans (hkeptlt c hc) (by decide))
  have hcells : (List.map ((fun x => x.cell) ∘ fun c =>
      (⟨(fk20CellsAndProofs setup p).1[c]!, (fk20CellsAndProofs setup p).2[c]!, c.toUInt64,
        j.toUInt64⟩ : MatrixEntry))
      ((List.range CELLS_PER_EXT_BLOB).filter fun c => keep c.toUInt64)).toArray =
      ((List.range CELLS_PER_EXT_BLOB).filter fun c => keep c.toUInt64).toArray.map
        fun c => (fk20CellsAndProofs setup p).1[c]! := by
    simp
  have hbound : ((List.range CELLS_PER_EXT_BLOB).filter fun c => keep c.toUInt64).toArray.any
      (· ≥ CELLS_PER_EXT_BLOB) = false := by
    rw [Array.any_eq_false]
    intro i hi
    simpa using hkeptlt _ (List.getElem_mem (by simpa using hi))
  rw [hidx, hcells, recoverCellsAndKzgProofs_fk20 setup hp (by simpa using enough) hbound
    (ascending_check_false hsorted)]
  rfl

/-- **The check of the proofs of a sidecar is the batch check of its column.**

The column holds the commitments of the sidecar, its index, its cells and its proofs.

Before Gloas, the type of the commitments allows at most `MAX_BLOB_COMMITMENTS_PER_BLOCK` of them.

A check that returns a verdict has as many cells as commitments, so the column has at most as many.

The games of columns of PeerDAS state position-binding and code-binding for that check.
-/
theorem verifyDataColumnSidecarKzgProofs_eq_verify {preset : Preset} {fork : Fork}
    -- A trusted setup and a sidecar.
    (setup : TrustedSetup) (sidecar : DataColumnSidecar preset fork)
    -- The commitments of the bid, which the cells answer to from Gloas on.
    (bidCommitments : Since .glamsterdam fork (BlobKZGCommitments preset fork)) :
    -- The proof check is the batch check, with an error read as false.
    verifyDataColumnSidecarKzgProofs setup sidecar bidCommitments =
      (ColumnBatch.verify setup
          -- The batch holds the commitments, the index of the column, its cells and its proofs.
          { commitments := (sidecar.commitments bidCommitments).data.map (·.bytes)
            cellIndex := sidecar.index.toNat
            cells := sidecar.column.data
            proofs := sidecar.kzgProofs.data.map (·.bytes) }).toOption.getD false :=
  rfl

/-- A column whose cells do not number its commitments fails its proof check.

The batch check fails on such input, and the source catches that as false. -/
theorem verifyDataColumnSidecarKzgProofs_of_size_ne {preset : Preset} {fork : Fork}
    (setup : TrustedSetup) (sidecar : DataColumnSidecar preset fork)
    (bidCommitments : Since .glamsterdam fork (BlobKZGCommitments preset fork))
    (unequal : sidecar.column.data.size ≠ (sidecar.commitments bidCommitments).data.size) :
    verifyDataColumnSidecarKzgProofs setup sidecar bidCommitments = false := by
  unfold verifyDataColumnSidecarKzgProofs
  rw [verifyCellKzgProofBatch_cells_mismatch setup (by simpa using unequal)]
  rfl

/-- The column builder succeeds on full rows, with one row per commitment before Gloas. -/
theorem getDataColumnSidecars_exists_ok {preset : Preset} {fork : Fork}
    {header : Until .glamsterdam fork SignedBeaconBlockHeader}
    {commitments : Until .glamsterdam fork (BlobKZGCommitments preset fork)}
    {branch : Until .glamsterdam fork
      (Vector Bytes32 preset.KZG_COMMITMENTS_INCLUSION_PROOF_DEPTH.toNat)}
    {root : Since .glamsterdam fork Root} {slot : Since .glamsterdam fork Slot}
    {rows : List (Array Cell × Array KZGProof)}
    -- Each row has a cell and a proof for every column.
    (full : ∀ row ∈ rows, preset.NUMBER_OF_COLUMNS.toNat ≤ row.1.size ∧
      preset.NUMBER_OF_COLUMNS.toNat ≤ row.2.size)
    -- Before Gloas, there are as many rows as commitments.
    (counted : ∀ beforeGloas : fork < .glamsterdam,
      rows.length = (commitments beforeGloas).data.size)
    -- From Gloas, there are at most `MAX_BLOB_COMMITMENTS_PER_BLOCK` rows.
    (bounded : .glamsterdam ≤ fork → rows.length ≤ preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat) :
    -- The column builder succeeds with some list of sidecars.
    ∃ sidecars, getDataColumnSidecars preset header commitments branch root slot rows =
      .ok sidecars := by
  cases built : getDataColumnSidecars preset header commitments branch root slot rows with
  | ok sidecars => exact ⟨sidecars, rfl⟩
  | error e =>
    exfalso
    unfold getDataColumnSidecars at built
    dsimp only at built
    -- Before Gloas the count of rows is the count of commitments, so the count check passes.
    by_cases before : fork < .glamsterdam
    on_goal 1 =>
      simp only [before, ↓reduceDIte, counted before, ne_eq, not_true_eq_false, ↓reduceIte]
        at built
    on_goal 2 => simp only [before, ↓reduceDIte] at built
    all_goals
      split at built
      · cases built
      obtain ⟨i, member, failed⟩ := exists_mem_of_mapM_error built
      have inside : i < preset.NUMBER_OF_COLUMNS.toNat := List.mem_range.mp member
      rcases bind_eq_error failed with bad | ⟨cells, picked, failed⟩
      · obtain ⟨⟨cs, ps⟩, rowMember, step⟩ := exists_mem_of_mapM_error bad
        simp only at step
        split at step
        · cases step
        · rename_i missing
          rw [Array.getElem?_eq_none_iff] at missing
          have : preset.NUMBER_OF_COLUMNS.toNat ≤ cs.size := (full _ rowMember).1
          omega
      rcases bind_eq_error failed with bad | ⟨proofs, proved, failed⟩
      · obtain ⟨⟨cs, ps⟩, rowMember, step⟩ := exists_mem_of_mapM_error bad
        simp only at step
        split at step
        · cases step
        · rename_i missing
          rw [Array.getElem?_eq_none_iff] at missing
          have : preset.NUMBER_OF_COLUMNS.toNat ≤ ps.size := (full _ rowMember).2
          omega
      -- The column has one cell and one proof per row, within the limit.
      have rowsBound : rows.length ≤ preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat := by
        by_cases gloas : .glamsterdam ≤ fork
        · exact bounded gloas
        · have early : fork < .glamsterdam := Nat.lt_of_not_le gloas
          rw [counted early]
          exact (commitments early).size_le early
      have cellsBound : cells.toArray.size ≤ preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat := by
        rw [List.size_toArray, mapM_ok_length picked]
        exact rowsBound
      have proofsBound : proofs.toArray.size ≤ preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat := by
        rw [List.size_toArray, mapM_ok_length proved]
        exact rowsBound
      rw [dite_eq_left cellsBound, dite_eq_left proofsBound] at failed
      cases failed

/-- The column builder succeeds on the rows of blobs, under a preset of at most 128 columns.

The Fulu data availability sampling core specification gives 128, §Size parameters. -/
theorem getDataColumnSidecars_exists_ok_of_computed {preset : Preset} {fork : Fork}
    {setup : TrustedSetup}
    {header : Until .glamsterdam fork SignedBeaconBlockHeader}
    {commitments : Until .glamsterdam fork (BlobKZGCommitments preset fork)}
    {branch : Until .glamsterdam fork
      (Vector Bytes32 preset.KZG_COMMITMENTS_INCLUSION_PROOF_DEPTH.toNat)}
    {root : Since .glamsterdam fork Root} {slot : Since .glamsterdam fork Slot}
    {blobs : List Blob} {rows : List (Array Cell × Array KZGProof)}
    -- The preset has at most one column per cell of an extended blob.
    (columns : preset.NUMBER_OF_COLUMNS.toNat ≤ Cryptography.Kzg.Constants.CELLS_PER_EXT_BLOB)
    -- The rows are the cells and proofs of the blobs, in order.
    (computed : blobs.mapM (computeCellsAndKzgProofs setup) = .ok rows)
    -- Before Gloas, there are as many blobs as commitments.
    (counted : ∀ beforeGloas : fork < .glamsterdam,
      blobs.length = (commitments beforeGloas).data.size)
    -- From Gloas, there are at most `MAX_BLOB_COMMITMENTS_PER_BLOCK` blobs.
    (bounded : .glamsterdam ≤ fork → blobs.length ≤ preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat) :
    -- The column builder succeeds with some list of sidecars.
    ∃ sidecars, getDataColumnSidecars preset header commitments branch root slot rows =
      .ok sidecars := by
  refine getDataColumnSidecars_exists_ok (fun row member => ?_)
    (fun before => (mapM_ok_length computed).trans (counted before))
    fun gloas => by rw [mapM_ok_length computed]; exact bounded gloas
  -- Each row is computed from a blob, so it has a cell and a proof for each of the 128 cells.
  obtain ⟨blob, -, rowOk⟩ := mapM_ok_mem computed row member
  obtain ⟨cellsSize, proofsSize⟩ := size_computeCellsAndKzgProofs rowOk
  omega

/-- Each sidecar that the column builder makes from the rows of blobs passes the batch check. -/
theorem verifyDataColumnSidecarKzgProofs_of_getDataColumnSidecars {preset : Preset} {fork : Fork}
    {setup : TrustedSetup}
    -- The trusted setup is well formed for some secret `τ`.
    {τ : Cryptography.Bls.Fr} (wellFormed : setup.WellFormed τ)
    {header : Until .glamsterdam fork SignedBeaconBlockHeader}
    {commitments : Until .glamsterdam fork (BlobKZGCommitments preset fork)}
    {branch : Until .glamsterdam fork
      (Vector Bytes32 preset.KZG_COMMITMENTS_INCLUSION_PROOF_DEPTH.toNat)}
    {root : Since .glamsterdam fork Root} {slot : Since .glamsterdam fork Slot}
    {bidCommitments : Since .glamsterdam fork (BlobKZGCommitments preset fork)}
    {blobs : List Blob} {rows : List (Array Cell × Array KZGProof)}
    {sidecars : List (DataColumnSidecar preset fork)}
    -- The rows are the cells and proofs of the blobs, in order.
    (computed : blobs.mapM (computeCellsAndKzgProofs setup) = .ok rows)
    -- Before Gloas, the carried commitments are those of the blobs, in order.
    (carried : ∀ beforeGloas : fork < .glamsterdam,
      blobs.mapM (blobToKzgCommitment setup) = .ok (commitments beforeGloas).data.toList)
    -- From Gloas, the commitments of the bid are those of the blobs, in order.
    (bid : ∀ gloas : .glamsterdam ≤ fork,
      blobs.mapM (blobToKzgCommitment setup) = .ok (bidCommitments gloas).data.toList)
    -- The column builder makes the sidecars `sidecars` from its inputs and the rows `rows`.
    (built : getDataColumnSidecars preset header commitments branch root slot rows = .ok sidecars) :
    -- Each of those sidecars passes the batch check of its cells and proofs.
    ∀ sidecar ∈ sidecars,
      verifyDataColumnSidecarKzgProofs setup sidecar bidCommitments = true := by
  obtain ⟨-, entries⟩ := getDataColumnSidecars_spec built
  intro sidecar member
  obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem member
  obtain ⟨indexed, cellsOf, proofsOf, carriedOf, -⟩ := entries i inside
  -- The commitments of the sidecar, carried or in the bid, are those of the blobs, in order.
  have committed : blobs.mapM (blobToKzgCommitment setup) =
      .ok (sidecars[i].commitments bidCommitments).data.toList := by
    unfold DataColumnSidecar.commitments
    split
    · rename_i before
      rw [carriedOf]
      exact carried before
    · exact bid (not_lt_glamsterdam ‹_›)
  have rowCount := mapM_ok_length computed
  have commitCount := mapM_ok_length committed
  obtain ⟨-, -, cellCount, proofCount⟩ := shape_of_mem_getDataColumnSidecars built member
  simp only [Array.length_toList] at commitCount
  unfold verifyDataColumnSidecarKzgProofs
  refine getD_toOption_of_ok ?_
  refine verifyCellKzgProofBatch_computeCellsAndKzgProofs wellFormed (by simp; omega)
    (by simp; omega) (by simp; omega) fun k hk => ?_
  simp only [Array.size_map] at hk
  have hb : k < blobs.length := by omega
  have hr : k < rows.length := by omega
  -- Entry `k` of the column is the cell at the index of the column in row `k`.
  have cellK := congrArg (·[k]?) cellsOf
  have proofK := congrArg (·[k]?) proofsOf
  simp only [List.getElem?_map, List.getElem?_eq_getElem hr, Option.map_some] at cellK proofK
  rw [List.getElem?_eq_getElem (by simp; omega)] at cellK proofK
  simp only [Option.map_some, Option.some.injEq, Array.getElem_toList] at cellK proofK
  have rowOk := mapM_ok_getElem computed k hb
  have commitOk := mapM_ok_getElem committed k hb
  have present : i < rows[k].1.size := by
    rcases h : rows[k].1[i]? with _ | cell
    · rw [h] at cellK; cases cellK
    · exact (Array.getElem?_eq_some_iff.mp h).1
  -- A computed row has the 128 cells and proofs of an extended blob.
  --
  -- The Fulu data availability sampling core specification gives 128, §Size parameters.
  have sizes := size_computeCellsAndKzgProofs rowOk
  -- Index `i` fits in 64 bits, since it is below the 128 cells of a row.
  have small : (i.toUInt64).toNat = i := Uint64.toNat_toUInt64 (by
    have : Cryptography.Kzg.Constants.CELLS_PER_EXT_BLOB = 128 := by decide
    omega)
  have hc : k < sidecars[i].column.data.size := by omega
  have hp : k < sidecars[i].kzgProofs.data.size := by omega
  have hm : k < (sidecars[i].commitments bidCommitments).data.size := by omega
  -- The index of every cell of the column is that of the column.
  have position : (Array.replicate sidecars[i].column.data.size
      (UInt64.toNat sidecars[i].index))[k]! = i := by
    rw [getElem!_pos _ _ (by simp; omega), Array.getElem_replicate, indexed, small]
  refine ⟨blobs[k], rows[k].1, rows[k].2, ?_, rowOk, ?_, ?_, ?_⟩
  · rw [commitOk]
    simp [getElem!_pos, hm]
  · rw [position, ← sizes.1]
    exact present
  · rw [position, getElem!_pos sidecars[i].column.data k hc, getElem!_pos rows[k].1 i present]
    rw [Array.getElem?_eq_getElem present, Option.some.injEq] at cellK
    exact cellK
  · have presentProof : i < rows[k].2.size := by rw [sizes.2, ← sizes.1]; exact present
    rw [position, getElem!_pos (sidecars[i].kzgProofs.data.map (·.bytes)) k (by simp; omega),
      getElem!_pos rows[k].2 i presentProof, Array.getElem_map]
    rw [Array.getElem?_eq_getElem presentProof, Option.some.injEq] at proofK
    rw [proofK]

end Matrix

end EthLib.Consensus
