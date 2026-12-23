module

public import EthLib.Consensus.LightClient.Upgrade
public import EthLib.Consensus.Proofs.LightClient.Containers
public import EthLib.Consensus.Proofs.LightClient.FullNode
public import EthLib.Serialization.Proofs.Ssz.Type.ValueEquality
import EthLib.Base.Proofs.Bytes

/-!
# Proofs: the upgrade of light client data to a later fork

An upgrade keeps the beacon header of a light client header, and the beacon headers of a store.

It keeps a valid header valid, under conditions on its slot and on the configuration.

The upgrade of an Electra header to Gloas succeeds when the logs bloom of the preset is not empty.

Upgrading a header in two fork steps agrees with upgrading it directly.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-- An Electra header with the SSZ value of the empty one has the beacon header of the empty one. -/
private theorem beacon_of_same {header : LightClientHeader preset .pectra}
    (same : sameSszValue header (LightClientHeader.empty preset .pectra) = true) :
    header.beacon = (LightClientHeader.empty preset .pectra).beacon :=
  LightClientHeader.beacon_eq_of_sameSszValue same

/-- The Gloas header of an Electra header keeps the beacon header. -/
theorem LightClientHeader.toGloas_beacon {config : Config} {post : Fork}
    {gloas : .glamsterdam ≤ post} {header : LightClientHeader preset .pectra}
    {upgraded : LightClientHeader preset post}
    (computed : header.toGloas config gloas = .ok upgraded) :
    upgraded.beacon = header.beacon := by
  unfold LightClientHeader.toGloas at computed
  split at computed
  · -- The empty header stays empty, and an Electra header equal to it has its beacon header.
    rename_i empty
    cases computed
    exact (beacon_of_same empty).symm
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; done)
    | (cases computed; rfl)

/-- The Gloas header of an Electra header exists when the logs bloom of the preset is not empty. -/
theorem LightClientHeader.toGloas_ok [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] {config : Config}
    {post : Fork} (gloas : .glamsterdam ≤ post) (header : LightClientHeader preset .pectra) :
    ∃ upgraded, header.toGloas config gloas = .ok upgraded := by
  -- A proof of at most five nodes, then the old branch of four, fits the Gloas depth of eleven.
  have fits : ∀ proof : List Bytes32, proof.length ≤ 5 → ∃ branch,
      branchVector (executionBranchGindex post).log2 (normalizeMerkleBranch
        (proof ++ (header.executionBranch (by decide)).toList) EXECUTION_BLOCK_HASH_GINDEX_GLOAS) =
        .ok branch := by
    intro proof short
    have deep : (executionBranchGindex post).log2 = 11 := by
      simp [executionBranchGindex, gloas, EXECUTION_BLOCK_HASH_GINDEX_GLOAS]
    have old : (executionBranchGindex Fork.pectra).log2 = 4 := by
      simp [executionBranchGindex, EXECUTION_PAYLOAD_GINDEX,
        show ¬ Fork.glamsterdam ≤ Fork.pectra by decide]
    have target : EXECUTION_BLOCK_HASH_GINDEX_GLOAS.log2 = 11 := by
      simp [EXECUTION_BLOCK_HASH_GINDEX_GLOAS]
    have size : (normalizeMerkleBranch (proof ++ (header.executionBranch (by decide)).toList)
        EXECUTION_BLOCK_HASH_GINDEX_GLOAS).toArray.size = (executionBranchGindex post).log2 := by
      simp only [normalizeMerkleBranch, List.size_toArray, List.length_append,
        List.length_replicate, Vector.length_toList, target, old, deep]
      omega
    unfold branchVector
    rw [Base.exactArray_of_size_eq _ size]
    exact ⟨_, rfl⟩
  unfold LightClientHeader.toGloas
  split
  · exact ⟨_, rfl⟩
  -- Every execution header is sized, and a non-empty logs bloom makes it a lawful SSZ type.
  --
  -- So the proof of its block hash exists, and the old branch follows it.
  simp only [bind, Except.bind, pure, Except.pure]
  split
  · -- From Deneb, the proof is that of the block hash in the execution header, five nodes.
    obtain ⟨-, proof, -, built, -⟩ := computeMerkleProof_isValidNormalizedMerkleBranch
      (header.execution ⟨by decide, by decide⟩) (ExecutionPayloadHeader.sized _)
      (by decide : 2 ≤ payloadHeaderBlockHashGindex Fork.pectra)
      (ExecutionPayloadHeader.nodeRoot_blockHash (by decide) (by decide) _)
    have long := computeMerkleProof_length _ (by decide) built
    rw [LightClientError.liftRoot_ok.mpr built]
    obtain ⟨branch, made⟩ := fits proof (by rw [long]; decide)
    simp only [made]
    exact ⟨_, rfl⟩
  split
  · -- From Capella, it is that of the block hash in the Capella form of the header, four nodes.
    obtain ⟨-, proof, -, built, -⟩ := computeMerkleProof_isValidNormalizedMerkleBranch
      ((header.execution ⟨by decide, by decide⟩).toCapella (by decide))
      (ExecutionPayloadHeader.sized _)
      (by decide : 2 ≤ payloadHeaderBlockHashGindex Fork.shapella)
      (ExecutionPayloadHeader.nodeRoot_blockHash (by decide) (by decide) _)
    have long := computeMerkleProof_length _ (by decide) built
    rw [LightClientError.liftRoot_ok.mpr built]
    obtain ⟨branch, made⟩ := fits proof (by rw [long]; decide)
    simp only [made]
    exact ⟨_, rfl⟩
  · -- Before Capella the hash and the branch are zero, with nothing to compute.
    exact ⟨_, rfl⟩

/-- A branch vector holds the list it was made from. -/
theorem branchVector_toList {depth : Nat} {branch : List Bytes32}
    {vector : Vector Bytes32 depth} (made : branchVector depth branch = .ok vector) :
    vector.toList = branch := by
  unfold branchVector at made
  cases read : Base.exactArray depth branch.toArray (Serialization.Ssz.Err.count depth) with
  | error e => simp [read, Except.mapError] at made
  | ok v =>
    simp only [read, Except.mapError, Except.ok.injEq] at made
    subst made
    exact congrArg Array.toList (Base.exactArray_eq_ok_iff.mp read)

/-- An accepted branch is as long as the depth of its index. -/
private theorem verifyMerkleProof_length {leaf root : Bytes} {branch : List Bytes} {index : Nat}
    (verified : verifyMerkleProof leaf branch index root = .ok true) :
    branch.length = Nat.log2 index := by
  obtain ⟨-, -, built⟩ := (verifyMerkleProof_eq_true_iff ..).mp verified
  exact (calculateMerkleRootUnchecked_shape built).1

/-- A valid branch by depth and subtree index verifies at the generalized index. -/
private theorem verifyMerkleProof_of_isValidMerkleBranch {leaf root : Bytes32}
    {branch : List Bytes32} {gindex subtree : Nat} (named : 2 ≤ gindex)
    (indexed : getSubtreeIndex gindex = .ok subtree)
    (valid : isValidMerkleBranch leaf branch (Nat.log2 gindex) subtree root = true) :
    verifyMerkleProof ⟨leaf.toArray⟩ (branch.map fun node => ⟨node.toArray⟩) gindex
      ⟨root.toArray⟩ = .ok true := by
  have depthIs : gindexDepth gindex = .ok (Nat.log2 gindex) := by
    simp [gindexDepth]
    omega
  simp only [getSubtreeIndex, depthIs, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
    gindexBelow] at indexed
  subst indexed
  rw [isValidMerkleBranch_iff_verifyMerkleProof (log2_pos named)
    (Nat.mod_lt _ (Nat.two_pow_pos _)), two_pow_log2_add_mod (by omega)] at valid
  exact valid

/-- A branch that verifies at an index passes the normalized check there, with zeros in front. -/
private theorem isValidNormalizedMerkleBranch_of_verify {leaf root : Bytes32}
    {branch : List Bytes32} {gindex target : Nat} (named : 2 ≤ gindex)
    (verified : verifyMerkleProof ⟨leaf.toArray⟩ (branch.map fun node => ⟨node.toArray⟩) gindex
      ⟨root.toArray⟩ = .ok true) :
    isValidNormalizedMerkleBranch leaf (normalizeMerkleBranch branch target) gindex root =
      .ok true := by
  have length := verifyMerkleProof_length verified
  rw [List.length_map] at length
  rw [isValidNormalizedMerkleBranch_normalize (by omega), isValidNormalizedMerkleBranch_iff named,
    length, Nat.sub_self, List.take_zero, List.drop_zero]
  exact ⟨by simp, verified⟩

/-- A container root from field roots that are untyped roots is the untyped root. -/
private theorem hashTreeRoot_of_fieldRoots {σ β : Type} [SszFields β] {names : List String}
    -- A value of a container type, made of its fields and built back from them.
    {fields : σ → β} {build : β → σ} (value : σ)
    -- The roots of the fields are those of their untyped values.
    (rootsAre : SszFields.roots (fields value) =
      ((SszFields.descs β).zip (SszFields.toValues (fields value))).mapM
        fun field => Serialization.Ssz.hashTreeRoot field.1 field.2)
    -- There is one untyped value for each field type.
    (paired : (SszFields.descs β).length = (SszFields.toValues (fields value)).length)
    {root : Bytes32}
    -- The value has the root `root` as a container.
    (rooted : @SszType.hashTreeRoot σ (SszType.container names fields build) value = .ok root) :
    -- The untyped container of the untyped fields has that root too.
    Serialization.Ssz.hashTreeRoot (.container names (SszFields.descs β))
      (.seq (SszFields.toValues (fields value))) = .ok ⟨root.toArray⟩ := by
  simp only [SszType.hashTreeRoot, Base.bind_ok_iff] at rooted
  obtain ⟨node, built, chunked⟩ := rooted
  rw [toChunk_ok_iff] at chunked
  subst chunked
  simp only [SszType.root, Base.bind_ok_iff, rootsAre] at built
  obtain ⟨roots, fieldRoots, summary⟩ := built
  rw [← hashTreeRoot_container_roots paired fieldRoots]
  exact summary

/-- The typed root of a payload header of Capella or Electra is the root of its untyped value.

This holds at every preset. -/
private theorem ExecutionPayloadHeader.hashTreeRoot_untyped {payloadFork : Fork}
    (named : payloadFork = .shapella ∨ payloadFork = .pectra)
    (execution : ExecutionPayloadHeader preset payloadFork) {root : Bytes32}
    (rooted : SszType.hashTreeRoot execution = .ok root) :
    Serialization.Ssz.hashTreeRoot (SszType.desc (ExecutionPayloadHeader preset payloadFork))
      (SszType.toValue execution) = .ok ⟨root.toArray⟩ := by
  -- Every field type takes the root of its untyped value.
  have bytes : ∀ {n : Nat} (field : Vector UInt8 n),
      SszType.root field =
        Serialization.Ssz.hashTreeRoot (SszType.desc (Vector UInt8 n)) (SszType.toValue field) :=
    fun _ => rfl
  have list : ∀ {n : Nat} (field : SszList UInt8 n),
      SszType.root field =
        Serialization.Ssz.hashTreeRoot (SszType.desc (SszList UInt8 n)) (SszType.toValue field) :=
    fun _ => rfl
  have word : ∀ field : UInt64,
      SszType.root field =
        Serialization.Ssz.hashTreeRoot (SszType.desc UInt64) (SszType.toValue field) :=
    fun _ => rfl
  have wide : ∀ field : U256,
      SszType.root field =
        Serialization.Ssz.hashTreeRoot (SszType.desc U256) (SszType.toValue field) :=
    fun _ => rfl
  rcases named with rfl | rfl
  all_goals
    have untyped := hashTreeRoot_of_fieldRoots execution (rooted := rooted)
      (by simp +decide [SszFields.roots, SszFields.descs, SszFields.toValues, List.mapM_cons,
        bytes, list, word, wide]) rfl
    exact untyped

/-- The proof of a node of a value, then a branch from the value's root, proves the node. -/
private theorem computeMerkleProof_append {α : Type} [SszType α] (value : α)
    -- Three indices and a length, a leaf and two roots, a proof and a branch.
    {inner outer index target : Nat} {leaf root top : Bytes32} {proof rest : List Bytes32}
    -- The index `outer`, then the index `inner`, join into `index`.
    (joined : gindexConcat outer inner = .ok index)
    -- The index `inner` names a node below the root of the value.
    (named : 2 ≤ inner)
    -- The joined index names a node below the top root.
    (deep : 2 ≤ index)
    -- The node of the value at `inner` is `leaf`.
    (read : nodeRoot (SszType.desc α) (SszType.toValue value) inner = .ok ⟨leaf.toArray⟩)
    -- The value has the root `root`.
    (rooted : Serialization.Ssz.hashTreeRoot (SszType.desc α) (SszType.toValue value) =
      .ok ⟨root.toArray⟩)
    -- The proof of the node at `inner` is `proof`.
    (proved : computeMerkleProof value inner = .ok proof)
    -- The branch `rest` climbs from that root, at `outer`, to the root `top`.
    (climbs : verifyMerkleProof ⟨root.toArray⟩ (rest.map fun node => ⟨node.toArray⟩) outer
      ⟨top.toArray⟩ = .ok true) :
    -- The joined branch, with zeros in front, passes the normalized check at `index`.
    isValidNormalizedMerkleBranch leaf (normalizeMerkleBranch (proof ++ rest) target) index top =
      .ok true := by
  obtain ⟨indices, indexed⟩ := getBranchIndices_ok named
  obtain ⟨nodes, built, verified⟩ := buildProof_verifies _ _ _ rooted inner _ read indices indexed
  -- The proof is the built branch, each node read back as a vector.
  have same : nodes = proof.map fun node => ⟨node.toArray⟩ := by
    simp only [computeMerkleProof, built, bind, Except.bind] at proved
    simpa using (map_of_mapM_ok (p := fun node : Bytes32 => (⟨node.toArray⟩ : Bytes)) (q := id)
      (fun _ _ step => (toChunk_ok_iff.mp step).symm) proved).symm
  subst same
  apply isValidNormalizedMerkleBranch_of_verify deep
  rw [List.map_append]
  exact verifyMerkleProof_append joined verified climbs

/-- The Gloas header of a valid Electra header passes the header check too. -/
theorem LightClientHeader.isValidLightClientHeader_toGloas {config : Config} {post : Fork}
    -- A fork from Gloas, an Electra header and its upgrade.
    {gloas : .glamsterdam ≤ post} {header : LightClientHeader preset .pectra}
    {upgraded : LightClientHeader preset post}
    -- The Electra header is valid.
    (valid : isValidLightClientHeader config header = .ok true)
    -- It is not the empty header.
    (notEmpty : sameSszValue header (LightClientHeader.empty preset .pectra) = false)
    -- The configuration activates Capella no later than Deneb.
    (ordered : config.CAPELLA_FORK_EPOCH ≤ config.DENEB_FORK_EPOCH)
    -- The slot of the header is before the Gloas fork epoch.
    (beforeGloas : computeEpochAtSlot preset header.beacon.slot < config.GLOAS_FORK_EPOCH)
    -- The header upgrades to the Gloas header `upgraded`.
    (computed : header.toGloas config gloas = .ok upgraded) :
    -- That header is valid.
    isValidLightClientHeader config upgraded = .ok true := by
  -- The upgrade keeps the beacon header, so both checks read the epoch of one slot.
  have beacon := LightClientHeader.toGloas_beacon computed
  unfold LightClientHeader.toGloas at computed
  simp only [notEmpty, Bool.false_eq_true, ↓reduceIte] at computed
  unfold isValidLightClientHeader getLcExecutionRoot at valid
  unfold isValidLightClientHeader
  simp only [LightClientError.requireFork,
    show Fork.altair ≤ post from Nat.le_trans (by decide) gloas,
    show Fork.altair ≤ Fork.pectra by decide, show ¬ Fork.glamsterdam ≤ Fork.pectra by decide,
    show Fork.shapella ≤ Fork.pectra by decide, show Fork.dencun ≤ Fork.pectra by decide,
    ↓reduceIte, ↓reduceDIte, beacon, true_and] at valid ⊢
  -- The new header takes the Gloas branch of the check, at a slot before Gloas.
  simp only [dite_eq_left_of_eq_true (eq_true gloas)]
  simp only [UInt64.not_le.mpr beforeGloas, ↓reduceIte] at ⊢
  by_cases deneb : config.DENEB_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot
  · -- From Deneb, the proof of the block hash comes from the full execution header.
    have capella := UInt64.le_trans ordered deneb
    simp only [deneb, UInt64.not_lt.mpr deneb, UInt64.not_lt.mpr capella, false_and,
      ↓reduceIte, Base.bind_ok_iff] at valid computed ⊢
    obtain ⟨-, -, root, ⟨-, -, rooted⟩, subtree, indexed, climbs⟩ := valid
    obtain ⟨proof, proved, branch, made, built⟩ := computed
    simp only [pure, Except.pure, Except.ok.injEq] at built climbs
    subst built
    refine ⟨(), trivial, LightClientError.liftRoot_ok.mpr ?_⟩
    rw [branchVector_toList made]
    -- The new branch first proves the block hash inside the execution header.
    --
    -- It then climbs as the old branch did.
    exact computeMerkleProof_append _ gindexConcat_payloadHeaderBlockHash_deneb (by decide)
      (by decide) (ExecutionPayloadHeader.nodeRoot_blockHash (by decide) (by decide) _)
      (ExecutionPayloadHeader.hashTreeRoot_untyped (.inr rfl) _
        (LightClientError.liftRoot_ok.mp rooted)) (LightClientError.liftRoot_ok.mp proved)
      (verifyMerkleProof_of_isValidMerkleBranch (by decide)
        (LightClientError.liftRoot_ok.mp indexed) climbs)
  by_cases capella : config.CAPELLA_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot
  · -- Before Deneb, the proof of the block hash comes from the Capella execution header.
    simp only [deneb, capella, UInt64.not_lt.mpr capella, ↓reduceIte, Base.bind_ok_iff]
      at valid computed ⊢
    obtain ⟨-, -, valid⟩ := valid
    split at valid
    · simp [pure, Except.pure] at valid
    simp only [Base.bind_ok_iff] at valid
    obtain ⟨root, ⟨-, -, rooted⟩, subtree, indexed, climbs⟩ := valid
    obtain ⟨proof, proved, branch, made, built⟩ := computed
    simp only [pure, Except.pure, Except.ok.injEq] at built climbs
    subst built
    refine ⟨(), trivial, LightClientError.liftRoot_ok.mpr ?_⟩
    rw [branchVector_toList made]
    -- The new branch first proves the block hash inside the execution header.
    --
    -- It then climbs as the old branch did.
    exact computeMerkleProof_append _ gindexConcat_payloadHeaderBlockHash_capella (by decide)
      (by decide) (ExecutionPayloadHeader.nodeRoot_blockHash (by decide) (by decide) _)
      (ExecutionPayloadHeader.hashTreeRoot_untyped (.inl rfl) _
        (LightClientError.liftRoot_ok.mp rooted)) (LightClientError.liftRoot_ok.mp proved)
      (verifyMerkleProof_of_isValidMerkleBranch (by decide)
        (LightClientError.liftRoot_ok.mp indexed) climbs)
  · -- Before Capella, the upgrade gives a zero block hash and a zero branch.
    simp only [deneb, capella, ↓reduceIte] at computed ⊢
    simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    simp [pure, Except.pure, bind, Except.bind]

/-- An upgraded header keeps the beacon header. -/
theorem LightClientHeader.upgrade_beacon {config : Config} {pre post : Fork}
    {later : pre ≤ post} {header : LightClientHeader preset pre}
    {upgraded : LightClientHeader preset post}
    (computed : header.upgrade config post later = .ok upgraded) :
    upgraded.beacon = header.beacon := by
  unfold LightClientHeader.upgrade at computed
  split at computed
  · cases computed
    rfl
  split at computed
  · exact (toGloas_beacon computed).trans rfl
  · cases computed
    rfl

/-- Before Gloas, the upgrade of a header from Capella carries the upgraded execution header.

Each field of the execution header carries over, and a field of a later fork is zero. -/
theorem LightClientHeader.upgrade_execution {config : Config} {pre post : Fork}
    {later : pre ≤ post} (capella : .shapella ≤ pre) (postBefore : post < .glamsterdam)
    {header : LightClientHeader preset pre} {upgraded : LightClientHeader preset post}
    (computed : header.upgrade config post later = .ok upgraded) :
    upgraded.execution ⟨Nat.le_trans capella later, postBefore⟩ =
      (header.execution ⟨capella, Nat.lt_of_le_of_lt later postBefore⟩).upgrade post := by
  have early : ¬ Fork.glamsterdam ≤ pre := Nat.not_le_of_lt (Nat.lt_of_le_of_lt later postBefore)
  have postEarly : ¬ Fork.glamsterdam ≤ post := Nat.not_le_of_lt postBefore
  unfold LightClientHeader.upgrade at computed
  simp only [early, postEarly, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  simp [LightClientHeader.upgradeFields, capella]

/-- A payload header with the empty SSZ value keeps it when upgraded.

Both forks are from Capella.

The fields that only the later fork has are zero, as in the empty header. -/
private theorem sameSszValue_upgrade_empty {pre post : Fork} (capella : .shapella ≤ pre)
    (postCapella : .shapella ≤ post) (header : ExecutionPayloadHeader preset pre)
    (same : sameSszValue header (ExecutionPayloadHeader.empty preset pre) = true) :
    sameSszValue (header.upgrade post) (ExecutionPayloadHeader.empty preset post) = true := by
  unfold sameSszValue at same ⊢
  rw [beq_iff_eq] at same ⊢
  by_cases deneb : Fork.dencun ≤ pre <;> by_cases postDeneb : Fork.dencun ≤ post <;>
  simp [SszType.toValue, SszFields.toValues, ExecutionPayloadHeader.upgrade,
    ExecutionPayloadHeader.empty, capella, postCapella, deneb, postDeneb] at same ⊢ <;>
  first | exact same | tauto

/-- Dropping an upgraded payload header to Capella gives the same header as dropping the old one.

Both forks are from Capella. -/
private theorem ExecutionPayloadHeader.toCapella_upgrade {pre post : Fork}
    (capella : .shapella ≤ pre) (postCapella : .shapella ≤ post)
    (execution : ExecutionPayloadHeader preset pre) :
    (execution.upgrade post).toCapella postCapella = execution.toCapella capella := by
  simp [ExecutionPayloadHeader.upgrade, ExecutionPayloadHeader.toCapella, capella]

/-- A payload header from Deneb keeps its root when upgraded to another fork from Deneb.

The two forks give it the same fields and the same field names. -/
theorem ExecutionPayloadHeader.hashTreeRoot_upgrade {pre post : Fork}
    (deneb : .dencun ≤ pre) (postDeneb : .dencun ≤ post)
    (execution : ExecutionPayloadHeader preset pre) :
    SszType.hashTreeRoot (execution.upgrade post) = SszType.hashTreeRoot execution := by
  have capella : Fork.shapella ≤ pre := Nat.le_trans (by decide) deneb
  have postCapella : Fork.shapella ≤ post := Nat.le_trans (by decide) postDeneb
  simp [SszType.hashTreeRoot, SszType.root, SszFields.roots, ExecutionPayloadHeader.upgrade,
    ExecutionPayloadHeader.names, sinceNames, capella, deneb, postCapella, postDeneb]

/-- A vector cast to an equal length is all zero exactly when the vector is. -/
private theorem cast_beq_replicate {n m : Nat} (h : n = m) (v : Vector Bytes32 n) :
    (v.cast h == Vector.replicate m ZERO_HASH) = (v == Vector.replicate n ZERO_HASH) := by
  subst h
  rfl

/-- A vector cast to an equal length keeps its list. -/
private theorem cast_toList {n m : Nat} (h : n = m) (v : Vector Bytes32 n) :
    (v.cast h).toList = v.toList := by
  subst h
  rfl

/-- An upgraded header keeps the execution root of the header. -/
private theorem root_upgradeFields {config : Config}
    {pre post : Fork}
    -- The fork of the header is Capella or later.
    (capella : .shapella ≤ pre)
    -- So is the fork of the upgrade.
    (postCapella : .shapella ≤ post)
    -- The fork of the header is before Gloas.
    (before : pre < .glamsterdam)
    -- So is the fork of the upgrade.
    (postBefore : post < .glamsterdam)
    {header : LightClientHeader preset pre}
    -- The header is from Deneb, or its slot is before the Deneb fork epoch.
    (denebSlot : .dencun ≤ pre ∨
      computeEpochAtSlot preset header.beacon.slot < config.DENEB_FORK_EPOCH)
    -- A header from Deneb upgrades to a fork from Deneb.
    (keepsDeneb : .dencun ≤ pre → .dencun ≤ post) :
    -- The execution root of the upgrade is that of the header.
    getLcExecutionRoot config (header.upgradeFields post before postBefore) =
      getLcExecutionRoot config header := by
  have early : ¬ Fork.glamsterdam ≤ pre := Nat.not_le_of_lt before
  have postEarly : ¬ Fork.glamsterdam ≤ post := Nat.not_le_of_lt postBefore
  have exec : ∀ h, (header.upgradeFields post before postBefore).execution h =
      (header.execution ⟨capella, before⟩).upgrade post := fun h => by
    simp [LightClientHeader.upgradeFields, capella]
  have beacon : (header.upgradeFields post before postBefore).beacon = header.beacon := rfl
  have altair : Fork.altair ≤ pre := Nat.le_trans (by decide) capella
  have postAltair : Fork.altair ≤ post := Nat.le_trans (by decide) postCapella
  unfold getLcExecutionRoot
  simp only [LightClientError.requireFork, altair, postAltair, beacon, early, postEarly, capella,
    postCapella, ↓reduceIte, ↓reduceDIte, exec]
  rcases denebSlot with deneb | deneb
  · have postDeneb := keepsDeneb deneb
    simp only [deneb, postDeneb, true_and,
      ExecutionPayloadHeader.hashTreeRoot_upgrade deneb postDeneb,
      ExecutionPayloadHeader.toCapella_upgrade capella postCapella]
  · have notDeneb := UInt64.not_le.mpr deneb
    simp only [notDeneb, and_false, ↓reduceIte,
      ExecutionPayloadHeader.toCapella_upgrade capella postCapella]

/-- Before Gloas, the header of another fork with the fields of a valid header is valid too. -/
theorem LightClientHeader.isValidLightClientHeader_upgradeFields {config : Config}
    {pre post : Fork}
    -- The other fork is Altair or later.
    (postAltair : .altair ≤ post)
    -- It keeps the fields of Capella that the header has.
    (keepsCapella : .shapella ≤ pre → .shapella ≤ post)
    -- It keeps the fields of Deneb that the header has.
    (keepsDeneb : .dencun ≤ pre → .dencun ≤ post)
    -- The fork of the header is before Gloas.
    (before : pre < .glamsterdam)
    -- So is the other fork.
    (postBefore : post < .glamsterdam)
    {header : LightClientHeader preset pre}
    -- The header is valid.
    (valid : isValidLightClientHeader config header = .ok true)
    -- A header without the fields of Capella has a slot before Capella.
    (capellaSlot : .shapella ≤ pre ∨
      computeEpochAtSlot preset header.beacon.slot < config.CAPELLA_FORK_EPOCH)
    -- A header without the fields of Deneb has a slot before Deneb.
    (denebSlot : .dencun ≤ pre ∨
      computeEpochAtSlot preset header.beacon.slot < config.DENEB_FORK_EPOCH) :
    -- The header with its fields at the other fork is valid.
    isValidLightClientHeader config (header.upgradeFields post before postBefore) = .ok true := by
  have beacon : (header.upgradeFields post before postBefore).beacon = header.beacon := rfl
  have early : ¬ Fork.glamsterdam ≤ pre := Nat.not_le_of_lt before
  have postEarly : ¬ Fork.glamsterdam ≤ post := Nat.not_le_of_lt postBefore
  by_cases altair : Fork.altair ≤ pre
  swap
  · simp [isValidLightClientHeader, LightClientError.requireFork, altair, bind, Except.bind]
      at valid
  by_cases capella : Fork.shapella ≤ pre
  · have postCapella := keepsCapella capella
    have exec : ∀ h, (header.upgradeFields post before postBefore).execution h =
        (header.execution ⟨capella, before⟩).upgrade post := fun h => by
      simp [LightClientHeader.upgradeFields, capella]
    have branch : ∀ h, ((header.upgradeFields post before postBefore).executionBranch h).toList =
        (header.executionBranch capella).toList := fun h => by
      simp only [LightClientHeader.upgradeFields, capella, ↓reduceDIte]
      exact cast_toList _ _
    have same : ∀ h, ((header.upgradeFields post before postBefore).executionBranch h ==
        Vector.replicate _ ZERO_HASH) = (header.executionBranch capella ==
        Vector.replicate _ ZERO_HASH) := fun h => by
      simp only [LightClientHeader.upgradeFields, capella, ↓reduceDIte]
      exact cast_beq_replicate _ _
    have root := root_upgradeFields (config := config) capella postCapella before postBefore
      (header := header) denebSlot keepsDeneb
    unfold isValidLightClientHeader at valid ⊢
    simp only [LightClientError.requireFork, altair, postAltair, early, postEarly, ↓reduceIte,
      ↓reduceDIte, beacon, capella, postCapella, exec, branch, same, root, bind, Except.bind]
        at valid ⊢
    by_cases pd : Fork.dencun ≤ pre
    · have pd' := keepsDeneb pd
      have blob : ∀ h, ((header.execution ⟨capella, before⟩).upgrade post).blobGasUsed h =
          (header.execution ⟨capella, before⟩).blobGasUsed pd := fun h => by
        simp [ExecutionPayloadHeader.upgrade, pd]
      have excess : ∀ h, ((header.execution ⟨capella, before⟩).upgrade post).excessBlobGas h =
          (header.execution ⟨capella, before⟩).excessBlobGas pd := fun h => by
        simp [ExecutionPayloadHeader.upgrade, pd]
      simp only [pd, pd', ↓reduceDIte, blob, excess] at valid ⊢
      by_cases c1 : computeEpochAtSlot preset header.beacon.slot < config.DENEB_FORK_EPOCH ∧
          ((header.execution ⟨capella, before⟩).blobGasUsed pd ≠ 0 ∨
            (header.execution ⟨capella, before⟩).excessBlobGas pd ≠ 0)
      · simp [c1, pure, Except.pure] at valid
      · simp only [c1, ↓reduceIte] at valid ⊢
        by_cases c2 : computeEpochAtSlot preset header.beacon.slot < config.CAPELLA_FORK_EPOCH
        · simp only [c2, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Bool.and_eq_true]
            at valid ⊢
          obtain ⟨h1, h2⟩ := valid
          exact ⟨sameSszValue_upgrade_empty capella postCapella _ h1, h2⟩
        · simp only [c2, ↓reduceIte] at valid ⊢
          exact valid
    · simp only [pd, ↓reduceDIte] at valid
      have early := denebSlot.resolve_left pd
      by_cases pd' : Fork.dencun ≤ post
      · have blob : ∀ h, ((header.execution ⟨capella, before⟩).upgrade post).blobGasUsed h = 0 :=
          fun h => by simp [ExecutionPayloadHeader.upgrade, pd]
        have excess : ∀ h,
            ((header.execution ⟨capella, before⟩).upgrade post).excessBlobGas h = 0 :=
          fun h => by simp [ExecutionPayloadHeader.upgrade, pd]
        simp only [pd', ↓reduceDIte, blob, excess, ne_eq, not_true_eq_false, or_self, and_false,
          ↓reduceIte] at valid ⊢
        by_cases c2 : computeEpochAtSlot preset header.beacon.slot < config.CAPELLA_FORK_EPOCH
        · simp only [c2, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Bool.and_eq_true]
            at valid ⊢
          obtain ⟨h1, h2⟩ := valid
          exact ⟨sameSszValue_upgrade_empty capella postCapella _ h1, h2⟩
        · simp only [c2, ↓reduceIte] at valid ⊢
          exact valid
      · simp only [pd', ↓reduceDIte] at ⊢
        by_cases c2 : computeEpochAtSlot preset header.beacon.slot < config.CAPELLA_FORK_EPOCH
        · simp only [c2, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Bool.and_eq_true]
            at valid ⊢
          obtain ⟨h1, h2⟩ := valid
          exact ⟨sameSszValue_upgrade_empty capella postCapella _ h1, h2⟩
        · simp only [c2, ↓reduceIte] at valid ⊢
          exact valid
  · have exec : ∀ h, (header.upgradeFields post before postBefore).execution h =
        ExecutionPayloadHeader.empty preset post := fun h => by
      simp [LightClientHeader.upgradeFields, capella]
    have branch : ∀ h, (header.upgradeFields post before postBefore).executionBranch h =
        Vector.replicate _ ZERO_HASH := fun h => by
      simp [LightClientHeader.upgradeFields, capella]
    have slot := capellaSlot.resolve_left capella
    unfold isValidLightClientHeader at valid ⊢
    simp only [LightClientError.requireFork, altair, postAltair, early, postEarly, ↓reduceIte,
      ↓reduceDIte, beacon, capella] at valid ⊢
    simp [exec, branch, slot, ExecutionPayloadHeader.empty, sameSszValue, pure, Except.pure, bind,
      Except.bind]

/-- From Gloas, the upgrade of a valid header passes the header check too. -/
theorem LightClientHeader.isValidLightClientHeader_upgrade {config : Config} {pre post : Fork}
    -- The fork of the header is at most the fork of the upgrade.
    {later : pre ≤ post}
    -- The fork of the upgrade is Gloas or later.
    (gloas : .glamsterdam ≤ post)
    {header : LightClientHeader preset pre}
    {upgraded : LightClientHeader preset post}
    -- The header is valid.
    (valid : isValidLightClientHeader config header = .ok true)
    -- Its beacon header is not that of the empty header.
    (notEmpty : header.beacon ≠ (LightClientHeader.empty preset pre).beacon)
    -- A header without the fields of Capella has a slot before Capella.
    (capellaSlot : .shapella ≤ pre ∨
      computeEpochAtSlot preset header.beacon.slot < config.CAPELLA_FORK_EPOCH)
    -- A header without the fields of Deneb has a slot before Deneb.
    (denebSlot : .dencun ≤ pre ∨
      computeEpochAtSlot preset header.beacon.slot < config.DENEB_FORK_EPOCH)
    -- The configuration activates Capella no later than Deneb.
    (ordered : config.CAPELLA_FORK_EPOCH ≤ config.DENEB_FORK_EPOCH)
    -- The header is from Gloas, or its slot is before the Gloas fork epoch.
    (beforeGloas : .glamsterdam ≤ pre ∨
      computeEpochAtSlot preset header.beacon.slot < config.GLOAS_FORK_EPOCH)
    -- The header upgrades to `upgraded`.
    (computed : header.upgrade config post later = .ok upgraded) :
    -- That header is valid.
    isValidLightClientHeader config upgraded = .ok true := by
  unfold LightClientHeader.upgrade at computed
  by_cases preGloas : Fork.glamsterdam ≤ pre
  · simp only [preGloas, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    have altair : Fork.altair ≤ pre := Nat.le_trans (by decide) preGloas
    have postAltair : Fork.altair ≤ post := Nat.le_trans (by decide) gloas
    unfold isValidLightClientHeader at valid ⊢
    simp only [LightClientError.requireFork, altair, postAltair, preGloas, gloas, ↓reduceIte,
      ↓reduceDIte, cast_toList] at valid ⊢
    exact valid
  · simp only [preGloas, gloas, ↓reduceDIte] at computed
    have preBefore : pre < .glamsterdam := Nat.lt_of_not_le preGloas
    have epoch := beforeGloas.resolve_left preGloas
    -- A header of an earlier fork reaches Gloas through its Electra form, so it stays valid.
    refine LightClientHeader.isValidLightClientHeader_toGloas (header := header.upgradeFields
      .pectra preBefore (by decide)) ?_ ?_ ordered epoch computed
    · exact LightClientHeader.isValidLightClientHeader_upgradeFields (by decide)
        (fun _ => by decide) (fun _ => by decide) preBefore (by decide) valid capellaSlot denebSlot
    · rw [Bool.eq_false_iff]
      intro same
      exact notEmpty (beacon_of_same same)

/-- An upgraded store keeps its finalized and optimistic beacon headers.

So it keeps their slots, and the order between them. -/
theorem LightClientStore.upgrade_beacon {config : Config} {pre post : Fork}
    {later : pre ≤ post} {store : LightClientStore preset pre}
    {upgraded : LightClientStore preset post}
    (computed : store.upgrade config post later = .ok upgraded) :
    upgraded.finalizedHeader.beacon = store.finalizedHeader.beacon ∧
      upgraded.optimisticHeader.beacon = store.optimisticHeader.beacon := by
  unfold LightClientStore.upgrade at computed
  obtain ⟨finalized, finalizedOk, rest⟩ := Base.bind_ok_iff.mp computed
  obtain ⟨_, _, rest⟩ := Base.bind_ok_iff.mp rest
  obtain ⟨optimistic, optimisticOk, rest⟩ := Base.bind_ok_iff.mp rest
  cases rest
  exact ⟨LightClientHeader.upgrade_beacon finalizedOk,
    LightClientHeader.upgrade_beacon optimisticOk⟩


/-- Casting a replicated vector preserves replication. -/
private theorem cast_replicate {α : Type} {n m : Nat} (eq : n = m) (a : α) :
    (Vector.replicate n a).cast eq = Vector.replicate m a := by
  subst eq
  rfl

/-- Upgrading an execution payload header in two fork steps agrees with upgrading it directly. -/
private theorem ExecutionPayloadHeader.upgrade_comp {pre mid post : Fork} (first : pre ≤ mid)
    (header : ExecutionPayloadHeader preset pre) :
    (header.upgrade mid).upgrade post = header.upgrade post := by
  cases header
  delta ExecutionPayloadHeader.upgrade
  congr 1 <;> funext x <;>
    by_cases midCap : Fork.shapella ≤ mid <;> by_cases preCap : Fork.shapella ≤ pre <;>
    by_cases midDen : Fork.dencun ≤ mid <;> by_cases preDen : Fork.dencun ≤ pre <;>
    simp only [midCap, preCap, midDen, preDen, ↓reduceDIte] <;>
    first
      | exact absurd (Nat.le_trans preCap first) midCap
      | exact absurd (Nat.le_trans preDen first) midDen

/-- Upgrading the empty execution payload header returns the empty header at the target fork. -/
private theorem ExecutionPayloadHeader.empty_upgrade {mid post : Fork} :
    (ExecutionPayloadHeader.empty preset mid).upgrade post =
      ExecutionPayloadHeader.empty preset post := by
  delta ExecutionPayloadHeader.upgrade ExecutionPayloadHeader.empty
  congr 1 <;> funext x <;>
    by_cases midCap : Fork.shapella ≤ mid <;> by_cases midDen : Fork.dencun ≤ mid <;>
    simp only [midCap, midDen, ↓reduceDIte]

/-- Upgrading pre-Gloas header fields in two fork steps agrees with upgrading them directly. -/
private theorem LightClientHeader.upgradeFields_comp {pre mid post : Fork} (first : pre ≤ mid)
    (midBefore : mid < Fork.glamsterdam) (postBefore : post < Fork.glamsterdam)
    (header : LightClientHeader preset pre) :
    (header.upgradeFields mid (Nat.lt_of_le_of_lt first midBefore) midBefore).upgradeFields
        post midBefore postBefore =
      header.upgradeFields post (Nat.lt_of_le_of_lt first midBefore) postBefore := by
  delta LightClientHeader.upgradeFields
  congr 1 <;> funext x <;> dsimp only [] <;>
    by_cases preCap : Fork.shapella ≤ pre <;> by_cases midCap : Fork.shapella ≤ mid <;>
    (repeat first
      | rw [dite_eq_left preCap]
      | rw [dite_eq_right preCap]
      | rw [dite_eq_left midCap]
      | rw [dite_eq_right midCap]) <;>
    first
      | rfl
      | exact ExecutionPayloadHeader.upgrade_comp first _
      | exact ExecutionPayloadHeader.empty_upgrade
      | exact absurd (Nat.le_trans preCap first) midCap
      | exact cast_replicate _ _

/-- Binding over equal-depth branch vectors agrees when the continuations agree up to cast. -/
private theorem branchVector_bind_congr {d1 d2 : Nat} (eq : d1 = d2) (l : List Bytes32)
    {post : Fork}
    {f : Vector Bytes32 d1 → Except LightClientError (LightClientHeader preset post)}
    {g : Vector Bytes32 d2 → Except LightClientError (LightClientHeader preset post)}
    (same : ∀ v, f v = g (v.cast eq)) :
    (branchVector d1 l) >>= f = (branchVector d2 l) >>= g := by
  subst eq
  congr 1
  funext v
  exact same v

/-- Upgrading an Electra header to Gloas and then to a later fork agrees with direct conversion. -/
private theorem LightClientHeader.toGloas_upgrade {mid post : Fork} (config : Config)
    (midGloas : Fork.glamsterdam ≤ mid) (postGloas : Fork.glamsterdam ≤ post)
    (second : mid ≤ post) (header : LightClientHeader preset Fork.pectra) :
    (header.toGloas config midGloas) >>= (fun x => x.upgrade config post second) =
      header.toGloas config postGloas := by
  have depthEq : (executionBranchGindex mid).log2 = (executionBranchGindex post).log2 := by
    delta executionBranchGindex
    rw [ite_eq_left midGloas, ite_eq_left postGloas]
  delta LightClientHeader.toGloas LightClientHeader.upgrade
  by_cases empty : sameSszValue header (LightClientHeader.empty preset Fork.pectra) = true <;>
    (repeat first
      | rw [dite_eq_left midGloas]
      | rw [ite_eq_left empty]
      | rw [ite_eq_right empty]
      | rw [pure_bind])
  · congr 1
    delta LightClientHeader.empty
    congr 1 <;> funext x <;>
      first | exact cast_replicate _ _ | exact absurd postGloas (Nat.not_le_of_lt x.2)
  · by_cases deneb : config.DENEB_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot
    · dsimp only []
      repeat rw [ite_eq_left deneb]
      rw [bind_assoc]
      congr 1
      funext proof
      rw [bind_assoc]
      refine branchVector_bind_congr depthEq _ (fun branch => ?_)
      rw [pure_bind]
      repeat rw [dite_eq_left midGloas]
    · by_cases capella : config.CAPELLA_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot
      · dsimp only []
        repeat first | rw [ite_eq_right deneb] | rw [ite_eq_left capella]
        rw [bind_assoc]
        congr 1
        funext proof
        rw [bind_assoc]
        refine branchVector_bind_congr depthEq _ (fun branch => ?_)
        rw [pure_bind]
        repeat rw [dite_eq_left midGloas]
      · dsimp only []
        repeat first
          | rw [dite_eq_left midGloas]
          | rw [ite_eq_right deneb]
          | rw [ite_eq_right capella]
          | rw [pure_bind]
        congr 1
        congr 1
        funext x
        exact cast_replicate _ _

/-- Upgrading a header across two fork steps gives the same result as upgrading it directly. -/
theorem LightClientHeader.upgrade_comp {config : Config} {pre mid post : Fork}
    -- The first fork precedes the middle fork.
    (first : pre ≤ mid)
    -- The middle fork precedes the final fork.
    (second : mid ≤ post)
    -- The header at the starting fork.
    (header : LightClientHeader preset pre) :
    -- Upgrading in two steps returns the same result as upgrading directly.
    (header.upgrade config mid first >>= fun midHeader => midHeader.upgrade config post second) =
      header.upgrade config post (Nat.le_trans first second) := by
  by_cases preGloas : Fork.glamsterdam ≤ pre
  · have midGloas : Fork.glamsterdam ≤ mid := Nat.le_trans preGloas first
    delta LightClientHeader.upgrade
    repeat first | rw [dite_eq_left preGloas] | rw [dite_eq_left midGloas] | rw [pure_bind]
    congr 1
  · have preBefore : pre < Fork.glamsterdam := Nat.lt_of_not_le preGloas
    by_cases midGloas : Fork.glamsterdam ≤ mid
    · have step1 : header.upgrade config mid first =
          (header.upgradeFields Fork.pectra preBefore (by decide)).toGloas config midGloas := by
        delta LightClientHeader.upgrade
        rw [dite_eq_right preGloas, dite_eq_left midGloas]
      have postGloas : Fork.glamsterdam ≤ post := Nat.le_trans midGloas second
      have direct : header.upgrade config post (Nat.le_trans first second) =
          (header.upgradeFields Fork.pectra preBefore (by decide)).toGloas config postGloas := by
        delta LightClientHeader.upgrade
        rw [dite_eq_right preGloas, dite_eq_left postGloas]
      rw [step1, direct]
      exact LightClientHeader.toGloas_upgrade config midGloas postGloas second _
    · have midBefore : mid < Fork.glamsterdam := Nat.lt_of_not_le midGloas
      by_cases postGloas : Fork.glamsterdam ≤ post
      · have step1 : header.upgrade config mid first =
            pure (header.upgradeFields mid preBefore midBefore) := by
          delta LightClientHeader.upgrade
          rw [dite_eq_right preGloas, dite_eq_right midGloas]
        have step2 : (header.upgradeFields mid preBefore midBefore).upgrade config post second =
            ((header.upgradeFields mid preBefore midBefore).upgradeFields Fork.pectra midBefore
              (by decide)).toGloas config postGloas := by
          delta LightClientHeader.upgrade
          rw [dite_eq_right midGloas, dite_eq_left postGloas]
        have direct : header.upgrade config post (Nat.le_trans first second) =
            (header.upgradeFields Fork.pectra preBefore (by decide)).toGloas config postGloas := by
          delta LightClientHeader.upgrade
          rw [dite_eq_right preGloas, dite_eq_left postGloas]
        rw [step1, pure_bind, step2, direct,
          LightClientHeader.upgradeFields_comp first midBefore (by decide) header]
      · have postBefore : post < Fork.glamsterdam := Nat.lt_of_not_le postGloas
        have step1 : header.upgrade config mid first =
            pure (header.upgradeFields mid preBefore midBefore) := by
          delta LightClientHeader.upgrade
          rw [dite_eq_right preGloas, dite_eq_right midGloas]
        have step2 : (header.upgradeFields mid preBefore midBefore).upgrade config post second =
            pure ((header.upgradeFields mid preBefore midBefore).upgradeFields post
              midBefore postBefore) := by
          delta LightClientHeader.upgrade
          rw [dite_eq_right midGloas, dite_eq_right postGloas]
        have direct : header.upgrade config post (Nat.le_trans first second) =
            pure (header.upgradeFields post preBefore postBefore) := by
          delta LightClientHeader.upgrade
          rw [dite_eq_right preGloas, dite_eq_right postGloas]
        rw [step1, pure_bind, step2, direct,
          LightClientHeader.upgradeFields_comp first midBefore postBefore header]

end EthLib.Consensus
