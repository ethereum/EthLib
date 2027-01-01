module

public import EthLib.Consensus.Proofs.LightClient.Authenticate
public import EthLib.Consensus.Proofs.LightClient.Upgrade

/-!
# Proofs: the execution branch of a light client header

From Capella a light client header carries the execution data of its block.

A valid header binds that data to any body whose root is its body root, or names a collision.

Before Gloas the data is the payload root at node 25, and from Gloas a block hash.

The Capella light client sync protocol sets node 25, §Constants.

From Gloas, a valid header at a slot from Capella to Fulu rebuilds a root from its block hash.

Unless the header is empty, that root is the payload header root of a body with the body root.

Otherwise a search names a collision.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-- From Capella to the forks before Gloas, the value of a payload holds its block hash at field 12.
-/
theorem ExecutionPayload.values_blockHash (capella : .shapella ≤ fork)
    (beforeGloas : fork < .glamsterdam) (payload : ExecutionPayload preset fork) :
    ∃ values, SszType.toValue payload = .seq values ∧
      values[12]? = some (.bytes ⟨payload.blockHash.toArray⟩) := by
  cases fork <;> first
    | exact absurd capella (by decide)
    | exact absurd beforeGloas (by decide)
    | exact ⟨_, rfl, rfl⟩

-- The theorems take the lawful type of the body, at every preset whose sizes are nonzero.
variable [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] [NeZero preset.PTC_SIZE.toNat]

/-- From Capella to the forks before Gloas, node 25 of a body is the root of its payload.

The Capella light client sync protocol sets node 25, §Constants. -/
theorem BeaconBlockBody.nodeRoot_executionPayload (capella : .shapella ≤ fork)
    (beforeGloas : fork < .glamsterdam) (body : BeaconBlockBody preset fork) {root : Bytes32}
    (rooted : SszType.hashTreeRoot
      (body.executionPayload ⟨Nat.le_trans (by decide) capella, beforeGloas⟩) = .ok root) :
    nodeRoot (SszType.desc (BeaconBlockBody preset fork)) (SszType.toValue body)
      EXECUTION_PAYLOAD_GINDEX = .ok ⟨root.toArray⟩ := by
  have merged : .paris ≤ fork := Nat.le_trans (by decide) capella
  obtain ⟨fields, desc, -, chosen⟩ :=
    BeaconBlockBody.desc_executionPayload (preset := preset) merged beforeGloas
  obtain ⟨values, valued, picked⟩ :=
    BeaconBlockBody.values_executionPayload capella beforeGloas body
  have selected : PathSelects (SszType.desc (BeaconBlockBody preset fork))
      (SszType.toValue body) [.field "execution_payload"] ⟨root.toArray⟩ := by
    have sound := LawfulSszType.wellFormed (α := BeaconBlockBody preset fork)
    have fits := LawfulSszType.fits body
    -- Before Gloas the preset bounds every count of the body.
    have sized : CommitmentSized _ _ := BeaconBlockBody.sized_of_lt beforeGloas body
    rw [desc] at sound fits sized ⊢
    rw [valued] at fits sized ⊢
    exact PathSelects.containerField sound fits sized
      (BeaconBlockBody.idxOf?_executionPayload merged beforeGloas) chosen picked
      (.root (SszType.hashTreeRoot_ok_iff.mp rooted))
  exact selected.nodeRoot_eq (executionPayloadGindex_eq_of_lt merged beforeGloas)

/-- From Capella to the forks before Gloas, the block hash node of a body is the payload's hash.

The node is 412 at Capella, and 812 from Deneb.

The Gloas light client sync protocol sets them, §New constants. -/
theorem BeaconBlockBody.nodeRoot_executionBlockHash (capella : .shapella ≤ fork)
    (beforeGloas : fork < .glamsterdam) (body : BeaconBlockBody preset fork) :
    nodeRoot (SszType.desc (BeaconBlockBody preset fork)) (SszType.toValue body)
      (if .dencun ≤ fork then EXECUTION_BLOCK_HASH_GINDEX_DENEB else EXECUTION_BLOCK_HASH_GINDEX) =
      .ok ⟨(body.executionPayload
        ⟨Nat.le_trans (by decide) capella, beforeGloas⟩).blockHash.toArray⟩ := by
  have merged : .paris ≤ fork := Nat.le_trans (by decide) capella
  obtain ⟨fields, desc, -, chosen⟩ :=
    BeaconBlockBody.desc_executionPayload (preset := preset) merged beforeGloas
  obtain ⟨values, valued, picked⟩ :=
    BeaconBlockBody.values_executionPayload capella beforeGloas body
  obtain ⟨names, payloadFields, payloadDesc, hashNamed, -, hashChosen⟩ :=
    ExecutionPayload.desc_blockHash (preset := preset) merged beforeGloas
  set payload := body.executionPayload ⟨Nat.le_trans (by decide) capella, beforeGloas⟩
  obtain ⟨payloadValues, payloadValued, hashPicked⟩ :=
    ExecutionPayload.values_blockHash capella beforeGloas payload
  have inner : PathSelects (SszType.desc (ExecutionPayload preset fork)) (SszType.toValue payload)
      [.field "block_hash"] ⟨payload.blockHash.toArray⟩ := by
    have sound := LawfulSszType.wellFormed (α := ExecutionPayload preset fork)
    have fits := LawfulSszType.fits payload
    -- Before Gloas the preset bounds every count of the payload.
    have sized : CommitmentSized _ _ := ExecutionPayload.sized_of_lt beforeGloas payload
    rw [payloadDesc] at sound fits sized ⊢
    rw [payloadValued] at fits sized ⊢
    exact PathSelects.containerField sound fits sized hashNamed hashChosen hashPicked
      (.root (hashTreeRoot_chunk (by simp [bytesPerChunk])))
  have selected : PathSelects (SszType.desc (BeaconBlockBody preset fork))
      (SszType.toValue body) [.field "execution_payload", .field "block_hash"]
      ⟨payload.blockHash.toArray⟩ := by
    have sound := LawfulSszType.wellFormed (α := BeaconBlockBody preset fork)
    have fits := LawfulSszType.fits body
    -- Before Gloas the preset bounds every count of the body.
    have sized : CommitmentSized _ _ := BeaconBlockBody.sized_of_lt beforeGloas body
    rw [desc] at sound fits sized ⊢
    rw [valued] at fits sized ⊢
    exact PathSelects.containerField sound fits sized
      (BeaconBlockBody.idxOf?_executionPayload merged beforeGloas) chosen picked inner
  exact selected.nodeRoot_eq (executionBlockHashGindex_eq_of_lt merged beforeGloas)

omit [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] [NeZero preset.PTC_SIZE.toNat] in
/-- From Capella to the forks before Gloas, a valid header proves its execution root. -/
theorem isValidLightClientHeader_executionBranch {config : Config}
    -- The fork of the header is Capella or later.
    (capella : .shapella ≤ fork)
    -- The fork of the header is before Gloas.
    (beforeGloas : fork < .glamsterdam)
    {header : LightClientHeader preset fork}
    -- The header is valid.
    (valid : isValidLightClientHeader config header = .ok true)
    -- The slot of the header is from the Capella fork epoch on.
    (started : config.CAPELLA_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot) :
    -- The header has the execution root `leaf`.
    ∃ leaf, getLcExecutionRoot config header = .ok leaf ∧
      -- The branch climbs from that root, at node 25, to the body root of the beacon header.
      isValidMerkleBranch leaf (header.executionBranch capella).toList
        (Nat.log2 EXECUTION_PAYLOAD_GINDEX)
        (EXECUTION_PAYLOAD_GINDEX % 2 ^ Nat.log2 EXECUTION_PAYLOAD_GINDEX)
        header.beacon.bodyRoot = true := by
  have gloas : ¬ Fork.glamsterdam ≤ fork := Nat.not_le_of_lt beforeGloas
  have altair : Fork.altair ≤ fork := Nat.le_trans (by decide) capella
  have below : getSubtreeIndex EXECUTION_PAYLOAD_GINDEX =
      .ok (EXECUTION_PAYLOAD_GINDEX % 2 ^ Nat.log2 EXECUTION_PAYLOAD_GINDEX) := by
    simp [getSubtreeIndex, gindexDepth, gindexBelow, EXECUTION_PAYLOAD_GINDEX, bind,
      Except.bind, pure, Except.pure]
  have late : ¬ computeEpochAtSlot preset header.beacon.slot < config.CAPELLA_FORK_EPOCH :=
    UInt64.not_lt.mpr started
  unfold isValidLightClientHeader at valid
  simp only [LightClientError.requireFork, altair, ↓reduceIte, gloas, capella, dite_false,
    dite_true, late, bind, Except.bind, pure, Except.pure, LightClientError.liftRoot,
    Except.mapError, below] at valid
  -- Past the check of the blob fields, the branch climbs from the execution root.
  cases root : getLcExecutionRoot config header with
  | error fault =>
    simp only [root] at valid
    split at valid <;> (try split at valid) <;> cases valid
  | ok leaf =>
    refine ⟨leaf, rfl, ?_⟩
    simp only [root] at valid
    split at valid
    · split at valid
      · cases valid
      · exact Except.ok.inj valid
    · exact Except.ok.inj valid

omit [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] [NeZero preset.PTC_SIZE.toNat] in
/-- From Capella to the forks before Gloas, a valid header opens node 25 of its body.

The Capella light client sync protocol sets node 25, §Constants. -/
theorem isValidLightClientHeader_executionRoot_value {config : Config}
    -- The fork of the header is Capella or later.
    (capella : .shapella ≤ fork)
    -- The fork of the header is before Gloas.
    (beforeGloas : fork < .glamsterdam)
    {header : LightClientHeader preset fork}
    -- The header is valid.
    (valid : isValidLightClientHeader config header = .ok true)
    -- The slot of the header is from the Capella fork epoch on.
    (started : config.CAPELLA_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot)
    -- A value of an SSZ type.
    {α : Type} [SszType α] [LawfulSszType α] (value : α)
    -- Its root is the body root of the beacon header.
    (rooted : SszType.hashTreeRoot value = .ok header.beacon.bodyRoot)
    {node : Bytes32}
    -- Node 25 of that value is `node`.
    (read : nodeRoot (SszType.desc α) (SszType.toValue value) EXECUTION_PAYLOAD_GINDEX =
      .ok ⟨node.toArray⟩) :
    -- The header has the execution root `leaf`.
    ∃ leaf, getLcExecutionRoot config header = .ok leaf ∧
      -- That root is the node.
      (leaf = node ∨
        -- Or the full node builds a branch `honest` for the value at node 25.
        ∃ honest a b, computeMerkleProof value EXECUTION_PAYLOAD_GINDEX = .ok honest ∧
        -- The search over the last four nodes of the two branches names `a` and `b`.
        findBranchCollision EXECUTION_PAYLOAD_GINDEX 0 ⟨leaf.toArray⟩ ⟨node.toArray⟩
            (((header.executionBranch capella).toList.drop
              ((header.executionBranch capella).toList.length -
                Nat.log2 EXECUTION_PAYLOAD_GINDEX)).map fun node => ⟨node.toArray⟩)
            ((honest.drop (honest.length - Nat.log2 EXECUTION_PAYLOAD_GINDEX)).map
              fun node => ⟨node.toArray⟩) = some (a, b) ∧
        -- They are messages of 64 bytes each.
        a.size = 64 ∧ b.size = 64 ∧
        -- They differ.
        a ≠ b ∧
        -- They have one SHA-256 digest.
        Cryptography.Hash.Sha256.hash a = Cryptography.Hash.Sha256.hash b) := by
  obtain ⟨leaf, root, climbs⟩ := isValidLightClientHeader_executionBranch capella beforeGloas valid
    started
  exact ⟨leaf, root, isValidNormalizedMerkleBranch_value (by decide)
    (isValidNormalizedMerkleBranch_of_isValidMerkleBranch (by decide) climbs) value rooted read⟩

/-- A valid header from Capella to Fulu carries the root of the payload of its block. -/
theorem isValidLightClientHeader_executionPayload {config : Config}
    -- The fork of the header is Capella or later.
    (capella : .shapella ≤ fork)
    -- The fork of the header is before Gloas.
    (beforeGloas : fork < .glamsterdam)
    {header : LightClientHeader preset fork}
    -- The header is valid.
    (valid : isValidLightClientHeader config header = .ok true)
    -- The slot of the header is from the Capella fork epoch on.
    (started : config.CAPELLA_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot)
    {bodyFork : Fork}
    -- The fork of the body is Capella or later.
    (bodyCapella : .shapella ≤ bodyFork)
    -- The fork of the body is before Gloas.
    (bodyBefore : bodyFork < .glamsterdam)
    -- A body of that fork.
    (body : BeaconBlockBody preset bodyFork)
    -- The body has the body root of the beacon header.
    (rooted : SszType.hashTreeRoot body = .ok header.beacon.bodyRoot) :
    -- The header has the execution root `leaf`.
    ∃ leaf payloadRoot, getLcExecutionRoot config header = .ok leaf ∧
      -- The payload of the body has the root `payloadRoot`.
      SszType.hashTreeRoot
        (body.executionPayload ⟨Nat.le_trans (by decide) bodyCapella, bodyBefore⟩) =
          .ok payloadRoot ∧
      -- The execution root is the root of the payload.
      (leaf = payloadRoot ∨
        -- Or the full node builds a branch `honest` for the body at node 25.
        ∃ honest a b,
        computeMerkleProof body EXECUTION_PAYLOAD_GINDEX = .ok honest ∧
        -- The search over the last four nodes of the two branches names `a` and `b`.
        findBranchCollision EXECUTION_PAYLOAD_GINDEX 0 ⟨leaf.toArray⟩ ⟨payloadRoot.toArray⟩
            (((header.executionBranch capella).toList.drop
              ((header.executionBranch capella).toList.length -
                Nat.log2 EXECUTION_PAYLOAD_GINDEX)).map fun node => ⟨node.toArray⟩)
            ((honest.drop (honest.length - Nat.log2 EXECUTION_PAYLOAD_GINDEX)).map
              fun node => ⟨node.toArray⟩) = some (a, b) ∧
        -- They are messages of 64 bytes each.
        a.size = 64 ∧ b.size = 64 ∧
        -- They differ.
        a ≠ b ∧
        -- They have one SHA-256 digest.
        Cryptography.Hash.Sha256.hash a = Cryptography.Hash.Sha256.hash b) := by
  obtain ⟨payloadRoot, payloadRooted⟩ := SszType.hashTreeRoot_total
    (ExecutionPayload.sized_of_lt bodyBefore
      (body.executionPayload ⟨Nat.le_trans (by decide) bodyCapella, bodyBefore⟩))
  obtain ⟨leaf, root, bound⟩ := isValidLightClientHeader_executionRoot_value capella beforeGloas
    valid started body rooted
    (BeaconBlockBody.nodeRoot_executionPayload bodyCapella bodyBefore body payloadRooted)
  exact ⟨leaf, payloadRoot, root, payloadRooted, bound⟩

/-! ## From Capella to Fulu: the fields of the execution header -/

omit [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] [NeZero preset.PTC_SIZE.toNat] in
/-- Every count in a payload header fits the word mixed into its root.

The only count is the length of the extra data, below the 64-bit limit of the preset. -/
theorem ExecutionPayloadHeader.commitmentSized (header : ExecutionPayloadHeader preset fork) :
    CommitmentSized (SszType.desc (ExecutionPayloadHeader preset fork))
      (SszType.toValue header) := by
  have extra : header.extraData.data.size < 2 ^ 256 :=
    Nat.lt_of_le_of_lt header.extraData.bound
      (Nat.lt_trans preset.MAX_EXTRA_DATA_BYTES.toNat_lt (by decide))
  refine .container fun pair member => ?_
  by_cases capella : Fork.shapella ≤ fork <;> by_cases deneb : Fork.dencun ≤ fork <;>
    simp [SszType.desc, SszType.toValue, SszFields.descs, SszFields.toValues, capella, deneb]
      at member
  -- Each field is a fixed-size vector, an integer, or the extra data, which fits its word.
  all_goals
    repeat' rcases member with rfl | member
    all_goals first
      | exact .byteVector _ _
      | exact .uint _ _
      | exact .byteList extra

omit [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] [NeZero preset.PTC_SIZE.toNat] in
/-- The Capella header of a Capella header is that header. -/
theorem ExecutionPayloadHeader.toCapella_self (header : ExecutionPayloadHeader preset .shapella) :
    header.toCapella (Nat.le_refl _) = header := by
  cases header
  simp only [ExecutionPayloadHeader.toCapella]
  -- The fields of Deneb have no value at Capella, so only the withdrawals root remains.
  congr 1 <;> funext later <;> exact absurd later (by decide)

omit [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] [NeZero preset.PTC_SIZE.toNat] in
/-- From Capella to Fulu, the execution root of a header is the root of its execution header.

This holds at a slot from Capella, and from Deneb when the header is from Deneb. -/
theorem getLcExecutionRoot_execution {config : Config} (capella : .shapella ≤ fork)
    (beforeGloas : fork < .glamsterdam) {header : LightClientHeader preset fork}
    (started : config.CAPELLA_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot)
    (full : .dencun ≤ fork →
      config.DENEB_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot) :
    ∃ root, SszType.hashTreeRoot (header.execution ⟨capella, beforeGloas⟩) = .ok root ∧
      getLcExecutionRoot config header = .ok root := by
  have gloas : ¬ Fork.glamsterdam ≤ fork := Nat.not_le_of_lt beforeGloas
  have altair : Fork.altair ≤ fork := Nat.le_trans (by decide) capella
  obtain ⟨root, rooted⟩ := SszType.hashTreeRoot_total
    (ExecutionPayloadHeader.sized (header.execution ⟨capella, beforeGloas⟩))
  refine ⟨root, rooted, ?_⟩
  unfold getLcExecutionRoot
  simp only [LightClientError.requireFork, altair, ↓reduceIte, gloas, dite_false, capella,
    dite_true, bind, Except.bind]
  by_cases deneb : Fork.dencun ≤ fork
  · simp [deneb, full deneb, LightClientError.liftRoot, Except.mapError, rooted]
  · -- Before Deneb the fork is Capella, whose header is its own Capella header.
    have capellaFork : fork = .shapella := by
      cases fork <;> first | rfl | exact absurd capella (by decide) | exact absurd deneb (by decide)
    subst capellaFork
    simp [deneb, started, LightClientError.liftRoot, Except.mapError,
      ExecutionPayloadHeader.toCapella_self, rooted]

/-- Capella to Fulu: a valid header binds its execution root to its block, or SHA-256 collides. -/
theorem isValidLightClientHeader_execution_binding {config : Config}
    -- The fork of the header is Capella or later.
    (capella : .shapella ≤ fork)
    -- The fork of the header is before Gloas.
    (beforeGloas : fork < .glamsterdam)
    {header : LightClientHeader preset fork}
    -- The header is valid.
    (valid : isValidLightClientHeader config header = .ok true)
    -- The slot of the header is from the Capella fork epoch on.
    (started : config.CAPELLA_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot)
    {bodyFork : Fork}
    -- The fork of the body is Capella or later.
    (bodyCapella : .shapella ≤ bodyFork)
    -- The fork of the body is before Gloas.
    (bodyBefore : bodyFork < .glamsterdam)
    -- The body `body` is of that fork.
    (body : BeaconBlockBody preset bodyFork)
    -- Its root is the body root of the beacon header.
    (rooted : SszType.hashTreeRoot body = .ok header.beacon.bodyRoot)
    {payloadHeader : ExecutionPayloadHeader preset bodyFork}
    -- The payload of the body gives the payload header `payloadHeader`.
    (made : (body.executionPayload
      ⟨Nat.le_trans (by decide) bodyCapella, bodyBefore⟩).header = .ok payloadHeader)
    -- Take two payload headers of one fork.
    {viewFork : Fork} {left right : ExecutionPayloadHeader preset viewFork}
    -- The first has a root, and it is the execution root of the header.
    (leftRooted : ∃ root, SszType.hashTreeRoot left = .ok root ∧
      getLcExecutionRoot config header = .ok root)
    -- The second has the root of the payload header of the body.
    (rightRooted : SszType.hashTreeRoot right = SszType.hashTreeRoot payloadHeader) :
    -- The two are then equal.
    left = right ∨
      -- Or a first search, over the climbs of the two branches to the body root, names a collision.
      (∃ (leaf payloadRoot : Bytes32) (honest : List Bytes32) (a b : ByteArray),
        -- The header has the execution root `leaf`.
        getLcExecutionRoot config header = .ok leaf ∧
        -- The payload header of the body has the root `payloadRoot`.
        SszType.hashTreeRoot payloadHeader = .ok payloadRoot ∧
        -- The full node builds a branch `honest` for the body at node 25.
        computeMerkleProof body EXECUTION_PAYLOAD_GINDEX = .ok honest ∧
        -- The search over the last four nodes of the two branches names `a` and `b`.
        findBranchCollision EXECUTION_PAYLOAD_GINDEX 0 ⟨leaf.toArray⟩ ⟨payloadRoot.toArray⟩
            (((header.executionBranch capella).toList.drop
              ((header.executionBranch capella).toList.length -
                Nat.log2 EXECUTION_PAYLOAD_GINDEX)).map fun node => ⟨node.toArray⟩)
            ((honest.drop (honest.length - Nat.log2 EXECUTION_PAYLOAD_GINDEX)).map
              fun node => ⟨node.toArray⟩) = some (a, b) ∧
        -- They are messages of 64 bytes each.
        a.size = 64 ∧ b.size = 64 ∧
        -- They differ.
        a ≠ b ∧
        -- They have one SHA-256 digest.
        Cryptography.Hash.Sha256.hash a = Cryptography.Hash.Sha256.hash b) ∨
      -- Or a second search, over the hash inputs of the roots of the two headers, names one.
      ∃ leftTree rightTree,
        -- The first header has the commitment tree `leftTree`.
        valueTree (SszType.desc (ExecutionPayloadHeader preset viewFork))
          (SszType.toValue left) = .ok leftTree ∧
        -- The second header has the commitment tree `rightTree`.
        valueTree (SszType.desc (ExecutionPayloadHeader preset viewFork))
          (SszType.toValue right) = .ok rightTree ∧
        -- The search over the hash inputs of the two trees names `x` and `y`.
        ∃ x y, findMessageCollision leftTree.messages rightTree.messages = some (x, y) ∧
          -- `x` is a hash input of the first tree, and `y` of the second.
          x ∈ leftTree.messages ∧ y ∈ rightTree.messages ∧
          -- They are two different messages of 64 bytes with one SHA-256 digest.
          MessageCollision x y := by
  obtain ⟨leaf, payloadRoot, executionRoot, payloadRooted, bound⟩ :=
    isValidLightClientHeader_executionPayload capella beforeGloas valid started bodyCapella
      bodyBefore body rooted
  obtain ⟨root, leftRoot, sameRoot⟩ := leftRooted
  rw [sameRoot] at executionRoot
  cases executionRoot
  -- The header of the payload has the root of the payload.
  have payloadHeaderRooted : SszType.hashTreeRoot payloadHeader = .ok payloadRoot := by
    rw [ExecutionPayload.hashTreeRoot_header bodyBefore made, payloadRooted]
  rcases bound with same | ⟨honest, a, b, built, found, rest⟩
  · subst same
    rcases SszType.hashTreeRoot_binding (ExecutionPayloadHeader.commitmentSized _)
        (ExecutionPayloadHeader.commitmentSized _) leftRoot
        (rightRooted.trans payloadHeaderRooted) with equal | collision
    · exact .inl equal
    · exact .inr (.inr collision)
  · exact .inr (.inl ⟨leaf, payloadRoot, honest, a, b, sameRoot, payloadHeaderRooted, built,
      found, rest⟩)

/-- From Capella to Fulu, a valid header has its block's execution header, or SHA-256 collides. -/
theorem isValidLightClientHeader_execution_eq {config : Config}
    -- The fork of the header is Capella or later.
    (capella : .shapella ≤ fork)
    -- The fork of the header is before Gloas.
    (beforeGloas : fork < .glamsterdam)
    {header : LightClientHeader preset fork}
    -- The header is valid.
    (valid : isValidLightClientHeader config header = .ok true)
    -- The slot of the header is from the Capella fork epoch on.
    (started : config.CAPELLA_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot)
    -- For a header from Deneb, the slot is also from the Deneb fork epoch on.
    (full : .dencun ≤ fork →
      config.DENEB_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot)
    -- The body `body` is of the fork of the header.
    (body : BeaconBlockBody preset fork)
    -- Its root is the body root of the beacon header.
    (rooted : SszType.hashTreeRoot body = .ok header.beacon.bodyRoot)
    {payloadHeader : ExecutionPayloadHeader preset fork}
    -- The payload of the body gives the payload header `payloadHeader`.
    (made : (body.executionPayload
      ⟨Nat.le_trans (by decide) capella, beforeGloas⟩).header = .ok payloadHeader) :
    -- The header then has the payload header of the body.
    header.execution ⟨capella, beforeGloas⟩ = payloadHeader ∨
      -- Or a first search, over the climbs of the two branches to the body root, names a collision.
      (∃ (leaf payloadRoot : Bytes32) (honest : List Bytes32) (a b : ByteArray),
        -- The header has the execution root `leaf`.
        getLcExecutionRoot config header = .ok leaf ∧
        -- The payload header of the body has the root `payloadRoot`.
        SszType.hashTreeRoot payloadHeader = .ok payloadRoot ∧
        -- The full node builds a branch `honest` for the body at node 25.
        computeMerkleProof body EXECUTION_PAYLOAD_GINDEX = .ok honest ∧
        -- The search over the last four nodes of the two branches names `a` and `b`.
        findBranchCollision EXECUTION_PAYLOAD_GINDEX 0 ⟨leaf.toArray⟩ ⟨payloadRoot.toArray⟩
            (((header.executionBranch capella).toList.drop
              ((header.executionBranch capella).toList.length -
                Nat.log2 EXECUTION_PAYLOAD_GINDEX)).map fun node => ⟨node.toArray⟩)
            ((honest.drop (honest.length - Nat.log2 EXECUTION_PAYLOAD_GINDEX)).map
              fun node => ⟨node.toArray⟩) = some (a, b) ∧
        -- They are messages of 64 bytes each.
        a.size = 64 ∧ b.size = 64 ∧
        -- They differ.
        a ≠ b ∧
        -- They have one SHA-256 digest.
        Cryptography.Hash.Sha256.hash a = Cryptography.Hash.Sha256.hash b) ∨
      -- Or a second search, over the hash inputs of the roots of the two headers, names one.
      ∃ leftTree rightTree,
        -- The execution header of the header has the commitment tree `leftTree`.
        valueTree (SszType.desc (ExecutionPayloadHeader preset fork))
          (SszType.toValue (header.execution ⟨capella, beforeGloas⟩)) = .ok leftTree ∧
        -- The payload header of the body has the commitment tree `rightTree`.
        valueTree (SszType.desc (ExecutionPayloadHeader preset fork))
          (SszType.toValue payloadHeader) = .ok rightTree ∧
        -- The search over the hash inputs of the two trees names `x` and `y`.
        ∃ x y, findMessageCollision leftTree.messages rightTree.messages = some (x, y) ∧
          -- `x` is a hash input of the first tree, and `y` of the second.
          x ∈ leftTree.messages ∧ y ∈ rightTree.messages ∧
          -- They are two different messages of 64 bytes with one SHA-256 digest.
          MessageCollision x y :=
  isValidLightClientHeader_execution_binding capella beforeGloas valid started capella
    beforeGloas body rooted made (getLcExecutionRoot_execution capella beforeGloas started full)
    rfl

/-! ## From Deneb: the blob gas of the execution header

From Deneb the binding reaches the blob gas fields of [EIP-4844].

[EIP-4844]: https://eips.ethereum.org/EIPS/eip-4844#specification
-/

omit [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] [NeZero preset.PTC_SIZE.toNat] in
/-- The header of a payload keeps the blob gas used and the excess blob gas of the payload. -/
theorem ExecutionPayload.header_blobGas {payload : ExecutionPayload preset fork}
    {header : ExecutionPayloadHeader preset fork} (made : payload.header = .ok header) :
    header.blobGasUsed = payload.blobGasUsed ∧ header.excessBlobGas = payload.excessBlobGas := by
  unfold ExecutionPayload.header at made
  obtain ⟨_, -, rest⟩ := Base.bind_ok_iff.mp made
  dsimp only at rest
  split at rest
  · obtain ⟨_, -, rest⟩ := Base.bind_ok_iff.mp rest
    cases rest
    exact ⟨rfl, rfl⟩
  · cases rest
    exact ⟨rfl, rfl⟩

omit [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] [NeZero preset.PTC_SIZE.toNat] in
/-- From Deneb to Fulu, a valid header of a slot before Deneb uses no blob gas.

Its execution header has zero blob gas used and zero excess blob gas, as the check requires. -/
theorem isValidLightClientHeader_blobGas_zero {config : Config}
    (deneb : .dencun ≤ fork) (beforeGloas : fork < .glamsterdam)
    {header : LightClientHeader preset fork}
    (valid : isValidLightClientHeader config header = .ok true)
    (early : computeEpochAtSlot preset header.beacon.slot < config.DENEB_FORK_EPOCH) :
    (header.execution ⟨Nat.le_trans (by decide) deneb, beforeGloas⟩).blobGasUsed deneb = 0 ∧
      (header.execution ⟨Nat.le_trans (by decide) deneb, beforeGloas⟩).excessBlobGas deneb = 0 := by
  have gloas : ¬ Fork.glamsterdam ≤ fork := Nat.not_le_of_lt beforeGloas
  have altair : Fork.altair ≤ fork := Nat.le_trans (by decide) deneb
  have capella : Fork.shapella ≤ fork := Nat.le_trans (by decide) deneb
  unfold isValidLightClientHeader at valid
  simp only [LightClientError.requireFork, altair, ↓reduceIte, gloas, dite_false, capella,
    dite_true, deneb, early, true_and, bind, Except.bind] at valid
  by_contra nonzero
  rw [not_and_or] at nonzero
  simp only [nonzero, ↓reduceIte, pure, Except.pure] at valid
  cases valid

/-- From Deneb to Fulu, a valid header has the blob gas of its payload, or SHA-256 collides. -/
theorem isValidLightClientHeader_blobGas {config : Config}
    -- The fork of the header is Deneb or later.
    (deneb : .dencun ≤ fork)
    -- The fork of the header is before Gloas.
    (beforeGloas : fork < .glamsterdam)
    {header : LightClientHeader preset fork}
    -- The header is valid.
    (valid : isValidLightClientHeader config header = .ok true)
    -- The slot of the header is from the Deneb fork epoch on.
    (started : config.DENEB_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot)
    -- The fork schedule must start Capella no later than Deneb.
    (ordered : config.CAPELLA_FORK_EPOCH ≤ config.DENEB_FORK_EPOCH)
    -- The body `body` is of the fork of the header.
    (body : BeaconBlockBody preset fork)
    -- Its root is the body root of the beacon header.
    (rooted : SszType.hashTreeRoot body = .ok header.beacon.bodyRoot)
    {payloadHeader : ExecutionPayloadHeader preset fork}
    -- The payload of the body gives the payload header `payloadHeader`.
    (made : (body.executionPayload
      ⟨Nat.le_trans (by decide) deneb, beforeGloas⟩).header = .ok payloadHeader) :
    -- The blob gas used of the header is that of the payload of the body.
    ((header.execution ⟨Nat.le_trans (by decide) deneb, beforeGloas⟩).blobGasUsed deneb =
        (body.executionPayload ⟨Nat.le_trans (by decide) deneb, beforeGloas⟩).blobGasUsed deneb ∧
      -- The excess blob gas of the header is that of the payload of the body.
      (header.execution ⟨Nat.le_trans (by decide) deneb, beforeGloas⟩).excessBlobGas deneb =
        (body.executionPayload
          ⟨Nat.le_trans (by decide) deneb, beforeGloas⟩).excessBlobGas deneb) ∨
      -- Or a first search, over the climbs of the two branches to the body root, names a collision.
      (∃ (leaf payloadRoot : Bytes32) (honest : List Bytes32) (a b : ByteArray),
        -- The header has the execution root `leaf`.
        getLcExecutionRoot config header = .ok leaf ∧
        -- The payload header of the body has the root `payloadRoot`.
        SszType.hashTreeRoot payloadHeader = .ok payloadRoot ∧
        -- The full node builds a branch `honest` for the body at node 25.
        computeMerkleProof body EXECUTION_PAYLOAD_GINDEX = .ok honest ∧
        -- The search over the last four nodes of the two branches names `a` and `b`.
        findBranchCollision EXECUTION_PAYLOAD_GINDEX 0 ⟨leaf.toArray⟩ ⟨payloadRoot.toArray⟩
            (((header.executionBranch (Nat.le_trans (by decide) deneb)).toList.drop
              ((header.executionBranch (Nat.le_trans (by decide) deneb)).toList.length -
                Nat.log2 EXECUTION_PAYLOAD_GINDEX)).map fun node => ⟨node.toArray⟩)
            ((honest.drop (honest.length - Nat.log2 EXECUTION_PAYLOAD_GINDEX)).map
              fun node => ⟨node.toArray⟩) = some (a, b) ∧
        -- They are messages of 64 bytes each.
        a.size = 64 ∧ b.size = 64 ∧
        -- They differ.
        a ≠ b ∧
        -- They have one SHA-256 digest.
        Cryptography.Hash.Sha256.hash a = Cryptography.Hash.Sha256.hash b) ∨
      -- Or a second search, over the hash inputs of the roots of the two headers, names one.
      ∃ leftTree rightTree,
        -- The execution header of the header has the commitment tree `leftTree`.
        valueTree (SszType.desc (ExecutionPayloadHeader preset fork))
          (SszType.toValue (header.execution ⟨Nat.le_trans (by decide) deneb, beforeGloas⟩)) =
            .ok leftTree ∧
        -- The payload header of the body has the commitment tree `rightTree`.
        valueTree (SszType.desc (ExecutionPayloadHeader preset fork))
          (SszType.toValue payloadHeader) = .ok rightTree ∧
        -- The search over the hash inputs of the two trees names `x` and `y`.
        ∃ x y, findMessageCollision leftTree.messages rightTree.messages = some (x, y) ∧
          -- `x` is a hash input of the first tree, and `y` of the second.
          x ∈ leftTree.messages ∧ y ∈ rightTree.messages ∧
          -- They are two different messages of 64 bytes with one SHA-256 digest.
          MessageCollision x y := by
  have capellaSlot : config.CAPELLA_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot :=
    UInt64.le_trans ordered started
  rcases isValidLightClientHeader_execution_eq (Nat.le_trans (by decide) deneb) beforeGloas valid
      capellaSlot (fun _ => started) body rooted made with same | collision
  · obtain ⟨used, excess⟩ := ExecutionPayload.header_blobGas made
    left
    rw [same, used, excess]
    exact ⟨rfl, rfl⟩
  · exact .inr collision

/-! ## Before Gloas: a header of a later fork than its block

A store of a later fork upgrades a header of an earlier fork before it checks it.

The fields of the block's payload header carry over, and a field of a later fork is zero.
-/

omit [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] [NeZero preset.PTC_SIZE.toNat] in
/-- From Deneb, a payload header with no blob gas is the upgrade of its Capella header. -/
theorem ExecutionPayloadHeader.eq_upgrade_toCapella (deneb : .dencun ≤ fork)
    (header : ExecutionPayloadHeader preset fork) (used : header.blobGasUsed deneb = 0)
    (excess : header.excessBlobGas deneb = 0) :
    header = (header.toCapella (Nat.le_trans (by decide) deneb)).upgrade fork := by
  cases header
  simp only [ExecutionPayloadHeader.toCapella, ExecutionPayloadHeader.upgrade]
  -- The withdrawals root carries over, and both blob gas fields are zero on each side.
  congr 1 <;> funext later <;>
    simp only [show ¬ Fork.dencun ≤ Fork.shapella by decide, ↓reduceDIte]
  · exact used
  · exact excess

omit [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] [NeZero preset.PTC_SIZE.toNat] in
/-- From Deneb to Fulu, a valid header of a slot before Deneb is its Capella header upgraded. -/
theorem isValidLightClientHeader_eq_upgrade_toCapella {config : Config}
    -- The fork of the header is Deneb or later.
    (deneb : .dencun ≤ fork)
    -- The fork of the header is before Gloas.
    (beforeGloas : fork < .glamsterdam)
    {header : LightClientHeader preset fork}
    -- The header is valid.
    (valid : isValidLightClientHeader config header = .ok true)
    -- The slot of the header is before the Deneb fork epoch.
    (early : computeEpochAtSlot preset header.beacon.slot < config.DENEB_FORK_EPOCH) :
    -- The execution header is its Capella form upgraded.
    header.execution ⟨Nat.le_trans (by decide) deneb, beforeGloas⟩ =
      ((header.execution ⟨Nat.le_trans (by decide) deneb, beforeGloas⟩).toCapella
        (Nat.le_trans (by decide) deneb)).upgrade fork :=
  have zero := isValidLightClientHeader_blobGas_zero deneb beforeGloas valid early
  ExecutionPayloadHeader.eq_upgrade_toCapella deneb _ zero.1 zero.2

omit [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] [NeZero preset.PTC_SIZE.toNat] in
/-- From Capella to Fulu, the execution root of a header is the root of its Capella form.

This holds at a slot from Capella and before Deneb.

The Capella form drops the two blob gas fields. -/
theorem getLcExecutionRoot_toCapella {config : Config} (capella : .shapella ≤ fork)
    (beforeGloas : fork < .glamsterdam) {header : LightClientHeader preset fork}
    (started : config.CAPELLA_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot)
    (early : computeEpochAtSlot preset header.beacon.slot < config.DENEB_FORK_EPOCH) :
    ∃ root, SszType.hashTreeRoot
        ((header.execution ⟨capella, beforeGloas⟩).toCapella capella) = .ok root ∧
      getLcExecutionRoot config header = .ok root := by
  have gloas : ¬ Fork.glamsterdam ≤ fork := Nat.not_le_of_lt beforeGloas
  have altair : Fork.altair ≤ fork := Nat.le_trans (by decide) capella
  have notDeneb := UInt64.not_le.mpr early
  obtain ⟨root, rooted⟩ := SszType.hashTreeRoot_total
    (ExecutionPayloadHeader.sized ((header.execution ⟨capella, beforeGloas⟩).toCapella capella))
  refine ⟨root, rooted, ?_⟩
  unfold getLcExecutionRoot
  simp [LightClientError.requireFork, altair, gloas, capella, notDeneb, started, bind,
    Except.bind, LightClientError.liftRoot, Except.mapError, rooted]

/-- Deneb to Fulu: a header of a Capella block has its upgraded payload header, or a collision. -/
theorem isValidLightClientHeader_execution_eq_upgrade_capella {config : Config}
    -- The fork of the header is Deneb or later.
    (deneb : .dencun ≤ fork)
    -- The fork of the header is before Gloas.
    (beforeGloas : fork < .glamsterdam)
    {header : LightClientHeader preset fork}
    -- The header is valid.
    (valid : isValidLightClientHeader config header = .ok true)
    -- The slot of the header is from the Capella fork epoch on.
    (started : config.CAPELLA_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot)
    -- The slot of the header is before the Deneb fork epoch.
    (early : computeEpochAtSlot preset header.beacon.slot < config.DENEB_FORK_EPOCH)
    -- The body `body` is a Capella body.
    (body : BeaconBlockBody preset .shapella)
    -- Its root is the body root of the beacon header.
    (rooted : SszType.hashTreeRoot body = .ok header.beacon.bodyRoot)
    {payloadHeader : ExecutionPayloadHeader preset .shapella}
    -- The payload of the body gives the payload header `payloadHeader`.
    (made : (body.executionPayload ⟨by decide, by decide⟩).header = .ok payloadHeader) :
    -- The header has that payload header upgraded: its fields, and zero for both blob gas fields.
    header.execution ⟨Nat.le_trans (by decide) deneb, beforeGloas⟩ =
        payloadHeader.upgrade fork ∨
      -- Or a first search, over the climbs of the two branches to the body root, names a collision.
      (∃ (leaf payloadRoot : Bytes32) (honest : List Bytes32) (a b : ByteArray),
        -- The header has the execution root `leaf`.
        getLcExecutionRoot config header = .ok leaf ∧
        -- The payload header of the body has the root `payloadRoot`.
        SszType.hashTreeRoot payloadHeader = .ok payloadRoot ∧
        -- The full node builds a branch `honest` for the body at node 25.
        computeMerkleProof body EXECUTION_PAYLOAD_GINDEX = .ok honest ∧
        -- The search over the last four nodes of the two branches names `a` and `b`.
        findBranchCollision EXECUTION_PAYLOAD_GINDEX 0 ⟨leaf.toArray⟩ ⟨payloadRoot.toArray⟩
            (((header.executionBranch (Nat.le_trans (by decide) deneb)).toList.drop
              ((header.executionBranch (Nat.le_trans (by decide) deneb)).toList.length -
                Nat.log2 EXECUTION_PAYLOAD_GINDEX)).map fun node => ⟨node.toArray⟩)
            ((honest.drop (honest.length - Nat.log2 EXECUTION_PAYLOAD_GINDEX)).map
              fun node => ⟨node.toArray⟩) = some (a, b) ∧
        -- They are messages of 64 bytes each.
        a.size = 64 ∧ b.size = 64 ∧
        -- They differ.
        a ≠ b ∧
        -- They have one SHA-256 digest.
        Cryptography.Hash.Sha256.hash a = Cryptography.Hash.Sha256.hash b) ∨
      -- Or a second search, over the hash inputs of the roots of two Capella headers, names one.
      ∃ leftTree rightTree,
        -- The Capella form of the execution header has the commitment tree `leftTree`.
        valueTree (SszType.desc (ExecutionPayloadHeader preset .shapella))
          (SszType.toValue ((header.execution ⟨Nat.le_trans (by decide) deneb,
            beforeGloas⟩).toCapella (Nat.le_trans (by decide) deneb))) = .ok leftTree ∧
        -- The payload header of the body has the commitment tree `rightTree`.
        valueTree (SszType.desc (ExecutionPayloadHeader preset .shapella))
          (SszType.toValue payloadHeader) = .ok rightTree ∧
        -- The search over the hash inputs of the two trees names `x` and `y`.
        ∃ x y, findMessageCollision leftTree.messages rightTree.messages = some (x, y) ∧
          -- `x` is a hash input of the first tree, and `y` of the second.
          x ∈ leftTree.messages ∧ y ∈ rightTree.messages ∧
          -- They are two different messages of 64 bytes with one SHA-256 digest.
          MessageCollision x y := by
  have capella : Fork.shapella ≤ fork := Nat.le_trans (by decide) deneb
  rcases isValidLightClientHeader_execution_binding capella beforeGloas valid started
      (bodyFork := .shapella) (by decide) (by decide) body rooted made
      (getLcExecutionRoot_toCapella capella beforeGloas started early) rfl with
    equal | collision
  · -- The Capella headers agree, and a valid header of this slot uses no blob gas.
    left
    rw [← equal]
    exact isValidLightClientHeader_eq_upgrade_toCapella deneb beforeGloas valid early
  · exact .inr collision

/-- Deneb to Fulu: a valid header of a Deneb block has its upgraded payload, or SHA-256 collides. -/
theorem isValidLightClientHeader_execution_eq_upgrade {config : Config}
    -- The fork of the header is Deneb or later.
    (deneb : .dencun ≤ fork)
    -- The fork of the header is before Gloas.
    (beforeGloas : fork < .glamsterdam)
    {header : LightClientHeader preset fork}
    -- The header is valid.
    (valid : isValidLightClientHeader config header = .ok true)
    -- The slot of the header is from the Capella fork epoch on.
    (started : config.CAPELLA_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot)
    -- The slot of the header is from the Deneb fork epoch on.
    (full : config.DENEB_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot)
    -- The fork of the body can be earlier or later than the fork of the header.
    {bodyFork : Fork}
    -- The fork of the body is Deneb or later.
    (bodyDeneb : .dencun ≤ bodyFork)
    -- The fork of the body is before Gloas.
    (bodyBefore : bodyFork < .glamsterdam)
    -- The body `body` is of that fork.
    (body : BeaconBlockBody preset bodyFork)
    -- Its root is the body root of the beacon header.
    (rooted : SszType.hashTreeRoot body = .ok header.beacon.bodyRoot)
    {payloadHeader : ExecutionPayloadHeader preset bodyFork}
    -- The payload of the body gives the payload header `payloadHeader`.
    (made : (body.executionPayload
      ⟨Nat.le_trans (by decide) bodyDeneb, bodyBefore⟩).header = .ok payloadHeader) :
    -- The header has that payload header upgraded; both forks have the same fields, so all stay.
    header.execution ⟨Nat.le_trans (by decide) deneb, beforeGloas⟩ =
        payloadHeader.upgrade fork ∨
      -- Or a first search, over the climbs of the two branches to the body root, names a collision.
      (∃ (leaf payloadRoot : Bytes32) (honest : List Bytes32) (a b : ByteArray),
        -- The header has the execution root `leaf`.
        getLcExecutionRoot config header = .ok leaf ∧
        -- The payload header of the body has the root `payloadRoot`.
        SszType.hashTreeRoot payloadHeader = .ok payloadRoot ∧
        -- The full node builds a branch `honest` for the body at node 25.
        computeMerkleProof body EXECUTION_PAYLOAD_GINDEX = .ok honest ∧
        -- The search over the last four nodes of the two branches names `a` and `b`.
        findBranchCollision EXECUTION_PAYLOAD_GINDEX 0 ⟨leaf.toArray⟩ ⟨payloadRoot.toArray⟩
            (((header.executionBranch (Nat.le_trans (by decide) deneb)).toList.drop
              ((header.executionBranch (Nat.le_trans (by decide) deneb)).toList.length -
                Nat.log2 EXECUTION_PAYLOAD_GINDEX)).map fun node => ⟨node.toArray⟩)
            ((honest.drop (honest.length - Nat.log2 EXECUTION_PAYLOAD_GINDEX)).map
              fun node => ⟨node.toArray⟩) = some (a, b) ∧
        -- They are messages of 64 bytes each.
        a.size = 64 ∧ b.size = 64 ∧
        -- They differ.
        a ≠ b ∧
        -- They have one SHA-256 digest.
        Cryptography.Hash.Sha256.hash a = Cryptography.Hash.Sha256.hash b) ∨
      -- Or a second search, over the hash inputs of the header and upgrade roots, names one.
      ∃ leftTree rightTree,
        -- The execution header of the header has the commitment tree `leftTree`.
        valueTree (SszType.desc (ExecutionPayloadHeader preset fork))
          (SszType.toValue (header.execution ⟨Nat.le_trans (by decide) deneb, beforeGloas⟩)) =
            .ok leftTree ∧
        -- The upgrade of the payload header of the body has the commitment tree `rightTree`.
        valueTree (SszType.desc (ExecutionPayloadHeader preset fork))
          (SszType.toValue (payloadHeader.upgrade fork)) = .ok rightTree ∧
        -- The search over the hash inputs of the two trees names `x` and `y`.
        ∃ x y, findMessageCollision leftTree.messages rightTree.messages = some (x, y) ∧
          -- `x` is a hash input of the first tree, and `y` of the second.
          x ∈ leftTree.messages ∧ y ∈ rightTree.messages ∧
          -- They are two different messages of 64 bytes with one SHA-256 digest.
          MessageCollision x y := by
  have capella : Fork.shapella ≤ fork := Nat.le_trans (by decide) deneb
  -- The upgrade of the payload header keeps its root.
  exact isValidLightClientHeader_execution_binding capella beforeGloas valid started
    (Nat.le_trans (by decide) bodyDeneb) bodyBefore body rooted made
    (getLcExecutionRoot_execution capella beforeGloas started (fun _ => full))
    (ExecutionPayloadHeader.hashTreeRoot_upgrade bodyDeneb deneb payloadHeader)

/-- Deneb to Fulu: a valid header has the blob gas of a Deneb to Fulu block, or SHA-256 collides. -/
theorem isValidLightClientHeader_blobGas_upgrade {config : Config}
    -- The fork of the header is Deneb or later.
    (deneb : .dencun ≤ fork)
    -- The fork of the header is before Gloas.
    (beforeGloas : fork < .glamsterdam)
    {header : LightClientHeader preset fork}
    -- The header is valid.
    (valid : isValidLightClientHeader config header = .ok true)
    -- The slot of the header is from the Deneb fork epoch on.
    (started : config.DENEB_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot)
    -- The fork schedule must start Capella no later than Deneb.
    (ordered : config.CAPELLA_FORK_EPOCH ≤ config.DENEB_FORK_EPOCH)
    -- The fork of the body can be earlier or later than the fork of the header.
    {bodyFork : Fork}
    -- The fork of the body is Deneb or later.
    (bodyDeneb : .dencun ≤ bodyFork)
    -- The fork of the body is before Gloas.
    (bodyBefore : bodyFork < .glamsterdam)
    -- The body `body` is of that fork.
    (body : BeaconBlockBody preset bodyFork)
    -- Its root is the body root of the beacon header.
    (rooted : SszType.hashTreeRoot body = .ok header.beacon.bodyRoot)
    {payloadHeader : ExecutionPayloadHeader preset bodyFork}
    -- The payload of the body gives the payload header `payloadHeader`.
    (made : (body.executionPayload
      ⟨Nat.le_trans (by decide) bodyDeneb, bodyBefore⟩).header = .ok payloadHeader) :
    -- The blob gas used of the header is that of the payload of the body.
    ((header.execution ⟨Nat.le_trans (by decide) deneb, beforeGloas⟩).blobGasUsed deneb =
        (body.executionPayload
          ⟨Nat.le_trans (by decide) bodyDeneb, bodyBefore⟩).blobGasUsed bodyDeneb ∧
      -- The excess blob gas of the header is that of the payload of the body.
      (header.execution ⟨Nat.le_trans (by decide) deneb, beforeGloas⟩).excessBlobGas deneb =
        (body.executionPayload
          ⟨Nat.le_trans (by decide) bodyDeneb, bodyBefore⟩).excessBlobGas bodyDeneb) ∨
      -- Or a first search, over the climbs of the two branches to the body root, names a collision.
      (∃ (leaf payloadRoot : Bytes32) (honest : List Bytes32) (a b : ByteArray),
        -- The header has the execution root `leaf`.
        getLcExecutionRoot config header = .ok leaf ∧
        -- The payload header of the body has the root `payloadRoot`.
        SszType.hashTreeRoot payloadHeader = .ok payloadRoot ∧
        -- The full node builds a branch `honest` for the body at node 25.
        computeMerkleProof body EXECUTION_PAYLOAD_GINDEX = .ok honest ∧
        -- The search over the last four nodes of the two branches names `a` and `b`.
        findBranchCollision EXECUTION_PAYLOAD_GINDEX 0 ⟨leaf.toArray⟩ ⟨payloadRoot.toArray⟩
            (((header.executionBranch (Nat.le_trans (by decide) deneb)).toList.drop
              ((header.executionBranch (Nat.le_trans (by decide) deneb)).toList.length -
                Nat.log2 EXECUTION_PAYLOAD_GINDEX)).map fun node => ⟨node.toArray⟩)
            ((honest.drop (honest.length - Nat.log2 EXECUTION_PAYLOAD_GINDEX)).map
              fun node => ⟨node.toArray⟩) = some (a, b) ∧
        -- They are messages of 64 bytes each.
        a.size = 64 ∧ b.size = 64 ∧
        -- They differ.
        a ≠ b ∧
        -- They have one SHA-256 digest.
        Cryptography.Hash.Sha256.hash a = Cryptography.Hash.Sha256.hash b) ∨
      -- Or a second search, over the hash inputs of the header and upgrade roots, names one.
      ∃ leftTree rightTree,
        -- The execution header of the header has the commitment tree `leftTree`.
        valueTree (SszType.desc (ExecutionPayloadHeader preset fork))
          (SszType.toValue (header.execution ⟨Nat.le_trans (by decide) deneb, beforeGloas⟩)) =
            .ok leftTree ∧
        -- The upgrade of the payload header of the body has the commitment tree `rightTree`.
        valueTree (SszType.desc (ExecutionPayloadHeader preset fork))
          (SszType.toValue (payloadHeader.upgrade fork)) = .ok rightTree ∧
        -- The search over the hash inputs of the two trees names `x` and `y`.
        ∃ x y, findMessageCollision leftTree.messages rightTree.messages = some (x, y) ∧
          -- `x` is a hash input of the first tree, and `y` of the second.
          x ∈ leftTree.messages ∧ y ∈ rightTree.messages ∧
          -- They are two different messages of 64 bytes with one SHA-256 digest.
          MessageCollision x y := by
  rcases isValidLightClientHeader_execution_eq_upgrade deneb beforeGloas valid
      (UInt64.le_trans ordered started) started bodyDeneb bodyBefore body rooted made with
    same | collision
  · obtain ⟨used, excess⟩ := ExecutionPayload.header_blobGas made
    left
    rw [same, ← used, ← excess]
    simp [ExecutionPayloadHeader.upgrade, bodyDeneb]
  · exact .inr collision

/-- Before Gloas, an upgraded valid header has its upgraded payload header, or SHA-256 collides. -/
theorem LightClientHeader.isValidLightClientHeader_upgrade_execution {config : Config}
    -- The header is at a fork `pre`, upgraded to a fork `post`.
    {pre post : Fork}
    -- The fork `post` is the fork `pre` or later.
    {later : pre ≤ post}
    -- The fork of the header is Capella or later.
    (capella : .shapella ≤ pre)
    -- The fork of the upgrade is before Gloas.
    (postBefore : post < .glamsterdam)
    {header : LightClientHeader preset pre} {upgraded : LightClientHeader preset post}
    -- The header is valid.
    (valid : isValidLightClientHeader config header = .ok true)
    -- The slot of the header is from the Capella fork epoch on.
    (started : config.CAPELLA_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot)
    -- For a header from Deneb, the slot is also from the Deneb fork epoch on.
    (full : .dencun ≤ pre →
      config.DENEB_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot)
    -- The body `body` is of the fork of the header.
    (body : BeaconBlockBody preset pre)
    -- Its root is the body root of the beacon header.
    (rooted : SszType.hashTreeRoot body = .ok header.beacon.bodyRoot)
    {payloadHeader : ExecutionPayloadHeader preset pre}
    -- The payload of the body gives the payload header `payloadHeader`.
    (made : (body.executionPayload ⟨Nat.le_trans (by decide) capella,
      Nat.lt_of_le_of_lt later postBefore⟩).header = .ok payloadHeader)
    -- The upgrade of the header to the fork `post` is `upgraded`.
    (computed : header.upgrade config post later = .ok upgraded) :
    -- The upgrade has that payload header upgraded, with zero for each field the block lacks.
    upgraded.execution ⟨Nat.le_trans capella later, postBefore⟩ = payloadHeader.upgrade post ∨
      -- Or a first search, over the climbs of the two branches to the body root, names a collision.
      (∃ (leaf payloadRoot : Bytes32) (honest : List Bytes32) (a b : ByteArray),
        -- The header has the execution root `leaf`.
        getLcExecutionRoot config header = .ok leaf ∧
        -- The payload header of the body has the root `payloadRoot`.
        SszType.hashTreeRoot payloadHeader = .ok payloadRoot ∧
        -- The full node builds a branch `honest` for the body at node 25.
        computeMerkleProof body EXECUTION_PAYLOAD_GINDEX = .ok honest ∧
        -- The search over the last four nodes of the two branches names `a` and `b`.
        findBranchCollision EXECUTION_PAYLOAD_GINDEX 0 ⟨leaf.toArray⟩ ⟨payloadRoot.toArray⟩
            (((header.executionBranch capella).toList.drop
              ((header.executionBranch capella).toList.length -
                Nat.log2 EXECUTION_PAYLOAD_GINDEX)).map fun node => ⟨node.toArray⟩)
            ((honest.drop (honest.length - Nat.log2 EXECUTION_PAYLOAD_GINDEX)).map
              fun node => ⟨node.toArray⟩) = some (a, b) ∧
        -- They are messages of 64 bytes each.
        a.size = 64 ∧ b.size = 64 ∧
        -- They differ.
        a ≠ b ∧
        -- They have one SHA-256 digest.
        Cryptography.Hash.Sha256.hash a = Cryptography.Hash.Sha256.hash b) ∨
      -- Or a second search, over the hash inputs of the roots of the two headers, names one.
      ∃ leftTree rightTree,
        -- The execution header of the header before the upgrade has the commitment tree `leftTree`.
        valueTree (SszType.desc (ExecutionPayloadHeader preset pre))
          (SszType.toValue (header.execution
            ⟨capella, Nat.lt_of_le_of_lt later postBefore⟩)) = .ok leftTree ∧
        -- The payload header of the body has the commitment tree `rightTree`.
        valueTree (SszType.desc (ExecutionPayloadHeader preset pre))
          (SszType.toValue payloadHeader) = .ok rightTree ∧
        -- The search over the hash inputs of the two trees names `x` and `y`.
        ∃ x y, findMessageCollision leftTree.messages rightTree.messages = some (x, y) ∧
          -- `x` is a hash input of the first tree, and `y` of the second.
          x ∈ leftTree.messages ∧ y ∈ rightTree.messages ∧
          -- They are two different messages of 64 bytes with one SHA-256 digest.
          MessageCollision x y := by
  rcases isValidLightClientHeader_execution_eq capella (Nat.lt_of_le_of_lt later postBefore) valid
      started full body rooted made with same | collision
  · left
    rw [LightClientHeader.upgrade_execution capella postBefore computed, same]
  · exact .inr collision

/-! ## From Gloas: the block hash

A header of a slot from Capella to Fulu climbs from the block hash to its execution root.
-/

/-- From Gloas, node 2856 of a sized body is the parent block hash of its bid. -/
theorem BeaconBlockBody.nodeRoot_parentBlockHash (gloas : .glamsterdam ≤ fork)
    (body : BeaconBlockBody preset fork) (sized : SszType.Sized body) :
    nodeRoot (SszType.desc (BeaconBlockBody preset fork)) (SszType.toValue body)
      EXECUTION_BLOCK_HASH_GINDEX_GLOAS =
      .ok ⟨(body.signedExecutionPayloadBid gloas).message.parentBlockHash.toArray⟩ := by
  set signed := body.signedExecutionPayloadBid gloas
  -- The bid is a field of the body, and its message a field of the bid, so both are sized.
  have signedSized : SszType.Sized signed := by
    cases fork
    all_goals try exact absurd gloas (by decide)
    all_goals
      unfold SszType.Sized SszType.desc SszType.toValue BeaconBlockBody.instSszType
        SszType.forkContainer at sized
      simp only [show Fork.glamsterdam ≤ _ from gloas, ↓reduceIte] at sized
      cases sized with
      | progressiveContainer each =>
        exact each (SszType.desc (SignedExecutionPayloadBid preset _), SszType.toValue signed)
          (by simp +decide [SszFields.descs, SszFields.toValues, signed])
  have messageSized : SszType.Sized signed.message := by
    cases signedSized with
    | container each =>
      exact each (SszType.desc (ExecutionPayloadBid preset fork), SszType.toValue signed.message)
        (by simp [SszFields.descs, SszFields.toValues])
  have bid : PathSelects (SszType.desc (ExecutionPayloadBid preset fork))
      (SszType.toValue signed.message) [.field "parent_block_hash"]
      ⟨signed.message.parentBlockHash.toArray⟩ := by
    cases fork
    all_goals try exact absurd gloas (by decide)
    all_goals
      apply PathSelects.progressiveField
        (LawfulSszType.wellFormed (α := ExecutionPayloadBid preset _))
        (LawfulSszType.fits signed.message) messageSized (ordinal := 0)
        (child := SszType.desc Hash32)
        (inner := .bytes ⟨signed.message.parentBlockHash.toArray⟩)
      · rfl
      · rfl
      · rfl
      · exact .root (hashTreeRoot_chunk (by simp [bytesPerChunk]))
  have bidSigned : PathSelects (SszType.desc (SignedExecutionPayloadBid preset fork))
      (SszType.toValue signed) [.field "message", .field "parent_block_hash"]
      ⟨signed.message.parentBlockHash.toArray⟩ :=
    PathSelects.containerField
      (LawfulSszType.wellFormed (α := SignedExecutionPayloadBid preset fork))
      (LawfulSszType.fits signed) signedSized rfl rfl rfl bid
  have selected : PathSelects (SszType.desc (BeaconBlockBody preset fork)) (SszType.toValue body)
      [.field "signed_execution_payload_bid", .field "message", .field "parent_block_hash"]
      ⟨signed.message.parentBlockHash.toArray⟩ := by
    cases fork
    all_goals try exact absurd gloas (by decide)
    all_goals
      apply PathSelects.progressiveField
        (LawfulSszType.wellFormed (α := type_of% body)) (LawfulSszType.fits body) sized
        (child := SszType.desc (SignedExecutionPayloadBid preset _))
        (inner := SszType.toValue signed)
      · rfl
      · rfl
      · rfl
      · exact bidSigned
  exact selected.nodeRoot_eq (executionBlockHashGindexGloas_eq_of_le gloas)

omit [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] [NeZero preset.PTC_SIZE.toNat] in
/-- The generalized index at which a header from Gloas proves its block hash, for its slot.

It is that of Gloas from Gloas, else that of Deneb from Deneb, else that of Capella.

A slot before Capella also gets the index of Capella, which the check does not read there. -/
def executionBlockHashGindexAtSlot (config : Config) (slot : Slot) : Nat :=
  if config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset slot then
    EXECUTION_BLOCK_HASH_GINDEX_GLOAS
  else if config.DENEB_FORK_EPOCH ≤ computeEpochAtSlot preset slot then
    EXECUTION_BLOCK_HASH_GINDEX_DENEB
  else EXECUTION_BLOCK_HASH_GINDEX

omit [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] [NeZero preset.PTC_SIZE.toNat] in
/-- Each block hash index names a node below the root. -/
theorem two_le_executionBlockHashGindexAtSlot (config : Config) (slot : Slot) :
    2 ≤ executionBlockHashGindexAtSlot (preset := preset) config slot := by
  unfold executionBlockHashGindexAtSlot
  split_ifs <;> decide

omit [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] [NeZero preset.PTC_SIZE.toNat] in
/-- From Gloas, a valid header proves its block hash by the index of the fork of its slot. -/
theorem isValidLightClientHeader_blockHashBranch {config : Config}
    -- The fork of the header is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {header : LightClientHeader preset fork}
    -- The header is valid.
    (valid : isValidLightClientHeader config header = .ok true)
    -- The slot is from the Gloas, the Deneb or the Capella fork epoch on.
    (reached : config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot ∨
      config.DENEB_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot ∨
      config.CAPELLA_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot) :
    -- The branch proves the block hash against the body root of the beacon header.
    isValidNormalizedMerkleBranch (header.executionBlockHash gloas)
      (header.executionBranch (Nat.le_trans (by decide) gloas)).toList
      -- The index is that of Gloas from Gloas, else of Deneb from Deneb, else of Capella.
      (executionBlockHashGindexAtSlot (preset := preset) config header.beacon.slot)
      header.beacon.bodyRoot = .ok true := by
  have altair : Fork.altair ≤ fork := Nat.le_trans (by decide) gloas
  unfold isValidLightClientHeader at valid
  unfold executionBlockHashGindexAtSlot
  simp only [LightClientError.requireFork, altair, ↓reduceIte, gloas, dite_true, bind,
    Except.bind, LightClientError.liftRoot, Except.mapError] at valid
  split_ifs at valid ⊢ <;> first
    | (split at valid <;> simp_all)
    | (exfalso; simp_all)

/-- From Gloas, a valid header of a block from Gloas carries the parent block hash of its bid. -/
theorem isValidLightClientHeader_parentBlockHash {config : Config}
    -- The fork of the header is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {header : LightClientHeader preset fork}
    -- The header is valid.
    (valid : isValidLightClientHeader config header = .ok true)
    -- The slot of the header is from the Gloas fork epoch on.
    (gloasSlot : config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot)
    {bodyFork : Fork}
    -- The fork of the body is Gloas or later.
    (bodyGloas : .glamsterdam ≤ bodyFork)
    -- A body of that fork.
    (body : BeaconBlockBody preset bodyFork)
    -- The body has the body root of the beacon header.
    (rooted : SszType.hashTreeRoot body = .ok header.beacon.bodyRoot) :
    -- The block hash of the header is the parent block hash of the bid of the body.
    header.executionBlockHash gloas =
        (body.signedExecutionPayloadBid bodyGloas).message.parentBlockHash ∨
      -- Or the full node builds a branch `honest` for the body at the index of the block hash.
      ∃ honest a b, computeMerkleProof body EXECUTION_BLOCK_HASH_GINDEX_GLOAS = .ok honest ∧
        -- The search over the last 11 nodes of the two branches names `a` and `b`.
        findBranchCollision EXECUTION_BLOCK_HASH_GINDEX_GLOAS 0
            ⟨(header.executionBlockHash gloas).toArray⟩
            ⟨(body.signedExecutionPayloadBid bodyGloas).message.parentBlockHash.toArray⟩
            (((header.executionBranch (Nat.le_trans (by decide) gloas)).toList.drop
              ((header.executionBranch (Nat.le_trans (by decide) gloas)).toList.length -
                Nat.log2 EXECUTION_BLOCK_HASH_GINDEX_GLOAS)).map fun node => ⟨node.toArray⟩)
            ((honest.drop (honest.length - Nat.log2 EXECUTION_BLOCK_HASH_GINDEX_GLOAS)).map
              fun node => ⟨node.toArray⟩) = some (a, b) ∧
        -- They are messages of 64 bytes each.
        a.size = 64 ∧ b.size = 64 ∧
        -- They differ.
        a ≠ b ∧
        -- They have one SHA-256 digest.
        Cryptography.Hash.Sha256.hash a = Cryptography.Hash.Sha256.hash b := by
  have climbs := isValidLightClientHeader_blockHashBranch gloas valid (.inl gloasSlot)
  simp only [executionBlockHashGindexAtSlot, gloasSlot, ↓reduceIte] at climbs
  exact isValidNormalizedMerkleBranch_value (by decide) climbs body rooted
    (BeaconBlockBody.nodeRoot_parentBlockHash bodyGloas body (SszType.sized_of_hashTreeRoot rooted))

/-- From Gloas, a valid header of a block from Capella to Fulu carries the hash of its payload. -/
theorem isValidLightClientHeader_executionBlockHash {config : Config}
    -- The fork of the header is Gloas or later.
    (gloas : .glamsterdam ≤ fork) {header : LightClientHeader preset fork}
    -- The header is valid.
    (valid : isValidLightClientHeader config header = .ok true)
    -- The slot of the header is before the Gloas fork epoch.
    (earlier : computeEpochAtSlot preset header.beacon.slot < config.GLOAS_FORK_EPOCH)
    -- The slot of the header is from the Capella fork epoch on.
    (started : config.CAPELLA_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot)
    {bodyFork : Fork}
    -- The fork of the body is Capella or later.
    (bodyCapella : .shapella ≤ bodyFork)
    -- The fork of the body is before Gloas.
    (bodyBefore : bodyFork < .glamsterdam)
    -- The body is from Deneb exactly when the slot is from the Deneb fork epoch on.
    (layout : config.DENEB_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot ↔
      .dencun ≤ bodyFork)
    -- A body of that fork.
    (body : BeaconBlockBody preset bodyFork)
    -- The body has the body root of the beacon header.
    (rooted : SszType.hashTreeRoot body = .ok header.beacon.bodyRoot) :
    -- The block hash of the header is the block hash of the payload of the body.
    header.executionBlockHash gloas =
        (body.executionPayload ⟨Nat.le_trans (by decide) bodyCapella, bodyBefore⟩).blockHash ∨
      -- Or the full node builds a branch `honest` for the body at the index of the block hash.
      ∃ honest a b, computeMerkleProof body
          (if .dencun ≤ bodyFork then EXECUTION_BLOCK_HASH_GINDEX_DENEB
            else EXECUTION_BLOCK_HASH_GINDEX) = .ok honest ∧
        -- The search over the last 9 nodes from Deneb, else 8, of the branches names `a` and `b`.
        findBranchCollision
            (if .dencun ≤ bodyFork then EXECUTION_BLOCK_HASH_GINDEX_DENEB
              else EXECUTION_BLOCK_HASH_GINDEX) 0
            ⟨(header.executionBlockHash gloas).toArray⟩
            ⟨(body.executionPayload ⟨Nat.le_trans (by decide) bodyCapella,
              bodyBefore⟩).blockHash.toArray⟩
            (((header.executionBranch (Nat.le_trans (by decide) gloas)).toList.drop
              ((header.executionBranch (Nat.le_trans (by decide) gloas)).toList.length -
                Nat.log2 (if .dencun ≤ bodyFork then EXECUTION_BLOCK_HASH_GINDEX_DENEB
                  else EXECUTION_BLOCK_HASH_GINDEX))).map fun node => ⟨node.toArray⟩)
            ((honest.drop (honest.length - Nat.log2
              (if .dencun ≤ bodyFork then EXECUTION_BLOCK_HASH_GINDEX_DENEB
                else EXECUTION_BLOCK_HASH_GINDEX))).map fun node => ⟨node.toArray⟩) = some (a, b) ∧
        -- They are messages of 64 bytes each.
        a.size = 64 ∧ b.size = 64 ∧
        -- They differ.
        a ≠ b ∧
        -- They have one SHA-256 digest.
        Cryptography.Hash.Sha256.hash a = Cryptography.Hash.Sha256.hash b := by
  have climbs := isValidLightClientHeader_blockHashBranch gloas valid (.inr (.inr started))
  have notGloas : ¬ config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot :=
    UInt64.not_le.mpr earlier
  -- The index the client reads is the index of the payload of a body of the fork of the slot.
  have same : (if config.DENEB_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot then
      EXECUTION_BLOCK_HASH_GINDEX_DENEB else EXECUTION_BLOCK_HASH_GINDEX) =
      (if .dencun ≤ bodyFork then EXECUTION_BLOCK_HASH_GINDEX_DENEB
        else EXECUTION_BLOCK_HASH_GINDEX) := by
    by_cases deneb : Fork.dencun ≤ bodyFork <;> simp [layout, deneb]
  simp only [executionBlockHashGindexAtSlot, notGloas, ↓reduceIte, same] at climbs
  exact isValidNormalizedMerkleBranch_value (by split <;> decide) climbs body rooted
    (BeaconBlockBody.nodeRoot_executionBlockHash bodyCapella bodyBefore body)

omit [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] [NeZero preset.PTC_SIZE.toNat] in
/-- The root a Gloas header rebuilds for an execution header, for every flag, branch and fork. -/
theorem rebuildLcExecutionRoot_eq {empty : Bool} {blockHash : Hash32} {branch : List Bytes32}
    {payloadFork : Fork} :
    -- The rebuilt root is the value below.
    rebuildLcExecutionRoot (preset := preset) empty blockHash branch payloadFork =
      -- For the empty header it is the root of the empty execution header of the given fork.
      if empty then
        LightClientError.liftRoot
          (SszType.hashTreeRoot (ExecutionPayloadHeader.empty preset payloadFork))
      else
        -- Otherwise a slice of the branch has 5 nodes when the fork is from Deneb, and 4 otherwise.
        --
        -- They are `floorlog2` of the block hash nodes 44 and 28 of the payload header.
        --
        -- Gloas light client sync protocol, §Modified `get_lc_execution_root`.
        let depth := if .dencun ≤ payloadFork then 5 else 4
        -- The block hash climbs as field 12, and a slice below `depth` nodes gives an error.
        LightClientError.liftRoot (computeMerkleBranchRoot blockHash
          -- The slice ends before the last 4 nodes, which climb from node 25 to the body root.
          (branch.extract (branch.length - (4 + depth)) (branch.length - 4)) depth 12) := by
  have payload : Nat.log2 EXECUTION_PAYLOAD_GINDEX = 4 := by decide +kernel
  have deneb : Nat.log2 44 = 5 := by decide +kernel
  have capella : Nat.log2 28 = 4 := by decide +kernel
  unfold rebuildLcExecutionRoot
  cases empty
  · -- Both indices are 12 at their depth, and the two cuts of the branch make one slice.
    by_cases later : Fork.dencun ≤ payloadFork <;>
      simp [later, payload, deneb, capella, payloadHeaderBlockHashGindex,
        getSubtreeIndex, gindexDepth, gindexBelow, bind, Except.bind, pure, Except.pure,
        LightClientError.liftRoot, Except.mapError, List.drop_take] <;>
      congr 3
  · simp

omit [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] [NeZero preset.PTC_SIZE.toNat] in
/-- From Gloas, the execution root of a header is rebuilt for a slot before Gloas. -/
theorem getLcExecutionRoot_rebuild {config : Config}
    -- The fork of the header is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {header : LightClientHeader preset fork}
    -- The slot of the header is before the Gloas fork epoch.
    (earlier : computeEpochAtSlot preset header.beacon.slot < config.GLOAS_FORK_EPOCH)
    -- The slot is from the Capella or from the Deneb fork epoch on.
    (started : config.CAPELLA_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot ∨
      config.DENEB_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot) :
    -- The execution root is rebuilt from the block hash and the branch of the header.
    getLcExecutionRoot config header =
      rebuildLcExecutionRoot (preset := preset)
        (sameSszValue header (LightClientHeader.empty preset fork))
        (header.executionBlockHash gloas)
        (header.executionBranch (Nat.le_trans (by decide) gloas)).toList
        -- The rebuilt header is that of Deneb for a slot from Deneb, and of Capella otherwise.
        (if config.DENEB_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot then .dencun
          else .shapella) := by
  have altair : Fork.altair ≤ fork := Nat.le_trans (by decide) gloas
  have notGloas : ¬ config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot :=
    UInt64.not_le.mpr earlier
  unfold getLcExecutionRoot
  simp only [LightClientError.requireFork, altair, ↓reduceIte, gloas, dite_true, notGloas, bind,
    Except.bind]
  split_ifs with deneb capella
  · rfl
  · rfl
  · exact absurd (started.resolve_right deneb) capella

omit [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] [NeZero preset.PTC_SIZE.toNat] in
/-- From Gloas, the execution branch of a header has 11 nodes.

The Gloas light client sync protocol gives it `floorlog2(2856) = 11`, §Modified `ExecutionBranch`.
-/
private theorem executionBranch_length_of_gloas (gloas : .glamsterdam ≤ fork)
    (header : LightClientHeader preset fork) :
    (header.executionBranch (Nat.le_trans (by decide) gloas)).toList.length = 11 := by
  have eleven : Nat.log2 (executionBranchGindex fork) = 11 := by
    simp only [executionBranchGindex, gloas, ↓reduceIte]
    unfold EXECUTION_BLOCK_HASH_GINDEX_GLOAS
    decide +kernel
  simp [eleven]

omit [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] [NeZero preset.PTC_SIZE.toNat] in
/-- From Gloas, the rebuilt execution root of a valid header climbs to its body root.

The payload root is node 25 of the body: Capella light client sync protocol, §Constants.

The branch has 11 nodes: Gloas light client sync protocol, §Modified `ExecutionBranch`. -/
private theorem getLcExecutionRoot_climbs {config : Config}
    -- The fork of the header is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {header : LightClientHeader preset fork}
    -- The header is valid.
    (valid : isValidLightClientHeader config header = .ok true)
    -- The slot of the header is before the Gloas fork epoch.
    (earlier : computeEpochAtSlot preset header.beacon.slot < config.GLOAS_FORK_EPOCH)
    -- The slot of the header is from the Capella fork epoch on.
    (started : config.CAPELLA_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot)
    -- The header is not the empty one.
    (full : sameSszValue header (LightClientHeader.empty preset fork) = false) :
    -- The header has the execution root `leaf`.
    ∃ leaf, getLcExecutionRoot config header = .ok leaf ∧
      -- The last four nodes of the branch climb from that root, at node 25, to the body root.
      isValidNormalizedMerkleBranch leaf
        ((header.executionBranch (Nat.le_trans (by decide) gloas)).toList.drop
          ((header.executionBranch (Nat.le_trans (by decide) gloas)).toList.length -
            Nat.log2 EXECUTION_PAYLOAD_GINDEX))
        EXECUTION_PAYLOAD_GINDEX header.beacon.bodyRoot = .ok true := by
  set branch := (header.executionBranch (Nat.le_trans (by decide) gloas)).toList
  set blockHash := header.executionBlockHash gloas
  have notGloas : ¬ config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot :=
    UInt64.not_le.mpr earlier
  have climbs := isValidLightClientHeader_blockHashBranch gloas valid (.inr (.inr started))
  simp only [executionBlockHashGindexAtSlot, notGloas, ↓reduceIte] at climbs
  rw [getLcExecutionRoot_rebuild gloas earlier (.inl started), rebuildLcExecutionRoot_eq]
  simp only [full, Bool.false_eq_true, ↓reduceIte]
  -- The joined index is that of the payload, then of the block hash in its header.
  --
  -- The header is that of Deneb at a slot from Deneb, and of Capella before.
  obtain ⟨payloadFork, gindex, inner, depth, forked, chosen, joined, innerDepth,
      innerLow, deep, joinedDepth⟩ : ∃ (payloadFork : Fork) (gindex inner depth : Nat),
      (if config.DENEB_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot then
        Fork.dencun else .shapella) = payloadFork ∧
      (if config.DENEB_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot then
        EXECUTION_BLOCK_HASH_GINDEX_DENEB else EXECUTION_BLOCK_HASH_GINDEX) = gindex ∧
      gindexConcat EXECUTION_PAYLOAD_GINDEX inner = .ok gindex ∧
      Nat.log2 inner = depth ∧ inner % 2 ^ depth = 12 ∧
      (if .dencun ≤ payloadFork then 5 else 4) = depth ∧ Nat.log2 gindex = 4 + depth := by
    by_cases deneb : config.DENEB_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot
    · refine ⟨.dencun, EXECUTION_BLOCK_HASH_GINDEX_DENEB, 44, 5, by simp [deneb],
        by simp [deneb], gindexConcat_payloadHeaderBlockHash_deneb, by decide +kernel, by decide,
        by decide, by unfold EXECUTION_BLOCK_HASH_GINDEX_DENEB; decide +kernel⟩
    · refine ⟨.shapella, EXECUTION_BLOCK_HASH_GINDEX, 28, 4, by simp [deneb],
        by simp [deneb], gindexConcat_payloadHeaderBlockHash_capella, by decide +kernel, by decide,
        by decide, by unfold EXECUTION_BLOCK_HASH_GINDEX; decide +kernel⟩
  rw [forked, deep]
  rw [chosen] at climbs
  -- The branch verifies at the joined index, by its last nodes, and the nodes before are zero.
  have gindexTwo : 2 ≤ gindex := by
    have := (gindexConcat_facts joined).2.2
    have := Nat.mul_le_mul_right (2 ^ Nat.log2 inner) (show 2 ≤ EXECUTION_PAYLOAD_GINDEX by decide)
    have := Nat.two_pow_pos (Nat.log2 inner)
    omega
  obtain ⟨-, verified⟩ := (isValidNormalizedMerkleBranch_iff gindexTwo).mp climbs
  obtain ⟨-, -, built⟩ := (verifyMerkleProof_eq_true_iff ..).mp verified
  obtain ⟨length, -⟩ := calculateMerkleRootUnchecked_shape built
  rw [joinedDepth] at verified length
  -- From Gloas the branch has 11 nodes, and the joined index is at most 9 deep.
  have branchLength : branch.length = 11 := executionBranch_length_of_gloas gloas header
  have depthLe : depth ≤ 5 := by rw [← deep]; split <;> omega
  -- The last nodes split into the nodes in the payload header and the four above the payload.
  set tail := branch.drop (branch.length - (4 + depth))
  have dropped : tail.drop depth = branch.drop (branch.length - 4) := by
    simp only [tail, List.drop_drop]
    congr 1
    omega
  have split : tail = tail.take depth ++ branch.drop (branch.length - 4) := by
    rw [← dropped, List.take_append_drop]
  rw [split, List.map_append] at verified
  have middle := verifyMerkleProof_of_append joined (by decide)
    (by simp [tail, innerDepth]; omega) verified
  -- The rebuilt root is that middle node, read at the index of the block hash in its header.
  have slice : branch.extract (branch.length - (4 + depth)) (branch.length - 4) =
      tail.take depth := by
    simp only [tail, List.extract_eq_take_drop]
    congr 1
    omega
  have same : climbBranch 12 0 ⟨blockHash.toArray⟩ ((tail.take depth).map fun node =>
      ⟨node.toArray⟩) = climbBranch inner 0 ⟨blockHash.toArray⟩
        ((tail.take depth).map fun node => ⟨node.toArray⟩) := by
    refine climbBranch_congr fun i below => ?_
    simp only [List.length_map, List.length_take] at below
    rw [← innerLow, Nat.zero_add, gindexBit_mod_two_pow (by omega)]
  obtain ⟨width, -, -⟩ := (verifyMerkleProof_eq_true_iff ..).mp middle
  set node := climbBranch inner 0 ⟨blockHash.toArray⟩
    ((tail.take depth).map fun node => ⟨node.toArray⟩)
  let leaf : Bytes32 := ⟨node.data, by simpa [bytesPerChunk] using width⟩
  have chunked : toChunk node = .ok leaf := toChunk_ok_iff.mpr rfl
  have payloadDepth : Nat.log2 EXECUTION_PAYLOAD_GINDEX = 4 := by decide +kernel
  refine ⟨leaf, ?_, ?_⟩
  · -- The rebuilt root climbs the slice of the branch in the payload header.
    have enough : ¬ (tail.take depth).length < depth := by
      simp only [List.length_take, tail, List.length_drop]
      omega
    erw [slice]
    simp only [computeMerkleBranchRoot, enough, ↓reduceIte, List.take_take,
      Nat.min_self, LightClientError.liftRoot, Except.mapError]
    erw [same, chunked]
  · -- The four nodes above the payload climb from that node to the body root.
    rw [isValidNormalizedMerkleBranch_iff (by decide), payloadDepth]
    have four : (branch.drop (branch.length - 4)).length = 4 := by
      simp only [List.length_drop]
      omega
    refine ⟨by simp [four], ?_⟩
    rw [four, Nat.sub_self, List.drop_zero]
    exact middle

omit [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] [NeZero preset.PTC_SIZE.toNat] in
/-- From Gloas, the rebuilt root climbs from the block hash by the slice that the rebuild reads.

The rebuild cuts the last four nodes from the branch.

The slice is the last `d` nodes of what remains, for the depth `d` of the block hash index. -/
private theorem rebuildLcExecutionRoot_verify {blockHash root : Bytes32} {branch : List Bytes32}
    {payloadFork : Fork}
    -- The rebuild for a header other than the empty one gives `root`.
    (rebuilt : rebuildLcExecutionRoot (preset := preset) false blockHash branch payloadFork =
      .ok root) :
    -- The slice climbs from the block hash to `root`, at the index of the block hash.
    verifyMerkleProof ⟨blockHash.toArray⟩
      (((branch.take (branch.length - Nat.log2 EXECUTION_PAYLOAD_GINDEX)).drop
        ((branch.take (branch.length - Nat.log2 EXECUTION_PAYLOAD_GINDEX)).length -
          Nat.log2 (payloadHeaderBlockHashGindex payloadFork))).map fun node => ⟨node.toArray⟩)
      (payloadHeaderBlockHashGindex payloadFork) ⟨root.toArray⟩ = .ok true := by
  set gindex := payloadHeaderBlockHashGindex payloadFork
  set inner := branch.take (branch.length - Nat.log2 EXECUTION_PAYLOAD_GINDEX)
  have named : 2 ≤ gindex := by
    unfold gindex payloadHeaderBlockHashGindex
    split <;> decide
  have nonzero : gindex ≠ 0 := by omega
  have subtree : LightClientError.liftRoot (getSubtreeIndex gindex) =
      .ok (gindex % 2 ^ Nat.log2 gindex) := by
    rw [LightClientError.liftRoot_ok]
    simp [getSubtreeIndex, gindexDepth, gindexBelow, nonzero, bind, Except.bind, pure,
      Except.pure]
  have computed : computeMerkleBranchRoot blockHash (inner.drop (inner.length - Nat.log2 gindex))
      (Nat.log2 gindex) (gindex % 2 ^ Nat.log2 gindex) = .ok root := by
    unfold rebuildLcExecutionRoot at rebuilt
    simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at rebuilt
    rw [subtree, LightClientError.liftRoot_ok] at rebuilt
    exact rebuilt
  -- A shorter slice gives an error, so the slice has exactly the depth of the index.
  have length : (inner.drop (inner.length - Nat.log2 gindex)).length = Nat.log2 gindex := by
    by_cases short : (inner.drop (inner.length - Nat.log2 gindex)).length < Nat.log2 gindex
    · unfold computeMerkleBranchRoot at computed
      rw [ite_eq_left short] at computed
      cases computed
    · rw [List.length_drop] at short ⊢
      omega
  have valid : isValidMerkleBranch blockHash (inner.drop (inner.length - Nat.log2 gindex))
      (Nat.log2 gindex) (gindex % 2 ^ Nat.log2 gindex) root = true := by
    simp only [isValidMerkleBranch, length, computed, beq_self_eq_true, Bool.true_and]
  have verified := (isValidMerkleBranch_iff_verifyMerkleProof (Base.log2_pos named)
    (Nat.mod_lt _ (Nat.two_pow_pos _))).mp valid
  rwa [Base.two_pow_log2_add_mod (by omega)] at verified

omit [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] [NeZero preset.PTC_SIZE.toNat] in
/-- From Gloas, at a slot from Capella to Fulu, the header check splits at the rebuilt root.

Unless empty, a header is valid exactly when its branch front is zero and its back climbs from it.
-/
theorem isValidLightClientHeader_iff_getLcExecutionRoot {config : Config}
    -- The fork of the header is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {header : LightClientHeader preset fork}
    -- The slot of the header is before the Gloas fork epoch.
    (earlier : computeEpochAtSlot preset header.beacon.slot < config.GLOAS_FORK_EPOCH)
    -- The slot of the header is from the Capella fork epoch on.
    (started : config.CAPELLA_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot)
    -- The header is not the empty one, whose rebuilt root does not read the branch.
    --
    -- A slot from Capella rules the empty header out when Capella starts after genesis.
    (full : sameSszValue header (LightClientHeader.empty preset fork) = false) :
    -- The header is valid exactly when the two parts below hold.
    --
    -- Gloas light client sync protocol: §Modified `is_valid_light_client_header`.
    isValidLightClientHeader config header = .ok true ↔
      -- The nodes before the last `d` are zero, for the depth `d` of the index of the slot.
      (∀ node ∈ (header.executionBranch (Nat.le_trans (by decide) gloas)).toList.take
          ((header.executionBranch (Nat.le_trans (by decide) gloas)).toList.length -
            Nat.log2 (executionBlockHashGindexAtSlot (preset := preset) config
              header.beacon.slot)), node = ZERO_HASH) ∧
      -- The header rebuilds an execution root `root`.
      --
      -- Gloas light client sync protocol: §Modified `get_lc_execution_root`.
      ∃ root, getLcExecutionRoot config header = .ok root ∧
        -- The last four nodes climb from `root`, at node 25, to the body root.
        --
        -- Node 25 is 4 levels deep: Capella light client sync protocol, §Constants.
        isValidNormalizedMerkleBranch root
          ((header.executionBranch (Nat.le_trans (by decide) gloas)).toList.drop
            ((header.executionBranch (Nat.le_trans (by decide) gloas)).toList.length -
              Nat.log2 EXECUTION_PAYLOAD_GINDEX))
          EXECUTION_PAYLOAD_GINDEX header.beacon.bodyRoot = .ok true := by
  set branch := (header.executionBranch (Nat.le_trans (by decide) gloas)).toList
  set gindex := executionBlockHashGindexAtSlot (preset := preset) config header.beacon.slot
  have named : 2 ≤ gindex := two_le_executionBlockHashGindexAtSlot config _
  constructor
  · intro valid
    have climbs := isValidLightClientHeader_blockHashBranch gloas valid (.inr (.inr started))
    exact ⟨((isValidNormalizedMerkleBranch_iff named).mp climbs).1,
      getLcExecutionRoot_climbs gloas valid earlier started full⟩
  · rintro ⟨zeros, root, rebuilt, outer⟩
    have altair : Fork.altair ≤ fork := Nat.le_trans (by decide) gloas
    have notGloas : ¬ config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot :=
      UInt64.not_le.mpr earlier
    -- The check is the normalized branch of the block hash at the index of the slot.
    have spec : isValidLightClientHeader config header = .ok true ↔
        isValidNormalizedMerkleBranch (header.executionBlockHash gloas) branch gindex
          header.beacon.bodyRoot = .ok true := by
      unfold isValidLightClientHeader
      by_cases deneb : config.DENEB_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot <;>
        simp only [LightClientError.requireFork, altair, gloas, ↓reduceIte, ↓reduceDIte,
          notGloas, started, deneb, bind, Except.bind, LightClientError.liftRoot_ok, branch,
          gindex, executionBlockHashGindexAtSlot]
    -- The block hash climbs to the rebuilt root, by the slice in the payload header.
    rw [getLcExecutionRoot_rebuild gloas earlier (.inl started), full] at rebuilt
    set payloadFork : Fork :=
      if config.DENEB_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot then .dencun
      else .shapella
    have inner := rebuildLcExecutionRoot_verify rebuilt
    -- The index of the slot joins node 25 with the index of the block hash in that header.
    have joined : gindexConcat EXECUTION_PAYLOAD_GINDEX (payloadHeaderBlockHashGindex payloadFork) =
        .ok gindex := by
      by_cases deneb : config.DENEB_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot
      · simp only [payloadFork, gindex, executionBlockHashGindexAtSlot, deneb, notGloas,
          ↓reduceIte, payloadHeaderBlockHashGindex]
        exact gindexConcat_payloadHeaderBlockHash_deneb
      · simp only [payloadFork, gindex, executionBlockHashGindexAtSlot, deneb, notGloas,
          ↓reduceIte, payloadHeaderBlockHashGindex]
        exact gindexConcat_payloadHeaderBlockHash_capella
    -- The last four nodes climb from the rebuilt root to the body root.
    have four : (branch.drop (branch.length - Nat.log2 EXECUTION_PAYLOAD_GINDEX)).length =
        Nat.log2 EXECUTION_PAYLOAD_GINDEX := by
      rw [List.length_drop, executionBranch_length_of_gloas gloas header]
      decide
    have above := ((isValidNormalizedMerkleBranch_iff (by decide)).mp outer).2
    rw [four, Nat.sub_self, List.drop_zero] at above
    -- The slice and the last four nodes make the last nodes that the check reads.
    have cut : branch.drop (branch.length - Nat.log2 gindex) =
        (branch.take (branch.length - Nat.log2 EXECUTION_PAYLOAD_GINDEX)).drop
          ((branch.take (branch.length - Nat.log2 EXECUTION_PAYLOAD_GINDEX)).length -
            Nat.log2 (payloadHeaderBlockHashGindex payloadFork)) ++
          branch.drop (branch.length - Nat.log2 EXECUTION_PAYLOAD_GINDEX) := by
      have depth := gindexConcat_depth joined
      have length := executionBranch_length_of_gloas gloas header
      have payloadDepth : Nat.log2 EXECUTION_PAYLOAD_GINDEX = 4 := by decide
      have innerDepth : Nat.log2 (payloadHeaderBlockHashGindex payloadFork) ≤ 5 := by
        unfold payloadHeaderBlockHashGindex
        split <;> decide
      rw [List.length_take, Nat.min_eq_left (Nat.sub_le _ _), List.drop_take,
        show branch.length - Nat.log2 EXECUTION_PAYLOAD_GINDEX -
          Nat.log2 (payloadHeaderBlockHashGindex payloadFork) =
          branch.length - Nat.log2 gindex by omega]
      conv_lhs => rw [← List.take_append_drop
        (branch.length - Nat.log2 EXECUTION_PAYLOAD_GINDEX - (branch.length - Nat.log2 gindex))
        (branch.drop (branch.length - Nat.log2 gindex))]
      rw [List.drop_drop]
      congr 2
      omega
    rw [spec, isValidNormalizedMerkleBranch_iff named, cut, List.map_append]
    exact ⟨zeros, verifyMerkleProof_append joined inner above⟩

/-- From Gloas, a header of a Capella to Fulu block rebuilds its payload root, or a collision. -/
theorem getLcExecutionRoot_payloadHeaderRoot {config : Config}
    -- The fork of the header is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {header : LightClientHeader preset fork}
    -- The header is valid.
    (valid : isValidLightClientHeader config header = .ok true)
    -- The slot of the header is before the Gloas fork epoch.
    (earlier : computeEpochAtSlot preset header.beacon.slot < config.GLOAS_FORK_EPOCH)
    -- The slot of the header is from the Capella fork epoch on.
    (started : config.CAPELLA_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot)
    -- The header is not the empty one, whose rebuilt root ignores the body.
    (full :
      -- A slot from Capella rules the empty header out when Capella starts after genesis.
      sameSszValue header (LightClientHeader.empty preset fork) = false)
    {bodyFork : Fork}
    -- The fork of the body is Capella or later.
    (bodyCapella : .shapella ≤ bodyFork)
    -- The fork of the body is before Gloas.
    (bodyBefore : bodyFork < .glamsterdam)
    -- The body `body` is of that fork.
    (body : BeaconBlockBody preset bodyFork)
    -- Its root is the body root of the beacon header.
    (rooted : SszType.hashTreeRoot body = .ok header.beacon.bodyRoot)
    {payloadHeader : ExecutionPayloadHeader preset bodyFork}
    -- The payload of the body gives the payload header `payloadHeader`.
    (made : (body.executionPayload
      ⟨Nat.le_trans (by decide) bodyCapella, bodyBefore⟩).header = .ok payloadHeader) :
    -- The header has the execution root `leaf`.
    ∃ leaf payloadRoot, getLcExecutionRoot config header = .ok leaf ∧
      -- The payload header of the body has the root `payloadRoot`.
      SszType.hashTreeRoot payloadHeader = .ok payloadRoot ∧
      -- The rebuilt execution root is the root of that payload header.
      (leaf = payloadRoot ∨
        -- Or the full node builds a branch `honest` for the body at node 25.
        ∃ honest a b,
        computeMerkleProof body EXECUTION_PAYLOAD_GINDEX = .ok honest ∧
        -- The search over the climbs of the last four nodes of the two branches names `a` and `b`.
        findBranchCollision EXECUTION_PAYLOAD_GINDEX 0 ⟨leaf.toArray⟩ ⟨payloadRoot.toArray⟩
            (((header.executionBranch (Nat.le_trans (by decide) gloas)).toList.drop
              ((header.executionBranch (Nat.le_trans (by decide) gloas)).toList.length -
                Nat.log2 EXECUTION_PAYLOAD_GINDEX)).map fun node => ⟨node.toArray⟩)
            ((honest.drop (honest.length - Nat.log2 EXECUTION_PAYLOAD_GINDEX)).map
              fun node => ⟨node.toArray⟩) = some (a, b) ∧
        -- They are two different messages of 64 bytes with one SHA-256 digest.
        MessageCollision a b) := by
  -- The rebuilt root climbs from node 25 to the body root.
  --
  -- Capella light client sync protocol, §Constants.
  obtain ⟨leaf, rebuilt, climbs⟩ := getLcExecutionRoot_climbs gloas valid earlier started full
  -- Node 25 of the body is the root of its payload, which is the root of the payload header.
  obtain ⟨payloadRoot, payloadRooted⟩ := SszType.hashTreeRoot_total
    (ExecutionPayload.sized_of_lt bodyBefore
      (body.executionPayload ⟨Nat.le_trans (by decide) bodyCapella, bodyBefore⟩))
  have headerRooted : SszType.hashTreeRoot payloadHeader = .ok payloadRoot := by
    rw [ExecutionPayload.hashTreeRoot_header bodyBefore made, payloadRooted]
  have bound := isValidNormalizedMerkleBranch_value (by decide) climbs body rooted
    (BeaconBlockBody.nodeRoot_executionPayload bodyCapella bodyBefore body payloadRooted)
  -- The four nodes above the payload are already the last four of the branch.
  have payloadDepth : Nat.log2 EXECUTION_PAYLOAD_GINDEX = 4 := by decide +kernel
  have four : ∀ nodes : List Bytes32, 4 ≤ nodes.length →
      (nodes.drop (nodes.length - 4)).drop ((nodes.drop (nodes.length - 4)).length - 4) =
        nodes.drop (nodes.length - 4) := by
    intro nodes long
    simp only [List.length_drop]
    rw [show nodes.length - (nodes.length - 4) - 4 = 0 by omega, List.drop_zero]
  rw [payloadDepth] at bound ⊢
  have long : 4 ≤ (header.executionBranch (Nat.le_trans (by decide) gloas)).toList.length := by
    rw [executionBranch_length_of_gloas gloas header]
    decide
  rw [four _ long] at bound
  exact ⟨leaf, payloadRoot, rebuilt, headerRooted, bound⟩

/-- With Capella after genesis, a Gloas header rebuilds its payload root, or SHA-256 collides. -/
theorem getLcExecutionRoot_payloadHeaderRoot_of_capella_ne_zero {config : Config}
    -- The fork of the header is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {header : LightClientHeader preset fork}
    -- The header is valid.
    (valid : isValidLightClientHeader config header = .ok true)
    -- The slot of the header is before the Gloas fork epoch.
    (earlier : computeEpochAtSlot preset header.beacon.slot < config.GLOAS_FORK_EPOCH)
    -- The slot of the header is from the Capella fork epoch on.
    (started : config.CAPELLA_FORK_EPOCH ≤ computeEpochAtSlot preset header.beacon.slot)
    -- Capella starts after genesis, as on mainnet.
    (later : config.CAPELLA_FORK_EPOCH ≠ 0)
    {bodyFork : Fork}
    -- The fork of the body is Capella or later.
    (bodyCapella : .shapella ≤ bodyFork)
    -- The fork of the body is before Gloas.
    (bodyBefore : bodyFork < .glamsterdam)
    -- The body `body` is of that fork.
    (body : BeaconBlockBody preset bodyFork)
    -- Its root is the body root of the beacon header.
    (rooted : SszType.hashTreeRoot body = .ok header.beacon.bodyRoot)
    {payloadHeader : ExecutionPayloadHeader preset bodyFork}
    -- The payload of the body gives the payload header `payloadHeader`.
    (made : (body.executionPayload
      ⟨Nat.le_trans (by decide) bodyCapella, bodyBefore⟩).header = .ok payloadHeader) :
    -- The header has the execution root `leaf`.
    ∃ leaf payloadRoot, getLcExecutionRoot config header = .ok leaf ∧
      -- The payload header of the body has the root `payloadRoot`.
      SszType.hashTreeRoot payloadHeader = .ok payloadRoot ∧
      -- The rebuilt execution root is the root of that payload header.
      (leaf = payloadRoot ∨
        -- Or the full node builds a branch `honest` for the body at node 25.
        ∃ honest a b,
        computeMerkleProof body EXECUTION_PAYLOAD_GINDEX = .ok honest ∧
        -- The search over the climbs of the last four nodes of the two branches names `a` and `b`.
        findBranchCollision EXECUTION_PAYLOAD_GINDEX 0 ⟨leaf.toArray⟩ ⟨payloadRoot.toArray⟩
            (((header.executionBranch (Nat.le_trans (by decide) gloas)).toList.drop
              ((header.executionBranch (Nat.le_trans (by decide) gloas)).toList.length -
                Nat.log2 EXECUTION_PAYLOAD_GINDEX)).map fun node => ⟨node.toArray⟩)
            ((honest.drop (honest.length - Nat.log2 EXECUTION_PAYLOAD_GINDEX)).map
              fun node => ⟨node.toArray⟩) = some (a, b) ∧
        -- They are two different messages of 64 bytes with one SHA-256 digest.
        MessageCollision a b) :=
  getLcExecutionRoot_payloadHeaderRoot gloas valid earlier started
    (LightClientHeader.sameSszValue_empty_eq_false_of_capella_ne_zero later started) bodyCapella
    bodyBefore body rooted made

/-! ## The headers that the client checks -/

omit [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] [NeZero preset.PTC_SIZE.toNat] in
/-- The header of a bootstrap that starts a store is valid. -/
theorem initializeLightClientStore_header_valid {config : Config} {trustedBlockRoot : Root}
    {bootstrap : LightClientBootstrap preset fork} {store : LightClientStore preset fork}
    (computed : initializeLightClientStore config trustedBlockRoot bootstrap = .ok store) :
    isValidLightClientHeader config bootstrap.header = .ok true := by
  unfold initializeLightClientStore at computed
  obtain ⟨_, -, rest⟩ := Base.bind_ok_iff.mp computed
  obtain ⟨verdict, valid, rest⟩ := Base.bind_ok_iff.mp rest
  obtain ⟨_, checked, -⟩ := Base.bind_ok_iff.mp rest
  obtain rfl := Base.ensure_ok_iff.mp checked
  exact valid

omit [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] [NeZero preset.PTC_SIZE.toNat] in
/-- The attested header of an accepted update is valid. -/
theorem validateLightClientUpdate_attestedHeader_valid {config : Config}
    {checks : SignatureChecks} {store : LightClientStore preset fork}
    {update : LightClientUpdate preset fork} {currentSlot : Slot} {genesisValidatorsRoot : Root}
    (accepted : validateLightClientUpdate config checks store update currentSlot
      genesisValidatorsRoot = .ok ()) :
    isValidLightClientHeader config update.attestedHeader = .ok true :=
  (validateLightClientUpdate_eq_ok_iff.mp accepted).2.2.1

omit [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] [NeZero preset.PTC_SIZE.toNat] in
/-- The finalized header of an accepted update that proves finality is valid, unless empty. -/
theorem validateLightClientUpdate_finalizedHeader_valid {config : Config}
    {checks : SignatureChecks} {store : LightClientStore preset fork}
    {update : LightClientUpdate preset fork} {currentSlot : Slot} {genesisValidatorsRoot : Root}
    -- The store accepts the update at the current slot.
    (accepted : validateLightClientUpdate config checks store update currentSlot
      genesisValidatorsRoot = .ok ())
    -- The update proves finality.
    (finality : update.isFinalityUpdate = true)
    -- Its finalized header is not the empty one.
    (notEmpty : sameSszValue update.finalizedHeader (LightClientHeader.empty preset fork) = false) :
    -- That header is valid.
    isValidLightClientHeader config update.finalizedHeader = .ok true := by
  have checked := (validateLightClientUpdate_proves accepted).2.1
  unfold validateFinality at checked
  simp only [finality, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at checked
  split at checked
  · simp_all
  obtain ⟨verdict, valid, rest⟩ := Base.bind_ok_iff.mp checked
  obtain ⟨_, required, -⟩ := Base.bind_ok_iff.mp rest
  obtain rfl := Base.ensure_ok_iff.mp required
  exact valid

end EthLib.Consensus
