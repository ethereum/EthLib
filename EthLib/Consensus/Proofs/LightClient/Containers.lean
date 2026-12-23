module

public import EthLib.Consensus.LightClient.Containers
public import EthLib.Consensus.Proofs.Containers.Block
public import EthLib.Consensus.Proofs.Containers.State
public import EthLib.Serialization.Proofs.Ssz.Codec.PathValues
public import EthLib.Serialization.Proofs.Ssz.Typed.Since

/-!
# Proofs: the light client containers

Each container decodes back from its bytes.

Each light client index is the one that its type gives.

The block hash index of a body joins the payload index to that of a payload header.

The node at each index is the root of its field.

So the length of each branch is the depth of the node that it proves.

Instance search finds the state type a lawful projection in the mainnet and the minimal presets.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz Cryptography.Xmss

variable {preset : Preset} {fork : Fork}

/-- The field names of a light client header are distinct at every fork. -/
theorem LightClientHeader.names_nodup : (LightClientHeader.names fork).Nodup := by
  have all : (["beacon", "execution", "execution_block_hash", "execution_branch"] :
      List String).Nodup := by decide
  exact all.sublist ((((List.Sublist.refl ["beacon"]).append (duringNames_sublist _)).append
    (sinceNames_sublist _)).append (sinceNames_sublist _))

/-- From Altair to the forks before Gloas, the state type gives the three light client indices.

This holds at every preset.

The finalized root is the second field of the checkpoint at ordinal 20.

The current and next committees occupy ordinals 22 and 23 of the state.

The Altair beacon chain specification places these fields, §BeaconState. -/
theorem lightClientGindices_eq_of_lt (altair : .altair ≤ fork) (beforeGloas : fork < .glamsterdam) :
    getGeneralizedIndex (SszType.desc (BeaconState preset fork))
        [.field "finalized_checkpoint", .field "root"] = .ok (finalizedRootGindex fork) ∧
      getGeneralizedIndex (SszType.desc (BeaconState preset fork))
        [.field "current_sync_committee"] = .ok (currentSyncCommitteeGindex fork) ∧
      getGeneralizedIndex (SszType.desc (BeaconState preset fork))
        [.field "next_sync_committee"] = .ok (nextSyncCommitteeGindex fork) := by
  cases fork
  all_goals try first
    | exact absurd altair (by decide)
    | exact absurd beforeGloas (by decide)
  -- Field widths affect child trees but not the container's arity or field positions.
  all_goals
    unfold SszType.desc
    simp +decide [BeaconState.instSszType, SszType.forkContainer, SszType.container,
      getGeneralizedIndex, Desc.resolveStep, Desc.resolveChild, Desc.chunkPosition,
      Desc.elementType, fieldType, fieldOrdinal, Desc.chunkCount, SszType.desc, SszFields.descs,
      BeaconState.names, untilNames, sinceNames, duringNames, List.idxOf?_cons, Bind.bind,
      Except.bind, Pure.pure, Except.pure, nextPow2, finalizedRootGindex,
      currentSyncCommitteeGindex, nextSyncCommitteeGindex]
    simp [gindexConcat, gindexDepth, depthFor, Nat.ceilDiv, Bind.bind, Except.bind, Pure.pure,
      Except.pure]

/-- From Gloas to Heze, the state type gives the three light client indices, at every preset.

The state is a progressive container, so a field sits at its place in the layout.

From Heze the three eth1 fields before them are gone, so the ordinals drop by three.

The places, and so the indices, stay those of Gloas. -/
theorem lightClientGindices_eq_of_glamsterdam_le (gloas : .glamsterdam ≤ fork)
    (early : fork < .pq) :
    getGeneralizedIndex (SszType.desc (BeaconState preset fork))
        [.field "finalized_checkpoint", .field "root"] = .ok (finalizedRootGindex fork) ∧
      getGeneralizedIndex (SszType.desc (BeaconState preset fork))
        [.field "current_sync_committee"] = .ok (currentSyncCommitteeGindex fork) ∧
      getGeneralizedIndex (SszType.desc (BeaconState preset fork))
        [.field "next_sync_committee"] = .ok (nextSyncCommitteeGindex fork) := by
  cases fork
  all_goals try exact absurd gloas (by decide)
  all_goals try exact absurd early (by decide)
  all_goals
    unfold SszType.desc
    simp +decide [BeaconState.instSszType, SszType.forkContainer, SszType.progressiveContainer,
      getGeneralizedIndex, Desc.resolveStep, Desc.resolveChild, Desc.chunkPosition,
      Desc.elementType, fieldType, fieldOrdinal, Desc.chunkCount, SszType.desc, SszFields.descs,
      BeaconState.names, untilNames, sinceNames, duringNames, List.idxOf?_cons,
      BeaconState.activeFields, layoutPosition, activePosition, progressiveChunkGindex,
      Bind.bind, Except.bind, Pure.pure, Except.pure, nextPow2, finalizedRootGindex,
      currentSyncCommitteeGindex, nextSyncCommitteeGindex]
    simp [gindexConcat, gindexDepth, depthFor, Nat.ceilDiv, Bind.bind, Except.bind, Pure.pure,
      Except.pure]

/-- The finalized root and the sync committees sit at the indices that the state type gives.

This holds at every fork from Altair to Heze and at every preset.

The root is the second field of the finalized checkpoint. -/
theorem lightClientGindices_eq (altair : .altair ≤ fork ∧ fork < .pq) :
    stateGindex preset fork "finalized_checkpoint" [.field "root"]
        = .ok (finalizedRootGindex fork) ∧
      stateGindex preset fork "current_sync_committee" [] =
        .ok (currentSyncCommitteeGindex fork) ∧
      stateGindex preset fork "next_sync_committee" [] = .ok (nextSyncCommitteeGindex fork) := by
  -- At each fork the names of the fields are those that the two forms above read.
  unfold stateGindex SszType.getGeneralizedIndex
  cases fork
  all_goals try exact absurd altair.1 (by decide)
  all_goals try exact absurd altair.2 (by decide)
  all_goals first
    | exact lightClientGindices_eq_of_lt (by decide) (by decide)
    | exact lightClientGindices_eq_of_glamsterdam_le (by decide) (by decide)

/-- From Altair to Heze, the next committee node is the root of the state's next committee.

The next committee branch of an update opens this node against the attested state root.

It holds for every state whose type is a lawful projection, with a nonempty committee.

From Gloas the state must be sized. -/
theorem BeaconState.nodeRoot_nextSyncCommittee
    [LawfulSszProjection (BeaconState preset fork)] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
    (altair : .altair ≤ fork ∧ fork < .pq) (state : BeaconState preset fork)
    (sized : .glamsterdam ≤ fork → SszType.Sized state) {root : Bytes32}
    (rooted : SszType.hashTreeRoot (state.nextSyncCommittee altair) = .ok root) :
    nodeRoot (SszType.desc (BeaconState preset fork)) (SszType.toValue state)
      (nextSyncCommitteeGindex fork) = .ok ⟨root.toArray⟩ := by
  -- The field sits at the ordinal of its name, in a container or a progressive container.
  have selected : PathSelects (SszType.desc (BeaconState preset fork)) (SszType.toValue state)
      [.field "next_sync_committee"] ⟨root.toArray⟩ := by
    have inner := PathSelects.root
      ((SszType.hashTreeRoot_ok_iff (α := Rooted (SyncCommittee preset))).mp rooted)
    -- Before Gloas the preset bounds every count of the state.
    have whole : SszType.Sized state :=
      if before : fork < .glamsterdam then BeaconState.sized_of_lt before state
      else sized (Nat.le_of_not_lt before)
    cases fork
    all_goals try exact absurd altair.1 (by decide)
    all_goals try exact absurd altair.2 (by decide)
    -- The kind of the container is read off its shape first, so no legality check is evaluated.
    all_goals first
      | show PathSelects (.container _ _) _ _ _
        exact PathSelects.containerField (LawfulSszProjection.wellFormed (α := type_of% state))
          (LawfulSszProjection.fits state) whole rfl rfl rfl inner
      | show PathSelects (.progressiveContainer _ _ _) _ _ _
        exact PathSelects.progressiveField (LawfulSszProjection.wellFormed (α := type_of% state))
          (LawfulSszProjection.fits state) whole rfl rfl rfl inner
  exact selected.nodeRoot_eq (lightClientGindices_eq altair).2.2

/-- From Altair to Heze, the current committee node is the root of the current committee.

The branch of a bootstrap opens this node against the state root of its beacon header.

It holds for every state whose type is a lawful projection, with a nonempty committee.

From Gloas the state must be sized. -/
theorem BeaconState.nodeRoot_currentSyncCommittee
    [LawfulSszProjection (BeaconState preset fork)] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
    (altair : .altair ≤ fork ∧ fork < .pq) (state : BeaconState preset fork)
    (sized : .glamsterdam ≤ fork → SszType.Sized state) {root : Bytes32}
    (rooted : SszType.hashTreeRoot (state.currentSyncCommittee altair) = .ok root) :
    nodeRoot (SszType.desc (BeaconState preset fork)) (SszType.toValue state)
      (currentSyncCommitteeGindex fork) = .ok ⟨root.toArray⟩ := by
  -- The field sits at the ordinal of its name, in a container or a progressive container.
  have selected : PathSelects (SszType.desc (BeaconState preset fork)) (SszType.toValue state)
      [.field "current_sync_committee"] ⟨root.toArray⟩ := by
    have inner := PathSelects.root
      ((SszType.hashTreeRoot_ok_iff (α := Rooted (SyncCommittee preset))).mp rooted)
    -- Before Gloas the preset bounds every count of the state.
    have whole : SszType.Sized state :=
      if before : fork < .glamsterdam then BeaconState.sized_of_lt before state
      else sized (Nat.le_of_not_lt before)
    cases fork
    all_goals try exact absurd altair.1 (by decide)
    all_goals try exact absurd altair.2 (by decide)
    -- The kind of the container is read off its shape first, so no legality check is evaluated.
    all_goals first
      | show PathSelects (.container _ _) _ _ _
        exact PathSelects.containerField (LawfulSszProjection.wellFormed (α := type_of% state))
          (LawfulSszProjection.fits state) whole rfl rfl rfl inner
      | show PathSelects (.progressiveContainer _ _ _) _ _ _
        exact PathSelects.progressiveField (LawfulSszProjection.wellFormed (α := type_of% state))
          (LawfulSszProjection.fits state) whole rfl rfl rfl inner
  exact selected.nodeRoot_eq (lightClientGindices_eq altair).2.1

/-- From Altair to Heze, the finality node is the finalized root of the state.

The finality branch of an update opens this node against the attested state root.

It holds for every state whose type is a lawful projection, sized from Gloas. -/
theorem BeaconState.nodeRoot_finalizedCheckpoint_root
    [LawfulSszProjection (BeaconState preset fork)]
    (altair : .altair ≤ fork ∧ fork < .pq) (state : BeaconState preset fork)
    (sized : .glamsterdam ≤ fork → SszType.Sized state) :
    nodeRoot (SszType.desc (BeaconState preset fork)) (SszType.toValue state)
      (finalizedRootGindex fork) = .ok ⟨state.finalizedCheckpoint.root.toArray⟩ := by
  -- Finality descends through the checkpoint field, then its root at ordinal 1.
  have checkpoint : PathSelects (SszType.desc Checkpoint)
      (SszType.toValue state.finalizedCheckpoint) [.field "root"]
      ⟨state.finalizedCheckpoint.root.toArray⟩ :=
    PathSelects.containerField (LawfulSszType.wellFormed (α := Checkpoint))
      (LawfulSszType.fits state.finalizedCheckpoint)
      (SszType.AlwaysSized.sized state.finalizedCheckpoint) (ordinal := 1)
      (child := SszType.desc Root) (inner := SszType.toValue state.finalizedCheckpoint.root)
      rfl rfl rfl (.root (hashTreeRoot_chunk (by simp [bytesPerChunk])))
  have selected : PathSelects (SszType.desc (BeaconState preset fork)) (SszType.toValue state)
      [.field "finalized_checkpoint", .field "root"]
      ⟨state.finalizedCheckpoint.root.toArray⟩ := by
    -- Before Gloas the preset bounds every count of the state.
    have whole : SszType.Sized state :=
      if before : fork < .glamsterdam then BeaconState.sized_of_lt before state
      else sized (Nat.le_of_not_lt before)
    cases fork
    all_goals try exact absurd altair.1 (by decide)
    all_goals try exact absurd altair.2 (by decide)
    -- The kind of the container is read off its shape first, so no legality check is evaluated.
    all_goals first
      | show PathSelects (.container _ _) _ _ _
        exact PathSelects.containerField (LawfulSszProjection.wellFormed (α := type_of% state))
          (LawfulSszProjection.fits state) whole rfl rfl rfl checkpoint
      | show PathSelects (.progressiveContainer _ _ _) _ _ _
        exact PathSelects.progressiveField (LawfulSszProjection.wellFormed (α := type_of% state))
          (LawfulSszProjection.fits state) whole rfl rfl rfl checkpoint
  exact selected.nodeRoot_eq (lightClientGindices_eq altair).1

/-- From the Merge to the forks before Gloas, the execution payload is field 9 of a body.

The Bellatrix beacon chain specification places it, §BeaconBlockBody. -/
theorem BeaconBlockBody.idxOf?_executionPayload (merged : .paris ≤ fork)
    (beforeGloas : fork < .glamsterdam) :
    (BeaconBlockBody.names fork).idxOf? "execution_payload" = some 9 := by
  cases fork <;>
    first | exact absurd merged (by decide) | exact absurd beforeGloas (by decide) | decide

/-- The block hash is field 12 of an execution payload header.

The Bellatrix beacon chain specification places it, §ExecutionPayloadHeader; later forks keep it.
-/
theorem ExecutionPayloadHeader.idxOf?_blockHash :
    (ExecutionPayloadHeader.names fork).idxOf? "block_hash" = some 12 := by
  cases fork <;> decide

/-- The block hash is field 12 of an execution payload.

The Bellatrix beacon chain specification places it, §ExecutionPayload; later forks keep it. -/
theorem ExecutionPayload.idxOf?_blockHash :
    (ExecutionPayload.names fork).idxOf? "block_hash" = some 12 := by
  cases fork <;> decide

/-- From the Merge to the forks before Gloas, a body has 10 to 13 fields, so 16 leaves.

The execution payload is field 9.

The Bellatrix to Electra beacon chain specifications give these fields, §BeaconBlockBody. -/
theorem BeaconBlockBody.desc_executionPayload (merged : .paris ≤ fork)
    (beforeGloas : fork < .glamsterdam) :
    ∃ fields, SszType.desc (BeaconBlockBody preset fork) =
        .container (BeaconBlockBody.names fork) fields ∧ nextPow2 fields.length = 16 ∧
      fields[9]? = some (SszType.desc (ExecutionPayload preset fork)) := by
  have counted : ∃ fields, SszType.desc (BeaconBlockBody preset fork) =
        .container (BeaconBlockBody.names fork) fields ∧
      (fields.length = 10 ∨ fields.length = 11 ∨ fields.length = 12 ∨ fields.length = 13) ∧
      fields[9]? = some (SszType.desc (ExecutionPayload preset fork)) := by
    cases fork <;> first
      | exact absurd merged (by decide)
      | exact absurd beforeGloas (by decide)
      | exact ⟨_, rfl, by
          first
            | exact .inl rfl
            | exact .inr (.inl rfl)
            | exact .inr (.inr (.inl rfl))
            | exact .inr (.inr (.inr rfl)),
          rfl⟩
  obtain ⟨fields, desc, count, chosen⟩ := counted
  refine ⟨fields, desc, ?_, chosen⟩
  rcases count with count | count | count | count <;> rw [count] <;>
    simp [nextPow2, depthFor, Nat.ceilDiv]

/-- From the Merge to the forks before Gloas, the block hash is field 12 of an execution payload.

The payload has 14 or 15 fields until Deneb, so 16 leaves, and 17 from Deneb, so 32 leaves.

The Bellatrix, Capella and Deneb beacon chain specifications give them, §ExecutionPayload. -/
theorem ExecutionPayload.desc_blockHash (merged : .paris ≤ fork)
    (beforeGloas : fork < .glamsterdam) :
    ∃ names fields, SszType.desc (ExecutionPayload preset fork) = .container names fields ∧
      names.idxOf? "block_hash" = some 12 ∧
      nextPow2 fields.length = (if .dencun ≤ fork then 32 else 16) ∧
      fields[12]? = some (SszType.desc Hash32) := by
  have counted : ∃ fields, SszType.desc (ExecutionPayload preset fork) =
        .container (ExecutionPayload.names fork) fields ∧
      fields.length = (if .dencun ≤ fork then 17 else if .shapella ≤ fork then 15 else 14) ∧
      fields[12]? = some (SszType.desc Hash32) := by
    cases fork <;> first
      | exact absurd merged (by decide)
      | exact absurd beforeGloas (by decide)
      | exact ⟨_, rfl, rfl, rfl⟩
  obtain ⟨fields, desc, count, chosen⟩ := counted
  refine ⟨_, fields, desc, ExecutionPayload.idxOf?_blockHash, ?_, chosen⟩
  rw [count]
  split <;> try split
  all_goals simp [nextPow2, depthFor, Nat.ceilDiv]

/-- From the Merge to the forks before Gloas, field 9 of a body is node 25 of its tree.

The Capella light client sync protocol sets node 25, §Constants.

This holds at every preset. -/
theorem executionPayloadGindex_eq_of_lt (merged : .paris ≤ fork)
    (beforeGloas : fork < .glamsterdam) :
    getGeneralizedIndex (SszType.desc (BeaconBlockBody preset fork)) [.field "execution_payload"] =
      .ok EXECUTION_PAYLOAD_GINDEX := by
  obtain ⟨fields, desc, filled, chosen⟩ :=
    BeaconBlockBody.desc_executionPayload (preset := preset) merged beforeGloas
  rw [desc]
  exact getGeneralizedIndex_step (filled ▸ resolveStep_container _ _ _ _ _
      (BeaconBlockBody.idxOf?_executionPayload merged beforeGloas) chosen)
    (getGeneralizedIndex_nil _) (gindexConcat_root_right (by decide))

/-- From the Merge to the forks before Gloas, the block hash of the payload of a body is node 412.

From Deneb the payload has 32 leaves, so the node is 812.

The Gloas light client sync protocol sets 412 and 812, §New constants.

This holds at every preset. -/
theorem executionBlockHashGindex_eq_of_lt (merged : .paris ≤ fork)
    (beforeGloas : fork < .glamsterdam) :
    getGeneralizedIndex (SszType.desc (BeaconBlockBody preset fork))
      [.field "execution_payload", .field "block_hash"] =
      .ok (if .dencun ≤ fork then EXECUTION_BLOCK_HASH_GINDEX_DENEB
        else EXECUTION_BLOCK_HASH_GINDEX) := by
  obtain ⟨fields, desc, filled, chosen⟩ :=
    BeaconBlockBody.desc_executionPayload (preset := preset) merged beforeGloas
  obtain ⟨names, payloadFields, payloadDesc, hashNamed, payloadFilled, hashChosen⟩ :=
    ExecutionPayload.desc_blockHash (preset := preset) merged beforeGloas
  have named := BeaconBlockBody.idxOf?_executionPayload merged beforeGloas
  rw [desc]
  rw [payloadDesc] at chosen
  -- The payload has 16 leaves until Deneb and 32 from Deneb, and the hash is leaf 12.
  by_cases deneb : Fork.dencun ≤ fork <;> simp only [deneb, ↓reduceIte] at payloadFilled ⊢
  · exact getGeneralizedIndex_step (filled ▸ resolveStep_container _ _ _ _ _ named chosen)
      (getGeneralizedIndex_step
        (payloadFilled ▸ resolveStep_container _ _ _ _ _ hashNamed hashChosen)
        (getGeneralizedIndex_nil _) (gindexConcat_root_right (by decide)))
      (by rw [gindexConcat_eq (by decide) (by decide)]; exact congrArg Except.ok (by decide))
  · exact getGeneralizedIndex_step (filled ▸ resolveStep_container _ _ _ _ _ named chosen)
      (getGeneralizedIndex_step
        (payloadFilled ▸ resolveStep_container _ _ _ _ _ hashNamed hashChosen)
        (getGeneralizedIndex_nil _) (gindexConcat_root_right (by decide)))
      (by rw [gindexConcat_eq (by decide) (by decide)]; exact congrArg Except.ok (by decide))

/-- From Capella to the forks before Gloas, the value of a body holds its payload at field 9.

The Bellatrix beacon chain specification places it, §BeaconBlockBody. -/
theorem BeaconBlockBody.values_executionPayload (capella : .shapella ≤ fork)
    (beforeGloas : fork < .glamsterdam) (body : BeaconBlockBody preset fork) :
    ∃ values, SszType.toValue body = .seq values ∧ values[9]? =
      some (SszType.toValue
        (body.executionPayload ⟨Nat.le_trans (by decide) capella, beforeGloas⟩)) := by
  cases fork <;> first
    | exact absurd capella (by decide)
    | exact absurd beforeGloas (by decide)
    | exact ⟨_, rfl, rfl⟩

/-- From Gloas, the signed bid of a body follows the fields of the body before it.

It is field 10, and field 8 from Heze, where the deposits and the eth1 data are gone.

From PQ it is field 5.

There the voluntary exits, the sync aggregate and the changes of credentials are gone too.

The Gloas beacon chain specification places it at field 10, §BeaconBlockBody. -/
theorem BeaconBlockBody.idxOf?_signedBid (gloas : .glamsterdam ≤ fork) :
    (BeaconBlockBody.names fork).idxOf? "signed_execution_payload_bid" =
      some (if .pq ≤ fork then 5 else if .hegota ≤ fork then 8 else 10) := by
  cases fork <;> first | exact absurd gloas (by decide) | decide

/-- From Gloas, the signed bid of a body is node 357 of its tree.

The tree of fields is node 2, and its third subtree, of 16 leaves, is node 22.

Field 10 is leaf 5 of that subtree, so it is node `22 * 16 + 5`.

[EIP-7916] gives the subtrees of 1, 4 and 16 leaves, and [EIP-7495] the mix-in beside node 2.

This holds at every preset.

[EIP-7916]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7916.md#progressive-merkle-tree
[EIP-7495]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7495.md#merkleization -/
theorem BeaconBlockBody.resolveStep_signedBid (gloas : .glamsterdam ≤ fork) :
    (SszType.desc (BeaconBlockBody preset fork)).resolveStep
      (.field "signed_execution_payload_bid") =
      .ok (357, some (SszType.desc (SignedExecutionPayloadBid preset fork))) := by
  have shaped : ∃ active names fields position,
      SszType.desc (BeaconBlockBody preset fork) = .progressiveContainer active names fields ∧
      names.idxOf? "signed_execution_payload_bid" =
        some (if .pq ≤ fork then 5 else if .hegota ≤ fork then 8 else 10) ∧
      fields[if .pq ≤ fork then 5 else if .hegota ≤ fork then 8 else 10]? =
        some (SszType.desc (SignedExecutionPayloadBid preset fork)) ∧
      layoutPosition active (if .pq ≤ fork then 5 else if .hegota ≤ fork then 8 else 10) =
        .ok position ∧
      progressiveChunkGindex position = 357 := by
    cases fork
    all_goals try exact absurd gloas (by decide)
    all_goals exact ⟨_, _, _, _, rfl, by decide, rfl, rfl, by
      simp +decide [progressiveChunkGindex]⟩
  obtain ⟨active, names, fields, position, desc, named, chosen, placed, gindex⟩ := shaped
  rw [desc, ← gindex]
  exact resolveStep_progressiveContainer active names fields _ _ position _ named chosen placed

/-- The parent block hash is the first field of a bid, node 4 of its tree.

The Gloas beacon chain specification places it, §ExecutionPayloadBid.

Below node 2, where the fields sit, [EIP-7916] puts the first leaf at node 4.

[EIP-7916]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7916.md#progressive-merkle-tree -/
theorem ExecutionPayloadBid.resolveStep_parentBlockHash :
    (SszType.desc (ExecutionPayloadBid preset fork)).resolveStep (.field "parent_block_hash") =
      .ok (4, some (SszType.desc Hash32)) := by
  have shaped : ∃ active names fields position,
      SszType.desc (ExecutionPayloadBid preset fork) = .progressiveContainer active names fields ∧
      names.idxOf? "parent_block_hash" = some 0 ∧ fields[0]? = some (SszType.desc Hash32) ∧
      layoutPosition active 0 = .ok position ∧ progressiveChunkGindex position = 4 := by
    cases fork
    all_goals exact ⟨_, _, _, _, rfl, by decide, rfl, rfl, by
      simp +decide [progressiveChunkGindex]⟩
  obtain ⟨active, names, fields, position, desc, named, chosen, placed, gindex⟩ := shaped
  rw [desc, ← gindex]
  exact resolveStep_progressiveContainer active names fields _ _ position _ named chosen placed

/-- From Gloas, the parent block hash of the bid of a body is node 2856 of the body.

The Gloas light client sync protocol sets 2856, §New constants.

The path goes through the bid, its message, then its first field.

This holds at every preset. -/
theorem executionBlockHashGindexGloas_eq_of_le (gloas : .glamsterdam ≤ fork) :
    getGeneralizedIndex (SszType.desc (BeaconBlockBody preset fork))
      [.field "signed_execution_payload_bid", .field "message", .field "parent_block_hash"] =
      .ok EXECUTION_BLOCK_HASH_GINDEX_GLOAS := by
  have signed : (SszType.desc (SignedExecutionPayloadBid preset fork)).resolveStep
      (.field "message") =
      .ok (2, some (SszType.desc (ExecutionPayloadBid preset fork))) := by
    -- The signature is BLS before PQ and leanXMSS from PQ: two fields either way.
    have desc : SszType.desc (SignedExecutionPayloadBid preset fork) =
        .container ["message", "signature"]
          (SszFields.descs (ExecutionPayloadBid preset fork ×
            Until .pq fork Cryptography.Bls.BLSSignature × Since .pq fork XMSSSignature)) := rfl
    have first : (SszFields.descs (ExecutionPayloadBid preset fork ×
        Until .pq fork Cryptography.Bls.BLSSignature × Since .pq fork XMSSSignature))[0]? =
        some (SszType.desc (ExecutionPayloadBid preset fork)) := by
      by_cases before : fork < .pq
      · have absent : ¬Fork.pq ≤ fork := Nat.not_le.mpr before
        simp [SszFields.descs, before, absent]
      · have present : Fork.pq ≤ fork := Nat.le_of_not_lt before
        simp [SszFields.descs, before, present]
    rw [desc]
    have stepped := resolveStep_container ["message", "signature"] _ "message" 0 _ rfl first
    rw [SszFields.descs_signed_length] at stepped
    simpa [nextPow2, depthFor, Nat.ceilDiv] using stepped
  exact getGeneralizedIndex_step (BeaconBlockBody.resolveStep_signedBid gloas)
    (getGeneralizedIndex_step signed
      (getGeneralizedIndex_step ExecutionPayloadBid.resolveStep_parentBlockHash
        (getGeneralizedIndex_nil _) (gindexConcat_root_right (by decide)))
      (by rw [gindexConcat_eq (by decide) (by decide)]))
    (by rw [gindexConcat_eq (by decide) (by decide)]; exact congrArg Except.ok (by decide))

variable [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]

instance : NeZero (Nat.log2 (executionBranchGindex fork)) :=
  ⟨by unfold executionBranchGindex; split <;> decide⟩

-- Each light client container has distinct field names at every fork.
--
-- Each converts to and from its fields, so its bytes decode back to it.
instance : LawfulSszType (LightClientHeader preset fork) :=
  .container
    ⟨by
      by_cases gloas : Fork.glamsterdam ≤ fork
      · have late : ¬fork < Fork.glamsterdam := Nat.not_lt_of_le gloas
        have capella : Fork.shapella ≤ fork := Nat.le_trans (by decide) gloas
        simp [LightClientHeader.names, sinceNames, duringNames, SszFields.descs, capella, gloas,
          late]
      · have early : fork < Fork.glamsterdam := Nat.lt_of_not_le gloas
        by_cases capella : Fork.shapella ≤ fork <;>
          simp [LightClientHeader.names, sinceNames, duringNames, SszFields.descs, capella,
            gloas, early],
     by simp [LightClientHeader.names],
     LightClientHeader.names_nodup⟩
    (fun _ => rfl) (fun _ => rfl)

instance : NeZero (Nat.log2 (currentSyncCommitteeGindex fork)) :=
  ⟨by unfold currentSyncCommitteeGindex; split <;> (try split) <;> decide⟩

instance : NeZero (Nat.log2 (nextSyncCommitteeGindex fork)) :=
  ⟨by unfold nextSyncCommitteeGindex; split <;> (try split) <;> decide⟩

instance : NeZero (Nat.log2 (finalizedRootGindex fork)) :=
  ⟨by unfold finalizedRootGindex; split <;> (try split) <;> decide⟩

instance : LawfulSszType (LightClientBootstrap preset fork) :=
  .container ⟨rfl, by simp, by decide⟩ (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType (LightClientUpdate preset fork) :=
  .container ⟨rfl, by simp, by decide⟩ (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType (LightClientFinalityUpdate preset fork) :=
  .container ⟨rfl, by simp, by decide⟩ (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType (LightClientOptimisticUpdate preset fork) :=
  .container ⟨rfl, by simp, by decide⟩ (fun _ => rfl) (fun _ => rfl)

/-- The execution payload sits at the generalized index that the type of the body gives.

This holds from Capella to the forks before Gloas, at every preset. -/
theorem executionPayloadGindex_eq {preset : Preset} {fork : Fork} (capella : .shapella ≤ fork)
    (beforeGloas : fork < .glamsterdam) :
    (SszType.getGeneralizedIndex (BeaconBlockBody preset fork)
        [.field "execution_payload"]).toOption =
      some EXECUTION_PAYLOAD_GINDEX := by
  have merged : .paris ≤ fork := Nat.le_trans (by decide) capella
  simp [SszType.getGeneralizedIndex, executionPayloadGindex_eq_of_lt (preset := preset) merged
    beforeGloas, Except.toOption]

/-- The block hash sits at the index that the type of an execution payload header gives.

This holds from Capella to the forks before Gloas, at every preset. -/
theorem payloadHeaderBlockHashGindex_eq {preset : Preset} {fork : Fork}
    (capella : .shapella ≤ fork) (beforeGloas : fork < .glamsterdam) :
    (SszType.getGeneralizedIndex (ExecutionPayloadHeader preset fork)
        [.field "block_hash"]).toOption =
      some (payloadHeaderBlockHashGindex fork) := by
  cases fork
  all_goals try first
    | exact absurd capella (by decide)
    | exact absurd beforeGloas (by decide)
  -- The header is a plain container, so its field 12, the block hash, is a leaf of its tree.
  --
  -- Bellatrix beacon chain specification, §ExecutionPayloadHeader.
  all_goals
    unfold SszType.getGeneralizedIndex SszType.desc
    simp +decide [ExecutionPayloadHeader.instSszType, SszType.container,
      getGeneralizedIndex, Desc.resolveStep, Desc.resolveChild, Desc.chunkPosition,
      Desc.elementType, fieldType, fieldOrdinal, Desc.chunkCount, SszType.desc, SszFields.descs,
      ExecutionPayloadHeader.names, sinceNames, List.idxOf?_cons,
      Bind.bind, Except.bind, Pure.pure, Except.pure, nextPow2, payloadHeaderBlockHashGindex]
    simp [gindexConcat, gindexDepth, depthFor, Nat.ceilDiv, Bind.bind, Except.bind, Pure.pure,
      Except.pure, Except.toOption]

/-- The block hash of the payload sits at the index that the type of the body gives.

The index is that of Capella in a Capella body, and that of Deneb from Deneb to Fulu.

This holds at every preset. -/
theorem executionBlockHashGindex_eq {preset : Preset} {fork : Fork}
    (capella : .shapella ≤ fork) (beforeGloas : fork < .glamsterdam) :
    (SszType.getGeneralizedIndex (BeaconBlockBody preset fork)
        [.field "execution_payload", .field "block_hash"]).toOption =
      some (if .dencun ≤ fork then EXECUTION_BLOCK_HASH_GINDEX_DENEB
        else EXECUTION_BLOCK_HASH_GINDEX) := by
  have merged : .paris ≤ fork := Nat.le_trans (by decide) capella
  simp [SszType.getGeneralizedIndex, executionBlockHashGindex_eq_of_lt (preset := preset) merged
    beforeGloas, Except.toOption]

/-- From Deneb, the payload node joined with the block hash of a payload header is node 812.

The Gloas light client sync protocol sets 812, §New constants. -/
theorem gindexConcat_payloadHeaderBlockHash_deneb :
    gindexConcat EXECUTION_PAYLOAD_GINDEX (payloadHeaderBlockHashGindex .pectra) =
      .ok EXECUTION_BLOCK_HASH_GINDEX_DENEB := by
  have deneb : Nat.log2 44 = 5 := by decide +kernel
  simp +decide [gindexConcat, gindexDepth, payloadHeaderBlockHashGindex, EXECUTION_PAYLOAD_GINDEX,
    EXECUTION_BLOCK_HASH_GINDEX_DENEB, deneb, bind, Except.bind, pure, Except.pure]

/-- In Capella, the payload node joined with the block hash of a payload header is node 412.

The Gloas light client sync protocol sets 412, §New constants. -/
theorem gindexConcat_payloadHeaderBlockHash_capella :
    gindexConcat EXECUTION_PAYLOAD_GINDEX (payloadHeaderBlockHashGindex .shapella) =
      .ok EXECUTION_BLOCK_HASH_GINDEX := by
  have capella : Nat.log2 28 = 4 := by decide +kernel
  simp +decide [gindexConcat, gindexDepth, payloadHeaderBlockHashGindex, EXECUTION_PAYLOAD_GINDEX,
    EXECUTION_BLOCK_HASH_GINDEX, capella, bind, Except.bind, pure, Except.pure]

/-- A node at the depth of the leaves of a container is the root of the field there. -/
private theorem nodeRoot_containerLeaf
    -- The field names and types of a container, its field values, and a field at a position.
    {names : List String} {fields : List Desc}
    {values : List Value} {count index ordinal : Nat} {child : Desc} {inner : Value}
    {root : Bytes}
    -- The container has `count` fields.
    (counted : fields.length = count)
    -- The value has as many fields as the type.
    (paired : fields.length = values.length)
    -- The index names a node below the root.
    (named : 2 ≤ index)
    -- The node is at the depth of the leaves of the container.
    (depth : Nat.log2 index = depthFor count)
    -- At that depth, the node is the leaf at position `ordinal`.
    (placed : gindexBelow index (depthFor count) = ordinal)
    -- The type of the field at that position is `child`.
    (selectedType : fields[ordinal]? = some child)
    -- The value of the field at that position is `inner`.
    (selectedValue : values[ordinal]? = some inner)
    -- That field has the root `root`.
    (rooted : hashTreeRoot child inner = .ok root) :
    -- The node of the container value at the index is that root.
    nodeRoot (.container names fields) (.seq values) index = .ok root := by
  have laid : merkleLayout (.container names fields) (.seq values) =
      .ok (.nesting ((fields.zip values).map some) (some fields.length)) := by
    simp [merkleLayout, paired, Pure.pure, Except.pure]
  -- A container mixes nothing in, so the walk stays in its bounded tree of fields.
  rw [nodeRoot_left_contents _ _ _ laid index named
    (fun _ mixed => by simp [MerkleLayout.nesting] at mixed)]
  simp only [MerkleLayout.nesting, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, depth,
    ← counted]
  rw [boundedNode_nested_leaf _ _ _ rfl child inner ?enough index 0 fields.length ?selected,
    rooted]
  · -- The field is no deeper than the deepest field, one level under the container.
    have member : child ∈ fields := List.mem_of_getElem? selectedType
    have := nesting_le_deepest child fields member
    simp only [Desc.nesting]
    omega
  · rw [Nat.zero_add, counted, placed]
    simpa only [List.getElem?_map, Option.map_eq_some_iff] using
      ⟨(child, inner), List.getElem?_zip_eq_some.mpr ⟨selectedType, selectedValue⟩, rfl⟩

omit [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] in
/-- From Capella to the forks before Gloas, the block hash node of a payload header is the hash.

It sits at the index that the light client reads for the fork of the header.

This holds at every preset. -/
theorem ExecutionPayloadHeader.nodeRoot_blockHash (capella : .shapella ≤ fork)
    (beforeGloas : fork < .glamsterdam) (header : ExecutionPayloadHeader preset fork) :
    nodeRoot (SszType.desc (ExecutionPayloadHeader preset fork)) (SszType.toValue header)
      (payloadHeaderBlockHashGindex fork) = .ok ⟨header.blockHash.toArray⟩ := by
  -- The block hash is field 12 at each of these forks, a leaf of the tree of fields.
  --
  -- Bellatrix beacon chain specification, §ExecutionPayloadHeader.
  cases fork
  all_goals try first
    | exact absurd capella (by decide)
    | exact absurd beforeGloas (by decide)
  all_goals first
    | exact nodeRoot_containerLeaf (count := 15) (ordinal := 12)
        (child := .byteVector bytesPerChunk) (inner := .bytes ⟨header.blockHash.toArray⟩)
        rfl rfl (by decide) (by decide +kernel) (by decide +kernel) rfl rfl
        (hashTreeRoot_chunk (by simp [bytesPerChunk]))
    | exact nodeRoot_containerLeaf (count := 17) (ordinal := 12)
        (child := .byteVector bytesPerChunk) (inner := .bytes ⟨header.blockHash.toArray⟩)
        rfl rfl (by decide) (by decide +kernel) (by decide +kernel) rfl rfl
        (hashTreeRoot_chunk (by simp [bytesPerChunk]))

/-- From Gloas, the parent block hash of the bid sits at the index that the type of the body gives.

The bid is the message of the signed bid, and the parent block hash is its first field.

This holds at every preset. -/
theorem executionBlockHashGindexGloas_eq {preset : Preset} {fork : Fork}
    (gloas : .glamsterdam ≤ fork) :
    (SszType.getGeneralizedIndex (BeaconBlockBody preset fork)
        [.field "signed_execution_payload_bid", .field "message",
          .field "parent_block_hash"]).toOption =
      some EXECUTION_BLOCK_HASH_GINDEX_GLOAS := by
  simp [SszType.getGeneralizedIndex,
    executionBlockHashGindexGloas_eq_of_le (preset := preset) gloas, Except.toOption]

end EthLib.Consensus
