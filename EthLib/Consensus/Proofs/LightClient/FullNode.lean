module

public import EthLib.Consensus.LightClient.FullNode
public import EthLib.Consensus.LightClient.Upgrade
public import EthLib.Consensus.Proofs.LightClient.Sync
public import EthLib.Serialization.Proofs.Ssz.Typed.Gindex

/-!
# Proofs: the light client data of a full node, and its upgrades

A light client accepts each branch that a full node builds, also after an upgrade.

The module also states what a bootstrap and an update take from their states and blocks.

It also bounds the participants of an update.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

/-- Nodes that are the bytes of 32-byte vectors convert back to those vectors. -/
theorem mapM_toChunk_map_toArray :
    ∀ chunks : List Bytes32, (chunks.map fun node => ⟨node.toArray⟩).mapM toChunk = .ok chunks
  | [] => rfl
  | chunk :: rest => by
    have read : toChunk ⟨chunk.toArray⟩ = .ok chunk := toChunk_ok_iff.mpr rfl
    simp [List.mapM_cons, read, mapM_toChunk_map_toArray rest, bind, Except.bind, pure,
      Except.pure]

/-- A branch that a full node builds for a node below the root has one node per level. -/
theorem computeMerkleProof_length {α : Type} [SszType α] (value : α) {gindex : Nat}
    (named : 2 ≤ gindex) {proof : List Bytes32}
    (built : computeMerkleProof value gindex = .ok proof) : proof.length = Nat.log2 gindex := by
  have positive : Nat.log2 gindex ≠ 0 := Nat.ne_of_gt (log2_pos named)
  have measured : gindexLength gindex = .ok (Nat.log2 gindex) := by
    have indexed : ¬gindex < 1 := by omega
    simp [gindexLength, gindexDepth, indexed, positive, bind, Except.bind]
  simp only [computeMerkleProof, buildProof, nodeRoots_eq_mapM, getBranchIndices, getPathIndices,
    measured,
    bind_ok_iff, pure, Except.pure, Except.ok.injEq, exists_eq_left'] at built
  obtain ⟨nodes, read, chunked⟩ := built
  rw [Base.mapM_ok_length chunked, Base.mapM_ok_length read]
  simp

/-- A branch that a full node builds for a node of a value proves that node.

The node is read at a generalized index of at least two, and the root is the root of the value.

The value must be sized, so that it has a root.

The check of a normalized branch accepts the branch at that index and against that root. -/
theorem computeMerkleProof_isValidNormalizedMerkleBranch {α : Type} [SszType α]
    [LawfulSszProjection α] (value : α) (sized : SszType.Sized value) {gindex : Nat}
    (named : 2 ≤ gindex) {leaf : Bytes32}
    (read : nodeRoot (SszType.desc α) (SszType.toValue value) gindex = .ok ⟨leaf.toArray⟩) :
    ∃ root branch, SszType.hashTreeRoot value = .ok root ∧
      computeMerkleProof value gindex = .ok branch ∧
      isValidNormalizedMerkleBranch leaf branch gindex root = .ok true := by
  obtain ⟨root, branch, rooted, built, valid⟩ :=
    SszType.buildProof_isValidMerkleBranch value sized named read
  refine ⟨root, branch, rooted, ?_, ?_⟩
  · simp only [computeMerkleProof, built, bind, Except.bind]
    exact mapM_toChunk_map_toArray branch
  · exact isValidNormalizedMerkleBranch_of_isValidMerkleBranch named valid

/-- Zero nodes in front of a branch leave the check of a normalized branch unchanged.

An upgrade puts such nodes in front of a branch.

The check of a normalized branch reads those nodes as the zero front, so it gives the same verdict.

This holds when the branch already reaches the depth of the index that the check reads. -/
theorem isValidNormalizedMerkleBranch_normalize {leaf root : Bytes32} {branch : List Bytes32}
    {gindex target : Nat} (deep : Nat.log2 gindex ≤ branch.length) :
    isValidNormalizedMerkleBranch leaf (normalizeMerkleBranch branch target) gindex root =
      isValidNormalizedMerkleBranch leaf branch gindex root := by
  unfold isValidNormalizedMerkleBranch normalizeMerkleBranch
  by_cases zero : gindex < 1
  · simp [gindexDepth, zero, bind, Except.bind]
  · simp only [gindexDepth, zero, ↓reduceIte, bind, Except.bind]
    cases getSubtreeIndex gindex with
    | error => rfl
    | ok index =>
      -- The added zeros join the front, and the rest of the branch stays the same.
      have zeroed : ∀ node ∈ List.replicate (Nat.log2 target - branch.length) ZERO_HASH,
          node = ZERO_HASH := fun _ member => List.eq_of_mem_replicate member
      generalize List.replicate (Nat.log2 target - branch.length) ZERO_HASH = zeros at zeroed
      have extra : (zeros ++ branch).length - Nat.log2 gindex =
          zeros.length + (branch.length - Nat.log2 gindex) := by
        simp only [List.length_append]
        omega
      rw [extra, List.take_length_add_append, List.drop_length_add_append, List.all_append]
      have front : (zeros.all fun node => node == Vector.replicate 32 0) = true :=
        List.all_eq_true.mpr fun node member => by simp [zeroed node member, ZERO_HASH]
      rw [front, Bool.true_and]

variable {preset : Preset} {fork : Fork}

/-- A bootstrap exists only for a state at the slot of its latest block header. -/
theorem createLightClientBootstrap_stateAtBlock {config : Config} {state : BeaconState preset fork}
    {block : SignedBeaconBlock preset fork} {bootstrap : LightClientBootstrap preset fork}
    (created : createLightClientBootstrap config state block = .ok bootstrap) :
    state.slot = state.latestBlockHeader.slot := by
  unfold createLightClientBootstrap at created
  simp only [bind_ok_iff] at created
  obtain ⟨_, -, _, -, _, -, _, atBlock, -⟩ := created
  exact Base.ensure_ok_iff.mp atBlock

/-- A bootstrap exists only for a state from the Altair fork epoch on. -/
theorem createLightClientBootstrap_fromAltair {config : Config} {state : BeaconState preset fork}
    {block : SignedBeaconBlock preset fork} {bootstrap : LightClientBootstrap preset fork}
    (created : createLightClientBootstrap config state block = .ok bootstrap) :
    config.ALTAIR_FORK_EPOCH ≤ computeEpochAtSlot preset state.slot := by
  unfold createLightClientBootstrap at created
  simp only [bind_ok_iff] at created
  obtain ⟨_, -, _, -, _, fromAltair, -⟩ := created
  exact Base.ensure_ok_iff.mp fromAltair

/-- A bootstrap holds the light client header of its block. -/
theorem createLightClientBootstrap_header {config : Config} {state : BeaconState preset fork}
    {block : SignedBeaconBlock preset fork} {bootstrap : LightClientBootstrap preset fork}
    -- A full node creates the bootstrap `bootstrap` from this state and block.
    (created : createLightClientBootstrap config state block = .ok bootstrap) :
    -- Its header is the light client header of the block.
    blockToLightClientHeader config block = .ok bootstrap.header := by
  unfold createLightClientBootstrap at created
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at created
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, made, _, -, _, -, rfl⟩ := created
  exact made

/-- An update holds the header of its attested block, and the slot and aggregate of its block. -/
theorem createLightClientUpdate_fromBlocks {config : Config} {signatureFork finalizedFork : Fork}
    {state : BeaconState preset signatureFork} {block : SignedBeaconBlock preset signatureFork}
    {attestedState : BeaconState preset fork} {attestedBlock : SignedBeaconBlock preset fork}
    {finalizedBlock : Option (SignedBeaconBlock preset finalizedFork)}
    -- The finalized block is of a fork at most that of the attested block.
    {finalizedEarlier : finalizedFork ≤ fork} {update : LightClientUpdate preset fork}
    -- A full node creates the update `update` from these states and blocks.
    (created : createLightClientUpdate config state block attestedState attestedBlock
      finalizedBlock finalizedEarlier = .ok update) :
    -- Its attested header is the light client header of the attested block.
    blockToLightClientHeader config attestedBlock = .ok update.attestedHeader ∧
      -- Its signature slot is the slot of the block.
      update.signatureSlot = block.message.slot ∧
      -- Its aggregate is the sync aggregate of the block, a block from Altair on and before PQ.
      ∃ (altair : .altair ≤ signatureFork) (beforePq : signatureFork < .pq),
        update.syncAggregate = block.message.body.syncAggregate ⟨altair, beforePq⟩ := by
  unfold createLightClientUpdate at created
  simp only [bind_ok_iff] at created
  obtain ⟨_, -, ⟨signatureAltair⟩, -, ⟨signatureBeforePq⟩, -, _, -, _, -, _, -, _, -, _, -, _, -,
    _, -,
    _, -, _, -, _, -, _, -,
    _, -, _, -, _, -, tail⟩ := created
  split at tail
  all_goals simp only [bind, Except.bind, pure, Except.pure] at tail
  -- A failing step cannot return an update, and each succeeding step leaves the next one.
  all_goals repeat' (first
    | contradiction
    | split at tail
    | simp only [bind, Except.bind, pure, Except.pure] at tail)
  all_goals (simp only [Except.ok.injEq] at tail; subst tail)
  all_goals exact ⟨by assumption, rfl, signatureAltair, signatureBeforePq, rfl⟩

/-- An update has the slot of its block as its signature slot, and enough participants. -/
theorem createLightClientUpdate_signature {config : Config} {signatureFork finalizedFork : Fork}
    {state : BeaconState preset signatureFork} {block : SignedBeaconBlock preset signatureFork}
    {attestedState : BeaconState preset fork} {attestedBlock : SignedBeaconBlock preset fork}
    {finalizedBlock : Option (SignedBeaconBlock preset finalizedFork)}
    -- The finalized block is of a fork at most that of the attested block.
    {finalizedEarlier : finalizedFork ≤ fork} {update : LightClientUpdate preset fork}
    -- A full node creates the update `update` from these states and blocks.
    (created : createLightClientUpdate config state block attestedState attestedBlock
      finalizedBlock finalizedEarlier = .ok update) :
    -- The signature slot of the update is the slot of the block.
    update.signatureSlot = block.message.slot ∧
      -- Its aggregate has at least the minimum number of participants of the sync committee.
      preset.MIN_SYNC_COMMITTEE_PARTICIPANTS.toNat ≤ update.syncAggregate.participants := by
  obtain ⟨-, slot, _, _, aggregate⟩ := createLightClientUpdate_fromBlocks created
  unfold createLightClientUpdate at created
  simp only [bind_ok_iff] at created
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, few, -⟩ := created
  exact ⟨slot, aggregate ▸ Base.ensure_ok_iff.mp few⟩

end EthLib.Consensus
