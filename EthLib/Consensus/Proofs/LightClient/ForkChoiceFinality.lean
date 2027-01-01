module

public import EthLib.Consensus.Proofs.ForkChoice.BlockStates
public import EthLib.Consensus.Proofs.LightClient.Accountable
public import EthLib.Consensus.Proofs.LightClient.Authenticate
public import EthLib.Serialization.Proofs.Ssz.Typed.Root
import EthLib.Consensus.Proofs.Containers.Block
import EthLib.Consensus.Proofs.Containers.Execution
import EthLib.Consensus.Proofs.ForkChoice.CheckpointBlocks
import EthLib.Consensus.Proofs.ForkChoice.Checkpoints
import EthLib.Consensus.Proofs.ForkChoice.Ghost
import EthLib.Consensus.Proofs.ForkChoice.Store
import EthLib.Consensus.Proofs.LightClient.Execution

/-!
# Proofs: light client finality agrees with a full node

From Capella to Fulu, a light client finalized header stays put or matches a full node block.

Otherwise a search names a SHA-256 collision.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib EthLib.Base EthLib.Serialization.Ssz

section

variable {preset : Preset} {config : Config} {fork : Fork} {node : Store preset fork}
  {checks : SignatureChecks} {genesisRoot : Root}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}

/-- The finalized checkpoint of a held state lies on the head chain and the finalized chain. -/
private theorem checkpoint_on_chain
    -- The anchor state satisfies the consensus invariant.
    (anchor : Invariant anchorState)
    -- The anchor block is no later than the anchor state.
    (slot : anchorBlock.slot ≤ anchorState.slot)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The block roots ring covers at least two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The store is reachable from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock node)
    -- The anchor block has a nonzero state root.
    (nonzero : anchorBlock.stateRoot ≠ Vector.replicate 32 0)
    -- Fork choice selects `head`.
    {head : ForkChoiceNode} (chosen : node.getHead config = .ok head)
    -- The filtered tree is nonempty.
    (viable : node.getFilteredNodeTree config ≠ .ok [])
    {root : Root} {block : BeaconBlock preset fork} {state : BeaconState preset fork}
    -- The store holds `block` at `root`.
    (held : node.blocks[root]? = some block)
    -- The store records `state` for `root`.
    (stored : node.blockStates[root]? = some state)
    -- The block lies on the chain of `head`.
    (above : node.isAncestor { root := head.root, payloadStatus := .pending }
      { root := root, payloadStatus := .pending } = .ok true)
    -- The state finalized an epoch strictly after the anchor epoch.
    (later : getCurrentEpoch anchorState < state.finalizedCheckpoint.epoch) :
    -- The finalized checkpoint lies on the head chain,
    node.getCheckpointBlock head.root state.finalizedCheckpoint.epoch =
        .ok state.finalizedCheckpoint.root ∧
      -- its epoch is at most the store finalized epoch,
      state.finalizedCheckpoint.epoch ≤ node.finalizedCheckpoint.epoch ∧
      -- and it lies on the store finalized chain.
      node.getCheckpointBlock node.finalizedCheckpoint.root state.finalizedCheckpoint.epoch =
        .ok state.finalizedCheckpoint.root := by
  have read : node.getCheckpointBlock root state.finalizedCheckpoint.epoch =
      .ok state.finalizedCheckpoint.root := by
    rcases reachable.getCheckpointBlock_of_blockState anchor slot positive window stored
      (.inl (by simp)) later with found | zero
    · exact found.1
    · exact absurd (Except.ok.inj (reachable.anchorState_root.symm.trans zero)) nonzero
  have facts := reachable.ordered_finalized anchor
  have holds : Invariant state := facts.1.2 stored
  have low := facts.2 stored
  have early : ∀ state : BeaconState preset fork, Invariant state →
      state.finalizedCheckpoint.epoch ≤ getCurrentEpoch state := fun state holds =>
    UInt64.le_trans (UInt64.le_trans holds.ordered.1 holds.ordered.2)
      (UInt64.le_trans holds.settled (getPreviousEpoch_le state))
  have slots : state.slot = block.slot := by
    by_cases same : block = anchorBlock
    · obtain ⟨post, postOk, first, -⟩ := reachable.blockStatesFromParents held
      obtain rfl : state = post := by simpa using stored.symm.trans postOk
      rw [first same] at later
      exact absurd (UInt64.lt_of_lt_of_le later (early _ anchor)) (UInt64.lt_irrefl _)
    · exact (reachable.blockState_header held stored same).1
  have onHead : node.getCheckpointBlock head.root state.finalizedCheckpoint.epoch =
      .ok state.finalizedCheckpoint.root := by
    refine Store.getCheckpointBlock_of_ancestor_epoch held above ?_ read
    rw [← slots]
    exact UInt64.le_iff_toNat_le.mp (early _ holds)
  refine ⟨onHead, low, ?_⟩
  have final := (Store.getHead_finalized chosen viable).resolve_left (fun genesis => by
    rw [genesis] at low
    exact absurd (UInt64.lt_of_lt_of_le later low) (UInt64.not_lt.mpr (UInt64.zero_le)))
  rw [← Store.getCheckpointBlock_trans final low]
  exact onHead

/-- A valid header for a held block has its slot, state root and execution header, or collides. -/
private theorem header_of_block [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat]
    [NeZero preset.PTC_SIZE.toNat]
    -- The fork is between Capella and Fulu.
    (era : .shapella ≤ fork ∧ fork < .glamsterdam)
    -- The fork schedule is non-decreasing from Capella through Fulu.
    (schedule : config.CAPELLA_FORK_EPOCH ≤ config.DENEB_FORK_EPOCH ∧
      config.DENEB_FORK_EPOCH ≤ config.ELECTRA_FORK_EPOCH ∧
      config.ELECTRA_FORK_EPOCH ≤ config.FULU_FORK_EPOCH)
    {block : BeaconBlock preset fork} {header : LightClientHeader preset fork} {root : Root}
    -- The block slot is scheduled for `fork`.
    (scheduled : config.consensusForkAtEpoch (computeEpochAtSlot preset block.slot) = fork)
    -- The light client header passes header validation.
    (valid : isValidLightClientHeader config header = .ok true)
    -- The beacon part of the header has the root `root`.
    (headerRooted : SszType.hashTreeRoot header.beacon = .ok root)
    -- The block has the root `root` too.
    (blockRooted : SszType.hashTreeRoot block = .ok root) :
    -- Either the slot, the state root and the execution payload header match `block`,
    (header.beacon.slot = block.slot ∧ header.beacon.stateRoot = block.stateRoot ∧
      (block.body.executionPayload ⟨Nat.le_trans (by decide) era.1, era.2⟩).header =
        .ok (header.execution era)) ∨
      -- or a search over the hash inputs of two beacon headers with one root finds a collision,
      (∃ bodyRoot leftTree rightTree, SszType.hashTreeRoot block.body = .ok bodyRoot ∧
        -- the beacon part of the light client header has the commitment tree `leftTree`,
        valueTree (SszType.desc BeaconBlockHeader) (SszType.toValue header.beacon) = .ok leftTree ∧
        -- the header of the block has the commitment tree `rightTree`,
        valueTree (SszType.desc BeaconBlockHeader) (SszType.toValue (α := BeaconBlockHeader)
            { slot := block.slot, proposerIndex := block.proposerIndex,
              parentRoot := block.parentRoot, stateRoot := block.stateRoot,
              bodyRoot := bodyRoot }) = .ok rightTree ∧
        ∃ x y, findMessageCollision leftTree.messages rightTree.messages = some (x, y) ∧
          x ∈ leftTree.messages ∧ y ∈ rightTree.messages ∧ MessageCollision x y) ∨
      -- or the execution branch search finds a SHA-256 collision,
      (∃ made leaf payloadRoot honest x y,
        (block.body.executionPayload ⟨Nat.le_trans (by decide) era.1, era.2⟩).header = .ok made ∧
        -- starting from the execution root of the light client header
        getLcExecutionRoot config header = .ok leaf ∧
        -- and from the root of the payload header of the block.
        SszType.hashTreeRoot made = .ok payloadRoot ∧
        computeMerkleProof block.body EXECUTION_PAYLOAD_GINDEX = .ok honest ∧
        findBranchCollision EXECUTION_PAYLOAD_GINDEX 0 ⟨leaf.toArray⟩ ⟨payloadRoot.toArray⟩
            (((header.executionBranch era.1).toList.drop
              ((header.executionBranch era.1).toList.length -
                Nat.log2 EXECUTION_PAYLOAD_GINDEX)).map fun node => ⟨node.toArray⟩)
            ((honest.drop (honest.length - Nat.log2 EXECUTION_PAYLOAD_GINDEX)).map
              fun node => ⟨node.toArray⟩) = some (x, y) ∧
        MessageCollision x y) ∨
      -- or a search over the hash inputs of two payload headers with one root finds a collision.
      ∃ made leftTree rightTree,
        (block.body.executionPayload ⟨Nat.le_trans (by decide) era.1, era.2⟩).header = .ok made ∧
        valueTree (SszType.desc (ExecutionPayloadHeader preset fork))
          (SszType.toValue (header.execution era)) = .ok leftTree ∧
        valueTree (SszType.desc (ExecutionPayloadHeader preset fork))
          (SszType.toValue made) = .ok rightTree ∧
        ∃ x y, findMessageCollision leftTree.messages rightTree.messages = some (x, y) ∧
          x ∈ leftTree.messages ∧ y ∈ rightTree.messages ∧ MessageCollision x y := by
  obtain ⟨bodyRoot, bodyOk⟩ := SszType.hashTreeRoot_total
    (BeaconBlockBody.sized_of_lt era.2 block.body)
  obtain ⟨made, madeOk⟩ := ExecutionPayload.header_total
    (block.body.executionPayload ⟨Nat.le_trans (by decide) era.1, era.2⟩)
    (fun late => absurd late (Nat.not_le_of_lt era.2))
    (fun late => absurd late (Nat.not_le_of_lt era.2))
  rcases SszType.hashTreeRoot_binding (BeaconBlockHeader.commitmentSized _)
      (BeaconBlockHeader.commitmentSized _) headerRooted
      ((BeaconBlock.hashTreeRoot_header bodyOk).trans blockRooted) with
    same | ⟨leftTree, rightTree, leftOk, rightOk, x, y, found, inLeft, inRight, collision⟩
  · have startedBoth :
        (.dencun ≤ fork → config.DENEB_FORK_EPOCH ≤ computeEpochAtSlot preset block.slot) ∧
          (.shapella ≤ fork →
            config.CAPELLA_FORK_EPOCH ≤ computeEpochAtSlot preset block.slot) := by
      unfold Config.consensusForkAtEpoch at scheduled
      have order : ∀ a b : Fork, (a ≤ b) = (a.ctorIdx ≤ b.ctorIdx) := fun _ _ => rfl
      split_ifs at scheduled <;> subst scheduled <;> (try exact absurd era.2 (by decide)) <;>
        simp only [order, Fork.ctorIdx, UInt64.le_iff_toNat_le, Nat.not_le] at * <;> omega
    obtain ⟨fromDeneb, fromCapella⟩ := startedBoth
    have slots : header.beacon.slot = block.slot := by rw [same]
    rcases isValidLightClientHeader_execution_eq era.1 era.2 valid (slots ▸ fromCapella era.1)
        (fun later => slots ▸ fromDeneb later) block.body (by rw [same]; exact bodyOk) madeOk
      with equal | ⟨leaf, payloadRoot, honest, a, b, own, payloadRooted, built, search, sizeA,
        sizeB, differ, digest⟩ | ⟨leftTree, rightTree, leftOk, rightOk, x, y, found, rest⟩
    · exact .inl ⟨slots, by rw [same], by rw [← equal] at madeOk; exact madeOk⟩
    · exact .inr (.inr (.inl ⟨made, leaf, payloadRoot, honest, a, b, madeOk, own, payloadRooted,
        built, search, sizeA, sizeB, differ, digest⟩))
    · exact .inr (.inr (.inr ⟨made, leftTree, rightTree, madeOk, leftOk, rightOk, x, y, found,
        rest⟩))
  · exact .inr (.inl ⟨bodyRoot, leftTree, rightTree, bodyOk, leftOk, rightOk, x, y, found,
      inLeft, inRight, collision⟩)

/-- A light client finalized header stays put, matches a finalized full node block, or collides. -/
theorem processLightClientUpdate_finalizedHeader_on_node
    -- The beacon state has a lawful SSZ type.
    [LawfulSszType (BeaconState preset fork)]
    -- Preset sizes are nonzero.
    [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat]
    [NeZero preset.PTC_SIZE.toNat]
    -- The full node is a fork choice store reachable from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock node)
    -- The anchor state satisfies the consensus invariant.
    (anchor : Invariant anchorState)
    -- The anchor block is no later than the anchor state.
    (slot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor block has a nonzero state root.
    (nonzero : anchorBlock.stateRoot ≠ Vector.replicate 32 0)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The block roots ring covers at least two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The fork is from Capella to Fulu: headers carry an execution header, bodies a payload.
    (era : .shapella ≤ fork ∧ fork < .glamsterdam)
    -- The fork schedule is non-decreasing from Capella through Fulu.
    (schedule : config.CAPELLA_FORK_EPOCH ≤ config.DENEB_FORK_EPOCH ∧
      config.DENEB_FORK_EPOCH ≤ config.ELECTRA_FORK_EPOCH ∧
      config.ELECTRA_FORK_EPOCH ≤ config.FULU_FORK_EPOCH)
    -- Each held block of the full node lies at a slot scheduled for this fork.
    (dated : ∀ (root : Root) (block : BeaconBlock preset fork),
        node.blocks[root]? = some block →
        config.consensusForkAtEpoch (computeEpochAtSlot preset block.slot) = fork)
    -- Fork choice selects `head` at the full node.
    {head : ForkChoiceNode} (chosen : node.getHead config = .ok head)
    -- The filtered tree is nonempty.
    (viable : node.getFilteredNodeTree config ≠ .ok [])
    {first last : LightClientStore preset fork}
    {rounds : List (LightClientUpdate preset fork × Slot)}
    -- The light client processes a list of updates in order, with no forced update.
    (ran : rounds.foldlM (fun client round =>
      processLightClientUpdate config checks client round.1 round.2 genesisRoot) first = .ok last)
    -- In place of an honest committee, each update attests to a block on the head chain.
    (attested : ∀ round ∈ rounds, ∃ (root : Root) (block : BeaconBlock preset fork)
      (state : BeaconState preset fork),
      node.blocks[root]? = some block ∧
      node.blockStates[root]? = some state ∧
      node.isAncestor { root := head.root, payloadStatus := .pending }
        { root := root, payloadStatus := .pending } = .ok true ∧
      round.1.attestedHeader.beacon.slot = block.slot ∧
      round.1.attestedHeader.beacon.stateRoot = block.stateRoot ∧
      -- The state of that block finalized an epoch strictly after the anchor epoch.
      getCurrentEpoch anchorState < state.finalizedCheckpoint.epoch) :
    -- Either the light client finalized header is unchanged from the start,
    last.finalizedHeader = first.finalizedHeader ∨
      -- or the finality branch search of an update finds a SHA-256 collision,
      (∃ round ∈ rounds, ∃ (x y : ByteArray) (key : Root) (state : BeaconState preset fork)
        (leaf : Root) (honest : List Bytes32), MessageCollision x y ∧
        -- against a state that the full node holds,
        node.blockStates[key]? = some state ∧
        -- starting from the root of the finalized header of that update,
        SszType.hashTreeRoot round.1.finalizedHeader.beacon = .ok leaf ∧
        -- whose root is the attested state root.
        SszType.hashTreeRoot state = .ok round.1.attestedHeader.beacon.stateRoot ∧
        computeMerkleProof state (finalizedRootGindex fork) = .ok honest ∧
        findBranchCollision (finalizedRootGindex fork) 0 ⟨leaf.toArray⟩
          ⟨state.finalizedCheckpoint.root.toArray⟩
          ((round.1.finalityBranch.toList.drop
            (round.1.finalityBranch.toList.length -
              Nat.log2 (finalizedRootGindex fork))).map fun node => ⟨node.toArray⟩)
          ((honest.drop (honest.length - Nat.log2 (finalizedRootGindex fork))).map
            fun node => ⟨node.toArray⟩) = some (x, y)) ∨
      -- or the root of the finalized header is the root of a block held by the full node,
      ∃ epoch root block,
        node.blocks[root]? = some block ∧
        SszType.hashTreeRoot last.finalizedHeader.beacon = .ok root ∧
        -- on the head chain,
        node.getCheckpointBlock head.root epoch = .ok root ∧
        -- and on the finalized chain at a finalized epoch,
        epoch ≤ node.finalizedCheckpoint.epoch ∧
        node.getCheckpointBlock node.finalizedCheckpoint.root epoch = .ok root ∧
        -- with the slot, the state root and the execution payload header of that block,
        ((last.finalizedHeader.beacon.slot = block.slot ∧
          last.finalizedHeader.beacon.stateRoot = block.stateRoot ∧
          (block.body.executionPayload ⟨Nat.le_trans (by decide) era.1, era.2⟩).header =
            .ok (last.finalizedHeader.execution era)) ∨
        -- or a search over the hash inputs of two beacon headers with one root finds a collision,
        (∃ bodyRoot leftTree rightTree, SszType.hashTreeRoot block.body = .ok bodyRoot ∧
          -- the beacon part of the light client header has the commitment tree `leftTree`,
          valueTree (SszType.desc BeaconBlockHeader)
            (SszType.toValue last.finalizedHeader.beacon) = .ok leftTree ∧
          -- the header of the block has the commitment tree `rightTree`,
          valueTree (SszType.desc BeaconBlockHeader) (SszType.toValue (α := BeaconBlockHeader)
              { slot := block.slot, proposerIndex := block.proposerIndex,
                parentRoot := block.parentRoot, stateRoot := block.stateRoot,
                bodyRoot := bodyRoot }) = .ok rightTree ∧
          ∃ x y, findMessageCollision leftTree.messages rightTree.messages = some (x, y) ∧
            x ∈ leftTree.messages ∧ y ∈ rightTree.messages ∧ MessageCollision x y) ∨
        -- or the execution branch search finds a SHA-256 collision,
        (∃ made leaf payloadRoot honest x y,
          (block.body.executionPayload ⟨Nat.le_trans (by decide) era.1, era.2⟩).header = .ok made ∧
          -- starting from the execution root of the light client header
          getLcExecutionRoot config last.finalizedHeader = .ok leaf ∧
          -- and from the root of the payload header of the block.
          SszType.hashTreeRoot made = .ok payloadRoot ∧
          computeMerkleProof block.body EXECUTION_PAYLOAD_GINDEX = .ok honest ∧
          findBranchCollision EXECUTION_PAYLOAD_GINDEX 0 ⟨leaf.toArray⟩ ⟨payloadRoot.toArray⟩
              (((last.finalizedHeader.executionBranch era.1).toList.drop
                ((last.finalizedHeader.executionBranch era.1).toList.length -
                  Nat.log2 EXECUTION_PAYLOAD_GINDEX)).map fun node => ⟨node.toArray⟩)
              ((honest.drop (honest.length - Nat.log2 EXECUTION_PAYLOAD_GINDEX)).map
                fun node => ⟨node.toArray⟩) = some (x, y) ∧
          MessageCollision x y) ∨
        -- or a search over the hash inputs of two payload headers with one root finds a collision.
        ∃ made leftTree rightTree,
          (block.body.executionPayload ⟨Nat.le_trans (by decide) era.1, era.2⟩).header = .ok made ∧
          valueTree (SszType.desc (ExecutionPayloadHeader preset fork))
            (SszType.toValue (last.finalizedHeader.execution era)) = .ok leftTree ∧
          valueTree (SszType.desc (ExecutionPayloadHeader preset fork))
            (SszType.toValue made) = .ok rightTree ∧
          ∃ x y, findMessageCollision leftTree.messages rightTree.messages = some (x, y) ∧
            x ∈ leftTree.messages ∧ y ∈ rightTree.messages ∧ MessageCollision x y) := by
  induction rounds generalizing first with
  | nil =>
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ran
    exact .inl (by rw [ran])
  | cons round rest ih =>
    rw [List.foldlM_cons, bind_ok_iff] at ran
    obtain ⟨next, step, ran⟩ := ran
    rcases ih ran (fun other member => attested other (List.mem_cons_of_mem _ member)) with
      same | ⟨other, member, broken⟩ | found
    · by_cases moved : next.finalizedHeader = first.finalizedHeader
      · exact .inl (same.trans moved)
      · right
        have accepted := (processLightClientUpdate_eq_ok_iff.mp step).1
        have finality := processLightClientUpdate_isFinalityUpdate step moved
        have header := processLightClientUpdate_finalizedHeader step
        have newer := (processLightClientUpdate_finalizedHeader_ne_iff step).mp moved
        rw [ite_eq_left newer] at header
        obtain ⟨root, block, state, held, stored, above, atSlot, atRoot, later⟩ :=
          attested round List.mem_cons_self
        have rooted : SszType.hashTreeRoot state =
            .ok round.1.attestedHeader.beacon.stateRoot := by
          rw [atRoot]; exact reachable.blockState_root held stored
        have light : .altair ≤ fork := Nat.le_trans (by decide) era.1
        have layout := (stateForkAtSlot_gindices (preset := preset) light (Nat.le_refl _)
          (slot := round.1.attestedHeader.beacon.slot) (by rw [atSlot]; exact dated _ _ held)
          schedule.2.2 fun heze => absurd era.2 (by rw [heze]; decide)).1
        obtain ⟨leaf, value, proved, valueOk, equal⟩ :=
          validateLightClientUpdate_finalizedCheckpoint accepted finality light state rooted layout
        obtain rfl : state.finalizedCheckpoint.root = value :=
          Except.ok.inj ((SszType.hashTreeRoot_bytes32 _).symm.trans valueOk)
        rcases proved with ⟨empty, -⟩ | ⟨full, hashed⟩
        · have low := newer.2
          rw [LightClientHeader.slot_eq_zero_of_sameSszValue_empty empty] at low
          exact absurd low UInt64.not_lt_zero
        rcases equal with equal | ⟨honest, x, y, built, search, sizeX, sizeY, differ, digest⟩
        · obtain ⟨onHead, low, onFinal⟩ := checkpoint_on_chain anchor slot positive window
            reachable nonzero chosen viable held stored above later
          obtain ⟨_, kept, -, keptOk, -⟩ := Store.isAncestor_of_getCheckpointBlock onHead
          have shown : last.finalizedHeader = round.1.finalizedHeader := same.trans header
          have valid := validateLightClientUpdate_finalizedHeader_valid accepted finality full
          rw [← shown] at valid hashed
          rw [equal] at hashed
          exact .inr ⟨_, _, kept, keptOk, hashed, onHead, low, onFinal,
            header_of_block era schedule (dated _ _ keptOk) valid hashed (reachable.root keptOk)⟩
        · exact .inl ⟨round, List.mem_cons_self, x, y, root, state, leaf, honest,
            ⟨sizeX, sizeY, differ, digest⟩, stored, hashed, rooted, built, search⟩
    · exact .inr (.inl ⟨other, List.mem_cons_of_mem _ member, broken⟩)
    · exact .inr (.inr found)

end

end EthLib.Consensus
