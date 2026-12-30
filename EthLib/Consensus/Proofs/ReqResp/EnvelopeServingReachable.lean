module

public import EthLib.Consensus.ForkChoice.OptimisticSync
public import EthLib.Consensus.Proofs.ReqResp.EnvelopeServing
public import EthLib.Consensus.Proofs.ReqResp.ServingReachable
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import EthLib.Consensus.Proofs.ReqResp.ResponseReads

/-!
# Proofs: the payloads of a chain in a reachable fork-choice store

From Gloas, the blocks from the anchor to a fork choice node give a list to serve envelopes from.

The payloads that are part of the chain are those of the full ancestors, verified below the node.

The bids of the list link if the anchor state names hashes of the bid of the anchor block.

An optimistic store with these blocks picks the same payloads if the bids and expected hash link.

Above the anchor, an envelope served from the selected head agrees with the message stored for it.
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.ReqResp.EnvelopeServing

open EthLib EthLib.Base EthLib.Consensus EthLib.Consensus.Store EthLib.Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset fork}

/-! ## The chain of a node -/

/-- Along a chain of known blocks up to a node, the walk back from the node reaches the first block.

The walk reaches a block as full exactly when the payload of the block is part of the chain. -/
private theorem getAncestor_full_iff_mem_chainPayloads {node : ForkChoiceNode}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork) :
    -- Take a chain with a first block `first` and the blocks `rest` after it.
    ∀ {first : ResponseEnvelope} {rest : List ResponseEnvelope},
      -- The last block is the block of the node.
      (first :: rest).getLast?.map (·.beaconBlockRoot) = some node.root →
      -- Each entry has what the known block at its root fixes of its envelope.
      (∀ payload ∈ first :: rest, ∃ block, store.blocks[payload.beaconBlockRoot]? = some block ∧
        ResponseEnvelope.ofBlock gloas block = .ok payload) →
      -- The slots increase along the blocks.
      (first :: rest).Pairwise (fun a b => a.slot < b.slot) →
      -- Each block is the parent of the block after it.
      (first :: rest).IsChain (fun a b => ∀ block, store.blocks[b.beaconBlockRoot]? = some block →
        block.parentRoot = a.beaconBlockRoot) →
      -- The walk to the slot of the first block reaches that block, with some status.
      (∃ status, store.getAncestor node first.slot =
        .ok { root := first.beaconBlockRoot, payloadStatus := status }) ∧
      -- Take any known block that is not before the first block.
      ∀ {root : Root} {block : BeaconBlock preset fork}, store.blocks[root]? = some block →
        first.slot ≤ block.slot →
        -- The walk reaches that block as full exactly when its payload is part of the chain.
        (store.getAncestor node block.slot = .ok { root, payloadStatus := .full } ↔
          ∃ payload ∈ chainPayloads node.payloadStatus (first :: rest),
            payload.beaconBlockRoot = root)
  | first, [], last, read, _, _ => by
    obtain ⟨firstBlock, found, readOk⟩ := read first List.mem_cons_self
    obtain ⟨_, -, same⟩ := ResponseEnvelope.ofBlock_eq_ok_iff.mp readOk
    have atRoot : first.beaconBlockRoot = node.root := by simpa using last
    -- The block of the node is at that slot or below, so the walk stops at the node itself.
    have stop {slot : Slot} (above : first.slot ≤ slot) : store.getAncestor node slot = .ok node :=
      getAncestor_of_le (atRoot ▸ found)
        (UInt64.le_trans (UInt64.le_of_eq (congrArg ResponseEnvelope.slot same).symm) above)
    refine ⟨⟨node.payloadStatus, by rw [stop (UInt64.le_refl _), atRoot]⟩, fun _ above => ?_⟩
    obtain ⟨nodeRoot, status⟩ := node
    obtain rfl : first.beaconBlockRoot = nodeRoot := atRoot
    rw [stop above, chainPayloads]
    split <;> simp_all
  | first, next :: rest, last, read, ascending, parents => by
    obtain ⟨higher, restAscending⟩ := List.pairwise_cons.mp ascending
    obtain ⟨parent, parents⟩ := List.isChain_cons_cons.mp parents
    have above := higher next List.mem_cons_self
    obtain ⟨⟨_, reached⟩, later⟩ := getAncestor_full_iff_mem_chainPayloads gloas
      (List.getLast?_cons_cons ▸ last)
      (fun payload mem => read payload (List.mem_cons_of_mem _ mem)) restAscending parents
    obtain ⟨firstBlock, firstFound, firstRead⟩ := read first List.mem_cons_self
    obtain ⟨nextBlock, nextFound, nextRead⟩ :=
      read next (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨firstRoot, -, rfl⟩ := ResponseEnvelope.ofBlock_eq_ok_iff.mp firstRead
    obtain ⟨nextRoot, -, rfl⟩ := ResponseEnvelope.ofBlock_eq_ok_iff.mp nextRead
    dsimp only at *
    -- Below the slot of the next block, the walk steps from there to the first block.
    have walk {slot : Slot} (atLeast : firstBlock.slot ≤ slot) (below : slot < nextBlock.slot) :
        store.getAncestor node slot =
          .ok ⟨firstRoot, parentPayloadStatus nextBlock firstBlock⟩ := by
      have parentFound := parent nextBlock nextFound ▸ firstFound
      rw [getAncestor_trans (UInt64.le_of_lt below) reached,
        getAncestor_step nextFound (UInt64.not_le.mpr below) parentFound above,
        getAncestor_of_le parentFound atLeast, parent nextBlock nextFound]
    refine ⟨⟨_, walk (UInt64.le_refl _) above⟩, fun {root block} found atLeast => ?_⟩
    by_cases fromNext : nextBlock.slot ≤ block.slot
    · -- The first block is below that slot, so it is another block.
      have differs : firstRoot ≠ root := fun same => by
        rw [← same, firstFound, Option.some.injEq] at found
        exact UInt64.not_le.mpr above (found ▸ fromNext)
      rw [later found fromNext, chainPayloads]
      split <;> simp [differs]
    · -- Each later payload is at the slot of its block, which is not below the next block.
      have notLater {payload : ResponseEnvelope} (mem : payload ∈ chainPayloads
          node.payloadStatus (_ :: rest)) : payload.beaconBlockRoot ≠ root := fun atRoot => by
        have inRest := (chainPayloads_sublist _ _).subset mem
        obtain ⟨held, heldFound, heldRead⟩ := read payload (List.mem_cons_of_mem _ inRest)
        obtain ⟨_, -, same⟩ := ResponseEnvelope.ofBlock_eq_ok_iff.mp heldRead
        rw [atRoot, found, Option.some.injEq] at heldFound
        have slot : payload.slot = block.slot :=
          (congrArg ResponseEnvelope.slot same).trans (heldFound ▸ rfl)
        rcases List.mem_cons.mp inRest with rfl | inRest
        · exact fromNext (UInt64.le_of_eq slot)
        · have after := (List.pairwise_cons.mp restAscending).1 _ inRest
          exact fromNext (slot ▸ UInt64.le_of_lt after)
      rw [walk atLeast (UInt64.not_le.mp fromNext), chainPayloads]
      simp only [Except.ok.injEq, ForkChoiceNode.mk.injEq, parentPayloadStatus_eq_full_iff gloas]
      split <;> simp_all

/-- From Gloas, the blocks up to a fork choice node give a list to serve envelopes from.

The list starts at the anchor block, and has what each block fixes of its envelope.

The payloads that are part of the chain are those of the full ancestors of the node.

The bids of the list link when each state of the store names hashes of the bid of its block. -/
theorem _root_.EthLib.Consensus.Store.Reachable.getAncestorRoots_committed {node : ForkChoiceNode}
    {anchorRoot : Root} {block : BeaconBlock preset fork}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The anchor block slot does not exceed the anchor state slot.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store is reachable from the anchor state and anchor block.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block hashes to `anchorRoot`.
    (anchorRooted : SszType.hashTreeRoot anchorBlock = .ok anchorRoot)
    -- The store knows the block of the node.
    (found : store.blocks[node.root]? = some block) :
    -- The walk from the node back to the anchor block, with the anchor in front, lists the roots.
    ∃ committed : List ResponseEnvelope,
      (anchorRoot :: ·) <$> store.getAncestorRoots node.root anchorRoot =
        .ok (committed.map (·.beaconBlockRoot)) ∧
      -- Each entry has what the known block at its root fixes of its envelope.
      (∀ payload ∈ committed, ∃ block, store.blocks[payload.beaconBlockRoot]? = some block ∧
        ResponseEnvelope.ofBlock gloas block = .ok payload) ∧
      -- The slots increase along the blocks.
      committed.Pairwise (fun a b => a.slot < b.slot) ∧
      -- The last entry is that of the block of the node.
      committed.getLast?.map (·.beaconBlockRoot) = some node.root ∧
      -- A payload is part of the chain exactly when its block is a full ancestor of the node.
      (∀ root, (∃ payload ∈ chainPayloads node.payloadStatus committed,
          payload.beaconBlockRoot = root) ↔
        store.isAncestor node { root, payloadStatus := .full } = .ok true) ∧
      -- The bids link when each state of the store names hashes of the bid of its block.
      --
      -- A reachable store has this property when the anchor state has it for the anchor block.
      --
      -- Unlike the linked-bids invariant, it needs no premise on the parent root of the anchor.
      (store.StatesKeepBidHashes →
        -- Each bid builds on the payload of the block before, or on the one that block builds on.
        committed.IsChain fun a b => b.parentHash = a.blockHash ∨ b.parentHash = a.parentHash) := by
  obtain ⟨above, walked, elems, links, ascending, last⟩ :=
    reachable.getAncestorRoots_chain anchorSlot anchorRooted found
  generalize oldest : ResponseBlock.mk anchorBlock.slot anchorBlock.parentRoot anchorRoot = anchor
    at links ascending last
  -- The block at the root of each element of the chain.
  let value : ResponseBlock → BeaconBlock preset fork := fun b => store.blocks[b.root]?.getD block
  have known : ∀ b ∈ anchor :: above, store.blocks[b.root]? = some (value b) ∧
      SszType.hashTreeRoot (value b) = .ok b.root ∧ b.slot = (value b).slot ∧
      b.parentRoot = (value b).parentRoot := by
    intro b mem
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨root, hashed, kept⟩ := reachable.anchor_known
      obtain rfl : root = anchorRoot := Except.ok.inj (hashed.symm.trans anchorRooted)
      subst oldest
      simp [value, kept, hashed]
    · obtain ⟨held, heldOk, hashed, slot, parentRoot⟩ := elems b mem
      simp [value, block_ok_iff.mp heldOk, hashed, slot, parentRoot]
  -- What that block fixes of its envelope.
  let entry : ResponseBlock → ResponseEnvelope := fun b =>
    { slot := b.slot
      beaconBlockRoot := b.root
      parentHash := ((value b).body.signedExecutionPayloadBid gloas).message.parentBlockHash
      blockHash := ((value b).body.signedExecutionPayloadBid gloas).message.blockHash }
  have read : ∀ payload ∈ (anchor :: above).map entry, ∃ block,
      store.blocks[payload.beaconBlockRoot]? = some block ∧
        ResponseEnvelope.ofBlock gloas block = .ok payload := by
    intro payload mem
    obtain ⟨b, inChain, rfl⟩ := List.mem_map.mp mem
    obtain ⟨blockFound, hashed, slot, -⟩ := known b inChain
    exact ⟨_, blockFound,
      ResponseEnvelope.ofBlock_eq_ok_iff.mpr ⟨_, hashed, by simp [entry, slot]⟩⟩
  have slots := Validity.pairwise_of_slotsAscending ascending
  have order : ((anchor :: above).map entry).Pairwise fun a b => a.slot < b.slot :=
    List.pairwise_map.mpr slots
  -- Each block of the chain is the parent of the block after it, and its state gives the link.
  have pairs : ((anchor :: above).map entry).IsChain fun a b =>
      (∀ block, store.blocks[b.beaconBlockRoot]? = some block →
        block.parentRoot = a.beaconBlockRoot) ∧
      (store.StatesKeepBidHashes → b.parentHash = a.blockHash ∨ b.parentHash = a.parentHash) := by
    refine List.isChain_iff_getElem.mpr fun i inside => ?_
    rw [List.length_map] at inside
    obtain ⟨blockFound, -, slot, parentRoot⟩ := known _ (List.getElem_mem inside)
    obtain ⟨parentFound, -⟩ := known _ (List.getElem_mem (Nat.lt_of_succ_lt inside))
    rw [(Validity.parentsLinked_iff _).mp links i inside] at parentRoot
    -- The block is above the anchor block, so its state comes from the state of its parent.
    have notAnchor : value (anchor :: above)[i + 1] ≠ anchorBlock := fun same => by
      have higher := List.pairwise_iff_getElem.mp slots 0 (i + 1) (by simp) inside (by omega)
      rw [slot, same, List.getElem_cons_zero, ← oldest] at higher
      exact UInt64.lt_irrefl _ higher
    obtain ⟨_, -, -, fromParent⟩ := reachable.blockStatesFromParents blockFound
    obtain ⟨_, _, _, _, -, message, parentState, transition⟩ := fromParent notAnchor
    simp only [List.getElem_map, entry, blockFound, Option.some.injEq, forall_eq', ← parentRoot,
      true_and]
    -- That state names hashes of the bid of the parent, and the block builds on one of them.
    intro keepHashes
    obtain ⟨_, held, hashes⟩ := keepHashes parentState
    rw [← parentRoot, parentFound, Option.some.injEq] at held
    have builds := bidParentHash_of_stateTransition gloas (hashes gloas) transition
    simpa only [message, held] using builds
  have atNode : ((anchor :: above).map entry).getLast?.map (·.beaconBlockRoot) =
      some node.root := by rw [List.getLast?_map, last]; rfl
  refine ⟨(anchor :: above).map entry, by simp [walked, entry, ← oldest], read, order,
    atNode, fun root => ?_, fun keepHashes => pairs.imp fun _ _ both => both.2 keepHashes⟩
  -- Every known block is at or after the anchor block, the first of the chain.
  have reaches {root : Root} {held : BeaconBlock preset fork}
      (heldFound : store.blocks[root]? = some held) :=
    (getAncestor_full_iff_mem_chainPayloads gloas atNode read order
      (pairs.imp fun _ _ both => both.1)).2 heldFound
        (show anchor.slot ≤ held.slot from oldest ▸ reachable.anchorSlot_le anchorSlot heldFound)
  rw [isAncestor_full_iff gloas]
  refine ⟨?_, fun ⟨_, heldFound, walk⟩ => (reaches heldFound).mp walk⟩
  rintro ⟨payload, mem, rfl⟩
  obtain ⟨held, heldFound, -⟩ := read payload ((chainPayloads_sublist _ _).subset mem)
  exact ⟨held, heldFound, (reaches heldFound).mpr ⟨_, mem, rfl⟩⟩

/-- From Gloas the payloads of full ancestors below a node are verified, even after removals.

The starting node can be full even when the store has yet to verify its payload. -/
theorem
    _root_.EthLib.Consensus.Store.ReachableWithInvalidPayloads.isPayloadVerified_of_isAncestor_full
    {node : ForkChoiceNode} {root : Root}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The anchor block slot does not exceed the anchor state slot.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The handlers may remove invalid payloads between imports.
    (reachable : Store.ReachableWithInvalidPayloads config anchorState anchorBlock store)
    -- The full node of the block at `root` is an ancestor of the node.
    (ancestor : store.isAncestor node { root, payloadStatus := .full } = .ok true)
    -- That ancestor is not the node itself.
    (below : node ≠ { root, payloadStatus := .full }) :
    -- The store has verified the payload of that block.
    store.isPayloadVerified gloas root = true := by
  obtain ⟨_, -, walk⟩ := (isAncestor_full_iff gloas).mp ancestor
  -- A lower node of the walk can be that ancestor, and then its payload must be verified.
  have itself : node = ⟨root, .full⟩ → store.isPayloadVerified gloas root = true :=
    fun same => absurd same below
  clear ancestor below
  generalize reached : (⟨root, .full⟩ : ForkChoiceNode) = target at walk itself
  induction walk using getAncestor_ok_induction with
  | stop node block found le => exact itself rfl
  | step node target block parent found above parentFound lower walk ih =>
    refine ih reached fun same => ?_
    obtain ⟨rfl, full⟩ := ForkChoiceNode.mk.inj (same.trans reached.symm)
    -- The walk never steps down from the anchor block, since no known block is below it.
    have other : block ≠ anchorBlock := fun same =>
      absurd (reachable.anchor_of_known anchorSlot parentFound).1 (UInt64.not_le.mpr (same ▸ lower))
    obtain ⟨held, heldFound, -, ok⟩ := reachable.parent_of_ne_anchor anchorSlot found other
    rw [parentFound, Option.some.injEq] at heldFound
    exact ok gloas (heldFound ▸ full)

/-- From Gloas, a reachable store has verified the payload of each full ancestor below a node.

The node itself is left out: a full node need not have a verified payload.

The anchor block, or a block whose envelope has not arrived, has none. -/
theorem _root_.EthLib.Consensus.Store.Reachable.isPayloadVerified_of_isAncestor_full
    {node : ForkChoiceNode} {root : Root}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The anchor block slot does not exceed the anchor state slot.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store is reachable from the anchor state and anchor block.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The full node of the block at `root` is an ancestor of the node.
    (ancestor : store.isAncestor node { root, payloadStatus := .full } = .ok true)
    -- That ancestor is not the node itself.
    (below : node ≠ { root, payloadStatus := .full }) :
    -- The store has verified the payload of that block.
    store.isPayloadVerified gloas root = true :=
  reachable.reachableWithInvalidPayloads.isPayloadVerified_of_isAncestor_full
    gloas anchorSlot ancestor below

/-! ## The messages in a range answer -/

/-- Every stored envelope names its root and passed, with the checks and engine of its step,
verification on the state still held at that root. -/
theorem _root_.EthLib.Consensus.Store.Reachable.verifyExecutionPayloadEnvelope_of_payload
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The handlers built the store from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- Take a beacon block root and a payload envelope.
    {root : Root} {message : ExecutionPayloadEnvelope preset fork}
    -- The store holds this message at that root.
    (held : (store.payloads gloas)[root]? = some message) :
    -- The message names the root it is held at, even at the anchor.
    message.beaconBlockRoot = root ∧
    -- The store still holds the state that the handler used.
    ∃ state, store.blockStates[root]? = some state ∧
      -- Some signed envelope with this message passed the checks of that handler.
      ∃ checks engine, ∃ signed : SignedExecutionPayloadEnvelope preset fork,
        signed.message = message ∧
        verifyExecutionPayloadEnvelope config checks engine state gloas signed = .ok () := by
  induction reachable with
  | anchor made =>
    obtain ⟨_, -, -, -, fields⟩ := getForkchoiceStore_fields made
    simp [(fields gloas).2.1] at held
  | tick _ ticked ih =>
    rw [onTick_payloads ticked gloas] at held
    rw [(QuietStep.of_onTick ticked).blockStates]
    exact ih held
  | block earlier added ih =>
    rw [onBlock_payloads added gloas] at held
    obtain ⟨named, state, stored, verified⟩ := ih held
    obtain ⟨_, found⟩ := earlier.known_of_blockState stored
    exact ⟨named, state, (onBlock_blockStates_of_found added found).trans stored, verified⟩
  | attestation _ attested ih =>
    rw [onAttestation_payloads attested gloas] at held
    rw [(QuietStep.of_onAttestation attested).blockStates]
    exact ih held
  | attesterSlashing _ slashed ih =>
    rw [onAttesterSlashing_payloads slashed gloas] at held
    rw [(QuietStep.of_onAttesterSlashing slashed).blockStates]
    exact ih held
  | payloadAttestation _ voted ih =>
    obtain ⟨_, _, rfl⟩ := onPayloadAttestationMessage_onlyPtcVotes voted
    exact ih held
  | envelope _ accepted ih =>
    rw [onExecutionPayloadEnvelope_payloads accepted] at held
    rw [(QuietStep.of_onExecutionPayloadEnvelope accepted).blockStates]
    split_ifs at held with same
    · -- At the written root use the new verification, even if the old payload was verified.
      subst root
      cases held
      obtain ⟨state, stored, -, verified, -⟩ := onExecutionPayloadEnvelope_ok accepted
      exact ⟨rfl, state, stored, _, _, _, rfl, verified⟩
    · exact ih held

/-- Each stored message agrees with its block on the four response fields, except at the anchor. -/
theorem _root_.EthLib.Consensus.Store.Reachable.ofBlock_eq_ok_of_payload
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The handlers built the store from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- Take a beacon block root and a payload envelope.
    {root : Root} {message : ExecutionPayloadEnvelope preset fork}
    -- The store holds this message at that root.
    (held : (store.payloads gloas)[root]? = some message) :
    -- The message names the root it is held at, even at the anchor.
    message.beaconBlockRoot = root ∧
    -- The store holds the corresponding block.
    ∃ block, store.blocks[root]? = some block ∧
      -- The anchor has no checked transition in this run.
      (block ≠ anchorBlock →
        -- The block fixes the slot, beacon root and both execution hashes of the message.
        ResponseEnvelope.ofBlock gloas block = .ok
          { slot := message.payload.slotNumber gloas
            beaconBlockRoot := message.beaconBlockRoot
            parentHash := message.payload.parentHash
            blockHash := message.payload.blockHash }) := by
  obtain ⟨named, state, stored, _, _, signed, rfl, verified⟩ :=
    reachable.verifyExecutionPayloadEnvelope_of_payload gloas held
  obtain ⟨block, found⟩ := reachable.known_of_blockState stored
  refine ⟨named, block, found, fun other => ?_⟩
  -- Above the anchor, the state that verified the envelope came from the block transition.
  obtain ⟨_, kept, -, produced⟩ := reachable.blockStatesFromParents found
  rw [stored, Option.some.injEq] at kept
  obtain ⟨_, _, _, _, -, message, -, transition⟩ := produced other
  rw [← message]
  exact ResponseEnvelope.ofBlock_eq_ok_of_verifyExecutionPayloadEnvelope
    (kept ▸ transition) verified

/-- Each envelope served from the selected head has a stored message.

Above the anchor, the envelope agrees with that message. -/
theorem _root_.EthLib.Consensus.Store.Reachable.payloads_of_serveEnvelopesByRange
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The anchor block is no later than the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The handlers built the store from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- Fork choice selects this head.
    {head : ForkChoiceNode} (selected : store.getHead config = .ok head) :
    -- The chain starts at the root of the anchor block.
    ∃ (anchorRoot : Root) (committed : List ResponseEnvelope),
      SszType.hashTreeRoot anchorBlock = .ok anchorRoot ∧
      -- The walk from the head gives the remaining roots in order.
      (anchorRoot :: ·) <$> store.getAncestorRoots head.root anchorRoot =
        .ok (committed.map (·.beaconBlockRoot)) ∧
      -- Each entry reads the block at its root.
      (∀ item ∈ committed, ∃ block, store.blocks[item.beaconBlockRoot]? = some block ∧
        ResponseEnvelope.ofBlock gloas block = .ok item) ∧
      -- Take any range and any earliest available slot.
      ∀ (earliest : Slot) (request : ExecutionPayloadEnvelopesByRangeRequest)
        (answer : List ResponseEnvelope),
        -- The node answers from this chain with the status of the selected head.
        serveEnvelopesByRange config fork
          { earliestAvailableSlot := earliest, committed, headStatus := head.payloadStatus }
          request = .envelopes answer →
        -- Each item belongs to a full node, even if the store also holds skipped payloads.
        ∀ item ∈ answer,
          store.isAncestor head { root := item.beaconBlockRoot, payloadStatus := .full } =
            .ok true ∧
          -- The store holds a message at the root of this item.
          ∃ message, (store.payloads gloas)[item.beaconBlockRoot]? = some message ∧
            -- The message names this beacon block, even at the anchor.
            item.beaconBlockRoot = message.beaconBlockRoot ∧
            -- The anchor itself need not have passed a block transition.
            (anchorBlock.slot < item.slot →
              -- The slot is that of the payload.
              item.slot = message.payload.slotNumber gloas ∧
              -- The parent hash is that of the parent execution block.
              item.parentHash = message.payload.parentHash ∧
              -- The block hash is that of the payload itself.
              item.blockHash = message.payload.blockHash) := by
  obtain ⟨anchorRoot, rooted, -⟩ := reachable.anchor_known
  obtain ⟨_, found⟩ := getHead_known selected
  obtain ⟨committed, walked, read, -, -, full, -⟩ :=
    reachable.getAncestorRoots_committed (node := head) gloas anchorSlot rooted found
  refine ⟨anchorRoot, committed, rooted, walked, read, ?_⟩
  intro earliest request answer served item mem
  have picked := mem_chainPayloads_of_serveEnvelopesByRange served mem
  have ancestor := (full item.beaconBlockRoot).mp ⟨item, picked, rfl⟩
  refine ⟨ancestor, ?_⟩
  -- A full head has its own verification rule, since it has no child on this chain.
  have verified : store.isPayloadVerified gloas item.beaconBlockRoot = true := by
    by_cases same : head = { root := item.beaconBlockRoot, payloadStatus := .full }
    · subst head
      exact isPayloadVerified_of_getHead gloas selected rfl
    exact reachable.isPayloadVerified_of_isAncestor_full gloas anchorSlot ancestor same
  rw [isPayloadVerified, Std.TreeMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists]
    at verified
  obtain ⟨message, held⟩ := verified
  obtain ⟨named, block, known, agrees⟩ := reachable.ofBlock_eq_ok_of_payload gloas held
  refine ⟨message, held, named.symm, fun above => ?_⟩
  obtain ⟨_, lookup, entry⟩ := read item ((chainPayloads_sublist _ _).subset picked)
  rw [known, Option.some.injEq] at lookup
  rw [← lookup] at entry
  -- The slot of the entry rules out the anchor, so the block fixes both sets of fields.
  obtain ⟨_, -, fields⟩ := ResponseEnvelope.ofBlock_eq_ok_iff.mp entry
  have other : block ≠ anchorBlock := fun same => by
    rw [fields, same] at above
    exact UInt64.lt_irrefl _ above
  have eq := Except.ok.inj (entry.symm.trans (agrees other))
  obtain ⟨slot, -, parentHash, blockHash⟩ := ResponseEnvelope.mk.inj eq
  exact ⟨slot, parentHash, blockHash⟩

/-! ## The payload chain of the optimistic store -/

/-- With one more block, a chain keeps the payloads below it, and gains that of a full head.

The new head gives the last block below it the status that its bid builds on. -/
private theorem chainPayloads_concat (status : PayloadStatus) (parent head : ResponseEnvelope) :
    ∀ below : List ResponseEnvelope, chainPayloads status (below ++ [parent, head]) =
      chainPayloads (if head.parentHash = parent.blockHash then .full else .empty)
          (below ++ [parent]) ++
        if status = .full then [head] else []
  | [] => by
    by_cases onParent : head.parentHash = parent.blockHash <;> simp [chainPayloads, onParent]
  | first :: rest => by
    have later := chainPayloads_concat status parent head rest
    cases rest <;> simp only [List.nil_append, List.cons_append, chainPayloads] at later ⊢ <;>
      rw [later] <;> split <;> simp

/-- An optimistic store picks the payloads that are part of a chain it knows, when the bids link.

With no expected hash, the head counts as full.

With an expected hash, the head counts as full exactly when that is the block hash of its bid.

The expected hash decides, since the type lets a bid name one hash as its parent and block hash. -/
theorem payloadsOnChain_eq_chainPayloads {optimistic : OptimisticStore preset fork}
    {below : List ResponseEnvelope} {head : ResponseEnvelope} {expected : Option Hash32}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The optimistic store knows the block of each entry, whose bid has the hashes of the entry.
    (read : ∀ payload ∈ below ++ [head], ∃ block,
      optimistic.blocks[payload.beaconBlockRoot]? = some block ∧
        (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash = payload.parentHash ∧
        (block.body.signedExecutionPayloadBid gloas).message.blockHash = payload.blockHash)
    -- Each bid builds on the payload of the block before it, or on the one that block builds on.
    --
    -- The second bid may name any hash, since no block is below the first.
    (linked : (below ++ [head]).tail.IsChain fun a b =>
      b.parentHash = a.blockHash ∨ b.parentHash = a.parentHash)
    -- When a block is below the head, an expected hash is a hash of the bid of the head.
    --
    -- With any other hash, the optimistic store can miss a payload that is part of the chain.
    (aligned : below ≠ [] → ∀ hash, expected = some hash →
      hash = head.blockHash ∨ hash = head.parentHash) :
    -- The picked roots are those of the payloads that are part of the chain, newest first.
    --
    -- The expected hash gives the head its status.
    optimistic.payloadsOnChain gloas expected ((below ++ [head]).map (·.beaconBlockRoot)).reverse =
      ((chainPayloads (if expected.all (· == head.blockHash) then .full else .empty)
        (below ++ [head])).map (·.beaconBlockRoot)).reverse := by
  induction below using List.reverseRecOn generalizing head expected with
  | nil =>
    obtain ⟨_, found, -, blockHash⟩ := read head (by simp)
    simp only [List.nil_append, List.map_singleton, List.reverse_singleton,
      OptimisticStore.payloadsOnChain, found, blockHash, chainPayloads]
    split <;> simp
  | append_singleton below parent ih =>
    rw [List.append_assoc, List.singleton_append] at read linked ⊢
    obtain ⟨_, found, parentHash, blockHash⟩ := read head (by simp)
    -- Below the head, the store expects the parent hash of the bid of the head.
    have picked := ih (expected := some head.parentHash)
      (fun payload mem => read payload (by simp at mem ⊢; exact mem.imp_right .inl))
      (linked.prefix ⟨[head], by cases below <;> simp⟩)
      (fun nonempty => by
        rw [List.tail_append_of_ne_nil nonempty] at linked
        simpa using (List.isChain_split.mp linked).2)
    have shape : ((below ++ [parent, head]).map (·.beaconBlockRoot)).reverse =
        head.beaconBlockRoot :: ((below ++ [parent]).map (·.beaconBlockRoot)).reverse := by simp
    rw [shape, chainPayloads_concat, OptimisticStore.payloadsOnChain, found]
    simp only [parentHash, blockHash, Option.all_some, beq_iff_eq] at picked ⊢
    split
    · rw [picked]
      simp_all
    · cases expected with
      | none => simp_all
      | some hash =>
        obtain rfl := (aligned (by simp) hash rfl).resolve_left (by simp_all)
        rw [picked]
        simp_all

end EthLib.Consensus.Proofs.ReqResp.EnvelopeServing
