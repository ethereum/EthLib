module

public import EthLib.Consensus.ForkChoice.OptimisticSync
public import EthLib.Consensus.Proofs.ReqResp.EnvelopeServing
public import EthLib.Consensus.Proofs.ReqResp.ServingReachable
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import EthLib.Consensus.Proofs.ReqResp.ResponseReads

/-!
# Proofs: the payloads of a chain in a reachable fork-choice store

From Gloas, the blocks from the anchor to a fork choice node give a list to serve envelopes from.

The anchor state must not be before the anchor block.

The payloads that are part of the chain are those of the full ancestors, verified below the node.

The bids of the list link if the anchor state names hashes of the bid of the anchor block.

An optimistic store with these blocks picks the same payloads if the bids and expected hash link.
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.ReqResp.EnvelopeServing

open EthLib EthLib.Base EthLib.Consensus EthLib.Consensus.Store EthLib.Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset}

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
      (∀ payload ∈ first :: rest, ∃ block : BeaconBlock preset fork,
        store.blocks[payload.beaconBlockRoot]? = some ⟨fork, block⟩ ∧
          ResponseEnvelope.ofBlock gloas block = .ok payload) →
      -- The slots increase along the blocks.
      (first :: rest).Pairwise (fun a b => a.slot < b.slot) →
      -- Each block is the parent of the block after it.
      (first :: rest).IsChain (fun a b => ∀ block : BeaconBlock preset fork,
        store.blocks[b.beaconBlockRoot]? = some ⟨fork, block⟩ →
          block.parentRoot = a.beaconBlockRoot) →
      -- The walk to the slot of the first block reaches that block, with some status.
      (∃ status, store.getAncestor fork node first.slot =
        .ok { root := first.beaconBlockRoot, payloadStatus := status }) ∧
      -- Take any known block that is not before the first block.
      ∀ {root : Root} {block : BeaconBlock preset fork}, store.blocks[root]? = some ⟨fork, block⟩ →
        first.slot ≤ block.slot →
        -- The walk reaches that block as full exactly when its payload is part of the chain.
        (store.getAncestor fork node block.slot = .ok { root, payloadStatus := .full } ↔
          ∃ payload ∈ chainPayloads node.payloadStatus (first :: rest),
            payload.beaconBlockRoot = root)
  | first, [], last, read, _, _ => by
    obtain ⟨firstBlock, found, readOk⟩ := read first List.mem_cons_self
    obtain ⟨_, -, same⟩ := ResponseEnvelope.ofBlock_eq_ok_iff.mp readOk
    have atRoot : first.beaconBlockRoot = node.root := by simpa using last
    -- The block of the node is at that slot or below, so the walk stops at the node itself.
    have stop {slot : Slot} (above : first.slot ≤ slot) :
        store.getAncestor fork node slot = .ok node :=
      getAncestor_of_le (block := ⟨fork, firstBlock⟩) (atRoot ▸ found)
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
        store.getAncestor fork node slot =
          .ok ⟨firstRoot, parentPayloadStatus fork ⟨fork, nextBlock⟩ ⟨fork, firstBlock⟩⟩ := by
      have parentFound := parent nextBlock nextFound ▸ firstFound
      rw [getAncestor_trans (UInt64.le_of_lt below) reached,
        getAncestor_step (block := ⟨fork, nextBlock⟩) (parent := ⟨fork, firstBlock⟩) nextFound
          (UInt64.not_le.mpr below) parentFound above,
        ForkedBeaconBlock.parentRoot_mk, getAncestor_of_le parentFound atLeast,
        parent nextBlock nextFound]
    refine ⟨⟨_, walk (UInt64.le_refl _) above⟩, fun {root block} found atLeast => ?_⟩
    by_cases fromNext : nextBlock.slot ≤ block.slot
    · -- The first block is below that slot, so it is another block.
      have differs : firstRoot ≠ root := fun same => by
        rw [← same, firstFound, Option.some.injEq] at found
        cases found
        exact UInt64.not_le.mpr above fromNext
      rw [later found fromNext, chainPayloads]
      split <;> simp [differs]
    · -- Each later payload is at the slot of its block, which is not below the next block.
      have notLater {payload : ResponseEnvelope} (mem : payload ∈ chainPayloads
          node.payloadStatus (_ :: rest)) : payload.beaconBlockRoot ≠ root := fun atRoot => by
        have inRest := (chainPayloads_sublist _ _).subset mem
        obtain ⟨held, heldFound, heldRead⟩ := read payload (List.mem_cons_of_mem _ inRest)
        obtain ⟨_, -, same⟩ := ResponseEnvelope.ofBlock_eq_ok_iff.mp heldRead
        rw [atRoot, found, Option.some.injEq] at heldFound
        cases heldFound
        have slot : payload.slot = block.slot :=
          congrArg ResponseEnvelope.slot same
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
theorem _root_.EthLib.Consensus.Store.ReachableAt.getAncestorRoots_committed
    {node : ForkChoiceNode}
    {anchorRoot : Root} {block : BeaconBlock preset fork}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The anchor block slot does not exceed the anchor state slot.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store is reachable from the anchor state and anchor block.
    (reachable : Store.ReachableAt config anchorState anchorBlock store)
    -- The anchor block hashes to `anchorRoot`.
    (anchorRooted : SszType.hashTreeRoot anchorBlock = .ok anchorRoot)
    -- The store knows the block of the node.
    (found : store.blocks[node.root]? = some ⟨fork, block⟩) :
    -- The walk from the node back to the anchor block, with the anchor in front, lists the roots.
    ∃ committed : List ResponseEnvelope,
      (anchorRoot :: ·) <$> store.getAncestorRoots node.root anchorRoot =
        .ok (committed.map (·.beaconBlockRoot)) ∧
      -- Each entry has what the known block at its root fixes of its envelope.
      (∀ payload ∈ committed, ∃ block : BeaconBlock preset fork,
        store.blocks[payload.beaconBlockRoot]? = some ⟨fork, block⟩ ∧
          ResponseEnvelope.ofBlock gloas block = .ok payload) ∧
      -- The slots increase along the blocks.
      committed.Pairwise (fun a b => a.slot < b.slot) ∧
      -- The last entry is that of the block of the node.
      committed.getLast?.map (·.beaconBlockRoot) = some node.root ∧
      -- A payload is part of the chain exactly when its block is a full ancestor of the node.
      (∀ root, (∃ payload ∈ chainPayloads node.payloadStatus committed,
          payload.beaconBlockRoot = root) ↔
        store.isAncestor fork node { root, payloadStatus := .full } = .ok true) ∧
      -- The bids link when each state of the store names hashes of the bid of its block.
      --
      -- A reachable store has this property when the anchor state has it for the anchor block.
      --
      -- Unlike the linked-bids invariant, it needs no premise on the parent root of the anchor.
      (store.StatesKeepBidHashes fork →
        -- Each bid builds on the payload of the block before, or on the one that block builds on.
        committed.IsChain fun a b => b.parentHash = a.blockHash ∨ b.parentHash = a.parentHash) := by
  obtain ⟨above, walked, elems, links, ascending, last⟩ :=
    reachable.getAncestorRoots_chain anchorSlot anchorRooted found
  generalize oldest : ResponseBlock.mk anchorBlock.slot anchorBlock.parentRoot anchorRoot = anchor
    at links ascending last
  -- The block at the root of each element of the chain.
  let value : ResponseBlock → BeaconBlock preset fork := fun b =>
    match store.blockAt fork b.root with
    | .ok held => held
    | .error _ => block
  have known : ∀ b ∈ anchor :: above, store.blocks[b.root]? = some ⟨fork, value b⟩ ∧
      SszType.hashTreeRoot (value b) = .ok b.root ∧ b.slot = (value b).slot ∧
      b.parentRoot = (value b).parentRoot := by
    intro b mem
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨root, hashed, kept⟩ := reachable.anchor_known
      obtain rfl : root = anchorRoot := Except.ok.inj (hashed.symm.trans anchorRooted)
      subst oldest
      simp [value, blockAt_ok_iff.mpr kept, kept, hashed]
    · obtain ⟨held, heldOk, hashed, slot, parentRoot⟩ := elems b mem
      simp [value, heldOk, blockAt_ok_iff.mp heldOk, hashed, slot, parentRoot]
  -- What that block fixes of its envelope.
  let entry : ResponseBlock → ResponseEnvelope := fun b =>
    { slot := b.slot
      beaconBlockRoot := b.root
      parentHash := ((value b).body.signedExecutionPayloadBid gloas).message.parentBlockHash
      blockHash := ((value b).body.signedExecutionPayloadBid gloas).message.blockHash }
  have read : ∀ payload ∈ (anchor :: above).map entry, ∃ block : BeaconBlock preset fork,
      store.blocks[payload.beaconBlockRoot]? = some ⟨fork, block⟩ ∧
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
      (∀ block : BeaconBlock preset fork, store.blocks[b.beaconBlockRoot]? = some ⟨fork, block⟩ →
        block.parentRoot = a.beaconBlockRoot) ∧
      (store.StatesKeepBidHashes fork →
        b.parentHash = a.blockHash ∨ b.parentHash = a.parentHash) := by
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
    simp only [List.getElem_map, entry, blockFound, Option.some.injEq, Forked.mk.injEq, heq_eq_eq,
      true_and, forall_eq', ← parentRoot]
    -- That state names hashes of the bid of the parent, and the block builds on one of them.
    intro keepHashes
    obtain ⟨_, held, hashes⟩ := keepHashes parentState
    rw [← parentRoot, parentFound, Option.some.injEq] at held
    cases held
    have builds := bidParentHash_of_stateTransition gloas (hashes gloas) transition
    simpa only [message] using builds
  have atNode : ((anchor :: above).map entry).getLast?.map (·.beaconBlockRoot) =
      some node.root := by rw [List.getLast?_map, last]; rfl
  refine ⟨(anchor :: above).map entry, by simp [walked, entry, ← oldest], read, order,
    atNode, fun root => ?_, fun keepHashes => pairs.imp fun _ _ both => both.2 keepHashes⟩
  -- Every known block is at or after the anchor block, the first of the chain.
  have reaches {root : Root} {held : BeaconBlock preset fork}
      (heldFound : store.blocks[root]? = some ⟨fork, held⟩) :=
    (getAncestor_full_iff_mem_chainPayloads gloas atNode read order
      (pairs.imp fun _ _ both => both.1)).2 heldFound
        (show anchor.slot ≤ held.slot from oldest ▸ reachable.anchorSlot_le anchorSlot heldFound)
  rw [isAncestor_full_iff gloas]
  refine ⟨?_, fun ⟨_, heldFound, walk⟩ => ?_⟩
  · rintro ⟨payload, mem, rfl⟩
    obtain ⟨held, heldFound, -⟩ := read payload ((chainPayloads_sublist _ _).subset mem)
    exact ⟨⟨fork, held⟩, heldFound, (reaches heldFound).mpr ⟨_, mem, rfl⟩⟩
  · -- Each block of a reachable store is of the fork of the anchor.
    obtain ⟨held, rfl⟩ := reachable.block_of_fork heldFound
    exact (reaches heldFound).mp walk

/-- From Gloas, a reachable store has verified the payload of each full ancestor below a node.

The node itself is left out: a full node need not have a verified payload.

The anchor block, or a block whose envelope has not arrived, has none. -/
theorem _root_.EthLib.Consensus.Store.ReachableAt.isPayloadVerified_of_isAncestor_full
    {node : ForkChoiceNode} {root : Root}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The anchor block slot does not exceed the anchor state slot.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store is reachable from the anchor state and anchor block.
    (reachable : Store.ReachableAt config anchorState anchorBlock store)
    -- The full node of the block at `root` is an ancestor of the node.
    (ancestor : store.isAncestor fork node { root, payloadStatus := .full } = .ok true)
    -- That ancestor is not the node itself.
    (below : node ≠ { root, payloadStatus := .full }) :
    -- The store has verified the payload of that block.
    store.isPayloadVerified root = true := by
  obtain ⟨_, -, walk⟩ := (isAncestor_full_iff gloas).mp ancestor
  -- A lower node of the walk can be that ancestor, and then its payload must be verified.
  have itself : node = ⟨root, .full⟩ → store.isPayloadVerified root = true :=
    fun same => absurd same below
  clear ancestor below
  generalize reached : (⟨root, .full⟩ : ForkChoiceNode) = target at walk itself
  induction walk using getAncestor_ok_induction with
  | stop node block found le => exact itself rfl
  | step node target block parent found above parentFound lower walk ih =>
    refine ih reached fun same => ?_
    obtain ⟨rfl, full⟩ := ForkChoiceNode.mk.inj (same.trans reached.symm)
    -- The walk never steps down from the anchor block, since no known block is below it.
    rcases reachable.anchor_or_parentVerified gloas _ _ found with rfl | ⟨held, heldFound, ok⟩
    · exact absurd (reachable.anchorSlot_le anchorSlot parentFound) (UInt64.not_le.mpr lower)
    · rw [parentFound, Option.some.injEq] at heldFound
      exact ok (heldFound ▸ full)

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
