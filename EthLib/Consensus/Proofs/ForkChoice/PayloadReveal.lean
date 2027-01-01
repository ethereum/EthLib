module

public import EthLib.Consensus.Proofs.ForkChoice.Reachable

/-!
# Proofs: when the head extends a revealed payload

These proofs cover the head choice for builder reveal safety in [EIP-7732][eip-7732].

For a block of the previous slot, the payload committee's decision picks the full or the empty node.

At any other slot, the full node wins unless the empty node is heavier.

[eip-7732]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-7732.md#fork-choice
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork}

namespace Store

variable {config : Config} {store : Store preset fork}

variable {tally : Except ForkChoiceError VoteTally}

/-- From Gloas, a full node of the filtered tree has a payload that the store has verified. -/
theorem isPayloadVerified_of_mem_getFilteredNodeTree
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {nodes : List ForkChoiceNode} {root : Root}
    -- The nodes that lead to a viable leaf are `nodes`.
    (tree : store.getFilteredNodeTree config = .ok nodes)
    -- The full node of `root` is among them.
    (fullIn : { root, payloadStatus := .full } ∈ nodes) :
    -- Then the store has verified the payload of the full node.
    store.isPayloadVerified gloas root = true := by
  obtain ⟨-, -, start | ⟨_, -, _, childrenOk, mem⟩⟩ := filterNodeTree_mem tree _ fullIn
  · -- The tree starts at a pending node, not at a full one.
    exact absurd (congrArg ForkChoiceNode.payloadStatus start) (by simp)
  · -- A full child of a node has a payload that the store has verified.
    exact isPayloadVerified_of_mem_getNodeChildren gloas childrenOk mem rfl

/-- A verified payload of the previous slot is extended when it is timely and its data available. -/
theorem shouldExtendPayload_of_timely
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork} {root : Root}
    {block : BeaconBlock preset fork} {next : Slot}
    {timelyVotes availableVotes : Vector (Option Bool) preset.PTC_SIZE.toNat}
    -- The store holds the block `block` at `root`.
    (found : store.blocks[root]? = some block)
    -- The slot after the block is `next`, with no overflow.
    (nextOk : Uint64.addChecked block.slot 1 = .ok next)
    -- The current slot is `next`, so the block is of the previous slot.
    (current : store.getCurrentSlot config = .ok next)
    -- The store has verified the payload of the block.
    (verified : store.isPayloadVerified gloas root = true)
    -- The payload committee of the slot votes on whether the payload came on time.
    (timelyFound : (store.payloadTimelinessVote gloas)[root]? = some timelyVotes)
    -- More than half of the committee must vote that it came on time.
    (timely : ptcThreshold preset < timelyVotes.toList.countP (· == some true))
    -- The committee also votes on whether the blob data of the payload is available.
    (availableFound : (store.payloadDataAvailabilityVote gloas)[root]? = some availableVotes)
    -- More than half must also vote that its blob data is available.
    (available : ptcThreshold preset < availableVotes.toList.countP (· == some true)) :
    -- Then the payload of the block is extended.
    store.shouldExtendPayload config gloas root = .ok true := by
  have onTime : store.payloadTimeliness gloas root true = .ok true := by
    rw [payloadTimeliness_of_verified timelyFound verified]
    simpa [ptcMajority] using timely
  have present : store.payloadDataAvailability gloas root true = .ok true := by
    rw [payloadDataAvailability_of_verified availableFound verified]
    simpa [ptcMajority] using available
  exact shouldExtendPayload_of_votes_or_no_boost found nextOk current verified onTime
    present (.inl rfl)

/-- A head through a block descends from the child chosen at its pending node. -/
private theorem isAncestor_getHead_of_heaviestChild
    -- Each known parent has a lower slot.
    (lower : store.ParentsBelow)
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {root : Root} {block : BeaconBlock preset fork} {status : PayloadStatus}
    {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    -- The store holds the block at this root.
    (found : store.blocks[root]? = some block)
    -- The store computes the filtered tree.
    (tree : store.getFilteredNodeTree config = .ok nodes)
    -- The chosen node is viable.
    (viable : { root, payloadStatus := status } ∈ nodes)
    -- It is the empty or the full node.
    (decided : status ≠ .pending)
    -- The head walk succeeds.
    (headOk : store.getHead config = .ok head)
    -- The head goes through the pending node.
    (through : store.isAncestor head { root } = .ok true)
    -- A successful choice at the pending node gives the specified child.
    (step : ∀ result,
      store.heaviestChild config store.justifiedTally nodes { root } = .ok result →
      result = some { root, payloadStatus := status }) :
    -- The head descends from that child.
    store.isAncestor head { root, payloadStatus := status } = .ok true := by
  have notEmpty : ¬ (.glamsterdam ≤ fork ∧ nodes.isEmpty) :=
    fun empty => List.ne_nil_of_mem viable (List.isEmpty_iff.mp empty.2)
  simp only [getHead, tree, bind, Except.bind, notEmpty, ↓reduceIte] at headOk
  -- The pending node lies between the justified block and the head.
  have below := (isAncestor_iff_of_gloas (lower := lower) (node := ⟨root, .pending⟩) gloas
    found through).mp rfl
  have above : (nodeTree lower).Ancestor
      (ForkChoiceNode.toModel ⟨store.justifiedCheckpoint.root, .pending⟩)
      (ForkChoiceNode.toModel ⟨root, .pending⟩) := by
    apply Models.ForkChoice.BlockTree.payloadTree_ancestor_none_of
    exact filterNodeTree_root_ancestor lower tree ⟨root, status⟩ viable
  -- The walk succeeds from the pending node, so its choice succeeds there too.
  have walk := getHeadFrom_of_visited lower gloas below headOk above
  rw [getHeadFrom] at walk
  obtain ⟨result, picked, rest⟩ := bind_ok_iff.mp walk
  rw [step result picked] at rest
  have rank : store.nodeRank ⟨root, status⟩ < store.nodeRank ⟨root, .pending⟩ := by
    simp [nodeRank, found, decided]
  exact isAncestor_getHeadFrom_of_gloas gloas (by simpa only [rank, dite_true] using rest) found

/-- From Gloas the walk takes the full node of a verified block of the previous slot. -/
private theorem heaviestChild_full
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The given nodes, the root of the block, the block and the next slot.
    {nodes : List ForkChoiceNode} {root : Root} {block : BeaconBlock preset fork} {next : Slot}
    -- The root names the known block `block`.
    (found : store.blocks[root]? = some block)
    -- The slot after the block is `next`, without overflow.
    (nextOk : Uint64.addChecked block.slot 1 = .ok next)
    -- The current slot is `next`, so the block is of the previous slot.
    (current : store.getCurrentSlot config = .ok next)
    -- The store has verified the payload of the block.
    (verified : store.isPayloadVerified gloas root = true)
    -- The payload of the block is to be extended.
    (extend : store.shouldExtendPayload config gloas root = .ok true)
    -- The full node of the block is among the given nodes.
    (fullIn : { root, payloadStatus := .full } ∈ nodes) :
    -- The heaviest child of the pending node of the block is its full node.
    store.heaviestChild config tally nodes { root } =
        .ok (some { root, payloadStatus := .full }) := by
  -- At the next slot, the walk of the fork choice chooses between the empty and the full node.
  by_cases emptyIn : (⟨root, .empty⟩ : ForkChoiceNode) ∈ nodes
  · simpa using heaviestChild_of_previousSlot found nextOk current verified emptyIn fullIn extend
  have fullDecision := isPreviousSlotPayloadDecision_of_previous (status := .full) found nextOk
    current (by decide)
  -- Both nodes weigh nothing in that slot, so a tiebreaker decides between them.
  --
  -- The tiebreaker favours the full node when the payload should be extended.
  have fullWeighed : store.weighNode config tally ⟨root, .full⟩ =
      .ok { node := ⟨root, .full⟩, weight := 0, tiebreaker := 2 } :=
    weighNode_ok_iff.mpr ⟨rfl, getWeight_of_payloadDecision gloas fullDecision, by
      simp [tiebreaker, gloas, getPayloadStatusTiebreaker, fullDecision, extend, bind,
        Except.bind, pure, Except.pure]⟩
  unfold heaviestChild
  rw [getNodeChildren_of_pending gloas rfl]
  simp [verified, emptyIn, fullIn, fullWeighed, bind, Except.bind, pure, Except.pure,
    chooseHeaviest]

/-- From Gloas the walk takes the empty node of a block of the previous slot. -/
private theorem heaviestChild_empty
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The given nodes, the root of the block, the block and the next slot.
    {nodes : List ForkChoiceNode} {root : Root} {block : BeaconBlock preset fork} {next : Slot}
    -- The root names the known block `block`.
    (found : store.blocks[root]? = some block)
    -- The slot after the block is `next`, without overflow.
    (nextOk : Uint64.addChecked block.slot 1 = .ok next)
    -- The current slot is `next`, so the block is of the previous slot.
    (current : store.getCurrentSlot config = .ok next)
    -- The payload of the block is not to be extended.
    (extend : store.shouldExtendPayload config gloas root = .ok false)
    -- The empty node of the block is among the given nodes.
    (emptyIn : { root, payloadStatus := .empty } ∈ nodes) :
    -- The heaviest child of the pending node of the block is its empty node.
    store.heaviestChild config tally nodes { root } =
        .ok (some { root, payloadStatus := .empty }) := by
  by_cases both : store.isPayloadVerified gloas root = true ∧ ⟨root, .full⟩ ∈ nodes
  · simpa using heaviestChild_of_previousSlot found nextOk current both.1 emptyIn both.2 extend
  -- Otherwise the empty node is the only child left to weigh.
  have emptyDecision := isPreviousSlotPayloadDecision_of_previous (status := .empty) found nextOk
    current (by decide)
  have emptyWeighed : store.weighNode config tally ⟨root, .empty⟩ =
      .ok { node := ⟨root, .empty⟩, weight := 0, tiebreaker := 1 } :=
    weighNode_ok_iff.mpr ⟨rfl, getWeight_of_payloadDecision gloas emptyDecision, by
      simp [tiebreaker, gloas, getPayloadStatusTiebreaker, emptyDecision, bind, Except.bind,
        pure, Except.pure]⟩
  have alone : (⟨root, .empty⟩ :: if store.isPayloadVerified gloas root then
      [(⟨root, .full⟩ : ForkChoiceNode)] else []).filter (· ∈ nodes) = [⟨root, .empty⟩] := by
    by_cases verified : store.isPayloadVerified gloas root = true
    · have fullOut : (⟨root, .full⟩ : ForkChoiceNode) ∉ nodes :=
        fun fullIn => both ⟨verified, fullIn⟩
      simp [verified, emptyIn, fullOut]
    · simp [verified, emptyIn]
  unfold heaviestChild
  rw [getNodeChildren_of_pending gloas rfl]
  simp [alone, emptyWeighed, bind, Except.bind, pure, Except.pure, chooseHeaviest]

/-- A head that goes through a block of the previous slot goes through its full node. -/
theorem isAncestor_full_getHead_of_shouldExtendPayload
    -- Each known block sits at a later slot than its known parent.
    (lower : store.ParentsBelow)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork} {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    {root : Root} {block : BeaconBlock preset fork} {next : Slot}
    -- The store holds the block `block` at `root`.
    (found : store.blocks[root]? = some block)
    -- The slot after the block is `next`, with no overflow.
    (nextOk : Uint64.addChecked block.slot 1 = .ok next)
    -- The current slot is `next`, so the block is of the previous slot.
    (current : store.getCurrentSlot config = .ok next)
    -- The payload of the block is extended.
    (extend : store.shouldExtendPayload config gloas root = .ok true)
    -- The nodes that lead to a viable leaf are `nodes`.
    (tree : store.getFilteredNodeTree config = .ok nodes)
    -- The full node is among them, as the walk can only take a node that leads to a viable leaf.
    (fullIn : { root, payloadStatus := .full } ∈ nodes)
    -- The head of the store is `head`.
    (headOk : store.getHead config = .ok head)
    -- The head goes through the block.
    (through : store.isAncestor head { root } = .ok true) :
    -- Then the head goes through the full node of the block.
    store.isAncestor head { root, payloadStatus := .full } = .ok true := by
  have verified := isPayloadVerified_of_mem_getFilteredNodeTree gloas tree fullIn
  exact isAncestor_getHead_of_heaviestChild lower gloas found tree fullIn (by decide) headOk
    through fun _ picked => Except.ok.inj
      (picked.symm.trans (heaviestChild_full found nextOk current verified extend fullIn))

/-- A head that goes through a block of the previous slot goes through its empty node. -/
theorem isAncestor_empty_getHead_of_not_shouldExtendPayload
    -- Each known block sits at a later slot than its known parent.
    (lower : store.ParentsBelow)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork} {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    {root : Root} {block : BeaconBlock preset fork} {next : Slot}
    -- The store holds the block `block` at `root`.
    (found : store.blocks[root]? = some block)
    -- The slot after the block is `next`, with no overflow.
    (nextOk : Uint64.addChecked block.slot 1 = .ok next)
    -- The current slot is `next`; from two slots after the block, votes weigh both nodes.
    (current : store.getCurrentSlot config = .ok next)
    -- The payload of the block must not be extended.
    (extend : store.shouldExtendPayload config gloas root = .ok false)
    -- The nodes that lead to a viable leaf are `nodes`.
    (tree : store.getFilteredNodeTree config = .ok nodes)
    -- The empty node of the block is among them.
    (emptyIn : { root, payloadStatus := .empty } ∈ nodes)
    -- The head of the store is `head`.
    (headOk : store.getHead config = .ok head)
    -- The head goes through the block.
    (through : store.isAncestor head { root } = .ok true) :
    -- Then the head goes through the empty node of the block.
    store.isAncestor head { root, payloadStatus := .empty } = .ok true ∧
      -- Then the head does not go through the full node of the block.
      store.isAncestor head { root, payloadStatus := .full } = .ok false := by
  have known : store.block root = .ok block := block_ok_iff.mpr found
  have empty := isAncestor_getHead_of_heaviestChild lower gloas found tree emptyIn
    (by decide) headOk through fun _ picked =>
      Except.ok.inj (picked.symm.trans (heaviestChild_empty found nextOk current extend emptyIn))
  refine ⟨empty, ?_⟩
  -- Both checks read the same ancestor of the head, which is the empty node.
  simp only [isAncestor, known, gloas, ↓reduceIte, bind, Except.bind] at empty ⊢
  cases walk : store.getAncestor head block.slot with
  | error e => simp [walk] at empty
  | ok ancestor =>
    simp only [walk, pure, Except.pure, Except.ok.injEq] at empty ⊢
    cases status : ancestor.payloadStatus <;> simp_all

open Models.ForkChoice in
/-- A head on a block of the slot means the block builds on the parent node the store extends.

The parent must be of the previous slot and the extended node viable.

Then a block on the other node never has the head's root. -/
theorem extend_eq_parentPayloadStatus_of_getHead
    -- Each known block sits at a later slot than its known parent.
    (lower : store.ParentsBelow)
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The filtered nodes, head, block root, block, parent and payload decision.
    {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    {root : Root} {block parent : BeaconBlock preset fork} {extend : Bool}
    -- The nodes that lead to a viable leaf are `nodes`.
    (tree : store.getFilteredNodeTree config = .ok nodes)
    -- The store holds the block `block` at `root`.
    (found : store.blocks[root]? = some block)
    -- The store holds the parent block.
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    -- `parent` is of the slot immediately before `block`.
    (previous : Uint64.addChecked parent.slot 1 = .ok block.slot)
    -- The current slot is the slot of `block`.
    (current : store.getCurrentSlot config = .ok block.slot)
    -- The store answers `extend` on the payload of the parent.
    (extendOk : store.shouldExtendPayload config gloas block.parentRoot = .ok extend)
    -- The payload node of the parent that the store extends is among the viable nodes.
    (extended : { root := block.parentRoot, payloadStatus := if extend then .full else .empty } ∈
      nodes)
    -- The head is `head`, and its root is `root`.
    (headOk : store.getHead config = .ok head) (same : head.root = root) :
    -- Then `block` builds on the full parent payload exactly when `extend` is true.
    extend = (parentPayloadStatus block parent == .full) := by
  subst same
  -- The head goes through the parent node that the block builds on.
  have down : store.isAncestor head
      { root := block.parentRoot, payloadStatus := parentPayloadStatus block parent } =
      .ok true := by
    apply isAncestor_of_getAncestor (slot := parent.slot)
    have below := lower _ block parent found parentFound
    rw [getAncestor_step found (UInt64.not_le.mpr below) parentFound below]
    exact getAncestor_of_le parentFound (UInt64.le_refl _)
  have through : store.isAncestor head { root := block.parentRoot } = .ok true := by
    simp only [Store.isAncestor, Store.block_ok_iff.mpr parentFound, gloas, ↓reduceIte, bind,
      Except.bind] at down ⊢
    cases walk : store.getAncestor head parent.slot with
    | error e => simp [walk] at down
    | ok ancestor =>
      simp only [walk, pure, Except.pure, Except.ok.injEq] at down ⊢
      simp_all
  have notPending := parentPayloadStatus_ne_pending (block := block) (parent := parent) gloas
  -- The head also goes through the extended node, so that is the node the block builds on.
  cases extend with
  | true =>
    have full := isAncestor_full_getHead_of_shouldExtendPayload lower parentFound previous
      current extendOk tree extended headOk through
    cases status : parentPayloadStatus block parent with
    | full => rfl
    | pending => exact absurd status notPending
    | empty =>
      -- The empty and the full node of the parent are siblings, so the head is not under both.
      have onEmpty := (isAncestor_iff_of_gloas (lower := lower) gloas parentFound
        (status ▸ down)).mp rfl
      have onFull := (isAncestor_iff_of_gloas (lower := lower) gloas parentFound full).mp rfl
      have emptyChild : (nodeTree lower).IsChild (some block.parentRoot, some false)
          (some block.parentRoot, none) := BlockTree.payloadTree_isChild_some.mpr rfl
      exact (emptyChild.disjoint (BlockTree.payloadTree_isChild_some.mpr rfl)
        (by simp) onEmpty onFull).elim
  | false =>
    have notFull := (isAncestor_empty_getHead_of_not_shouldExtendPayload lower parentFound
      previous current extendOk tree extended headOk through).2
    cases status : parentPayloadStatus block parent with
    | empty => rfl
    | pending => exact absurd status notPending
    | full => simp [status ▸ down] at notFull

/-- A timely and available payload is extended by the next head. -/
theorem isAncestor_full_getHead_of_timely
    -- Each known block sits at a later slot than its known parent.
    (lower : store.ParentsBelow)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork} {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    {root : Root} {block : BeaconBlock preset fork} {next : Slot}
    {timelyVotes availableVotes : Vector (Option Bool) preset.PTC_SIZE.toNat}
    -- The store holds the block `block` at `root`.
    (found : store.blocks[root]? = some block)
    -- The slot after the block is `next`, with no overflow.
    (nextOk : Uint64.addChecked block.slot 1 = .ok next)
    -- The current slot is `next`, so the block is of the previous slot.
    (current : store.getCurrentSlot config = .ok next)
    -- The store holds the timeliness votes `timelyVotes` of the payload committee for the block.
    (timelyFound : (store.payloadTimelinessVote gloas)[root]? = some timelyVotes)
    -- More than half of its payload committee voted that the payload came on time.
    (timely : ptcThreshold preset < timelyVotes.toList.countP (· == some true))
    -- The store holds the data availability votes `availableVotes` for the block.
    (availableFound : (store.payloadDataAvailabilityVote gloas)[root]? = some availableVotes)
    -- More than half voted that its blob data is available.
    (available : ptcThreshold preset < availableVotes.toList.countP (· == some true))
    -- The nodes that lead to a viable leaf are `nodes`.
    (tree : store.getFilteredNodeTree config = .ok nodes)
    -- The full node of the block is among them.
    (fullIn : { root, payloadStatus := .full } ∈ nodes)
    -- The head of the store is `head`.
    (headOk : store.getHead config = .ok head)
    -- The head goes through the block.
    (through : store.isAncestor head { root } = .ok true) :
    -- Then the head goes through the full node of the block.
    store.isAncestor head { root, payloadStatus := .full } = .ok true :=
  isAncestor_full_getHead_of_shouldExtendPayload lower found nextOk current
    (shouldExtendPayload_of_timely found nextOk current
      (isPayloadVerified_of_mem_getFilteredNodeTree gloas tree fullIn) timelyFound timely
      availableFound available) tree fullIn headOk through

/-- A timely and available payload is extended by the next head, in a store the handlers build. -/
theorem Reachable.isAncestor_full_getHead_of_timely
    -- The anchor state and the anchor block.
    {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork}
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Reachable config anchorState anchorBlock store)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The parent root of the anchor block names no known block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The viable nodes, the head, the root of the block, the block and the next slot.
    {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    {root : Root} {block : BeaconBlock preset fork} {next : Slot}
    -- The two votes of the payload committee.
    {timelyVotes availableVotes : Vector (Option Bool) preset.PTC_SIZE.toNat}
    -- The root names the known block `block`.
    (found : store.blocks[root]? = some block)
    -- The slot after the block is `next`, without overflow.
    (nextOk : Uint64.addChecked block.slot 1 = .ok next)
    -- The current slot is `next`, so the block is of the previous slot.
    (current : store.getCurrentSlot config = .ok next)
    -- The payload committee voted on whether the payload came on time.
    (timelyFound : (store.payloadTimelinessVote gloas)[root]? = some timelyVotes)
    -- More than half of the committee voted that the payload came on time.
    (timely : ptcThreshold preset < timelyVotes.toList.countP (· == some true))
    -- The committee voted on whether the blob data of the payload is available.
    (availableFound : (store.payloadDataAvailabilityVote gloas)[root]? = some availableVotes)
    -- More than half voted that its blob data is available.
    (available : ptcThreshold preset < availableVotes.toList.countP (· == some true))
    -- The viable nodes are `nodes`.
    (tree : store.getFilteredNodeTree config = .ok nodes)
    -- The full node of the block is among the viable nodes.
    (fullIn : { root, payloadStatus := .full } ∈ nodes)
    -- The head of the store is `head`.
    (headOk : store.getHead config = .ok head)
    -- The head goes through the block.
    (through : store.isAncestor head { root } = .ok true) :
    -- Then the head goes through the full node of the block.
    store.isAncestor head { root, payloadStatus := .full } = .ok true :=
  Store.isAncestor_full_getHead_of_timely (reachable.parentsBelow anchorSlot unknown) found nextOk
    current timelyFound timely availableFound available tree fullIn headOk through

open Models.ForkChoice in
/-- Except in the slot after the block, the head takes the full node unless empty is heavier. -/
theorem isAncestor_full_getHead_of_empty_weight_le
    -- Each known parent has a lower slot.
    (lower : store.ParentsBelow)
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {root : Root} {block : BeaconBlock preset fork} {next slot : Slot}
    -- The store holds the block at this root.
    (found : store.blocks[root]? = some block)
    -- The slot after the block is `next`.
    (nextOk : Uint64.addChecked block.slot 1 = .ok next)
    -- The store is at slot `slot`.
    (current : store.getCurrentSlot config = .ok slot)
    -- The store is not at the slot after the block.
    (notNext : next ≠ slot)
    {state : BeaconState preset fork} {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    -- The justified state supplies the voters and their balances.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- The store computes the filtered tree.
    (tree : store.getFilteredNodeTree config = .ok nodes)
    -- The full node is viable.
    (fullIn : { root, payloadStatus := .full } ∈ nodes)
    -- If viable, the empty node weighs at most the full node, including the applicable boost.
    (margin : { root, payloadStatus := .empty } ∈ nodes →
      let w := weight (voters state).insertNone
        (boostStake (balanceAt state) (store.boostScoreOfGloas config gloas))
        ((nodeView lower nodes).withBoost (store.boostedNode config gloas))
      w (some root, some false) ≤ w (some root, some true))
    -- The head walk succeeds.
    (headOk : store.getHead config = .ok head)
    -- The head goes through the block.
    (through : store.isAncestor head { root } = .ok true) :
    -- The head goes through the full node.
    store.isAncestor head { root, payloadStatus := .full } = .ok true := by
  refine isAncestor_getHead_of_heaviestChild lower gloas found tree fullIn (by decide)
    headOk through ?_
  intro result picked
  have verified := isPayloadVerified_of_mem_getFilteredNodeTree gloas tree fullIn
  obtain ⟨children, weighted, read, weighed, rfl⟩ := heaviestChild_eq picked
  rw [getNodeChildren_of_pending gloas rfl, Except.ok.injEq] at read
  subst children
  by_cases emptyIn : (⟨root, .empty⟩ : ForkChoiceNode) ∈ nodes
  · simp only [verified, ite_true, List.filter_cons, emptyIn, fullIn, decide_true,
      List.filter_nil, List.mapM_cons, List.mapM_nil, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at weighed
    obtain ⟨x, xOk, _, ⟨y, yOk, _, rfl, rfl⟩, rfl⟩ := weighed
    obtain ⟨xn, xWeight, xTie⟩ := weighNode_ok_iff.mp xOk
    obtain ⟨yn, yWeight, yTie⟩ := weighNode_ok_iff.mp yOk
    -- Neither node is a payload decision of the previous slot.
    have older (status : PayloadStatus) :
        store.isPreviousSlotPayloadDecision config ⟨root, status⟩ = .ok false := by
      obtain ⟨fits, sum⟩ := Uint64.addChecked_ok_iff.mp nextOk
      rw [UInt64.toNat_one] at fits sum
      exact isPreviousSlotPayloadDecision_eq_false found current fits
        (.inr (sum ▸ fun eq => notNext (UInt64.toNat_inj.mp eq)))
    have tallied := justifiedTally_of_state stateOk
    have le : x.weight.toNat ≤ y.weight.toNat := by
      rw [getWeight_eq_weight_withBoost_of_gloas (lower := lower) gloas (older .empty) tallied
            found nodes xWeight,
          getWeight_eq_weight_withBoost_of_gloas (lower := lower) gloas (older .full) tallied
            found nodes yWeight]
      exact margin emptyIn
    -- With the same root and equal weights, the full status outranks the empty one.
    have beats : compareWeighted x y = .lt := by
      refine compareWeighted_eq_lt (Prod.Lex.toLex_lt_toLex.mpr ?_)
      rcases Nat.lt_or_eq_of_le le with lt | eq
      · exact .inl lt
      simp only [tiebreaker, gloas, ↓reduceDIte, getPayloadStatusTiebreaker_of_not_decision
        (older _), Except.ok.injEq] at xTie yTie
      refine .inr ⟨eq, Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨?_, ?_⟩)⟩
      · simp [xn, yn]
      · simp [← xTie, ← yTie, PayloadStatus.code]
    simp [chooseHeaviest, heavier, beats, yn]
  · -- The full node is the only viable child.
    simp only [verified, List.filter_cons, emptyIn, fullIn, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.mapM_cons, List.mapM_nil,
      bind_ok_iff, pure, Except.pure, Except.ok.injEq] at weighed
    obtain ⟨y, yOk, _, rfl, rfl⟩ := weighed
    exact congrArg some (weighNode_ok_iff.mp yOk).1

open Models Models.ForkChoice in
/-- Except in the slot after the block, full wins if its backers cover the boosted empty weight. -/
theorem isAncestor_full_getHead_of_backers
    -- Each known parent has a lower slot.
    (lower : store.ParentsBelow)
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {root : Root} {block : BeaconBlock preset fork} {next slot : Slot}
    -- The store holds the block at this root.
    (found : store.blocks[root]? = some block)
    -- The slot after the block is `next`.
    (nextOk : Uint64.addChecked block.slot 1 = .ok next)
    -- The store is at slot `slot`.
    (current : store.getCurrentSlot config = .ok slot)
    -- The store is not at the slot after the block.
    (notNext : next ≠ slot)
    {state : BeaconState preset fork} {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    -- The justified state supplies the voters and their balances.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- The store computes the filtered tree.
    (tree : store.getFilteredNodeTree config = .ok nodes)
    -- The full node is viable.
    (fullIn : { root, payloadStatus := .full } ∈ nodes)
    {backers : Finset ValidatorIndex}
    -- The backers are active and unslashed in the justified state.
    (active : backers.image UInt64.toNat ⊆ voters state)
    -- Each backer supports the full node.
    (support : ∀ w ∈ backers, store.latestNode w = some (some root, some true))
    -- Their stake covers the weight of the empty node if viable, including its boost.
    (margin : { root, payloadStatus := .empty } ∈ nodes →
      weight (voters state).insertNone
        (boostStake (balanceAt state) (store.boostScoreOfGloas config gloas))
        ((nodeView lower nodes).withBoost (store.boostedNode config gloas))
        (some root, some false) ≤ stake (balanceAt state) (backers.image UInt64.toNat))
    -- The head walk succeeds.
    (headOk : store.getHead config = .ok head)
    -- The head goes through the pending node.
    (through : store.isAncestor head { root } = .ok true) :
    -- The head goes through the full node.
    store.isAncestor head { root, payloadStatus := .full } = .ok true := by
  classical
  refine isAncestor_full_getHead_of_empty_weight_le lower gloas found nextOk current notNext
    stateOk tree fullIn ?_ headOk through
  intro emptyIn
  refine (margin emptyIn).trans ?_
  -- Count the backers alone, even if the full node also gets a boost.
  rw [weight_withBoost]
  refine Nat.le_trans ?_ (Nat.le_add_right _ _)
  apply stake_mono
  intro j member
  refine Finset.mem_filter.mpr ⟨active member, (some root, some true), ?_, .refl _⟩
  show store.latestNode j.toUInt64 = _
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp member
  rw [show w.toNat.toUInt64 = w from UInt64.ofNat_toNat]
  exact support w hw

end Store

end EthLib.Consensus
