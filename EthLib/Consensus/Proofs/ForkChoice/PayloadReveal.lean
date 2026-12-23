module

public import EthLib.Consensus.Proofs.ForkChoice.Reachable

/-!
# Proofs: a timely payload is extended by the next head

From Gloas a builder reveals its payload after its block.

A payload that is not extended leaves the next head on the empty node.

The source is [EIP-7732][eip-7732], fork choice.

[eip-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork}

namespace Store

variable {config : Config} {store : Store preset}

variable {tally : Except ForkChoiceError VoteTally}

/-- From Gloas, a full node of the filtered tree has a payload that the store has verified. -/
theorem isPayloadVerified_of_mem_getFilteredNodeTree
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {nodes : List ForkChoiceNode} {root : Root}
    -- The nodes that lead to a viable leaf are `nodes`.
    (tree : store.getFilteredNodeTree config fork = .ok nodes)
    -- The full node of `root` is among them.
    (fullIn : { root, payloadStatus := .full } ∈ nodes) :
    -- Then the store has verified the payload of the full node.
    store.isPayloadVerified root = true := by
  obtain ⟨-, -, start | ⟨_, -, _, childrenOk, mem⟩⟩ := filterNodeTree_mem tree _ fullIn
  · -- The tree starts at a pending node, not at a full one.
    exact absurd (congrArg ForkChoiceNode.payloadStatus start) (by simp)
  · -- A full child of a node has a payload that the store has verified.
    exact isPayloadVerified_of_mem_getNodeChildren gloas childrenOk mem rfl

/-- A verified payload of the previous slot is extended when it is timely and its data available. -/
theorem shouldExtendPayload_of_timely {root : Root}
    {block : ForkedBeaconBlock preset} {next : Slot}
    {timelyVotes availableVotes : Array (Option Bool)}
    -- The store holds the block `block` at `root`.
    (found : store.blocks[root]? = some block)
    -- The slot after the block is `next`, with no overflow.
    (nextOk : Uint64.addChecked block.slot 1 = .ok next)
    -- The current slot is `next`, so the block is of the previous slot.
    (current : store.getCurrentSlot config = .ok next)
    -- The store has verified the payload of the block.
    (verified : store.isPayloadVerified root = true)
    -- The payload committee of the slot votes on whether the payload came on time.
    (timelyFound : store.payloadTimelinessVote[root]? = some timelyVotes)
    -- More than half of the entries of its votes must say that it came on time.
    (timely : timelyVotes.size / 2 < timelyVotes.toList.countP (· == some true))
    -- The committee also votes on whether the blob data of the payload is available.
    (availableFound : store.payloadDataAvailabilityVote[root]? = some availableVotes)
    -- More than half of the entries of the other votes must say that its blob data is available.
    (available : availableVotes.size / 2 < availableVotes.toList.countP (· == some true)) :
    -- Then the payload of the block is extended.
    store.shouldExtendPayload config fork root = .ok true := by
  have onTime : store.payloadTimeliness root true = .ok true := by
    rw [payloadTimeliness_of_verified timelyFound verified]
    simpa [ptcMajority, PAYLOAD_TIMELY_THRESHOLD_DENOMINATOR] using timely
  have present : store.payloadDataAvailability root true = .ok true := by
    rw [payloadDataAvailability_of_verified availableFound verified]
    simpa [ptcMajority, DATA_AVAILABILITY_THRESHOLD_DENOMINATOR] using available
  exact shouldExtendPayload_of_votes_or_no_boost found nextOk current verified onTime
    present (.inl rfl)

/-- From Gloas a walk from above the pending node of a block ends as the walk from its next node. -/
private theorem getHeadFrom_decided
    -- Each known block sits at a later slot than its known parent.
    (lower : store.ParentsBelow)
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The given nodes, the root of the block, a payload status and the end of the walk.
    {nodes : List ForkChoiceNode} {root : Root} {status : PayloadStatus} {head : ForkChoiceNode}
    -- The walk steps from the pending node of the block to its node of status `status`.
    (step :
      store.heaviestChild config fork tally nodes { root } =
        .ok (some { root, payloadStatus := status }))
    -- That node has a lower rank than the pending node.
    (rank : store.nodeRank { root, payloadStatus := status } < store.nodeRank { root })
    -- The end of the walk is the pending node of the block or descends from it.
    (below : (nodeTree lower fork).Ancestor (ForkChoiceNode.toModel { root })
      head.toModel) :
    -- Take any start whose walk ends at `head`.
    ∀ {start : ForkChoiceNode}, store.getHeadFrom config fork tally nodes start = .ok head →
      -- The start is the pending node of the block or one of its ancestors.
      (nodeTree lower fork).Ancestor start.toModel (ForkChoiceNode.toModel { root }) →
      -- Then the walk from the node of status `status` also ends at `head`.
      store.getHeadFrom config fork tally nodes { root, payloadStatus := status } = .ok head := by
  intro start walk above
  have walk := getHeadFrom_of_visited lower gloas below walk above
  rw [getHeadFrom, step] at walk
  simpa only [bind, Except.bind, rank, dite_true] using walk

/-- From Gloas the walk takes the full node of a verified block of the previous slot. -/
private theorem heaviestChild_full
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The given nodes, the root of the block, the block and the next slot.
    {nodes : List ForkChoiceNode} {root : Root} {block : ForkedBeaconBlock preset} {next : Slot}
    -- The root names the known block `block`.
    (found : store.blocks[root]? = some block)
    -- The slot after the block is `next`, without overflow.
    (nextOk : Uint64.addChecked block.slot 1 = .ok next)
    -- The current slot is `next`, so the block is of the previous slot.
    (current : store.getCurrentSlot config = .ok next)
    -- The store has verified the payload of the block.
    (verified : store.isPayloadVerified root = true)
    -- The payload of the block is to be extended.
    (extend : store.shouldExtendPayload config fork root = .ok true)
    -- The full node of the block is among the given nodes.
    (fullIn : { root, payloadStatus := .full } ∈ nodes) :
    -- The heaviest child of the pending node of the block is its full node.
    store.heaviestChild config fork tally nodes { root } =
      .ok (some { root, payloadStatus := .full }) := by
  -- At the next slot, the walk of the fork choice chooses between the empty and the full node.
  by_cases emptyIn : (⟨root, .empty⟩ : ForkChoiceNode) ∈ nodes
  · simpa using heaviestChild_of_previousSlot (gloas := gloas) found nextOk current verified
      emptyIn fullIn extend
  have fullDecision := isPreviousSlotPayloadDecision_of_previous (status := .full) found nextOk
    current (by decide)
  -- Both nodes weigh nothing in that slot, so a tiebreaker decides between them.
  --
  -- The tiebreaker favours the full node when the payload should be extended.
  have fullWeighed : store.weighNode config fork tally ⟨root, .full⟩ =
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
    (gloas : .glamsterdam ≤ fork)
    -- The given nodes, the root of the block, the block and the next slot.
    {nodes : List ForkChoiceNode} {root : Root} {block : ForkedBeaconBlock preset} {next : Slot}
    -- The root names the known block `block`.
    (found : store.blocks[root]? = some block)
    -- The slot after the block is `next`, without overflow.
    (nextOk : Uint64.addChecked block.slot 1 = .ok next)
    -- The current slot is `next`, so the block is of the previous slot.
    (current : store.getCurrentSlot config = .ok next)
    -- The payload of the block is not to be extended.
    (extend : store.shouldExtendPayload config fork root = .ok false)
    -- The empty node of the block is among the given nodes.
    (emptyIn : { root, payloadStatus := .empty } ∈ nodes) :
    -- The heaviest child of the pending node of the block is its empty node.
    store.heaviestChild config fork tally nodes ⟨root, .pending⟩ = .ok (some ⟨root, .empty⟩) := by
  by_cases both : store.isPayloadVerified root = true ∧ ⟨root, .full⟩ ∈ nodes
  · simpa using heaviestChild_of_previousSlot (gloas := gloas) found nextOk current both.1
      emptyIn both.2 extend
  -- Otherwise the empty node is the only child left to weigh.
  have emptyDecision := isPreviousSlotPayloadDecision_of_previous (status := .empty) found nextOk
    current (by decide)
  have emptyWeighed : store.weighNode config fork tally ⟨root, .empty⟩ =
      .ok { node := ⟨root, .empty⟩, weight := 0, tiebreaker := 1 } :=
    weighNode_ok_iff.mpr ⟨rfl, getWeight_of_payloadDecision gloas emptyDecision, by
      simp [tiebreaker, gloas, getPayloadStatusTiebreaker, emptyDecision, bind, Except.bind,
        pure, Except.pure]⟩
  have alone : (⟨root, .empty⟩ :: if store.isPayloadVerified root then
      [(⟨root, .full⟩ : ForkChoiceNode)] else []).filter (· ∈ nodes) = [⟨root, .empty⟩] := by
    by_cases verified : store.isPayloadVerified root = true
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
    (gloas : .glamsterdam ≤ fork) {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    {root : Root} {block : ForkedBeaconBlock preset} {next : Slot}
    -- The store holds the block `block` at `root`.
    (found : store.blocks[root]? = some block)
    -- The slot after the block is `next`, with no overflow.
    (nextOk : Uint64.addChecked block.slot 1 = .ok next)
    -- The current slot is `next`, so the block is of the previous slot.
    (current : store.getCurrentSlot config = .ok next)
    -- The payload of the block is extended.
    (extend : store.shouldExtendPayload config fork root = .ok true)
    -- The nodes that lead to a viable leaf are `nodes`.
    (tree : store.getFilteredNodeTree config fork = .ok nodes)
    -- The full node is among them, as the walk can only take a node that leads to a viable leaf.
    (fullIn : { root, payloadStatus := .full } ∈ nodes)
    -- The head of the store is `head`.
    (headOk : store.getHead config fork = .ok head)
    -- The head goes through the block.
    (through : store.isAncestor fork head { root } = .ok true) :
    -- Then the head goes through the full node of the block.
    store.isAncestor fork head { root, payloadStatus := .full } = .ok true := by
  unfold getHead at headOk
  simp only [tree, bind, Except.bind] at headOk
  have notEmpty : ¬(.glamsterdam ≤ fork ∧ nodes.isEmpty) :=
    fun empty => by simp [List.isEmpty_iff.mp empty.2] at fullIn
  simp only [notEmpty, ↓reduceIte] at headOk
  have below := (isAncestor_iff_of_gloas (lower := lower) (node := ⟨root, .pending⟩) gloas found
    through).mp rfl
  -- The justified block sits above the full node, so above its pending node.
  have closed := filterNodeTree_closed (T := nodeTree lower fork) (·.toModel) tree
    (fun _ _ _ childrenOk _ nMem => isChild_of_mem_getNodeChildren gloas childrenOk nMem)
  have above : (nodeTree lower fork).Ancestor
      (ForkChoiceNode.toModel ⟨store.justifiedCheckpoint.root, .pending⟩)
      (ForkChoiceNode.toModel ⟨root, .pending⟩) := by
    rcases ((closed _ fullIn).1).eq_or_parent with eq | par
    · cases ForkChoiceNode.toModel_injective eq
    · exact par
  have rank : store.nodeRank ⟨root, .full⟩ < store.nodeRank ⟨root, .pending⟩ := by
    simp [nodeRank, found]
  have verified := isPayloadVerified_of_mem_getFilteredNodeTree gloas tree fullIn
  have walk := getHeadFrom_decided lower gloas
    (heaviestChild_full (gloas := gloas) found nextOk current verified extend fullIn) rank below
    headOk above
  exact isAncestor_getHeadFrom_of_gloas gloas walk found

/-- A head that goes through a block of the previous slot goes through its empty node. -/
theorem isAncestor_empty_getHead_of_not_shouldExtendPayload
    -- Each known block sits at a later slot than its known parent.
    (lower : store.ParentsBelow)
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork) {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    {root : Root} {block : ForkedBeaconBlock preset} {next : Slot}
    -- The store holds the block `block` at `root`.
    (found : store.blocks[root]? = some block)
    -- The slot after the block is `next`, with no overflow.
    (nextOk : Uint64.addChecked block.slot 1 = .ok next)
    -- The current slot is `next`; from two slots after the block, votes weigh both nodes.
    (current : store.getCurrentSlot config = .ok next)
    -- The payload of the block must not be extended.
    (extend : store.shouldExtendPayload config fork root = .ok false)
    -- The nodes that lead to a viable leaf are `nodes`.
    (tree : store.getFilteredNodeTree config fork = .ok nodes)
    -- The empty node of the block is among them.
    (emptyIn : { root, payloadStatus := .empty } ∈ nodes)
    -- The head of the store is `head`.
    (headOk : store.getHead config fork = .ok head)
    -- The head goes through the block.
    (through : store.isAncestor fork head { root } = .ok true) :
    -- Then the head goes through the empty node of the block.
    store.isAncestor fork head { root, payloadStatus := .empty } = .ok true ∧
      -- Then the head does not go through the full node of the block.
      store.isAncestor fork head { root, payloadStatus := .full } = .ok false := by
  have known : store.block root = .ok block := block_ok_iff.mpr found
  have empty : store.isAncestor fork head ⟨root, .empty⟩ = .ok true := by
    unfold getHead at headOk
    simp only [tree, bind, Except.bind] at headOk
    have notEmpty : ¬(.glamsterdam ≤ fork ∧ nodes.isEmpty) :=
      fun none => by simp [List.isEmpty_iff.mp none.2] at emptyIn
    simp only [notEmpty, ↓reduceIte] at headOk
    have below := (isAncestor_iff_of_gloas (lower := lower) (node := ⟨root, .pending⟩) gloas
      found through).mp rfl
    -- The justified block sits above the empty node, so above its pending node.
    have closed := filterNodeTree_closed (T := nodeTree lower fork) (·.toModel) tree
      (fun _ _ _ childrenOk _ nMem => isChild_of_mem_getNodeChildren gloas childrenOk nMem)
    have above : (nodeTree lower fork).Ancestor
        (ForkChoiceNode.toModel ⟨store.justifiedCheckpoint.root, .pending⟩)
        (ForkChoiceNode.toModel ⟨root, .pending⟩) := by
      rcases ((closed _ emptyIn).1).eq_or_parent with eq | par
      · cases ForkChoiceNode.toModel_injective eq
      · exact par
    have rank : store.nodeRank ⟨root, .empty⟩ < store.nodeRank ⟨root, .pending⟩ := by
      simp [nodeRank, found]
    have walk := getHeadFrom_decided lower gloas
      (heaviestChild_empty (gloas := gloas) found nextOk current extend emptyIn) rank below
      headOk above
    exact isAncestor_getHeadFrom_of_gloas gloas walk found
  refine ⟨empty, ?_⟩
  -- Both checks read the same ancestor of the head, which is the empty node.
  simp only [isAncestor, known, gloas, ↓reduceIte, bind, Except.bind] at empty ⊢
  cases walk : store.getAncestor fork head block.slot with
  | error e => simp [walk] at empty
  | ok ancestor =>
    simp only [walk, pure, Except.pure, Except.ok.injEq] at empty ⊢
    cases status : ancestor.payloadStatus <;> simp_all

/-- A timely and available payload is extended by the next head. -/
theorem isAncestor_full_getHead_of_timely
    -- Each known block sits at a later slot than its known parent.
    (lower : store.ParentsBelow)
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork) {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    {root : Root} {block : ForkedBeaconBlock preset} {next : Slot}
    {timelyVotes availableVotes : Array (Option Bool)}
    -- The store holds the block `block` at `root`.
    (found : store.blocks[root]? = some block)
    -- The slot after the block is `next`, with no overflow.
    (nextOk : Uint64.addChecked block.slot 1 = .ok next)
    -- The current slot is `next`, so the block is of the previous slot.
    (current : store.getCurrentSlot config = .ok next)
    -- The store holds the timeliness votes `timelyVotes` of the payload committee for the block.
    (timelyFound : store.payloadTimelinessVote[root]? = some timelyVotes)
    -- More than half of the entries of its votes say that the payload came on time.
    (timely : timelyVotes.size / 2 < timelyVotes.toList.countP (· == some true))
    -- The store holds the data availability votes `availableVotes` for the block.
    (availableFound : store.payloadDataAvailabilityVote[root]? = some availableVotes)
    -- More than half of the entries of the other votes say that its blob data is available.
    (available : availableVotes.size / 2 < availableVotes.toList.countP (· == some true))
    -- The nodes that lead to a viable leaf are `nodes`.
    (tree : store.getFilteredNodeTree config fork = .ok nodes)
    -- The full node of the block is among them.
    (fullIn : { root, payloadStatus := .full } ∈ nodes)
    -- The head of the store is `head`.
    (headOk : store.getHead config fork = .ok head)
    -- The head goes through the block.
    (through : store.isAncestor fork head { root } = .ok true) :
    -- Then the head goes through the full node of the block.
    store.isAncestor fork head { root, payloadStatus := .full } = .ok true :=
  isAncestor_full_getHead_of_shouldExtendPayload (gloas := gloas) lower found nextOk current
    (shouldExtendPayload_of_timely found nextOk current
      (isPayloadVerified_of_mem_getFilteredNodeTree gloas tree fullIn) timelyFound timely
      availableFound available) tree fullIn headOk through

/-- A timely and available payload is extended by the next head, in a store the handlers build.

That needs the anchor block at or before the slot of the anchor state.

It also needs the parent root of the anchor to name no known block.

The payload, its votes and the head are as in the theorem for any such store above. -/
theorem ReachableAt.isAncestor_full_getHead_of_timely {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork}
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : ReachableAt config anchorState anchorBlock store)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The parent root of the anchor block names no known block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork) {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    {root : Root} {block : ForkedBeaconBlock preset} {next : Slot}
    -- The two votes of the payload committee.
    {timelyVotes availableVotes : Array (Option Bool)}
    -- The root names the known block `block`.
    (found : store.blocks[root]? = some block)
    -- The slot after the block is `next`, without overflow.
    (nextOk : Uint64.addChecked block.slot 1 = .ok next)
    -- The current slot is `next`, so the block is of the previous slot.
    (current : store.getCurrentSlot config = .ok next)
    -- The payload committee voted on whether the payload came on time.
    (timelyFound : store.payloadTimelinessVote[root]? = some timelyVotes)
    -- More than half of the committee voted that the payload came on time.
    (timely : timelyVotes.size / 2 < timelyVotes.toList.countP (· == some true))
    -- The committee voted on whether the blob data of the payload is available.
    (availableFound : store.payloadDataAvailabilityVote[root]? = some availableVotes)
    -- More than half voted that its blob data is available.
    (available : availableVotes.size / 2 < availableVotes.toList.countP (· == some true))
    -- The viable nodes are `nodes`.
    (tree : store.getFilteredNodeTree config fork = .ok nodes)
    -- The full node of the block is among the viable nodes.
    (fullIn : { root, payloadStatus := .full } ∈ nodes)
    -- The head of the store is `head`.
    (headOk : store.getHead config fork = .ok head)
    -- The head goes through the block.
    (through : store.isAncestor fork head { root } = .ok true) :
    -- Then the head goes through the full node of the block.
    store.isAncestor fork head { root, payloadStatus := .full } = .ok true :=
  Store.isAncestor_full_getHead_of_timely (gloas := gloas)
    (reachable.parentsBelow anchorSlot unknown) found nextOk
    current timelyFound timely availableFound available tree fullIn headOk through

end Store

end EthLib.Consensus
