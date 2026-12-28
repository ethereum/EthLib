module

public import EthLib.Consensus.Proofs.ForkChoice.PayloadGhost
import EthLib.Consensus.Proofs.ForkChoice.PayloadReveal

/-!
# Proofs: the proposer boost makes its block the head

Take a store whose boost goes to a viable block, against votes that weigh less than the boost.

Then the head descends from that block; from Gloas, on the payload-status nodes of [EIP-7732].

From Gloas the boost must apply, and the block must build on the parent's payload node that wins.

From Gloas, votes that outweigh all conflicts plus the boost put a block on the head's chain.

The boost is Buterin's [mitigation of balancing attacks][mitigation], "Proposed solution", step 3.

[mitigation]: https://notes.ethereum.org/@vbuterin/lmd_ghost_mitigation
[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#fork-choice-changes
-/

@[expose] public section

namespace EthLib.Consensus

open Base Models Models.ForkChoice

variable {preset : Preset} {fork : Fork} {config : Config} {state : BeaconState preset fork}

namespace Store

variable {store : Store preset fork}

variable (store) in
open scoped Classical in
/-- The stake of the latest votes that conflict with a block.

Such a vote is neither in the chain of the block nor in its subtree.

A validator counts when it is active and not slashed in the given state.

Its stake is its effective balance, and an equivocator has no vote. -/
noncomputable def stakeAgainst (lower : store.ParentsBelow) (state : BeaconState preset fork)
    (root : Root) : ℕ :=
  stake (balanceAt state)
    (conflicting (blockTree lower) (voters state) (store.latestVote ·.toUInt64) (some root))

/-- No vote conflicts with a block when each latest message is in its chain or in its subtree.

That is asked only of the validators that do not equivocate. -/
theorem stakeAgainst_eq_zero {lower : store.ParentsBelow} {root : Root}
    (aligned : ∀ index message, store.latestMessages[index]? = some message →
      store.equivocatingIndices.contains index = false →
      (blockTree lower).Ancestor (some message.root) (some root) ∨
        (blockTree lower).Ancestor (some root) (some message.root)) :
    store.stakeAgainst lower state root = 0 := by
  classical
  unfold stakeAgainst conflicting
  rw [Finset.filter_false_of_mem fun i _ => ?_, stake_empty]
  rintro ⟨m, vote, notChain, notSubtree⟩
  -- The vote is the root of the latest message of a validator that does not equivocate.
  simp only [latestVote] at vote
  split at vote
  · cases vote
  rename_i honest
  obtain ⟨message, latest, rfl⟩ := Option.map_eq_some_iff.mp vote
  rcases aligned _ message latest (Bool.eq_false_iff.mpr honest) with chain | subtree
  · exact notChain chain
  · exact notSubtree subtree

-- Each known block with a known parent sits at a later slot than its parent.
variable (lower : store.ParentsBelow)

/-- A root in the subtree of a block that no held block builds on is the root of that block. -/
theorem eq_of_ancestor_of_leaf {root other : Root}
    (leaf : ∀ (child : Root) (block : BeaconBlock preset fork), store.blocks[child]? = some block →
      block.parentRoot ≠ root)
    (above : (blockTree lower).Ancestor (some root) (some other)) : other = root := by
  by_contra hne
  obtain ⟨c, hc, -⟩ := above.exists_child fun same => hne (Option.some.inj same).symm
  rcases c with _ | child
  · exact hc.1 rfl
  · obtain ⟨block, childFound, parent⟩ := blockTree_isChild_iff.mp hc
    exact leaf child block childFound parent

/-- Before Gloas, the boost keeps the head in the subtree of a viable boosted block. -/
theorem ancestor_getHead_of_boost
    -- The viable nodes, the head, the boosted root and the score of the boost.
    {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    {root : Root} {score : Gwei}
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The justified state `state` gives the validators that count and their stakes.
    (justifiedState : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- The viable nodes are `nodes`.
    (tree : store.getFilteredNodeTree config = .ok nodes)
    -- The pending node of the block is among the viable nodes.
    (viable : { root } ∈ nodes)
    -- The boost goes to the block.
    (boosted : store.proposerBoostRoot = root)
    -- The root of the block is not zero, so the boost applies.
    (nonzero : root ≠ Vector.replicate 32 0)
    -- The score of the boost is `score`, computed on the justified state.
    (proposerScore : store.getProposerScore config = .ok score)
    -- The conflicting votes weigh less than the score of the boost.
    (light : store.stakeAgainst lower state root < score.toNat)
    -- The head of the store is `head`.
    (found : store.getHead config = .ok head) :
    -- The head is in the subtree of the block.
    (blockTree lower).Ancestor (some root) (some head.root) := by
  -- The model boosts the block, with the proposer score as the stake of the boost.
  have boostedRoot : store.boostedRoot = some (some root) := by
    simp [boostedRoot, boosted, nonzero]
  have scoreEq : store.boostScore config = score.toNat := by
    simp [boostScore, boosted, nonzero, proposerScore]
  have belowJustified := (filterNodeTree_ancestor (lower := lower) before tree _ viable).1
  have inView : some root ∈ (view lower nodes).blocks := by
    simp only [view, View.mem_ofBlocks, List.mem_toFinset, List.mem_map]
    exact ⟨_, ⟨_, viable, rfl⟩, .refl _⟩
  -- At each fork on the way, the child towards the block holds at least the score of the boost.
  --
  -- Every other child holds only conflicting votes.
  --
  -- So the model head descends from the block, and the store head is the model head.
  have model := ancestor_ghost_withBoost (V := voters state) (w := balanceAt state) rootValue
    inView belowJustified light
  rwa [← boostedRoot, ← scoreEq, getHead_eq_ghost_withBoost lower before justifiedState tree
    found] at model

/-- Before Gloas, the boost makes a viable boosted block the head when no block builds on it. -/
theorem getHead_eq_of_boost
    -- The nodes, the head, the boosted root and the boost score, in a store with parents below.
    {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    {root : Root} {score : Gwei}
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The justified state is `state`: the validators that count and their stakes come from it.
    (justifiedState : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- The nodes that lead to a viable leaf are `nodes`.
    (tree : store.getFilteredNodeTree config = .ok nodes)
    -- The pending node of the block at `root` is among them.
    (viable : { root } ∈ nodes)
    -- The store boosts the block at `root`.
    (boosted : store.proposerBoostRoot = root)
    -- That root is not the zero root, which stands for no boosted block.
    (nonzero : root ≠ Vector.replicate 32 0)
    -- The score of the boost is `score`, computed from the justified state.
    (proposerScore : store.getProposerScore config = .ok score)
    -- The conflicting votes must weigh less than the score of the boost.
    (light : store.stakeAgainst lower state root < score.toNat)
    -- No block of the store builds on the boosted block, viable or not.
    (leaf : ∀ (child : Root) (block : BeaconBlock preset fork), store.blocks[child]? = some block →
      block.parentRoot ≠ root)
    -- The head of the store is `head`.
    (found : store.getHead config = .ok head) :
    -- Then the head is the pending node of the boosted block.
    head = { root } := by
  have sameRoot := eq_of_ancestor_of_leaf lower leaf (ancestor_getHead_of_boost lower before
    justifiedState tree viable boosted nonzero proposerScore light found)
  have headPending := getHead_pending before found
  obtain ⟨headRoot, status⟩ := head
  simp only at sameRoot headPending
  rw [sameRoot, headPending]

/-! ## From Gloas -/

variable (store) in
open scoped Classical in
/-- From Gloas, the stake of the latest votes that conflict with the pending node of a block.

Such a vote supports a node neither in the chain of that node nor in its subtree.

A validator counts when it is active and not slashed in the given state.

Its stake is its effective balance, and an equivocator has no vote. -/
noncomputable def stakeAgainstNode (lower : store.ParentsBelow) (state : BeaconState preset fork)
    (root : Root) : ℕ :=
  stake (balanceAt state)
    (conflicting (nodeTree lower) (voters state) (store.latestNode ·.toUInt64) (some root, none))

/-- No vote conflicts with the pending node of a block when each vote is in its chain or subtree.

A vote here is the node that the store gives the latest message of a validator. -/
theorem stakeAgainstNode_eq_zero {lower : store.ParentsBelow} {root : Root}
    (aligned : ∀ index node, store.latestNode index = some node →
      (nodeTree lower).Ancestor node (some root, none) ∨
        (nodeTree lower).Ancestor (some root, none) node) :
    store.stakeAgainstNode lower state root = 0 := by
  classical
  unfold stakeAgainstNode conflicting
  rw [Finset.filter_false_of_mem fun i _ => ?_, stake_empty]
  rintro ⟨node, vote, notChain, notSubtree⟩
  rcases aligned _ node vote with chain | subtree
  · exact notChain chain
  · exact notSubtree subtree

variable (store) in
open scoped Classical in
/-- The stake of the latest votes at or below a base block that conflict with a block.

A vote counts when it supports the pending node of the base or a node below it.

The other conditions are those of the stake of all conflicting votes. -/
noncomputable def stakeAgainstNodeBelow (lower : store.ParentsBelow)
    (state : BeaconState preset fork) (base root : Root) : ℕ :=
  stake (balanceAt state)
    {i ∈ conflicting (nodeTree lower) (voters state) (store.latestNode ·.toUInt64) (some root, none)
      | ∃ node, store.latestNode i.toUInt64 = some node ∧
        (nodeTree lower).Ancestor (some base, none) node}

/-- The conflicts below a base are among all conflicts. -/
theorem stakeAgainstNodeBelow_le {lower : store.ParentsBelow} {base root : Root} :
    store.stakeAgainstNodeBelow lower state base root ≤
      store.stakeAgainstNode lower state root := by
  classical
  exact stake_mono (Finset.filter_subset _ _)

/-- The head descends from a viable block whose votes beat the conflicts below a base and the boost.

The head must descend from the base, and the block from the base too. -/
theorem isAncestor_getHead_of_stakeAgainstNodeBelow_add_lt_of_gloas
    -- The viable nodes, the head, the base, the block at `root` and the current slot.
    {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    {root base : Root} {block : BeaconBlock preset fork} {current : Slot}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The justified state determines which validators count and their effective balances.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- The store computes its viable nodes.
    (tree : store.getFilteredNodeTree config = .ok nodes)
    -- At least one node of the block is viable.
    {status : PayloadStatus} (viable : { root, payloadStatus := status } ∈ nodes)
    -- The store holds the block at this root.
    (known : store.blocks[root]? = some block)
    -- The block is the base or descends from it.
    (above : (nodeTree lower).Ancestor (some base, none) (some root, none))
    -- The store is at slot `current`.
    (currentOk : store.getCurrentSlot config = .ok current)
    -- The block is from an earlier slot.
    (after : block.slot < current)
    -- The voters for the block are active and unslashed in the justified state.
    {backers : Finset ℕ} (active : backers ⊆ voters state)
    -- Their latest votes count for its pending node or a node below it.
    (support : ∀ i ∈ backers, ∃ node, store.latestNode i.toUInt64 = some node ∧
      (nodeTree lower).Ancestor (some root, none) node)
    -- They outweigh the conflicting votes below the base even if a rival gets the boost.
    (margin : store.stakeAgainstNodeBelow lower state base root +
      store.boostScoreOfGloas config gloas < stake (balanceAt state) backers)
    -- The head walk succeeds.
    (headOk : store.getHead config = .ok head)
    -- The head descends from the base.
    (through : store.isAncestor head { root := base } = .ok true) :
    -- The walk reaches the pending node before it decides on the payload.
    store.isAncestor head { root } = .ok true := by
  classical
  -- The path from the justified node to any viable node of the block includes its pending node.
  have closed := filterNodeTree_closed (T := nodeTree lower) (·.toModel) tree
    fun _ _ _ ok _ mem => isChild_of_mem_getNodeChildren gloas ok mem
  obtain ⟨below, between⟩ := closed _ viable
  have rootBelow := BlockTree.payloadTree_ancestor_fst below
  obtain ⟨m, pendingIn, same⟩ := between (some root, none)
    (BlockTree.payloadTree_ancestor_none_of rootBelow)
    (BlockTree.payloadTree_ancestor_none_of (.refl _))
  have pending : m = { root } := ForkChoiceNode.toModel_injective same.symm
  subst m
  have notEmpty : ¬ (.glamsterdam ≤ fork ∧ nodes.isEmpty = true) :=
    fun ⟨_, empty⟩ => List.ne_nil_of_mem viable (List.isEmpty_iff.mp empty)
  simp only [getHead, tree, notEmpty, ↓reduceIte, bind, Except.bind] at headOk
  have justifiedAbove := (closed _ pendingIn).1
  obtain ⟨_, baseKnown⟩ := held_of_isAncestor through
  -- The walk passes the lower of the justified block and the base, both on the block's chain.
  obtain ⟨start, fromJustified, fromBase, toRoot, walk⟩ : ∃ start : ForkChoiceNode,
      (nodeTree lower).Ancestor (some store.justifiedCheckpoint.root, none) start.toModel ∧
      (nodeTree lower).Ancestor (some base, none) start.toModel ∧
      (nodeTree lower).Ancestor start.toModel (some root, none) ∧
      store.getHeadFrom config store.justifiedTally nodes start = .ok head := by
    rcases justifiedAbove.total above with first | second
    · exact ⟨{ root := base }, first, .refl _, above, getHeadFrom_of_visited lower gloas
        ((isAncestor_iff_of_gloas (lower := lower) gloas baseKnown through).mp rfl) headOk first⟩
    · exact ⟨{ root := store.justifiedCheckpoint.root }, .refl _, second, justifiedAbove, headOk⟩
  refine isAncestor_getHeadFrom_of_sibling_bound lower gloas tree stateOk pendingIn
    fromJustified toRoot ?_ ?_ walk
  · -- A full or empty node on the path to the pending node is from a strictly earlier slot.
    intro n nIn _ above
    obtain ⟨-, ⟨nBlock, nFound⟩, -⟩ := filterNodeTree_mem tree n nIn
    have heights := above.height_le
    rw [nodeTree_height, nodeTree_height] at heights
    simp only [blockTree_height_of nFound, blockTree_height_of known, ↓reduceIte] at heights
    have slotLt := UInt64.lt_iff_toNat_lt.mp after
    have fits := current.toNat_lt
    refine isPreviousSlotPayloadDecision_eq_false nFound currentOk ?_ ?_
    · split at heights <;> omega
    split at heights
    · exact .inl ‹_›
    · exact .inr (by omega)
  intro p _ c _ d _ fromStart cChild dChild toward other
  -- Each vote at or below the pending node counts for the child on the path to it.
  have onPath : stake (balanceAt state) backers ≤
      weight (voters state) (balanceAt state) (nodeView lower nodes) c.toModel := by
    refine stake_mono fun i hi => ?_
    obtain ⟨node, latest, under⟩ := support i hi
    exact Finset.mem_filter.mpr ⟨active hi, node, latest, toward.trans under⟩
  -- Every vote for a sibling is below the base and conflicts with the pending node.
  have offPath : weight (voters state) (balanceAt state) (nodeView lower nodes) d.toModel ≤
      store.stakeAgainstNodeBelow lower state base root := by
    refine stake_mono fun i hi => ?_
    obtain ⟨member, m, latest, below⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨member, m, latest,
      fun up => dChild.disjoint cChild other (below.trans up) toward,
      fun down => dChild.disjoint cChild other below (toward.trans down)⟩, m, latest,
      ((fromBase.trans fromStart).trans dChild.ancestor).trans below⟩
  -- The sibling can gain at most the boost.
  rw [weight_withBoost, weight_withBoost]
  constructor <;> split_ifs <;> omega

/-- The head descends from a viable block whose votes outweigh all conflicts and the boost. -/
theorem isAncestor_getHead_of_stakeAgainstNode_add_lt_of_gloas
    -- The viable nodes, the head, the block at `root` and the current slot.
    {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    {root : Root} {block : BeaconBlock preset fork} {current : Slot}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The justified state determines which validators count and their effective balances.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- The store computes its viable nodes.
    (tree : store.getFilteredNodeTree config = .ok nodes)
    -- At least one node of the block is viable.
    {status : PayloadStatus} (viable : { root, payloadStatus := status } ∈ nodes)
    -- The store holds the block at this root.
    (known : store.blocks[root]? = some block)
    -- The store is at slot `current`.
    (currentOk : store.getCurrentSlot config = .ok current)
    -- The block is from an earlier slot.
    (after : block.slot < current)
    -- The voters for the block are active and unslashed in the justified state.
    {backers : Finset ℕ} (active : backers ⊆ voters state)
    -- Their latest votes count for its pending node or a node below it.
    (support : ∀ i ∈ backers, ∃ node, store.latestNode i.toUInt64 = some node ∧
      (nodeTree lower).Ancestor (some root, none) node)
    -- They outweigh all conflicting votes even if a rival gets the boost.
    (margin : store.stakeAgainstNode lower state root + store.boostScoreOfGloas config gloas <
      stake (balanceAt state) backers)
    -- The head walk succeeds.
    (headOk : store.getHead config = .ok head) :
    -- The walk reaches the pending node before it decides on the payload.
    store.isAncestor head { root } = .ok true := by
  -- The base is the justified block, where every head walk starts.
  exact isAncestor_getHead_of_stakeAgainstNodeBelow_add_lt_of_gloas lower gloas stateOk tree viable
    known (BlockTree.payloadTree_ancestor_none_of
      (filterNodeTree_root_ancestor lower tree _ viable))
    currentOk after active support
    ((Nat.add_le_add_right stakeAgainstNodeBelow_le _).trans_lt margin) headOk
    (isAncestor_getHead headOk)

/-- A payload decision of the previous slot is a node of a held block of the slot before the clock.

It is the empty or the full node of that block. -/
theorem isPreviousSlotPayloadDecision_eq_true {node : ForkChoiceNode}
    (decision : store.isPreviousSlotPayloadDecision config node = .ok true) :
    node.payloadStatus ≠ .pending ∧ ∃ block next, store.blocks[node.root]? = some block ∧
      Uint64.addChecked block.slot 1 = .ok next ∧ store.getCurrentSlot config = .ok next := by
  cases found : store.blocks[node.root]? with
  | none =>
    simp [isPreviousSlotPayloadDecision, Store.block, found, bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw] at decision
  | some block =>
  cases nextOk : Uint64.addChecked block.slot 1 with
  | error e =>
    simp [isPreviousSlotPayloadDecision, Store.block, found, nextOk, Except.mapError, bind,
      Except.bind, pure, Except.pure] at decision
  | ok next =>
  cases current : store.getCurrentSlot config with
  | error e =>
    simp [isPreviousSlotPayloadDecision, Store.block, found, nextOk, current, Except.mapError,
      bind, Except.bind, pure, Except.pure] at decision
  | ok now =>
  simp [isPreviousSlotPayloadDecision, Store.block, found, nextOk, current, Except.mapError,
    bind, Except.bind, pure, Except.pure] at decision
  obtain ⟨same, status⟩ := decision
  refine ⟨fun pending => by simp [pending] at status, block, next, rfl, nextOk, ?_⟩
  simp [same]

/-- From Gloas, the boost keeps the head in the subtree of a viable boosted block of the slot. -/
theorem ancestor_getHead_of_boost_of_gloas
    -- The nodes, the head, the boosted root, its block and the boost score, with parents below.
    {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    {root : Root} {block : BeaconBlock preset fork} {score : Gwei}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The justified state is `state`: the validators that count and their stakes come from it.
    (justifiedState : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- The nodes that lead to a viable leaf are `nodes`.
    (tree : store.getFilteredNodeTree config = .ok nodes)
    -- The pending node of the block at `root` is among them.
    (viable : { root } ∈ nodes)
    -- The store boosts the block at `root`.
    (boosted : store.proposerBoostRoot = root)
    -- The boost applies, which from Gloas also asks the parent of the block.
    (applies : store.shouldApplyProposerBoost config gloas = .ok true)
    -- The score of the boost is `score`, computed from the justified state.
    (proposerScore : store.getProposerScore config = .ok score)
    -- The store holds the boosted block `block`.
    (found : store.blocks[root]? = some block)
    -- The boosted block is of the current slot, as in every store that the handlers build.
    (current : store.getCurrentSlot config = .ok block.slot)
    -- An assumption on the proposer: it built on the node of the parent that the store extends.
    (decided :
      -- It holds for every parent and `extend`; a tiebreaker picks a previous-slot parent's node.
      ∀ parent extend,
      -- The store holds the parent `parent` of the block.
      store.blocks[block.parentRoot]? = some parent →
      -- The store answers `extend` on its payload, which it does only for a previous-slot parent.
      store.shouldExtendPayload config gloas block.parentRoot = .ok extend →
      -- Then the block builds on the full node of the parent exactly when `extend` holds.
      extend = (parentPayloadStatus block parent == .full))
    -- The conflicting votes must weigh less than the score of the boost.
    (light :
      -- The conflicting stake is below the score; a previous-slot parent's other node weighs 0.
      store.stakeAgainstNode lower state root < score.toNat)
    -- The head of the store is `head`.
    (headOk : store.getHead config = .ok head) :
    -- Then the head descends from the boosted block, or is it, in the tree of blocks.
    (blockTree lower).Ancestor (some root) (some head.root) := by
  have tallied := justifiedTally_of_state justifiedState
  have closed := filterNodeTree_closed (T := nodeTree lower) (·.toModel) tree
    fun _ _ _ ok _ mem => isChild_of_mem_getNodeChildren gloas ok mem
  -- The model boosts the pending node of the block, with the proposer score as its stake.
  have boostedNode : store.boostedNode config gloas = some (some root, none) := by
    simp [boostedNode, applies, boosted]
  have scoreEq : store.boostScoreOfGloas config gloas = score.toNat := by
    simp [boostScoreOfGloas, applies, proposerScore]
  have notEmpty : ¬ (.glamsterdam ≤ fork ∧ nodes.isEmpty = true) :=
    fun ⟨_, empty⟩ => List.ne_nil_of_mem viable (List.isEmpty_iff.mp empty)
  have headFrom := headOk
  simp only [getHead, tree, notEmpty, ↓reduceIte, bind, Except.bind] at headFrom
  have walked := isAncestor_getHeadFrom_of_beats (target := ⟨root, .pending⟩)
    (start := ⟨store.justifiedCheckpoint.root, .pending⟩) lower gloas tree viable (.refl _)
    (closed _ viable).1 ?beats headFrom
  · exact BlockTree.payloadTree_ancestor_fst
      ((isAncestor_iff_of_gloas (lower := lower) gloas found walked).mp rfl)
  intro p _ c cIn d dIn _ cChild dChild toward other x y cOk dOk
  obtain ⟨cNode, cWeight, cTie⟩ := weighNode_ok_iff.mp cOk
  obtain ⟨dNode, dWeight, dTie⟩ := weighNode_ok_iff.mp dOk
  obtain ⟨-, ⟨cBlock, cFound⟩, -⟩ := filterNodeTree_mem tree c cIn
  obtain ⟨-, ⟨dBlock, dFound⟩, -⟩ := filterNodeTree_mem tree d dIn
  cases cDecision : store.isPreviousSlotPayloadDecision config c with
  | error e => simp [getWeight, gloas, cDecision, bind, Except.bind] at cWeight
  | ok cVerdict =>
  cases cVerdict with
  | false =>
    -- Off a payload decision, the child towards the block holds the boost.
    --
    -- Every other child holds only conflicting votes, or is a decision that weighs nothing.
    have cValue := getWeight_eq_weight_withBoost_of_gloas (lower := lower) gloas cDecision
      tallied cFound nodes cWeight
    rw [boostedNode, scoreEq] at cValue
    refine compareWeighted_eq_lt (Prod.Lex.toLex_lt_toLex.mpr (.inl ?_))
    rw [cValue]
    cases dDecision : store.isPreviousSlotPayloadDecision config d with
    | error e => simp [getWeight, gloas, dDecision, bind, Except.bind] at dWeight
    | ok dVerdict =>
    cases dVerdict with
    | true =>
      rw [getWeight_of_payloadDecision gloas dDecision, Except.ok.injEq] at dWeight
      rw [← dWeight, UInt64.toNat_zero, weight_withBoost, ite_eq_left ⟨_, rfl, toward⟩]
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_le_of_lt (Nat.zero_le _) light)
        |>.trans_le (Nat.le_add_left _ _)
    | false =>
      have dValue := getWeight_eq_weight_withBoost_of_gloas (lower := lower) gloas dDecision
        tallied dFound nodes dWeight
      rw [boostedNode, scoreEq] at dValue
      rw [dValue]
      exact weight_withBoost_lt_of_conflicting cChild dChild other toward
        (G := nodeView lower nodes) light
  | true =>
  -- A decision towards the block is a node of a block from the slot before the block.
  obtain ⟨cNotPending, cHeld, next, cHeldFound, nextOk, nowOk⟩ :=
    isPreviousSlotPayloadDecision_eq_true cDecision
  rw [cFound, Option.some.injEq] at cHeldFound
  subst cHeldFound
  rw [current, Except.ok.injEq] at nowOk
  subst nowOk
  have nextNat := (Uint64.addChecked_ok_iff.mp nextOk).2
  obtain ⟨cRoot, cStatus⟩ := c
  obtain ⟨dRoot, dStatus⟩ := d
  simp only at cNotPending cFound dFound nextNat cDecision cNode dNode cWeight dWeight cTie dTie
  -- So it is the node of the parent that the block builds on, just above its pending node.
  have notTarget : ForkChoiceNode.toModel ⟨cRoot, cStatus⟩ ≠ (some root, none) := by
    simp [ForkChoiceNode.toModel, PayloadStatus.toStatus_of_ne_pending cNotPending]
  have aboveParent := (toward.eq_or_parent).resolve_left notTarget
  have parentEq : (nodeTree lower).parent (some root, none) =
      (some block.parentRoot, some (store.buildsOnFull (some root))) := by
    rw [nodeTree, BlockTree.payloadTree_parent_none
      (show some root ≠ (blockTree lower).genesis from Option.some_ne_none _),
      blockTree_parent_of found]
  rw [show ForkChoiceNode.toModel ⟨root, .pending⟩ = (some root, none) from rfl, parentEq]
    at aboveParent
  have cModel : ForkChoiceNode.toModel ⟨cRoot, cStatus⟩ =
      (some cRoot, some (cStatus == .full)) := by
    simp [ForkChoiceNode.toModel, PayloadStatus.toStatus_of_ne_pending cNotPending]
  rw [cModel] at aboveParent cChild other
  have one : (1 : UInt64).toNat = 1 := rfl
  rw [one] at nextNat
  have heights := aboveParent.height_le
  change 2 * (blockTree lower).height (some cRoot) + 1 ≤
    2 * (blockTree lower).height (some block.parentRoot) + 1 at heights
  rw [blockTree_height_of cFound] at heights
  obtain ⟨parent, parentFound⟩ : ∃ parent, store.blocks[block.parentRoot]? = some parent := by
    cases parentFound : store.blocks[block.parentRoot]? with
    | some parent => exact ⟨parent, rfl⟩
    | none =>
      rw [show (blockTree lower).height (some block.parentRoot) = 1 by
        simp [blockTree, treeHeight, parentFound]] at heights
      omega
  have parentBelow := UInt64.lt_iff_toNat_lt.mp (lower root block parent found parentFound)
  have isParent : ((some cRoot, some (cStatus == .full)) : Option Root × Status) =
      (some block.parentRoot, some (store.buildsOnFull (some root))) := by
    by_contra ne
    have strict := aboveParent.height_lt ne
    change 2 * (blockTree lower).height (some cRoot) + 1 <
      2 * (blockTree lower).height (some block.parentRoot) + 1 at strict
    rw [blockTree_height_of cFound, blockTree_height_of parentFound] at strict
    omega
  simp only [Prod.mk.injEq, Option.some.injEq] at isParent
  obtain ⟨rfl, cBuilt⟩ := isParent
  have built : store.buildsOnFull (some root) = (parentPayloadStatus block parent == .full) := by
    simp [buildsOnFull, found, parentFound]
  rw [built] at cBuilt
  -- The rival is the other node of the parent, so a decision of the previous slot too.
  have pEq : p.toModel = (some block.parentRoot, none) := by
    rw [← cChild.2]
    rfl
  rw [pEq] at dChild
  have dNotPending : dStatus ≠ .pending := by
    rintro rfl
    exact BlockTree.not_payloadTree_isChild_none_none dChild
  have dModel : ForkChoiceNode.toModel ⟨dRoot, dStatus⟩ =
      (some dRoot, some (dStatus == .full)) := by
    simp [ForkChoiceNode.toModel, PayloadStatus.toStatus_of_ne_pending dNotPending]
  rw [dModel] at dChild other
  have dParent := BlockTree.payloadTree_isChild_some.mp dChild
  simp only [Prod.mk.injEq, Option.some.injEq, and_true] at dParent
  subst dParent
  have dDecision := isPreviousSlotPayloadDecision_of_previous (status := dStatus) cFound nextOk
    current dNotPending
  rw [getWeight_of_payloadDecision gloas cDecision, Except.ok.injEq] at cWeight
  rw [getWeight_of_payloadDecision gloas dDecision, Except.ok.injEq] at dWeight
  -- Both weigh nothing and share the root, so the tiebreaker decides, as the store decides.
  refine compareWeighted_eq_lt (Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨?_,
    Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨?_, ?_⟩)⟩))
  · rw [← cWeight, ← dWeight]
  · rw [cNode, dNode]
  have differ : dStatus ≠ cStatus := fun same => other (by rw [same])
  -- The full node wins with 2 when the payload extends and loses with 0 otherwise.
  cases extendOk : store.shouldExtendPayload config gloas block.parentRoot with
  | error e =>
    cases cStatus <;> cases dStatus <;> simp_all [tiebreaker, getPayloadStatusTiebreaker, bind,
      Except.bind, pure, Except.pure]
  | ok extend =>
  have follows := decided parent extend parentFound extendOk
  cases cStatus <;> cases dStatus <;> simp_all [tiebreaker, getPayloadStatusTiebreaker, bind,
    Except.bind, pure, Except.pure] <;> rw [← cTie, ← dTie] <;> decide

/-- From Gloas, the boost makes the root of a viable boosted block of the slot the head's root. -/
theorem getHead_root_eq_of_boost_of_gloas
    -- The nodes, the head, the boosted root, its block and the boost score, with parents below.
    {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    {root : Root} {block : BeaconBlock preset fork} {score : Gwei}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The justified state is `state`: the validators that count and their stakes come from it.
    (justifiedState : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- The nodes that lead to a viable leaf are `nodes`.
    (tree : store.getFilteredNodeTree config = .ok nodes)
    -- The pending node of the block at `root` is among them.
    (viable : { root } ∈ nodes)
    -- The store boosts the block at `root`.
    (boosted : store.proposerBoostRoot = root)
    -- The boost applies, which from Gloas also asks the parent of the block.
    (applies : store.shouldApplyProposerBoost config gloas = .ok true)
    -- The score of the boost is `score`, computed from the justified state.
    (proposerScore : store.getProposerScore config = .ok score)
    -- The store holds the boosted block `block`.
    (found : store.blocks[root]? = some block)
    -- The boosted block is of the current slot.
    (current : store.getCurrentSlot config = .ok block.slot)
    -- An assumption on the proposer: it built on the node of the parent that the store extends.
    (decided : ∀ parent extend,
      -- The store holds the parent `parent` of the block.
      store.blocks[block.parentRoot]? = some parent →
      -- The store answers `extend` on its payload, which it does only for a previous-slot parent.
      store.shouldExtendPayload config gloas block.parentRoot = .ok extend →
      -- Then the block builds on the full node of the parent exactly when `extend` holds.
      extend = (parentPayloadStatus block parent == .full))
    -- The conflicting votes must weigh less than the score of the boost.
    (light : store.stakeAgainstNode lower state root < score.toNat)
    -- No block of the store builds on the boosted block, viable or not.
    (leaf : ∀ (child : Root) (block : BeaconBlock preset fork), store.blocks[child]? = some block →
      block.parentRoot ≠ root)
    -- The head of the store is `head`.
    (headOk : store.getHead config = .ok head) :
    -- Then the head is a node of the boosted block.
    head.root = root :=
  eq_of_ancestor_of_leaf lower leaf (ancestor_getHead_of_boost_of_gloas lower gloas
    justifiedState tree viable boosted applies proposerScore found current decided light headOk)


/-! ## Votes on the rival payload node of a previous-slot parent -/

open scoped Classical in
/-- Conflicting votes under a rival node `q` just above `b` do not count against the boost. -/
private theorem weight_withBoost_lt_of_conflicting_off {β : Type} [DecidableEq β]
    {T : BlockTree β} {V : Finset Nat} {w : Nat → Nat} {G : View Nat β T}
    {p c c' b q : β} {score : Nat}
    -- `c` and `c'` are distinct children of `p`.
    (hc : T.IsChild c p) (hc' : T.IsChild c' p) (hne : c' ≠ c)
    -- `c` lies toward `b`, and `c'` is distinct from `q`.
    (hcb : T.Ancestor c b) (hq : c' ≠ q)
    -- Conflicting votes outside the subtree of `q` weigh less than the boost score.
    (light : stake w {i ∈ conflicting T V G.latest b |
      ¬ ∃ m, G.latest i = some m ∧ T.Ancestor q m} < score)
    -- `q` sits off the branch of `b`, with its parent on that branch.
    (top : T.Ancestor (T.parent q) b) (qb : ¬ T.Ancestor q b) :
    -- Then `c'` weighs strictly less than `c` under the boost on `b`.
    weight V.insertNone (boostStake w score) (G.withBoost (some b)) c' <
      weight V.insertNone (boostStake w score) (G.withBoost (some b)) c := by
  have away : ¬ T.Ancestor c' b := fun h => hc.disjoint hc' hne.symm hcb h
  have off : ∀ {m}, T.Ancestor c' m → (¬T.Ancestor m b ∧ ¬T.Ancestor b m) ∧
      ¬ T.Ancestor q m := fun hm =>
    ⟨⟨fun hmb => away (hm.trans hmb), fun hbm => hc.disjoint hc' hne.symm (hcb.trans hbm) hm⟩,
      fun hqm => by
        rcases hm.total hqm with h | h
        · rcases h.eq_or_parent with e | e
          · exact hq e
          · exact away (e.trans top)
        · rcases h.eq_or_parent with e | e
          · exact hq e.symm
          · rw [hc'.2] at e
            exact qb (e.trans (hc.ancestor.trans hcb))⟩
  have sibling : weight V.insertNone (boostStake w score) (G.withBoost (some b)) c' ≤
      stake w {i ∈ conflicting T V G.latest b | ¬ ∃ m, G.latest i = some m ∧
        T.Ancestor q m} := by
    rw [weight_withBoost, ite_eq_right fun ⟨m, hm, hc'm⟩ => (off (Option.some.inj hm ▸ hc'm)).1.1
      (.refl _), Nat.add_zero]
    refine stake_mono fun v hv => ?_
    simp only [supporters, conflicting, Finset.mem_filter] at hv ⊢
    obtain ⟨hv, m, hm, hc'm⟩ := hv
    refine ⟨⟨hv, m, hm, (off hc'm).1⟩, fun ⟨m', hm', under⟩ => (off hc'm).2 ?_⟩
    rw [hm, Option.some.injEq] at hm'
    exact hm' ▸ under
  have towards : score ≤ weight V.insertNone (boostStake w score) (G.withBoost (some b)) c := by
    rw [weight_withBoost, ite_eq_left ⟨b, rfl, hcb⟩]
    exact Nat.le_add_left _ _
  omega

open scoped Classical in
/-- Conflicting stake against `root`, excluding votes on or below its parent's rival payload. -/
noncomputable def stakeAgainstNodeOffRival (store : Store preset fork)
    (lower : store.ParentsBelow) (state : BeaconState preset fork)
    (root : Root) (block parent : BeaconBlock preset fork) : Nat :=
  stake (balanceAt state)
    {i ∈ conflicting (nodeTree lower) (voters state) (store.latestNode ·.toUInt64)
        (some root, none) |
      ¬ ∃ m, store.latestNode i.toUInt64 = some m ∧ (nodeTree lower).Ancestor
        (some block.parentRoot, some (!(parentPayloadStatus block parent == .full))) m}

/-- A boosted Gloas block keeps the head in its subtree even against arbitrary rival-payload votes.

The parent must be of the previous slot, where the rival payload node weighs zero. -/
theorem ancestor_getHead_of_boost_off_rival_of_gloas
    -- The nodes, the head, the boosted root, its block, its parent and the boost score.
    {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    {root : Root} {block parent : BeaconBlock preset fork} {score : Gwei}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The justified state is `state`: the validators that count and their stakes come from it.
    (justifiedState : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- The nodes that lead to a viable leaf are `nodes`.
    (tree : store.getFilteredNodeTree config = .ok nodes)
    -- The pending node of the block at `root` is among them.
    (viable : { root } ∈ nodes)
    -- The store boosts the block at `root`.
    (boosted : store.proposerBoostRoot = root)
    -- The boost applies, which from Gloas also checks the parent of the block.
    (applies : store.shouldApplyProposerBoost config gloas = .ok true)
    -- The score of the boost is `score`, computed from the justified state.
    (proposerScore : store.getProposerScore config = .ok score)
    -- The store holds the boosted block `block` and its parent `parent`.
    (found : store.blocks[root]? = some block)
    -- The store holds the parent `parent` of the boosted block.
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    -- The parent is from the slot immediately before `block`.
    (previous : Uint64.addChecked parent.slot 1 = .ok block.slot)
    -- The boosted block is of the current slot.
    (current : store.getCurrentSlot config = .ok block.slot)
    -- The block builds on the payload node of its parent that the store extends.
    (decided : ∀ p extend, store.blocks[block.parentRoot]? = some p →
      store.shouldExtendPayload config gloas block.parentRoot = .ok extend →
      extend = (parentPayloadStatus block p == .full))
    -- Conflicting votes outside the parent's rival payload subtree weigh less than the boost.
    (light : store.stakeAgainstNodeOffRival lower state root block parent < score.toNat)
    -- The head of the store is `head`.
    (headOk : store.getHead config = .ok head) :
    -- Then the head descends from the boosted block, or is it, in the tree of blocks.
    (blockTree lower).Ancestor (some root) (some head.root) := by
  have up : (nodeTree lower).parent (some root, none) = (some block.parentRoot,
      some (parentPayloadStatus block parent == .full)) := nodeTree_parent_of found parentFound
  have near : (nodeTree lower).Ancestor (some block.parentRoot, none) (some root, none) :=
    (BlockTree.payloadTree_ancestor_none_of (.refl _)).trans ⟨1, up⟩
  have rival : ¬ (nodeTree lower).Ancestor (some block.parentRoot,
      some (!(parentPayloadStatus block parent == .full))) (some root, none) := fun h => by
    have hc : (nodeTree lower).IsChild (some block.parentRoot,
        some (parentPayloadStatus block parent == .full)) (some block.parentRoot, none) :=
      BlockTree.payloadTree_isChild_some.mpr rfl
    have hd : (nodeTree lower).IsChild (some block.parentRoot,
        some (!(parentPayloadStatus block parent == .full))) (some block.parentRoot, none) :=
      BlockTree.payloadTree_isChild_some.mpr rfl
    exact hc.disjoint hd (by simp) ⟨1, up⟩ h
  have tallied := justifiedTally_of_state justifiedState
  have closed := filterNodeTree_closed (T := nodeTree lower) (·.toModel) tree
    fun _ _ _ ok _ mem => isChild_of_mem_getNodeChildren gloas ok mem
  have boostedNode : store.boostedNode config gloas = some (some root, none) := by
    simp [boostedNode, applies, boosted]
  have scoreEq : store.boostScoreOfGloas config gloas = score.toNat := by
    simp [boostScoreOfGloas, applies, proposerScore]
  have notEmpty : ¬ (.glamsterdam ≤ fork ∧ nodes.isEmpty = true) :=
    fun ⟨_, empty⟩ => List.ne_nil_of_mem viable (List.isEmpty_iff.mp empty)
  have headFrom := headOk
  simp only [getHead, tree, notEmpty, ↓reduceIte, bind, Except.bind] at headFrom
  have walked := isAncestor_getHeadFrom_of_beats (target := { root })
    (start := { root := store.justifiedCheckpoint.root }) lower gloas tree viable (.refl _)
    (closed _ viable).1 ?beats headFrom
  · exact BlockTree.payloadTree_ancestor_fst
      ((isAncestor_iff_of_gloas (lower := lower) gloas found walked).mp rfl)
  intro p _ c cIn d dIn _ cChild dChild toward other x y cOk dOk
  obtain ⟨cNode, cWeight, cTie⟩ := weighNode_ok_iff.mp cOk
  obtain ⟨dNode, dWeight, dTie⟩ := weighNode_ok_iff.mp dOk
  obtain ⟨-, ⟨cBlock, cFound⟩, -⟩ := filterNodeTree_mem tree c cIn
  obtain ⟨-, ⟨dBlock, dFound⟩, -⟩ := filterNodeTree_mem tree d dIn
  cases cDecision : store.isPreviousSlotPayloadDecision config c with
  | error e => simp [getWeight, gloas, cDecision, bind, Except.bind] at cWeight
  | ok cVerdict =>
  cases cVerdict with
  | false =>
    have cValue := getWeight_eq_weight_withBoost_of_gloas (lower := lower) gloas cDecision
      tallied cFound nodes cWeight
    rw [boostedNode, scoreEq] at cValue
    refine compareWeighted_eq_lt (Prod.Lex.toLex_lt_toLex.mpr (.inl ?_))
    rw [cValue]
    cases dDecision : store.isPreviousSlotPayloadDecision config d with
    | error e => simp [getWeight, gloas, dDecision, bind, Except.bind] at dWeight
    | ok dVerdict =>
    cases dVerdict with
    | true =>
      rw [getWeight_of_payloadDecision gloas dDecision, Except.ok.injEq] at dWeight
      rw [← dWeight, UInt64.toNat_zero, weight_withBoost, ite_eq_left ⟨_, rfl, toward⟩]
      exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) light) (Nat.le_add_left _ _)
    | false =>
      have dValue := getWeight_eq_weight_withBoost_of_gloas (lower := lower) gloas dDecision
        tallied dFound nodes dWeight
      rw [boostedNode, scoreEq] at dValue
      rw [dValue]
      refine weight_withBoost_lt_of_conflicting_off cChild dChild other toward
        (G := nodeView lower nodes) ?_ light near rival
      intro same
      have dp := congrArg Prod.fst same
      simp only [ForkChoiceNode.toModel, Option.some.injEq] at dp
      have dNot : d.payloadStatus ≠ .pending := fun h => by
        simp [ForkChoiceNode.toModel, h, PayloadStatus.toStatus] at same
      rw [dp, parentFound, Option.some.injEq] at dFound
      subst dFound
      have decision := isPreviousSlotPayloadDecision_of_previous (root := d.root)
        (dp ▸ parentFound) previous current dNot
      rw [decision] at dDecision
      cases dDecision
  | true =>
  obtain ⟨cNotPending, cHeld, next, cHeldFound, nextOk, nowOk⟩ :=
    isPreviousSlotPayloadDecision_eq_true cDecision
  rw [cFound, Option.some.injEq] at cHeldFound
  subst cHeldFound
  rw [current, Except.ok.injEq] at nowOk
  subst nowOk
  have nextNat := (Uint64.addChecked_ok_iff.mp nextOk).2
  obtain ⟨cRoot, cStatus⟩ := c
  obtain ⟨dRoot, dStatus⟩ := d
  simp only at cNotPending cFound dFound nextNat cDecision cNode dNode cWeight dWeight cTie dTie
  have notTarget : ForkChoiceNode.toModel ⟨cRoot, cStatus⟩ ≠ (some root, none) := by
    simp [ForkChoiceNode.toModel, PayloadStatus.toStatus_of_ne_pending cNotPending]
  have aboveParent := (toward.eq_or_parent).resolve_left notTarget
  have parentEq : (nodeTree lower).parent (some root, none) =
      (some block.parentRoot, some (store.buildsOnFull (some root))) := by
    rw [nodeTree, BlockTree.payloadTree_parent_none
      (show some root ≠ (blockTree lower).genesis from Option.some_ne_none _),
      blockTree_parent_of found]
  rw [show ForkChoiceNode.toModel { root } = (some root, none) from rfl, parentEq] at aboveParent
  have cModel : ForkChoiceNode.toModel ⟨cRoot, cStatus⟩ =
      (some cRoot, some (cStatus == .full)) := by
    simp [ForkChoiceNode.toModel, PayloadStatus.toStatus_of_ne_pending cNotPending]
  rw [cModel] at aboveParent cChild other
  have one : (1 : UInt64).toNat = 1 := rfl
  rw [one] at nextNat
  have heights := aboveParent.height_le
  change 2 * (blockTree lower).height (some cRoot) + 1 ≤
    2 * (blockTree lower).height (some block.parentRoot) + 1 at heights
  rw [blockTree_height_of cFound] at heights
  have parentBelow := UInt64.lt_iff_toNat_lt.mp (lower root block parent found parentFound)
  have isParent : ((some cRoot, some (cStatus == .full)) : Option Root × Status) =
      (some block.parentRoot, some (store.buildsOnFull (some root))) := by
    by_contra ne
    have strict := aboveParent.height_lt ne
    change 2 * (blockTree lower).height (some cRoot) + 1 <
      2 * (blockTree lower).height (some block.parentRoot) + 1 at strict
    rw [blockTree_height_of cFound, blockTree_height_of parentFound] at strict
    omega
  simp only [Prod.mk.injEq, Option.some.injEq] at isParent
  obtain ⟨rfl, cBuilt⟩ := isParent
  have built : store.buildsOnFull (some root) = (parentPayloadStatus block parent == .full) := by
    simp [buildsOnFull, found, parentFound]
  rw [built] at cBuilt
  have pEq : p.toModel = (some block.parentRoot, none) := by
    rw [← cChild.2]
    rfl
  rw [pEq] at dChild
  have dNotPending : dStatus ≠ .pending := by
    rintro rfl
    exact BlockTree.not_payloadTree_isChild_none_none dChild
  have dModel : ForkChoiceNode.toModel ⟨dRoot, dStatus⟩ =
      (some dRoot, some (dStatus == .full)) := by
    simp [ForkChoiceNode.toModel, PayloadStatus.toStatus_of_ne_pending dNotPending]
  rw [dModel] at dChild other
  have dParent := BlockTree.payloadTree_isChild_some.mp dChild
  simp only [Prod.mk.injEq, Option.some.injEq, and_true] at dParent
  subst dParent
  have dDecision := isPreviousSlotPayloadDecision_of_previous (status := dStatus) cFound nextOk
    current dNotPending
  rw [getWeight_of_payloadDecision gloas cDecision, Except.ok.injEq] at cWeight
  rw [getWeight_of_payloadDecision gloas dDecision, Except.ok.injEq] at dWeight
  refine compareWeighted_eq_lt (Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨?_,
    Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨?_, ?_⟩)⟩))
  · rw [← cWeight, ← dWeight]
  · rw [cNode, dNode]
  have differ : dStatus ≠ cStatus := fun same => other (by rw [same])
  cases extendOk : store.shouldExtendPayload config gloas block.parentRoot with
  | error e =>
    cases cStatus <;> cases dStatus <;> simp_all [tiebreaker, getPayloadStatusTiebreaker, bind,
      Except.bind, pure, Except.pure]
  | ok extend =>
  have follows := decided parent extend parentFound extendOk
  cases cStatus <;> cases dStatus <;> simp_all [tiebreaker, getPayloadStatusTiebreaker, bind,
    Except.bind, pure, Except.pure] <;> rw [← cTie, ← dTie] <;> decide

/-- A node cannot descend from both payload nodes of the same block. -/
private theorem not_isAncestor_empty_and_full (gloas : .glamsterdam ≤ fork)
    {node : ForkChoiceNode} {root : Root} {block : BeaconBlock preset fork}
    (found : store.blocks[root]? = some block)
    (empty : store.isAncestor node { root, payloadStatus := .empty } = .ok true)
    (full : store.isAncestor node { root, payloadStatus := .full } = .ok true) : False := by
  simp only [Store.isAncestor, Store.block_ok_iff.mpr found, gloas, ↓reduceIte, bind,
    Except.bind] at empty full
  cases walk : store.getAncestor node block.slot with
  | error e => simp [walk] at empty
  | ok ancestor =>
    simp only [walk, pure, Except.pure, Except.ok.injEq] at empty full
    cases status : ancestor.payloadStatus <;> simp_all

/-- When the head is a node of `block`, `block` builds on the parent payload the store extends. -/
private theorem extend_eq_parentPayloadStatus_of_getHead
    -- Parents lie strictly below their children, and the fork is Gloas or later.
    (lower : store.ParentsBelow) (gloas : .glamsterdam ≤ fork)
    -- The filtered nodes, head, block root, block, parent and payload decision.
    {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    {root : Root} {block parent : BeaconBlock preset fork} {extend : Bool}
    -- The viable filtered node tree is `nodes`.
    (tree : store.getFilteredNodeTree config = .ok nodes)
    -- The store holds `block` at `root` and `parent` at `block.parentRoot`.
    (found : store.blocks[root]? = some block)
    -- The store holds the parent block.
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    -- `parent` is of the slot immediately before `block`, which is the current slot.
    (previous : Uint64.addChecked parent.slot 1 = .ok block.slot)
    -- The current slot is the slot of `block`.
    (current : store.getCurrentSlot config = .ok block.slot)
    -- The store decides `extend` for `parent`, and that payload node is viable.
    (extendOk : store.shouldExtendPayload config gloas block.parentRoot = .ok extend)
    -- The extended payload node of the parent is in `nodes`.
    (extended : { root := block.parentRoot, payloadStatus := if extend then .full else .empty } ∈
      nodes)
    -- The head is `head`, and its root is `root`.
    (headOk : store.getHead config = .ok head) (same : head.root = root) :
    -- Then `block` builds on the full parent payload exactly when `extend` is true.
    extend = (parentPayloadStatus block parent == .full) := by
  subst same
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
  cases extend with
  | true =>
    have full := isAncestor_full_getHead_of_shouldExtendPayload lower parentFound previous
      current extendOk tree extended headOk through
    cases status : parentPayloadStatus block parent with
    | full => rfl
    | pending => exact absurd status notPending
    | empty => exact (not_isAncestor_empty_and_full gloas parentFound (status ▸ down) full).elim
  | false =>
    have empty := (isAncestor_empty_getHead_of_not_shouldExtendPayload lower parentFound
      previous current extendOk tree extended headOk through).1
    cases status : parentPayloadStatus block parent with
    | empty => rfl
    | pending => exact absurd status notPending
    | full => exact (not_isAncestor_empty_and_full gloas parentFound empty (status ▸ down)).elim

/-- A boosted Gloas leaf with a previous-slot parent is the head iff it builds on the extended side.

Conflicting votes on or below the rival payload node are ignored, whatever their stake. -/
theorem getHead_root_eq_iff_of_boost_off_rival_of_gloas
    -- The nodes, the head, the boosted root, its block, its parent, the boost score and `extend`.
    {nodes : List ForkChoiceNode} {head : ForkChoiceNode} {root : Root}
    {block parent : BeaconBlock preset fork} {score : Gwei} {extend : Bool}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The justified state is `state`: the validators that count and their stakes come from it.
    (justifiedState : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- The nodes that lead to a viable leaf are `nodes`.
    (tree : store.getFilteredNodeTree config = .ok nodes)
    -- The pending node of the block at `root` is among them.
    (viable : { root } ∈ nodes)
    -- The store boosts the block at `root`.
    (boosted : store.proposerBoostRoot = root)
    -- The boost applies.
    (applies : store.shouldApplyProposerBoost config gloas = .ok true)
    -- The score of the boost is `score`.
    (proposerScore : store.getProposerScore config = .ok score)
    -- The store holds the boosted block `block`.
    (found : store.blocks[root]? = some block)
    -- The store holds the parent `parent` of the boosted block.
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    -- The parent is from the slot immediately before `block`.
    (previous : Uint64.addChecked parent.slot 1 = .ok block.slot)
    -- The boosted block is of the current slot.
    (current : store.getCurrentSlot config = .ok block.slot)
    -- No block of the store builds on the boosted block.
    (leaf : ∀ (child : Root) (b : BeaconBlock preset fork), store.blocks[child]? = some b →
      b.parentRoot ≠ root)
    -- The store chooses `extend` on the parent's payload, and that payload node is viable.
    (extendOk : store.shouldExtendPayload config gloas block.parentRoot = .ok extend)
    -- The payload node of the parent that the store extends is viable.
    (extended : { root := block.parentRoot, payloadStatus := if extend then .full else .empty } ∈
      nodes)
    -- Conflicting votes outside the parent's rival payload subtree weigh less than the boost.
    (light : store.stakeAgainstNodeOffRival lower state root block parent < score.toNat)
    -- The head of the store is `head`.
    (headOk : store.getHead config = .ok head) :
    -- Then the head is `root` exactly when `block` builds on the parent node the store extends.
    head.root = root ↔ extend = (parentPayloadStatus block parent == .full) := by
  refine ⟨extend_eq_parentPayloadStatus_of_getHead lower gloas tree found parentFound previous
    current extendOk extended headOk, fun agrees =>
      eq_of_ancestor_of_leaf lower leaf (ancestor_getHead_of_boost_off_rival_of_gloas lower gloas
        justifiedState tree viable boosted applies proposerScore found parentFound previous current
        (fun p x hp hx => ?_) light headOk)⟩
  rw [parentFound, Option.some.injEq] at hp
  rw [extendOk, Except.ok.injEq] at hx
  exact hp ▸ hx ▸ agrees

end Store

end EthLib.Consensus
