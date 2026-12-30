module

public import EthLib.Consensus.ForkChoice.Head
import EthLib.Base.Proofs.FilterM
public import EthLib.Base.Proofs.MapM
public import EthLib.Consensus.Proofs.ForkChoice.Store

/-!
# Proofs: the head of the fork choice

These proofs cover the children of a node, their weights, the boost and the walk to the head.

The heaviest of a list of weighted nodes keeps its root under any order of the list.

At every fork, the head descends from the justified block.

The head has no child among the viable nodes, so the walk stops only at a leaf.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork}

/-- The heavier of two weighted nodes is at least as large as the first. -/
theorem heavier_ge_left (a b : WeightedNode) :
    (compareWeighted (heavier a b) a).isGE := by
  unfold heavier
  split
  · rename_i lt
    rw [Std.OrientedCmp.eq_swap (cmp := compareWeighted), lt]
    rfl
  · rw [Std.ReflCmp.compare_self (cmp := compareWeighted)]
    rfl

/-- The heavier of two weighted nodes is at least as large as the second. -/
theorem heavier_ge_right (a b : WeightedNode) :
    (compareWeighted (heavier a b) b).isGE := by
  unfold heavier
  split
  · rw [Std.ReflCmp.compare_self (cmp := compareWeighted)]
    rfl
  · rename_i notLt
    revert notLt
    cases compareWeighted a b <;> simp

/-- The heavier of two weighted nodes is one of them. -/
theorem heavier_eq (a b : WeightedNode) : heavier a b = a ∨ heavier a b = b := by
  unfold heavier
  split <;> simp

/-- Folding the choice over a list returns an element of the list. -/
theorem foldl_heavier_mem (first : WeightedNode) (rest : List WeightedNode) :
    rest.foldl heavier first ∈ first :: rest := by
  induction rest generalizing first with
  | nil => simp
  | cons x rest ih =>
    rw [List.foldl_cons]
    have := ih (heavier first x)
    simp only [List.mem_cons] at this ⊢
    rcases heavier_eq first x with same | same <;> rw [same] at this ⊢
    · rcases this with h | h
      · exact .inl h
      · exact .inr (.inr h)
    · rcases this with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr h)

/-- No element of the list is above the result of the fold. -/
theorem foldl_heavier_ge (first : WeightedNode) (rest : List WeightedNode) :
    ∀ x ∈ first :: rest, (compareWeighted (rest.foldl heavier first) x).isGE := by
  induction rest generalizing first with
  | nil =>
    intro x mem
    rw [List.mem_singleton.mp mem, List.foldl_nil,
      Std.ReflCmp.compare_self (cmp := compareWeighted)]
    rfl
  | cons y rest ih =>
    intro x mem
    have step := ih (heavier first y)
    rw [List.foldl_cons]
    simp only [List.mem_cons] at mem
    rcases mem with rfl | rfl | mem
    · exact Std.TransCmp.isGE_trans (step _ List.mem_cons_self) (heavier_ge_left _ _)
    · exact Std.TransCmp.isGE_trans (step _ List.mem_cons_self) (heavier_ge_right _ _)
    · exact step x (List.mem_cons_of_mem _ mem)

/-- The fold keeps its first entry when no element of the list is above it. -/
theorem foldl_heavier_eq_of_maximal {first : WeightedNode} {rest : List WeightedNode}
    (maximal : ∀ x ∈ rest, (compareWeighted first x).isGE) :
    rest.foldl heavier first = first := by
  induction rest with
  | nil => rfl
  | cons x rest ih =>
    have keepsFirst : heavier first x = first := by
      unfold heavier
      split
      · rename_i smaller
        have ge := maximal x List.mem_cons_self
        rw [smaller] at ge
        exact absurd ge (by decide)
      · rfl
    rw [List.foldl_cons, keepsFirst]
    exact ih fun y mem => maximal y (List.mem_cons_of_mem x mem)

/-- The choice returns the node of an element of the list, and no element is above it. -/
theorem chooseHeaviest_some {weighted : List WeightedNode} {chosen : ForkChoiceNode}
    (found : chooseHeaviest weighted = some chosen) :
    ∃ weight tiebreaker, ({ node := chosen, weight, tiebreaker } : WeightedNode) ∈ weighted ∧
      ∀ x ∈ weighted, (compareWeighted { node := chosen, weight, tiebreaker } x).isGE := by
  cases weighted with
  | nil => cases found
  | cons first rest =>
    simp only [chooseHeaviest, Option.some.injEq] at found
    subst found
    exact ⟨_, _, foldl_heavier_mem first rest, foldl_heavier_ge first rest⟩

/-- The choice returns none only on the empty list. -/
theorem chooseHeaviest_eq_none {weighted : List WeightedNode} :
    chooseHeaviest weighted = none ↔ weighted = [] := by
  cases weighted <;> simp [chooseHeaviest]

/-! ## The order of the weighted nodes -/

/-- Two weighted nodes compare equal exactly when their weights, roots and tiebreakers agree. -/
theorem compareWeighted_eq_eq_iff {a b : WeightedNode} :
    compareWeighted a b = .eq ↔
      a.weight = b.weight ∧ a.node.root = b.node.root ∧ a.tiebreaker = b.tiebreaker := by
  simp only [compareWeighted, compareLex, compareOn, Ordering.then_eq_eq,
    Std.LawfulEqCmp.compare_eq_iff_eq]

/-- A projection that agrees on tied entries gives the same result after a permutation. -/
private theorem chooseHeaviest_map_eq_of_perm {α : Type} (project : ForkChoiceNode → α)
    {weighted reordered : List WeightedNode} (perm : weighted.Perm reordered)
    (agree : ∀ a ∈ weighted, ∀ b ∈ weighted, compareWeighted a b = .eq →
      project a.node = project b.node) :
    (chooseHeaviest weighted).map project = (chooseHeaviest reordered).map project := by
  cases left : chooseHeaviest weighted with
  | none =>
    rw [chooseHeaviest_eq_none.mp left] at perm
    rw [chooseHeaviest_eq_none.mpr perm.nil_eq.symm]
  | some a =>
    cases right : chooseHeaviest reordered with
    | none =>
      rw [chooseHeaviest_eq_none.mp right] at perm
      rw [chooseHeaviest_eq_none.mpr perm.eq_nil] at left
      cases left
    | some b =>
      obtain ⟨_, _, memA, maxA⟩ := chooseHeaviest_some left
      obtain ⟨_, _, memB, maxB⟩ := chooseHeaviest_some right
      have tied := Std.OrientedCmp.isGE_antisymm (maxA _ (perm.mem_iff.mpr memB))
        (maxB _ (perm.mem_iff.mp memA))
      exact congrArg some (agree _ memA _ (perm.mem_iff.mpr memB) tied)

/-- Permuting the weighted nodes preserves the chosen block root. -/
theorem chooseHeaviest_root_eq_of_perm {weighted reordered : List WeightedNode}
    (perm : weighted.Perm reordered) :
    (chooseHeaviest weighted).map ForkChoiceNode.root =
      (chooseHeaviest reordered).map ForkChoiceNode.root :=
  chooseHeaviest_map_eq_of_perm ForkChoiceNode.root perm
    fun _ _ _ _ tied => (compareWeighted_eq_eq_iff.mp tied).2.1

/-- Permuting the weighted nodes preserves the choice when tied entries name the same node. -/
theorem chooseHeaviest_eq_of_perm {weighted reordered : List WeightedNode}
    (perm : weighted.Perm reordered)
    (sameNode : ∀ a ∈ weighted, ∀ b ∈ weighted,
      compareWeighted a b = .eq → a.node = b.node) :
    chooseHeaviest weighted = chooseHeaviest reordered := by
  simpa using chooseHeaviest_map_eq_of_perm id perm sameNode

/-- Permuting the weighted nodes preserves the choice when a root and a tiebreaker name one node. -/
theorem chooseHeaviest_eq_of_perm_of_root_tiebreaker_injective
    {weighted reordered : List WeightedNode} (perm : weighted.Perm reordered)
    (injective : ∀ a ∈ weighted, ∀ b ∈ weighted,
      a.node.root = b.node.root → a.tiebreaker = b.tiebreaker → a.node = b.node) :
    chooseHeaviest weighted = chooseHeaviest reordered :=
  chooseHeaviest_eq_of_perm perm fun a memA b memB tied =>
    have ⟨_, sameRoot, sameTie⟩ := compareWeighted_eq_eq_iff.mp tied
    injective a memA b memB sameRoot sameTie

/-- A node is chosen from some permutation exactly when it has a maximal entry in the list. -/
theorem exists_perm_chooseHeaviest_eq_some_iff {weighted : List WeightedNode}
    {chosen : ForkChoiceNode} :
    (∃ reordered, reordered.Perm weighted ∧ chooseHeaviest reordered = some chosen) ↔
      ∃ weight tiebreaker,
        ({ node := chosen, weight, tiebreaker } : WeightedNode) ∈ weighted ∧
        ∀ x ∈ weighted, (compareWeighted { node := chosen, weight, tiebreaker } x).isGE := by
  constructor
  · rintro ⟨reordered, perm, found⟩
    obtain ⟨weight, tiebreaker, member, maximal⟩ := chooseHeaviest_some found
    exact ⟨weight, tiebreaker, perm.mem_iff.mp member,
      fun x mem => maximal x (perm.mem_iff.mpr mem)⟩
  · rintro ⟨_, _, member, maximal⟩
    have perm := (List.perm_cons_erase member).symm
    refine ⟨_, perm, ?_⟩
    rw [chooseHeaviest, foldl_heavier_eq_of_maximal fun x mem =>
      maximal x (perm.mem_iff.mp (List.mem_cons_of_mem _ mem))]

namespace Store

variable {config : Config} {store : Store preset fork}

variable {tally : Except ForkChoiceError VoteTally}

/-- The lookup of the state of a checkpoint succeeds exactly when the store holds it. -/
theorem checkpointState_ok_iff {checkpoint : Checkpoint} {state : BeaconState preset fork} :
    store.checkpointState checkpoint = .ok state ↔
      store.checkpointStates[checkpoint]? = some state := by
  unfold checkpointState
  cases store.checkpointStates[checkpoint]? <;>
    simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure]

/-- The node that a vote supports is a node of the block of the vote. -/
theorem getSupportedNode_root {message : LatestMessage fork} {node : ForkChoiceNode}
    (supported : store.getSupportedNode message = .ok node) : node.root = message.root := by
  unfold getSupportedNode at supported
  by_cases gloas : .glamsterdam ≤ fork
  · simp only [gloas, ↓reduceDIte, bind, Except.bind] at supported
    cases known : store.block message.root with
    | error e => simp [known] at supported
    | ok block =>
      rw [known] at supported
      by_cases lt : block.slot < message.slot gloas <;>
        simp only [lt, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at supported <;>
        rw [← supported]
  · simp only [gloas, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at supported
    rw [← supported]

/-- Before Gloas a vote supports the pending node of its block. -/
theorem getSupportedNode_of_lt {message : LatestMessage fork} (before : fork < .glamsterdam) :
    store.getSupportedNode message = .ok { root := message.root } := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  simp [getSupportedNode, later, pure, Except.pure]

/-- From Gloas a vote from the slot of its known block supports the pending node of the block. -/
theorem getSupportedNode_of_same_slot {message : LatestMessage fork}
    {block : BeaconBlock preset fork} (gloas : .glamsterdam ≤ fork)
    (found : store.blocks[message.root]? = some block)
    (notLater : message.slot gloas ≤ block.slot) :
    store.getSupportedNode message = .ok { root := message.root } := by
  simp [getSupportedNode, gloas, Store.block, found, UInt64.not_lt.mpr notLater, bind, Except.bind,
    pure, Except.pure]

/-- From Gloas a vote from a later slot than its known block supports the full or the empty node.

It is full when the vote says that the payload is present. -/
theorem getSupportedNode_of_lt_slot {message : LatestMessage fork}
    {block : BeaconBlock preset fork} (gloas : .glamsterdam ≤ fork)
    (found : store.blocks[message.root]? = some block) (later : block.slot < message.slot gloas) :
    store.getSupportedNode message =
      .ok { root := message.root
            payloadStatus := if message.payloadPresent gloas then .full else .empty } := by
  simp [getSupportedNode, gloas, Store.block, found, later, bind, Except.bind, pure, Except.pure]

/-- A vote for a held block supports a node. -/
theorem getSupportedNode_exists {message : LatestMessage fork}
    {block : BeaconBlock preset fork} (found : store.blocks[message.root]? = some block) :
    ∃ node, store.getSupportedNode message = .ok node := by
  by_cases gloas : .glamsterdam ≤ fork
  · by_cases lt : block.slot < message.slot gloas
    · exact ⟨_, getSupportedNode_of_lt_slot gloas found lt⟩
    · exact ⟨_, getSupportedNode_of_same_slot gloas found (UInt64.not_lt.mp lt)⟩
  · exact ⟨_, getSupportedNode_of_lt (Nat.lt_of_not_le gloas)⟩

/-- A supported node descends from a pending node exactly as the vote's block does, at every fork.
-/
theorem isAncestor_getSupportedNode {message : LatestMessage fork} {node : ForkChoiceNode}
    (supported : store.getSupportedNode message = .ok node) (root : Root) :
    store.isAncestor node { root } =
      store.isAncestor { root := message.root } { root } := by
  by_cases gloas : .glamsterdam ≤ fork
  · rw [isAncestor_head_pending gloas, getSupportedNode_root supported]
  · rw [getSupportedNode_of_lt (Nat.lt_of_not_le gloas), Except.ok.injEq] at supported
    rw [← supported]

/-- From Gloas a vote for a block the store does not hold supports no node. -/
theorem getSupportedNode_of_unknown {message : LatestMessage fork} (gloas : .glamsterdam ≤ fork)
    (missing : store.blocks[message.root]? = none) :
    store.getSupportedNode message = .error (.unknownBlock message.root) := by
  simp [getSupportedNode, gloas, Store.block, missing, bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw]

/-- Before Gloas the children of a node are the pending nodes of the known blocks built on it.

The parent root of each such block is the root of the node. -/
theorem mem_getNodeChildren {node child : ForkChoiceNode} {children : List ForkChoiceNode}
    (before : fork < .glamsterdam) (found : store.getNodeChildren node = .ok children) :
    child ∈ children ↔ child.payloadStatus = .pending ∧
      ∃ block, store.blocks[child.root]? = some block ∧ block.parentRoot = node.root := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  simp only [getNodeChildren, later, false_and, ↓reduceDIte, ↓reduceIte, pure, Except.pure,
    Except.ok.injEq] at found
  subst found
  obtain ⟨root, status⟩ := child
  simp only [List.mem_map, List.mem_filter, Prod.exists,
    Std.TreeMap.mem_toList_iff_getElem?_eq_some, decide_eq_true_eq, ForkChoiceNode.mk.injEq]
  constructor
  · rintro ⟨r, block, ⟨found, parent⟩, rfl, rfl⟩
    exact ⟨rfl, block, found, parent⟩
  · rintro ⟨rfl, block, found, parent⟩
    exact ⟨root, block, ⟨found, parent⟩, rfl, rfl⟩

/-- From Gloas the children of a pending node are its empty node, then its full node.

The full node is there only when the store has verified the payload. -/
theorem getNodeChildren_of_pending {node : ForkChoiceNode} (gloas : .glamsterdam ≤ fork)
    (pending : node.payloadStatus = .pending) :
    store.getNodeChildren node = .ok ({ root := node.root, payloadStatus := .empty } ::
      if store.isPayloadVerified gloas
          node.root then [{ root := node.root, payloadStatus := .full }] else []) := by
  simp [getNodeChildren, gloas, pending, pure, Except.pure]

/-- From Gloas the children of an empty or full node are the pending nodes of known blocks. -/
theorem mem_getNodeChildren_of_gloas {node child : ForkChoiceNode}
    {children : List ForkChoiceNode}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The node is empty or full, not pending.
    (notPending : node.payloadStatus ≠ .pending)
    -- The children of the node are `children`.
    (found : store.getNodeChildren node = .ok children) :
    -- A node is one of these children exactly when it is pending and the facts below hold.
    child ∈ children ↔ child.payloadStatus = .pending ∧
      -- The store holds a block at its root.
      ∃ block parent, store.blocks[child.root]? = some block ∧
        -- That block has the block of the node as parent.
        block.parentRoot = node.root ∧
        -- The store holds the block of the node.
        store.blocks[node.root]? = some parent ∧
        -- The block builds on the payload status of the node.
        parentPayloadStatus block parent = node.payloadStatus := by
  simp only [getNodeChildren, gloas, notPending, and_false, ↓reduceDIte, true_and] at found
  obtain ⟨root, status⟩ := child
  split at found
  · rw [bind_ok_iff] at found
    obtain ⟨parent, parentOk, found⟩ := found
    rw [block_ok_iff] at parentOk
    simp only [pure, Except.pure, Except.ok.injEq] at found
    subst found
    simp only [List.mem_filterMap, List.mem_filter, Prod.exists,
      Std.TreeMap.mem_toList_iff_getElem?_eq_some, decide_eq_true_eq]
    constructor
    · rintro ⟨r, block, ⟨blockFound, parentRoot⟩, choice⟩
      split at choice
      · cases choice
        exact ⟨rfl, block, parent, blockFound, parentRoot, parentOk, ‹_›⟩
      · cases choice
    · rintro ⟨rfl, block, other, blockFound, parentRoot, otherFound, built⟩
      rw [parentOk, Option.some.injEq] at otherFound
      subst otherFound
      exact ⟨root, block, ⟨blockFound, parentRoot⟩, by simp [built]⟩
  · -- No block builds on the node's block, so the node has no child.
    rename_i nonempty
    have empty : (store.blocks.toList.filter fun (_, block) =>
        decide (block.parentRoot = node.root)) = [] := by
      simp only [List.isEmpty_eq_false_iff, Bool.not_eq_true'] at nonempty
      exact Classical.byContradiction nonempty
    simp only [empty, List.map_nil, pure, Except.pure, Except.ok.injEq] at found
    subst found
    simp only [List.not_mem_nil, false_iff, not_and, not_exists]
    intro _ block _ blockFound parentRoot
    have built : (root, block) ∈ store.blocks.toList.filter fun (_, block) =>
        decide (block.parentRoot = node.root) :=
      List.mem_filter.mpr ⟨Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr blockFound,
        by simp [parentRoot]⟩
    rw [empty] at built
    cases built

/-- From Gloas, a full child of a node has a root whose payload the store has verified. -/
theorem isPayloadVerified_of_mem_getNodeChildren
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {node child : ForkChoiceNode} {children : List ForkChoiceNode}
    -- The children of the node are `children`.
    (found : store.getNodeChildren node = .ok children)
    -- The child is one of them, and it is full.
    (mem : child ∈ children) (full : child.payloadStatus = .full) :
    -- Then the store has verified the payload of the child.
    store.isPayloadVerified gloas child.root = true := by
  by_cases pending : node.payloadStatus = .pending
  · -- A pending node has its full node as a child only once the payload is verified.
    rw [getNodeChildren_of_pending gloas pending, Except.ok.injEq] at found
    subst found
    simp only [List.mem_cons] at mem
    rcases mem with same | rest
    · rw [same] at full
      cases full
    · split at rest
      · rename_i verified
        rw [List.mem_singleton.mp rest]
        exact verified
      · cases rest
  · -- A node that is not pending has only pending children.
    have := ((mem_getNodeChildren_of_gloas gloas pending found).mp mem).1
    rw [full] at this
    cases this

/-- The children of a node can be computed when the store holds its block. -/
theorem getNodeChildren_ok_of_known {root : Root} {status : PayloadStatus}
    {block : BeaconBlock preset fork} (found : store.blocks[root]? = some block) :
    ∃ children, store.getNodeChildren { root, payloadStatus := status } = .ok children := by
  unfold Store.getNodeChildren
  split
  · exact ⟨_, rfl⟩
  · dsimp only
    split
    · simp [Store.block, found, bind, Except.bind, pure, Except.pure]
    · exact ⟨_, rfl⟩

/-- The tally of the justified state, when the store holds that state. -/
theorem justifiedTally_of_state {state : BeaconState preset fork}
    (justifiedState : store.checkpointState store.justifiedCheckpoint = .ok state) :
    store.justifiedTally = .ok (store.tallyVotes state) := by
  simp [justifiedTally, justifiedState, bind, Except.bind, pure, Except.pure]

/-- Without the justified state, the justified tally fails with `unknownCheckpointState`. -/
theorem justifiedTally_of_missing_justified
    (missing : store.checkpointStates[store.justifiedCheckpoint]? = none) :
    store.justifiedTally = .error (.unknownCheckpointState store.justifiedCheckpoint) := by
  simp [justifiedTally, checkpointState, missing, bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw]

/-- Before Gloas and without a boost, the weight of a node is its votes in the given tally. -/
theorem getWeight_of_no_boost {node : ForkChoiceNode} (before : fork < .glamsterdam)
    (noBoost : store.proposerBoostRoot = Vector.replicate 32 0) :
    store.getWeight config tally node = tally >>= (store.scoreFromTally · node) := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  simp [getWeight, later, noBoost]

/-- From Gloas the empty and the full node of a block from the previous slot weigh nothing. -/
theorem getWeight_of_payloadDecision {node : ForkChoiceNode} (gloas : .glamsterdam ≤ fork)
    (decision : store.isPreviousSlotPayloadDecision config node = .ok true) :
    store.getWeight config tally node = .ok 0 := by
  simp [getWeight, gloas, decision, bind, Except.bind, pure, Except.pure]

/-- From Gloas the weight of a node is its votes in the given tally, without the boost.

The node must not be a payload decision of the previous slot. -/
theorem getWeight_of_not_boost {node : ForkChoiceNode} (gloas : .glamsterdam ≤ fork)
    (decision : store.isPreviousSlotPayloadDecision config node = .ok false)
    (noBoost : store.shouldApplyProposerBoost config gloas = .ok false) :
    store.getWeight config tally node = tally >>= (store.scoreFromTally · node) := by
  simp only [getWeight, gloas, ↓reduceIte, ↓reduceDIte, decision, noBoost, bind, Except.bind]
  cases tally with
  | error e => rfl
  | ok votes =>
    cases score : store.scoreFromTally votes node <;> simp [score, pure, Except.pure]

/-- The slot after a slot below the last one. -/
private theorem nextSlot_toNat {slot : Slot} (fits : slot.toNat + 1 < 2 ^ 64) :
    (slot + 1).toNat = slot.toNat + 1 := by
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt fits]

/-- The checked step to the next slot succeeds below the last slot. -/
private theorem nextSlot_ok {slot : Slot} (fits : slot.toNat + 1 < 2 ^ 64) :
    (Uint64.addChecked slot 1).mapError ForkChoiceError.arith = .ok (slot + 1) := by
  rw [mapError_ok_iff, Uint64.addChecked_ok_iff, nextSlot_toNat fits]
  exact ⟨fits, rfl⟩

/-- A successful filter over the entries of a map, whose test decides a property of each entry. -/
private theorem filterM_entries_ok_iff {β ε : Type} {test : Root × β → Except ε Bool}
    {entries : Std.TreeMap Root β} {known chosen : Root → β → Prop} {out : List (Root × β)}
    -- The filter over the entries succeeds with the list `out`.
    (computed : entries.toList.filterM test = .ok out)
    -- The test of an entry succeeds exactly on a known entry, and passes exactly on a chosen one.
    (element : ∀ root value passes, test (root, value) = .ok passes ↔
      known root value ∧ (passes = true ↔ chosen root value)) :
    -- Every entry is known.
    (∀ root value, entries[root]? = some value → known root value) ∧
      -- The filter keeps nothing exactly when no entry is chosen.
      (out.isEmpty = true ↔
        ∀ root value, entries[root]? = some value → ¬ chosen root value) := by
  have tested := fun root value (entry : entries[root]? = some value) =>
    filterM_ok_of_mem computed (root, value)
      (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr entry)
  refine ⟨fun root value entry => ?_, ?_⟩
  · obtain ⟨passes, passesOk⟩ := tested root value entry
    exact ((element root value passes).mp passesOk).1
  · rw [List.isEmpty_iff, eq_nil_iff_of_filterM_ok computed]
    constructor
    · intro none root value entry picked
      obtain ⟨passes, passesOk⟩ := tested root value entry
      have verdict := ((element root value passes).mp passesOk).2
      exact none (root, value) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr entry)
        (verdict.mpr picked ▸ passesOk)
    · rintro none ⟨root, value⟩ member passesOk
      exact none root value (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member)
        (((element root value true).mp passesOk).2.mp rfl)

/-- A filter over the entries of a map fails only when some entry is not known. -/
private theorem not_known_of_filterM_error {β ε : Type} {test : Root × β → Except ε Bool}
    {entries : Std.TreeMap Root β} {known chosen : Root → β → Prop} {e : ε}
    (computed : entries.toList.filterM test = .error e)
    (element : ∀ root value passes, test (root, value) = .ok passes ↔
      known root value ∧ (passes = true ↔ chosen root value)) :
    ¬ ∀ root value, entries[root]? = some value → known root value := by
  intro all
  classical
  obtain ⟨out, ok⟩ := filterM_exists_ok (test := test) (list := entries.toList)
    fun ⟨root, value⟩ member => by
      have entry := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
      exact ⟨decide (chosen root value),
        (element root value _).mpr ⟨all root value entry, by simp⟩⟩
  rw [computed] at ok
  cases ok

/-- A filter over the entries of a map, then whether it kept nothing.

It succeeds exactly when every entry is known, and it keeps nothing exactly when none is chosen. -/
private theorem filterM_entries_isEmpty_iff {β ε : Type} {test : Root × β → Except ε Bool}
    {entries : Std.TreeMap Root β} (known chosen : Root → β → Prop) {empty : Bool}
    (element : ∀ root value passes, test (root, value) = .ok passes ↔
      known root value ∧ (passes = true ↔ chosen root value)) :
    Except.bind (entries.toList.filterM test) (fun out => Except.ok out.isEmpty) = .ok empty ↔
      (∀ root value, entries[root]? = some value → known root value) ∧
        (empty = true ↔ ∀ root value, entries[root]? = some value → ¬ chosen root value) := by
  cases computed : entries.toList.filterM test with
  | error e =>
    simp only [Except.bind, reduceCtorEq, false_iff, not_and]
    exact fun all => absurd all (not_known_of_filterM_error computed element)
  | ok out =>
    obtain ⟨all, none⟩ := filterM_entries_ok_iff computed element
    simp only [Except.bind, Except.ok.injEq]
    rw [← none]
    exact ⟨fun same => ⟨all, by rw [same]⟩, fun ⟨_, same⟩ => Bool.eq_iff_iff.mpr same.symm⟩

/-- Apart from the parent, no block of the parent's proposer one slot before the child is timely.

The parent is the block at the child's parent root.

Timely means that it arrived in its slot before the deadline of the payload committee.

Such a block is an early equivocation, which stops the boost after a weak parent. -/
def NoEarlyEquivocation (store : Store preset fork) (gloas : .glamsterdam ≤ fork)
    (child parent : BeaconBlock preset fork) : Prop :=
  ∀ (root : Root) (other : BeaconBlock preset fork), store.blocks[root]? = some other →
    (store.ptcTimeliness gloas)[root]? = some true → other.proposerIndex = parent.proposerIndex →
    other.slot.toNat + 1 = child.slot.toNat → root = child.parentRoot

/-- Whether the boost applies, from Gloas, on the blocks of the store and their timeliness. -/
theorem shouldApplyProposerBoost_eq_ok_iff {apply : Bool}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork) :
    -- The check of the boost succeeds with `apply` exactly when one of the cases below holds.
    store.shouldApplyProposerBoost config gloas = .ok apply ↔
      -- Without a boosted block it does not apply.
      store.proposerBoostRoot = Vector.replicate 32 0 ∧ apply = false ∨
      -- Otherwise the store must hold the boosted block and a parent that is not in the last slot.
      store.proposerBoostRoot ≠ Vector.replicate 32 0 ∧ ∃ block parent,
        store.blocks[store.proposerBoostRoot]? = some block ∧
        store.blocks[block.parentRoot]? = some parent ∧
        parent.slot.toNat + 1 < 2 ^ 64 ∧
        -- A parent older than the slot before the boosted block lets the boost apply.
        (parent.slot.toNat + 1 < block.slot.toNat ∧ apply = true ∨
          block.slot.toNat ≤ parent.slot.toNat + 1 ∧
            -- So does a parent of that slot or later that is not weak.
            (store.isHeadWeak config block.parentRoot = .ok false ∧ apply = true ∨
              store.isHeadWeak config block.parentRoot = .ok true ∧
                -- After a weak parent, every block of the store must have its timeliness.
                (∀ (root : Root) (other : BeaconBlock preset fork),
                  store.blocks[root]? = some other →
                  -- That timeliness is the one for the payload committee.
                  ∃ timely, (store.ptcTimeliness gloas)[root]? = some timely ∧
                    -- A timely block of the parent's proposer must not be in the last slot either.
                    (timely = true → other.proposerIndex = parent.proposerIndex →
                      other.slot.toNat + 1 < 2 ^ 64)) ∧
                -- The boost then applies exactly when that proposer did not equivocate early.
                (apply = true ↔ store.NoEarlyEquivocation gloas block parent))) := by
  by_cases zero : store.proposerBoostRoot = Vector.replicate 32 0
  · simp [shouldApplyProposerBoost, zero, pure, Except.pure, eq_comm]
  cases foundBlock : store.blocks[store.proposerBoostRoot]? with
  | none =>
    simp [shouldApplyProposerBoost, zero, Store.block, foundBlock, bind, Except.bind, throw,
      throwThe, MonadExceptOf.throw]
  | some block =>
  cases foundParent : store.blocks[block.parentRoot]? with
  | none =>
    simp [shouldApplyProposerBoost, zero, Store.block, foundBlock, foundParent, bind, Except.bind,
      throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
  | some parent =>
  by_cases overflow : 2 ^ 64 ≤ parent.slot.toNat + 1
  · have fits : ¬ parent.slot.toNat + 1 < 2 ^ 64 := by omega
    cases next : (Uint64.addChecked parent.slot 1) with
    | ok value => exact absurd (Uint64.addChecked_ok_iff.mp next).1 fits
    | error e =>
      simp [shouldApplyProposerBoost, zero, Store.block, foundBlock, foundParent, next, fits,
        bind, Except.bind, pure, Except.pure, Except.mapError]
  have fits : parent.slot.toNat + 1 < 2 ^ 64 := by omega
  by_cases old : parent.slot.toNat + 1 < block.slot.toNat
  · have older : parent.slot + 1 < block.slot := by
      rw [UInt64.lt_iff_toNat_lt, nextSlot_toNat fits]
      exact old
    have notRecent : ¬ block.slot.toNat ≤ parent.slot.toNat + 1 := by omega
    simp [shouldApplyProposerBoost, zero, Store.block, foundBlock, foundParent, nextSlot_ok fits,
      older, old, notRecent, fits, bind, Except.bind, pure, Except.pure, eq_comm]
  have notOlder : ¬ parent.slot + 1 < block.slot := by
    rw [UInt64.lt_iff_toNat_lt, nextSlot_toNat fits]
    exact old
  have recent : block.slot.toNat ≤ parent.slot.toNat + 1 := by omega
  cases weakOk : store.isHeadWeak config block.parentRoot with
  | error e =>
    simp [shouldApplyProposerBoost, zero, Store.block, foundBlock, foundParent, nextSlot_ok fits,
      notOlder, old, fits, weakOk, bind, Except.bind, pure, Except.pure]
  | ok weak =>
  cases weak
  · simp [shouldApplyProposerBoost, zero, Store.block, foundBlock, foundParent, nextSlot_ok fits,
      notOlder, old, fits, weakOk, recent, bind, Except.bind, pure, Except.pure, eq_comm]
  simp only [shouldApplyProposerBoost, zero, Store.block, foundBlock, foundParent, nextSlot_ok fits,
    notOlder, weakOk, bind, Except.bind, pure, Except.pure, ↓reduceIte, Bool.not_true,
    Bool.false_eq_true]
  simp only [ne_eq, zero, not_false_eq_true, true_and, false_and, false_or, Option.some.injEq]
  refine filterM_entries_isEmpty_iff
    (fun root (other : BeaconBlock preset fork) => ∃ timely,
      (store.ptcTimeliness gloas)[root]? = some timely ∧
        (timely = true → other.proposerIndex = parent.proposerIndex →
          other.slot.toNat + 1 < 2 ^ 64))
    (fun root (other : BeaconBlock preset fork) =>
      (store.ptcTimeliness gloas)[root]? = some true ∧
        other.proposerIndex = parent.proposerIndex ∧ other.slot.toNat + 1 = block.slot.toNat ∧
          root ≠ block.parentRoot) ?_ |>.trans ?_
  · intro root other passes
    simp only [ptcTimely]
    cases timeliness : (store.ptcTimeliness gloas)[root]? with
    | none => simp [throw, throwThe, MonadExceptOf.throw]
    | some timely =>
      by_cases same : other.proposerIndex = parent.proposerIndex
      · cases timely
        · simp [pure, Except.pure, same]
        by_cases fitsOther : other.slot.toNat + 1 < 2 ^ 64
        · have slotEq :
              other.slot + 1 = block.slot ↔ other.slot.toNat + 1 = block.slot.toNat := by
            rw [← UInt64.toNat_inj, nextSlot_toNat fitsOther]
          cases passes <;>
            simp [pure, Except.pure, same, fitsOther, nextSlot_ok fitsOther, slotEq]
        · cases next : Uint64.addChecked other.slot 1 with
          | ok value => exact absurd (Uint64.addChecked_ok_iff.mp next).1 fitsOther
          | error e => simp [pure, Except.pure, same, fitsOther, Except.mapError]
      · cases timely <;> simp [pure, Except.pure, same]
  · constructor
    · rintro ⟨all, verdict⟩
      simp only [not_and, Decidable.not_not] at verdict
      exact ⟨block, parent, rfl, foundParent, fits, .inr ⟨recent, .inr ⟨weakOk, all, verdict⟩⟩⟩
    · rintro ⟨_, other, rfl, otherFound, -, branch⟩
      rw [foundParent, Option.some.injEq] at otherFound
      subst otherFound
      rcases branch with ⟨older, -⟩ | ⟨-, ⟨notWeak, -⟩ | ⟨-, all, verdict⟩⟩
      · exact absurd older old
      · exact absurd (weakOk.symm.trans notWeak) (by simp)
      · simp only [not_and, Decidable.not_not]
        exact ⟨all, verdict⟩

/-- Without a boosted block the boost does not apply. -/
theorem shouldApplyProposerBoost_of_zero (gloas : .glamsterdam ≤ fork)
    (noBoost : store.proposerBoostRoot = Vector.replicate 32 0) :
    store.shouldApplyProposerBoost config gloas = .ok false :=
  (shouldApplyProposerBoost_eq_ok_iff gloas).mpr (.inl ⟨noBoost, rfl⟩)

/-- The boost applies when the parent is older than the slot before the boosted block. -/
theorem shouldApplyProposerBoost_of_old_parent {block parent : BeaconBlock preset fork}
    (gloas : .glamsterdam ≤ fork) (boosted : store.proposerBoostRoot ≠ Vector.replicate 32 0)
    (found : store.blocks[store.proposerBoostRoot]? = some block)
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    (old : parent.slot.toNat + 1 < block.slot.toNat) :
    store.shouldApplyProposerBoost config gloas = .ok true :=
  (shouldApplyProposerBoost_eq_ok_iff gloas).mpr <| .inr ⟨boosted, block, parent, found,
    parentFound, Nat.lt_trans old block.slot.toNat_lt, .inl ⟨old, rfl⟩⟩

/-- The boost applies when the parent of the boosted block is not weak.

The parent is at most one slot older than the boosted block. -/
theorem shouldApplyProposerBoost_of_not_weak {block parent : BeaconBlock preset fork}
    (gloas : .glamsterdam ≤ fork) (boosted : store.proposerBoostRoot ≠ Vector.replicate 32 0)
    (found : store.blocks[store.proposerBoostRoot]? = some block)
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    (recent : block.slot.toNat ≤ parent.slot.toNat + 1) (fits : parent.slot.toNat + 1 < 2 ^ 64)
    (notWeak : store.isHeadWeak config block.parentRoot = .ok false) :
    store.shouldApplyProposerBoost config gloas = .ok true :=
  (shouldApplyProposerBoost_eq_ok_iff gloas).mpr <| .inr ⟨boosted, block, parent, found,
    parentFound, fits, .inr ⟨recent, .inl ⟨notWeak, rfl⟩⟩⟩

/-- A weighed node is the node, its weight and its tiebreaker. -/
theorem weighNode_ok_iff {node : ForkChoiceNode} {weighed : WeightedNode} :
    store.weighNode config tally node = .ok weighed ↔ weighed.node = node ∧
      store.getWeight config tally node = .ok weighed.weight ∧
      store.tiebreaker config node = .ok weighed.tiebreaker := by
  obtain ⟨n, w, t⟩ := weighed
  unfold weighNode
  cases store.getWeight config tally node <;> cases store.tiebreaker config node <;>
    simp [bind, Except.bind, pure, Except.pure, eq_comm]

/-- The heaviest child is computed from the weighted children among the given nodes. -/
theorem heaviestChild_eq {nodes : List ForkChoiceNode} {node : ForkChoiceNode}
    {result : Option ForkChoiceNode}
    (found : store.heaviestChild config tally nodes node = .ok result) :
    ∃ children weighted, store.getNodeChildren node = .ok children ∧
      (children.filter (· ∈ nodes)).mapM (store.weighNode config tally) = .ok weighted ∧
      chooseHeaviest weighted = result := by
  unfold heaviestChild at found
  cases hc : store.getNodeChildren node with
  | error e => simp [hc, bind, Except.bind] at found
  | ok children =>
    simp only [hc, bind, Except.bind] at found
    cases hw : (children.filter (· ∈ nodes)).mapM (store.weighNode config tally) with
    | error e => simp [hw] at found
    | ok weighted =>
      simp only [hw, pure, Except.pure, Except.ok.injEq] at found
      exact ⟨children, weighted, rfl, hw, found⟩

/-- The heaviest child of a node is one of its children. -/
theorem mem_children_of_heaviestChild {tally : Except ForkChoiceError VoteTally}
    {node c : ForkChoiceNode} {nodes children : List ForkChoiceNode}
    (found : store.getNodeChildren node = .ok children)
    (best : store.heaviestChild config tally nodes node = .ok (some c)) : c ∈ children := by
  obtain ⟨other, weighted, same, hw, choice⟩ := heaviestChild_eq best
  rw [found, Except.ok.injEq] at same
  subst same
  obtain ⟨w, t, mem, -⟩ := chooseHeaviest_some choice
  obtain ⟨source, member, pair⟩ := mapM_ok_mem hw _ mem
  obtain ⟨rfl, -⟩ := weighNode_ok_iff.mp pair
  exact (List.mem_filter.mp member).1

/-- The heaviest child of a node is one of the given nodes. -/
theorem mem_nodes_of_heaviestChild {tally : Except ForkChoiceError VoteTally}
    {node c : ForkChoiceNode} {nodes : List ForkChoiceNode}
    (best : store.heaviestChild config tally nodes node = .ok (some c)) : c ∈ nodes := by
  obtain ⟨children, weighted, -, hw, choice⟩ := heaviestChild_eq best
  obtain ⟨w, t, mem, -⟩ := chooseHeaviest_some choice
  obtain ⟨source, member, pair⟩ := mapM_ok_mem hw _ mem
  obtain ⟨rfl, -⟩ := weighNode_ok_iff.mp pair
  simpa using (List.mem_filter.mp member).2

/-! ## The first error on the walk -/

/-- A path follows successful comparisons, each to the chosen child of lower rank. -/
inductive HeadPath (store : Store preset fork) (config : Config)
    (tally : Except ForkChoiceError VoteTally) (nodes : List ForkChoiceNode) :
    ForkChoiceNode → ForkChoiceNode → Prop where
  /-- The walk reaches its starting node before any comparison. -/
  | here (node) : HeadPath store config tally nodes node node
  /-- The comparison succeeds and the walk continues at its choice. -/
  | step {node child last}
      (choice : store.heaviestChild config tally nodes node = .ok (some child))
      (lower : store.nodeRank child < store.nodeRank node)
      (rest : HeadPath store config tally nodes child last) :
      HeadPath store config tally nodes node last

/-- Starting at a node the walk reaches gives the same result, including the error. -/
theorem HeadPath.getHeadFrom_eq {nodes : List ForkChoiceNode} {start last : ForkChoiceNode}
    (path : store.HeadPath config tally nodes start last) :
    store.getHeadFrom config tally nodes start = store.getHeadFrom config tally nodes last := by
  induction path with
  | here => rfl
  | step choice lower _ ih =>
    rw [getHeadFrom, choice]
    simpa only [bind, Except.bind, lower, ↓reduceDIte] using ih

/-- A path from a node among the given nodes stays among them. -/
theorem HeadPath.mem {nodes : List ForkChoiceNode} {start last : ForkChoiceNode}
    (path : store.HeadPath config tally nodes start last) (inside : start ∈ nodes) :
    last ∈ nodes := by
  induction path with
  | here => exact inside
  | step choice _ _ ih =>
    exact ih (mem_nodes_of_heaviestChild choice)

/-- The first error of a weight or, after a successful weight, a tiebreaker.

The children are in the order in which the walk weighs them. -/
def FirstChildError (store : Store preset fork) (config : Config)
    (tally : Except ForkChoiceError VoteTally) (children : List ForkChoiceNode)
    (e : ForkChoiceError) : Prop :=
  ∃ i, ∃ hi : i < children.length,
    -- Every earlier child has both a weight and a tiebreaker.
    (∀ k (hk : k < i), ∃ w, store.weighNode config tally children[k] = .ok w) ∧
    -- This child fails on its weight, or on its tiebreaker after a successful weight.
    (store.getWeight config tally children[i] = .error e ∨
      (∃ w, store.getWeight config tally children[i] = .ok w) ∧
        store.tiebreaker config children[i] = .error e)

/-- Weighing the children fails with exactly the first failed weight or tiebreaker. -/
theorem mapM_weighNode_eq_error_iff {children : List ForkChoiceNode} {e : ForkChoiceError} :
    children.mapM (store.weighNode config tally) = .error e ↔
      store.FirstChildError config tally children e := by
  have key (child : ForkChoiceNode) : store.weighNode config tally child = .error e ↔
      store.getWeight config tally child = .error e ∨
        (∃ w, store.getWeight config tally child = .ok w) ∧
          store.tiebreaker config child = .error e := by
    simp [weighNode, bind_eq_error_iff, pure, Except.pure, ← exists_and_right]
  constructor
  · intro failed
    obtain ⟨i, hi, bad, earlier⟩ := mapM_error failed
    exact ⟨i, hi, earlier, (key _).mp bad⟩
  · rintro ⟨i, hi, earlier, bad⟩
    exact mapM_eq_error_of_getElem hi earlier ((key _).mpr bad)

/-- A comparison fails exactly when listing the children or weighing a viable child fails. -/
theorem heaviestChild_eq_error_iff {nodes : List ForkChoiceNode} {node : ForkChoiceNode}
    {e : ForkChoiceError} :
    store.heaviestChild config tally nodes node = .error e ↔
      store.getNodeChildren node = .error e ∨
      ∃ children, store.getNodeChildren node = .ok children ∧
        store.FirstChildError config tally (children.filter (· ∈ nodes)) e := by
  simp [heaviestChild, bind_eq_error_iff, pure, Except.pure, mapM_weighNode_eq_error_iff]

/-- The walk fails at a reached comparison or at the rank check on its chosen child. -/
theorem getHeadFrom_eq_error_iff
    -- The candidate nodes, starting node and exact error.
    {nodes : List ForkChoiceNode} {start : ForkChoiceNode} {e : ForkChoiceError} :
    -- The walk gives this error exactly when it reaches a node where
    store.getHeadFrom config tally nodes start = .error e ↔
      ∃ node, store.HeadPath config tally nodes start node ∧
        -- The comparison fails, or
        (store.heaviestChild config tally nodes node = .error e ∨
        -- The choice succeeds, its rank does not fall, and the error names that child.
        ∃ child, store.heaviestChild config tally nodes node = .ok (some child) ∧
          ¬ store.nodeRank child < store.nodeRank node ∧ e = .parentSlotNotLower child.root) := by
  constructor
  · induction start using getHeadFrom.induct store with
    | _ start ih =>
    intro failed
    rw [getHeadFrom] at failed
    cases pick : store.heaviestChild config tally nodes start with
    | error fault =>
      simp only [pick, bind, Except.bind] at failed
      cases failed
      exact ⟨start, .here _, .inl pick⟩
    | ok choice =>
      cases choice with
      | none => simp [pick, bind, Except.bind, pure, Except.pure] at failed
      | some child =>
        simp only [pick, bind, Except.bind] at failed
        split at failed
        · obtain ⟨last, path, bad⟩ := ih child ‹_› failed
          exact ⟨last, .step pick ‹_› path, bad⟩
        · cases failed
          exact ⟨start, .here _, .inr ⟨child, pick, ‹_›, rfl⟩⟩
  · rintro ⟨node, path, bad⟩
    rw [path.getHeadFrom_eq, getHeadFrom]
    rcases bad with failed | ⟨child, pick, rank, rfl⟩
    · rw [failed]
      rfl
    · simp [pick, rank, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- The first head error, in the viable tree or a comparison on the walk.

The walk checks each viable child in order at each node it reaches. -/
def HeadFailure (store : Store preset fork) (config : Config) (e : ForkChoiceError) : Prop :=
  store.getFilteredNodeTree config = .error e ∨
  ∃ nodes, store.getFilteredNodeTree config = .ok nodes ∧ nodes ≠ [] ∧
    ∃ node, store.HeadPath config store.justifiedTally nodes
      { root := store.justifiedCheckpoint.root } node ∧
    ∃ children, store.getNodeChildren node = .ok children ∧
      store.FirstChildError config store.justifiedTally (children.filter (· ∈ nodes)) e

/-- The walk stops at a node with no child among the given nodes. -/
theorem getHeadFrom_leaf {nodes : List ForkChoiceNode} {start head : ForkChoiceNode}
    (walk : store.getHeadFrom config tally nodes start = .ok head) :
    ∃ children, store.getNodeChildren head = .ok children ∧ ∀ child ∈ children, child ∉ nodes := by
  induction start using getHeadFrom.induct store with
  | _ start ih =>
    rw [getHeadFrom] at walk
    cases found : store.heaviestChild config tally nodes start with
    | error e => simp [found, bind, Except.bind] at walk
    | ok result =>
      obtain ⟨children, weighted, hc, hw, choice⟩ := heaviestChild_eq found
      cases result with
      | none =>
        simp [found, bind, Except.bind, pure, Except.pure] at walk
        subst walk
        rw [chooseHeaviest_eq_none] at choice
        subst choice
        have empty := List.length_eq_zero_iff.mp (mapM_ok_length hw).symm
        refine ⟨children, hc, fun child mem inNodes => ?_⟩
        have : child ∈ children.filter (· ∈ nodes) := List.mem_filter.mpr ⟨mem, by simpa⟩
        rw [empty] at this
        cases this
      | some child =>
        simp only [found, bind, Except.bind] at walk
        split at walk
        · exact ih child ‹_› walk
        · cases walk

/-- The walk returns its starting node or one of the given nodes. -/
theorem getHeadFrom_mem {nodes : List ForkChoiceNode} {start head : ForkChoiceNode}
    (walk : store.getHeadFrom config tally nodes start = .ok head) :
    head = start ∨ head ∈ nodes := by
  induction start using getHeadFrom.induct store with
  | _ start ih =>
    rw [getHeadFrom] at walk
    cases found : store.heaviestChild config tally nodes start with
    | error e => simp [found, bind, Except.bind] at walk
    | ok result =>
      cases result with
      | none =>
        simp [found, bind, Except.bind, pure, Except.pure] at walk
        exact .inl walk.symm
      | some child =>
        simp only [found, bind, Except.bind] at walk
        split at walk
        · rcases ih child ‹_› walk with same | mem
          · obtain ⟨children, weighted, -, hw, choice⟩ := heaviestChild_eq found
            obtain ⟨_, _, mem, -⟩ := chooseHeaviest_some choice
            rw [same]
            obtain ⟨source, member, pair⟩ := mapM_ok_mem hw _ mem
            obtain ⟨rfl, -⟩ := weighNode_ok_iff.mp pair
            exact Or.inr (of_decide_eq_true (List.mem_filter.mp member).2)
          · exact .inr mem
        · cases walk

/-- A nonempty list of viable nodes holds the node it starts from. -/
theorem filterNodeTree_self {node : ForkChoiceNode} {nodes : List ForkChoiceNode}
    (walk : store.filterNodeTree config node = .ok nodes) (nonempty : nodes ≠ []) :
    node ∈ nodes := by
  rw [filterNodeTree, bind_ok_iff] at walk
  obtain ⟨children, -, walk⟩ := walk
  split at walk
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at walk
    obtain ⟨isViable, -, rfl⟩ := walk
    cases isViable
    · exact absurd rfl nonempty
    · exact List.mem_singleton_self _
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at walk
    obtain ⟨viable, -, rfl⟩ := walk
    split
    · exact absurd (by simp_all) nonempty
    · exact List.mem_append_right _ (List.mem_singleton_self _)

/-- A viable node that has children has a viable child. -/
theorem filterNodeTree_child :
    ∀ {node : ForkChoiceNode} {nodes : List ForkChoiceNode},
      store.filterNodeTree config node = .ok nodes →
      ∀ n ∈ nodes, ∀ {children : List ForkChoiceNode}, store.getNodeChildren n = .ok children →
        children ≠ [] → ∃ child ∈ children, child ∈ nodes := by
  intro node
  induction hrank : store.nodeRank node using Nat.strongRecOn generalizing node with
  | _ rank ih =>
  intro nodes walk n mem nChildren nChildrenOk nonempty
  rw [filterNodeTree, bind_ok_iff] at walk
  obtain ⟨children, childrenOk, walk⟩ := walk
  by_cases empty : children.isEmpty
  · simp only [empty, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at walk
    obtain ⟨isViable, -, rfl⟩ := walk
    cases isViable
    · cases mem
    · rw [List.mem_singleton.mp mem, childrenOk, Except.ok.injEq] at nChildrenOk
      subst nChildrenOk
      exact absurd (List.isEmpty_iff.mp empty) nonempty
  simp only [empty, Bool.false_eq_true, ↓reduceIte, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at walk
  obtain ⟨viable, viableOk, rfl⟩ := walk
  have someViable : viable ≠ [] := fun none => by simp [none] at mem
  simp only [List.isEmpty_iff, someViable, ↓reduceIte] at mem ⊢
  -- Each node below a child of the start is a viable node of the start.
  have below : ∀ x ∈ viable, ∃ child ∈ children, ∃ nodesBelow,
      store.nodeRank child < store.nodeRank node ∧
      store.filterNodeTree config child = .ok nodesBelow ∧ x ∈ nodesBelow ∧
      ∀ y ∈ nodesBelow, y ∈ viable := by
    intro x hx
    obtain ⟨child, childMem, nodesBelow, belowOk, xMem⟩ := (mem_of_flatMapM_ok viableOk x).mp hx
    split at belowOk
    · rename_i lowerRank
      refine ⟨child, childMem, nodesBelow, lowerRank, belowOk, xMem, fun y hy => ?_⟩
      exact (mem_of_flatMapM_ok viableOk y).mpr ⟨child, childMem, nodesBelow, by
        simp [lowerRank, belowOk], hy⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at belowOk
  rcases List.mem_append.mp mem with mem | same
  · obtain ⟨child, -, nodesBelow, lowerRank, belowOk, nMem, lift⟩ := below n mem
    obtain ⟨c, cMem, cIn⟩ :=
      ih _ (hrank ▸ lowerRank) rfl belowOk n nMem nChildrenOk nonempty
    exact ⟨c, cMem, List.mem_append_left _ (lift c cIn)⟩
  · -- The start has a viable child, which leads its own viable nodes.
    rw [List.mem_singleton.mp same, childrenOk, Except.ok.injEq] at nChildrenOk
    subst nChildrenOk
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ someViable
    obtain ⟨child, childMem, nodesBelow, -, belowOk, xMem, lift⟩ := below x hx
    have childIn := filterNodeTree_self belowOk (List.ne_nil_of_mem xMem)
    exact ⟨child, childMem, List.mem_append_left _ (lift child childIn)⟩

/-- In a computed tree, every child of a viable node ranks below it. -/
theorem filterNodeTree_child_rank :
    ∀ {node : ForkChoiceNode} {nodes : List ForkChoiceNode},
      store.filterNodeTree config node = .ok nodes → ∀ n ∈ nodes,
        ∀ {children : List ForkChoiceNode}, store.getNodeChildren n = .ok children →
          ∀ c ∈ children, store.nodeRank c < store.nodeRank n := by
  intro node
  induction hrank : store.nodeRank node using Nat.strongRecOn generalizing node with
  | _ rank ih =>
  intro nodes walk n mem nChildren nChildrenOk c cMem
  rw [filterNodeTree, bind_ok_iff] at walk
  obtain ⟨children, childrenOk, walk⟩ := walk
  by_cases empty : children.isEmpty
  · simp only [empty, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at walk
    obtain ⟨isViable, -, rfl⟩ := walk
    cases isViable
    · cases mem
    · rw [List.mem_singleton.mp mem, childrenOk, Except.ok.injEq] at nChildrenOk
      subst nChildrenOk
      rw [List.isEmpty_iff.mp empty] at cMem
      cases cMem
  simp only [empty, Bool.false_eq_true, ↓reduceIte, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at walk
  obtain ⟨viable, viableOk, rfl⟩ := walk
  by_cases none : viable.isEmpty
  · simp [none] at mem
  simp only [none, Bool.false_eq_true, ↓reduceIte] at mem
  rcases List.mem_append.mp mem with mem | same
  · obtain ⟨child, childMem, below, belowOk, nMem⟩ := (mem_of_flatMapM_ok viableOk n).mp mem
    by_cases lowerRank : store.nodeRank child < store.nodeRank node
    · simp only [lowerRank, ↓reduceDIte] at belowOk
      exact ih _ (hrank ▸ lowerRank) rfl belowOk n nMem nChildrenOk c cMem
    · simp [lowerRank, throw, throwThe, MonadExceptOf.throw] at belowOk
  · rw [List.mem_singleton.mp same, childrenOk, Except.ok.injEq] at nChildrenOk
    subst nChildrenOk
    rw [List.mem_singleton.mp same]
    obtain ⟨below, belowOk⟩ := flatMapM_ok_of_mem viableOk c cMem
    by_cases lowerRank : store.nodeRank c < store.nodeRank node
    · exact lowerRank
    · simp [lowerRank, throw, throwThe, MonadExceptOf.throw] at belowOk

/-- From Gloas, when no node is viable, the head is the empty node of the justified block. -/
theorem getHead_of_empty (gloas : .glamsterdam ≤ fork)
    (tree : store.getFilteredNodeTree config = .ok []) :
    store.getHead config =
        .ok { root := store.justifiedCheckpoint.root, payloadStatus := .empty } := by
  simp [getHead, tree, gloas, bind, Except.bind, pure, Except.pure]

/-- From Gloas the children of the empty node of a block can be computed.

This holds when the viable nodes below the pending node of that block can be computed. -/
theorem getNodeChildren_empty_ok {node : ForkChoiceNode} {nodes : List ForkChoiceNode}
    (gloas : .glamsterdam ≤ fork) (pending : node.payloadStatus = .pending)
    (walk : store.filterNodeTree config node = .ok nodes) :
    ∃ children, store.getNodeChildren { root := node.root, payloadStatus := .empty } =
        .ok children := by
  rw [filterNodeTree, getNodeChildren_of_pending gloas pending, bind_ok_iff] at walk
  obtain ⟨_, same, walk⟩ := walk
  rw [Except.ok.injEq] at same
  subst same
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, bind_ok_iff] at walk
  obtain ⟨_, viable, -⟩ := walk
  rw [List.flatMapM_cons, bind_ok_iff] at viable
  obtain ⟨_, below, -⟩ := viable
  split at below
  · rw [filterNodeTree, bind_ok_iff] at below
    obtain ⟨children, childrenOk, -⟩ := below
    exact ⟨children, childrenOk⟩
  · simp [throw, throwThe, MonadExceptOf.throw] at below

/-- A successful walk retains its start and successful child reads along the returned chain. -/
private theorem getHeadFrom_chain_reads
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    {nodes : List ForkChoiceNode}
    {start head : ForkChoiceNode}
    -- The walk from `start` returns the node `head`.
    (walk : store.getHeadFrom config tally nodes start = .ok head)
    -- The node `start` is pending.
    (pending : start.payloadStatus = .pending) {startBlock : BeaconBlock preset fork}
    -- The store holds the block `startBlock` at the root of `start`.
    (found : store.blocks[start.root]? = some startBlock) :
    -- The walk from `head` back to the slot of that block returns `start`.
    store.getAncestor head startBlock.slot = .ok start ∧
      -- Take a slot `targetSlot` at or after the slot of the start block.
      ∀ {target : Root} {targetSlot : Slot},
        startBlock.slot ≤ targetSlot →
        -- The walk from `head` back to that slot returns the pending node of `target`.
        store.getAncestor head targetSlot = .ok { root := target } →
        -- The heaviest child of that pending node among `nodes` is computed without error.
        ∃ result, store.heaviestChild config tally nodes { root := target } = .ok result := by
  induction start using getHeadFrom.induct store generalizing startBlock with
  | _ start ih =>
    rw [getHeadFrom] at walk
    cases chosen : store.heaviestChild config tally nodes start with
    | error e => simp [chosen, bind, Except.bind] at walk
    | ok result =>
      cases result with
      | none =>
        simp [chosen, bind, Except.bind, pure, Except.pure] at walk
        subst walk
        refine ⟨getAncestor_of_le found (UInt64.le_refl _), ?_⟩
        intro target targetSlot below path
        rw [getAncestor_of_le found below] at path
        exact ⟨none, (Except.ok.inj path) ▸ chosen⟩
      | some child =>
        simp only [chosen, bind, Except.bind] at walk
        split at walk
        · rename_i lower
          -- The chosen node is a child of the start: a pending node whose parent is the start.
          obtain ⟨children, weighted, hc, hw, choice⟩ := heaviestChild_eq chosen
          obtain ⟨_, _, mem, -⟩ := chooseHeaviest_some choice
          obtain ⟨source, member, pair⟩ := mapM_ok_mem hw _ mem
          obtain ⟨rfl, -⟩ := weighNode_ok_iff.mp pair
          obtain ⟨childPending, childBlock, childFound, parent⟩ :=
            (mem_getNodeChildren before hc).mp (List.mem_filter.mp member).1
          -- A lower rank between two pending nodes is a higher slot.
          have higher : startBlock.slot < childBlock.slot := by
            dsimp only at childPending childFound
            simp only [nodeRank, childFound, found, childPending, pending, ↓reduceIte] at lower
            have := childBlock.slot.toNat_lt
            have := startBlock.slot.toNat_lt
            rw [UInt64.lt_iff_toNat_lt]
            omega
          obtain ⟨upper, reads⟩ := ih child lower walk childPending childFound
          constructor
          · rw [getAncestor_trans (UInt64.le_of_lt higher) upper,
              getAncestor_parent_of_slot_lt childFound (parent ▸ found) higher,
              parentPayloadStatus_of_lt before, parent, ← pending]
          · intro target targetSlot below path
            by_cases childBelow : childBlock.slot ≤ targetSlot
            · exact reads childBelow path
            · rw [getAncestor_trans (UInt64.le_of_lt (UInt64.not_le.mp childBelow)) upper,
                getAncestor_step childFound childBelow (parent ▸ found) higher,
                parentPayloadStatus_of_lt before, parent] at path
              have startNode : (⟨start.root, .pending⟩ : ForkChoiceNode) = start := by
                cases start
                simp_all
              rw [startNode, getAncestor_of_le found below] at path
              exact ⟨some child, (Except.ok.inj path) ▸ chosen⟩
        · cases walk

/-- Before Gloas, the walk from a known pending node ends at a node that descends from it.

The walk from the end node back to the slot of the start reaches the start. -/
theorem getAncestor_getHeadFrom (before : fork < .glamsterdam) {nodes : List ForkChoiceNode}
    {start head : ForkChoiceNode} (walk : store.getHeadFrom config tally nodes start = .ok head)
    (pending : start.payloadStatus = .pending) {startBlock : BeaconBlock preset fork}
    (found : store.blocks[start.root]? = some startBlock) :
    store.getAncestor head startBlock.slot = .ok start :=
  (getHeadFrom_chain_reads before walk pending found).1

/-- A successful head walk reads children at each held ancestor above its start. -/
theorem heaviestChild_ok_of_getHeadFrom
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    {nodes : List ForkChoiceNode} {start head : ForkChoiceNode}
    -- The walk from `start` returns the node `head`.
    (walk : store.getHeadFrom config tally nodes start = .ok head)
    -- The node `start` is pending.
    (pending : start.payloadStatus = .pending) {startBlock : BeaconBlock preset fork}
    -- The store holds the block `startBlock` at the root of `start`.
    (found : store.blocks[start.root]? = some startBlock)
    -- The slot `targetSlot` is at or after the slot of that block.
    {targetSlot : Slot} (below : startBlock.slot ≤ targetSlot) {target : Root}
    -- The walk from `head` back to that slot returns the pending node of `target`.
    (path : store.getAncestor head targetSlot = .ok { root := target }) :
    -- The heaviest child of that pending node among `nodes` is computed without error.
    ∃ result, store.heaviestChild config tally nodes { root := target } = .ok result :=
  (getHeadFrom_chain_reads before walk pending found).2 below path

/-- A viable child of a visited parent has a successful justified-state score read. -/
theorem getAttestationScore_ok_of_getHead
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    {state : BeaconState preset fork} {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    {root : Root} {block parent justified : BeaconBlock preset fork}
    -- The store holds the block `block` at the root `root`.
    (known : store.blocks[root]? = some block)
    -- The store holds the parent `parent` of that block.
    (parentKnown : store.blocks[block.parentRoot]? = some parent)
    -- The store holds the justified block `justified`.
    (justifiedKnown : store.blocks[store.justifiedCheckpoint.root]? = some justified)
    -- The justified block sits at a slot at most the slot of the parent.
    (below : justified.slot ≤ parent.slot)
    -- The state of the justified checkpoint is `state`.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- The filtered tree of the store is `nodes`.
    (tree : store.getFilteredNodeTree config = .ok nodes)
    -- The pending node of `root` is in that tree, so it is viable.
    (viable : ({ root } : ForkChoiceNode) ∈ nodes)
    -- The head descends from the pending node of the parent.
    (parentAbove : store.isAncestor head { root := block.parentRoot } = .ok true)
    -- The head of the store is `head`.
    (headOk : store.getHead config = .ok head) :
    -- The score of the pending node of `root` in the justified state is computed without error.
    ∃ score, store.getAttestationScore { root } state = .ok score := by
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  simp only [getHead, notGloas, false_and, ↓reduceIte, tree, bind, Except.bind] at headOk
  have parentPath : store.getAncestor head parent.slot = .ok ⟨block.parentRoot, .pending⟩ := by
    simp only [isAncestor, block_ok_iff.mpr parentKnown, notGloas, ↓reduceIte,
      bind, Except.bind] at parentAbove
    cases walk : store.getAncestor head parent.slot with
    | error error => simp [walk] at parentAbove
    | ok found =>
      simp only [walk, pure, Except.pure, Except.ok.injEq, beq_iff_eq] at parentAbove
      exact congrArg Except.ok parentAbove
  obtain ⟨result, read⟩ := heaviestChild_ok_of_getHeadFrom before headOk rfl justifiedKnown below
    parentPath
  obtain ⟨children, weighted, childrenOk, weightedOk, _⟩ := heaviestChild_eq read
  have member : (⟨root, .pending⟩ : ForkChoiceNode) ∈ children.filter (· ∈ nodes) := by
    apply List.mem_filter.mpr
    exact ⟨(mem_getNodeChildren before childrenOk).mpr ⟨rfl, block, known, rfl⟩,
      by simpa using viable⟩
  obtain ⟨weighed, _, weightOk⟩ := exists_mem_of_mapM_ok weightedOk member
  have weightOk := (weighNode_ok_iff.mp weightOk).2.1
  simp only [getWeight, notGloas, ↓reduceIte, justifiedTally_of_state stateOk,
    bind, Except.bind, pure, Except.pure, Bool.false_eq_true] at weightOk
  cases scoreOk : store.scoreFromTally (store.tallyVotes state) ⟨root, .pending⟩ with
  | error error => simp [scoreOk] at weightOk
  | ok score => exact ⟨score, scoreOk⟩

/-- A pending node is no payload decision of the previous slot.

Neither is a node of a block whose slot is not the previous slot. -/
theorem isPreviousSlotPayloadDecision_eq_false {node : ForkChoiceNode}
    {block : BeaconBlock preset fork} {current : Slot}
    (found : store.blocks[node.root]? = some block)
    (slotRead : store.getCurrentSlot config = .ok current) (fits : block.slot.toNat + 1 < 2 ^ 64)
    (older : node.payloadStatus = .pending ∨ block.slot.toNat + 1 ≠ current.toNat) :
    store.isPreviousSlotPayloadDecision config node = .ok false := by
  have nextOk : Uint64.addChecked block.slot 1 = .ok (block.slot + 1) :=
    Uint64.addChecked_of_lt (by simpa using fits)
  have nextNat : (block.slot + 1).toNat = block.slot.toNat + 1 :=
    Uint64.toNat_add_of_lt (by simpa using fits)
  simp only [isPreviousSlotPayloadDecision, Store.block, found, nextOk, slotRead,
    Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
  rcases older with pending | differ
  · simp [pending]
  · have ne : (block.slot + 1 == current) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro same
      exact differ (by rw [← nextNat, same])
    simp [ne]

/-- At every fork, a head with a viable node besides the justified one read the justified state. -/
theorem checkpointState_justified_of_getHead
    {nodes : List ForkChoiceNode} {head node : ForkChoiceNode}
    -- The filtered tree of the store is `nodes`.
    (tree : store.getFilteredNodeTree config = .ok nodes)
    -- The head of the store is `head`.
    (found : store.getHead config = .ok head)
    -- The node `node` is in that tree.
    (member : node ∈ nodes)
    -- It is not the justified block's pending node; from Gloas it may be one of its payload nodes.
    (other : node ≠ { root := store.justifiedCheckpoint.root })
    -- From Gloas the justified block must be older than the previous slot.
    (justifiedEarly : .glamsterdam ≤ fork → ∃ current justifiedBlock,
      store.getCurrentSlot config = .ok current ∧
      store.blocks[store.justifiedCheckpoint.root]? = some justifiedBlock ∧
      justifiedBlock.slot.toNat + 1 < current.toNat) :
    -- The store reads the state of the justified checkpoint, so a receiver need not assume it.
    ∃ state, store.checkpointState store.justifiedCheckpoint = .ok state := by
  have walk : store.filterNodeTree config ⟨store.justifiedCheckpoint.root, .pending⟩ =
      .ok nodes := tree
  have nonemptyNodes : nodes.isEmpty = false := by
    cases nodes with
    | nil => cases member
    | cons _ _ => rfl
  simp only [getHead, nonemptyNodes, Bool.false_eq_true, and_false, ↓reduceIte, tree, bind,
    Except.bind] at found
  -- The first step of the walk weighs the children of the justified block among the nodes.
  rw [getHeadFrom] at found
  obtain ⟨result, chosen⟩ : ∃ result, store.heaviestChild config store.justifiedTally nodes
      ⟨store.justifiedCheckpoint.root, .pending⟩ = .ok result := by
    cases step : store.heaviestChild config store.justifiedTally nodes
        ⟨store.justifiedCheckpoint.root, .pending⟩ with
    | error e => simp [step, bind, Except.bind] at found
    | ok result => exact ⟨result, rfl⟩
  obtain ⟨children, weighted, childrenOk, weightedOk, -⟩ := heaviestChild_eq chosen
  -- Without children, the viable nodes would be at most the justified block itself.
  have nonempty : children ≠ [] := by
    rintro rfl
    rw [filterNodeTree, bind_ok_iff] at walk
    obtain ⟨empty, same, walk⟩ := walk
    rw [childrenOk, Except.ok.injEq] at same
    subst same
    simp only [List.isEmpty_nil, ↓reduceIte, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at walk
    obtain ⟨isViable, -, rfl⟩ := walk
    cases isViable <;> simp_all
  obtain ⟨child, childMem, childIn⟩ := filterNodeTree_child walk _
    (filterNodeTree_self walk (List.ne_nil_of_mem member)) childrenOk nonempty
  obtain ⟨weighed, _, weighedOk⟩ := exists_mem_of_mapM_ok weightedOk
    (List.mem_filter.mpr ⟨childMem, by simpa using childIn⟩)
  -- Weighing the child forces the tally of the justified state.
  have weightOk := (weighNode_ok_iff.mp weighedOk).2.1
  cases stateOk : store.checkpointState store.justifiedCheckpoint with
  | ok state => exact ⟨state, rfl⟩
  | error e =>
  by_cases gloas : .glamsterdam ≤ fork
  · -- From Gloas the child is a payload node of the justified block, older than the previous slot.
    obtain ⟨current, justifiedBlock, currentOk, justifiedFound, early⟩ := justifiedEarly gloas
    rw [getNodeChildren_of_pending gloas rfl, Except.ok.injEq] at childrenOk
    subst childrenOk
    have childRoot : child.root = store.justifiedCheckpoint.root := by
      simp only [List.mem_cons] at childMem
      rcases childMem with rfl | rest
      · rfl
      · split at rest <;> simp_all
    have decision := isPreviousSlotPayloadDecision_eq_false (config := config)
      (childRoot ▸ justifiedFound) currentOk (by have := current.toNat_lt; omega) (.inr (by omega))
    simp [getWeight, gloas, decision, justifiedTally, stateOk, bind, Except.bind] at weightOk
  · simp [getWeight, gloas, justifiedTally, stateOk, bind, Except.bind, pure, Except.pure]
      at weightOk

/-- A node whose viable subtree can be computed is a known block.

An unknown node has no voting source, and no child can rank below it. -/
theorem filterNodeTree_known {node : ForkChoiceNode} {nodes : List ForkChoiceNode}
    (walk : store.filterNodeTree config node = .ok nodes) :
    ∃ block, store.blocks[node.root]? = some block := by
  cases found : store.blocks[node.root]? with
  | some block => exact ⟨block, rfl⟩
  | none =>
  exfalso
  rw [filterNodeTree, bind_ok_iff] at walk
  obtain ⟨children, -, walk⟩ := walk
  cases children with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, bind_ok_iff] at walk
    obtain ⟨_, viable, -⟩ := walk
    simp only [isViableLeaf, getVotingSource, Store.block, found, bind_ok_iff] at viable
    simp [throw, throwThe, MonadExceptOf.throw] at viable
  | cons child rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, bind_ok_iff] at walk
    obtain ⟨_, viable, -⟩ := walk
    rw [List.flatMapM_cons, bind_ok_iff] at viable
    obtain ⟨_, below, -⟩ := viable
    simp [nodeRank, found, throw, throwThe, MonadExceptOf.throw] at below

/-- Before Gloas, the head descends from the justified checkpoint block. -/
theorem isAncestor_getHead_of_lt_gloas (before : fork < .glamsterdam) {head : ForkChoiceNode}
    (found : store.getHead config = .ok head) :
    store.isAncestor head { root := store.justifiedCheckpoint.root } = .ok true := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  unfold getHead at found
  cases tree : store.getFilteredNodeTree config with
  | error e => simp [tree, bind, Except.bind] at found
  | ok nodes =>
    -- The walk from the justified node succeeded, so its block is known.
    obtain ⟨justifiedBlock, justifiedFound⟩ := filterNodeTree_known tree
    simp only [tree, bind, Except.bind, later, false_and, ↓reduceIte] at found
    have walked := getAncestor_getHeadFrom before found rfl justifiedFound
    exact isAncestor_of_getAncestor walked

/-- From Gloas, the walk back from the end of a head walk reaches the block of its start. -/
theorem getAncestor_getHeadFrom_of_gloas
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {nodes : List ForkChoiceNode} {start head : ForkChoiceNode}
    -- The walk from `start` returns the node `head`.
    (walk : store.getHeadFrom config tally nodes start = .ok head)
    {startBlock : BeaconBlock preset fork}
    -- The store holds the block `startBlock` at the root of `start`.
    (found : store.blocks[start.root]? = some startBlock) :
    -- The walk from `head` back to the slot of that block returns a node `ancestor`.
    ∃ ancestor, store.getAncestor head startBlock.slot = .ok ancestor ∧
      -- That node has the root of the start.
      ancestor.root = start.root ∧
      -- When the start is empty or full, that node has the payload status of the start.
      (ancestor.payloadStatus = start.payloadStatus ∨ start.payloadStatus = .pending) := by
  induction start using getHeadFrom.induct store generalizing startBlock with
  | _ start ih =>
    rw [getHeadFrom] at walk
    cases chosen : store.heaviestChild config tally nodes start with
    | error e => simp [chosen, bind, Except.bind] at walk
    | ok result =>
      cases result with
      | none =>
        simp [chosen, bind, Except.bind, pure, Except.pure] at walk
        subst walk
        exact ⟨start, getAncestor_of_le found (UInt64.le_refl _), rfl, .inl rfl⟩
      | some child =>
        simp only [chosen, bind, Except.bind] at walk
        split at walk
        · rename_i lower
          obtain ⟨children, weighted, hc, hw, choice⟩ := heaviestChild_eq chosen
          obtain ⟨_, _, mem, -⟩ := chooseHeaviest_some choice
          obtain ⟨source, member, pair⟩ := mapM_ok_mem hw _ mem
          have same : source = child := (weighNode_ok_iff.mp pair).1.symm
          subst same
          have childMem := (List.mem_filter.mp member).1
          by_cases pending : start.payloadStatus = .pending
          · -- A pending node steps to its empty or its full node on the same block.
            rw [getNodeChildren_of_pending gloas pending, Except.ok.injEq] at hc
            subst hc
            have sameRoot : source.root = start.root := by
              split at childMem
              · rcases List.mem_cons.mp childMem with rfl | memFull
                · rfl
                · rw [List.mem_singleton.mp memFull]
              · rw [List.mem_singleton.mp childMem]
            obtain ⟨ancestor, walked, rootEq, -⟩ := ih source lower walk (sameRoot ▸ found)
            exact ⟨ancestor, walked, rootEq.trans sameRoot, .inr pending⟩
          · -- An empty or full node steps to the pending node of a block built on it.
            obtain ⟨childPending, childBlock, parentBlock, childFound, parent, parentFound,
              built⟩ := (mem_getNodeChildren_of_gloas gloas pending hc).mp childMem
            rw [found, Option.some.injEq] at parentFound
            subst parentFound
            have higher : startBlock.slot < childBlock.slot := by
              simp only [nodeRank, childFound, found, childPending, pending, ↓reduceIte] at lower
              have := childBlock.slot.toNat_lt
              have := startBlock.slot.toNat_lt
              rw [UInt64.lt_iff_toNat_lt]
              omega
            obtain ⟨ancestor, upper, rootEq, -⟩ := ih source lower walk childFound
            have step : store.getAncestor head startBlock.slot = .ok start := by
              rw [getAncestor_trans (UInt64.le_of_lt higher) upper,
                getAncestor_parent_of_slot_lt (rootEq ▸ childFound) (parent ▸ found) higher,
                built, parent]
            exact ⟨start, step, rfl, .inl rfl⟩
        · cases walk

/-- From Gloas, the walk from a known node ends at a descendant of that node. -/
theorem isAncestor_getHeadFrom_of_gloas (gloas : .glamsterdam ≤ fork)
    {nodes : List ForkChoiceNode} {start head : ForkChoiceNode}
    (walk : store.getHeadFrom config tally nodes start = .ok head)
    {startBlock : BeaconBlock preset fork}
    (found : store.blocks[start.root]? = some startBlock) :
    store.isAncestor head start = .ok true := by
  obtain ⟨ancestor, walked, rootEq, statusOk⟩ :=
    getAncestor_getHeadFrom_of_gloas gloas walk found
  rcases statusOk with status | status <;>
    simp [isAncestor, block_ok_iff.mpr found, walked, gloas, rootEq, status, bind, Except.bind,
      pure, Except.pure]

/-- From Gloas, the head descends from the justified checkpoint block. -/
theorem isAncestor_getHead_of_gloas (gloas : .glamsterdam ≤ fork) {head : ForkChoiceNode}
    (found : store.getHead config = .ok head) :
    store.isAncestor head { root := store.justifiedCheckpoint.root } = .ok true := by
  unfold getHead at found
  cases tree : store.getFilteredNodeTree config with
  | error e => simp [tree, bind, Except.bind] at found
  | ok nodes =>
    obtain ⟨justifiedBlock, justifiedFound⟩ := filterNodeTree_known tree
    dsimp only at justifiedFound
    simp only [tree, bind, Except.bind] at found
    split at found
    · simp only [pure, Except.pure, Except.ok.injEq] at found
      subst found
      have self := getAncestor_of_le (node := ⟨store.justifiedCheckpoint.root, .empty⟩)
        justifiedFound (UInt64.le_refl _)
      simp [isAncestor, block_ok_iff.mpr justifiedFound, self, gloas, bind, Except.bind, pure,
        Except.pure]
    · exact isAncestor_getHeadFrom_of_gloas gloas found justifiedFound

/-- At every fork, the head descends from the justified checkpoint block. -/
theorem isAncestor_getHead {head : ForkChoiceNode}
    (found : store.getHead config = .ok head) :
    store.isAncestor head { root := store.justifiedCheckpoint.root } = .ok true := by
  by_cases gloas : .glamsterdam ≤ fork
  · exact isAncestor_getHead_of_gloas gloas found
  · exact isAncestor_getHead_of_lt_gloas (Nat.lt_of_not_le gloas) found

/-- The head has no child among the viable nodes. -/
theorem getHead_leaf {head : ForkChoiceNode} (found : store.getHead config = .ok head) :
    ∃ nodes children, store.getFilteredNodeTree config = .ok nodes ∧
      store.getNodeChildren head = .ok children ∧ ∀ child ∈ children, child ∉ nodes := by
  unfold getHead at found
  cases tree : store.getFilteredNodeTree config with
  | error e => simp [tree, bind, Except.bind] at found
  | ok nodes =>
    simp only [tree, bind, Except.bind] at found
    split at found
    · rename_i empty
      simp only [pure, Except.pure, Except.ok.injEq] at found
      subst found
      obtain ⟨children, childrenOk⟩ := getNodeChildren_empty_ok empty.1 rfl tree
      exact ⟨nodes, children, rfl, childrenOk, fun _ _ inNodes => by
        simp [List.isEmpty_iff.mp empty.2] at inNodes⟩
    · obtain ⟨children, childrenOk, leaf⟩ := getHeadFrom_leaf found
      exact ⟨nodes, children, rfl, childrenOk, leaf⟩

/-- From Gloas the head is never a pending node. -/
theorem getHead_ne_pending {head : ForkChoiceNode} (gloas : .glamsterdam ≤ fork)
    (found : store.getHead config = .ok head) : head.payloadStatus ≠ .pending := by
  intro pending
  unfold getHead at found
  cases tree : store.getFilteredNodeTree config with
  | error e => simp [tree, bind, Except.bind] at found
  | ok nodes =>
    simp only [tree, bind, Except.bind] at found
    split at found
    · simp only [pure, Except.pure, Except.ok.injEq] at found
      subst found
      cases pending
    · rename_i notEmpty
      have nonempty : nodes ≠ [] := fun nil => notEmpty ⟨gloas, by simp [nil]⟩
      -- The head is a viable node: the justified block leads a nonempty list of viable nodes.
      have headIn : head ∈ nodes := by
        rcases getHeadFrom_mem found with rfl | mem
        · exact filterNodeTree_self tree nonempty
        · exact mem
      obtain ⟨children, childrenOk, leaf⟩ := getHeadFrom_leaf found
      have someChild : children ≠ [] := by
        rw [getNodeChildren_of_pending gloas pending, Except.ok.injEq] at childrenOk
        simp [← childrenOk]
      obtain ⟨child, childMem, childIn⟩ :=
        filterNodeTree_child tree head headIn childrenOk someChild
      exact leaf child childMem childIn

/-- From Gloas, a walk returns a full node only with its payload verified.

The start must have its payload verified, if it is full. -/
private theorem getHeadFrom_full_verified (gloas : .glamsterdam ≤ fork)
    {nodes : List ForkChoiceNode} :
    ∀ {start head : ForkChoiceNode},
      (start.payloadStatus = .full → store.isPayloadVerified gloas start.root = true) →
      store.getHeadFrom config tally nodes start = .ok head →
      head.payloadStatus = .full → store.isPayloadVerified gloas head.root = true := by
  intro start
  induction start using Store.getHeadFrom.induct store with
  | _ start ih =>
  intro head startVerified walk full
  rw [Store.getHeadFrom] at walk
  cases found : store.heaviestChild config tally nodes start with
  | error e => simp [found, bind, Except.bind] at walk
  | ok result =>
  cases result with
  | none =>
    simp [found, bind, Except.bind, pure, Except.pure] at walk
    exact walk ▸ startVerified (walk ▸ full)
  | some child =>
  simp only [found, bind, Except.bind] at walk
  split at walk
  case isFalse => cases walk
  refine ih child ‹_› (fun childFull => ?_) walk full
  -- A full child is the full node of a pending start, which the store has only once verified.
  obtain ⟨children, weighted, childrenOk, weightedOk, choice⟩ := Store.heaviestChild_eq found
  obtain ⟨_, _, mem, -⟩ := chooseHeaviest_some choice
  obtain ⟨source, member, pair⟩ := mapM_ok_mem weightedOk _ mem
  obtain ⟨rfl, -⟩ := Store.weighNode_ok_iff.mp pair
  exact Store.isPayloadVerified_of_mem_getNodeChildren gloas childrenOk
    (List.mem_filter.mp member).1 childFull

/-- From Gloas, a full head of a store is a node whose payload the store has verified. -/
theorem isPayloadVerified_of_getHead (gloas : .glamsterdam ≤ fork) {head : ForkChoiceNode}
    (found : store.getHead config = .ok head) (full : head.payloadStatus = .full) :
    store.isPayloadVerified gloas head.root = true := by
  unfold Store.getHead at found
  cases tree : store.getFilteredNodeTree config with
  | error e => simp [tree, bind, Except.bind] at found
  | ok nodes =>
  simp only [tree, bind, Except.bind] at found
  split at found
  · simp only [pure, Except.pure, Except.ok.injEq] at found
    subst found
    cases full
  · exact getHeadFrom_full_verified gloas (fun pending => by cases pending) found full

/-- From Gloas the empty and the full node of a block from the previous slot are a decision. -/
theorem isPreviousSlotPayloadDecision_of_previous {root : Root} {status : PayloadStatus}
    {block : BeaconBlock preset fork} {next : Slot}
    (found : store.blocks[root]? = some block) (nextOk : Uint64.addChecked block.slot 1 = .ok next)
    (current : store.getCurrentSlot config = .ok next) (decided : status ≠ .pending) :
    store.isPreviousSlotPayloadDecision config { root, payloadStatus := status } = .ok true := by
  cases status <;>
    simp_all [isPreviousSlotPayloadDecision, Store.block, Except.mapError, bind, Except.bind,
      pure, Except.pure]

/-- From Gloas, the walk picks the full or empty node of a verified block of the previous slot. -/
theorem heaviestChild_of_previousSlot
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {nodes : List ForkChoiceNode} {root : Root} {block : BeaconBlock preset fork} {next : Slot}
    {extend : Bool}
    -- The store holds the block `block` at the root `root`.
    (found : store.blocks[root]? = some block)
    -- The slot after the slot of that block is `next`.
    (nextOk : Uint64.addChecked block.slot 1 = .ok next)
    -- The current slot is `next`, so the block is from the previous slot.
    (current : store.getCurrentSlot config = .ok next)
    -- The store has verified the payload of the block.
    (verified : store.isPayloadVerified gloas root = true)
    -- The empty node of the block is among the nodes `nodes`.
    (emptyIn : { root, payloadStatus := .empty } ∈ nodes)
    -- The full node of the block is among the nodes `nodes`.
    (fullIn : { root, payloadStatus := .full } ∈ nodes)
    -- The flag `extend` says whether to extend the payload of the block.
    (extendOk : store.shouldExtendPayload config gloas root = .ok extend) :
    -- The heaviest child of the pending node is the full node when `extend` holds, else the empty.
    store.heaviestChild config tally nodes { root } =
      .ok (some { root, payloadStatus := if extend then .full else .empty }) := by
  -- Both nodes weigh nothing and have the same root, so the tiebreaker decides.
  have emptyDecision := isPreviousSlotPayloadDecision_of_previous (status := .empty) found nextOk
    current (by decide)
  have fullDecision := isPreviousSlotPayloadDecision_of_previous (status := .full) found nextOk
    current (by decide)
  have emptyWeighed : store.weighNode config tally ⟨root, .empty⟩ =
      .ok { node := ⟨root, .empty⟩, weight := 0, tiebreaker := 1 } :=
    weighNode_ok_iff.mpr ⟨rfl, getWeight_of_payloadDecision gloas emptyDecision, by
      simp [tiebreaker, gloas, getPayloadStatusTiebreaker, emptyDecision, bind, Except.bind,
        pure, Except.pure]⟩
  have fullWeighed : store.weighNode config tally ⟨root, .full⟩ =
      .ok { node := ⟨root, .full⟩, weight := 0, tiebreaker := if extend then 2 else 0 } :=
    weighNode_ok_iff.mpr ⟨rfl, getWeight_of_payloadDecision gloas fullDecision, by
      cases extend <;> simp [tiebreaker, gloas, getPayloadStatusTiebreaker, fullDecision,
        extendOk, bind, Except.bind, pure, Except.pure]⟩
  unfold heaviestChild
  rw [getNodeChildren_of_pending gloas rfl]
  simp only [verified, ite_true, List.filter_cons, emptyIn, fullIn, decide_true,
    List.filter_nil, List.mapM_cons, List.mapM_nil, emptyWeighed, fullWeighed, bind,
    Except.bind, pure, Except.pure]
  -- The tiebreakers compare as numbers: 1 is above 0 and below 2.
  have above : compare (1 : UInt8) 0 = .gt := rfl
  have below : compare (1 : UInt8) 2 = .lt := rfl
  cases extend <;> simp [chooseHeaviest, heavier, compareWeighted, compareLex, compareOn,
    Std.ReflCmp.compare_self, above, below]

/-! ## Without the justified checkpoint state -/

/-- A weight that needs the tally gives the error of the tally. -/
private theorem getWeight_of_error_tally {e : ForkChoiceError} {node : ForkChoiceNode}
    (needed : fork < .glamsterdam ∨ store.isPreviousSlotPayloadDecision config node = .ok false) :
    store.getWeight config (.error e) node = .error e := by
  unfold getWeight
  rcases needed with before | decided
  · have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
    simp [later, bind, Except.bind, pure, Except.pure]
  · by_cases gloas : .glamsterdam ≤ fork <;>
      simp [gloas, decided, bind, Except.bind, pure, Except.pure]

/-- A node whose weight needs the tally gives the error of the tally. -/
private theorem weighNode_of_error_tally {e : ForkChoiceError} {node : ForkChoiceNode}
    (needed : fork < .glamsterdam ∨ store.isPreviousSlotPayloadDecision config node = .ok false) :
    store.weighNode config (.error e) node = .error e := by
  simp [weighNode, getWeight_of_error_tally needed, bind, Except.bind]

/-- A pending node is never a payload decision. -/
private theorem isPreviousSlotPayloadDecision_pending {root : Root} {b : Bool}
    (read : store.isPreviousSlotPayloadDecision config { root } = .ok b) : b = false := by
  simp only [isPreviousSlotPayloadDecision, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at read
  obtain ⟨_, -, _, -, _, -, h⟩ := read
  rw [← h]
  simp

/-- A pending node cannot be weighed when the tally is an error. -/
theorem getWeight_pending_ne_ok_of_error_tally {e : ForkChoiceError} {root : Root} {w : Gwei} :
    store.getWeight config (.error e) { root } ≠ .ok w := by
  intro read
  by_cases gloas : .glamsterdam ≤ fork
  · cases d : store.isPreviousSlotPayloadDecision config { root } with
    | error f => simp [getWeight, gloas, d, bind, Except.bind] at read
    | ok b =>
      obtain rfl := isPreviousSlotPayloadDecision_pending d
      rw [getWeight_of_error_tally (.inr d)] at read
      cases read
  · rw [getWeight_of_error_tally (.inl (Nat.lt_of_not_le gloas))] at read
    cases read

/-- A found tree with a node besides its start has a viable child of the start. -/
private theorem exists_viable_child_of_ne {node n : ForkChoiceNode}
    {nodes children : List ForkChoiceNode} (walk : store.filterNodeTree config node = .ok nodes)
    (found : store.getNodeChildren node = .ok children) (mem : n ∈ nodes) (ne : n ≠ node) :
    ∃ child ∈ children, child ∈ nodes := by
  refine filterNodeTree_child walk node (filterNodeTree_self walk (List.ne_nil_of_mem mem))
    found ?_
  rintro rfl
  rw [filterNodeTree, found] at walk
  obtain ⟨other, same, walk⟩ := bind_ok_iff.mp walk
  cases same
  simp only [List.isEmpty_nil, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at walk
  obtain ⟨isViable, -, rfl⟩ := walk
  cases isViable
  · cases mem
  · exact ne (List.mem_singleton.mp mem)

/-- A node with no child among the nodes has no heaviest child. -/
private theorem heaviestChild_eq_none_of_not_mem {tally : Except ForkChoiceError VoteTally}
    {node : ForkChoiceNode} {nodes children : List ForkChoiceNode}
    (found : store.getNodeChildren node = .ok children) (noChild : ∀ c ∈ children, c ∉ nodes) :
    store.heaviestChild config tally nodes node = .ok none := by
  have filtered : children.filter (· ∈ nodes) = [] :=
    List.filter_eq_nil_iff.mpr fun c hc => by simpa using noChild c hc
  simp [heaviestChild, found, filtered, bind, Except.bind, pure, Except.pure, chooseHeaviest]

/-- A node with a child among the nodes, each weight needing the tally, fails as the tally. -/
private theorem heaviestChild_of_error_tally {e : ForkChoiceError} {node : ForkChoiceNode}
    {nodes children : List ForkChoiceNode} (found : store.getNodeChildren node = .ok children)
    (hasChild : ∃ c ∈ children, c ∈ nodes)
    (needed : ∀ c ∈ children, fork < .glamsterdam ∨
      store.isPreviousSlotPayloadDecision config c = .ok false) :
    store.heaviestChild config (.error e) nodes node = .error e := by
  obtain ⟨c, hc, hn⟩ := hasChild
  have positive : 0 < (children.filter (· ∈ nodes)).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨hc, by simpa using hn⟩)
  have all : (children.filter (· ∈ nodes)).mapM (store.weighNode config (.error e)) = .error e :=
    mapM_eq_error_of_getElem positive (fun _ hk => absurd hk (Nat.not_lt_zero _))
      (weighNode_of_error_tally (needed _ (List.mem_filter.mp (List.getElem_mem positive)).1))
  simp [heaviestChild, found, all, bind, Except.bind]

/-- The walk fails as its first comparison does. -/
private theorem getHeadFrom_of_heaviestChild_error {e : ForkChoiceError}
    {tally : Except ForkChoiceError VoteTally} {nodes : List ForkChoiceNode}
    {node : ForkChoiceNode} (failed : store.heaviestChild config tally nodes node = .error e) :
    store.getHeadFrom config tally nodes node = .error e := by
  rw [getHeadFrom, failed]
  rfl

/-- The walk stops at a node with no heaviest child. -/
private theorem getHeadFrom_of_heaviestChild_none {tally : Except ForkChoiceError VoteTally}
    {nodes : List ForkChoiceNode} {node : ForkChoiceNode}
    (noneChild : store.heaviestChild config tally nodes node = .ok none) :
    store.getHeadFrom config tally nodes node = .ok node := by
  rw [getHeadFrom, noneChild]
  rfl

/-- Without the justified state, the head walks from the justified block with a failed tally. -/
private theorem getHead_eq_getHeadFrom_of_missing_justified {nodes : List ForkChoiceNode}
    (missing : store.checkpointStates[store.justifiedCheckpoint]? = none)
    (tree : store.getFilteredNodeTree config = .ok nodes)
    (walks : fork < .glamsterdam ∨ nodes ≠ []) :
    store.getHead config =
      store.getHeadFrom config (.error (.unknownCheckpointState store.justifiedCheckpoint))
        nodes { root := store.justifiedCheckpoint.root } := by
  have notEmpty : ¬ (.glamsterdam ≤ fork ∧ nodes.isEmpty = true) := by
    rintro ⟨gloas, empty⟩
    rcases walks with before | nonempty
    · exact Nat.not_le_of_lt before gloas
    · exact nonempty (List.isEmpty_iff.mp empty)
  simp only [getHead, tree, notEmpty, justifiedTally_of_missing_justified missing,
    bind, Except.bind, ↓reduceIte]

/-- Before Gloas, without the justified state, the head fails or stays at the justified block. -/
private theorem getHead_of_missing_justified_lt_gloas {nodes : List ForkChoiceNode}
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The store lacks the justified checkpoint state.
    (missing : store.checkpointStates[store.justifiedCheckpoint]? = none)
    -- The filtered node tree is `nodes`.
    (tree : store.getFilteredNodeTree config = .ok nodes) :
    -- If a node of another block leads to a viable leaf, the head fails for the missing state,
    ((∃ n ∈ nodes, n.root ≠ store.justifiedCheckpoint.root) → store.getHead config =
        .error (.unknownCheckpointState store.justifiedCheckpoint)) ∧
      -- Otherwise the head stays at the justified block.
      ((∀ n ∈ nodes, n.root = store.justifiedCheckpoint.root) → store.getHead config =
        .ok { root := store.justifiedCheckpoint.root }) := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  obtain ⟨children, found⟩ : ∃ children, store.getNodeChildren
      { root := store.justifiedCheckpoint.root } = .ok children :=
    ⟨_, by simp only [getNodeChildren, later, false_and, ↓reduceIte]; rfl⟩
  rw [getHead_eq_getHeadFrom_of_missing_justified missing tree (.inl before)]
  constructor
  · rintro ⟨n, mem, ne⟩
    exact getHeadFrom_of_heaviestChild_error (heaviestChild_of_error_tally found
      (exists_viable_child_of_ne tree found mem fun h => ne (by rw [h])) fun _ _ => .inl before)
  · intro all
    refine getHeadFrom_of_heaviestChild_none (heaviestChild_eq_none_of_not_mem found
      fun c hc inNodes => ?_)
    have lower := filterNodeTree_child_rank tree _
      (filterNodeTree_self tree (List.ne_nil_of_mem inNodes)) found c hc
    have pending := ((mem_getNodeChildren before found).mp hc).1
    have sameNode : c = { root := store.justifiedCheckpoint.root } := by
      obtain ⟨r, s⟩ := c
      simp only at pending
      have same := all _ inNodes
      simp only at same
      rw [pending, same]
    rw [sameNode] at lower
    exact Nat.lt_irrefl _ lower

/-- Before Gloas, without the justified state, the head is the justified block, or else fails.

The viable tree must be computed.

The head fails exactly when a node of another block leads to a viable leaf. -/
theorem getHead_of_missing_justified_of_lt_gloas {nodes : List ForkChoiceNode}
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The store lacks the justified checkpoint state.
    (missing : store.checkpointStates[store.justifiedCheckpoint]? = none)
    -- The filtered node tree is `nodes`.
    (tree : store.getFilteredNodeTree config = .ok nodes) :
    -- The head is the justified block when every node of `nodes` is a node of that block,
    store.getHead config =
      if ∀ n ∈ nodes, n.root = store.justifiedCheckpoint.root then
        .ok { root := store.justifiedCheckpoint.root }
      -- Else it fails for the missing state.
      else .error (.unknownCheckpointState store.justifiedCheckpoint) := by
  obtain ⟨fails, stays⟩ := getHead_of_missing_justified_lt_gloas before missing tree
  split
  · rename_i all
    exact stays all
  · rename_i other
    exact fails (by simpa using other)

/-- The two payload nodes of a block are decided alike. -/
private theorem isPreviousSlotPayloadDecision_full_of_empty {root : Root} {b : Bool}
    (read : store.isPreviousSlotPayloadDecision config
      { root := root, payloadStatus := .empty } = .ok b) :
    store.isPreviousSlotPayloadDecision config
      { root := root, payloadStatus := .full } = .ok b := by
  simpa [isPreviousSlotPayloadDecision] using read

/-- From Gloas, without the justified state, the head fails.

The viable tree must hold a node.

The store must read that the justified block is not from the previous slot. -/
theorem getHead_eq_error_of_missing_justified_of_gloas {nodes : List ForkChoiceNode}
    -- The fork is at least Gloas.
    (gloas : .glamsterdam ≤ fork)
    -- The store lacks the justified checkpoint state.
    (missing : store.checkpointStates[store.justifiedCheckpoint]? = none)
    -- The filtered node tree is `nodes`, which is nonempty.
    (tree : store.getFilteredNodeTree config = .ok nodes) (nonempty : nodes ≠ [])
    -- The store reads that the justified block is not from the slot before the current one.
    (notPrevious : store.isPreviousSlotPayloadDecision config
      { root := store.justifiedCheckpoint.root, payloadStatus := .empty } = .ok false) :
    -- The head fails for the missing state.
    store.getHead config = .error (.unknownCheckpointState store.justifiedCheckpoint) := by
  have found := getNodeChildren_of_pending (store := store) gloas
    (node := { root := store.justifiedCheckpoint.root }) rfl
  rw [getHead_eq_getHeadFrom_of_missing_justified missing tree (.inr nonempty)]
  refine getHeadFrom_of_heaviestChild_error (heaviestChild_of_error_tally found ?_ ?_)
  · exact filterNodeTree_child tree _ (filterNodeTree_self tree nonempty) found (by simp)
  · intro c hc
    right
    rcases List.mem_cons.mp hc with rfl | hc
    · exact notPrevious
    · split at hc
      · rw [List.mem_singleton.mp hc]
        exact isPreviousSlotPayloadDecision_full_of_empty notPrevious
      · cases hc

/-- From Gloas, without a tally, the walk cannot leave an empty or full node for a viable child. -/
private theorem heaviestChild_not_mem_of_pending_children {e : ForkChoiceError}
    {node : ForkChoiceNode} {nodes children : List ForkChoiceNode} {best : Option ForkChoiceNode}
    (pending : ∀ c ∈ children, c.payloadStatus = .pending)
    (found : store.getNodeChildren node = .ok children)
    (walk : store.heaviestChild config (.error e) nodes node = .ok best) :
    ∀ c ∈ children, c ∉ nodes := by
  intro c hc hn
  obtain ⟨other, weighted, same, hw, -⟩ := heaviestChild_eq walk
  rw [found, Except.ok.injEq] at same
  subst same
  obtain ⟨y, hy⟩ := mapM_ok_of_mem hw c (List.mem_filter.mpr ⟨hc, by simpa using hn⟩)
  simp only [weighNode, bind_ok_iff] at hy
  obtain ⟨w, hw, -⟩ := hy
  obtain ⟨r, s⟩ := c
  have status := pending _ hc
  simp only at status
  subst status
  exact getWeight_pending_ne_ok_of_error_tally hw

/-- From Gloas, without the justified state, a head is one step from the justified block. -/
private theorem getHead_ok_iff_of_missing_justified_of_gloas {nodes : List ForkChoiceNode}
    {head : ForkChoiceNode}
    -- The fork is at least Gloas.
    (gloas : .glamsterdam ≤ fork)
    -- The store lacks the justified checkpoint state.
    (missing : store.checkpointStates[store.justifiedCheckpoint]? = none)
    -- The filtered node tree is `nodes`.
    (tree : store.getFilteredNodeTree config = .ok nodes)
    -- The filtered node tree is nonempty.
    (nonempty : nodes ≠ []) :
    -- The head is `head` exactly when the walk picks it among the justified block's payload nodes,
    store.getHead config = .ok head ↔
      store.heaviestChild config (.error (.unknownCheckpointState store.justifiedCheckpoint)) nodes
          { root := store.justifiedCheckpoint.root } = .ok (some head) ∧
        -- And no viable child builds on `head`.
        ∀ children, store.getNodeChildren head = .ok children → ∀ c ∈ children, c ∉ nodes := by
  have found := getNodeChildren_of_pending (store := store) gloas
    (node := { root := store.justifiedCheckpoint.root }) rfl
  have viable := filterNodeTree_child tree _ (filterNodeTree_self tree nonempty) found (by simp)
  have notPending : ∀ c, store.heaviestChild config
      (.error (.unknownCheckpointState store.justifiedCheckpoint)) nodes
      { root := store.justifiedCheckpoint.root } = .ok (some c) →
      c.root = store.justifiedCheckpoint.root ∧ c.payloadStatus ≠ .pending := by
    intro c best
    rcases List.mem_cons.mp (mem_children_of_heaviestChild found best) with rfl | hc
    · exact ⟨rfl, by simp⟩
    · split at hc
      · rw [List.mem_singleton.mp hc]
        exact ⟨rfl, by simp⟩
      · cases hc
  rw [getHead_eq_getHeadFrom_of_missing_justified missing tree (.inr nonempty), getHeadFrom]
  cases best : store.heaviestChild config
      (.error (.unknownCheckpointState store.justifiedCheckpoint)) nodes
      { root := store.justifiedCheckpoint.root } with
  | error e => simp [bind, Except.bind]
  | ok result =>
    cases result with
    | none =>
      obtain ⟨children, same, noChild⟩ := getHeadFrom_leaf (getHeadFrom_of_heaviestChild_none best)
      rw [found, Except.ok.injEq] at same
      obtain ⟨c, hc, hn⟩ := viable
      exact absurd hn (noChild c (same ▸ hc))
    | some c =>
      have lower := filterNodeTree_child_rank tree _ (filterNodeTree_self tree nonempty) found _
        (mem_children_of_heaviestChild found best)
      obtain ⟨rootEq, status⟩ := notPending c best
      obtain ⟨block, known⟩ := filterNodeTree_known tree
      obtain ⟨children, below⟩ : ∃ children, store.getNodeChildren c = .ok children := by
        obtain ⟨r, s⟩ := c
        simp only at rootEq
        subst rootEq
        exact getNodeChildren_ok_of_known known
      simp only [bind, Except.bind, lower, ↓reduceDIte, Except.ok.injEq, Option.some.injEq]
      constructor
      · intro walk
        have stop : ∀ d ∈ children, d ∉ nodes := by
          rw [getHeadFrom, bind_ok_iff] at walk
          obtain ⟨next, step, -⟩ := walk
          exact heaviestChild_not_mem_of_pending_children
            (fun d hd => ((mem_getNodeChildren_of_gloas gloas status below).mp hd).1) below step
        rw [getHeadFrom_of_heaviestChild_none (heaviestChild_eq_none_of_not_mem below stop),
          Except.ok.injEq] at walk
        subst walk
        refine ⟨rfl, fun other same => ?_⟩
        rw [below, Except.ok.injEq] at same
        exact same ▸ stop
      · rintro ⟨rfl, stop⟩
        exact getHeadFrom_of_heaviestChild_none
          (heaviestChild_eq_none_of_not_mem below (stop _ below))

/-- At every fork, without the justified state, any head is a node of the justified block. -/
theorem getHead_root_of_missing_justified {head : ForkChoiceNode}
    (missing : store.checkpointStates[store.justifiedCheckpoint]? = none)
    (got : store.getHead config = .ok head) :
    head.root = store.justifiedCheckpoint.root := by
  cases tree : store.getFilteredNodeTree config with
  | error e => simp [getHead, tree, bind, Except.bind] at got
  | ok nodes =>
    by_cases gloas : .glamsterdam ≤ fork
    · by_cases empty : nodes = []
      · subst empty
        rw [getHead_of_empty gloas tree, Except.ok.injEq] at got
        rw [← got]
      · have best :=
          ((getHead_ok_iff_of_missing_justified_of_gloas gloas missing tree empty).mp got).1
        have found := getNodeChildren_of_pending (store := store) gloas
          (node := { root := store.justifiedCheckpoint.root }) rfl
        rcases List.mem_cons.mp (mem_children_of_heaviestChild found best) with rfl | hc
        · rfl
        · split at hc
          · rw [List.mem_singleton.mp hc]
          · cases hc
    · obtain ⟨fails, stays⟩ :=
        getHead_of_missing_justified_lt_gloas (Nat.lt_of_not_le gloas) missing tree
      by_cases all : ∀ n ∈ nodes, n.root = store.justifiedCheckpoint.root
      · rw [stays all, Except.ok.injEq] at got
        rw [← got]
      · rw [fails (by simpa using all)] at got
        cases got

end Store

end EthLib.Consensus
