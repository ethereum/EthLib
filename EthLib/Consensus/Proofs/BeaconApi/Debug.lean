module

public import EthLib.Consensus.BeaconApi.Debug
public import EthLib.Consensus.Proofs.ForkChoice.Head
public import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import EthLib.Base.Proofs.FilterM
import EthLib.Base.Proofs.List

/-!
# Proofs: the views of the tree of the fork choice

A node of the tree names another as its parent exactly when it is a child of that node.

A block before Gloas has exactly one view, which the API calls full, whatever the fork of the rule.

When some leaf is viable, the head is one of the leaves that the API gives, by root and status.

This fails only under a rule from Gloas, for a head block before Gloas that a block builds on.

The API lists each leaf node once, never a pending one, and a leaf before Gloas as full.

The three counts of the payload committee are those of the block, at most the size of the committee.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {store : Store preset}
  {optimistic : OptimisticStore preset fork}

/-- The listed nodes of the tree are exactly the nodes that belong to it. -/
theorem mem_treeNodes {node : ForkChoiceNode} :
    node ∈ treeNodes store fork ↔ isTreeNode store fork node = true := by
  obtain ⟨root, status⟩ := node
  simp only [treeNodes, List.mem_flatMap, Std.TreeMap.mem_keys, isTreeNode, blockNodes]
  by_cases gloas : .glamsterdam ≤ fork
  · simp only [gloas, ↓reduceIte, List.mem_cons, ForkChoiceNode.mk.injEq, Bool.and_eq_true,
      Std.TreeMap.contains_iff_mem]
    constructor
    · rintro ⟨a, mem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | full⟩
      · exact ⟨mem, rfl⟩
      · exact ⟨mem, rfl⟩
      · split at full
        · rename_i verified
          simp only [List.mem_singleton, ForkChoiceNode.mk.injEq] at full
          obtain ⟨rfl, rfl⟩ := full
          exact ⟨mem, by simp [verified]⟩
        · cases full
    · rintro ⟨mem, allowed⟩
      refine ⟨root, mem, ?_⟩
      cases status
      · exact .inr (.inl ⟨rfl, rfl⟩)
      · simp only [bne_self_eq_false, Bool.false_or] at allowed
        exact .inr (.inr (by simp [allowed]))
      · exact .inl ⟨rfl, rfl⟩
  · simp only [gloas, ↓reduceIte, List.mem_singleton, ForkChoiceNode.mk.injEq,
      Bool.and_eq_true, Std.TreeMap.contains_iff_mem, beq_iff_eq]
    constructor
    · rintro ⟨a, mem, rfl, rfl⟩
      exact ⟨mem, rfl⟩
    · rintro ⟨mem, rfl⟩
      exact ⟨root, mem, rfl, rfl⟩

/-- A node of the tree has a node as its parent exactly when it is a child of that node.

The parent must itself belong to the tree. -/
theorem treeParent_eq_some_iff {node parent : ForkChoiceNode}
    (tree : isTreeNode store fork node = true) :
    treeParent store fork node = some parent ↔ isTreeNode store fork parent = true ∧
      ∃ children, store.getNodeChildren fork parent = .ok children ∧ node ∈ children := by
  obtain ⟨root, status⟩ := node
  simp only [isTreeNode, Bool.and_eq_true] at tree
  obtain ⟨known, allowed⟩ := tree
  rw [Std.TreeMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at known
  obtain ⟨block, found⟩ := known
  simp only [treeParent, Option.filter_eq_some_iff, parentLink, found, Option.bind_eq_bind,
    Option.bind_some]
  by_cases gloas : .glamsterdam ≤ fork
  · simp only [gloas, ↓reduceIte] at allowed
    by_cases pending : status = .pending
    · rw [ite_eq_right (by simp [pending])]
      subst pending
      constructor
      · rintro ⟨linked, parentTree⟩
        simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at linked
        obtain ⟨parentBlock, parentFound, rfl⟩ := linked
        obtain ⟨children, childrenOk⟩ := Store.getNodeChildren_ok_of_known parentFound
        refine ⟨parentTree, children, childrenOk, ?_⟩
        rw [Store.mem_getNodeChildren_of_gloas gloas (Store.parentPayloadStatus_ne_pending gloas)
          childrenOk]
        exact ⟨rfl, block, parentBlock, found, rfl, parentFound, rfl⟩
      · rintro ⟨parentTree, children, childrenOk, mem⟩
        by_cases parentPending : parent.payloadStatus = .pending
        · rw [Store.getNodeChildren_of_pending gloas parentPending, Except.ok.injEq] at childrenOk
          subst childrenOk
          simp only [List.mem_cons, ForkChoiceNode.mk.injEq] at mem
          rcases mem with ⟨-, nope⟩ | mem
          · cases nope
          · split at mem
            · simp only [List.mem_singleton, ForkChoiceNode.mk.injEq] at mem
              cases mem.2
            · cases mem
        · obtain ⟨-, other, parentBlock, otherFound, parentRoot, parentFound, built⟩ :=
            (Store.mem_getNodeChildren_of_gloas gloas parentPending childrenOk).mp mem
          rw [found, Option.some.injEq] at otherFound
          subst otherFound
          refine ⟨?_, parentTree⟩
          obtain ⟨parentRoot', parentStatus⟩ := parent
          simp only at parentRoot built parentFound
          subst parentRoot built
          simp [parentFound, pure]
    · rw [ite_eq_left ⟨gloas, pending⟩]
      have own : ⟨root, status⟩ ∈ (⟨root, .empty⟩ :: if store.isPayloadVerified root then
          [⟨root, .full⟩] else [] : List ForkChoiceNode) := by
        cases status
        · exact List.mem_cons_self
        · simp only [bne_self_eq_false, Bool.false_or] at allowed
          simp [allowed]
        · exact absurd rfl pending
      constructor
      · rintro ⟨linked, parentTree⟩
        simp only [pure, Option.some.injEq] at linked
        subst linked
        exact ⟨parentTree, _, Store.getNodeChildren_of_pending gloas rfl, own⟩
      · rintro ⟨parentTree, children, childrenOk, mem⟩
        by_cases parentPending : parent.payloadStatus = .pending
        · rw [Store.getNodeChildren_of_pending gloas parentPending, Except.ok.injEq] at childrenOk
          subst childrenOk
          refine ⟨?_, parentTree⟩
          have sameRoot : root = parent.root := by
            simp only [List.mem_cons, ForkChoiceNode.mk.injEq] at mem
            rcases mem with ⟨same, -⟩ | mem
            · exact same
            · split at mem
              · simp only [List.mem_singleton, ForkChoiceNode.mk.injEq] at mem
                exact mem.1
              · cases mem
          obtain ⟨parentRoot', parentStatus⟩ := parent
          simp only at sameRoot parentPending
          subst sameRoot parentPending
          rfl
        · exact absurd ((Store.mem_getNodeChildren_of_gloas gloas parentPending childrenOk).mp
            mem).1 pending
  · simp only [gloas, ↓reduceIte, beq_iff_eq] at allowed
    subst allowed
    have before : fork < .glamsterdam := Nat.lt_of_not_le gloas
    rw [ite_eq_right (by simp [gloas])]
    constructor
    · rintro ⟨linked, parentTree⟩
      simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at linked
      obtain ⟨parentBlock, parentFound, rfl⟩ := linked
      obtain ⟨children, childrenOk⟩ := Store.getNodeChildren_ok_of_known parentFound
      exact ⟨parentTree, children, childrenOk,
        (Store.mem_getNodeChildren before childrenOk).mpr ⟨rfl, block, found, rfl⟩⟩
    · rintro ⟨parentTree, children, childrenOk, mem⟩
      obtain ⟨-, other, otherFound, parentRoot⟩ :=
        (Store.mem_getNodeChildren before childrenOk).mp mem
      rw [found, Option.some.injEq] at otherFound
      subst otherFound
      refine ⟨?_, parentTree⟩
      obtain ⟨parentRoot', parentStatus⟩ := parent
      simp only [isTreeNode, gloas, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at parentTree
      obtain ⟨parentKnown, rfl⟩ := parentTree
      rw [Std.TreeMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at parentKnown
      obtain ⟨parentBlock, parentFound⟩ := parentKnown
      simp only at parentRoot
      subst parentRoot
      simp [parentFound, pure, Store.parentPayloadStatus_of_lt before]

/-- The nodes that the API shows are the nodes of the tree that it shows. -/
theorem mem_viewNodes {node : ForkChoiceNode} :
    node ∈ viewNodes store config fork ↔
      isTreeNode store fork node = true ∧ isViewNode store config fork node = true := by
  rw [viewNodes, List.mem_filter, mem_treeNodes]

/-- A view gives the status of the parent of its node, as the API names it. -/
theorem nodeView_parentStatus {tally : Except ForkChoiceError VoteTally} {node : ForkChoiceNode}
    {view : ForkChoiceNodeView} (made : nodeView config store optimistic tally node = .ok view) :
    view.parentPayloadStatus = viewParentStatus store config fork node := by
  simp only [nodeView, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at made
  obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := made
  rfl

/-- A node whose parent block is before Gloas names its parent full. -/
theorem viewParentStatus_preGloas {node parent : ForkChoiceNode}
    (linked : parentLink store fork node = some parent)
    (early : isGloasBlock store config fork parent.root = false) :
    viewParentStatus store config fork node = some .full := by
  simp [viewParentStatus, linked, early, bind, Option.bind]

/-- A node whose parent block is from Gloas names the status of its parent node in the tree.

It names none when the tree does not hold that node. -/
theorem viewParentStatus_gloas {node parent : ForkChoiceNode}
    (linked : parentLink store fork node = some parent)
    (late : isGloasBlock store config fork parent.root = true) :
    viewParentStatus store config fork node =
      (treeParent store fork node).map (·.payloadStatus) := by
  simp only [viewParentStatus, treeParent, linked, late, bind, Option.bind, ↓reduceIte]
  split <;> simp [Option.filter, *]

/-- A shown view gives the root of the block of the parent node of its node. -/
theorem nodeView_parentRoot {tally : Except ForkChoiceError VoteTally} {node : ForkChoiceNode}
    {view : ForkChoiceNodeView} (shown : node ∈ viewNodes store config fork)
    (made : nodeView config store optimistic tally node = .ok view) {parent : ForkChoiceNode}
    (linked : parentLink store fork node = some parent) : view.parentRoot = parent.root := by
  simp only [nodeView, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at made
  obtain ⟨block, blockOk, _, -, _, -, _, -, rfl⟩ := made
  rw [Store.block_ok_iff] at blockOk
  simp only [parentLink, blockOk, Option.bind_eq_bind, Option.bind_some] at linked
  -- A shown node is from a block of Gloas, or is pending.
  have shownNode := (mem_viewNodes.mp shown).2
  dsimp only
  by_cases pending : node.payloadStatus = .pending
  · rw [ite_eq_right (by simp [pending])] at linked
    simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at linked
    obtain ⟨_, -, rfl⟩ := linked
    simp [pending]
  · have gloasBlock : isGloasBlock store config fork node.root = true := by
      simpa [isViewNode, pending] using shownNode
    have gloas : .glamsterdam ≤ fork := by
      simp only [isGloasBlock, Bool.and_eq_true, decide_eq_true_eq] at gloasBlock
      exact gloasBlock.1
    rw [ite_eq_left ⟨gloas, pending⟩] at linked
    cases linked
    simp [gloasBlock, pending]

/-- A view ends at the execution block of the status that the API names.

Its block hash and its validity both read that status. -/
theorem nodeView_execution {tally : Except ForkChoiceError VoteTally} {node : ForkChoiceNode}
    {view : ForkChoiceNodeView} (made : nodeView config store optimistic tally node = .ok view) :
    ∃ block, store.blocks[node.root]? = some block ∧
      view.executionBlockHash = nodeBlockHash (viewStatus store config fork node) block.value ∧
      nodeValidity optimistic ⟨node.root, viewStatus store config fork node⟩ =
        .ok view.validity := by
  simp only [nodeView, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at made
  obtain ⟨block, blockOk, _, -, _, -, _, validityOk, rfl⟩ := made
  exact ⟨block, Store.block_ok_iff.mp blockOk, rfl, validityOk⟩

/-- Under a rule before Gloas the views are one per block, in the order of roots, and each is full.
-/
theorem nodeViews_preGloas_full (before : fork < .glamsterdam)
    {views : List ForkChoiceNodeView} (made : nodeViews config store optimistic = .ok views) :
    views.map (·.blockRoot) = store.blocks.keys ∧ ∀ view ∈ views, view.payloadStatus = .full := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  -- Every node of the tree is pending, so the API shows each.
  have all : viewNodes store config fork = treeNodes store fork := by
    refine List.filter_eq_self.mpr fun node mem => ?_
    have tree := mem_treeNodes.mp mem
    simp only [isTreeNode, later, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at tree
    simp [isViewNode, tree.2]
  unfold nodeViews at made
  rw [all] at made
  refine ⟨?_, fun view mem => ?_⟩
  · have rootOf : ∀ node view, nodeView config store optimistic (store.justifiedTally fork) node =
        .ok view → view.blockRoot = node.root := by
      intro node view made
      simp only [nodeView, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at made
      obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := made
      rfl
    rw [map_of_mapM_ok rootOf made]
    have single : blockNodes store fork = fun root => [⟨root, .pending⟩] := by
      funext root
      simp [blockNodes, later]
    rw [treeNodes, single]
    induction store.blocks.keys with
    | nil => rfl
    | cons root rest ih => simp [ih]
  · obtain ⟨node, -, made⟩ := mapM_ok_mem made view mem
    simp only [nodeView, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at made
    obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := made
    simp [viewStatus, isGloasBlock, later]

/-- A node of a known block belongs to the tree when its status is allowed.

From Gloas a full node needs the verified payload, and before Gloas the node must be pending. -/
private theorem isTreeNode_of_known {node : ForkChoiceNode} {block : ForkedBeaconBlock preset}
    (found : store.blocks[node.root]? = some block)
    (allowed : if .glamsterdam ≤ fork then
      node.payloadStatus ≠ .full ∨ store.isPayloadVerified node.root = true
      else node.payloadStatus = .pending) :
    isTreeNode store fork node = true := by
  simp only [isTreeNode, Bool.and_eq_true, Std.TreeMap.contains_eq_isSome_getElem?, found,
    Option.isSome_some, true_and]
  split
  · rename_i gloas
    simp only [gloas] at allowed
    simpa [bne_iff_ne] using allowed
  · rename_i gloas
    simp only [gloas] at allowed
    simpa using allowed

/-- The block of a node of the tree is known. -/
theorem known_of_isTreeNode {node : ForkChoiceNode} (tree : isTreeNode store fork node = true) :
    ∃ block, store.blocks[node.root]? = some block := by
  simp only [isTreeNode, Bool.and_eq_true] at tree
  rw [Std.TreeMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at tree
  exact tree.1

/-- Each child of a node of a known block belongs to the tree. -/
private theorem isTreeNode_of_child {node child : ForkChoiceNode}
    {children : List ForkChoiceNode} {block : ForkedBeaconBlock preset}
    (found : store.blocks[node.root]? = some block)
    (childrenOk : store.getNodeChildren fork node = .ok children) (mem : child ∈ children) :
    isTreeNode store fork child = true := by
  by_cases gloas : .glamsterdam ≤ fork
  · by_cases pending : node.payloadStatus = .pending
    · rw [Store.getNodeChildren_of_pending gloas pending, Except.ok.injEq] at childrenOk
      subst childrenOk
      rcases List.mem_cons.mp mem with rfl | mem
      · exact isTreeNode_of_known found (by simp [gloas])
      · split at mem
        · rename_i verified
          rw [List.mem_singleton.mp mem]
          exact isTreeNode_of_known found (by simp [gloas, verified])
        · cases mem
    · obtain ⟨childPending, childBlock, -, childFound, -⟩ :=
        (Store.mem_getNodeChildren_of_gloas gloas pending childrenOk).mp mem
      exact isTreeNode_of_known childFound (by simp [gloas, childPending])
  · obtain ⟨childPending, childBlock, childFound, -⟩ :=
      (Store.mem_getNodeChildren (Nat.lt_of_not_le gloas) childrenOk).mp mem
    exact isTreeNode_of_known childFound (by simp [gloas, childPending])

/-- The viable nodes below a node of the tree belong to the tree. -/
private theorem filterNodeTree_tree :
    ∀ {node : ForkChoiceNode} {nodes : List ForkChoiceNode},
      store.filterNodeTree config fork node = .ok nodes → isTreeNode store fork node = true →
      ∀ n ∈ nodes, isTreeNode store fork n = true := by
  intro node
  induction hrank : store.nodeRank node using Nat.strongRecOn generalizing node with
  | _ rank ih =>
  intro nodes walk tree n mem
  obtain ⟨block, found⟩ := known_of_isTreeNode tree
  rw [Store.filterNodeTree, bind_ok_iff] at walk
  obtain ⟨children, childrenOk, walk⟩ := walk
  by_cases empty : children.isEmpty
  · simp only [empty, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at walk
    obtain ⟨isViable, -, rfl⟩ := walk
    cases isViable
    · cases mem
    · rw [List.mem_singleton.mp mem]
      exact tree
  simp only [empty, Bool.false_eq_true, ↓reduceIte, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at walk
  obtain ⟨viable, viableOk, rfl⟩ := walk
  split at mem
  · cases mem
  rcases List.mem_append.mp mem with mem | same
  · obtain ⟨child, childMem, below, belowOk, nMem⟩ := (mem_of_flatMapM_ok viableOk n).mp mem
    split at belowOk
    · rename_i lowerRank
      exact ih _ (hrank ▸ lowerRank) rfl belowOk (isTreeNode_of_child found childrenOk childMem)
        n nMem
    · simp [throw, throwThe, MonadExceptOf.throw] at belowOk
  · rw [List.mem_singleton.mp same]
    exact tree

/-- The root of a node of a block is the root of that block. -/
private theorem root_of_mem_blockNodes {root : Root} {node : ForkChoiceNode}
    (mem : node ∈ blockNodes store fork root) : node.root = root := by
  unfold blockNodes at mem
  split at mem
  · split at mem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at mem <;>
      rcases mem with rfl | rfl | rfl <;> rfl
  · rw [List.mem_singleton.mp mem]

/-- No node of the tree is listed twice. -/
theorem treeNodes_nodup : (treeNodes store fork).Nodup := by
  unfold treeNodes
  rw [List.Nodup, List.pairwise_flatMap]
  refine ⟨fun root _ => ?_, store.blocks.nodup_keys.imp fun ne x xMem y yMem same => ne ?_⟩
  · unfold blockNodes
    split
    · split <;> simp
    · simp
  · rw [← root_of_mem_blockNodes xMem, ← root_of_mem_blockNodes yMem, same]

/-- The chain heads are the shown leaves, in order, by root and by the status the API names. -/
private theorem chainHeads_leaves {heads : List ChainHead}
    (listed : chainHeads config store optimistic = .ok heads) :
    ∃ leaves, viewLeaves store config fork = .ok leaves ∧
      heads.map (fun head => (head.root, head.payloadStatus)) =
        leaves.map fun leaf => (leaf.root, viewStatus store config fork leaf) := by
  unfold chainHeads at listed
  rw [bind_ok_iff] at listed
  obtain ⟨leaves, leavesOk, listed⟩ := listed
  refine ⟨leaves, leavesOk, map_of_mapM_ok (fun leaf head step => ?_) listed⟩
  -- Each row takes the root of its leaf and the status that the API names for it.
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
  obtain ⟨_, -, _, -, rfl⟩ := step
  rfl

/-- When some leaf below the justified block is viable, the head is a chain head. -/
theorem chainHeads_head {head : ForkChoiceNode} {heads : List ChainHead}
    -- The head computation of the store gives the node `head`.
    (found : store.getHead config fork = .ok head)
    -- The read of the filtered tree does not give the empty list.
    (viable : store.getFilteredNodeTree config fork ≠ .ok [])
    -- One of three cases holds, so the shown tree has a leaf for the head's block.
    (shape : fork < .glamsterdam ∨ isGloasBlock store config fork head.root = true ∨
      -- No held block has the head block as its parent.
      ∀ (root : Root) (block : ForkedBeaconBlock preset), store.blocks[root]? = some block →
        block.parentRoot ≠ head.root)
    -- The chain heads of the store are `heads`.
    (listed : chainHeads config store optimistic = .ok heads) :
    -- Some chain head of `heads` has the root of the head.
    ∃ chainHead ∈ heads, chainHead.root = head.root ∧
      -- Its status is the one that the API names for the head.
      chainHead.payloadStatus = viewStatus store config fork head := by
  -- Without one of the three cases, the head can be an empty node that a full block builds on.
  obtain ⟨nodes, children, tree, childrenOk, leaf⟩ := Store.getHead_leaf found
  have nonempty : nodes ≠ [] := fun nil => viable (nil ▸ tree)
  -- The head is one of the viable nodes.
  have headIn : head ∈ nodes := by
    unfold Store.getHead at found
    simp only [tree, bind, Except.bind] at found
    split at found
    · rename_i empty
      exact absurd (List.isEmpty_iff.mp empty.2) nonempty
    · rcases Store.getHeadFrom_mem found with rfl | mem
      · exact Store.filterNodeTree_self tree nonempty
      · exact mem
  -- A viable node with children has a viable child, so the head has no child.
  have noChildren : children = [] := Classical.byContradiction fun some => by
    obtain ⟨c, cMem, cIn⟩ := Store.filterNodeTree_child tree head headIn childrenOk some
    exact leaf c cMem cIn
  subst noChildren
  have startTree : isTreeNode store fork ⟨store.justifiedCheckpoint.root, .pending⟩ = true := by
    obtain ⟨block, blockFound⟩ := Store.filterNodeTree_known tree
    exact isTreeNode_of_known blockFound (by simp)
  have headTree := filterNodeTree_tree tree startTree head headIn
  -- A shown node of the head's block, named as the head, is a leaf of the shown tree.
  have shownLeaf : ∃ node, node.root = head.root ∧
      viewStatus store config fork node = viewStatus store config fork head ∧
      isTreeNode store fork node = true ∧
      isViewNode store config fork node = true ∧ isViewLeaf store config fork node = .ok true := by
    -- The store and the head block are from Gloas.
    by_cases gloasBlock : isGloasBlock store config fork head.root = true
    · exact ⟨head, rfl, rfl, headTree, by simp [isViewNode, gloasBlock],
        by simp [isViewLeaf, gloasBlock, childrenOk, bind, Except.bind, pure, Except.pure]⟩
    have notGloas : isGloasBlock store config fork head.root = false := by simpa using gloasBlock
    -- No block builds on the head's block.
    have none : (store.blocks.toList.any fun (_, block) => block.parentRoot = head.root) =
        false := by
      rw [List.any_eq_false]
      rintro ⟨root, block⟩ mem builds
      have found : store.blocks[root]? = some block :=
        Std.TreeMap.getElem?_eq_some_iff_exists_compare_eq_eq_and_mem_toList.mpr
          ⟨root, Std.ReflCmp.compare_self, mem⟩
      rcases shape with before | gloas | free
      -- Before Gloas, a block that builds on the head would give it a child.
      · have child := (Store.mem_getNodeChildren before childrenOk (child := ⟨root, .pending⟩)).mpr
          ⟨rfl, block, found, by simpa using builds⟩
        cases child
      · exact absurd gloas gloasBlock
      · exact free root block found (by simpa using builds)
    obtain ⟨block, blockFound⟩ := known_of_isTreeNode headTree
    exact ⟨⟨head.root, .pending⟩, rfl, by simp [viewStatus, notGloas],
      isTreeNode_of_known blockFound (by simp),
      by simp [isViewNode], by simp [isViewLeaf, notGloas, none, pure, Except.pure]⟩
  obtain ⟨node, sameRoot, sameStatus, nodeTree, nodeShown, nodeLeaf⟩ := shownLeaf
  obtain ⟨leaves, leavesOk, pairs⟩ := chainHeads_leaves listed
  have headLeaf : node ∈ leaves :=
    mem_filterM_ok_of_test leavesOk (mem_viewNodes.mpr ⟨nodeTree, nodeShown⟩) nodeLeaf
  have pairIn : (head.root, viewStatus store config fork head) ∈
      heads.map fun chainHead => (chainHead.root, chainHead.payloadStatus) := by
    rw [pairs, ← sameRoot, ← sameStatus]
    exact List.mem_map_of_mem headLeaf
  obtain ⟨chainHead, chainHeadMem, same⟩ := List.mem_map.mp pairIn
  simp only [Prod.mk.injEq] at same
  exact ⟨chainHead, chainHeadMem, same.1, same.2⟩

/-- A root and a status are a chain head exactly when a shown node has them and is a shown leaf.

The status is the one that the API names, so the node of a block before Gloas has status full. -/
theorem mem_chainHeads_iff {heads : List ChainHead}
    (listed : chainHeads config store optimistic = .ok heads) (root : Root)
    (status : PayloadStatus) :
    (root, status) ∈ heads.map (fun head => (head.root, head.payloadStatus)) ↔
      ∃ node ∈ viewNodes store config fork, node.root = root ∧
        viewStatus store config fork node = status ∧
          isViewLeaf store config fork node = .ok true := by
  obtain ⟨leaves, leavesOk, pairs⟩ := chainHeads_leaves listed
  rw [pairs, List.mem_map]
  constructor
  · rintro ⟨node, mem, same⟩
    simp only [Prod.mk.injEq] at same
    exact ⟨node, mem_of_filterM_ok leavesOk mem, same.1, same.2,
      passes_of_mem_filterM_ok leavesOk mem⟩
  · rintro ⟨node, mem, rfl, rfl, leaf⟩
    exact ⟨node, mem_filterM_ok_of_test leavesOk mem leaf, rfl⟩

/-- A block before Gloas that another block builds on is no chain head, under a rule of any fork. -/
theorem chainHeads_preGloas_parent {heads : List ChainHead}
    (listed : chainHeads config store optimistic = .ok heads) {root childRoot : Root}
    {block child : ForkedBeaconBlock preset} (found : store.blocks[root]? = some block)
    (early : blockFork config block < .glamsterdam)
    (builds : store.blocks[childRoot]? = some child) (parent : child.parentRoot = root) :
    root ∉ heads.map (·.root) := by
  intro mem
  obtain ⟨chainHead, chainHeadMem, rfl⟩ := List.mem_map.mp mem
  obtain ⟨node, -, rootEq, -, leaf⟩ :=
    (mem_chainHeads_iff listed _ _).mp (List.mem_map_of_mem chainHeadMem)
  have below : ¬ .glamsterdam ≤ blockFork config block := Nat.not_le.mpr early
  have notGloas : isGloasBlock store config fork node.root = false := by
    simp [isGloasBlock, rootEq, found, below]
  -- The child block is in the store, so the single node of the block has a child.
  have some : (store.blocks.toList.any fun (_, block) => block.parentRoot = node.root) = true :=
    List.any_eq_true.mpr ⟨(childRoot, child),
      Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr builds, by simp [parent, rootEq]⟩
  simp [isViewLeaf, notGloas, some, pure, Except.pure] at leaf

/-- No root is a chain head twice with the same status.

A block from Gloas can still be a chain head twice, as its empty and as its full node. -/
theorem chainHeads_nodup {heads : List ChainHead}
    (listed : chainHeads config store optimistic = .ok heads) :
    (heads.map fun head => (head.root, head.payloadStatus)).Nodup := by
  obtain ⟨leaves, leavesOk, pairs⟩ := chainHeads_leaves listed
  rw [pairs]
  -- The leaves are a sublist of the tree, whose nodes are distinct.
  have sub : leaves.Sublist (treeNodes store fork) :=
    (sublist_of_filterM_ok leavesOk).trans List.filter_sublist
  rw [List.Nodup, List.pairwise_map]
  -- Two distinct leaves with the same root and status would be the same node.
  refine (sub.nodup treeNodes_nodup).imp_of_mem fun {x y} xMem yMem ne same => ne ?_
  obtain ⟨xRoot, xStatus⟩ := x
  obtain ⟨yRoot, yStatus⟩ := y
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, status⟩ := same
  have xShown := (mem_viewNodes.mp (mem_of_filterM_ok leavesOk xMem)).2
  have yShown := (mem_viewNodes.mp (mem_of_filterM_ok leavesOk yMem)).2
  -- A block from Gloas names each node by its own status; a block before Gloas shows one node.
  by_cases gloasBlock : isGloasBlock store config fork xRoot = true
  · simp only [viewStatus, gloasBlock, ↓reduceIte] at status
    rw [status]
  · simp only [isViewNode, gloasBlock, Bool.false_or, beq_iff_eq] at xShown yShown
    rw [xShown, yShown]

/-- A chain head whose block is before Gloas is full, under a rule of any fork.

The source asks this of every leaf before Gloas. -/
theorem chainHeads_preGloas_full {heads : List ChainHead}
    (listed : chainHeads config store optimistic = .ok heads) {chainHead : ChainHead}
    (mem : chainHead ∈ heads) {block : ForkedBeaconBlock preset}
    (found : store.blocks[chainHead.root]? = some block)
    (early : blockFork config block < .glamsterdam) :
    chainHead.payloadStatus = .full := by
  obtain ⟨node, -, rootEq, statusEq, -⟩ :=
    (mem_chainHeads_iff listed _ _).mp (List.mem_map_of_mem (f := fun head : ChainHead =>
      (head.root, head.payloadStatus)) mem)
  have below : ¬ .glamsterdam ≤ blockFork config block := Nat.not_le.mpr early
  -- The API names the node of a block before Gloas full.
  rw [← statusEq]
  simp [viewStatus, isGloasBlock, rootEq, found, below]

/-- No chain head is pending: it is the empty or the full node of its block.

This holds under a rule of any fork. -/
theorem chainHeads_ne_pending {heads : List ChainHead}
    (listed : chainHeads config store optimistic = .ok heads) {chainHead : ChainHead}
    (mem : chainHead ∈ heads) : chainHead.payloadStatus ≠ .pending := by
  obtain ⟨node, -, -, statusEq, leaf⟩ :=
    (mem_chainHeads_iff listed _ _).mp (List.mem_map_of_mem (f := fun head : ChainHead =>
      (head.root, head.payloadStatus)) mem)
  rw [← statusEq]
  intro pending
  by_cases gloasBlock : isGloasBlock store config fork node.root = true
  · have gloas : .glamsterdam ≤ fork := by
      simp only [isGloasBlock, Bool.and_eq_true, decide_eq_true_eq] at gloasBlock
      exact gloasBlock.1
    simp only [viewStatus, gloasBlock, ↓reduceIte] at pending
    -- From Gloas a pending node always has its empty node as a child.
    simp [isViewLeaf, gloasBlock, Store.getNodeChildren_of_pending gloas pending, bind,
      Except.bind, pure, Except.pure] at leaf
  -- The API names the node of a block before Gloas full.
  · simp [viewStatus, gloasBlock] at pending

/-- The optimistic flag of a chain head reads the validity of its own node alone. -/
theorem chainHeads_flag {heads : List ChainHead}
    (listed : chainHeads config store optimistic = .ok heads) {chainHead : ChainHead}
    (mem : chainHead ∈ heads) :
    ∃ validity, nodeValidity optimistic
        { root := chainHead.root, payloadStatus := chainHead.payloadStatus } = .ok validity ∧
      chainHead.executionOptimistic = (validity == .optimistic) := by
  unfold chainHeads at listed
  rw [bind_ok_iff] at listed
  obtain ⟨_, -, listed⟩ := listed
  obtain ⟨leaf, -, step⟩ := mapM_ok_mem listed chainHead mem
  -- The row takes the status of its leaf and the validity of that same node.
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
  obtain ⟨_, -, validity, validityOk, rfl⟩ := step
  exact ⟨validity, validityOk, rfl⟩

/-- The views follow the nodes that the API shows, by root and by the status that it names. -/
theorem nodeViews_nodes {views : List ForkChoiceNodeView}
    (made : nodeViews config store optimistic = .ok views) :
    views.map (fun view => (view.blockRoot, view.payloadStatus)) =
      (viewNodes store config fork).map fun node =>
        (node.root, viewStatus store config fork node) := by
  unfold nodeViews at made
  refine map_of_mapM_ok (fun node view made => ?_) made
  simp only [nodeView, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at made
  obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := made
  rfl

/-- The nodes of the tree with the root of a held block are the nodes of that block. -/
private theorem treeNodes_filter_root {root : Root} (known : root ∈ store.blocks) :
    (treeNodes store fork).filter (·.root = root) = blockNodes store fork root := by
  -- A block's nodes carry its root, so only the block with that root keeps any.
  have each : ∀ key, (blockNodes store fork key).filter (·.root = root) =
      if key = root then blockNodes store fork root else [] := by
    intro key
    split
    · rename_i same
      subst same
      exact List.filter_eq_self.mpr fun node mem => by simp [root_of_mem_blockNodes mem]
    · rename_i other
      exact List.filter_eq_nil_iff.mpr fun node mem => by simp [root_of_mem_blockNodes mem, other]
  unfold treeNodes
  rw [List.filter_flatMap]
  simp only [each]
  have mem : root ∈ store.blocks.keys := Std.TreeMap.mem_keys.mpr known
  have nodup := store.blocks.nodup_keys
  generalize store.blocks.keys = keys at mem nodup
  induction keys with
  | nil => cases mem
  | cons key rest ih =>
    rw [List.nodup_cons] at nodup
    by_cases same : key = root
    · subst same
      -- The other keys differ from it, so they keep no node.
      have none :
          rest.flatMap (fun other => if other = key then blockNodes store fork key else []) =
            [] := List.flatMap_eq_nil_iff.mpr fun other mem => by
        simp [show other ≠ key from fun same => nodup.1 (same ▸ mem)]
      simp only [List.flatMap_cons, ↓reduceIte, none, List.append_nil]
    · simp only [List.flatMap_cons, same, ↓reduceIte, List.nil_append]
      exact ih ((List.mem_cons.mp mem).resolve_left fun h => same h.symm) nodup.2

/-- The views of a held block name the statuses of its nodes that the API shows. -/
theorem nodeViews_block {views : List ForkChoiceNodeView}
    (made : nodeViews config store optimistic = .ok views) {root : Root}
    (known : root ∈ store.blocks) :
    (views.filter (·.blockRoot = root)).map (·.payloadStatus) =
      ((blockNodes store fork root).filter (isViewNode store config fork)).map
        (viewStatus store config fork) := by
  have pairs := congrArg (fun pairs => (pairs.filter (·.1 = root)).map Prod.snd)
    (nodeViews_nodes made)
  simp only [List.filter_map, List.map_map, Function.comp_def] at pairs
  rw [← treeNodes_filter_root known, List.filter_filter, pairs, viewNodes, List.filter_filter]
  congr 2
  funext node
  exact Bool.and_comm _ _

/-- A block before Gloas has exactly one view, and it is full, whatever the fork of the rule. -/
theorem nodeViews_preGloas_block {views : List ForkChoiceNodeView}
    (made : nodeViews config store optimistic = .ok views) {root : Root}
    {block : ForkedBeaconBlock preset} (found : store.blocks[root]? = some block)
    (early : blockFork config block < .glamsterdam) :
    (views.filter (·.blockRoot = root)).map (·.payloadStatus) = [.full] := by
  have known : root ∈ store.blocks := Std.TreeMap.mem_iff_isSome_getElem?.mpr (by simp [found])
  have below : ¬ .glamsterdam ≤ blockFork config block := Nat.not_le.mpr early
  have notGloas : isGloasBlock store config fork root = false := by
    simp [isGloasBlock, found, below]
  rw [nodeViews_block made known]
  -- Only the pending node of the block is shown.
  have shown :
      (blockNodes store fork root).filter (isViewNode store config fork) = [⟨root, .pending⟩] := by
    unfold blockNodes
    split
    · split <;> simp [isViewNode, notGloas]
    · simp [isViewNode]
  simp [shown, viewStatus, notGloas]

/-- A block of Gloas under a rule from Gloas has exactly its pending and empty views.

Then comes its full view, once its payload is verified. -/
theorem nodeViews_gloas_block (gloas : .glamsterdam ≤ fork) {views : List ForkChoiceNodeView}
    (made : nodeViews config store optimistic = .ok views) {root : Root}
    {block : ForkedBeaconBlock preset} (found : store.blocks[root]? = some block)
    (late : .glamsterdam ≤ blockFork config block) :
    (views.filter (·.blockRoot = root)).map (·.payloadStatus) =
      .pending :: .empty :: if store.isPayloadVerified root then [.full] else [] := by
  have known : root ∈ store.blocks := Std.TreeMap.mem_iff_isSome_getElem?.mpr (by simp [found])
  have isGloas : isGloasBlock store config fork root = true := by
    simp [isGloasBlock, found, gloas, late]
  rw [nodeViews_block made known]
  have all :
      (blockNodes store fork root).filter (isViewNode store config fork) =
        blockNodes store fork root :=
    List.filter_eq_self.mpr fun node mem => by
      simp [isViewNode, root_of_mem_blockNodes mem, isGloas]
  rw [all]
  simp only [blockNodes, gloas, ↓reduceIte]
  split <;> simp [viewStatus, isGloas]

/-- A view gives the three counts of the payload committee for its block. -/
theorem nodeView_ptcCounts {tally : Except ForkChoiceError VoteTally} {node : ForkChoiceNode}
    {view : ForkChoiceNodeView} (made : nodeView config store optimistic tally node = .ok view) :
    { attesterCount := view.payloadAttesterCount
      availabilityYesCount := view.payloadAvailabilityYesCount
      dataAvailabilityYesCount := view.payloadDataAvailabilityYesCount } =
        ptcCounts store config fork node.root := by
  simp only [nodeView, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at made
  obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := made
  rfl

/-- Each count is at most the size of the committee, when each vote has an entry per position.

The votes for on time are among the recorded votes. -/
theorem ptcCounts_le (sized : store.VotesSized fork) (root : Root) :
    (ptcCounts store config fork root).attesterCount.toNat ≤ (ptcSize preset fork).toNat ∧
      (ptcCounts store config fork root).availabilityYesCount ≤
        (ptcCounts store config fork root).attesterCount ∧
      (ptcCounts store config fork root).dataAvailabilityYesCount.toNat ≤
        (ptcSize preset fork).toNat := by
  by_cases gloas : .glamsterdam ≤ fork
  · by_cases gloasBlock : isGloasBlock store config fork root = true
    · simp only [ptcCounts, gloas, ↓reduceIte, gloasBlock, ↓reduceIte]
      have timelyFits : ((store.payloadTimelinessVote[root]?).getD
          (Array.replicate (ptcSize preset fork).toNat none)).size ≤
            (ptcSize preset fork).toNat := by
        cases found : store.payloadTimelinessVote[root]? with
        | none => simp
        | some votes => exact (sized gloas root votes (.inl found)).le
      have availableFits : ((store.payloadDataAvailabilityVote[root]?).getD
          (Array.replicate (ptcSize preset fork).toNat none)).size ≤
            (ptcSize preset fork).toNat := by
        cases found : store.payloadDataAvailabilityVote[root]? with
        | none => simp
        | some votes => exact (sized gloas root votes (.inr found)).le
      generalize (store.payloadTimelinessVote[root]?).getD _ = timely at timelyFits ⊢
      generalize (store.payloadDataAvailabilityVote[root]?).getD _ = available
        at availableFits ⊢
      have fits := (ptcSize preset fork).toNat_lt
      have voted := List.countP_le_length (p := (·.isSome)) (l := timely.toList)
      have yes : timely.toList.countP (· == some true) ≤ timely.toList.countP (·.isSome) :=
        List.countP_mono_left fun x _ h => by simp_all
      have availableYes := List.countP_le_length (p := (· == some true)) (l := available.toList)
      simp only [Array.length_toList] at voted availableYes
      refine ⟨?_, ?_, ?_⟩
      · exact Nat.le_trans UInt64.toNat_ofNat_le (Nat.le_trans voted timelyFits)
      · rw [UInt64.le_iff_toNat_le]
        simp only [UInt64.toNat_ofNat']
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        exact yes
      · exact Nat.le_trans UInt64.toNat_ofNat_le (Nat.le_trans availableYes availableFits)
    · simp [ptcCounts, gloas, gloasBlock]
  · simp [ptcCounts, gloas]

/-- In a reachable store each count is at most the size of the committee. -/
theorem ptcCounts_le_of_reachable {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork}
    -- The handlers built the store from the anchor.
    (reachable : Store.ReachableAt config anchorState anchorBlock store) (root : Root) :
    -- The count of positions with a recorded vote is at most the size of the committee.
    (ptcCounts store config fork root).attesterCount.toNat ≤ (ptcSize preset fork).toNat ∧
      -- The count of votes that the payload came on time is at most that count.
      (ptcCounts store config fork root).availabilityYesCount ≤
        (ptcCounts store config fork root).attesterCount ∧
      -- The count of votes that the blob data is available is at most the size of the committee.
      (ptcCounts store config fork root).dataAvailabilityYesCount.toNat ≤
        (ptcSize preset fork).toNat :=
  ptcCounts_le reachable.votesSized root

/-- Under a rule before Gloas the three counts are zero. -/
theorem ptcCounts_preGloas (before : fork < .glamsterdam) (root : Root) :
    ptcCounts store config fork root =
      { attesterCount := 0, availabilityYesCount := 0, dataAvailabilityYesCount := 0 } := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  simp [ptcCounts, later]

/-- The three counts of a block before Gloas are zero, whatever the fork of the rule. -/
theorem ptcCounts_preGloas_block {root : Root} {block : ForkedBeaconBlock preset}
    (found : store.blocks[root]? = some block) (early : blockFork config block < .glamsterdam) :
    ptcCounts store config fork root =
      { attesterCount := 0, availabilityYesCount := 0, dataAvailabilityYesCount := 0 } := by
  have below : ¬ .glamsterdam ≤ blockFork config block := Nat.not_le.mpr early
  simp [ptcCounts, isGloasBlock, found, below]

/-- Without the justified state, the fork choice answer fails with code 500 once a block is held.

The weight of each pending node of the answer reads the votes of that state. -/
theorem forkChoiceResponse_eq_error_iff_of_missing_justified
    -- The store lacks the justified checkpoint state.
    (missing : store.checkpointStates[store.justifiedCheckpoint]? = none) :
    -- The answer fails with code 500 exactly when the store holds a block.
    forkChoiceResponse config store optimistic = .error (internalError "no fork choice nodes") ↔
      ∃ root, root ∈ store.blocks := by
  unfold forkChoiceResponse
  constructor
  · intro failed
    refine Classical.byContradiction fun noBlock => ?_
    -- Without a block, the API shows no node, so the answer has nothing to weigh.
    have noKeys : store.blocks.keys = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun root mem =>
        noBlock ⟨root, Std.TreeMap.mem_keys.mp mem⟩
    have noViews : nodeViews config store optimistic = .ok [] := by
      simp [nodeViews, viewNodes, treeNodes, noKeys, pure, Except.pure]
    simp [noViews, Except.mapError, bind, Except.bind, pure, Except.pure] at failed
  · rintro ⟨root, known⟩
    cases views : nodeViews config store optimistic with
    | error e => rfl
    | ok views' =>
      exfalso
      -- The API shows the pending node of the block, whose weight needs the tally.
      have mem : ({ root } : ForkChoiceNode) ∈ viewNodes store config fork := by
        rw [viewNodes, List.mem_filter, treeNodes, List.mem_flatMap]
        refine ⟨⟨root, Std.TreeMap.mem_keys.mpr known, ?_⟩, by simp [isViewNode]⟩
        unfold blockNodes
        split <;> simp
      rw [nodeViews, Store.justifiedTally_of_missing_justified missing] at views
      obtain ⟨v, hv⟩ := mapM_ok_of_mem views _ mem
      simp only [nodeView, bind_ok_iff] at hv
      obtain ⟨_, -, _, -, w, hw, -⟩ := hv
      exact Store.getWeight_pending_ne_ok_of_error_tally hw

end EthLib.Consensus.BeaconApi
