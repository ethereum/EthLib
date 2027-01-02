module

public import EthLib.Consensus.Proofs.ForkChoice.BlockAgreement
public import EthLib.Consensus.Proofs.ForkChoice.HonestVotes
public import EthLib.Consensus.Proofs.ForkChoice.SlashingPivot
public import EthLib.Consensus.Proofs.ForkChoice.VoteDelivery
import EthLib.Base.Proofs.MapM
import EthLib.Consensus.Proofs.ForkChoice.BlockStates
import EthLib.Consensus.Proofs.ForkChoice.CheckpointBlocks
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalTransport
import EthLib.Consensus.Proofs.ForkChoice.Head
import EthLib.Consensus.Proofs.ForkChoice.HeadTotality
import EthLib.Consensus.Proofs.ForkChoice.ProposerHead
import all EthLib.Consensus.Proofs.ForkChoice.SlashingPivot
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import EthLib.Consensus.Proofs.ForkChoice.VoteOrder

/-!
# Proofs: agreement and disagreement of fork-choice heads

Two stores of one anchor choose one head when they agree on what the head rule reads.

From Gloas, it also needs the same verified payloads and agreement on what decides a boost.

With no boosted block, the payload committee votes do not change the head.

Before Gloas, disputed stake bounds the winning margins when two quiet honest nodes disagree.
-/

@[expose] public section

namespace EthLib.Consensus

section

open EthLib EthLib.Base EthLib.Consensus

variable {preset : Preset} {config : Config} {fork : Fork} {a b : Store preset fork}

/-- Two maps with the same entries under a test list them alike. -/
private theorem filter_toList {x y : Std.TreeMap Root (BeaconBlock preset fork)}
    {test : BeaconBlock preset fork → Bool}
    (same : ∀ (root : Root) (block : BeaconBlock preset fork), test block = true →
      (x[root]? = some block ↔ y[root]? = some block)) :
    x.toList.filter (fun p => test p.2) = y.toList.filter (fun p => test p.2) := by
  have ordered : ∀ z : Std.TreeMap Root (BeaconBlock preset fork),
      (z.toList.filter (fun p => test p.2)).Pairwise (fun p q => compare p.1 q.1 = .lt) :=
    fun z => Std.TreeMap.ordered_keys_toList.filter _
  refine List.Perm.eq_of_pairwise (le := fun p q => compare p.1 q.1 = .lt) ?_
    (ordered x) (ordered y) ?_
  · intro p q _ _ pq qp
    exact absurd (Std.TransCmp.lt_trans pq qp) (by simp)
  · have nodup : ∀ z : Std.TreeMap Root (BeaconBlock preset fork),
        (z.toList.filter (fun p => test p.2)).Nodup := fun z =>
      (ordered z).imp fun {p q} lt eq => by subst eq; simp at lt
    refine (List.perm_ext_iff_of_nodup (nodup x) (nodup y)).mpr fun ⟨root, block⟩ => ?_
    simp only [List.mem_filter, Std.TreeMap.mem_toList_iff_getElem?_eq_some]
    constructor
    · rintro ⟨held, ok⟩; exact ⟨(same root block ok).mp held, ok⟩
    · rintro ⟨held, ok⟩; exact ⟨(same root block ok).mpr held, ok⟩

/-- Two stores share the tree above a set of roots and judge alike each node childless in `a`. -/
private structure Shared (config : Config) (fork : Fork) (tree : Root → Prop)
    (a b : Store preset fork) :
    Prop where
  held : ∀ root, tree root → ∃ block, a.blocks[root]? = some block ∧ b.blocks[root]? = some block
  child : ∀ root, tree root → ∀ (next : Root) (block : BeaconBlock preset fork),
    block.parentRoot = root →
    (a.blocks[next]? = some block ↔ b.blocks[next]? = some block)
  up : ∀ root, tree root → ∀ (next : Root) (block : BeaconBlock preset fork),
    block.parentRoot = root →
    a.blocks[next]? = some block → tree next
  viable : ∀ node : ForkChoiceNode, tree node.root → a.getNodeChildren node = .ok [] →
    a.isViableLeaf config { root := node.root } = b.isViableLeaf config { root := node.root }
  verified : ∀ (gloas : .glamsterdam ≤ fork) root, tree root →
    a.isPayloadVerified gloas root = b.isPayloadVerified gloas root

/-- A node of the shared tree has the same children in both stores. -/
private theorem children_eq {tree : Root → Prop} (shared : Shared config fork tree a b)
    {node : ForkChoiceNode} (inside : tree node.root) :
    a.getNodeChildren node = b.getNodeChildren node := by
  by_cases pending : .glamsterdam ≤ fork ∧ node.payloadStatus = .pending
  · rw [Store.getNodeChildren_of_pending pending.1 pending.2,
      Store.getNodeChildren_of_pending pending.1 pending.2, shared.verified _ _ inside]
  obtain ⟨block, one, two⟩ := shared.held _ inside
  have lists := filter_toList (x := a.blocks) (y := b.blocks)
    (test := fun block => decide (block.parentRoot = node.root))
    (fun root block ok => shared.child _ inside root block (of_decide_eq_true ok))
  -- The same child blocks build on the same payload status of their common parent.
  simp only [Store.getNodeChildren, pending, ↓reduceDIte, lists, Store.block_ok_iff.mpr one,
    Store.block_ok_iff.mpr two]

/-- Each child of a node of the shared tree has its root in the tree. -/
private theorem children_tree {tree : Root → Prop} (shared : Shared config fork tree a b)
    {node : ForkChoiceNode} (inside : tree node.root)
    {children : List ForkChoiceNode} (read : a.getNodeChildren node = .ok children)
    (child : ForkChoiceNode) (mem : child ∈ children) : tree child.root := by
  by_cases gloas : .glamsterdam ≤ fork
  · by_cases pending : node.payloadStatus = .pending
    · rw [Store.getNodeChildren_of_pending gloas pending, Except.ok.injEq] at read
      subst children
      split at mem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      · rcases mem with rfl | rfl <;> exact inside
      · subst child; exact inside
    obtain ⟨-, block, _, found, parent, -⟩ :=
      (Store.mem_getNodeChildren_of_gloas gloas pending read).mp mem
    exact shared.up _ inside _ _ parent found
  obtain ⟨-, block, found, parent⟩ :=
    (Store.mem_getNodeChildren (Nat.lt_of_not_le gloas) read).mp mem
  exact shared.up _ inside _ _ parent found

/-- A node of the shared tree has the same rank in both stores. -/
private theorem rank_eq {tree : Root → Prop} (shared : Shared config fork tree a b)
    {node : ForkChoiceNode} (inside : tree node.root) : a.nodeRank node = b.nodeRank node := by
  obtain ⟨block, left, right⟩ := shared.held _ inside
  simp only [Store.nodeRank, left, right]

/-- The filtered tree of a shared node is the same in both stores. -/
private theorem filter_eq {tree : Root → Prop} (shared : Shared config fork tree a b)
    (node : ForkChoiceNode) (inside : tree node.root) :
    a.filterNodeTree config node = b.filterNodeTree config node := by
  generalize bound : a.nodeRank node = n
  induction n using Nat.strong_induction_on generalizing node with
  | _ n ih =>
    rw [Store.filterNodeTree, Store.filterNodeTree, ← children_eq shared inside]
    cases read : a.getNodeChildren node with
    | error fault => rfl
    | ok children =>
      simp only [bind, Except.bind]
      by_cases empty : children.isEmpty
      · -- Leaf viability reads only the root.
        have viable : a.isViableLeaf config node = b.isViableLeaf config node :=
          shared.viable _ inside (by rw [read, List.isEmpty_iff.mp empty])
        simp only [empty, ↓reduceIte, viable]
      · simp only [empty, Bool.false_eq_true, ↓reduceIte]
        rw [flatMapM_congr (g := fun child =>
          if _lower : b.nodeRank child < b.nodeRank node then
            b.filterNodeTree config child
          else throw (.parentSlotNotLower child.root))]
        intro child mem
        have kept := children_tree shared inside read child mem
        rw [← rank_eq shared kept, ← rank_eq shared inside]
        split
        · rename_i lower
          exact ih _ (bound ▸ lower) child kept rfl
        · rfl

/-- Two successful walks agree when the stores give each shared child the same keys. -/
private theorem walk_eq {tree : Root → Prop} (shared : Shared config fork tree a b)
    -- The walk considers only the nodes in this list.
    (nodes : List ForkChoiceNode)
    -- Two successful comparison keys of a shared child agree.
    (weigh : ∀ child ∈ nodes, tree child.root →
      ∀ x y, a.weighNode config a.justifiedTally child = .ok x →
        b.weighNode config b.justifiedTally child = .ok y → x = y)
    -- The starting node belongs to the shared tree.
    (node : ForkChoiceNode) (inside : tree node.root) {headA headB : ForkChoiceNode}
    -- The first walk returns a head.
    (one : a.getHeadFrom config a.justifiedTally nodes node = .ok headA)
    -- The second walk also returns a head.
    (two : b.getHeadFrom config b.justifiedTally nodes node = .ok headB) :
    -- Both the root and payload status agree.
    headA = headB := by
  generalize bound : a.nodeRank node = n
  induction n using Nat.strong_induction_on generalizing node with
  | _ n ih =>
    rw [Store.getHeadFrom, bind_ok_iff] at one two
    obtain ⟨best, step, one⟩ := one
    obtain ⟨other, next, two⟩ := two
    obtain ⟨children, xs, read, left, first⟩ := Store.heaviestChild_eq step
    obtain ⟨more, ys, readB, right, second⟩ := Store.heaviestChild_eq next
    rw [← children_eq shared inside, read, Except.ok.injEq] at readB
    subst more
    have same : best = other := by
      rw [← first, ← second]
      rw [Base.mapM_congr (g := b.weighNode config b.justifiedTally)] at left
      · exact congrArg chooseHeaviest (Except.ok.inj (left.symm.trans right))
      intro child mem
      obtain ⟨x, _, hx⟩ := exists_mem_of_mapM_ok left mem
      obtain ⟨y, _, hy⟩ := exists_mem_of_mapM_ok right mem
      rw [hx, hy, Except.ok.injEq]
      obtain ⟨hc, hn⟩ := List.mem_filter.mp mem
      exact weigh child (of_decide_eq_true hn) (children_tree shared inside read child hc)
        x y hx hy
    rw [← same] at two
    cases best with
    | none => exact Except.ok.inj (one.symm.trans two)
    | some child =>
      have kept := children_tree shared inside read child
        (Store.mem_children_of_heaviestChild read step)
      simp only [← rank_eq shared kept, ← rank_eq shared inside] at two
      simp only at one
      split at one
      · rename_i lower
        simp only [lower, ↓reduceDIte] at two
        exact ih _ (bound ▸ lower) child kept one two rfl
      · cases one

end

section

open EthLib EthLib.Base EthLib.Consensus EthLib.Serialization.Ssz

variable {preset : Preset} {config : Config} {fork : Fork} {store after : Store preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}

/-- Two stores with one block, one state and one justification epoch at a root read one source. -/
private theorem source_epoch_of_justification {a b : Store preset fork} {root : Root}
    {block : BeaconBlock preset fork} {state : BeaconState preset fork} {first second : Checkpoint}
    -- The first store holds `block` at `root`.
    (leftBlock : a.blocks[root]? = some block)
    -- The second store holds that block at `root`.
    (rightBlock : b.blocks[root]? = some block)
    -- The first store holds `state` at `root`.
    (leftState : a.blockStates[root]? = some state)
    -- The second store holds the same state at `root`.
    (rightState : b.blockStates[root]? = some state)
    -- The first store records `first` as the unrealized justification of `root`.
    (firstOk : a.unrealizedJustifications[root]? = some first)
    -- The second store records `second` for it.
    (secondOk : b.unrealizedJustifications[root]? = some second)
    -- The two checkpoints have one epoch.
    (same : first.epoch = second.epoch)
    -- Both stores read the same current store epoch.
    (clock : a.getCurrentStoreEpoch config = b.getCurrentStoreEpoch config) :
    -- Both stores read the same voting source epoch for `root`.
    (a.getVotingSource config root).map (·.epoch) =
      (b.getVotingSource config root).map (·.epoch) := by
  simp only [Store.getVotingSource, Store.block_ok_iff.mpr leftBlock,
    Store.block_ok_iff.mpr rightBlock, clock, firstOk, secondOk, leftState,
    rightState, bind, Except.bind]
  cases b.getCurrentStoreEpoch config with
  | error fault => rfl
  | ok epoch =>
    dsimp only
    split
    · simp [pure, Except.pure, Except.map, same]
    · rfl

/-- Two reachable stores with one block and one state at a root read one voting source epoch. -/
private theorem source_epoch {a b : Store preset fork} {root : Root}
    {block : BeaconBlock preset fork} {state : BeaconState preset fork}
    -- The first store is reachable from the anchor.
    (left : Store.Reachable config anchorState anchorBlock a)
    -- The second store is reachable from the anchor.
    (right : Store.Reachable config anchorState anchorBlock b)
    -- Both stores hold the same block at `root`.
    (leftBlock : a.blocks[root]? = some block)
    -- The second store holds that block at `root`.
    (rightBlock : b.blocks[root]? = some block)
    -- The first store holds `state` at `root`.
    (leftState : a.blockStates[root]? = some state)
    -- The second store holds the same state at `root`.
    (rightState : b.blockStates[root]? = some state)
    -- Both stores read the same current store epoch.
    (clock : a.getCurrentStoreEpoch config = b.getCurrentStoreEpoch config) :
    -- Both stores read the same voting source epoch for `root`.
    (a.getVotingSource config root).map (·.epoch) =
      (b.getVotingSource config root).map (·.epoch) := by
  obtain ⟨first, firstOk⟩ := Option.isSome_iff_exists.mp
    (left.unrealizedJustification_isSome (root := root)
      (by simp [Std.TreeMap.contains_eq_isSome_getElem?, leftBlock]))
  obtain ⟨second, secondOk⟩ := Option.isSome_iff_exists.mp
    (right.unrealizedJustification_isSome (root := root)
      (by simp [Std.TreeMap.contains_eq_isSome_getElem?, rightBlock]))
  have same : first.epoch = second.epoch := by
    rcases left.unrealizedJustification_origin firstOk with
        ⟨at₁, one, -⟩ | ⟨off₁, s₁, p, held₁, run₁, one⟩ <;>
      rcases right.unrealizedJustification_origin secondOk with
        ⟨at₂, two, -⟩ | ⟨off₂, s₂, q, held₂, run₂, two⟩
    · rw [one, two]
    · exact absurd at₁ off₂
    · exact absurd at₂ off₁
    · rw [leftState, Option.some.injEq] at held₁
      rw [rightState, Option.some.injEq] at held₂
      subst held₁ held₂
      rw [run₁, Except.ok.injEq] at run₂
      rw [one, two, run₂]
  exact source_epoch_of_justification leftBlock rightBlock leftState rightState firstOk secondOk
    same clock

end

section

open EthLib EthLib.Base EthLib.Consensus

variable {preset : Preset} {config : Config} {fork : Fork} {a b store : Store preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}

/-- Two stores of one anchor give one ancestor of a shared block, at each slot from the anchor. -/
private theorem walk_same
    -- The first store is reachable from the anchor.
    (left : Store.Reachable config anchorState anchorBlock a)
    -- The second store is reachable from the anchor.
    (right : Store.Reachable config anchorState anchorBlock b)
    -- The anchor block is at or before the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The first store does not hold the parent of the anchor block.
    (absentLeft : a.blocks[anchorBlock.parentRoot]? = none)
    -- Both stores agree on every block root they both hold.
    (agree : ∀ (root : Root) (x y : BeaconBlock preset fork), a.blocks[root]? = some x →
      b.blocks[root]? = some y → x = y)
    {node : ForkChoiceNode} {x y : BeaconBlock preset fork}
    -- The first store holds a block at `node.root`.
    (heldLeft : a.blocks[node.root]? = some x)
    -- The second store holds a block at `node.root`.
    (heldRight : b.blocks[node.root]? = some y)
    {slot : Slot}
    -- The target slot is at or after the anchor block slot.
    (from_ : anchorBlock.slot ≤ slot) :
    -- Both stores walk from `node` to `slot` and reach the same ancestor node.
    ∃ visited, a.getAncestor node slot = .ok visited ∧
      b.getAncestor node slot = .ok visited := by
  obtain ⟨visited, walk⟩ := left.getAncestor_ok anchorSlot absentLeft heldLeft from_
  exact ⟨visited, walk, Store.getAncestor_of_same_blocks right agree from_ ⟨y, heldRight⟩ walk⟩

/-- Two stores of one anchor answer alike whether a shared block descends from another. -/
private theorem ancestor_same
    -- The first store is reachable from the anchor.
    (left : Store.Reachable config anchorState anchorBlock a)
    -- The second store is reachable from the anchor.
    (right : Store.Reachable config anchorState anchorBlock b)
    -- The anchor block is at or before the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The first store does not hold the parent of the anchor block.
    (absentLeft : a.blocks[anchorBlock.parentRoot]? = none)
    -- Both stores agree on every block root they both hold.
    (agree : ∀ (root : Root) (x y : BeaconBlock preset fork), a.blocks[root]? = some x →
      b.blocks[root]? = some y → x = y)
    {node ancestor : ForkChoiceNode} {x y p q : BeaconBlock preset fork}
    -- The first store holds `node.root`.
    (heldLeft : a.blocks[node.root]? = some x)
    -- The second store holds `node.root`.
    (heldRight : b.blocks[node.root]? = some y)
    -- The first store holds `ancestor.root`.
    (aboveLeft : a.blocks[ancestor.root]? = some p)
    -- The second store holds `ancestor.root`.
    (aboveRight : b.blocks[ancestor.root]? = some q) :
    -- Both stores give the same ancestry verdict.
    a.isAncestor node ancestor = b.isAncestor node ancestor := by
  obtain rfl := agree _ _ _ aboveLeft aboveRight
  obtain ⟨visited, one, two⟩ := walk_same left right anchorSlot absentLeft agree
    heldLeft heldRight (left.anchorSlot_le anchorSlot aboveLeft)
  simp only [Store.isAncestor, Store.block_ok_iff.mpr aboveLeft,
    Store.block_ok_iff.mpr aboveRight, bind, Except.bind, one, two]

/-- Two stores agree on whether a validator equivocates and, if it does not, on its latest vote. -/
def Store.SameVote (a b : Store preset fork) (validator : ValidatorIndex) : Prop :=
  a.equivocatingIndices.contains validator = b.equivocatingIndices.contains validator ∧
    (a.equivocatingIndices.contains validator = false →
      a.latestMessages[validator]? = b.latestMessages[validator]?)

/-- Two stores that count the same votes group them alike. -/
private theorem group_same
    -- A message held by both stores supports the same node.
    (support : ∀ (i : ValidatorIndex) message, a.latestMessages[i]? = some message →
      b.latestMessages[i]? = some message →
      a.getSupportedNode message = b.getSupportedNode message) :
    -- Both stores start with the same voters, nodes and balance sums.
    ∀ (votes : List (ValidatorIndex × Gwei)) (nodes : List ForkChoiceNode)
        (sums : Std.TreeMap ForkChoiceNode Nat ForkChoiceNode.compare),
      -- The stores agree on equivocation and on each vote they count.
      (∀ vote ∈ votes, Store.SameVote a b vote.1) →
      -- They return the same groups in the same order.
      a.groupVotes votes nodes sums = b.groupVotes votes nodes sums
  | [], _, _, _ => rfl
  | (index, balance) :: rest, nodes, sums, same => by
    have next := fun nodes sums => group_same support rest nodes sums
      (fun vote mem => same vote (List.mem_cons_of_mem _ mem))
    obtain ⟨known, counted⟩ := same _ List.mem_cons_self
    dsimp only at known counted
    rw [Store.groupVotes, Store.groupVotes, ← known]
    cases skipped : a.equivocatingIndices.contains index with
    | true =>
      cases a.latestMessages[index]? <;> cases b.latestMessages[index]? <;> simp [next]
    | false =>
      rw [← counted skipped]
      cases found : a.latestMessages[index]? with
      | none => simp [next]
      | some message =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [support index message found ((counted skipped).symm.trans found)]
        cases b.getSupportedNode message <;> simp [next]

/-- The groups of a tally name roots of counted votes. -/
private theorem group_root
    {state : BeaconState preset fork} {node : ForkChoiceNode} {weight : Nat}
    (mem : (node, weight) ∈ (a.tallyVotes state).groups) :
    ∃ vote ∈ unslashedActiveBalances state, ∃ message, a.latestMessages[vote.1]? = some message ∧
      a.equivocatingIndices.contains vote.1 = false ∧ node.root = message.root := by
  simp only [Store.tallyVotes, List.mem_map, Prod.mk.injEq] at mem
  obtain ⟨other, inside, rfl, -⟩ := mem
  rw [(Store.groupVotes_eq (store := a) (votes := unslashedActiveBalances state) (nodes := [])
    (sums := ∅)).1] at inside
  simp only [List.reverse_nil, List.nil_append] at inside
  have memFilter := List.eraseDups_sublist.subset inside
  rw [List.mem_filter] at memFilter
  obtain ⟨vote, voteTake, supp⟩ := List.mem_filterMap.mp memFilter.1
  have voteMem := (List.takeWhile_prefix _).sublist.subset voteTake
  cases hmsg : a.latestMessages[vote.1]? with
  | none => simp [hmsg] at supp
  | some message =>
    cases heq : a.equivocatingIndices.contains vote.1 with
    | true =>
      simp only [hmsg, heq, ↓reduceIte, Option.bind_some, Option.bind_none] at supp
      cases supp
    | false =>
      simp only [hmsg, heq, Bool.false_eq_true, ↓reduceIte, Option.bind_some] at supp
      cases supported : a.getSupportedNode message with
      | error fault => simp [supported, Except.toOption] at supp
      | ok result =>
        simp only [supported, Except.toOption, Option.some.injEq] at supp
        subst result
        exact ⟨vote, voteMem, message, hmsg, heq, Store.getSupportedNode_root supported⟩

/-! ## The evidence for a boosted block under [EIP-7732]

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#fork-choice-changes
-/

/-- The two stores agree on the evidence that can change the boost or the parent's payload tie. -/
structure Store.BoostAgreement (config : Config) (gloas : .glamsterdam ≤ fork)
    (a b : Store preset fork) (child parent : BeaconBlock preset fork) : Prop where
  /-- For a parent a slot before the child, the stores mark its committee members alike.

  The vote premises cover only the active voters of the justified state, not these members. -/
  equivocators : parent.slot.toNat + 1 = child.slot.toNat →
    ∀ state, a.blockStates[child.parentRoot]? = some state →
    ∀ i < (getCommitteeCountPerSlot state (computeEpochAtSlot preset parent.slot)).toNat,
    ∀ committee, getBeaconCommittee state parent.slot i.toUInt64 = .ok committee →
    ∀ validator ∈ committee,
      a.equivocatingIndices.contains validator = b.equivocatingIndices.contains validator
  /-- After a weak parent a slot before the child, they agree on an early equivocation.

  The search covers every block of each store, not only the shared ones. -/
  earlyEquivocation : parent.slot.toNat + 1 = child.slot.toNat →
    a.isHeadWeak config child.parentRoot = .ok true →
    (a.NoEarlyEquivocation gloas child parent ↔ b.NoEarlyEquivocation gloas child parent)
  /-- On the empty node of a verified parent of the previous slot, the votes give one joint result.

  The parent must be on the finalized chain of the first store, from the finalized epoch. -/
  majorities : ∀ first, computeStartSlotAtEpoch preset a.finalizedCheckpoint.epoch = .ok first →
    first ≤ parent.slot →
    a.getCheckpointBlock child.parentRoot a.finalizedCheckpoint.epoch =
      .ok a.finalizedCheckpoint.root →
    ∀ current, a.getCurrentSlot config = .ok current →
    Uint64.addChecked parent.slot 1 = .ok current →
    a.isPayloadVerified gloas child.parentRoot = true → parentPayloadStatus child parent = .empty →
    ∀ ta da tb db,
      (a.payloadTimelinessVote gloas)[child.parentRoot]? = some ta →
      (a.payloadDataAvailabilityVote gloas)[child.parentRoot]? = some da →
      (b.payloadTimelinessVote gloas)[child.parentRoot]? = some tb →
      (b.payloadDataAvailabilityVote gloas)[child.parentRoot]? = some db →
      (ptcMajority (ptcThreshold preset) ta true && ptcMajority (ptcThreshold preset) da true) =
        (ptcMajority (ptcThreshold preset) tb true && ptcMajority (ptcThreshold preset) db true)

/-- The same votes and the same committee equivocators give the same weak-parent test. -/
private theorem weak_same {g : .glamsterdam ≤ fork} {child parent : BeaconBlock preset fork}
    {base : BeaconState preset fork} {x y : Bool}
    -- The parent is from the slot before the boosted block.
    (previous : parent.slot.toNat + 1 = child.slot.toNat)
    -- The stores agree on the evidence for this parent.
    (boostAgreement : Store.BoostAgreement config g a b child parent)
    -- The first store holds the parent.
    (one : a.blocks[child.parentRoot]? = some parent)
    -- The second holds the same parent.
    (two : b.blocks[child.parentRoot]? = some parent)
    -- Both stores read the same state after the parent.
    (states : ∀ s t, a.blockStates[child.parentRoot]? = some s →
      b.blockStates[child.parentRoot]? = some t → s = t)
    -- The first store reads the justified state.
    (baseA : a.checkpointState a.justifiedCheckpoint = .ok base)
    -- The second reads that state too.
    (baseB : b.checkpointState b.justifiedCheckpoint = .ok base)
    -- The two tallies give the same support to the pending parent.
    (votes : a.getAttestationScore { root := child.parentRoot } base =
      b.getAttestationScore { root := child.parentRoot } base)
    -- The first store tests the parent.
    (testA : a.isHeadWeak config child.parentRoot = .ok x)
    -- The second tests it too.
    (testB : b.isHeadWeak config child.parentRoot = .ok y) :
    -- They give the same answer.
    x = y := by
  obtain ⟨_, threshold, state, _, score, committees, ja, limit, sa, ha, va, ca, -, -, rfl⟩ :=
    Store.isHeadWeak_ok_iff.mp testA
  obtain ⟨_, _, _, _, _, _, jb, bound, sb, hb, vb, cb, -, -, rfl⟩ :=
    Store.isHeadWeak_ok_iff.mp testB
  obtain rfl := Option.some.inj ((Store.checkpointState_ok_iff.mp baseA).symm.trans ja)
  obtain rfl := Option.some.inj ((Store.checkpointState_ok_iff.mp baseB).symm.trans jb)
  obtain rfl := states _ _ sa sb
  obtain rfl := Option.some.inj (one.symm.trans ha)
  obtain rfl := Option.some.inj (two.symm.trans hb)
  obtain rfl := Except.ok.inj (limit.symm.trans bound)
  obtain rfl := Except.ok.inj (va.symm.trans (votes.trans vb))
  obtain rfl := Except.ok.inj (ca.symm.trans cb)
  -- Filtering the same committees keeps the same positions, including any repeated validator.
  have eq : (committees.flatMap Array.toList).filter a.equivocatingIndices.contains =
      (committees.flatMap Array.toList).filter b.equivocatingIndices.contains := by
    refine List.filter_congr fun validator mem => ?_
    obtain ⟨committee, member, inside⟩ := List.mem_flatMap.mp mem
    obtain ⟨i, range, found⟩ := mapM_ok_mem ca _ member
    exact boostAgreement.equivocators previous _ sa i (List.mem_range.mp range) committee found
      validator (by simpa using inside)
  simp only [equivocatorWeight, eq]
  rfl

/-- The common boosted block gets the boost in both stores or neither. -/
private theorem boost_same {g : .glamsterdam ≤ fork} {base : BeaconState preset fork} {x y : Bool}
    -- Parents precede their children.
    (lower : a.ParentsBelow)
    -- Both stores boost the same root.
    (boost : a.proposerBoostRoot = b.proposerBoostRoot)
    -- Both stores agree on blocks held in common.
    (agree : ∀ (root : Root) x y, a.blocks[root]? = some x → b.blocks[root]? = some y → x = y)
    -- Both stores agree on block states held in common.
    (states : ∀ (root : Root) x y,
      a.blockStates[root]? = some x → b.blockStates[root]? = some y → x = y)
    -- For a nonzero root the stores share the evidence for the boosted block and its parent.
    (boostAgreement : a.proposerBoostRoot ≠ Vector.replicate 32 0 →
      ∀ {child parent}, a.blocks[a.proposerBoostRoot]? = some child →
        a.blocks[child.parentRoot]? = some parent → Store.BoostAgreement config g a b child parent)
    -- The first store reads the justified state.
    (baseA : a.checkpointState a.justifiedCheckpoint = .ok base)
    -- The second reads the same state.
    (baseB : b.checkpointState b.justifiedCheckpoint = .ok base)
    -- Counted votes give the same score at every shared block, including the parent.
    (scores : ∀ {node : ForkChoiceNode} {block}, a.blocks[node.root]? = some block →
      b.blocks[node.root]? = some block →
      a.getAttestationScore node base = b.getAttestationScore node base)
    -- The first store decides whether to apply the boost.
    (readA : a.shouldApplyProposerBoost config g = .ok x)
    -- The second decides too.
    (readB : b.shouldApplyProposerBoost config g = .ok y) :
    -- The decisions agree.
    x = y := by
  by_cases zero : a.proposerBoostRoot = Vector.replicate 32 0
  · rw [Store.shouldApplyProposerBoost_of_zero g zero] at readA
    rw [Store.shouldApplyProposerBoost_of_zero g (boost ▸ zero)] at readB
    exact Except.ok.inj (readA.symm.trans readB)
  rw [Store.shouldApplyProposerBoost_eq_ok_iff g] at readA readB
  rw [← boost] at readB
  obtain ⟨-, child, parent, ca, pa, -, first⟩ := readA.resolve_left (fun h => zero h.1)
  obtain ⟨-, _, _, cb, pb, -, second⟩ := readB.resolve_left (fun h => zero h.1)
  obtain rfl := agree _ _ _ ca cb
  obtain rfl := agree _ _ _ pa pb
  -- The test skips the parent weight after a gap.
  by_cases gap : parent.slot.toNat + 1 < child.slot.toNat
  · exact (first.resolve_right (fun h => Nat.not_le_of_lt gap h.1)).2.trans
      (second.resolve_right (fun h => Nat.not_le_of_lt gap h.1)).2.symm
  have previous := Nat.le_antisymm
    (Nat.succ_le_of_lt (UInt64.lt_iff_toNat_lt.mp (lower _ _ _ ca pa))) (Nat.le_of_not_lt gap)
  have shared := boostAgreement zero ca pa
  have weak := fun {u v} => weak_same (x := u) (y := v) previous shared pa pb
    (states _) baseA baseB (scores (node := { root := child.parentRoot }) pa pb)
  rcases (first.resolve_left (fun h => gap h.1)).2 with ⟨wa, rfl⟩ | ⟨wa, -, xa⟩ <;>
    rcases (second.resolve_left (fun h => gap h.1)).2 with ⟨wb, rfl⟩ | ⟨wb, -, yb⟩
  · rfl
  · cases weak wa wb
  · cases weak wa wb
  -- With a weak parent only an early equivocation matters.
  · exact Bool.eq_iff_iff.mpr (xa.trans ((shared.earlyEquivocation previous wa).trans yb.symm))

/-- From Gloas, a weight that the payload decision does not replace has a successful boost check. -/
private theorem boost_of_weight {node : ForkChoiceNode} {w : Gwei}
    -- The fork is Gloas or later.
    (g : .glamsterdam ≤ fork)
    -- The payload decision does not replace the weight of the node.
    (ordinary : store.isPreviousSlotPayloadDecision config node ≠ .ok true)
    -- The store computes the weight of the node.
    (read : store.getWeight config store.justifiedTally node = .ok w) :
    -- The store also decides the boost without error.
    ∃ apply, store.shouldApplyProposerBoost config g = .ok apply := by
  simp only [Store.getWeight, g, ↓reduceIte, ↓reduceDIte, bind_ok_iff] at read
  obtain ⟨decision, prev, read⟩ := read
  cases decision
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok_iff] at read
    obtain ⟨_, -, _, -, apply, checked, -⟩ := read
    exact ⟨apply, checked⟩
  · exact absurd prev ordinary

/-- A shared tally gives the same score wherever both stores agree on the ancestry of its votes. -/
private theorem score_same {tally : VoteTally} {node : ForkChoiceNode}
    -- Both stores agree on ancestry for every voted node in the tally.
    (votes : ∀ group ∈ tally.groups, a.isAncestor group.1 node = b.isAncestor group.1 node) :
    -- Both stores give the node the same score.
    a.scoreFromTally tally node = b.scoreFromTally tally node := by
  unfold Store.scoreFromTally
  rw [Base.foldlM_congr_mem (g := fun total group => do
    if ← b.isAncestor group.1 node then return total + group.2
    return total)]
  · rintro ⟨supported, weight⟩ mem total
    simp only [votes _ mem]

/-- Two stores agreeing on the votes and the boost assign equal node weights. -/
private theorem weight_same {base : BeaconState preset fork} {node : ForkChoiceNode}
    -- From Gloas the two stores apply the boost alike.
    (consent : ∀ g, a.shouldApplyProposerBoost config g = b.shouldApplyProposerBoost config g)
    -- Both stores agree on whether the payload decision replaces the weight.
    (decision : a.isPreviousSlotPayloadDecision config node =
      b.isPreviousSlotPayloadDecision config node)
    -- The votes give the same score.
    (votes : a.getAttestationScore node base = b.getAttestationScore node base)
    -- Both stores boost the same block root.
    (boost : a.proposerBoostRoot = b.proposerBoostRoot)
    -- When boosted, both stores agree on ancestry of the boosted block.
    (boosted : a.proposerBoostRoot ≠ Vector.replicate 32 0 →
      a.isAncestor { root := a.proposerBoostRoot } node =
        b.isAncestor { root := a.proposerBoostRoot } node)
    -- Both stores compute the same proposer boost score.
    (score : a.getProposerScore config = b.getProposerScore config) :
    -- Both stores assign the same weight to the node.
    a.getWeight config (.ok (a.tallyVotes base)) node =
      b.getWeight config (.ok (b.tallyVotes base)) node := by
  unfold Store.getAttestationScore at votes
  by_cases none : a.proposerBoostRoot = Vector.replicate 32 0
  · by_cases g : .glamsterdam ≤ fork
    · simp [Store.getWeight, g, decision, votes, bind, Except.bind, pure, Except.pure,
        Store.shouldApplyProposerBoost_of_zero g none,
        Store.shouldApplyProposerBoost_of_zero g (boost ▸ none)]
    · simp [Store.getWeight, bind, Except.bind, pure, Except.pure, g, votes, ← boost, none]
  · simp only [Store.getWeight, bind, Except.bind, pure, Except.pure, decision, votes, ← boost,
      consent, boosted none, score]

end


section

open EthLib EthLib.Base EthLib.Consensus EthLib.Consensus.Models.Network

variable {preset : Preset} {config : Config} {fork : Fork} {a b : Store preset fork}
  {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- A child of a block at or after an epoch start sits after it and reads its checkpoint block. -/
private theorem read_child {store : Store preset fork}
    -- The store is reachable from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block is at or before the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store does not hold the parent of the anchor block.
    (absent : store.blocks[anchorBlock.parentRoot]? = none) {epoch : Epoch} {start : Slot}
    -- `start` is the first slot of `epoch`.
    (startOk : computeStartSlotAtEpoch preset epoch = .ok start) {next final : Root}
    {block parent : BeaconBlock preset fork}
    -- The store holds the child block.
    (held : store.blocks[next]? = some block)
    -- The store holds its parent block.
    (parentHeld : store.blocks[block.parentRoot]? = some parent)
    -- The parent sits at or after `start`.
    (above : start ≤ parent.slot)
    -- The parent reads `final` as its checkpoint block for `epoch`.
    (read : store.getCheckpointBlock block.parentRoot epoch = .ok final) :
    -- The child sits strictly after `start` and reads the same checkpoint block.
    start < block.slot ∧ store.getCheckpointBlock next epoch = .ok final := by
  have lower := reachable.parentsBelow anchorSlot absent _ _ _ held parentHeld
  exact ⟨UInt64.lt_of_le_of_lt above lower,
    Store.getCheckpointBlock_of_isAncestor (node := { root := next }) parentHeld
      (Store.isAncestor_pending_parent_of_slot_lt held parentHeld lower) startOk above read⟩

/-- Mutual delivery gives the same vote rank, including absence, even for a dishonest voter. -/
private theorem vote_rank_eq {i : ValidatorIndex}
    -- Each vote at the first node has a counterpart of at least its rank at the second.
    (toB : ∀ message, a.latestMessages[i]? = some message →
      ∃ other : LatestMessage fork, b.latestMessages[i]? = some other ∧ message.rank ≤ other.rank)
    -- The same holds in the other direction.
    (toA : ∀ message, b.latestMessages[i]? = some message →
      ∃ other : LatestMessage fork, a.latestMessages[i]? = some other ∧ message.rank ≤ other.rank) :
    -- The two votes have equal rank, or both are absent.
    a.latestMessages[i]?.map LatestMessage.rank = b.latestMessages[i]?.map LatestMessage.rank := by
  cases left : a.latestMessages[i]? with
  | none =>
    cases right : b.latestMessages[i]? with
    | none => rfl
    | some message =>
      obtain ⟨_, held, -⟩ := toA message right
      rw [left] at held
      cases held
  | some message =>
    obtain ⟨second, right, le⟩ := toB message left
    obtain ⟨first, held, ge⟩ := toA _ right
    rw [left, Option.some.injEq] at held
    subst held
    rw [right, Option.map_some, Option.map_some, UInt64.le_antisymm le ge]

end

section

open EthLib EthLib.Base EthLib.Consensus

variable {preset : Preset} {config : Config} {fork : Fork} {a b : Store preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}

/-- The tree of a reader: the shared blocks on the finalized chain, from its epoch start on. -/
private def Tree (fork : Fork) (a b : Store preset fork) (first : Slot) (root : Root) : Prop :=
  ∃ block, a.blocks[root]? = some block ∧ b.blocks[root]? = some block ∧ first ≤ block.slot ∧
    a.getCheckpointBlock root a.finalizedCheckpoint.epoch = .ok a.finalizedCheckpoint.root ∧
    b.getCheckpointBlock root a.finalizedCheckpoint.epoch = .ok a.finalizedCheckpoint.root

/-- Two stores with one clock, checkpoints and reads at a root judge it alike as a leaf. -/
private theorem viable_same {root : Root}
    -- Both stores read the same voting source epoch for `root`.
    (source : (a.getVotingSource config root).map (·.epoch) =
      (b.getVotingSource config root).map (·.epoch))
    -- Both stores read the same current store epoch.
    (clock : a.getCurrentStoreEpoch config = b.getCurrentStoreEpoch config)
    -- Both stores hold the same justified checkpoint.
    (justified : a.justifiedCheckpoint = b.justifiedCheckpoint)
    -- Both stores hold the same finalized checkpoint.
    (finalized : a.finalizedCheckpoint = b.finalizedCheckpoint)
    -- Both stores read the same finalized checkpoint block from `root`.
    (read : a.getCheckpointBlock root a.finalizedCheckpoint.epoch =
      b.getCheckpointBlock root a.finalizedCheckpoint.epoch) :
    -- Both stores give the same leaf viability result for `root`.
    a.isViableLeaf config { root := root } =
      b.isViableLeaf config { root := root } := by
  simp only [Store.isViableLeaf, ← clock, ← justified, ← finalized, read]
  cases a.getCurrentStoreEpoch config with
  | error fault => rfl
  | ok now =>
    simp only [bind, Except.bind]
    cases one : a.getVotingSource config root with
    | error fault =>
      cases two : b.getVotingSource config root with
      | error other =>
        simp only [one, two, Except.map, Except.error.injEq] at source
        simp only [source]
      | ok other => simp [one, two, Except.map] at source
    | ok first =>
      cases two : b.getVotingSource config root with
      | error other => simp [one, two, Except.map] at source
      | ok other =>
        simp only [one, two, Except.map, Except.ok.injEq] at source
        simp only [source]

/-- Two successful decisions to extend a payload agree even when the stores hold different votes. -/
private theorem extend_same {g : .glamsterdam ≤ fork} {root : Root}
    {first : Slot} {x y : Bool}
    -- The first store is reachable from the anchor.
    (left : Store.Reachable config anchorState anchorBlock a)
    -- The second store is reachable from that anchor.
    (right : Store.Reachable config anchorState anchorBlock b)
    -- They agree on every shared block.
    (agree : ∀ (root : Root) u v, a.blocks[root]? = some u → b.blocks[root]? = some v → u = v)
    -- Both read the same slot.
    (clock : a.getCurrentSlot config = b.getCurrentSlot config)
    -- Both boost the same root.
    (boost : a.proposerBoostRoot = b.proposerBoostRoot)
    -- For a nonzero root they share the evidence for the boosted block.
    (boostAgreement : a.proposerBoostRoot ≠ Vector.replicate 32 0 →
      ∀ {child parent}, a.blocks[a.proposerBoostRoot]? = some child →
        a.blocks[child.parentRoot]? = some parent → Store.BoostAgreement config g a b child parent)
    -- The shared tree starts at the first slot of the finalized epoch.
    (start : computeStartSlotAtEpoch preset a.finalizedCheckpoint.epoch = .ok first)
    -- The block belongs to that tree.
    (inside : Tree fork a b first root)
    -- They agree on local verification.
    (verified : a.isPayloadVerified g root = b.isPayloadVerified g root)
    -- The first store decides whether to extend the payload.
    (readA : a.shouldExtendPayload config g root = .ok x)
    -- The second decides too.
    (readB : b.shouldExtendPayload config g root = .ok y) :
    -- The decisions agree.
    x = y := by
  by_cases zero : a.proposerBoostRoot = Vector.replicate 32 0
  · exact (Store.shouldExtendPayload_eq_isPayloadVerified_of_no_boost zero readA).trans
      (verified.trans (Store.shouldExtendPayload_eq_isPayloadVerified_of_no_boost
        (boost ▸ zero) readB).symm)
  obtain ⟨block, one, two, above, read, -⟩ := inside
  -- A successful read checked the slot without overflow.
  have slots := readA
  simp only [Store.shouldExtendPayload, bind_ok_iff, Store.block_ok_iff, one,
    Option.some.injEq, mapError_ok_iff] at slots
  obtain ⟨_, rfl, next, nextOk, current, currentOk, checked⟩ := slots
  split at checked
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at checked
  rename_i previous
  obtain rfl := of_not_not previous
  have currentB := clock.symm.trans currentOk
  cases localCheck : a.isPayloadVerified g root with
  | false =>
    rw [Store.shouldExtendPayload_of_not_verified one nextOk currentOk localCheck] at readA
    rw [Store.shouldExtendPayload_of_not_verified two nextOk currentB
      (verified.symm.trans localCheck)] at readB
    exact Except.ok.inj (readA.symm.trans readB)
  | true =>
    have knownA : a.blocks.contains root := by
      rw [Std.TreeMap.contains_eq_isSome_getElem?, one]; rfl
    have knownB : b.blocks.contains root := by
      rw [Std.TreeMap.contains_eq_isSome_getElem?, two]; rfl
    obtain ⟨ta, timeA⟩ := Option.isSome_iff_exists.mp (left.payloadTimelinessVote_isSome knownA g)
    obtain ⟨da, dataA⟩ :=
      Option.isSome_iff_exists.mp (left.payloadDataAvailabilityVote_isSome knownA g)
    obtain ⟨tb, timeB⟩ := Option.isSome_iff_exists.mp (right.payloadTimelinessVote_isSome knownB g)
    obtain ⟨db, dataB⟩ :=
      Option.isSome_iff_exists.mp (right.payloadDataAvailabilityVote_isSome knownB g)
    have localB := verified.symm.trans localCheck
    rw [Store.shouldExtendPayload_of_votes one nextOk currentOk localCheck
      (Store.payloadTimeliness_of_verified timeA localCheck)
      (Store.payloadDataAvailability_of_verified dataA localCheck)] at readA
    rw [Store.shouldExtendPayload_of_votes two nextOk currentB localB
      (Store.payloadTimeliness_of_verified timeB localB)
      (Store.payloadDataAvailability_of_verified dataB localB)] at readB
    obtain ⟨child, -, ca, -⟩ := left.proposerBoostRoot_held.resolve_left zero
    obtain ⟨_, -, cb, -⟩ := right.proposerBoostRoot_held.resolve_left (boost ▸ zero)
    rw [← boost] at cb
    obtain rfl := agree _ _ _ ca cb
    refine Except.ok.inj (readA.symm.trans (Eq.trans ?_ readB))
    simp only [Store.block_ok_iff.mpr ca, Store.block_ok_iff.mpr cb, ← boost, zero, or_false,
      bind, Except.bind, pure, Except.pure]
    -- A boost elsewhere or a child on the full parent settles the tie without the votes.
    by_cases here : child.parentRoot = root
    · subst root
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, Store.isParentNodeFull,
        Store.getParentPayloadStatus, Store.block_ok_iff.mpr one, Store.block_ok_iff.mpr two,
        bind, Except.bind, pure, Except.pure]
      cases status : Store.parentPayloadStatus child block with
      | pending => exact absurd status (Store.parentPayloadStatus_ne_pending g)
      | full => simp
      | empty =>
        rw [(boostAgreement zero ca one).majorities _ start above read _ currentOk nextOk localCheck
          status ta da tb db timeA dataA timeB dataB]
    · simp [here]

/-- Two stores that agree on successful payload extensions break ties alike. -/
private theorem tie_same {node : ForkChoiceNode} {x y : UInt8}
    -- Both stores decide alike when the payload of this block is at stake.
    (extend : ∀ g {u v}, a.shouldExtendPayload config g node.root = .ok u →
      b.shouldExtendPayload config g node.root = .ok v → u = v)
    -- Both stores agree on whether the node is a payload decision.
    (decision : a.isPreviousSlotPayloadDecision config node =
      b.isPreviousSlotPayloadDecision config node)
    -- The first store gives the node the tiebreaker `x`.
    (tieA : a.tiebreaker config node = .ok x)
    -- The second store gives it the tiebreaker `y`.
    (tieB : b.tiebreaker config node = .ok y) :
    -- Both tiebreakers agree.
    x = y := by
  by_cases g : .glamsterdam ≤ fork
  · simp only [Store.tiebreaker, g, ↓reduceDIte, Store.getPayloadStatusTiebreaker, ← decision,
      bind, Except.bind] at tieA tieB
    cases prev : a.isPreviousSlotPayloadDecision config node with
    | error fault => simp [prev] at tieA
    | ok previous =>
      simp only [prev] at tieA tieB
      cases previous
      · simp_all [pure, Except.pure]
      by_cases empty : node.payloadStatus = .empty
      · simp_all [pure, Except.pure]
      simp only [empty, ↓reduceIte] at tieA tieB
      cases extendA : a.shouldExtendPayload config g node.root with
      | error fault => simp [extendA] at tieA
      | ok u =>
        cases extendB : b.shouldExtendPayload config g node.root with
        | error fault => simp [extendB] at tieB
        | ok v =>
          obtain rfl := extend g extendA extendB
          simp only [extendA, extendB] at tieA tieB
          cases u <;> simp_all [pure, Except.pure]
  · simp_all [Store.tiebreaker, pure, Except.pure]

/-- A successful weight needs the justified state, except for a previous-slot payload decision. -/
private theorem state_of_weight {store : Store preset fork} {node : ForkChoiceNode} {w : Gwei}
    -- From Gloas the node is not the empty or full node of a block from the previous slot.
    (ordinary : .glamsterdam ≤ fork →
      store.isPreviousSlotPayloadDecision config node ≠ .ok true)
    -- The store weighs the node.
    (read : store.getWeight config store.justifiedTally node = .ok w) :
    -- The store holds the justified checkpoint state.
    ∃ state, store.checkpointState store.justifiedCheckpoint = .ok state := by
  cases held : store.checkpointState store.justifiedCheckpoint with
  | ok state => exact ⟨state, rfl⟩
  | error fault =>
    have missing : store.justifiedTally = .error fault := by
      simp [Store.justifiedTally, held, bind, Except.bind]
    by_cases g : .glamsterdam ≤ fork
    · cases prev : store.isPreviousSlotPayloadDecision config node with
      | error e => simp [Store.getWeight, g, prev, bind, Except.bind] at read
      | ok decision =>
        cases decision
        · simp [Store.getWeight, g, prev, missing, bind, Except.bind] at read
        · exact absurd prev (ordinary g)
    · simp [Store.getWeight, g, missing, bind, Except.bind, pure, Except.pure] at read

/-! ## Store agreement before and from Gloas -/

variable
    -- The store theorems cover both sides of the Gloas fork.
    (before : fork < .glamsterdam) (gloas : .glamsterdam ≤ fork)
    -- The first store is reachable from the anchor.
    (left : Store.Reachable config anchorState anchorBlock a)
    -- The second store is reachable from the anchor.
    (right : Store.Reachable config anchorState anchorBlock b)
    -- The anchor block is at or before the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The first store does not hold the parent of the anchor block.
    (absentA : a.blocks[anchorBlock.parentRoot]? = none)
    -- The second store does not hold the parent of the anchor block.
    (absentB : b.blocks[anchorBlock.parentRoot]? = none)
    -- Both stores agree on every block root they both hold.
    (agree : ∀ (root : Root) (x y : BeaconBlock preset fork), a.blocks[root]? = some x →
      b.blocks[root]? = some y → x = y)
    -- Both stores agree on every block state they both hold.
    (states : ∀ (root : Root) (x y : BeaconState preset fork),
      a.blockStates[root]? = some x → b.blockStates[root]? = some y → x = y)
    -- Every block in the first store above the finalized checkpoint is held by the second.
    (toB : ∀ {root : Root} {block : BeaconBlock preset fork}, a.blocks[root]? = some block →
      a.getCheckpointBlock root b.finalizedCheckpoint.epoch =
        .ok b.finalizedCheckpoint.root → b.blocks[root]? = some block ∧
      b.getCheckpointBlock root b.finalizedCheckpoint.epoch = .ok b.finalizedCheckpoint.root)
    -- Every block in the second store above the finalized checkpoint is held by the first.
    (toA : ∀ {root : Root} {block : BeaconBlock preset fork}, b.blocks[root]? = some block →
      b.getCheckpointBlock root a.finalizedCheckpoint.epoch =
        .ok a.finalizedCheckpoint.root → a.blocks[root]? = some block ∧
      a.getCheckpointBlock root a.finalizedCheckpoint.epoch = .ok a.finalizedCheckpoint.root)
    -- Both stores read the same current slot.
    (clock : a.getCurrentSlot config = b.getCurrentSlot config)
    -- Both stores hold the same justified checkpoint.
    (justified : a.justifiedCheckpoint = b.justifiedCheckpoint)
    -- Both stores hold the same finalized checkpoint.
    (finalized : a.finalizedCheckpoint = b.finalizedCheckpoint)
    -- Both stores boost the same block root.
    (boost : a.proposerBoostRoot = b.proposerBoostRoot)
    -- An assumption: the justified block lies on the finalized chain.
    (chain : a.getCheckpointBlock a.justifiedCheckpoint.root a.finalizedCheckpoint.epoch =
      .ok a.finalizedCheckpoint.root)
    -- An assumption: the justified block starts no earlier than the finalized epoch.
    (room : ∀ block first, a.blocks[a.justifiedCheckpoint.root]? = some block →
      computeStartSlotAtEpoch preset a.finalizedCheckpoint.epoch = .ok first → first ≤ block.slot)
    -- Both stores count the same vote for every voter of the justified checkpoint state.
    (same : ∀ base, a.checkpointState a.justifiedCheckpoint = .ok base →
      ∀ voter ∈ unslashedActiveBalances base, Store.SameVote a b voter.1)
    -- Both stores agree on the justified checkpoint state when both hold it.
    (bases : ∀ x y, a.checkpointState a.justifiedCheckpoint = .ok x →
      b.checkpointState a.justifiedCheckpoint = .ok y → x = y)

include left right anchorSlot absentA absentB states toB toA clock justified finalized
  chain room

/-- Delivery above finality gives a shared tree containing the justified root. -/
private theorem shared_tree
    -- From Gloas the stores agree on local payload verification above finality.
    (verified : ∀ (g : .glamsterdam ≤ fork) {root : Root} {block : BeaconBlock preset fork}
      {first : Slot}, a.blocks[root]? = some block → b.blocks[root]? = some block →
      computeStartSlotAtEpoch preset a.finalizedCheckpoint.epoch = .ok first →
      first ≤ block.slot →
      a.getCheckpointBlock root a.finalizedCheckpoint.epoch = .ok a.finalizedCheckpoint.root →
      a.isPayloadVerified g root = b.isPayloadVerified g root) :
    -- Use the first slot of the finalized epoch as the lower bound on the tree.
    ∃ first, computeStartSlotAtEpoch preset a.finalizedCheckpoint.epoch = .ok first ∧
      -- The stores agree on its children and on which leaves survive the filter.
      Shared config fork (Tree fork a b first) a b ∧
      -- The walk starts in the tree.
      Tree fork a b first a.justifiedCheckpoint.root := by
  have epochs : a.getCurrentStoreEpoch config = b.getCurrentStoreEpoch config := by
    simp only [Store.getCurrentStoreEpoch, clock]
  obtain ⟨first, base, startOk, walk, -⟩ :=
    Store.getCheckpointBlock_walk_root chain
  have shared : Shared config fork (Tree fork a b first) a b := by
    have upA : ∀ root, Tree fork a b first root →
        ∀ (next : Root) (block : BeaconBlock preset fork),
          block.parentRoot = root → a.blocks[next]? = some block →
        b.blocks[next]? = some block ∧ Tree fork a b first next := by
      rintro root ⟨parent, heldLeft, -, above, readLeft, -⟩ next block rfl held
      obtain ⟨past, read⟩ := read_child left anchorSlot absentA startOk held heldLeft above readLeft
      have moved := toB held (finalized ▸ read)
      exact ⟨moved.1, block, held, moved.1, UInt64.le_of_lt past, read, by
        rw [finalized]; exact moved.2⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro root ⟨block, one, two, -⟩
      exact ⟨block, one, two⟩
    · intro root inside next block parent
      refine ⟨fun held => (upA root inside next block parent held).1, fun held => ?_⟩
      obtain ⟨_, -, heldRight, above, -, readRight⟩ := inside
      subst parent
      obtain ⟨-, read⟩ :=
        read_child right anchorSlot absentB startOk held heldRight above readRight
      exact (toA held read).1
    · exact fun root inside next block parent held => (upA root inside next block parent held).2
    · intro node inside _
      obtain ⟨block, one, two, -, readLeft, readRight⟩ := inside
      obtain ⟨x, stateLeft, -⟩ := left.blockStatesFromParents one
      obtain ⟨y, stateRight, -⟩ := right.blockStatesFromParents two
      obtain rfl := states node.root x y stateLeft stateRight
      exact viable_same (source_epoch left right one two stateLeft stateRight epochs) epochs
        justified finalized (readLeft.trans readRight.symm)
    · rintro g root ⟨block, one, two, above, read, -⟩
      exact verified g one two startOk above read
  obtain ⟨justifiedBlock, justifiedHeld, -⟩ := Store.getAncestor_ok_cases walk
  have inside : Tree fork a b first a.justifiedCheckpoint.root := by
    have moved := toB justifiedHeld (finalized ▸ chain)
    exact ⟨justifiedBlock, justifiedHeld, moved.1, room _ _ justifiedHeld startOk, chain, by
      rw [finalized]; exact moved.2⟩
  exact ⟨first, startOk, shared, inside⟩

include agree boost same bases

/-- Compare the successful reads of the two stores along their common walk. -/
private theorem shared_head
    -- From Gloas a nonzero boost needs evidence about the boosted block and its parent.
    (boostAgreement : ∀ g, a.proposerBoostRoot ≠ Vector.replicate 32 0 →
      ∀ {child parent}, a.blocks[a.proposerBoostRoot]? = some child →
        a.blocks[child.parentRoot]? = some parent → Store.BoostAgreement config g a b child parent)
    -- From Gloas the stores agree on local payload verification above finality.
    (verified : ∀ (g : .glamsterdam ≤ fork) {root : Root} {block : BeaconBlock preset fork}
      {first : Slot}, a.blocks[root]? = some block → b.blocks[root]? = some block →
      computeStartSlotAtEpoch preset a.finalizedCheckpoint.epoch = .ok first →
      first ≤ block.slot →
      a.getCheckpointBlock root a.finalizedCheckpoint.epoch = .ok a.finalizedCheckpoint.root →
      a.isPayloadVerified g root = b.isPayloadVerified g root)
    {headA headB : ForkChoiceNode}
    -- The first store chooses `headA`.
    (chosenA : a.getHead config = .ok headA)
    -- The second store chooses `headB`.
    (chosenB : b.getHead config = .ok headB) :
    -- Both stores choose the same head.
    headA = headB := by
  obtain ⟨first, startOk, shared, inside⟩ := shared_tree left right anchorSlot absentA absentB
    states toB toA clock justified finalized chain room verified
  have trees : a.getFilteredNodeTree config = b.getFilteredNodeTree config := by
    rw [Store.getFilteredNodeTree, Store.getFilteredNodeTree, ← justified]
    exact filter_eq shared _ inside
  rw [Store.getHead, bind_ok_iff] at chosenA chosenB
  obtain ⟨nodes, treeA, walkA⟩ := chosenA
  rw [← trees, treeA] at chosenB
  obtain ⟨_, eq, walkB⟩ := chosenB
  cases eq
  rw [← justified] at walkB
  -- From Gloas, an empty filtered tree gives the empty node of the common justified root.
  split at walkA <;> rename_i fallback
  · simp only [fallback] at walkB
    exact Except.ok.inj (walkA.symm.trans walkB)
  simp only [fallback, ↓reduceIte] at walkB
  refine walk_eq shared nodes ?_ _ inside walkA walkB
  intro child mem kept
  obtain ⟨block, one, two⟩ := shared.held _ kept
  rintro ⟨x, wx, tx⟩ ⟨y, wy, ty⟩ hx hy
  obtain ⟨ex, weightA, tieA⟩ := Store.weighNode_ok_iff.mp hx
  obtain ⟨ey, weightB, tieB⟩ := Store.weighNode_ok_iff.mp hy
  dsimp only at ex ey weightA weightB tieA tieB
  subst x y
  have decision : a.isPreviousSlotPayloadDecision config child =
      b.isPreviousSlotPayloadDecision config child := by
    simp only [Store.isPreviousSlotPayloadDecision, Store.block_ok_iff.mpr one,
      Store.block_ok_iff.mpr two, clock]
  obtain rfl : tx = ty := tie_same (fun g => extend_same left right agree clock boost
    (boostAgreement g) startOk kept (shared.verified g _ kept)) decision tieA tieB
  suffices wx = wy by rw [this]
  -- Payload decisions weigh zero even when the justified checkpoint state is missing.
  by_cases special : .glamsterdam ≤ fork ∧
      a.isPreviousSlotPayloadDecision config child = .ok true
  · rw [Store.getWeight_of_payloadDecision special.1 special.2] at weightA
    rw [Store.getWeight_of_payloadDecision special.1 (decision.symm.trans special.2)] at weightB
    exact Except.ok.inj (weightA.symm.trans weightB)
  obtain ⟨baseA, baseAOk⟩ := state_of_weight (fun g h => special ⟨g, h⟩) weightA
  obtain ⟨baseB, baseBOk⟩ :=
    state_of_weight (fun g h => special ⟨g, decision.trans h⟩) weightB
  obtain rfl := bases _ _ baseAOk (justified ▸ baseBOk)
  -- Both stores hold the same voted block, so each shared vote supports the same node.
  have support : ∀ (i : ValidatorIndex) message, a.latestMessages[i]? = some message →
      b.latestMessages[i]? = some message →
      a.getSupportedNode message = b.getSupportedNode message := by
    intro i message ma mb
    obtain ⟨x, ha⟩ := left.votes_held ma
    obtain ⟨y, hb⟩ := right.votes_held mb
    obtain rfl := agree _ _ _ ha hb
    simp only [Store.getSupportedNode, Store.block_ok_iff.mpr ha, Store.block_ok_iff.mpr hb]
  have groups := group_same support _ [] ∅ (same baseA baseAOk)
  have tally : a.tallyVotes baseA = b.tallyVotes baseA := by
    simp only [Store.tallyVotes, groups]
  -- The weak-parent test and the child weight use the same tally at different nodes.
  have scores : ∀ {node : ForkChoiceNode} {block}, a.blocks[node.root]? = some block →
      b.blocks[node.root]? = some block →
      a.getAttestationScore node baseA = b.getAttestationScore node baseA := by
    intro target block first second
    unfold Store.getAttestationScore
    rw [← tally]
    refine score_same ?_
    rintro ⟨node, weight⟩ member
    obtain ⟨vote, member, message, held, counted, root⟩ := group_root member
    obtain ⟨x, voted⟩ := left.votes_held held
    obtain ⟨y, votedB⟩ := right.votes_held
      (((same baseA baseAOk vote member).2 counted).symm.trans held)
    rw [← root] at voted votedB
    exact ancestor_same left right anchorSlot absentA agree voted votedB first second
  have consent : ∀ g,
      a.shouldApplyProposerBoost config g = b.shouldApplyProposerBoost config g := by
    intro g
    obtain ⟨_, ra⟩ := boost_of_weight g (fun h => special ⟨g, h⟩) weightA
    obtain ⟨_, rb⟩ :=
      boost_of_weight g (fun h => special ⟨g, decision.trans h⟩) weightB
    obtain rfl := boost_same (left.parentsBelow anchorSlot absentA) boost agree states
      (boostAgreement g) baseAOk baseBOk scores ra rb
    exact ra.trans rb.symm
  simp only [Store.justifiedTally, baseAOk, baseBOk, bind, Except.bind, pure, Except.pure]
    at weightA weightB
  refine Except.ok.inj (weightA.symm.trans (Eq.trans ?_ weightB))
  refine weight_same consent decision (scores one two) boost ?_ ?_
  · intro boosted
    obtain ⟨x, -, heldBoost, -⟩ := left.proposerBoostRoot_held.resolve_left boosted
    obtain ⟨y, -, heldBoostB, -⟩ := right.proposerBoostRoot_held.resolve_left (boost ▸ boosted)
    exact ancestor_same left right anchorSlot absentA agree heldBoost
      (boost ▸ heldBoostB) one two
  · simp only [Store.getProposerScore, baseAOk, baseBOk]

include before in
/-- Two reachable stores sharing blocks above finality, checkpoints and votes choose one head. -/
theorem Store.getHead_eq_of_shared_finalized
    {headA headB : ForkChoiceNode}
    -- The first store chooses `headA`.
    (chosenA : a.getHead config = .ok headA)
    -- The second store chooses `headB`.
    (chosenB : b.getHead config = .ok headB) :
    -- Both stores choose the same head.
    headA = headB := by
  have early : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  exact shared_head left right anchorSlot absentA absentB agree states toB toA clock justified
    finalized boost chain room same bases (fun g => absurd g early)
    (fun g => absurd g early) chosenA chosenB

/-- Two reachable Gloas stores agree on the head root and status even with a common boost. -/
theorem Store.getHead_eq_of_shared_finalized_of_gloas_boost
    -- An assumption: for a nonzero root, the stores agree on what decides the boost and the tie.
    (boostAgreement : a.proposerBoostRoot ≠ Vector.replicate 32 0 →
      ∀ {child parent}, a.blocks[a.proposerBoostRoot]? = some child →
        a.blocks[child.parentRoot]? = some parent →
        Store.BoostAgreement config gloas a b child parent)
    -- An assumption: the stores agree on which payloads they have verified.
    --
    -- It covers shared blocks on the finalized chain from the start of the finalized epoch.
    (verified : ∀ {root : Root} {block : BeaconBlock preset fork} {first : Slot},
      a.blocks[root]? = some block → b.blocks[root]? = some block →
      computeStartSlotAtEpoch preset a.finalizedCheckpoint.epoch = .ok first →
      first ≤ block.slot →
      a.getCheckpointBlock root a.finalizedCheckpoint.epoch = .ok a.finalizedCheckpoint.root →
      a.isPayloadVerified gloas root = b.isPayloadVerified gloas root)
    {headA headB : ForkChoiceNode}
    -- The first store chooses `headA`.
    (chosenA : a.getHead config = .ok headA)
    -- The second store chooses `headB`.
    (chosenB : b.getHead config = .ok headB) :
    -- Both stores choose the same head.
    headA = headB := by
  exact shared_head left right anchorSlot absentA absentB agree states toB toA clock justified
    finalized boost chain room same bases (fun _ => boostAgreement)
    (fun _ _ _ _ one two start above read => verified one two start above read) chosenA chosenB

/-- From Gloas, two unboosted stores that agree on payload verification choose the same head node.

With no boosted block, the payload committee votes do not change the head.
-/
theorem Store.getHead_eq_of_shared_finalized_of_gloas
    -- The common proposer boost root is zero.
    (zero : a.proposerBoostRoot = Vector.replicate 32 0)
    -- An assumption: the stores agree on which payloads they have verified.
    --
    -- It covers shared blocks on the finalized chain from the start of the finalized epoch.
    (verified : ∀ {root : Root} {block : BeaconBlock preset fork} {first : Slot},
      a.blocks[root]? = some block → b.blocks[root]? = some block →
      computeStartSlotAtEpoch preset a.finalizedCheckpoint.epoch = .ok first →
      first ≤ block.slot →
      a.getCheckpointBlock root a.finalizedCheckpoint.epoch = .ok a.finalizedCheckpoint.root →
      a.isPayloadVerified gloas root = b.isPayloadVerified gloas root)
    {headA headB : ForkChoiceNode}
    -- The first store chooses `headA`.
    (chosenA : a.getHead config = .ok headA)
    -- The second store chooses `headB`.
    (chosenB : b.getHead config = .ok headB) :
    -- Both stores choose the same head.
    headA = headB := by
  exact Store.getHead_eq_of_shared_finalized_of_gloas_boost gloas left right anchorSlot absentA
    absentB agree states toB toA clock justified finalized boost chain room same bases
    (fun nonzero => absurd zero nonzero) verified chosenA chosenB

end

section

open EthLib EthLib.Base EthLib.Consensus EthLib.Consensus.Models.Network

variable {preset : Preset} {config : Config} {fork : Fork}
  {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- A block that a quiet node holds above the finalized checkpoint is at the other node. -/
private theorem delivered {GST Δ last : ℕ}
    -- After GST the network delivers every message within Δ.
    (sync : e.PartiallySynchronous GST Δ)
    -- Delayed valid blocks are admitted up to `last`.
    (admitted : BlocksAdmitted e GST Δ last) {anchor : Store preset fork}
    -- The anchor store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest node starts from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor state satisfies the transition invariant.
    (sound : Invariant anchorState)
    -- The anchor block is at or before the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor block state root is nonzero.
    (nonzero : anchorBlock.stateRoot ≠ Vector.replicate 32 0)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- Historical roots span at least two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    {v u : ValidatorIndex}
    -- The sender is honest.
    (hv : v ∈ J)
    -- The receiver is honest.
    (hu : u ∈ J) {m n k : ℕ}
    -- The sender added no blocks between `m` and `n`.
    (quiet : ((e.world n).state v).blocks = ((e.world m).state v).blocks)
    -- Event `k` is at least one delay after event `m` and GST.
    (late : max (e.world m).time GST + Δ ≤ (e.world k).time)
    -- Event `k` falls at or before `last`.
    (bounded : (e.world k).time ≤ last)
    -- The receiver is up to date at event `k`.
    (ready : UpToDate config checks sources (e.world k).time ((e.world k).view u)
        ((e.world k).state u))
    -- No honest collision occurs up to `last`.
    (none : ¬ HonestCollision (e := e) last) {root : Root} {block : BeaconBlock preset fork}
    -- The sender holds `block` at `root`.
    (found : ((e.world n).state v).blocks[root]? = some block)
    -- The block sits above the receiver's finalized checkpoint.
    (read : ((e.world n).state v).getCheckpointBlock root
      ((e.world k).state u).finalizedCheckpoint.epoch =
        .ok ((e.world k).state u).finalizedCheckpoint.root) :
    -- The receiver holds `block` at `root` and reads the same finalized checkpoint from it.
    ((e.world k).state u).blocks[root]? = some block ∧
      ((e.world k).state u).getCheckpointBlock root
        ((e.world k).state u).finalizedCheckpoint.epoch =
          .ok ((e.world k).state u).finalizedCheckpoint.root := by
  have reached := e.reachable_of_start (start u hu ▸ Store.Reachable.anchor anchored) k
  have known := reached.finalized_known sound anchorSlot positive window nonzero
  have moved := Store.getCheckpointBlock_of_blocks (fun held => quiet ▸ held) read
  have arrived := (e.blocks_of_partiallySynchronous sync admitted anchored hv hu (start v hv)
    (start u hu) late bounded ready known (quiet ▸ found) moved).resolve_right none
  exact ⟨arrived.1, arrived.2 _ _ (UInt64.le_refl _) moved⟩

/-- A counted vote is a latest message of a validator outside the store's exclusion list. -/
private theorem counted_vote {s : Store preset fork} {i : ValidatorIndex}
    (present : (s.latestVote i).isSome) :
    s.equivocatingIndices.contains i = false ∧ ∃ m, s.latestMessages[i]? = some m := by
  unfold Store.latestVote at present
  split at present
  · contradiction
  next counted =>
    rw [Option.isSome_map] at present
    exact ⟨Bool.eq_false_iff.mpr counted, Option.isSome_iff_exists.mp present⟩

/-! ## Two quiet honest nodes before Gloas

EIP-8560 at ac34b0a5761332f33805f910d6aab52ccc495954, §Security Considerations.

An old exclusion can persist at just one node.

A voter that neither node excludes can still send them different votes for one target epoch.
-/

open EthLib.Consensus.Models (stake)

variable
    -- The fork is before Gloas.
    (before : fork < .glamsterdam) {GST Δ last : ℕ}
    -- After GST the network delivers every message within Δ.
    (sync : e.PartiallySynchronous GST Δ)
    -- Delayed valid blocks are admitted up to `last`.
    (admitted : BlocksAdmitted e GST Δ last) {anchor : Store preset fork}
    -- The shared anchor store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest node starts from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor state satisfies the transition invariant.
    (sound : Invariant anchorState)
    -- The anchor block is at or before the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor block state root is nonzero.
    (nonzero : anchorBlock.stateRoot ≠ Vector.replicate 32 0)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- Historical roots span at least two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    {v u : ValidatorIndex}
    -- The first node is honest.
    (hv : v ∈ J)
    -- The second node is honest.
    (hu : u ∈ J) {m n k : ℕ}
    {wm wn wk : World ValidatorIndex (Message preset fork) (Store preset fork)}
    -- World at event `m`.
    (atM : e.world m = wm)
    -- World at event `n`.
    (atN : e.world n = wn)
    -- World at event `k`.
    (atK : e.world k = wk)
    -- Events `n` and `k` come at least one delay after event `m` and after GST.
    (late : max wm.time GST + Δ ≤ min wn.time wk.time)
    -- Both events `n` and `k` fall at or before `last`.
    (bound : max wn.time wk.time ≤ last)
    {a b : Store preset fork}
    -- Store of the first node at event `n`.
    (atV : wn.state v = a)
    -- Store of the second node at event `k`.
    (atU : wk.state u = b)
    -- The first node is up to date at event `n`.
    (readyV : UpToDate config checks sources wn.time (wn.view v) a)
    -- The second node is up to date at event `k`.
    (readyU : UpToDate config checks sources wk.time (wk.view u) b)
    -- The first node added no block since event `m`.
    (quietV : a.blocks = (wm.state v).blocks)
    -- The second node added no block since event `m`.
    (quietU : b.blocks = (wm.state u).blocks)
    -- The first node does not hold the parent of the anchor block.
    (absentV : a.blocks[anchorBlock.parentRoot]? = none)
    -- The second node does not hold the parent of the anchor block.
    (absentU : b.blocks[anchorBlock.parentRoot]? = none)
    -- Both stores read the same current slot.
    (clock : a.getCurrentSlot config = b.getCurrentSlot config)
    -- Both stores hold the same justified checkpoint.
    (justified : a.justifiedCheckpoint = b.justifiedCheckpoint)
    -- Both stores hold the same finalized checkpoint.
    (finalized : a.finalizedCheckpoint = b.finalizedCheckpoint)
    -- Both stores boost the same block root.
    (boost : a.proposerBoostRoot = b.proposerBoostRoot)
    -- An assumption: the justified block lies on the finalized chain.
    (chain : a.getCheckpointBlock a.justifiedCheckpoint.root
      a.finalizedCheckpoint.epoch =
        .ok a.finalizedCheckpoint.root)
    -- An assumption: the justified block starts no earlier than the finalized epoch.
    (room : ∀ block first, a.blocks[a.justifiedCheckpoint.root]? = some block →
      computeStartSlotAtEpoch preset a.finalizedCheckpoint.epoch = .ok first →
      first ≤ block.slot)
    -- For a voter that neither excludes, the latest messages agree or were seen by `m`.
    --
    -- In the latter case the other store accepts each vote and reads the voter among its signers.
    (quietVotes : ∀ base, a.checkpointState a.justifiedCheckpoint = .ok base →
      ∀ voter ∈ unslashedActiveBalances base, a.equivocatingIndices.contains voter.1 = false →
      b.equivocatingIndices.contains voter.1 = false →
      a.latestMessages[voter.1]? = b.latestMessages[voter.1]? ∨
      ∀ x y w, (x = a ∧ y = b ∧ w = v ∨ x = b ∧ y = a ∧ w = u) →
        ∀ message, x.latestMessages[voter.1]? = some message →
          ∃ attestation indexed after, .attestation attestation ∈ wm.view w ∧
            message = LatestMessage.ofAttestation attestation ∧
            y.onAttestation config checks attestation false = .ok after ∧
            ReadsAttestation config checks y attestation indexed ∧
            voter.1 ∈ indexed.attestingIndices.data.toList)

include before sync admitted anchored start sound anchorSlot nonzero positive slots window hv hu
  atM atN atK late bound atV atU readyV readyU quietV quietU absentV absentU clock justified
  finalized boost chain room

include quietVotes in
/-- If two quiet honest nodes disagree without a collision, disputed stake bounds the margins. -/
theorem Models.Network.Execution.headSplit_of_partiallySynchronous
    {headV headU : ForkChoiceNode}
    -- The first node chooses `headV`.
    (chosenV : a.getHead config = .ok headV)
    -- The second node chooses `headU`.
    (chosenU : b.getHead config = .ok headU) :
    -- The reads agree, or two honest stores hold different blocks at one root.
    headV = headU ∨ HonestCollision (e := e) last ∨
    -- Otherwise both stores use the same justified state.
    ∃ base, a.checkpointState a.justifiedCheckpoint = .ok base ∧
      b.checkpointState b.justifiedCheckpoint = .ok base ∧
      -- Each voter counted for different roots has two statements in the respective views.
      (∀ i ∈ a.differentRootVoters b base, i ∉ J ∧
        ∃ x y : Attestation preset fork, ∃ one ∈ wn.view v, ∃ two ∈ wk.view u,
          -- These attestations give the two latest messages.
          a.latestMessages[i]? = some (LatestMessage.ofAttestation x) ∧
          b.latestMessages[i]? = some (LatestMessage.ofAttestation y) ∧
          -- Each view witnesses its own statement by the voter.
          (i, x.data) ∈ statements config checks anchorState anchorBlock one ∧
          (i, y.data) ∈ statements config checks anchorState anchorBlock two ∧
          -- The statements name different heads for the same target epoch.
          x.data.target.epoch = y.data.target.epoch ∧
          x.data.beaconBlockRoot ≠ y.data.beaconBlockRoot) ∧
      -- At a common parent the walks choose different children with a positive margin sum.
      ∃ swing, a.HeadSplit b config headV headU swing ∧ 0 < swing ∧
        -- An asymmetric exclusion counts once and a conflicting vote at most twice.
        swing ≤ stake (fun i => balanceAt base i.toNat) (a.disputedVoters b base) +
          2 * stake (fun i => balanceAt base i.toNat) (a.differentRootVoters b base) := by
  by_cases same : headV = headU
  · exact .inl same
  by_cases none : HonestCollision (e := e) last
  · exact .inr (.inl none)
  refine .inr (.inr ?_)
  subst atM atN atK atV atU
  obtain ⟨lateV, lateU⟩ := le_min_iff.mp late
  obtain ⟨boundV, boundU⟩ := max_le_iff.mp bound
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  have agree := (e.blocksAgree_or_collision last).resolve_right none v hv u hu n k boundV boundU
  have reachV := e.reachable_of_start (start v hv ▸ Store.Reachable.anchor anchored) n
  have reachU := e.reachable_of_start (start u hu ▸ Store.Reachable.anchor anchored) k
  -- Delivery in both directions gives the shared part of the block maps.
  obtain ⟨first, -, shared, inside⟩ := shared_tree reachV reachU anchorSlot absentV absentU
    (fun _ _ _ x y => e.blockStates_eq anchored (start v hv) (start u hu) agree x y)
    (fun found read => delivered (e := e) sync admitted anchored start sound anchorSlot nonzero
      positive window hv hu quietV lateU boundU readyU none found read)
    (fun found read => delivered (e := e) sync admitted anchored start sound anchorSlot nonzero
      positive window hu hv quietU lateV boundV readyV none found read) clock justified
    finalized chain room (fun g => absurd g later)
  -- Storing a checkpoint state that the store already holds leaves the store unchanged.
  have stored : ∀ {s : Store preset fork} {target : Checkpoint} {x : BeaconState preset fork},
      s.checkpointState target = .ok x →
        s.storeTargetCheckpointState config checks target = .ok s := by
    intro s target x read
    have entry := Store.checkpointState_ok_iff.mp read
    simp [Store.storeTargetCheckpointState, Std.TreeMap.contains_eq_isSome_getElem?, entry, pure,
      Except.pure]
  -- At a split, weighing a child forces both walks to read their justified states.
  have split := Store.exists_pivot_on_tree before inside
    (fun _ kept => children_eq shared kept)
    (fun _ kept _ read => children_tree shared kept read)
    (by
      intro node kept i x y one two root
      obtain ⟨_, left, right⟩ := shared.held _ kept
      obtain ⟨_, ha⟩ := reachV.votes_held one
      obtain ⟨_, hb⟩ := reachU.votes_held two
      rw [root] at hb
      exact ancestor_same reachV reachU anchorSlot absentV agree ha hb left right)
    (by
      intro node kept boosted
      obtain ⟨_, left, right⟩ := shared.held _ kept
      obtain ⟨_, -, ha, -⟩ := reachV.proposerBoostRoot_held.resolve_left boosted
      obtain ⟨_, -, hb, -⟩ := reachU.proposerBoostRoot_held.resolve_left (boost ▸ boosted)
      exact ancestor_same reachV reachU anchorSlot absentV agree ha (boost ▸ hb) left right)
    (by
      rw [Store.getFilteredNodeTree, Store.getFilteredNodeTree, ← justified]
      exact filter_eq shared _ inside)
    (congrArg Checkpoint.root justified)
    (by
      intro node w z wx zx
      obtain ⟨x, left⟩ := state_of_weight (fun g => absurd g later) wx
      obtain ⟨y, right⟩ := state_of_weight (fun g => absurd g later) zx
      refine ⟨x, left, ?_⟩
      rw [← justified] at right ⊢
      have eq := (e.targetStates_eq_or_collision anchored start hv hu boundV boundU
        (stored left) left (stored right) right).resolve_right none
      exact eq ▸ right)
    boost chosenV chosenU same
  obtain ⟨base, baseOk, otherOk, swing, pivot, pos, limit⟩ := split
  -- Each vote seen by the cutoff reaches the other view by its observation.
  have crossU : ∀ {x}, x ∈ (e.world m).view v → x ∈ (e.world k).view u := fun seen =>
    sync.2.2 m k (by
      by_contra! back
      have : (e.world k).time ≤ (e.world m).time := e.monotone_time (Nat.le_of_lt back)
      have := sync.1
      have := le_max_left (e.world m).time GST
      omega) v hv u hu _ seen lateU
  have crossV : ∀ {x}, x ∈ (e.world m).view u → x ∈ (e.world n).view v := fun seen =>
    sync.2.2 m n (by
      by_contra! back
      have : (e.world n).time ≤ (e.world m).time := e.monotone_time (Nat.le_of_lt back)
      have := sync.1
      have := le_max_left (e.world m).time GST
      omega) u hu v hv _ seen lateV
  -- For a jointly counted voter each node records at least the other node's rank.
  let s := (e.world n).state v
  let t := (e.world k).state u
  have ranks : ∀ i ∈ (unslashedActiveBalances base).map (·.1),
      s.equivocatingIndices.contains i = false → t.equivocatingIndices.contains i = false →
      s.latestMessages[i]?.map LatestMessage.rank =
        t.latestMessages[i]?.map LatestMessage.rank := by
    intro i active counted countedU
    obtain ⟨voter, member, rfl⟩ := List.mem_map.mp active
    rcases quietVotes base baseOk voter member counted countedU with old | both
    · exact congrArg (Option.map LatestMessage.rank) old
    have toU := both _ _ _ (.inl ⟨rfl, rfl, rfl⟩)
    have toV := both _ _ _ (.inr ⟨rfl, rfl, rfl⟩)
    refine vote_rank_eq ?_ ?_
    · intro message held
      obtain ⟨x, indexed, after, seen, rfl, taken, reads, voter⟩ := toU message held
      exact readyU.recorded (crossU seen) taken reads voter (by simpa using countedU)
    · intro message held
      obtain ⟨x, indexed, after, seen, rfl, taken, reads, voter⟩ := toV message held
      exact readyV.recorded (crossV seen) taken reads voter (by simpa using counted)
  -- Thus absence on just one side requires an asymmetric exclusion.
  have subset : s.oneSidedVoters t base ⊆ s.disputedVoters t base := by
    intro i mem
    obtain ⟨active, diff⟩ := Finset.mem_filter.mp mem
    refine Finset.mem_filter.mpr ⟨active, fun same => diff ?_⟩
    change s.equivocatingIndices.contains i = t.equivocatingIndices.contains i at same
    cases aFlag : s.equivocatingIndices.contains i with
    | true => rw [Store.latestVote, Store.latestVote, ← same, aFlag]; rfl
    | false =>
      have eq := ranks i (List.mem_toFinset.mp active) aFlag (same.symm.trans aFlag)
      simpa only [Store.latestVote, ← same, aFlag, Bool.false_eq_true, ↓reduceIte,
        Option.isSome_map] using congrArg Option.isSome eq
  refine ⟨base, baseOk, otherOk, ?_, swing, pivot, pos,
    limit.trans (Nat.add_le_add_right (Models.stake_mono subset) _)⟩
  -- Trace both latest messages to statements of the two views.
  intro i mem
  change i ∈ s.differentRootVoters t base at mem
  obtain ⟨active, one, two, diff⟩ := Finset.mem_filter.mp mem
  obtain ⟨aFlag, m1, left⟩ := counted_vote one
  obtain ⟨bFlag, m2, right⟩ := counted_vote two
  have rank := ranks i (List.mem_toFinset.mp active) aFlag bFlag
  simp only [left, right, Option.map_some, Option.some.injEq] at rank
  have roots : m1.root ≠ m2.root := by
    intro eq
    apply diff
    rw [Store.latestVote, Store.latestVote, aFlag, bFlag, left, right]
    simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, eq]
  refine ⟨fun honest => roots ?_, ?_⟩
  · exact congrArg LatestMessage.root
      (Execution.latest_eq_of_rank_eq slots anchored start hv hu honest left right rank)
  obtain ⟨x, msg, seen, rfl, signed, -⟩ :=
    e.exists_signed_origin_of_latestMessages anchored start hv left
  obtain ⟨y, msg', seen', rfl, signed', -⟩ :=
    e.exists_signed_origin_of_latestMessages anchored start hu right
  refine ⟨x, y, msg, seen, msg', seen', left, right, signed, signed', ?_, roots⟩
  simpa [LatestMessage.rank, LatestMessage.ofAttestation, later] using rank

include quietVotes in
/-- Zero disputed stake forces head agreement unless two honest stores collide. -/
theorem Models.Network.Execution.getHead_eq_of_zero_disputed_stake
    -- Both the asymmetric exclusions and the counted votes for different roots weigh zero.
    (zero : ∀ base, a.checkpointState a.justifiedCheckpoint = .ok base →
      stake (fun i => balanceAt base i.toNat) (a.disputedVoters b base) +
        2 * stake (fun i => balanceAt base i.toNat) (a.differentRootVoters b base) = 0)
    {headV headU : ForkChoiceNode}
    -- The first node chooses `headV`.
    (chosenV : a.getHead config = .ok headV)
    -- The second node chooses `headU`.
    (chosenU : b.getHead config = .ok headU) :
    -- Both nodes choose the same head, or two honest stores collide on a block root.
    headV = headU ∨ HonestCollision (e := e) last := by
  rcases Execution.headSplit_of_partiallySynchronous
    before sync admitted anchored start sound anchorSlot nonzero positive slots window hv hu
    atM atN atK late bound atV atU readyV readyU quietV quietU absentV absentU clock justified
    finalized boost chain room quietVotes chosenV chosenU with
    eq | collision | ⟨base, read, -, -, _, -, pos, bound⟩
  · exact .inl eq
  · exact .inr collision
  · exact absurd (bound.trans_eq (zero base read)) (Nat.not_le_of_gt pos)

/-- Two quiet up-to-date honest nodes that agree on checkpoints choose one head, or collide. -/
theorem Models.Network.Execution.getHead_eq_of_partiallySynchronous
    -- Both stores agree on which voters of the justified checkpoint state equivocate.
    (slashed : ∀ base, a.checkpointState a.justifiedCheckpoint = .ok base →
      ∀ voter ∈ unslashedActiveBalances base, a.equivocatingIndices.contains voter.1 =
        b.equivocatingIndices.contains voter.1)
    -- Each other voter has one vote in both stores, or each took it from one seen by `m`.
    --
    -- The other store accepts that vote.
    (votes : ∀ base, a.checkpointState a.justifiedCheckpoint = .ok base →
      ∀ voter ∈ unslashedActiveBalances base, a.equivocatingIndices.contains voter.1 = false →
      a.latestMessages[voter.1]? = b.latestMessages[voter.1]? ∨
      ∀ x y w, (x = a ∧ y = b ∧ w = v ∨ x = b ∧ y = a ∧ w = u) →
        ∀ message, x.latestMessages[voter.1]? = some message →
          ∃ attestation indexed after, .attestation attestation ∈ wm.view w ∧
            message = LatestMessage.ofAttestation attestation ∧
            y.onAttestation config checks attestation false = .ok after ∧
            ReadsAttestation config checks y attestation indexed ∧
            voter.1 ∈ indexed.attestingIndices.data.toList)
    -- An assumption on each dishonest voter that the first store does not count as an equivocator.
    --
    -- It signs no two votes for one target epoch, across the two views.
    (single : ∀ i ∉ J, a.equivocatingIndices.contains i = false →
      ∀ one ∈ wn.view v, ∀ two ∈ wk.view u, ∀ first second : AttestationData,
        (i, first) ∈ statements config checks anchorState anchorBlock one →
        (i, second) ∈ statements config checks anchorState anchorBlock two →
        first.target.epoch = second.target.epoch → first = second)
    {headV headU : ForkChoiceNode}
    -- The first node chooses `headV`.
    (chosenV : a.getHead config = .ok headV)
    -- The second node chooses `headU`.
    (chosenU : b.getHead config = .ok headU) :
    -- Both nodes choose the same head, or two honest stores collide on a block root.
    headV = headU ∨ HonestCollision (e := e) last := by
  rcases Execution.headSplit_of_partiallySynchronous
    before sync admitted anchored start sound anchorSlot nonzero positive slots window hv hu
    atM atN atK late bound atV atU readyV readyU quietV quietU absentV absentU clock justified
    finalized boost chain room
    (fun base read voter mem counted _ => votes base read voter mem counted)
    chosenV chosenU with eq | collision | ⟨base, read, -, witnesses, _, -, pos, bound⟩
  · exact .inl eq
  · exact .inr collision
  -- Equal exclusions leave no asymmetric stake.
  have empty : a.disputedVoters b base = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun i mem => ?_
    obtain ⟨active, diff⟩ := Finset.mem_filter.mp mem
    obtain ⟨voter, member, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp active)
    exact diff (slashed base read voter member)
  -- A different root would contradict the single statement for this target epoch.
  have agree : a.differentRootVoters b base = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun i mem => ?_
    obtain ⟨outside, x, y, one, seen, two, seen', -, -, signed, signed', epoch, diff⟩ :=
      witnesses i mem
    have counted := (counted_vote (Finset.mem_filter.mp mem).2.1).1
    exact diff (congrArg AttestationData.beaconBlockRoot
      (single i outside counted one seen two seen' _ _ signed signed' epoch))
  simp only [empty, agree, Models.stake_empty, Nat.mul_zero, Nat.add_zero] at bound
  exact absurd bound (Nat.not_le_of_gt pos)

end

end EthLib.Consensus
