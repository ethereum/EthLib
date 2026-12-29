module

public import EthLib.Consensus.Proofs.ForkChoice.BlockAgreement
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalTransport
public import EthLib.Consensus.Proofs.ForkChoice.HonestVotes
public import EthLib.Consensus.Proofs.ForkChoice.VoteDelivery
import EthLib.Base.Proofs.MapM
import EthLib.Consensus.Proofs.ForkChoice.AttestationScores
import EthLib.Consensus.Proofs.ForkChoice.BlockStates
import EthLib.Consensus.Proofs.ForkChoice.CheckpointBlocks
import EthLib.Consensus.Proofs.ForkChoice.Head
import EthLib.Consensus.Proofs.ForkChoice.HeadTotality
import EthLib.Consensus.Proofs.ForkChoice.SharedAncestry
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import EthLib.Consensus.Proofs.ForkChoice.VoteOrder

/-!
# Proofs: two quiet honest nodes choose one fork-choice head

Before Gloas, two quiet up-to-date honest nodes choose one head a delay past GST, or collide.

They must agree on their clock, checkpoints, proposer boost, equivocators, and non-honest votes.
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

/-- Two stores share the tree above a set of roots. -/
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
  viable : ∀ root, tree root → a.isViableLeaf config { root := root } =
    b.isViableLeaf config { root := root }

private theorem children_eq {tree : Root → Prop} (shared : Shared config fork tree a b)
    (before : fork < .glamsterdam) {node : ForkChoiceNode} (inside : tree node.root) :
    a.getNodeChildren node = b.getNodeChildren node := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  simp only [Store.getNodeChildren, later, false_and, ↓reduceIte]
  have lists := filter_toList (x := a.blocks) (y := b.blocks)
    (test := fun block => decide (block.parentRoot = node.root))
    (fun root block ok => shared.child _ inside root block (of_decide_eq_true ok))
  exact congrArg (fun l =>
    (pure (l.map fun p => ({ root := p.1 } : ForkChoiceNode)) :
      Except ForkChoiceError (List ForkChoiceNode))) lists

private theorem children_tree {tree : Root → Prop} (shared : Shared config fork tree a b)
    (before : fork < .glamsterdam) {node : ForkChoiceNode} (inside : tree node.root)
    {children : List ForkChoiceNode} (read : a.getNodeChildren node = .ok children) :
    ∀ child ∈ children, tree child.root ∧ child = { root := child.root } := by
  intro child mem
  obtain ⟨status, block, found, parent⟩ := (Store.mem_getNodeChildren before read).mp mem
  refine ⟨shared.up _ inside _ _ parent found, ?_⟩
  cases child
  simp only at status
  rw [status]

private theorem rank_eq {tree : Root → Prop} (shared : Shared config fork tree a b)
    {node : ForkChoiceNode} (inside : tree node.root) : a.nodeRank node = b.nodeRank node := by
  obtain ⟨block, left, right⟩ := shared.held _ inside
  simp only [Store.nodeRank, left, right]

/-- A list step depends only on its values on the list. -/
private theorem flatMapM_congr {α β ε : Type} {f g : α → Except ε (List β)} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.flatMapM f = l.flatMapM g
  | [], _ => rfl
  | x :: rest, same => by
    rw [List.flatMapM_cons, List.flatMapM_cons, same x List.mem_cons_self,
      flatMapM_congr fun y mem => same y (List.mem_cons_of_mem _ mem)]

/-- The filtered tree of a shared node is the same in both stores. -/
private theorem filter_eq {tree : Root → Prop} (shared : Shared config fork tree a b)
    (before : fork < .glamsterdam) (root : Root) (inside : tree root) :
    a.filterNodeTree config { root := root } =
      b.filterNodeTree config { root := root } := by
  generalize bound : a.nodeRank { root := root } = n
  induction n using Nat.strong_induction_on generalizing root with
  | _ n ih =>
    rw [Store.filterNodeTree, Store.filterNodeTree, ← children_eq shared before inside]
    cases read : a.getNodeChildren { root := root } with
    | error fault => rfl
    | ok children =>
      have inner := children_tree shared before inside read
      simp only [bind, Except.bind]
      by_cases empty : children.isEmpty
      · simp only [empty, ↓reduceIte, shared.viable root inside]
      · simp only [empty, Bool.false_eq_true, ↓reduceIte]
        rw [flatMapM_congr (g := fun child =>
          if _lower : b.nodeRank child < b.nodeRank { root := root } then
            b.filterNodeTree config child
          else throw (.parentSlotNotLower child.root))]
        intro child mem
        obtain ⟨kept, form⟩ := inner child mem
        rw [rank_eq shared kept, rank_eq shared (node := { root := root }) inside]
        by_cases lower : b.nodeRank child < b.nodeRank { root := root }
        · simp only [lower, ↓reduceDIte]
          rw [form]
          refine ih _ ?_ _ kept rfl
          rw [← bound, ← form, rank_eq shared kept,
            rank_eq shared (node := { root := root }) inside]
          exact lower
        · simp only [lower, ↓reduceDIte]

/-- The walk to the head is the same in both stores. -/
private theorem walk_eq {tree : Root → Prop} (shared : Shared config fork tree a b)
    (before : fork < .glamsterdam) {tally : Except ForkChoiceError VoteTally}
    (weigh : ∀ root, tree root → a.getWeight config tally { root := root } =
      b.getWeight config tally { root := root })
    (nodes : List ForkChoiceNode) (root : Root) (inside : tree root) :
    a.getHeadFrom config tally nodes { root := root } =
      b.getHeadFrom config tally nodes { root := root } := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  generalize bound : a.nodeRank { root := root } = n
  induction n using Nat.strong_induction_on generalizing root with
  | _ n ih =>
    have heaviest : a.heaviestChild config tally nodes { root := root } =
        b.heaviestChild config tally nodes { root := root } := by
      rw [Store.heaviestChild, Store.heaviestChild, ← children_eq shared before inside]
      cases read : a.getNodeChildren { root := root } with
      | error fault => rfl
      | ok children =>
        have inner := children_tree shared before inside read
        simp only [bind, Except.bind]
        rw [Base.mapM_congr (g := b.weighNode config tally)]
        intro child mem
        obtain ⟨kept, form⟩ := inner child (List.mem_of_mem_filter mem)
        rw [form]
        simp only [Store.weighNode, Store.tiebreaker, later, ↓reduceDIte, weigh _ kept]
    rw [Store.getHeadFrom, Store.getHeadFrom, ← heaviest]
    cases chosen : a.heaviestChild config tally nodes { root := root } with
    | error fault => rfl
    | ok result =>
      cases result with
      | none => rfl
      | some child =>
        obtain ⟨children, weighted, read, weighed, choice⟩ := Store.heaviestChild_eq chosen
        obtain ⟨_, _, mem, -⟩ := chooseHeaviest_some choice
        obtain ⟨source, member, pair⟩ := mapM_ok_mem weighed _ mem
        obtain ⟨rfl, -⟩ := Store.weighNode_ok_iff.mp pair
        obtain ⟨kept, form⟩ := children_tree shared before inside read _
          (List.mem_of_mem_filter member)
        simp only [bind, Except.bind]
        rw [rank_eq shared kept, rank_eq shared (node := { root := root }) inside]
        split
        · rename_i lower
          simp only at form kept lower
          rw [form]
          refine ih _ ?_ _ kept rfl
          rw [← bound, ← form, rank_eq shared kept,
            rank_eq shared (node := { root := root }) inside]
          exact lower
        · rfl

private theorem head_eq {tree : Root → Prop}
    -- The two stores share the subtree rooted at `tree`.
    (shared : Shared config fork tree a b)
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- Both stores have the same justified checkpoint.
    (justified : a.justifiedCheckpoint = b.justifiedCheckpoint)
    -- The justified root lies in the shared subtree.
    (inside : tree a.justifiedCheckpoint.root)
    -- Both stores compute the same justified vote tally.
    (tally : a.justifiedTally = b.justifiedTally)
    -- Both stores assign the same weight to every root in the shared subtree.
    (weigh : ∀ root, tree root →
      a.getWeight config (a.justifiedTally) { root := root } =
        b.getWeight config (a.justifiedTally) { root := root }) :
    -- Both stores return the same head result.
    a.getHead config = b.getHead config := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  simp only [Store.getHead, Store.getFilteredNodeTree, later, false_and, ↓reduceIte,
    ← justified, ← tally, filter_eq shared before _ inside]
  congr 1
  funext nodes
  exact walk_eq shared before weigh nodes _ inside

end

section

open EthLib EthLib.Base EthLib.Consensus EthLib.Serialization.Ssz

variable {preset : Preset} {config : Config} {fork : Fork} {store after : Store preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}

/-- Unrealized justifications match the anchor epoch at the anchor and pulled states elsewhere. -/
private def Entries (anchorState : BeaconState preset fork)
    (anchorBlock : BeaconBlock preset fork) (store : Store preset fork) : Prop :=
  ∀ (root : Root) (checkpoint : Checkpoint) (state : BeaconState preset fork),
    store.unrealizedJustifications[root]? = some checkpoint →
    store.blockStates[root]? = some state →
    (SszType.hashTreeRoot anchorBlock = .ok root ∧
      checkpoint.epoch = getCurrentEpoch anchorState) ∨
    (SszType.hashTreeRoot anchorBlock ≠ .ok root ∧ ∃ pulled,
      processJustificationAndFinalization state = .ok pulled ∧
      checkpoint = pulled.currentJustifiedCheckpoint)

private theorem Entries.of_eq (holds : Entries anchorState anchorBlock store)
    (entries : after.unrealizedJustifications = store.unrealizedJustifications)
    (states : after.blockStates = store.blockStates) :
    Entries anchorState anchorBlock after := by
  intro root checkpoint state found stored
  exact holds root checkpoint state (entries ▸ found) (states ▸ stored)

private theorem Entries.tick {timeMs : UInt64} (holds : Entries anchorState anchorBlock store)
    (ticked : store.onTick config timeMs = .ok after) :
    Entries anchorState anchorBlock after := by
  have step : ∀ {s t : Store preset fork} {time : UInt64}, Entries anchorState anchorBlock s →
      s.onTickPerSlot config time = .ok t → Entries anchorState anchorBlock t := by
    intro s t time old moved
    obtain ⟨-, -, -, -, states, kept, which, -, justifications⟩ := Store.onTickPerSlot_frame moved
    refine old.of_eq ?_ states
    rcases which with rfl | rfl
    · exact justifications
    · simpa [Store.updateCheckpoints_unrealizedJustifications] using justifications
  obtain ⟨_, caught, -, caughtUp, last⟩ := Store.onTick_ok ticked
  exact step (Store.tickToSlot_preserves (P := fun s => Entries anchorState anchorBlock s)
    (fun old moved => step old moved) holds caughtUp) last

private theorem Entries.pull {root : Root} (holds : Entries anchorState anchorBlock store)
    (other : SszType.hashTreeRoot anchorBlock ≠ .ok root)
    (pulled : store.computePulledUpTip config root = .ok after) :
    Entries anchorState anchorBlock after := by
  obtain ⟨-, -, states, -, state, counted, found, counting, moved, which, -, justifications⟩ :=
    Store.computePulledUpTip_frame pulled
  intro key checkpoint read entry stored
  rw [justifications, getElem?_insert_root] at entry
  rw [states] at stored
  by_cases here : root = key
  · subst here
    simp only [↓reduceIte, Option.some.injEq] at entry
    rw [found, Option.some.injEq] at stored
    cases stored
    exact .inr ⟨other, counted, counting, entry.symm⟩
  · simp only [here, ↓reduceIte] at entry
    exact holds key checkpoint read entry stored

private theorem Entries.block {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    (reachable : Store.Reachable config anchorState anchorBlock store)
    (holds : Entries anchorState anchorBlock store)
    (added : store.onBlock config checks sources signed = .ok after) :
    Entries anchorState anchorBlock after := by
  cases root : SszType.hashTreeRoot signed.message with
  | error e => simp [Store.onBlock, root, bind, Except.bind, Except.mapError] at added
  | ok blockRoot =>
    by_cases known : store.blocks.contains blockRoot
    · rw [Store.onBlock_known root known] at added
      cases added
      exact holds
    have unknown : store.blocks[blockRoot]? = none := by
      rw [Std.TreeMap.contains_eq_isSome_getElem?] at known
      simpa using known
    have other : SszType.hashTreeRoot anchorBlock ≠ .ok blockRoot := by
      intro hashed
      obtain ⟨anchorRoot, anchorOk, anchorFound⟩ := reachable.anchor_known
      rw [hashed, Except.ok.injEq] at anchorOk
      rw [← anchorOk, unknown] at anchorFound
      cases anchorFound
    rcases Store.onBlock_cases added with rfl | ⟨blockRoot', hashed, -, -, ⟨run⟩⟩
    · exact holds
    obtain rfl : blockRoot = blockRoot' := Except.ok.inj (root.symm.trans hashed)
    have noEntry : store.unrealizedJustifications[blockRoot]? = none := by
      cases entry : store.unrealizedJustifications[blockRoot]? with
      | none => rfl
      | some checkpoint =>
        have origin := reachable.unrealizedJustification_origin entry
        have fresh := reachable.blockState_eq_none unknown
        rw [fresh] at origin
        simp at origin
    obtain ⟨-, -, recordedStates, -, -, recordedEntries⟩ :=
      Store.recordBlockTimeliness_frame run.recordedOk
    obtain ⟨-, -, boostedStates, -, -, boostedEntries⟩ :=
      Store.updateProposerBoostRoot_frame run.boostedOk
    refine Entries.pull ?_ other run.pulledOk
    intro key checkpoint read entry stored
    rw [Store.updateCheckpoints_unrealizedJustifications, boostedEntries, recordedEntries,
      run.votedEq] at entry
    rw [Store.updateCheckpoints_blockStates, boostedStates, recordedStates, run.votedEq] at stored
    dsimp only at entry stored
    rw [getElem?_insert_root] at stored
    by_cases here : blockRoot = key
    · subst here
      rw [noEntry] at entry
      cases entry
    · simp only [here, ↓reduceIte] at stored
      exact holds key checkpoint read entry stored

private theorem entries_of_reachable
    (reachable : Store.Reachable config anchorState anchorBlock store) :
    Entries anchorState anchorBlock store := by
  induction reachable with
  | anchor made =>
    obtain ⟨anchorRoot, hashed, justifications⟩ :=
      getForkchoiceStore_unrealizedJustifications made
    intro root checkpoint state entry stored
    rw [justifications, getElem?_insert_root] at entry
    by_cases same : anchorRoot = root
    · simp only [same, ↓reduceIte, Option.some.injEq] at entry
      exact .inl ⟨same ▸ hashed, by rw [← entry]⟩
    · simp [same] at entry
  | tick _ ticked ih => exact ih.tick ticked
  | block previous added ih => exact ih.block previous added
  | attestation _ attested ih =>
    obtain ⟨-, -, states, -, justifications⟩ := Store.onAttestation_frame attested
    exact ih.of_eq justifications states
  | attesterSlashing _ slashed ih =>
    obtain ⟨-, -, states, -, justifications⟩ := Store.onAttesterSlashing_frame slashed
    exact ih.of_eq justifications states
  | payloadAttestation _ voted ih =>
    obtain ⟨_, _, rfl⟩ := Store.onPayloadAttestationMessage_onlyPtcVotes voted
    exact ih.of_eq rfl rfl
  | envelope _ accepted ih =>
    obtain ⟨_, rfl⟩ := Store.onExecutionPayloadEnvelope_changes accepted
    exact ih.of_eq rfl rfl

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
    rcases entries_of_reachable left _ _ _ firstOk leftState with
        ⟨at₁, one⟩ | ⟨off₁, p, run₁, one⟩ <;>
      rcases entries_of_reachable right _ _ _ secondOk rightState with
        ⟨at₂, two⟩ | ⟨off₂, q, run₂, two⟩
    · rw [one, two]
    · exact absurd at₁ off₂
    · exact absurd at₂ off₁
    · rw [run₁, Except.ok.injEq] at run₂
      rw [one, two, run₂]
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

end

section

open EthLib EthLib.Base EthLib.Consensus

variable {preset : Preset} {config : Config} {fork : Fork} {a b store : Store preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}

/-- A held block other than the anchor has a held parent. -/
private theorem parent_held (reachable : Store.Reachable config anchorState anchorBlock store)
    {root : Root} {block : BeaconBlock preset fork} (held : store.blocks[root]? = some block)
    (different : block ≠ anchorBlock) :
    ∃ parent, store.blocks[block.parentRoot]? = some parent := by
  obtain ⟨_, -, -, provenance⟩ := reachable.blockStatesFromParents held
  obtain ⟨_, _, _, _, -, -, parentHeld, -⟩ := provenance fun same => different (same ▸ rfl)
  exact reachable.known_of_blockState parentHeld

/-- No held block is before the anchor block. -/
private theorem anchor_le (reachable : Store.Reachable config anchorState anchorBlock store)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (absent : store.blocks[anchorBlock.parentRoot]? = none) {root : Root}
    {block : BeaconBlock preset fork} (held : store.blocks[root]? = some block) :
    anchorBlock.slot ≤ block.slot := by
  generalize bound : block.slot.toNat = n
  induction n using Nat.strong_induction_on generalizing root block with
  | _ n ih =>
    by_cases same : block = anchorBlock
    · rw [same]; exact UInt64.le_refl _
    · obtain ⟨parent, parentHeld⟩ := parent_held reachable held same
      have lower := reachable.parentsBelow anchorSlot absent _ _ _ held parentHeld
      exact UInt64.le_trans
        (ih _ (bound ▸ UInt64.lt_iff_toNat_lt.mp lower) parentHeld rfl) (UInt64.le_of_lt lower)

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
  obtain ⟨anchorRoot, -, anchorFound⟩ := left.anchor_known
  obtain ⟨visited, walk⟩ := Store.getAncestor_ok_of_orphans_le
    (left.parentsBelow anchorSlot absentLeft) (slot := slot)
    (fun root block held orphan => by
      by_cases same : block = anchorBlock
      · rw [same]; exact from_
      · obtain ⟨_, known⟩ := parent_held left held same
        rw [orphan] at known; cases known) heldLeft
  refine ⟨visited, walk, ?_⟩
  clear heldLeft
  induction walk using Store.getAncestor_ok_induction generalizing y with
  | stop node block found le =>
    obtain rfl := agree _ _ _ found heldRight
    exact Store.getAncestor_of_le heldRight le
  | step node ancestor block parent found above parentFound lower walk ih =>
    obtain rfl := agree _ _ _ found heldRight
    obtain ⟨other, otherFound⟩ := parent_held right heldRight (fun same => above (by
      rw [same]; exact from_))
    obtain rfl := agree _ _ _ parentFound otherFound
    exact (Store.getAncestor_step heldRight above otherFound lower).trans (ih otherFound)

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
    heldLeft heldRight (anchor_le left anchorSlot absentLeft aboveLeft)
  simp only [Store.isAncestor, Store.block_ok_iff.mpr aboveLeft,
    Store.block_ok_iff.mpr aboveRight, bind, Except.bind, one, two]

/-- The votes that one validator counts for in two stores are the same. -/
def Store.SameVote (a b : Store preset fork) (validator : ValidatorIndex) : Prop :=
  a.equivocatingIndices.contains validator = b.equivocatingIndices.contains validator ∧
    (a.equivocatingIndices.contains validator = false →
      a.latestMessages[validator]? = b.latestMessages[validator]?)

private theorem group_same (before : fork < .glamsterdam) :
    ∀ (votes : List (ValidatorIndex × Gwei)) (nodes : List ForkChoiceNode)
        (sums : Std.TreeMap ForkChoiceNode Nat ForkChoiceNode.compare),
      (∀ vote ∈ votes, Store.SameVote a b vote.1) →
      a.groupVotes votes nodes sums = b.groupVotes votes nodes sums
  | [], _, _, _ => rfl
  | (index, balance) :: rest, nodes, sums, same => by
    have next := fun nodes sums => group_same before rest nodes sums
      (fun vote mem => same vote (List.mem_cons_of_mem _ mem))
    obtain ⟨known, counted⟩ := same _ List.mem_cons_self
    dsimp only at known counted
    rw [Store.groupVotes, Store.groupVotes, ← known]
    cases skipped : a.equivocatingIndices.contains index with
    | true =>
      cases a.latestMessages[index]? <;> cases b.latestMessages[index]? <;> simp [next]
    | false =>
      rw [← counted skipped]
      cases a.latestMessages[index]? with
      | none => simp [next]
      | some message =>
        simp only [Bool.false_eq_true, ↓reduceIte, Store.getSupportedNode_of_lt before, next]

/-- The groups of a tally name roots of counted votes. -/
private theorem group_root (before : fork < .glamsterdam)
    {state : BeaconState preset fork} {node : ForkChoiceNode} {weight : Nat}
    (mem : (node, weight) ∈ (a.tallyVotes state).groups) :
    ∃ vote ∈ unslashedActiveBalances state, ∃ message, a.latestMessages[vote.1]? = some message ∧
      a.equivocatingIndices.contains vote.1 = false ∧ node = { root := message.root } := by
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
      simp only [hmsg, heq, Bool.false_eq_true, ↓reduceIte, Option.bind_some,
        Store.getSupportedNode_of_lt before, Except.toOption, Option.some.injEq] at supp
      exact ⟨vote, voteMem, message, hmsg, heq, supp.symm⟩

/-- Two stores agreeing on ancestry of voted nodes and boost assign equal node weights. -/
private theorem weight_same
    -- The fork is before Gloas.
    (before : fork < .glamsterdam) {tally : VoteTally} {node : ForkChoiceNode}
    -- Both stores agree on ancestry for every voted node in the tally.
    (votes : ∀ group ∈ tally.groups,
      a.isAncestor group.1 node = b.isAncestor group.1 node)
    -- Both stores boost the same block root.
    (boost : a.proposerBoostRoot = b.proposerBoostRoot)
    -- When boosted, both stores agree on ancestry of the boosted block.
    (boosted : a.proposerBoostRoot ≠ Vector.replicate 32 0 →
      a.isAncestor { root := a.proposerBoostRoot } node =
        b.isAncestor { root := a.proposerBoostRoot } node)
    -- Both stores compute the same proposer boost score.
    (score : a.getProposerScore config = b.getProposerScore config) :
    -- Both stores assign the same weight to `node`.
    a.getWeight config (.ok tally) node = b.getWeight config (.ok tally) node := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  have scores : a.scoreFromTally tally node = b.scoreFromTally tally node := by
    unfold Store.scoreFromTally
    rw [Base.foldlM_congr_mem (g := fun total group => do
      if ← b.isAncestor group.1 node then return total + group.2
      return total)]
    · rintro ⟨supported, weight⟩ mem total
      simp only [votes _ mem]
  by_cases none : a.proposerBoostRoot = Vector.replicate 32 0
  · simp [Store.getWeight, bind, Except.bind, pure, Except.pure, later, scores, ← boost, none]
  · simp [Store.getWeight, bind, Except.bind, pure, Except.pure, later, scores, ← boost, none,
      boosted none, score]

end

section

open EthLib EthLib.Base EthLib.Consensus EthLib.Consensus.Store EthLib.Serialization.Ssz

variable {preset : Preset} {config : Config} {fork : Fork} {store : Store preset fork}

private theorem onTickPerSlot_boost {timeMs : UInt64} {after : Store preset fork}
    (ticked : store.onTickPerSlot config timeMs = .ok after) :
    after.proposerBoostRoot = store.proposerBoostRoot ∨
      after.proposerBoostRoot = Vector.replicate 32 0 := by
  unfold onTickPerSlot at ticked
  simp only [bind_ok_iff] at ticked
  obtain ⟨previous, -, current, -, ticked⟩ := ticked
  split at ticked <;>
    · obtain ⟨_, _, ticked⟩ := ticked
      split at ticked <;>
      · simp only [pure, Except.pure, Except.ok.injEq] at ticked
        subst ticked
        simp [updateCheckpoints_boost]

private theorem updateProposerBoostRoot_boost {head root : Root} {after : Store preset fork}
    (updated : store.updateProposerBoostRoot config head root = .ok after) :
    after.proposerBoostRoot = store.proposerBoostRoot ∨ after.proposerBoostRoot = root := by
  unfold updateProposerBoostRoot at updated
  cases timed : store.blockTimeliness[root]? with
  | none => simp [timed, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at updated
  | some timely =>
    simp only [timed, bind_ok_iff, pure_bind] at updated
    obtain ⟨_, _, _, _, _, _, updated⟩ := updated
    split at updated <;> simp only [pure, Except.pure, Except.ok.injEq] at updated <;>
      subst updated <;> simp

/-- The boosted root of a reachable store is zero, or a held block whose parent is held.

The anchor store has none, a new slot drops it, and a block can only boost itself.

A new block's parent is held, since the store holds its state.

The other handlers keep the boost and the blocks. -/
private theorem boost_held {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork}
    (reachable : Reachable config anchorState anchorBlock store) :
    store.proposerBoostRoot = Vector.replicate 32 0 ∨
      ∃ block parent, store.blocks[store.proposerBoostRoot]? = some block ∧
        store.blocks[block.parentRoot]? = some parent := by
  -- Same boost and same blocks keep the property.
  have keep : ∀ {s s' : Store preset fork}, s'.proposerBoostRoot = s.proposerBoostRoot →
      s'.blocks = s.blocks →
      (s.proposerBoostRoot = Vector.replicate 32 0 ∨ ∃ block parent,
        s.blocks[s.proposerBoostRoot]? = some block ∧ s.blocks[block.parentRoot]? = some parent) →
      (s'.proposerBoostRoot = Vector.replicate 32 0 ∨ ∃ block parent,
        s'.blocks[s'.proposerBoostRoot]? = some block ∧
          s'.blocks[block.parentRoot]? = some parent) := by
    intro s s' boost blocks holds
    rw [boost, blocks]; exact holds
  induction reachable with
  | anchor made =>
    left
    obtain ⟨anchorRoot, timeMs, stateRoot, blockRoot, time⟩ := reads_of_getForkchoiceStore made
    simp [getForkchoiceStore, stateRoot, blockRoot, time, Except.mapError, bind, Except.bind,
      pure, Except.pure] at made
    subst made
    rfl
  | tick _ ticked ih =>
    obtain ⟨tickSlot, caught, -, caughtUp, last⟩ := onTick_ok ticked
    have caughtHolds := tickToSlot_preserves (P := fun s : Store preset fork =>
        s.proposerBoostRoot = Vector.replicate 32 0 ∨ ∃ block parent,
          s.blocks[s.proposerBoostRoot]? = some block ∧ s.blocks[block.parentRoot]? = some parent)
      (fun holds tick => by
        rcases onTickPerSlot_boost tick with same | zero
        · exact keep same (onTickPerSlot_frame tick).2.2.2.1 holds
        · exact .inl zero) ih caughtUp
    rcases onTickPerSlot_boost last with same | zero
    · exact keep same (onTickPerSlot_frame last).2.2.2.1 caughtHolds
    · exact .inl zero
  | @block s a c src sg prior added ih =>
    rcases onBlock_cases added with rfl | ⟨blockRoot, -, known, -, ⟨run⟩⟩
    · exact ih
    obtain ⟨pre, preFound, -⟩ := run.parentState
    obtain ⟨parent, parentFound⟩ := prior.known_of_blockState preFound
    have tBoost := recordBlockTimeliness_boost run.recordedOk
    have tBlocks := (recordBlockTimeliness_frame run.recordedOk).2.1
    have bBoost := updateProposerBoostRoot_boost run.boostedOk
    have bBlocks := (updateProposerBoostRoot_frame run.boostedOk).2.1
    have pBoost := computePulledUpTip_boost run.pulledOk
    have pBlocks := (computePulledUpTip_frame run.pulledOk).2.1
    rw [pBoost, pBlocks, updateCheckpoints_boost, updateCheckpoints_blocks, bBlocks, tBlocks,
      run.votedEq]
    -- Every block held before stays held, and the new block's parent is held.
    have kept : ∀ {r : Root} {b : BeaconBlock preset fork}, s.blocks[r]? = some b →
        ∃ b', (s.blocks.insert blockRoot sg.message)[r]? = some b' := by
      intro r b found
      by_cases eq : blockRoot = r
      · exact ⟨sg.message, by simp [eq]⟩
      · exact ⟨b, by simp [Std.TreeMap.getElem?_insert, eq, found]⟩
    rcases bBoost with same | inserted
    · rw [same, tBoost, run.votedEq]
      rcases ih with zero | ⟨b, p, held, parentHeld⟩
      · exact .inl zero
      · right
        have fresh : blockRoot ≠ s.proposerBoostRoot := fun eq =>
          known (Std.TreeMap.contains_iff_mem.mpr
            (Std.TreeMap.mem_iff_isSome_getElem?.mpr (by rw [eq, held]; rfl)))
        obtain ⟨p', parentHeld'⟩ := kept parentHeld
        exact ⟨b, p', by simp [Std.TreeMap.getElem?_insert, fresh, held], parentHeld'⟩
    · right
      obtain ⟨p', parentHeld'⟩ := kept parentFound
      exact ⟨sg.message, p', by simp [inserted], parentHeld'⟩
  | attestation _ attested ih =>
    exact keep (onAttestation_boost attested) (onAttestation_frame attested).2.1 ih
  | attesterSlashing _ slashed ih =>
    exact keep (onAttesterSlashing_boost slashed) (onAttesterSlashing_frame slashed).2.1 ih
  | payloadAttestation _ voted ih =>
    obtain ⟨_, _, rfl⟩ := onPayloadAttestationMessage_onlyPtcVotes voted
    exact ih
  | envelope _ accepted ih =>
    obtain ⟨_, rfl⟩ := onExecutionPayloadEnvelope_changes accepted
    exact ih

end

section

open EthLib EthLib.Base EthLib.Consensus EthLib.Consensus.Models.Network

variable {preset : Preset} {config : Config} {fork : Fork} {a b : Store preset fork}
  {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- A checkpoint read is a walk from any node of the block to the start of the epoch. -/
private theorem checkpoint_walk {store : Store preset fork} {node : ForkChoiceNode} {epoch : Epoch}
    {root : Root} (read : store.getCheckpointBlock node.root epoch = .ok root) :
    ∃ start ancestor, computeStartSlotAtEpoch preset epoch = .ok start ∧
      store.getAncestor node start = .ok ancestor ∧ ancestor.root = root := by
  unfold Store.getCheckpointBlock at read
  simp only [bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at read
  obtain ⟨start, startOk, ancestor, walk, same⟩ := read
  have roots := Store.getAncestor_root (store := store) node .pending start
  rw [walk] at roots
  cases walked : store.getAncestor node start with
  | error fault => simp [walked, Functor.map, Except.map] at roots
  | ok other =>
    refine ⟨start, other, startOk, walked, ?_⟩
    simp only [walked, Functor.map, Except.map, Except.ok.injEq] at roots
    exact roots.trans same

/-- A walk to the start of an epoch gives the checkpoint read of its first block. -/
private theorem walk_checkpoint {store : Store preset fork} {node ancestor : ForkChoiceNode}
    {epoch : Epoch}
    {start : Slot} (startOk : computeStartSlotAtEpoch preset epoch = .ok start)
    (walk : store.getAncestor node start = .ok ancestor) :
    store.getCheckpointBlock node.root epoch = .ok ancestor.root := by
  have roots := Store.getAncestor_root (store := store) node .pending start
  rw [walk] at roots
  cases walked : store.getAncestor { root := node.root } start with
  | error fault => simp [walked, Functor.map, Except.map] at roots
  | ok other =>
    simp only [walked, Functor.map, Except.map, Except.ok.injEq] at roots
    unfold Store.getCheckpointBlock
    simp only [bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq]
    exact ⟨start, startOk, other, walked, roots.symm⟩

/-- Every held block sits after its held parent, but for the anchor block. -/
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
  have past : start < block.slot := UInt64.lt_of_le_of_lt above lower
  refine ⟨past, ?_⟩
  have step := Store.getAncestor_step (node := { root := next }) held
    (UInt64.not_le.mpr past) parentHeld lower
  have roots := Store.getAncestor_root (store := store)
    { root := block.parentRoot, payloadStatus := Store.parentPayloadStatus block parent }
    .pending start
  unfold Store.getCheckpointBlock at read ⊢
  simp only [startOk, Except.mapError, bind, Except.bind] at read ⊢
  rw [step]
  cases one : store.getAncestor
      { root := block.parentRoot,
        payloadStatus := Store.parentPayloadStatus block parent } start with
  | error fault =>
    cases two : store.getAncestor { root := block.parentRoot } start with
    | error other => simp [two] at read
    | ok other => simp [one, two, Functor.map, Except.map] at roots
  | ok visited =>
    cases two : store.getAncestor { root := block.parentRoot } start with
    | error other => simp [two] at read
    | ok other =>
      simp only [one, two, Functor.map, Except.map, Except.ok.injEq] at roots
      simp only [two, pure, Except.pure, Except.ok.injEq] at read ⊢
      rw [roots, read]

/-- One validator's fresh votes in two up-to-date stores are the same. -/
private theorem vote_same
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The fork is before Gloas.
    (before : fork < .glamsterdam) {anchor : Store preset fork}
    -- The shared anchor store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest node starts from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor) {v u : ValidatorIndex}
    -- The first node is honest.
    (hv : v ∈ J)
    -- The second node is honest.
    (hu : u ∈ J) {n k : ℕ} {i : ValidatorIndex}
    -- Any vote of `i` at `v` is dominated in rank by one at `u`.
    (toU : ∀ message, ((e.world n).state v).latestMessages[i]? = some message →
      ∃ m' : LatestMessage fork, ((e.world k).state u).latestMessages[i]? = some m' ∧
        message.rank ≤ m'.rank)
    -- Any vote of `i` at `u` is dominated in rank by one at `v`.
    (toV : ∀ message, ((e.world k).state u).latestMessages[i]? = some message →
      ∃ m' : LatestMessage fork, ((e.world n).state v).latestMessages[i]? = some m' ∧
        message.rank ≤ m'.rank)
    -- If `i` is not honest, it signed at most one attestation data per target epoch across views.
    (single : i ∉ J → ∀ one ∈ (e.world n).view v, ∀ two ∈ (e.world k).view u,
      ∀ first second : AttestationData,
        (i, first) ∈ statements config checks anchorState anchorBlock one →
        (i, second) ∈ statements config checks anchorState anchorBlock two →
        first.target.epoch = second.target.epoch → first = second) :
    -- Both stores hold the same latest message for validator `i`.
    ((e.world n).state v).latestMessages[i]? = ((e.world k).state u).latestMessages[i]? := by
  cases left : ((e.world n).state v).latestMessages[i]? with
  | none =>
    cases right : ((e.world k).state u).latestMessages[i]? with
    | none => rfl
    | some message =>
      obtain ⟨_, held, -⟩ := toV message right
      rw [left] at held
      cases held
  | some message =>
    obtain ⟨second, right, le⟩ := toU message left
    obtain ⟨first, held, ge⟩ := toV _ right
    rw [left, Option.some.injEq] at held
    subst held
    have rank : message.rank = second.rank := UInt64.le_antisymm le ge
    rw [right, Option.some.injEq]
    by_cases honest : i ∈ J
    · exact Execution.latest_eq_of_rank_eq slots anchored start hv hu honest left right rank
    · obtain ⟨x, one, seenOne, sameOne, signedOne, -⟩ :=
        e.exists_signed_origin_of_latestMessages anchored start hv left
      obtain ⟨y, two, seenTwo, sameTwo, signedTwo, -⟩ :=
        e.exists_signed_origin_of_latestMessages anchored start hu right
      subst sameOne sameTwo
      have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
      have epoch : x.data.target.epoch = y.data.target.epoch := by
        simpa [LatestMessage.rank, LatestMessage.ofAttestation, later] using rank
      have same := single honest one seenOne two seenTwo _ _ signedOne signedTwo epoch
      simp only [LatestMessage.ofAttestation, same]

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

/-- A walk starts at a held block. -/
private theorem walk_held {node ancestor : ForkChoiceNode} {slot : Slot}
    (walk : a.getAncestor node slot = .ok ancestor) :
    ∃ block, a.blocks[node.root]? = some block := by
  induction walk using Store.getAncestor_ok_induction with
  | stop node block found _ => exact ⟨block, found⟩
  | step node ancestor block parent found _ _ _ _ _ => exact ⟨block, found⟩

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

/-- Two reachable stores with matching checkpoints, blocks above finality, and votes pick one. -/
theorem Store.getHead_eq_of_shared_finalized
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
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
    -- The justified block lies on the finalized chain.
    (chain : a.getCheckpointBlock a.justifiedCheckpoint.root a.finalizedCheckpoint.epoch =
      .ok a.finalizedCheckpoint.root)
    -- The justified block sits at or after the first slot of the finalized epoch.
    (room : ∀ block first, a.blocks[a.justifiedCheckpoint.root]? = some block →
      computeStartSlotAtEpoch preset a.finalizedCheckpoint.epoch = .ok first → first ≤ block.slot)
    -- Both stores count the same vote for every validator.
    (same : ∀ i, Store.SameVote a b i)
    -- Every latest message in the first store names a held block.
    (heldA : ∀ (i : ValidatorIndex) message, a.latestMessages[i]? = some message →
      ∃ block, a.blocks[message.root]? = some block)
    -- Every latest message in the second store names a held block.
    (heldB : ∀ (i : ValidatorIndex) message, b.latestMessages[i]? = some message →
      ∃ block, b.blocks[message.root]? = some block)
    -- Both stores agree on the justified checkpoint state when both hold it.
    (bases : ∀ x y, a.checkpointState a.justifiedCheckpoint = .ok x →
      b.checkpointState a.justifiedCheckpoint = .ok y → x = y)
    {headA headB : ForkChoiceNode}
    -- The first store chooses `headA`.
    (chosenA : a.getHead config = .ok headA)
    -- The second store chooses `headB`.
    (chosenB : b.getHead config = .ok headB) :
    -- Both stores choose the same head.
    headA = headB := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  have epochs : a.getCurrentStoreEpoch config = b.getCurrentStoreEpoch config := by
    simp only [Store.getCurrentStoreEpoch, clock]
  obtain ⟨first, base, startOk, walk, -⟩ :=
    checkpoint_walk (node := { root := a.justifiedCheckpoint.root }) chain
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
    refine ⟨?_, ?_, ?_, ?_⟩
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
    · rintro root ⟨block, one, two, -, readLeft, readRight⟩
      obtain ⟨x, stateLeft, -⟩ := left.blockStatesFromParents one
      obtain ⟨y, stateRight, -⟩ := right.blockStatesFromParents two
      obtain rfl := states root x y stateLeft stateRight
      exact viable_same (source_epoch left right one two stateLeft stateRight epochs) epochs
        justified finalized (readLeft.trans readRight.symm)
  obtain ⟨justifiedBlock, justifiedHeld⟩ := walk_held walk
  have inside : Tree fork a b first a.justifiedCheckpoint.root := by
    have moved := toB justifiedHeld (finalized ▸ chain)
    exact ⟨justifiedBlock, justifiedHeld, moved.1, room _ _ justifiedHeld startOk, chain, by
      rw [finalized]; exact moved.2⟩
  have trees := filter_eq shared before _ inside
  have copyA := chosenA
  have copyB := chosenB
  simp only [Store.getHead, Store.getFilteredNodeTree, later, false_and, ↓reduceIte,
    bind_ok_iff] at copyA copyB
  obtain ⟨nodes, treeA, walkA⟩ := copyA
  obtain ⟨nodes', treeB, walkB⟩ := copyB
  rw [← justified] at treeB walkB
  obtain rfl := Except.ok.inj (treeA.symm.trans (trees.trans treeB))
  by_cases lone : ∀ x ∈ nodes, x = { root := a.justifiedCheckpoint.root }
  · have endA : headA = { root := a.justifiedCheckpoint.root } :=
      (Store.getHeadFrom_mem walkA).elim id (lone _)
    have endB : headB = { root := a.justifiedCheckpoint.root } :=
      (Store.getHeadFrom_mem walkB).elim id (lone _)
    rw [endA, endB]
  push Not at lone
  obtain ⟨other, member, differs⟩ := lone
  obtain ⟨baseA, baseAOk⟩ := Store.checkpointState_justified_of_getHead treeA chosenA member
    differs (fun gloas => absurd gloas later)
  obtain ⟨baseB, baseBOk⟩ := Store.checkpointState_justified_of_getHead
    (store := b) (by rw [Store.getFilteredNodeTree, ← justified]; exact treeB) chosenB member
    (by rw [← justified]; exact differs) (fun gloas => absurd gloas later)
  rw [← justified] at baseBOk
  obtain rfl := bases _ _ baseAOk baseBOk
  have tallyA : a.justifiedTally = .ok (a.tallyVotes baseA) := by
    simp only [Store.justifiedTally, baseAOk, bind, Except.bind, pure, Except.pure]
  have tallyB : b.justifiedTally = .ok (a.tallyVotes baseA) := by
    simp only [Store.justifiedTally, ← justified, baseBOk, bind, Except.bind, pure, Except.pure,
      Store.tallyVotes, group_same before _ [] ∅ (fun vote _ => same vote.1)]
  refine Except.ok.inj (chosenA.symm.trans (Eq.trans ?_ chosenB))
  refine head_eq shared before justified inside (tallyA.trans tallyB.symm) ?_
  rintro root ⟨block, one, two, -⟩
  rw [tallyA]
  refine weight_same before ?_ boost ?_ ?_
  · rintro ⟨node, weight⟩ mem
    obtain ⟨vote, -, message, held, counted, rfl⟩ := group_root before mem
    obtain ⟨x, voted⟩ := heldA _ _ held
    obtain ⟨y, votedB⟩ := heldB _ _ (((same vote.1).2 counted).symm.trans held)
    exact ancestor_same left right anchorSlot absentA agree voted votedB one two
  · intro boosted
    obtain ⟨x, -, heldBoost, -⟩ := (boost_held left).resolve_left boosted
    obtain ⟨y, -, heldBoostB, -⟩ := (boost_held right).resolve_left (boost ▸ boosted)
    exact ancestor_same left right anchorSlot absentA agree heldBoost
      (boost ▸ heldBoostB) one two
  · simp only [Store.getProposerScore, ← justified, baseAOk, baseBOk]

end

section

open EthLib EthLib.Base EthLib.Consensus EthLib.Consensus.Models.Network

variable {preset : Preset} {config : Config} {fork : Fork}
  {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- Two stores with the same blocks give one checkpoint read. -/
private theorem read_transfer {a b : Store preset fork}
    (same : a.blocks = b.blocks) {root final : Root}
    {epoch : Epoch} (read : a.getCheckpointBlock root epoch = .ok final) :
    b.getCheckpointBlock root epoch = .ok final := by
  obtain ⟨start, visited, startOk, walk, rfl⟩ :=
    checkpoint_walk (node := { root := root }) read
  exact walk_checkpoint (node := { root := root }) startOk
    (Store.getAncestor_of_agree (fun _ _ _ _ => by rw [same]) walk)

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
  have arrived := (e.blocks_of_partiallySynchronous sync admitted anchored hv hu (start v hv)
    (start u hu) late bounded ready known (quiet ▸ found) (read_transfer quiet read)).resolve_right
      none
  exact ⟨arrived.1, arrived.2 _ _ (UInt64.le_refl _) (read_transfer quiet read)⟩

/-- Two quiet, up-to-date honest nodes that agree on their checkpoints choose one head. -/
theorem Models.Network.Execution.getHead_eq_of_partiallySynchronous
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
    -- Event `m` is at least one delay before events `n` and `k`, past GST.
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
    -- The justified block lies on the finalized chain.
    (chain : a.getCheckpointBlock a.justifiedCheckpoint.root
      a.finalizedCheckpoint.epoch =
        .ok a.finalizedCheckpoint.root)
    -- The justified block sits at or after the first slot of the finalized epoch.
    (room : ∀ block first, a.blocks[a.justifiedCheckpoint.root]? = some block →
      computeStartSlotAtEpoch preset a.finalizedCheckpoint.epoch = .ok first →
      first ≤ block.slot)
    -- Both stores know the same equivocators.
    (slashed : ∀ i, a.equivocatingIndices.contains i = b.equivocatingIndices.contains i)
    -- Each non-equivocator either shares an old vote or has only fresh votes from before `m`.
    (votes : ∀ i, a.equivocatingIndices.contains i = false →
      a.latestMessages[i]? = b.latestMessages[i]? ∨
      ∀ x y w, (x = a ∧ y = b ∧ w = v ∨ x = b ∧ y = a ∧ w = u) →
        ∀ message, x.latestMessages[i]? = some message →
          ∃ attestation indexed after, .attestation attestation ∈ wm.view w ∧
            message = LatestMessage.ofAttestation attestation ∧
            y.onAttestation config checks attestation false = .ok after ∧
            ReadsAttestation config checks y attestation indexed ∧
            i ∈ indexed.attestingIndices.data.toList)
    -- No non-honest non-equivocator signs two different votes for one target epoch across views.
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
  subst atM atN atK atV atU
  obtain ⟨lateV, lateU⟩ := le_min_iff.mp late
  obtain ⟨boundV, boundU⟩ := max_le_iff.mp bound
  replace votes := fun i known => (votes i known).imp_right fun both =>
    And.intro (both _ _ _ (.inl ⟨rfl, rfl, rfl⟩)) (both _ _ _ (.inr ⟨rfl, rfl, rfl⟩))
  by_cases none : HonestCollision (e := e) last
  · exact .inr none
  refine .inl ?_
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  have agree := (e.blocksAgree_or_collision last).resolve_right none v hv u hu n k boundV boundU
  have reachV := e.reachable_of_start (start v hv ▸ Store.Reachable.anchor anchored) n
  have reachU := e.reachable_of_start (start u hu ▸ Store.Reachable.anchor anchored) k
  have givesU := @delivered _ _ _ _ _ _ _ _ _ _ e GST Δ last sync admitted anchor anchored start
    sound anchorSlot nonzero positive window v u hv hu m n k quietV lateU boundU readyU none
  have givesV := @delivered _ _ _ _ _ _ _ _ _ _ e GST Δ last sync admitted anchor anchored start
    sound anchorSlot nonzero positive window u v hu hv m k n quietU lateV boundV readyV none
  -- The vote messages of the two views reach each other.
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
  have same : ∀ i, Store.SameVote ((e.world n).state v) ((e.world k).state u) i := by
    refine fun i => ⟨slashed i, fun counted => ?_⟩
    rcases votes i counted with old | ⟨toU, toV⟩
    · exact old
    have countedU := (slashed i).symm.trans counted
    refine vote_same slots before anchored start hv hu ?_ ?_
      (fun outside => single i outside counted)
    · intro message held
      obtain ⟨x, indexed, after, seen, rfl, taken, reads, voter⟩ := toU message held
      exact readyU.recorded (crossU seen) taken reads voter (by simpa using countedU)
    · intro message held
      obtain ⟨x, indexed, after, seen, rfl, taken, reads, voter⟩ := toV message held
      exact readyV.recorded (crossV seen) taken reads voter (by simpa using counted)
  have held : ∀ {w : ValidatorIndex} {j : ℕ}, w ∈ J → ∀ (i : ValidatorIndex) message,
      ((e.world j).state w).latestMessages[i]? = some message →
        ∃ block, ((e.world j).state w).blocks[message.root]? = some block := by
    intro w j hw i message found
    obtain ⟨_, _, _, rfl, -, origin⟩ :=
      e.exists_signed_origin_of_latestMessages anchored start hw found
    obtain ⟨block, read, -⟩ := origin.voted
    exact ⟨block, read⟩
  have stored : ∀ {s : Store preset fork} {target : Checkpoint} {x : BeaconState preset fork},
      s.checkpointState target = .ok x →
        s.storeTargetCheckpointState config checks target = .ok s := by
    intro s target x read
    have entry := Store.checkpointState_ok_iff.mp read
    simp [Store.storeTargetCheckpointState, Std.TreeMap.contains_eq_isSome_getElem?, entry, pure,
      Except.pure]
  refine Store.getHead_eq_of_shared_finalized before reachV reachU anchorSlot absentV absentU
    agree ?_
    (fun found read => givesU found read) (fun found read => givesV found read) clock justified
    finalized boost chain room same (held hv) (held hu) ?_ chosenV chosenU
  · intro root x y first second
    exact e.blockStates_eq anchored (start v hv) (start u hu) agree first second
  · intro x y first second
    exact (e.targetStates_eq_or_collision anchored start hv hu boundV boundU (stored first) first
      (stored second) second).resolve_right none

end

end EthLib.Consensus
