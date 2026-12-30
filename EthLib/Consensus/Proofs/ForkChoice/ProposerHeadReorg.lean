module

public import EthLib.Consensus.Proofs.ForkChoice.HonestProposal
public import EthLib.Consensus.Proofs.ForkChoice.ProposerBoost
public import EthLib.Consensus.Proofs.ForkChoice.ProposerHead
import EthLib.Consensus.Proofs.ForkChoice.BlockStates
import EthLib.Consensus.Proofs.ForkChoice.CheckpointBlocks
import EthLib.Consensus.Proofs.ForkChoice.Checkpoints
import EthLib.Consensus.Proofs.ForkChoice.HeadTotality
import EthLib.Consensus.Proofs.ForkChoice.HonestEquivocators
import EthLib.Consensus.Proofs.ForkChoice.HonestProposalHead
import EthLib.Consensus.Proofs.ForkChoice.PayloadGhost
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import EthLib.Consensus.Proofs.ForkChoice.UnrealizedCheckpoints
import EthLib.Consensus.Proofs.Preset
import EthLib.Consensus.Proofs.Time
import EthLib.Consensus.Proofs.Transition.RunKept
import EthLib.Consensus.Proofs.Transition.StateTransition

/-!
# Proofs: a proposer that re-orgs a weak head has its own block as the head

The re-org rule lets a proposer build on the parent of a weak head of the slot before.

Take a timely block on that parent, at one fork before Gloas.

If the store of the proposer computes a head after the block, that head is the block.

- The block is timely, and no block holds the boost, so the block takes it.
- At the parent, each viable sibling of the block weighs less than the boost.
- At each fork above, the child towards the old head was at least as heavy as its viable siblings.
- That child now also gains the boost.

`Store.getHead_eq_of_getProposerHead` is the general step, on two stores that meet its conditions.

The main result, `Store.ForwardReachableWith.getHead_eq_of_getProposerHead`, derives most of them.

It reads a store that the handlers build.

`Models.Network.getHead_eq_of_reorg_proposal` applies it when an honest validator sends the block.
-/

@[expose] public section

namespace EthLib.Consensus.Models.ForkChoice

variable {ν β : Type*} {T : BlockTree β} {V : Finset ν} {w : ν → ℕ} {G : View ν β T}
  {ρ : Type*} [LinearOrder ρ] {root : β → ρ}

/-- On the way from its start to its head, LMD-GHOST passes no block lighter than a sibling. -/
private theorem weight_le_of_ancestor_ghost {a c : β} (hac : T.Ancestor a c) (hca : c ≠ a)
    (hc : T.Ancestor c (ghost V w G root a)) :
    ∀ c' ∈ children G (T.parent c), weight V w G c' ≤ weight V w G c := by
  induction a using ghost.induct V w G root with
  | case1 a h ih =>
    obtain ⟨hmem, hmax⟩ := heaviestChild_spec V w G root a h
    rw [ghost_of_nonempty V w G root h] at hc
    have child := (mem_children.mp hmem).2
    by_cases same : c = heaviestChild V w G root a h
    · -- The picked child is the heaviest.
      rw [same, child.2]
      intro c' hc'
      have le := hmax c' hc'
      rw [Prod.Lex.toLex_le_toLex] at le
      rcases le with lt | ⟨same, -⟩
      · exact Nat.le_of_lt lt
      · exact Nat.le_of_eq same
    · -- Any other block of the way is below the picked child, since both are above the head.
      refine ih ((hc.total (ancestor_ghost V w G root _)).resolve_left fun up => ?_) same hc
      have up := up.eq_or_parent.resolve_left same
      rw [child.2] at up
      exact hca (up.antisymm hac)
  | case2 a h =>
    rw [ghost_of_not_nonempty V w G root h] at hc
    exact absurd (hc.antisymm hac) hca

/-- A block weighs at most as much as a block of another view that keeps each of its votes. -/
private theorem weight_le_of_votes {γ : Type*} {T' : BlockTree γ} {G' : View ν γ T'} {b : β}
    {b' : γ}
    (keeps : ∀ v m, G.latest v = some m → T.Ancestor b m →
      ∃ m', G'.latest v = some m' ∧ T'.Ancestor b' m') :
    weight V w G b ≤ weight V w G' b' := by
  classical
  refine stake_mono fun v hv => ?_
  simp only [supporters, Finset.mem_filter] at hv ⊢
  obtain ⟨hv, m, hm, hbm⟩ := hv
  exact ⟨hv, keeps v m hm hbm⟩

end EthLib.Consensus.Models.ForkChoice

namespace EthLib.Consensus.Store

open Base Serialization.Ssz Models Models.ForkChoice

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {store after : Store preset fork} {blockRoot : Root} {added : BeaconBlock preset fork}
  {lowerS : store.ParentsBelow} {lower : after.ParentsBelow}

/-- A new block keeps each parent of the tree but its own. -/
private theorem blockTree_parent_insert
    (blocks : after.blocks = store.blocks.insert blockRoot added)
    {m : Option Root} (ne : m ≠ some blockRoot) :
    (blockTree lower).parent m = (blockTree lowerS).parent m := by
  rcases m with _ | r
  · rfl
  · have : ¬ blockRoot = r := fun same => ne (same ▸ rfl)
    simp [blockTree, treeParent, blocks, getElem?_insert_root, this]

/-- Above a block that the new one does not descend from, the two trees agree. -/
private theorem ancestor_of_insert (blocks : after.blocks = store.blocks.insert blockRoot added)
    {a m : Option Root} (h : (blockTree lower).Ancestor a m)
    (off : ¬ (blockTree lower).Ancestor a (some blockRoot)) :
    (blockTree lowerS).Ancestor a m := by
  obtain ⟨n, hn⟩ := h
  induction n generalizing m with
  | zero => exact ⟨0, hn⟩
  | succ n ih =>
    by_cases same : m = some blockRoot
    · exact absurd ⟨n + 1, same ▸ hn⟩ off
    · rw [Function.iterate_succ_apply] at hn
      obtain ⟨k, hk⟩ := ih hn
      exact ⟨k + 1, by
        rw [Function.iterate_succ_apply, ← blockTree_parent_insert (lower := lower) blocks same]
        exact hk⟩

/-- Below a block that does not descend from the new one, the two trees agree. -/
private theorem ancestor_of_insert_of_not_below
    (blocks : after.blocks = store.blocks.insert blockRoot added)
    {a m : Option Root} (h : (blockTree lower).Ancestor a m)
    (off : ¬ (blockTree lower).Ancestor (some blockRoot) m) :
    (blockTree lowerS).Ancestor a m := by
  obtain ⟨n, hn⟩ := h
  induction n generalizing m with
  | zero => exact ⟨0, hn⟩
  | succ n ih =>
    have ne : m ≠ some blockRoot := fun same => off (same ▸ .refl _)
    rw [Function.iterate_succ_apply] at hn
    obtain ⟨k, hk⟩ := ih (fun ⟨j, hj⟩ => off ⟨j + 1, by rwa [Function.iterate_succ_apply]⟩) hn
    exact ⟨k + 1, by
      rw [Function.iterate_succ_apply, ← blockTree_parent_insert (lower := lower) blocks ne]
      exact hk⟩

/-- A new block keeps the ancestry of the tree. -/
private theorem ancestor_insert (blocks : after.blocks = store.blocks.insert blockRoot added)
    (fresh : store.blocks[blockRoot]? = none)
    {a : Root} {m : Option Root} (h : (blockTree lowerS).Ancestor (some a) m) :
    (blockTree lower).Ancestor (some a) m := by
  obtain ⟨n, hn⟩ := h
  induction n generalizing m with
  | zero => exact ⟨0, hn⟩
  | succ n ih =>
    by_cases same : m = some blockRoot
    · -- In the first tree, an unknown root hangs under the common root.
      subst same
      rw [Function.iterate_succ_apply] at hn
      have unknown : (blockTree lowerS).parent (some blockRoot) = none := by
        simp [blockTree, treeParent, fresh]
      rw [unknown] at hn
      have : (blockTree lowerS).parent^[n] none = none := (blockTree lowerS).iterate_genesis n
      rw [this] at hn
      cases hn
    · rw [Function.iterate_succ_apply] at hn
      obtain ⟨k, hk⟩ := ih hn
      exact ⟨k + 1, by
        rw [Function.iterate_succ_apply, blockTree_parent_insert (lowerS := lowerS) blocks same]
        exact hk⟩

/-- A viable leaf of the store stays as it was when a block arrives that moves no checkpoint. -/
private theorem isViableLeaf_insert {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    -- The handler adds the block to `store` and gives `after`.
    (run : AddBlockRun config checks sources signed blockRoot store after)
    -- The store did not hold the block.
    (fresh : store.blocks[blockRoot]? = none)
    -- The justified checkpoint stays.
    (justified : after.justifiedCheckpoint = store.justifiedCheckpoint)
    -- The finalized checkpoint stays.
    (finalized : after.finalizedCheckpoint = store.finalizedCheckpoint)
    {node : ForkChoiceNode} {result : Bool}
    -- The test of the node answers `result` before the block.
    (found : store.isViableLeaf config node = .ok result) :
    -- It gives the same answer after the block.
    after.isViableLeaf config node = .ok result := by
  have keeps : ∀ {root : Root} {block : BeaconBlock preset fork},
      store.blocks[root]? = some block → after.blocks[root]? = some block :=
    fun held => run.blocks ▸ getElem?_insert_root_of_fresh fresh held
  have epoch : after.getCurrentStoreEpoch config = store.getCurrentStoreEpoch config := by
    simp only [getCurrentStoreEpoch, run.sameClock.getCurrentSlot]
  unfold isViableLeaf at found ⊢
  simp only [bind_ok_iff] at found
  obtain ⟨current, currentOk, source, sourceOk, rest⟩ := found
  -- The source reads the block, its state and its own record, none of which changes.
  have known : ∃ block, store.blocks[node.root]? = some block := by
    unfold getVotingSource at sourceOk
    obtain ⟨block, held, -⟩ := bind_ok_iff.mp sourceOk
    exact ⟨block, block_ok_iff.mp held⟩
  obtain ⟨block, held⟩ := known
  have ne : ¬ blockRoot = node.root := by
    rintro same
    rw [← same, fresh] at held
    cases held
  have sourceOk' : after.getVotingSource config node.root = .ok source := by
    have entry : after.unrealizedJustifications[node.root]? =
        store.unrealizedJustifications[node.root]? := by
      obtain ⟨-, -, -, -, _, _, -, -, _, -, -, entries⟩ := computePulledUpTip_frame run.pulledOk
      rw [entries, getElem?_insert_root, updateCheckpoints_eq]
      simp only [ne, ↓reduceIte, run.boosted_unrealizedJustifications]
    unfold getVotingSource at sourceOk ⊢
    rw [block_ok_iff.mpr held] at sourceOk
    rw [block_ok_iff.mpr (keeps held), epoch, entry, run.blockStates, getElem?_insert_root]
    simpa only [ne, ↓reduceIte] using sourceOk
  simp only [bind_ok_iff]
  rw [epoch, justified, finalized]
  refine ⟨current, currentOk, source, sourceOk', ?_⟩
  split at rest <;> rename_i case <;> simp only [case, ↓reduceIte, bind_ok_iff] at rest ⊢
  · obtain ⟨just, justOk, checkpoint, checkpointOk, rest⟩ := rest
    exact ⟨just, justOk, checkpoint, getCheckpointBlock_of_blocks keeps checkpointOk, rest⟩
  · obtain ⟨bound, boundOk, just, justOk, checkpoint, checkpointOk, rest⟩ := rest
    exact ⟨bound, boundOk, just, justOk, checkpoint,
      getCheckpointBlock_of_blocks keeps checkpointOk, rest⟩

/-- A viable node after the new block was viable before, unless the new block descends from it. -/
private theorem mem_filterNodeTree_insert {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    -- The handler adds the block to `store` and gives `after`.
    (run : AddBlockRun config checks sources signed blockRoot store after)
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The store did not hold the block.
    (fresh : store.blocks[blockRoot]? = none)
    -- The justified checkpoint stays.
    (justified : after.justifiedCheckpoint = store.justifiedCheckpoint)
    -- The finalized checkpoint stays.
    (finalized : after.finalizedCheckpoint = store.finalizedCheckpoint)
    -- No held block names the new one as parent.
    (leaf : ∀ (child : Root) (block : BeaconBlock preset fork), after.blocks[child]? = some block →
      block.parentRoot ≠ blockRoot)
    -- Before the block, each known parent sits at an earlier slot than its child.
    (lowerS : store.ParentsBelow) {start : Root} {nodes nodes' : List ForkChoiceNode}
    -- The viable nodes below the start are `nodes` before the block.
    (walk : store.filterNodeTree config { root := start } = .ok nodes)
    -- They are `nodes'` after it.
    (walk' : after.filterNodeTree config { root := start } = .ok nodes') {r : Root}
    -- The node of `r` is viable after the block.
    (mem : { root := r } ∈ nodes')
    -- The new block does not descend from `r`.
    (off : ¬ (blockTree lower).Ancestor (some r) (some blockRoot)) :
    -- The node of `r` was viable before the block.
    { root := r } ∈ nodes := by
  have old {q : Root} {b : BeaconBlock preset fork} (ne : q ≠ blockRoot)
      (held : after.blocks[q]? = some b) : store.blocks[q]? = some b := by
    rw [run.blocks, getElem?_insert_root] at held
    simpa only [ne.symm, ↓reduceIte] using held
  -- A viable leaf sits below `r`, and it was a leaf before the block too.
  obtain ⟨last, leafIn, viable, terminal, up⟩ := viable_leaf_below lower walk' _ mem
  have ne : r ≠ blockRoot := fun same => off (same ▸ .refl _)
  have leafNe : last.root ≠ blockRoot := fun same => off (same ▸ up)
  obtain ⟨_, found⟩ := (filterNodeTree_mem walk' _ mem).2.1
  obtain ⟨_, leafFound⟩ := (filterNodeTree_mem walk' _ leafIn).2.1
  have notUp : ¬ (blockTree lower).Ancestor (some blockRoot) (some r) :=
    fun down => ne (eq_of_ancestor_of_leaf lower leaf down)
  have below : (blockTree lowerS).Ancestor (some start) (some r) :=
    ancestor_of_insert_of_not_below run.blocks (filterNodeTree_ancestor (lower := lower) before
      walk' _ mem).1 notUp
  have above : (blockTree lowerS).Ancestor (some r) (some last.root) :=
    ancestor_of_insert run.blocks up off
  obtain ⟨tip, tipBlock, tipFound, tipUp, ⟨b, read⟩, member⟩ :=
    exists_leaf_above_mem_filterNodeTree (lower := lowerS)
      (fun gloas => absurd gloas (Nat.not_le_of_lt before)) (old ne found) (old leafNe leafFound)
      below above walk
  have same : tip = last.root := by
    refine eq_of_ancestor_of_leaf lowerS (fun child block held builds => ?_) tipUp
    have := (mem_getNodeChildren before terminal (child := { root := child })).mpr
      ⟨rfl, block, run.blocks ▸ getElem?_insert_root_of_fresh fresh held, builds⟩
    cases this
  subst same
  have kept := isViableLeaf_insert run fresh justified finalized read
  exact member (read.trans (kept.symm.trans viable))

/-- A head that the re-org rule replaces is weak, and one slot before the slot of the proposal. -/
private theorem weak_head_of_reorg {head chosen : ForkChoiceNode} {slot : Slot}
    (chosenOk : store.getProposerHead config head slot = .ok chosen) (reorg : chosen ≠ head) :
    ∃ headBlock parent, store.blocks[head.root]? = some headBlock ∧
      store.blocks[headBlock.parentRoot]? = some parent ∧ chosen.root = headBlock.parentRoot ∧
      headBlock.slot.toNat + 1 = slot.toNat ∧ store.isHeadWeak config head.root = .ok true := by
  obtain ⟨-, headBlock, parent, _, _, _, _, _, weak, _, _, headFound, parentFound, -, -, -, -, -,
    -, -, weakOk, -, -, choice⟩ := getProposerHead_ok_iff.mp chosenOk
  split at choice
  swap
  · exact absurd choice reorg
  rename_i passed
  -- Both lists of tests ask for a weak head of the slot before.
  have both : weak = true ∧ headBlock.slot.toNat + 1 = slot.toNat := by
    rcases passed with ⟨_, _, _, _, _, ⟨_, next⟩, isWeak, _⟩ | ⟨isWeak, next, _⟩ <;>
      exact ⟨isWeak, next⟩
  exact ⟨headBlock, parent, headFound, parentFound, choice ▸ rfl, both.2, both.1 ▸ weakOk⟩

/-- A block of the current slot moves no checkpoint when its state has none at a later epoch. -/
private theorem checkpoints_of_le {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    -- The current slot of the store is the slot of the block.
    (current : store.getCurrentSlot config = .ok signed.message.slot)
    -- The handler adds the block and gives `after`.
    (run : AddBlockRun config checks sources signed blockRoot store after)
    -- The justified epoch of the block state is at most that of the store.
    (justifiedLe : run.state.currentJustifiedCheckpoint.epoch ≤ store.justifiedCheckpoint.epoch)
    -- So is its finalized epoch.
    (finalizedLe : run.state.finalizedCheckpoint.epoch ≤ store.finalizedCheckpoint.epoch) :
    -- Both checkpoints stay.
    after.justifiedCheckpoint = store.justifiedCheckpoint ∧
      after.finalizedCheckpoint = store.finalizedCheckpoint := by
  -- The block is of the current epoch, so the pull-up only updates the unrealized checkpoints.
  have pulled := run.pulledOk
  unfold computePulledUpTip at pulled
  simp only [bind_ok_iff] at pulled
  obtain ⟨_, -, _, -, block, blockOk, epoch, epochOk, pulled⟩ := pulled
  have epochEq : epoch = computeEpochAtSlot preset signed.message.slot := by
    have clock : run.boosted.getCurrentStoreEpoch config = store.getCurrentStoreEpoch config := by
      simp only [getCurrentStoreEpoch, run.boosted_sameClock.getCurrentSlot]
    have : run.boosted.getCurrentStoreEpoch config = .ok epoch := by
      rw [← epochOk]
      simp [getCurrentStoreEpoch, getCurrentSlot]
    rw [clock, getCurrentStoreEpoch, current] at this
    exact (Except.ok.inj this).symm
  have blockEq : block = signed.message := by
    have := block_ok_iff.mp blockOk
    simp only [updateUnrealizedCheckpoints_blocks, updateCheckpoints_blocks, run.boosted_blocks,
      getElem?_insert_root, ↓reduceIte, Option.some.injEq] at this
    exact this.symm
  rw [blockEq, epochEq] at pulled
  simp only [UInt64.lt_irrefl, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at pulled
  rw [← pulled]
  simp only [updateUnrealizedCheckpoints_eq, updateCheckpoints_justifiedCheckpoint_eq,
    updateCheckpoints_finalizedCheckpoint_eq, run.boosted_sameCheckpoints.justified,
    run.boosted_sameCheckpoints.2.1]
  exact ⟨ite_eq_right (UInt64.not_lt.mpr justifiedLe),
    ite_eq_right (UInt64.not_lt.mpr finalizedLe)⟩

/-- A block moves no checkpoint of a store that holds a sibling of its epoch, one slot earlier.

The state of the sibling already has the checkpoints of the parent state at that slot.
-/
private theorem checkpoints_of_sibling {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork} {headRoot : Root}
    {headBlock parent : BeaconBlock preset fork}
    -- The anchor state keeps the invariant.
    (invariant : Invariant anchorState)
    -- The handlers build the store from the anchor, never setting its time back.
    (reached : ForwardReachableWith config checks anchorState anchorBlock store)
    -- The parent root of the anchor block names no held block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- The store holds the parent of the block.
    (parentFound : store.blocks[signed.message.parentRoot]? = some parent)
    -- It holds the sibling.
    (headFound : store.blocks[headRoot]? = some headBlock)
    -- The two blocks name one parent.
    (sibling : headBlock.parentRoot = signed.message.parentRoot)
    -- The sibling is at an earlier slot.
    (next : headBlock.slot < signed.message.slot)
    -- The two slots are in one epoch.
    (sameEpoch : computeEpochAtSlot preset signed.message.slot =
      computeEpochAtSlot preset headBlock.slot)
    -- The current slot of the store is the slot of the block.
    (current : store.getCurrentSlot config = .ok signed.message.slot)
    -- The handler adds the block and gives `after`.
    (run : AddBlockRun config checks sources signed blockRoot store after) :
    -- Both checkpoints stay.
    after.justifiedCheckpoint = store.justifiedCheckpoint ∧
      after.finalizedCheckpoint = store.finalizedCheckpoint := by
  have notAnchor : headBlock ≠ anchorBlock := by
    rintro rfl
    rw [← sibling, unknown] at parentFound
    cases parentFound
  -- Both blocks run from the state of the parent, and the sibling stops one slot earlier.
  obtain ⟨headState, headStateFound, -, imported⟩ := reached.blockStatesFromParents headFound
  obtain ⟨pre, _, _, headSigned, rfl, same, preFound, headStep⟩ := imported notAnchor
  obtain ⟨pre', preFound', step⟩ := run.parentState
  rw [sibling, preFound', Option.some.injEq] at preFound
  subst preFound
  obtain ⟨headRun, rfl⟩ := stateTransition_steps headStep
  obtain ⟨blockRun, stateEq⟩ := stateTransition_steps step
  have headSlots := headRun.advancedOk
  rw [same] at headSlots
  obtain ⟨mid, midOk, restOk⟩ := processSlots_split (processSlots_slot headSlots).1 next
    blockRun.advancedOk
  rw [headSlots, Except.ok.injEq] at midOk
  subst midOk
  -- No epoch step separates the two, so the two block states have one pair of checkpoints.
  have kept := processSlots_checkpoints restOk
    (by rw [(processSlots_slot headSlots).2]; exact sameEpoch)
  have justifiedLe := reached.reachable.justified_le_of_blockState invariant headStateFound
  have finalizedLe := (reached.reachable.ordered_finalized invariant).2 headStateFound
  have headFrame := frame_processBlock headRun.block.processedOk
  have blockFrame := frame_processBlock blockRun.block.processedOk
  rw [headFrame.currentJustified, ← kept.1, ← blockFrame.currentJustified] at justifiedLe
  rw [headFrame.finalized, ← kept.2, ← blockFrame.finalized] at finalizedLe
  exact checkpoints_of_le current run (stateEq ▸ justifiedLe) (stateEq ▸ finalizedLe)

/-- A block at the first slot of an epoch moves no checkpoint when its parent is one epoch back.

The epoch step on the parent state gives the epochs of the pull-up of the parent.

The checkpoint epochs of the store have already reached or passed those.
-/
private theorem checkpoints_of_boundary {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork} {parent : BeaconBlock preset fork}
    -- The block roots of the history cover two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The anchor state keeps the invariant.
    (invariant : Invariant anchorState)
    -- The anchor block is no later than its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The handlers build the store from the anchor, never setting its time back.
    (reached : ForwardReachableWith config checks anchorState anchorBlock store)
    -- The store holds the parent of the block.
    (parentFound : store.blocks[signed.message.parentRoot]? = some parent)
    -- The block is at the first slot of its epoch.
    (first : signed.message.slot % preset.SLOTS_PER_EPOCH = 0)
    -- The parent is in the epoch before, or later.
    (near : (computeEpochAtSlot preset signed.message.slot).toNat ≤
      (computeEpochAtSlot preset parent.slot).toNat + 1)
    -- The current slot of the store is the slot of the block.
    (current : store.getCurrentSlot config = .ok signed.message.slot)
    -- The handler adds the block and gives `after`.
    (run : AddBlockRun config checks sources signed blockRoot store after) :
    -- Both checkpoints stay.
    after.justifiedCheckpoint = store.justifiedCheckpoint ∧
      after.finalizedCheckpoint = store.finalizedCheckpoint := by
  have positive := preset.slotsPerEpoch_toNat_pos
  have slots := slotDuration_pos current
  obtain ⟨pre, preFound, step⟩ := run.parentState
  obtain ⟨blockRun, stateEq⟩ := stateTransition_steps step
  have frame := frame_processBlock blockRun.block.processedOk
  obtain ⟨later, midSlot⟩ := processSlots_slot blockRun.advancedOk
  have low := UInt64.le_iff_toNat_le.mp
    (reached.reachable.slot_le_of_blockState anchorSlot parentFound preFound)
  have laterNat := UInt64.lt_iff_toNat_lt.mp later
  -- The state of the parent is in the epoch right before that of the block.
  have start : signed.message.slot.toNat =
      signed.message.slot.toNat / preset.SLOTS_PER_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat := by
    have zero := congrArg UInt64.toNat first
    rw [UInt64.toNat_mod] at zero
    exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero zero)).symm
  simp only [computeEpochAtSlot, UInt64.toNat_div] at near
  have below : pre.slot.toNat / preset.SLOTS_PER_EPOCH.toNat <
      signed.message.slot.toNat / preset.SLOTS_PER_EPOCH.toNat :=
    (Nat.div_lt_iff_lt_mul positive).mpr (start ▸ laterNat)
  have above := Nat.div_le_div_right (c := preset.SLOTS_PER_EPOCH.toNat) low
  have epoch : (getCurrentEpoch pre).toNat + 1 =
      signed.message.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    rw [getCurrentEpoch_toNat]
    omega
  -- The store recorded the pull-up of the parent, unless the parent is the anchor block.
  have recorded := reached.reachable.unrealizedJustification_isSome
    (root := signed.message.parentRoot)
    (Std.TreeMap.contains_eq_isSome_getElem?.trans (by simp [parentFound]))
  obtain ⟨checkpoint, checkpointFound⟩ := Option.isSome_iff_exists.mp recorded
  refine checkpoints_of_le current run ?_ ?_ <;> rw [stateEq]
  all_goals
    rcases reached.reachable.unrealizedJustification_origin checkpointFound with
      ⟨-, -, stored⟩ | ⟨-, state, pulled, stored, pulledOk, -⟩
  -- On the anchor state, the invariant bounds both epochs by the anchor epoch.
  case refine_1.inl | refine_2.inl =>
    rw [preFound, Option.some.injEq] at stored
    subst stored
    have holds := (processSlots_invariant invariant blockRun.advancedOk).1
    have settled := UInt64.le_iff_toNat_le.mp holds.settled
    rw [getPreviousEpoch_toNat, getCurrentEpoch_toNat, midSlot, ← epoch, Nat.add_sub_cancel]
      at settled
    have settled := UInt64.le_trans (UInt64.le_iff_toNat_le.mpr settled)
      reached.reachable.anchor_le_finalized
    first
    | rw [frame.currentJustified]
      exact UInt64.le_trans settled (reached.reachable.ordered invariant).1.1
    | rw [frame.finalized]
      exact UInt64.le_trans (finalized_le_currentJustified holds.ordered) settled
  -- Otherwise the epoch step gives the checkpoints of the pull-up.
  --
  -- The checkpoint epochs of the store have already reached or passed those of the pull-up.
  all_goals
    rw [preFound, Option.some.injEq] at stored
    subst stored
    have room := signed.message.slot.toNat_lt
    have small := Nat.div_le_self signed.message.slot.toNat preset.SLOTS_PER_EPOCH.toNat
    have next : (getCurrentEpoch pre + 1).toNat =
        signed.message.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega), epoch]
    have startOk : computeStartSlotAtEpoch preset (getCurrentEpoch pre + 1) =
        .ok signed.message.slot :=
      computeStartSlotAtEpoch_ok_iff.mpr ⟨by rw [next, ← start]; exact room, by
        rw [next]; exact start⟩
    have crossed := processSlots_checkpoints_eq_of_justification window pulledOk startOk
      blockRun.advancedOk
    have earlier : computeEpochAtSlot preset parent.slot <
        computeEpochAtSlot preset signed.message.slot := by
      simp only [UInt64.lt_iff_toNat_lt, computeEpochAtSlot, UInt64.toNat_div]
      omega
  · rw [frame.currentJustified, crossed.1]
    exact reached.forwardReachable.justified_le_of_pulledUp invariant positive slots current
      parentFound preFound pulledOk earlier
  · rw [frame.finalized, crossed.2.2.1]
    exact reached.forwardReachable.finalized_le_of_pulledUp invariant current parentFound
      preFound pulledOk earlier

/-- A timely block on the parent of a head of the slot before takes the boost. -/
private theorem boosted_of_reorg {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork} {head : ForkChoiceNode}
    {headBlock parent : BeaconBlock preset fork}
    -- The proposer shuffling of an epoch is fixed at least one epoch ahead.
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The head of the store is `head`.
    (headOk : store.getHead config = .ok head)
    -- Its block is `headBlock`.
    (headFound : store.blocks[head.root]? = some headBlock)
    -- The head and the new block name one parent.
    (sibling : headBlock.parentRoot = signed.message.parentRoot)
    -- The store holds that parent.
    (parentFound : store.blocks[signed.message.parentRoot]? = some parent)
    -- The parent is at an earlier slot than the head.
    (headLower : parent.slot < headBlock.slot)
    -- The head is one slot before the new block.
    (headNext : headBlock.slot.toNat + 1 = signed.message.slot.toNat)
    -- No block holds the boost.
    (unboosted : store.proposerBoostRoot = Vector.replicate 32 0)
    -- The store does not hold the new block.
    (fresh : store.blocks[blockRoot]? = none)
    -- No held block names the new one as parent.
    (leaf : ∀ (child : Root) (block : BeaconBlock preset fork), store.blocks[child]? = some block →
      block.parentRoot ≠ blockRoot)
    -- The handler adds the block and gives `after`.
    (took : store.addBlock config checks sources signed blockRoot = .ok after)
    -- The new store records the block as timely.
    (timely : after.blockTimeliness[blockRoot]? = some true) :
    -- The new store boosts the block.
    after.proposerBoostRoot = blockRoot := by
  -- So the clock was in the slot of the block, before the attestation deadline.
  obtain ⟨_, _, _, current, into, dueOk, recorded⟩ := addBlock_blockTimeliness took
  obtain ⟨rfl, early⟩ := of_decide_eq_true (Option.some.inj (recorded.symm.trans timely))
  obtain ⟨run⟩ := addBlock_run took
  obtain ⟨-, blocks, -, clock, -⟩ := recordBlockTimeliness_frame run.recordedOk
  have blocks : run.recorded.blocks = store.blocks.insert blockRoot signed.message := by
    rw [blocks, run.votedEq]
  have clock : SameClock store run.recorded := by
    rw [run.votedEq] at clock
    exact clock
  -- The handler read the dependent root of the head in the store with the new block.
  obtain ⟨_, epoch, dependent, _, -, epochOk, headRead, -, -⟩ :=
    updateProposerBoostRoot_eq_ok_iff.mp run.boostedOk
  have epochEq : epoch = computeEpochAtSlot preset signed.message.slot := by
    rw [getCurrentStoreEpoch, clock.getCurrentSlot, current] at epochOk
    exact (Except.ok.inj epochOk).symm
  have headEq : run.head = head := Except.ok.inj (run.headOk.symm.trans headOk)
  rw [epochEq, headEq] at headRead
  unfold getShufflingDependentRoot at headRead
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at headRead
  obtain ⟨slot, slotOk, headNode, headWalk, rfl⟩ := headRead
  -- That walk never meets the new block, so the store before gives the same root.
  have headWalk : store.getAncestor { root := head.root } slot = .ok headNode := by
    refine getAncestor_of_parent_chain (fun r b c found held => ?_)
      (fun r b p _ parentOf _ held => ?_) ⟨_, headFound⟩ headWalk
    · rw [blocks, getElem?_insert_root] at found
      split at found
      · rename_i same
        rw [← same, fresh] at held
        cases held
      · exact Option.some.inj (found.symm.trans held)
    · rw [blocks, getElem?_insert_root] at parentOf
      split at parentOf
      · rename_i same
        exact absurd same.symm (leaf r b held)
      · exact parentOf
  -- The head is above the dependent slot, so its parent has the same dependent root.
  have lookaheadBelow : (Uint64.saturatingSub (computeEpochAtSlot preset signed.message.slot)
      preset.MIN_SEED_LOOKAHEAD).toNat ≤ (computeEpochAtSlot preset headBlock.slot).toNat := by
    have step : (computeEpochAtSlot preset signed.message.slot).toNat ≤
        (computeEpochAtSlot preset headBlock.slot).toNat + 1 := by
      simp only [computeEpochAtSlot, UInt64.toNat_div, ← headNext]
      rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | pos
      · simp [zero]
      · rw [← Nat.add_div_right _ pos]
        exact Nat.div_le_div_right (by omega)
    rw [Uint64.toNat_saturatingSub]
    omega
  have low : slot < headBlock.slot :=
    dependentSlot_lt (UInt64.lt_of_le_of_lt (UInt64.zero_le (a := parent.slot)) headLower)
      lookaheadBelow (mapError_ok_iff.mp slotOk)
  have step := getAncestor_step (node := ⟨head.root, .pending⟩) headFound
    (UInt64.not_le.mpr low) (sibling ▸ parentFound) headLower
  have roots := getAncestor_root (store := store)
    ⟨headBlock.parentRoot, parentPayloadStatus headBlock parent⟩ .pending slot
  rw [← step, headWalk, sibling] at roots
  have headBelow : headBlock.slot < signed.message.slot := by
    rw [UInt64.lt_iff_toNat_lt]
    omega
  refine addBlock_proposerBoostRoot (dependent := headNode.root) unboosted current into dueOk early
    headOk ?_ ?_ fresh parentFound (UInt64.lt_trans headLower headBelow) took
  · simp [getShufflingDependentRoot, slotOk, headWalk, bind, Except.bind, pure, Except.pure]
  · cases parentWalk : store.getAncestor ⟨signed.message.parentRoot, .pending⟩ slot with
    | error e => simp [parentWalk, Functor.map, Except.map] at roots
    | ok node =>
      simp only [parentWalk, Functor.map, Except.map, Except.ok.injEq] at roots
      simp [getShufflingDependentRoot, slotOk, parentWalk, roots, bind, Except.bind, pure,
        Except.pure]

/-- A greater share of the weight of a committee is at least a smaller share. -/
private theorem calculateCommitteeFraction_mono {state : BeaconState preset fork}
    {low high lowShare highShare : UInt64} (le : low ≤ high)
    (lowOk : calculateCommitteeFraction state low = .ok lowShare)
    (highOk : calculateCommitteeFraction state high = .ok highShare) :
    lowShare.toNat ≤ highShare.toNat := by
  simp only [calculateCommitteeFraction, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
    at lowOk highOk
  obtain ⟨total, totalOk, weight, weightOk, low', lowMul, rfl⟩ := lowOk
  obtain ⟨total', totalOk', weight', weightOk', high', highMul, rfl⟩ := highOk
  rw [totalOk, Except.ok.injEq] at totalOk'
  subst totalOk'
  rw [weightOk, Except.ok.injEq] at weightOk'
  subst weightOk'
  rw [UInt64.toNat_div, UInt64.toNat_div,
    (Uint64.mulChecked_ok_iff.mp (mapError_ok_iff.mp lowMul)).2,
    (Uint64.mulChecked_ok_iff.mp (mapError_ok_iff.mp highMul)).2]
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (UInt64.le_iff_toNat_le.mp le))

/-- Before Gloas, a head after the block of a proposer that re-orgs the old head is that block.

The rule replaces a weak head of the slot before, and the new block builds on its parent.

The block must be timely and viable, and must move neither checkpoint.

It compares the store before the block with the store after it, where it assumes a head.
-/
theorem getHead_eq_of_getProposerHead {store after : Store preset fork}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork}
    {head chosen next : ForkChoiceNode} {blockRoot : Root}
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The proposer shuffling of an epoch is fixed at least one epoch ahead.
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The weight that makes a head weak is at most the boost.
    (percent : config.REORG_HEAD_WEIGHT_THRESHOLD ≤ config.PROPOSER_SCORE_BOOST)
    -- The head of the store is `head`.
    (headOk : store.getHead config = .ok head)
    -- At the slot of the new block, the proposer builds on `chosen`.
    (chosenOk : store.getProposerHead config head signed.message.slot = .ok chosen)
    -- That is not the head, so the rule re-orgs it.
    (reorg : chosen ≠ head)
    -- The new block builds on that choice.
    (builds : signed.message.parentRoot = chosen.root)
    -- No block holds the boost.
    (unboosted : store.proposerBoostRoot = Vector.replicate 32 0)
    -- The root of the new block is `blockRoot`.
    (rooted : SszType.hashTreeRoot signed.message = .ok blockRoot)
    -- The store does not hold it.
    (fresh : store.blocks[blockRoot]? = none)
    -- An assumption on roots: that root is not the zero root, which stands for no boosted block.
    (nonzero : blockRoot ≠ Vector.replicate 32 0)
    -- The store takes the new block and becomes `after`.
    (added : store.onBlock config checks sources signed = .ok after)
    -- The new store records the block as timely, so it came in its slot, before the deadline.
    (timely : after.blockTimeliness[blockRoot]? = some true)
    -- Each known parent sits at an earlier slot than its child.
    (lower : after.ParentsBelow)
    -- No held block names the new one as parent.
    (leaf : ∀ (child : Root) (block : BeaconBlock preset fork), store.blocks[child]? = some block →
      block.parentRoot ≠ blockRoot)
    -- The new block does not move the justified checkpoint of the store.
    (justified : after.justifiedCheckpoint = store.justifiedCheckpoint)
    -- It does not move the finalized checkpoint either.
    (finalized : after.finalizedCheckpoint = store.finalizedCheckpoint)
    -- The new block is among the viable nodes.
    (viable : ∃ nodes, after.getFilteredNodeTree config = .ok nodes ∧
      { root := blockRoot } ∈ nodes)
    -- The head of the store after the block is `next`.
    (nextOk : after.getHead config = .ok next) :
    -- That head is the new block.
    next = { root := blockRoot } := by
  obtain ⟨nodes, tree, viable⟩ := viable
  have new : ¬ store.blocks.contains blockRoot := by
    rw [Std.TreeMap.contains_eq_isSome_getElem?, fresh]
    simp
  obtain ⟨run⟩ := onBlock_run rooted new added
  -- The rule replaced a weak head of the slot before.
  obtain ⟨headBlock, parent, headFound, parentFound, choice, headNext, weakOk⟩ :=
    weak_head_of_reorg chosenOk reorg
  have sibling : headBlock.parentRoot = signed.message.parentRoot := (builds.trans choice).symm
  rw [sibling] at parentFound
  have blocks := run.blocks
  have keeps {r : Root} {b : BeaconBlock preset fork} :
      store.blocks[r]? = some b → after.blocks[r]? = some b := onBlock_blocks_of_found added
  have lowerS : store.ParentsBelow := lower.mono fun _ _ => keeps
  have blockHeld : after.blocks[blockRoot]? = some signed.message := by
    rw [blocks, getElem?_insert_root]; simp
  have leaf' : ∀ (child : Root) (block : BeaconBlock preset fork),
      after.blocks[child]? = some block → block.parentRoot ≠ blockRoot := by
    intro child block held
    rw [blocks, getElem?_insert_root] at held
    split at held
    · -- The parent of the new block is known, and the block itself was not.
      rw [← Option.some.inj held]
      intro same
      rw [same, fresh] at parentFound
      cases parentFound
    · exact leaf child block held
  -- So the new block takes the boost.
  have boosted := boosted_of_reorg minLookahead headOk headFound sibling parentFound
    (lowerS _ _ _ headFound (sibling ▸ parentFound)) headNext unboosted fresh leaf
    (onBlock_addBlock rooted new added) timely
  -- The votes and the justified state are those of the store before.
  obtain ⟨justifiedState, threshold, _, _, votes, committees, stateOk, thresholdOk, -, -, votesOk,
    -, -, -, light⟩ := isHeadWeak_ok_iff.mp weakOk
  have light := of_decide_eq_true light.symm
  have stateOk' : after.checkpointState after.justifiedCheckpoint = .ok justifiedState := by
    rw [checkpointState_ok_iff, justified, (onBlock_checkpointStates_latestMessages added).1]
    exact stateOk
  have latest : after.latestVote = store.latestVote := by
    funext index
    simp only [latestVote, onBlock_equivocatingIndices added,
      (onBlock_checkpointStates_latestMessages added).2]
  obtain ⟨nodesS, treeS⟩ : ∃ nodesS, store.getFilteredNodeTree config = .ok nodesS := by
    unfold getHead at headOk
    obtain ⟨nodesS, treeS, -⟩ := bind_ok_iff.mp headOk
    exact ⟨nodesS, treeS⟩
  have modelS := getHead_eq_ghost lowerS before unboosted (checkpointState_ok_iff.mpr stateOk)
    treeS headOk
  have model := getHead_eq_ghost_withBoost lower before stateOk' tree nextOk
  have boostedRoot : after.boostedRoot = some (some blockRoot) := by
    simp [Store.boostedRoot, boosted, nonzero]
  rw [boostedRoot, justified] at model
  -- The justified block is known, so it is not the new block, which descends from it.
  obtain ⟨start, startFound⟩ := filterNodeTree_known treeS
  have justifiedAbove : (blockTree lower).Ancestor (some store.justifiedCheckpoint.root)
      (some blockRoot) :=
    justified ▸ (filterNodeTree_ancestor (lower := lower) before tree _ viable).1
  have notStart : some store.justifiedCheckpoint.root ≠ some blockRoot := by
    intro same
    rw [Option.some.inj same, fresh] at startFound
    cases startFound
  have inView : some blockRoot ∈ (view lower nodes).blocks := by
    simp only [view, View.mem_ofBlocks, List.mem_toFinset, List.mem_map]
    exact ⟨_, ⟨_, viable, rfl⟩, .refl _⟩
  -- The head weighs less than the boost.
  have heavy : votes.toNat < after.boostScore config := by
    obtain ⟨nodes', tree', weighs⟩ := (getHead_ok_iff_of_lt_gloas before).mp ⟨_, nextOk⟩
    rw [tree, Except.ok.injEq] at tree'
    subst tree'
    -- The justified block has a child towards the new block, and that child has a weight.
    obtain ⟨c, child, towards⟩ := justifiedAbove.exists_child notStart
    obtain ⟨rc, rfl⟩ := Option.ne_none_iff_exists'.mp child.1
    obtain ⟨n, nMem, same⟩ := (filterNodeTree_ancestor (lower := lower) before tree _ viable).2
      (some rc) (justified ▸ child.ancestor) towards
    cases same
    obtain ⟨block, found, up⟩ := blockTree_isChild_iff.mp child
    obtain ⟨_, _, -, -, reads⟩ := (getWeight_ok_iff_of_lt_gloas before).mp
      (weighs n nMem block found (justified ▸ up))
    obtain ⟨d, checked, scored⟩ := reads (boosted ▸ nonzero)
    have pending : n.payloadStatus = .pending := by
      rcases (filterNodeTree_parent before rfl tree n nMem).2 with rfl | ⟨pending, -⟩
      · rfl
      · exact pending
    rw [boosted] at checked
    obtain ⟨score, scoreOk, -⟩ :=
      scored ((isAncestor_iff (lower := lower) found pending checked).mpr towards)
    have boostEq : after.boostScore config = score.toNat := by
      simp [boostScore, boosted, nonzero, scoreOk]
    rw [boostEq]
    simp only [getProposerScore, stateOk', bind, Except.bind] at scoreOk
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) light)
      (calculateCommitteeFraction_mono percent thresholdOk scoreOk)
  -- The votes for a block weigh the same in both trees, unless the new block descends from it.
  have votesEq : (view lower nodes).latest = (view lowerS nodesS).latest := by
    simp only [view, View.ofBlocks, latest]
  have more (r : Root) : weight (voters justifiedState) (balanceAt justifiedState)
        (view lowerS nodesS) (some r) ≤
      weight (voters justifiedState) (balanceAt justifiedState) (view lower nodes) (some r) :=
    weight_le_of_votes fun v m hm up => ⟨m, votesEq ▸ hm, ancestor_insert blocks fresh up⟩
  have fewer (r : Root) (off : ¬ (blockTree lower).Ancestor (some r) (some blockRoot)) :
      weight (voters justifiedState) (balanceAt justifiedState) (view lower nodes) (some r) ≤
        weight (voters justifiedState) (balanceAt justifiedState) (view lowerS nodesS) (some r) :=
    weight_le_of_votes fun v m hm up => ⟨m, votesEq ▸ hm, ancestor_of_insert blocks up off⟩
  -- The parent of the head and of the new block.
  have headStep : (blockTree lowerS).parent (some head.root) =
      some signed.message.parentRoot := by rw [blockTree_parent_of headFound, sibling]
  have blockStep : (blockTree lower).parent (some blockRoot) =
      some signed.message.parentRoot := blockTree_parent_of blockHeld
  have startAbove : (blockTree lower).Ancestor (some store.justifiedCheckpoint.root)
      (some signed.message.parentRoot) :=
    blockStep ▸ justifiedAbove.eq_or_parent.resolve_left notStart
  -- Before the block, each child on the way to the head was at least as heavy as its siblings.
  have wasHeavier (c : Option Root)
      (below : (blockTree lowerS).Ancestor (some store.justifiedCheckpoint.root) c)
      (ne : c ≠ some store.justifiedCheckpoint.root)
      (up : (blockTree lowerS).Ancestor c (some head.root)) :=
    weight_le_of_ancestor_ghost below ne (modelS ▸ up)
  have parentKnown : some signed.message.parentRoot ≠ some blockRoot := by
    intro same
    rw [Option.some.inj same, fresh] at parentFound
    cases parentFound
  -- With the block, each child on the way to the block outweighs its siblings.
  have way := ancestor_ghost_of_heavier (root := rootValue)
    (V := (voters justifiedState).insertNone)
    (w := boostStake (balanceAt justifiedState) (after.boostScore config))
    (G := (view lower nodes).withBoost (some (some blockRoot))) inView justifiedAbove
    fun c below up ne c' sibling' ne' => by
      have isChild := below.isChild_parent ne
      obtain ⟨inBlocks', isChild'⟩ := mem_children.mp sibling'
      obtain ⟨rc, rfl⟩ := Option.ne_none_iff_exists'.mp isChild.1
      obtain ⟨rc', rfl⟩ := Option.ne_none_iff_exists'.mp isChild'.1
      have off : ¬ (blockTree lower).Ancestor (some rc') (some blockRoot) :=
        fun up' => isChild.disjoint isChild' ne'.symm up up'
      rw [weight_withBoost, weight_withBoost, ite_eq_right fun ⟨m, hm, up'⟩ =>
        off (Option.some.inj hm ▸ up'), ite_eq_left ⟨_, rfl, up⟩, Nat.add_zero]
      refine Nat.lt_of_le_of_lt (fewer rc' off) ?_
      -- The sibling was viable before the block too.
      have old : ¬ blockRoot = rc' := fun same => off (same ▸ .refl _)
      have parentAbove := (below.eq_or_parent.resolve_left ne.symm)
      obtain ⟨rp, parentIs⟩ : ∃ rp, (blockTree lower).parent (some rc) = some rp := by
        refine Option.ne_none_iff_exists'.mp fun root => ?_
        rw [root] at parentAbove
        cases parentAbove.eq_genesis
      rw [parentIs] at isChild' parentAbove
      obtain ⟨block', held', parent'⟩ := blockTree_isChild_iff.mp isChild'
      have heldS : store.blocks[rc']? = some block' := by
        rw [blocks, getElem?_insert_root] at held'
        simpa only [old, ↓reduceIte] using held'
      obtain ⟨held, childrenOk⟩ :
          ∃ children, after.getNodeChildren { root := rp } = .ok children := by
        have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
        simp only [getNodeChildren, later, false_and, ↓reduceDIte, ↓reduceIte, pure, Except.pure,
          Except.ok.injEq, exists_eq']
      have viable' := (List.mem_filter.mp ((mem_children_view (lower := lower) (root := rc') before
        tree (justified ▸ parentAbove) childrenOk).mp
          (mem_children.mpr ⟨inBlocks', isChild'⟩))).2
      have tree' : after.filterNodeTree config { root := store.justifiedCheckpoint.root } =
          .ok nodes := by
        rw [← justified]
        exact tree
      have viableS : ({ root := rc' } : ForkChoiceNode) ∈ nodesS :=
        mem_filterNodeTree_insert (lower := lower) (lowerS := lowerS) run before fresh justified
          finalized leaf' treeS tree' (by simpa using viable') off
      have siblingS {p : Option Root} (same : p = some rp) :
          some rc' ∈ children (view lowerS nodesS) p := by
        subst same
        refine mem_children.mpr ⟨?_, blockTree_isChild_iff.mpr ⟨block', heldS, parent'⟩⟩
        simp only [view, View.mem_ofBlocks, List.mem_toFinset, List.mem_map]
        exact ⟨_, ⟨_, viableS, rfl⟩, .refl _⟩
      by_cases atBlock : some rc = some blockRoot
      · -- At the parent, a sibling was at most as heavy as the head, which is weak.
        rw [atBlock, blockStep, Option.some.injEq] at parentIs
        have headScore := getAttestationScore_eq_weight (lower := lowerS)
          (node := { root := head.root }) before headFound rfl nodesS votesOk
        have headNe : some head.root ≠ some store.justifiedCheckpoint.root := by
          intro same
          have child : (blockTree lower).IsChild (some head.root)
              (some signed.message.parentRoot) :=
            blockTree_isChild_iff.mpr ⟨headBlock, keeps headFound, sibling⟩
          exact child.ne (child.ancestor.antisymm (same ▸ startAbove)).symm
        have le := wasHeavier _ (modelS ▸ ancestor_ghost ..) headNe (.refl _) _
          (siblingS (headStep.trans (congrArg some parentIs)))
        exact Nat.lt_of_le_of_lt (headScore ▸ le) (Nat.lt_of_lt_of_le heavy (Nat.le_add_left _ _))
      · -- Higher up, the child was at least as heavy, and it gains the boost.
        have notBelow : ¬ (blockTree lower).Ancestor (some blockRoot) (some rc) :=
          fun down => atBlock (up.antisymm down)
        have upParent := up.eq_or_parent.resolve_left atBlock
        rw [blockStep] at upParent
        have parentOff : ¬ (blockTree lower).Ancestor (some blockRoot)
            (some signed.message.parentRoot) := fun down =>
          parentKnown (BlockTree.Ancestor.antisymm ⟨1, blockStep⟩ down)
        have upHead : (blockTree lowerS).Ancestor (some rc) (some head.root) :=
          (ancestor_of_insert_of_not_below blocks upParent parentOff).trans ⟨1, headStep⟩
        have le := wasHeavier _ (ancestor_of_insert_of_not_below blocks below notBelow) ne upHead _
          (siblingS ((blockTree_parent_insert (lower := lower) blocks atBlock).symm.trans parentIs))
        have := more rc
        omega
  rw [model] at way
  have sameRoot := eq_of_ancestor_of_leaf lower leaf' way
  have pending := getHead_pending before nextOk
  obtain ⟨nextRoot, status⟩ := next
  simp only at sameRoot pending
  rw [sameRoot, pending]

/-- Before Gloas, the block of a proposer that re-orgs a weak head becomes the head of its store.

The handlers build the store from an anchor, and the block handler records the block as timely.

The block must be viable, and the theorem takes that as given.

Take a block at the first slot of an epoch, on a parent before the previous epoch.

The theorem also takes as given that such a block moves neither checkpoint.

With two slots or more in an epoch, only the case of an equivocating proposer has such a parent.
-/
theorem ForwardReachableWith.getHead_eq_of_getProposerHead {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork} {head chosen : ForkChoiceNode}
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The proposer shuffling of an epoch is fixed at least one epoch ahead.
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The weight that makes a head weak is at most the boost.
    (percent : config.REORG_HEAD_WEIGHT_THRESHOLD ≤ config.PROPOSER_SCORE_BOOST)
    -- The boost fits 64 bits for an active stake up to `2 * 10^17` Gwei.
    (fits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    -- The block roots of the history cover two epochs, as both presets do.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The anchor state keeps the invariant.
    (invariant : Invariant anchorState)
    -- The anchor block is no later than its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The handlers build the store from the anchor, never setting its time back.
    (reached : ForwardReachableWith config checks anchorState anchorBlock store)
    -- The head of the store is `head`.
    (headOk : store.getHead config = .ok head)
    -- At the slot of the new block, the proposer builds on `chosen`.
    (chosenOk : store.getProposerHead config head signed.message.slot = .ok chosen)
    -- That is not the head, so the rule re-orgs it.
    (reorg : chosen ≠ head)
    -- The new block builds on that choice.
    (builds : signed.message.parentRoot = chosen.root)
    -- No block holds the boost.
    (unboosted : store.proposerBoostRoot = Vector.replicate 32 0)
    -- The root of the new block is `blockRoot`.
    (rooted : SszType.hashTreeRoot signed.message = .ok blockRoot)
    -- The store does not hold it.
    (fresh : store.blocks[blockRoot]? = none)
    -- An assumption on roots: that root is not the zero root, which stands for no boosted block.
    (nonzero : blockRoot ≠ Vector.replicate 32 0)
    -- The store takes the new block and becomes `after`.
    (added : store.onBlock config checks sources signed = .ok after)
    -- The new store records the block as timely, so it came in its slot, before the deadline.
    (timely : after.blockTimeliness[blockRoot]? = some true)
    -- An assumption on roots: the parent root of the anchor block names no held block.
    (unknown : after.blocks[anchorBlock.parentRoot]? = none)
    -- The active stake of the justified state is at most the cap.
    (bounded : ∀ state, store.checkpointState store.justifiedCheckpoint = .ok state →
      stake (fun v => balanceAt state v.toNat)
        (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤ 2 * 10 ^ 17)
    -- At the first slot of an epoch, take a parent before the previous epoch.
    (boundary : signed.message.slot % preset.SLOTS_PER_EPOCH = 0 → ∀ parent,
      store.blocks[signed.message.parentRoot]? = some parent →
      (computeEpochAtSlot preset parent.slot).toNat + 1 <
        (computeEpochAtSlot preset signed.message.slot).toNat →
      -- Then the block moves neither checkpoint.
      after.justifiedCheckpoint = store.justifiedCheckpoint ∧
        after.finalizedCheckpoint = store.finalizedCheckpoint)
    -- The new block is among the viable nodes.
    (viable : ∃ nodes, after.getFilteredNodeTree config = .ok nodes ∧
      { root := blockRoot } ∈ nodes) :
    -- The head of the store after the block is the new block.
    after.getHead config = .ok { root := blockRoot } := by
  have new : ¬ store.blocks.contains blockRoot := by
    rw [Std.TreeMap.contains_eq_isSome_getElem?, fresh]
    simp
  obtain ⟨run⟩ := onBlock_run rooted new added
  have reachedAfter := reached.block added
  have lower := reachedAfter.reachable.parentsBelow anchorSlot unknown
  have keeps {r : Root} {b : BeaconBlock preset fork} :
      store.blocks[r]? = some b → after.blocks[r]? = some b := onBlock_blocks_of_found added
  have held : after.blocks[blockRoot]? = some signed.message := by simp [run.blocks]
  -- The record of the block as timely puts the clock in its slot.
  have current : store.getCurrentSlot config = .ok signed.message.slot := by
    obtain ⟨_, _, _, currentOk, -, -, recorded⟩ :=
      addBlock_blockTimeliness (onBlock_addBlock rooted new added)
    obtain ⟨same, -⟩ := of_decide_eq_true (Option.some.inj (recorded.symm.trans timely))
    exact same ▸ currentOk
  -- No held block builds on a block of the current slot.
  have leaf := reachedAfter.forwardReachable.not_parentRoot_of_current (slotDuration_pos current)
    anchorSlot lower held
    ((onBlock_sameClock added).getCurrentSlot.trans current)
  -- The replaced head is one slot before the block, on the same parent.
  obtain ⟨headBlock, parent, headFound, parentFound, choice, headNext, weakOk⟩ :=
    weak_head_of_reorg chosenOk reorg
  have sibling : headBlock.parentRoot = signed.message.parentRoot := (builds.trans choice).symm
  have checkpoints : after.justifiedCheckpoint = store.justifiedCheckpoint ∧
      after.finalizedCheckpoint = store.finalizedCheckpoint := by
    by_cases first : signed.message.slot % preset.SLOTS_PER_EPOCH = 0
    · -- At the first slot, the parent is in the previous epoch, or `boundary` covers the block.
      by_cases near : (computeEpochAtSlot preset signed.message.slot).toNat ≤
          (computeEpochAtSlot preset parent.slot).toNat + 1
      · exact checkpoints_of_boundary window invariant anchorSlot reached (sibling ▸ parentFound)
          first near current run
      · exact boundary first parent (sibling ▸ parentFound) (Nat.lt_of_not_le near)
    -- Inside an epoch, the slot before is in the same epoch.
    have inside : ¬ preset.SLOTS_PER_EPOCH.toNat ∣ headBlock.slot.toNat + 1 := by
      rw [headNext]
      intro divides
      exact first (UInt64.toNat_inj.mp (by
        simpa [UInt64.toNat_mod] using Nat.mod_eq_zero_of_dvd divides))
    refine checkpoints_of_sibling invariant reached ?_ (sibling ▸ parentFound) headFound sibling
      (UInt64.lt_iff_toNat_lt.mpr (by omega)) (UInt64.toNat_inj.mp ?_) current run
    · cases known : store.blocks[anchorBlock.parentRoot]? with
      | none => rfl
      | some block =>
        rw [keeps known] at unknown
        cases unknown
    · simp only [computeEpochAtSlot, UInt64.toNat_div, ← headNext, Nat.succ_div, inside,
        ↓reduceIte, Nat.add_zero]
  -- The weak-head test read the justified state, so the store after the block has a head.
  obtain ⟨state, _, _, _, _, _, stateOk, -⟩ := isHeadWeak_ok_iff.mp weakOk
  have stateOk' : after.checkpointState after.justifiedCheckpoint = .ok state := by
    rw [checkpointState_ok_iff, checkpoints.1,
      (onBlock_checkpointStates_latestMessages added).1]
    exact stateOk
  obtain ⟨nodes, tree, member⟩ := viable
  obtain ⟨next, nextOk⟩ := getHead_exists before reachedAfter.forwardReachable anchorSlot unknown
    preset.slotsPerEpoch_toNat_pos fits tree stateOk'
    (bounded state (checkpointState_ok_iff.mpr stateOk))
  rw [nextOk, Store.getHead_eq_of_getProposerHead before minLookahead percent headOk chosenOk reorg
    builds unboosted rooted fresh nonzero added timely lower
    (fun child block found => leaf child block (keeps found)) checkpoints.1 checkpoints.2
    ⟨nodes, tree, member⟩ nextOk]

end EthLib.Consensus.Store

namespace EthLib.Consensus.Models.Network

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- Before Gloas, an honest validator that re-orgs a weak head has its own block as the head.

It sends the block when the clock of its store is at the start of the slot of the block.

The next event adds the same block message to its store.

The theorem does not ask that the store names the validator as the proposer of the slot.
-/
theorem getHead_eq_of_reorg_proposal
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The proposer shuffling of an epoch is fixed at least one epoch ahead.
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The attestation deadline is after the start of a slot.
    (duePositive : ∀ due, getAttestationDueMs config fork = .ok due → 0 < due)
    -- The weight that makes a head weak is at most the boost.
    (percent : config.REORG_HEAD_WEIGHT_THRESHOLD ≤ config.PROPOSER_SCORE_BOOST)
    -- The boost fits 64 bits for an active stake up to `2 * 10^17` Gwei.
    (fits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    -- The block roots of the history cover two epochs, as both presets do.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The anchor state keeps the invariant.
    (invariant : Invariant anchorState)
    -- The anchor block is no later than its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The validator `v` is honest.
    {v : ValidatorIndex} (honest : v ∈ J)
    -- The handlers build its first store from the anchor, never setting its time back.
    (start : Store.ForwardReachableWith config checks anchorState anchorBlock (e.start v))
    {n : ℕ} {signed : SignedBeaconBlock preset fork}
    -- At event `n`, it sends the block.
    (sends : e.events n = .send v (.block signed)) {begin : UInt64}
    -- The slot of the block starts at the time `begin`, by the genesis time of its store.
    (beginOk : computeTimeAtSlotMs config ((e.world n).state v).genesisTimeMs signed.message.slot =
      .ok begin)
    -- The clock of that store is at that time.
    (clock : ((e.world n).state v).timeMs = begin)
    -- The store holds no block of the slot yet.
    (alone : ∀ (other : Root) (block : BeaconBlock preset fork),
      ((e.world n).state v).blocks[other]? = some block → block.slot ≠ signed.message.slot)
    {head chosen : ForkChoiceNode}
    -- Its head is `head`.
    (headOk : ((e.world n).state v).getHead config = .ok head)
    -- The rule tells it to build on `chosen`.
    (chosenOk : ((e.world n).state v).getProposerHead config head signed.message.slot =
      .ok chosen)
    -- That is not the head.
    (reorg : chosen ≠ head)
    -- The block builds on that choice.
    (builds : signed.message.parentRoot = chosen.root) {root : Root}
    -- The next event adds the message of the block to that store, under `root`.
    (taken : ((e.world (n + 2)).state v).blocks[root]? = some signed.message)
    -- An assumption on roots: the root is not 32 zero bytes, the value that means no boost.
    (nonzero : root ≠ Vector.replicate 32 0)
    -- An assumption on roots: no block that the store holds has the parent root of the anchor.
    (unknown : ((e.world (n + 2)).state v).blocks[anchorBlock.parentRoot]? = none)
    -- The active stake of the justified state is at most the cap.
    (bounded : ∀ state, ((e.world n).state v).checkpointState
        ((e.world n).state v).justifiedCheckpoint = .ok state →
      stake (fun u => balanceAt state u.toNat)
        (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤ 2 * 10 ^ 17)
    -- At the first slot of an epoch, take a parent before the previous epoch.
    (boundary : signed.message.slot % preset.SLOTS_PER_EPOCH = 0 → ∀ parent,
      ((e.world n).state v).blocks[signed.message.parentRoot]? = some parent →
      (computeEpochAtSlot preset parent.slot).toNat + 1 <
        (computeEpochAtSlot preset signed.message.slot).toNat →
      -- Then the block moves neither checkpoint.
      ((e.world (n + 2)).state v).justifiedCheckpoint =
          ((e.world n).state v).justifiedCheckpoint ∧
        ((e.world (n + 2)).state v).finalizedCheckpoint =
          ((e.world n).state v).finalizedCheckpoint)
    -- The block is among the viable nodes.
    (viable : ∃ nodes, ((e.world (n + 2)).state v).getFilteredNodeTree config = .ok nodes ∧
      { root } ∈ nodes) :
    -- The head of the store after that event is the block.
    ((e.world (n + 2)).state v).getHead config = .ok { root } := by
  have reached : Store.ForwardReachableWith config checks anchorState anchorBlock
      ((e.world n).state v) :=
    e.state_induction (I := fun u store => u = v →
        Store.ForwardReachableWith config checks anchorState anchorBlock store)
      (fun _ _ same => same ▸ start)
      (fun _ _ _ _ _ _ reached moved same => moved.forwardReachableWith (reached same)) n v honest
      rfl
  -- The store held no block at the root, since it would be a block of the slot.
  have fresh : ((e.world n).state v).blocks[root]? = none := by
    cases held : ((e.world n).state v).blocks[root]? with
    | none => rfl
    | some block =>
      have kept := e.blocks_of_le (Nat.le_add_right n 2) held
      rw [taken, Option.some.injEq] at kept
      exact absurd (kept ▸ rfl) (alone root block held)
  -- The send leaves the store as it is, so the next event is the one that adds the block.
  have sent : (e.world (n + 1)).state v = (e.world n).state v := by
    rw [e.world_succ, sends]
    rfl
  obtain ⟨other, added⟩ : ∃ other : SignedBeaconBlock preset fork,
      ((e.world n).state v).onBlock config checks sources other =
        .ok ((e.world (n + 2)).state v) := by
    rcases e.state_succ (n + 1) v with same | ⟨-, moved⟩
    · rw [same, sent, fresh] at taken
      cases taken
    rcases Handles.blocks_or_onBlock moved with same | step
    · rw [same, sent, fresh] at taken
      cases taken
    · rwa [sent] at step
  -- The handler added the message of the block, under its root.
  obtain ⟨rooted, message⟩ : SszType.hashTreeRoot other.message = .ok root ∧
      other.message = signed.message := by
    have held := taken
    rcases Store.onBlock_same_or_insert added with same | ⟨blockRoot, hashed, -, blocks, -⟩
    · rw [same, fresh] at held
      cases held
    rw [blocks, getElem?_insert_root] at held
    split at held
    · rename_i same
      exact ⟨same ▸ hashed, Option.some.inj held⟩
    · rw [fresh] at held
      cases held
  -- The handler read the current slot, which is the slot of the block at its start.
  have new : ¬ ((e.world n).state v).blocks.contains root := by
    rw [Std.TreeMap.contains_eq_isSome_getElem?, fresh]
    simp
  obtain ⟨now, time, due, nowOk, into, dueOk, recorded⟩ :=
    Store.addBlock_blockTimeliness (Store.onBlock_addBlock rooted new added)
  have current : ((e.world n).state v).getCurrentSlot config = .ok signed.message.slot := by
    unfold Store.getCurrentSlot
    rw [clock]
    exact mapError_ok_iff.mpr
      (computeSlotAtTimeMs_computeTimeAtSlotMs (Store.slotDuration_pos nowOk) beginOk)
  -- A boost would name a held block of the slot.
  have unboosted : ((e.world n).state v).proposerBoostRoot = Vector.replicate 32 0 := by
    by_contra boosted
    obtain ⟨block, held, inSlot⟩ := reached.forwardReachable.proposerBoostRoot_current boosted
    rw [current, Except.ok.injEq] at inSlot
    exact alone _ block held inSlot.symm
  -- The clock is before the deadline, so the store records the block as timely.
  have timely : ((e.world (n + 2)).state v).blockTimeliness[root]? = some true := by
    rw [current, Except.ok.injEq] at nowOk
    simp only [Store.getTimeIntoSlotMs, current, beginOk, clock, Except.mapError, bind,
      Except.bind, pure, Except.pure, UInt64.sub_self, Except.ok.injEq] at into
    rw [recorded, ← nowOk, ← into, message]
    simp [duePositive due dueOk]
  rw [← message] at chosenOk builds boundary
  exact reached.getHead_eq_of_getProposerHead before minLookahead percent fits window invariant
    anchorSlot headOk chosenOk reorg builds unboosted rooted fresh nonzero added timely
    unknown bounded boundary viable

end EthLib.Consensus.Models.Network
