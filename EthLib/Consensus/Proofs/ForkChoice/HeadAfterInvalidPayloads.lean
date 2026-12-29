module

public import EthLib.Consensus.Proofs.ForkChoice.HeadTotality
public import EthLib.Consensus.Proofs.ForkChoice.OptimisticInterleave
public import EthLib.Consensus.Proofs.ForkChoice.Supporters
import EthLib.Consensus.Proofs.ForkChoice.AttestationScores
import EthLib.Consensus.Proofs.ForkChoice.BlockStates
import EthLib.Consensus.Proofs.ForkChoice.Ghost
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import EthLib.Consensus.Proofs.BeaconApi.ValidatorDataReachable
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HonestHeads
import EthLib.Consensus.Proofs.Containers.State
import EthLib.Base.Proofs.MapM

/-!
# Proofs: fork-choice head after invalid payload removals

Any sequence of invalid-payload removals before Gloas succeeds and keeps the justified checkpoint.

Afterward, fork choice returns a held head exactly when the justified block remains in the store.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib EthLib.Consensus EthLib.Base EthLib.Base.Uint64 EthLib.Consensus.Models
open EthLib.Consensus.Store EthLib.Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {store : Store preset}

/-- Every proposer score is at most `(2^64 - 1) / 100`.

It is a 64-bit product divided by 100. -/
private theorem computeProposerScore_le {config : Config} {state : BeaconState preset fork}
    {score : Gwei}
    (computed : computeProposerScore config state = .ok score) :
    score.toNat ≤ (2 ^ 64 - 1) / 100 := by
  unfold computeProposerScore calculateCommitteeFraction at computed
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨_, _, _, _, product, -, rfl⟩ := computed
  rw [UInt64.toNat_div]
  have := product.toNat_lt
  exact Nat.div_le_div_right (by omega)

private theorem updateUnrealizedCheckpoints_boost (j f : Checkpoint) :
    (store.updateUnrealizedCheckpoints j f).proposerBoostRoot = store.proposerBoostRoot := by
  rw [updateUnrealizedCheckpoints_eq]

private theorem onTickPerSlot_boost {timeMs : UInt64} {after : Store preset}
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

private theorem updateProposerBoostRoot_boost {head root : Root} {after : Store preset}
    (updated : store.updateProposerBoostRoot config fork head root = .ok after) :
    after.proposerBoostRoot = store.proposerBoostRoot ∨ after.proposerBoostRoot = root := by
  unfold updateProposerBoostRoot at updated
  cases timely : store.blockTimeliness[root]? with
  | none =>
    rw [timely] at updated
    simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at updated
  | some value =>
    rw [timely] at updated
    simp only [bind_ok_iff, pure_bind] at updated
    obtain ⟨_, _, _, _, _, _, updated⟩ := updated
    split at updated <;> simp only [pure, Except.pure, Except.ok.injEq] at updated <;>
      subst updated <;> simp

/-- The boosted root of a reachable store is zero, or a held block whose parent is held.

The anchor store has none, a new slot drops it, and a block can only boost itself.

A new block's parent is held, since the store holds its state.

The other handlers keep the boost and the blocks. -/
private theorem boostHeld {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork}
    (reachable : ReachableAt config anchorState anchorBlock store) :
    store.proposerBoostRoot = Vector.replicate 32 0 ∨
      ∃ block parent, store.blocks[store.proposerBoostRoot]? = some block ∧
        store.blocks[block.parentRoot]? = some parent := by
  -- Same boost and same blocks keep the property.
  have keep : ∀ {s s' : Store preset}, s'.proposerBoostRoot = s.proposerBoostRoot →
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
    have caughtHolds := tickToSlot_preserves (P := fun s : Store preset =>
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
    obtain ⟨_, -, -, -, _, -, _, -, _, _, rfl, _, timedOk, _, boostedOk, pulledOk⟩ := run
    have tBoost := recordBlockTimeliness_boost timedOk
    have tBlocks := (recordBlockTimeliness_frame timedOk).2.1
    have bBoost := updateProposerBoostRoot_boost boostedOk
    have bBlocks := (updateProposerBoostRoot_frame boostedOk).2.1
    have pBoost := computePulledUpTip_boost pulledOk
    have pBlocks := (computePulledUpTip_frame pulledOk).2.1
    rw [pBoost, pBlocks, updateCheckpoints_boost, updateCheckpoints_blocks, bBlocks, tBlocks]
    -- Every block held before stays held, and the new block's parent is held.
    have kept : ∀ {r : Root} {b : ForkedBeaconBlock preset}, s.blocks[r]? = some b →
        ∃ b', (s.blocks.insert blockRoot ⟨fork, sg.message⟩)[r]? = some b' := by
      intro r b found
      by_cases eq : blockRoot = r
      · exact ⟨⟨fork, sg.message⟩, by simp [eq]⟩
      · exact ⟨b, by simp [Std.TreeMap.getElem?_insert, eq, found]⟩
    rcases bBoost with same | inserted
    · rw [same, tBoost]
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
      exact ⟨⟨fork, sg.message⟩, p', by simp [inserted], parentHeld'⟩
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

/-- The walk from a held node can be computed when every held node weighs and has a tiebreaker. -/
private theorem getHeadFrom_exists
    -- Each known block whose parent is known sits at a later slot than its parent.
    (lower : store.ParentsBelow)
    {tally : Except ForkChoiceError VoteTally} {nodes : List ForkChoiceNode}
    -- The weight of every held node can be computed.
    (weighs : ∀ (n : ForkChoiceNode) (block : ForkedBeaconBlock preset),
      store.blocks[n.root]? = some block → ∃ w, store.getWeight config fork tally n = .ok w)
    -- The tiebreaker of every held node can be computed.
    (breaks : ∀ (n : ForkChoiceNode) (block : ForkedBeaconBlock preset),
      store.blocks[n.root]? = some block → ∃ t, store.tiebreaker config fork n = .ok t) :
    -- Take a node `head` whose block the store holds.
    ∀ (head : ForkChoiceNode) (block : ForkedBeaconBlock preset),
      store.blocks[head.root]? = some block →
      -- The walk from that node succeeds.
      ∃ result, store.getHeadFrom config fork tally nodes head = .ok result ∧
        ∃ last, store.blocks[result.root]? = some last := by
  intro head
  induction head using getHeadFrom.induct store with
  | _ head ih =>
  intro block found
  obtain ⟨children, childrenOk, held⟩ := getNodeChildren_held (fork := fork) lower found
  -- Every child among the nodes weighs.
  obtain ⟨weighted, weightedOk⟩ :
      ∃ weighted, (children.filter (· ∈ nodes)).mapM (store.weighNode config fork tally) =
        .ok weighted := by
    refine mapM_exists_ok fun c mem => ?_
    obtain ⟨cBlock, cFound, -⟩ := held c (List.mem_filter.mp mem).1
    obtain ⟨weight, weightOk⟩ := weighs c cBlock cFound
    obtain ⟨tiebreaker, tiebreakerOk⟩ := breaks c cBlock cFound
    exact ⟨{ node := c, weight, tiebreaker },
      weighNode_ok_iff.mpr ⟨rfl, weightOk, tiebreakerOk⟩⟩
  have heaviest : store.heaviestChild config fork tally nodes head =
      .ok (chooseHeaviest weighted) := by
    simp [heaviestChild, childrenOk, weightedOk, bind, Except.bind, pure, Except.pure]
  rw [getHeadFrom, heaviest]
  cases choice : chooseHeaviest weighted with
  | none => exact ⟨head, by simp [bind, Except.bind, pure, Except.pure], block, found⟩
  | some child =>
    obtain ⟨_, _, mem, -⟩ := chooseHeaviest_some choice
    obtain ⟨c, cMem, cWeighed⟩ := mapM_ok_mem weightedOk _ mem
    obtain ⟨rfl, -, -⟩ := weighNode_ok_iff.mp cWeighed
    obtain ⟨cBlock, cFound, lowerRank⟩ := held _ (List.mem_filter.mp cMem).1
    simp only [bind, Except.bind, lowerRank, ↓reduceDIte]
    exact ih _ lowerRank cBlock cFound

section Tree

variable {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}

private theorem flatMapM_exists_ok {α β ε : Type} {f : α → Except ε (List β)} :
    ∀ {xs : List α}, (∀ x ∈ xs, ∃ ys, f x = .ok ys) → ∃ ys, xs.flatMapM f = .ok ys
  | [], _ => ⟨[], rfl⟩
  | x :: xs, each => by
    obtain ⟨first, firstOk⟩ := each x List.mem_cons_self
    obtain ⟨rest, restOk⟩ :=
      flatMapM_exists_ok (xs := xs) fun y member => each y (List.mem_cons_of_mem x member)
    rw [List.flatMapM_cons]
    simp only [firstOk, restOk, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl⟩

/-- Before Gloas, the voting source of a held block reads, at most the store's current epoch. -/
private theorem getVotingSource_le
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    (sound : Invariant anchorState) (slots : 0 < config.SLOT_DURATION_MS)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) {epoch : Epoch}
    (epochOk : store.getCurrentStoreEpoch config = .ok epoch) {root : Root}
    {block : ForkedBeaconBlock preset} (found : store.blocks[root]? = some block) :
    ∃ source, store.getVotingSource config root = .ok source ∧ source.epoch ≤ epoch := by
  have reachable := forward.reachable
  have holds : store.StatesHold fork := (reachable.ordered sound).2
  have pulledLe : ∀ {r : Root} {state pulled : BeaconState preset fork},
      store.blockStates[r]? = some ⟨fork, state⟩ →
        processJustificationAndFinalization config state = .ok pulled →
      pulled.currentJustifiedCheckpoint.epoch ≤ epoch := fun stateFound pulledOk =>
    UInt64.le_trans (processJustificationAndFinalization_invariant (holds stateFound).ordered
      (holds stateFound).settled pulledOk).2.2.1
      (forward.blockState_epoch_le_current slots anchorSlot epochOk _ _ stateFound)
  have blockOk : store.block root = .ok block := Store.block_ok_iff.mpr found
  unfold Store.getVotingSource
  simp only [blockOk, epochOk, bind, Except.bind]
  split
  · have known : store.blocks.contains root := by
      rw [Std.TreeMap.contains_eq_isSome_getElem?, found]
      rfl
    obtain ⟨checkpoint, entry⟩ :=
      Option.isSome_iff_exists.mp (reachable.unrealizedJustification_isSome known)
    simp only [entry]
    refine ⟨checkpoint, rfl, ?_⟩
    rcases reachable.unrealizedJustification_origin entry with ⟨same, anchorHeld⟩ |
      ⟨state, pulled, stateFound, pulledOk, rfl⟩
    · rw [same]
      exact forward.blockState_epoch_le_current slots anchorSlot epochOk _ _ anchorHeld
    · exact pulledLe stateFound pulledOk
  · obtain ⟨_, atFork⟩ := reachable.block_of_fork found
    obtain ⟨state, stateFound, -⟩ := reachable.blockStatesFromParents (atFork ▸ found)
    simp only [Store.forkedBlockState_ok_iff.mpr stateFound, pure, Except.pure]
    refine ⟨_, rfl, ?_⟩
    exact UInt64.le_trans (UInt64.le_trans (holds stateFound).settled (getPreviousEpoch_le state))
      (forward.blockState_epoch_le_current slots anchorSlot epochOk _ _ stateFound)

end Tree

/-- What a store must say so that its viable nodes and its weights can be computed. -/
private structure Fine (config : Config) (fork : Fork) (orphanParent : Root) (epoch : Epoch)
    (boundary : Slot) (store : Store preset) : Prop where
  linked : store.Linked fork orphanParent
  unknown : store.blocks[orphanParent]? = none
  orphansLe : ∀ (root other : Root) (block otherBlock : ForkedBeaconBlock preset),
    store.blocks[root]? = some block → store.blocks[block.parentRoot]? = none →
    store.blocks[other]? = some otherBlock → block.slot ≤ otherBlock.slot
  orphansLow : ∀ (root : Root) (block : ForkedBeaconBlock preset),
    store.blocks[root]? = some block → store.blocks[block.parentRoot]? = none →
    block.slot ≤ boundary
  votes : ∀ (v : ValidatorIndex) (message : ForkedLatestMessage),
    store.latestMessages[v]? = some message → ∃ b, store.blocks[message.root]? = some b
  boost : store.proposerBoostRoot = Vector.replicate 32 0 ∨
    ∃ b, store.blocks[store.proposerBoostRoot]? = some b
  source : ∀ (root : Root) (block : ForkedBeaconBlock preset), store.blocks[root]? = some block →
    ∃ source, store.getVotingSource config root = .ok source ∧ source.epoch ≤ epoch
  epochOk : store.getCurrentStoreEpoch config = .ok epoch
  boundaryOk : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok boundary

/-- A removal keeps the facts, the justified checkpoint and the states of the checkpoints. -/
private theorem Fine.remove {orphanParent : Root} {epoch : Epoch} {boundary : Slot}
    (fine : Fine config fork orphanParent epoch boundary store) {first : Root}
    {after : Store preset} (removed : store.removeDescendants fork first = .ok after) :
    Fine config fork orphanParent epoch boundary after ∧
      after.justifiedCheckpoint = store.justifiedCheckpoint ∧
      after.checkpointStates = store.checkpointStates := by
  have linked := fine.linked.removeDescendants removed
  have back : ∀ {r : Root} {b : ForkedBeaconBlock preset}, after.blocks[r]? = some b →
      store.blocks[r]? = some b := fun f => blocks_of_removeDescendants removed f
  have unknown : after.blocks[orphanParent]? = none := by
    cases held : after.blocks[orphanParent]? with
    | none => rfl
    | some b => rw [← fine.unknown, back held]
  have orphan : ∀ (r : Root) (b : ForkedBeaconBlock preset), after.blocks[r]? = some b →
      after.blocks[b.parentRoot]? = none → store.blocks[b.parentRoot]? = none := by
    intro r b f none
    rw [linked.orphan r b f none]
    exact fine.unknown
  rcases removeDescendants_eq removed with ⟨-, rfl⟩ | ⟨roots, -, -, rfl⟩
  · exact ⟨fine, rfl, rfl⟩
  have keep : ∀ {r : Root} {b : ForkedBeaconBlock preset}, store.blocks[r]? = some b →
      roots.contains r = false → (store.removeBlocks roots).blocks[r]? = some b := by
    intro r b f out
    rw [removeBlocks_blocks, out]
    simpa using f
  refine ⟨⟨linked, unknown, fun r o b ob f none g => fine.orphansLe r o b ob (back f)
    (orphan r b f none) (back g), fun r b f none => fine.orphansLow r b (back f)
    (orphan r b f none), fun v message f => ?_, ?_, fun r b f => ?_, fine.epochOk,
    fine.boundaryOk⟩, rfl, rfl⟩
  · -- A vote that stays names a block that stays.
    rw [removeBlocks_latestMessages] at f
    obtain ⟨found, kept⟩ := Option.filter_eq_some_iff.mp f
    obtain ⟨b, held⟩ := fine.votes v message found
    exact ⟨b, keep held (by simpa using kept)⟩
  · -- The boost of a removed block becomes the zero root.
    rw [removeBlocks_proposerBoostRoot]
    cases out : roots.contains store.proposerBoostRoot
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases fine.boost with zero | ⟨b, held⟩
      · exact .inl zero
      · exact .inr ⟨b, keep held out⟩
    · simp
  · -- The voting source of a block that stays reads the same entries.
    obtain ⟨source, ok, le⟩ := fine.source r b (back f)
    refine ⟨source, ?_, le⟩
    have out : roots.contains r = false := by
      cases out : roots.contains r
      · rfl
      · rw [removeBlocks_blocks, out] at f
        cases f
    rw [← ok]
    unfold getVotingSource
    have blockEq : (store.removeBlocks roots).block r = store.block r := by
      rw [block_ok_iff.mpr f, block_ok_iff.mpr (back f)]
    have epochEq : (store.removeBlocks roots).getCurrentStoreEpoch config =
      store.getCurrentStoreEpoch config := rfl
    have stateEq : (store.removeBlocks roots).forkedBlockState r = store.forkedBlockState r := by
      unfold forkedBlockState
      rw [removeBlocks_blockStates, out]
      rfl
    rw [blockEq, epochEq, stateEq, removeBlocks_unrealizedJustifications, out]
    rfl

/-- The viable nodes can be computed when the justified block is held. -/
private theorem Fine.tree {orphanParent : Root} {epoch : Epoch} {boundary : Slot}
    (fine : Fine config fork orphanParent epoch boundary store) (room : epoch.toNat + 2 < 2 ^ 64)
    {block : ForkedBeaconBlock preset}
    (held : store.blocks[store.justifiedCheckpoint.root]? = some block) :
    ∃ nodes, store.getFilteredNodeTree config fork = .ok nodes := by
  suffices all : ∀ (node : ForkChoiceNode) (block : ForkedBeaconBlock preset),
      store.blocks[node.root]? = some block →
      ∃ nodes, store.filterNodeTree config fork node = .ok nodes from all _ block held
  intro node
  induction hrank : store.nodeRank node using Nat.strong_induction_on generalizing node with
  | _ rank ih =>
  intro block found
  obtain ⟨children, childrenOk, heldChildren⟩ :=
    Store.getNodeChildren_held fine.linked.parentsBelow found
  rw [Store.filterNodeTree, childrenOk]
  simp only [bind, Except.bind]
  split
  · obtain ⟨ancestor, walk⟩ := Store.getAncestor_ok_of_orphans_le (fork := fork)
      fine.linked.parentsBelow fine.orphansLow (node := ⟨node.root, .pending⟩) found
    obtain ⟨source, sourceOk, sourceLe⟩ := fine.source _ _ found
    have boundOk : addChecked source.epoch 2 = .ok (source.epoch + 2) := addChecked_of_lt (by
      have := UInt64.le_iff_toNat_le.mp sourceLe
      simp only [UInt64.reduceToNat]
      omega)
    have checkpointOk : store.getCheckpointBlock fork node.root store.finalizedCheckpoint.epoch =
        .ok ancestor.root := by
      simp [Store.getCheckpointBlock, fine.boundaryOk, walk, Except.mapError, bind, Except.bind,
        pure, Except.pure]
    have viable : ∃ viable, store.isViableLeaf config fork node = .ok viable := by
      unfold Store.isViableLeaf
      simp only [fine.epochOk, sourceOk, checkpointOk, boundOk, bind, Except.bind, Except.mapError]
      split <;> exact ⟨_, rfl⟩
    obtain ⟨viable, viableOk⟩ := viable
    simp only [viableOk]
    exact ⟨_, rfl⟩
  · -- Each child is held, above its parent, so it ranks lower and recurses.
    have each : ∀ child ∈ children, ∃ below,
        (if _lower : store.nodeRank child < store.nodeRank node then
          store.filterNodeTree config fork child
        else throw (.parentSlotNotLower child.root)) = .ok below := by
      intro child member
      obtain ⟨childBlock, childFound, lowerRank⟩ := heldChildren child member
      simp only [lowerRank, ↓reduceDIte]
      exact ih _ (hrank ▸ lowerRank) child rfl childBlock childFound
    obtain ⟨viable, viableOk⟩ := flatMapM_exists_ok each
    simp only [viableOk]
    exact ⟨_, rfl⟩

/-- The weight of each held node can be computed. -/
private theorem Fine.weight
    -- The fork is before Gloas.
    (before : fork < .glamsterdam) {orphanParent : Root} {epoch : Epoch} {boundary : Slot}
    -- The store satisfies the invariant.
    (fine : Fine config fork orphanParent epoch boundary store)
    -- Each epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- Proposer score arithmetic fits in 64 bits.
    (fits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    {state : BeaconState preset fork}
    -- The store holds the justified checkpoint state.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok ⟨fork, state⟩)
    -- Active stake at the justified state is at most 2 * 10^17 Gwei.
    (bounded : stake (fun v => balanceAt state v.toNat)
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤ 2 * 10 ^ 17)
    {node : ForkChoiceNode} {block : ForkedBeaconBlock preset}
    -- The node block is held in the store.
    (found : store.blocks[node.root]? = some block) :
    -- The weight computation succeeds.
    ∃ weight, store.getWeight config fork (store.justifiedTally fork) node = .ok weight := by
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  have within := BeaconState.registryWithinLimit_of_lt before state
  have reach : ∀ {start : ForkChoiceNode} {b : ForkedBeaconBlock preset},
      store.blocks[start.root]? = some b → ∃ d, store.isAncestor fork start node = .ok d :=
    fun held => isAncestor_ok_of_orphans_le fine.linked.parentsBelow found
      (fun r o f none => fine.orphansLe r _ o _ f none found) held
  have checked : ∀ entry ∈ unslashedActiveBalances state, ∀ message,
      store.latestMessages[entry.1]? = some message →
      store.equivocatingIndices.contains entry.1 = false →
      ∃ d, (store.getSupportedNode fork message >>= (store.isAncestor fork · node)) = .ok d := by
    intro entry _ message latest _
    obtain ⟨voted, votedFound⟩ := fine.votes _ _ latest
    obtain ⟨supported, supportedOk⟩ := getSupportedNode_exists (fork := fork) votedFound
    obtain ⟨d, dOk⟩ := reach (start := supported)
      (by rw [getSupportedNode_root supportedOk]; exact votedFound)
    exact ⟨d, by rw [supportedOk]; exact dOk⟩
  have bound : ((unslashedActiveBalances state).map fun entry =>
      if store.voteCountsFor fork node entry.1 then entry.2.toNat else 0).sum ≤
      stake (fun v => balanceAt state v.toNat)
        (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset := by
    rw [← stake_supportersOf_eq_sum within.indexable]
    exact stake_mono fun v member => List.mem_toFinset.mpr
      (mem_getActiveValidatorIndices_of_isActiveAt
        (isActiveAt_of_mem_supportersOf within.indexable member))
  obtain ⟨votes, votesOk, votesLe⟩ : ∃ votes, store.getAttestationScore fork node state =
      .ok votes ∧ votes.toNat ≤ 2 * 10 ^ 17 := by
    rw [store.getAttestationScore_eq_of_checked checked]
    dsimp only
    have small : ¬ 2 ^ 64 ≤ ((unslashedActiveBalances state).map fun entry =>
        if store.voteCountsFor fork node entry.1 then entry.2.toNat else 0).sum := by omega
    simp only [small, ↓reduceIte]
    exact ⟨_, rfl, by
      rw [UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]
      omega⟩
  have scoreOk : store.scoreFromTally fork (store.tallyVotes fork state) node = .ok votes := votesOk
  rw [justifiedTally_of_state fork stateOk]
  by_cases zero : store.proposerBoostRoot = Vector.replicate 32 0
  · exact ⟨votes, by simp [getWeight, notGloas, zero, scoreOk, bind, Except.bind, pure,
      Except.pure]⟩
  obtain ⟨boostBlock, boostFound⟩ := fine.boost.resolve_left zero
  obtain ⟨d, dOk⟩ := reach (start := ⟨_, .pending⟩) boostFound
  obtain ⟨proposer, proposerOk⟩ := computeProposerScore_exists fits positive within bounded
  have proposerLe := computeProposerScore_le proposerOk
  have getOk : store.getProposerScore config = .ok proposer := by
    simp [getProposerScore, stateOk, proposerOk, bind, Except.bind]
  have sumLt : votes.toNat + proposer.toNat < 2 ^ 64 := by omega
  cases d
  · refine ⟨votes + 0, ?_⟩
    simp [getWeight, notGloas, zero, scoreOk, dOk, bind, Except.bind, pure, Except.pure,
      Except.mapError, addChecked_of_lt (a := votes) (b := 0) (by simp; omega)]
  · refine ⟨votes + proposer, ?_⟩
    simp [getWeight, notGloas, zero, scoreOk, dOk, getOk, bind, Except.bind, pure, Except.pure,
      Except.mapError, addChecked_of_lt sumLt]

/-- There is a head exactly when the justified block is held, and the head is a held block. -/
private theorem Fine.head
    -- The fork is before Gloas.
    (before : fork < .glamsterdam) {orphanParent : Root} {epoch : Epoch} {boundary : Slot}
    -- The store satisfies the invariant.
    (fine : Fine config fork orphanParent epoch boundary store)
    -- Epoch arithmetic has room for lookahead and each epoch is nonempty.
    (room : epoch.toNat + 2 < 2 ^ 64) (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- Proposer score arithmetic fits in 64 bits.
    (fits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    {state : BeaconState preset fork}
    -- The store holds the justified checkpoint state.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok ⟨fork, state⟩)
    -- Active stake at the justified state is at most 2 * 10^17 Gwei.
    (bounded : stake (fun v => balanceAt state v.toNat)
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤ 2 * 10 ^ 17) :
    -- Fork choice returns a head iff the justified block is held, and any head is held.
    (store.blocks.contains store.justifiedCheckpoint.root = true ↔
      ∃ head, store.getHead config fork = .ok head) ∧
    ∀ head, store.getHead config fork = .ok head → store.blocks.contains head.root = true := by
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  have forth : store.blocks.contains store.justifiedCheckpoint.root = true →
      ∃ head, store.getHead config fork = .ok head ∧
        store.blocks.contains head.root = true := by
    intro held
    rw [Std.TreeMap.contains_eq_isSome_getElem?] at held
    obtain ⟨block, found⟩ := Option.isSome_iff_exists.mp held
    obtain ⟨nodes, tree⟩ := fine.tree room found
    obtain ⟨head, headOk, last, lastFound⟩ := getHeadFrom_exists (config := config)
      (nodes := nodes) fine.linked.parentsBelow
      (fun _ _ f => fine.weight before positive fits stateOk bounded f)
      (fun n _ _ => ⟨0, by simp [tiebreaker, notGloas, pure, Except.pure]⟩)
      ⟨store.justifiedCheckpoint.root, .pending⟩ block found
    refine ⟨head, by simp [getHead, tree, notGloas, headOk, bind, Except.bind], ?_⟩
    rw [Std.TreeMap.contains_eq_isSome_getElem?, lastFound]
    rfl
  have back : ∀ head, store.getHead config fork = .ok head →
      store.blocks.contains store.justifiedCheckpoint.root = true := by
    intro head ok
    unfold getHead at ok
    rw [bind_ok_iff] at ok
    obtain ⟨nodes, tree, -⟩ := ok
    obtain ⟨block, found⟩ := filterNodeTree_known tree
    rw [Std.TreeMap.contains_eq_isSome_getElem?, found]
    rfl
  refine ⟨⟨fun held => ?_, fun ⟨head, ok⟩ => back head ok⟩, fun head ok => ?_⟩
  · obtain ⟨head, ok, -⟩ := forth held
    exact ⟨head, ok⟩
  · obtain ⟨other, same, held⟩ := forth (back head ok)
    rw [ok] at same
    cases same
    exact held

/-- The search for the first invalid block ends when each parent is below its child. -/
private theorem search_ok (lower : store.ParentsBelow) (hash : Hash32) :
    ∀ (child root : Root), ∃ first, store.firstInvalidBlock hash child root = .ok first := by
  intro child root
  induction hrank : (store.blocks[root]?.map (·.slot.toNat)).getD 0 using
    Nat.strong_induction_on generalizing child root with
  | _ rank ih =>
  cases found : store.blocks[root]? with
  | none => exact ⟨none, firstInvalidBlock_of_unknown found⟩
  | some block =>
    by_cases named : marksLatestValid hash block.value = true
    · exact ⟨_, firstInvalidBlock_of_named found named⟩
    · cases parentFound : store.blocks[block.parentRoot]? with
      | none =>
        exact ⟨none, firstInvalidBlock_of_orphan found (by simpa using named) parentFound⟩
      | some parent =>
        have low := lower root block parent found parentFound
        obtain ⟨first, ok⟩ := ih parent.slot.toNat (by
          rw [← hrank, found]
          exact UInt64.lt_iff_toNat_lt.mp low) root block.parentRoot (by rw [parentFound]; rfl)
        exact ⟨first, (firstInvalidBlock_of_parent found (by simpa using named) parentFound
          low).trans ok⟩

/-- One invalid answer: the removal ends, and the store keeps the facts. -/
private theorem Fine.invalid
    -- The fork is before Gloas.
    (before : fork < .glamsterdam) {orphanParent : Root} {epoch : Epoch} {boundary : Slot}
    -- The store satisfies the invariant.
    (fine : Fine config fork orphanParent epoch boundary store)
    -- The invalid block and optional latest valid hash.
    (block : BeaconBlock preset fork) (latest : Option Hash32)
    {root : Root}
    -- The invalid block hashes successfully.
    (hashed : SszType.hashTreeRoot block = .ok root) :
    -- The removal succeeds and preserves the invariant, justified checkpoint, and states.
    ∃ after, store.onInvalidPayload block latest = .ok after ∧
      Fine config fork orphanParent epoch boundary after ∧
      after.justifiedCheckpoint = store.justifiedCheckpoint ∧
      after.checkpointStates = store.checkpointStates := by
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  have remove : ∀ first, ∃ after, store.removeDescendants fork first = .ok after ∧
      Fine config fork orphanParent epoch boundary after ∧
      after.justifiedCheckpoint = store.justifiedCheckpoint ∧
      after.checkpointStates = store.checkpointStates := fun first => by
    obtain ⟨after, ok⟩ := removeDescendants_ok (fork := fork) fine.linked.parentsBelow
      fine.orphansLe first
    exact ⟨after, ok, fine.remove ok⟩
  unfold onInvalidPayload
  simp only [hashed, notGloas, ↓reduceDIte, Except.mapError, bind, Except.bind]
  cases latest with
  | none => exact remove root
  | some hash =>
    by_cases named : marksLatestValid hash block = true
    · simp only [named, ↓reduceIte, pure, Except.pure]
      exact ⟨store, rfl, fine, rfl, rfl⟩
    · obtain ⟨first, ok⟩ := search_ok fine.linked.parentsBelow hash root block.parentRoot
      simp only [named, Bool.false_eq_true, ↓reduceIte, ok, pure, Except.pure]
      exact remove _

/-- Any list of invalid answers in turn. -/
private theorem Fine.all
    -- The fork is before Gloas.
    (before : fork < .glamsterdam) {orphanParent : Root} {epoch : Epoch} {boundary : Slot} :
    -- Any list of hashable invalid payload reports succeeds and preserves the invariant.
    ∀ (invalid : List (BeaconBlock preset fork × Option Hash32))
    {store : Store preset}, Fine config fork orphanParent epoch boundary store →
    (∀ answer ∈ invalid, ∃ root, SszType.hashTreeRoot answer.1 = .ok root) →
    ∃ after, invalid.foldlM (fun s answer => s.onInvalidPayload answer.1 answer.2) store =
        .ok after ∧ Fine config fork orphanParent epoch boundary after ∧
      after.justifiedCheckpoint = store.justifiedCheckpoint ∧
      after.checkpointStates = store.checkpointStates
  | [], store, fine, _ => ⟨store, rfl, fine, rfl, rfl⟩
  | answer :: rest, store, fine, hashed => by
    obtain ⟨root, rootOk⟩ := hashed answer List.mem_cons_self
    obtain ⟨mid, midOk, midFine, justified, states⟩ :=
      fine.invalid before answer.1 answer.2 rootOk
    obtain ⟨after, ok, afterFine, justified', states'⟩ := Fine.all before rest midFine
      fun a mem => hashed a (List.mem_cons_of_mem _ mem)
    refine ⟨after, ?_, afterFine, justified'.trans justified, states'.trans states⟩
    rw [List.foldlM_cons, midOk]
    exact ok

/-- A store of handlers with a forward clock has the facts. -/
private theorem fine_of_forward {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork}
    -- The store is forward-reachable from the anchor.
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    -- The anchor state satisfies the consensus invariant.
    (sound : Invariant anchorState)
    -- Slot duration is positive.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The anchor block is not after its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor block starts an epoch.
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- The anchor block parent is not held.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- Epoch lookahead arithmetic fits in 64 bits.
    (seeds : (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) + 2 <
      2 ^ 64) :
    -- The store satisfies the invariant at its current epoch and epoch start slot.
    ∃ epoch boundary, epoch.toNat + 2 < 2 ^ 64 ∧
      Fine config fork anchorBlock.parentRoot epoch boundary store := by
  have reachable := forward.reachable
  obtain ⟨current, currentOk, -, -⟩ := forward.slots_le_current slots anchorSlot
  have epochOk : store.getCurrentStoreEpoch config = .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  have epochNat : (computeEpochAtSlot preset current).toNat =
      current.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    simp [computeEpochAtSlot, UInt64.toNat_div]
  have currentLe := computeSlotAtTimeMs_le (mapError_ok_iff.mp currentOk)
  have epochLe : (computeEpochAtSlot preset current).toNat ≤
      (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) := by
    rw [epochNat, ← Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right currentLe
  have finalLe : store.finalizedCheckpoint.epoch ≤ computeEpochAtSlot preset current :=
    UInt64.le_trans (reachable.finalized_le_justified sound)
      (forward.justified_epoch_le_current sound slots anchorSlot epochOk).1
  have anchorLe : getCurrentEpoch anchorState ≤ store.finalizedCheckpoint.epoch := by
    rcases UInt64.le_total store.finalizedCheckpoint.epoch (getCurrentEpoch anchorState) with
      le | le
    · exact UInt64.le_of_eq (reachable.finalized_eq_anchor_of_epoch_le le).1.symm
    · exact le
  obtain ⟨boundary, boundaryOk⟩ : ∃ boundary,
      computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok boundary := by
    have fits : store.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
      have le := UInt64.le_iff_toNat_le.mp finalLe
      have := Nat.div_mul_le_self current.toNat preset.SLOTS_PER_EPOCH.toNat
      have := current.toNat_lt
      calc _ ≤ (computeEpochAtSlot preset current).toNat * preset.SLOTS_PER_EPOCH.toNat :=
            Nat.mul_le_mul_right _ le
        _ < 2 ^ 64 := by rw [epochNat]; omega
    unfold computeStartSlotAtEpoch
    exact ⟨_, mulChecked_of_lt fits⟩
  have aboveAnchor : anchorBlock.slot ≤ boundary := by
    have floor := computeStartSlotAtEpoch_computeEpochAtSlot (preset := preset) anchorState.slot
    refine UInt64.le_trans (le_computeStartSlotAtEpoch_of_isStartSlotAtEpoch anchorBoundary
      anchorSlot floor) ?_
    rw [UInt64.le_iff_toNat_le, (computeStartSlotAtEpoch_ok_iff.mp floor).2,
      (computeStartSlotAtEpoch_ok_iff.mp boundaryOk).2]
    exact Nat.mul_le_mul_right _ (UInt64.le_iff_toNat_le.mp anchorLe)
  obtain ⟨anchorRoot, -, anchorFound⟩ := reachable.anchor_known
  refine ⟨_, boundary, by omega, reachable.linked_of_unknown anchorSlot unknown, unknown,
    fun _ _ _ _ f none g => reachable.orphans_le anchorSlot f none g,
    fun _ _ f none => UInt64.le_trans (reachable.orphans_le anchorSlot f none anchorFound)
      aboveAnchor, fun v message latest => ?_, ?_, fun _ _ f =>
      getVotingSource_le forward sound slots anchorSlot epochOk f, epochOk, boundaryOk⟩
  · obtain ⟨attestation, rfl, origin⟩ := forward.votesHaveOrigins latest
    obtain ⟨voted, votedFound, -⟩ := origin.voted
    exact ⟨voted, votedFound⟩
  · rcases boostHeld reachable with zero | ⟨b, -, held, -⟩
    · exact .inl zero
    · exact .inr ⟨b, held⟩

section Final

/-- However many payloads turn out invalid in a row, the beacon node can undo each of them.

It then has a head exactly when it still holds its justified block, and the head is held too. -/
theorem Store.ForwardReachable.getHead_iff_of_onInvalidPayloads
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    {anchorState : BeaconState Preset.mainnet fork} {anchorBlock : BeaconBlock Preset.mainnet fork}
    {store : Store Preset.mainnet}
    -- The handlers build the store from the anchor, and no tick sets the time back.
    (forward : Store.ForwardReachable Config.mainnet anchorState anchorBlock store)
    -- The anchor state satisfies the consensus invariant.
    (sound : Invariant anchorState)
    -- The anchor block is not after its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor block starts an epoch.
    (anchorBoundary : isStartSlotAtEpoch Preset.mainnet anchorBlock.slot = .ok true)
    -- The anchor block parent is not held in the store.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    {state : BeaconState Preset.mainnet fork}
    -- The store holds the state of the justified checkpoint.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok ⟨fork, state⟩)
    -- Active stake at the justified state is at most 2 * 10^17 Gwei.
    (bounded : stake (fun v => balanceAt state v.toNat)
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤ 2 * 10 ^ 17)
    -- Any sequence of invalid payload reports, each with an optional latest valid hash.
    (invalid : List (BeaconBlock Preset.mainnet fork × Option Hash32))
    -- Every reported block hashes successfully.
    (hashed : ∀ answer ∈ invalid, ∃ root, SszType.hashTreeRoot answer.1 = .ok root) :
    -- Every removal ends, and the justified checkpoint stays.
    ∃ after, invalid.foldlM (fun s answer => s.onInvalidPayload answer.1 answer.2) store =
        .ok after ∧ after.justifiedCheckpoint = store.justifiedCheckpoint ∧
      -- The node has a head exactly when the justified block was not removed.
      (after.blocks.contains store.justifiedCheckpoint.root = true ↔
        ∃ head, after.getHead Config.mainnet fork = .ok head) ∧
      -- The head is a block that no answer removed.
      ∀ head, after.getHead Config.mainnet fork = .ok head →
        after.blocks.contains head.root = true := by
  obtain ⟨epoch, boundary, room, fine⟩ := fine_of_forward forward sound (by decide) anchorSlot
    anchorBoundary unknown (by decide)
  obtain ⟨after, ok, afterFine, justified, states⟩ := fine.all before invalid hashed
  have afterState : after.checkpointState after.justifiedCheckpoint = .ok ⟨fork, state⟩ := by
    rw [justified, ← stateOk]
    unfold checkpointState
    rw [states]
  have heads := afterFine.head before room (by decide)
    Config.proposerScoreFits_mainnet afterState bounded
  rw [justified] at heads
  exact ⟨after, ok, justified, heads⟩

end Final


end EthLib.Consensus
