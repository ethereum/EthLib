module

public import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
public import EthLib.Consensus.Proofs.ForkChoice.CheckpointBlocks
public import EthLib.Consensus.Proofs.Containers.Block
public import EthLib.Consensus.Proofs.Transition.FfgSlackChain
public import EthLib.Consensus.Proofs.Transition.FfgJustification
public import EthLib.Consensus.Proofs.Transition.SigningContextKept
public import EthLib.Consensus.Proofs.Transition.ValidatorKeys
public import EthLib.Consensus.Proofs.Transition.TargetSlots
public import EthLib.Consensus.Proofs.ForkChoice.CommitteeAgreement
public import EthLib.Consensus.Proofs.ForkChoice.VoteDelivery

/-!
# Proofs: the votes behind a store's justified checkpoint

A store's justified checkpoint after the anchor was set by one count of votes.

That count ran in a state the store holds, or on the way from such a state to a held child.

The votes it counts were cast by the attestations of held blocks, or are older than the anchor.

The roots that such a state reads in its history are those the store's walk reaches.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}

/-- The votes cast by the attestations of the held blocks at or below a root.

Each is read in the committees of the held parent state, processed to the block's slot. -/
def Store.votesBelow (store : Store preset) (fork : Fork) (config : Config)
    (checks : SignatureChecks) (root : Root) : Set (ValidatorIndex × AttestationData) :=
  {vote | ∃ (blockRoot : Root) (block : BeaconBlock preset fork)
      (parent advanced : BeaconState preset fork),
    store.blocks[blockRoot]? = some ⟨fork, block⟩ ∧
    store.isAncestor fork { root } { root := blockRoot } = .ok true ∧
    store.blockStates[block.parentRoot]? = some ⟨fork, parent⟩ ∧
    processSlots config checks parent block.slot = .ok advanced ∧
    vote ∈ blockVotes config advanced block}

/-- Slots keep the participation backed by a set of votes, and the early justified checkpoints. -/
theorem votedParticipation_processSlots {votes : Set (ValidatorIndex × AttestationData)}
    -- A state, the state after the slots, and the slot reached.
    {state after : BeaconState preset fork} {slot : Slot}
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of block roots covers at least two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- There are more than `MIN_SEED_LOOKAHEAD + 2` epochs of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- From Altair, each target flag of the two epochs of `state` comes from a vote of `votes`.
    (flags : TargetFlagsVoted votes state)
    -- Before Altair, each pending attestation of the two epochs is a vote of `votes` for its link.
    (pending : PendingVoted config votes state)
    -- In the first two epochs, the two justified checkpoints of `state` are equal.
    (early : JustifiedEarly state)
    -- The slots process `state` to the later slot `slot`, which gives `after`.
    (computed : processSlots config checks state slot = .ok after) :
    TargetFlagsVoted votes after ∧ PendingVoted config votes after ∧ JustifiedEarly after := by
  simp only [processSlots, bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨_, -, slots⟩ := computed
  exact ⟨TargetFlagsVoted.of_advanceSlots positive window early flags slots,
    fun before => PendingVoted.of_advanceSlots before apart early pending slots before,
    early.of_advanceSlots slots⟩

/-- The participation of a held state is backed by two kinds of votes. -/
theorem Store.ForwardReachableWith.held_participation {store : Store preset}
    -- A set of votes.
    {votes : Set (ValidatorIndex × AttestationData)}
    -- The handlers build the store from the anchor, with one check setting and a forward clock.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of block roots covers at least two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- There are more than `MIN_SEED_LOOKAHEAD + 2` epochs of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- From Altair, each target flag of the anchor state comes from a vote of `votes`.
    (flags : TargetFlagsVoted votes anchorState)
    -- Before Altair, each pending attestation of the anchor state votes in `votes` for its link.
    (pending : PendingVoted config votes anchorState)
    -- In the first two epochs, the two justified checkpoints of the anchor state are equal.
    (early : JustifiedEarly anchorState)
    {root : Root} {base : BeaconState preset fork}
    -- The store holds the state `base` for the block `root`.
    (held : store.blockStates[root]? = some ⟨fork, base⟩) :
    -- From Altair, each target flag of `base` comes from a vote of one of the two sets below.
    TargetFlagsVoted ({vote | vote.2.target.epoch ≤ getCurrentEpoch anchorState} ∪
        -- The second set holds the votes of the held blocks at or below `root`.
        store.votesBelow fork config checks root) base ∧
      -- Before Altair, each pending attestation of `base` is a vote of those sets for its link.
      PendingVoted config ({vote | vote.2.target.epoch ≤ getCurrentEpoch anchorState} ∪
        store.votesBelow fork config checks root) base ∧
      -- In the first two epochs, the two justified checkpoints of `base` are equal.
      JustifiedEarly base := by
  have reachable := reached.reachable
  induction hslot : base.slot.toNat using Nat.strong_induction_on generalizing root base with
  | _ n ih =>
  obtain ⟨block, found⟩ := reachable.known_of_blockState held
  obtain ⟨block, rfl⟩ := reachable.block_of_fork found
  obtain ⟨kept, keptFound, isAnchor, notAnchor⟩ := reached.blockStatesFromParents found
  simp only [held, Option.some.injEq, ForkedBeaconState.mk.injEq, heq_eq_eq, true_and]
      at keptFound
  subst keptFound
  by_cases same : block = anchorBlock
  · -- The anchor state is backed by the anchor's votes of its own epochs or earlier.
    rw [isAnchor same]
    obtain ⟨flagsEarlier, pendingEarlier⟩ := flags.earlier pending
    exact ⟨flagsEarlier.mono Set.subset_union_left, pendingEarlier.mono Set.subset_union_left,
      early⟩
  · obtain ⟨parentState, stepChecks, engine, signed, sameChecks, message, parentFound,
      transition⟩ := notAnchor same
    rw [sameChecks] at transition
    obtain ⟨lowerSlot, atBlock⟩ := stateTransition_slot transition
    obtain ⟨run, rfl⟩ := stateTransition_steps transition
    have slotsOk := run.advancedOk
    have blockOk := run.block.processedOk
    rw [message] at slotsOk blockOk lowerSlot atBlock
    -- The parent state is earlier, so its participation is backed below the parent.
    obtain ⟨parentFlags, parentPending, parentEarly⟩ :=
      ih _ (hslot ▸ atBlock ▸ UInt64.lt_iff_toNat_lt.mp lowerSlot) parentFound rfl
    -- The parent block is below the block, so its votes are below the block too.
    obtain ⟨parentBlock, parentKnown⟩ := reachable.known_of_blockState parentFound
    have parentLower : parentBlock.slot < block.slot := UInt64.lt_of_le_of_lt
      (Store.ReachableAt.slot_le_of_blockState anchorSlot reachable parentKnown parentFound)
      lowerSlot
    have below : {vote : ValidatorIndex × AttestationData |
          vote.2.target.epoch ≤ getCurrentEpoch anchorState} ∪
        store.votesBelow fork config checks block.parentRoot ⊆
        {vote | vote.2.target.epoch ≤ getCurrentEpoch anchorState} ∪
          store.votesBelow fork config checks root := by
      refine Set.union_subset_union_right _ ?_
      rintro vote ⟨blockRoot, voter, parent, voterAdvanced, voterFound, descends, rest⟩
      exact ⟨blockRoot, voter, parent, voterAdvanced, voterFound,
        Store.isAncestor_of_parent found parentKnown parentLower descends, rest⟩
    -- The block's own votes are below its root, as it descends from itself.
    have own : blockVotes config run.advanced block ⊆
        {vote | vote.2.target.epoch ≤ getCurrentEpoch anchorState} ∪
          store.votesBelow fork config checks root := fun vote cast =>
      .inr ⟨root, block, parentState, run.advanced, found, Store.isAncestor_self found,
        parentFound, slotsOk, cast⟩
    -- The slots up to the block keep the parent's backing.
    obtain ⟨advancedFlags, advancedPending, advancedEarly⟩ := votedParticipation_processSlots
      positive window apart (parentFlags.mono below) (parentPending.mono below) parentEarly slotsOk
    -- The block adds only its own votes.
    obtain ⟨blockFlags, blockPending⟩ :=
      votedParticipation_processBlock apart advancedFlags advancedPending own blockOk
    exact ⟨blockFlags, blockPending, advancedEarly.of_frame (frame_processBlock blockOk)⟩

/-- Some count of slot steps, then one more step, is that count plus one of slot steps. -/
private theorem advanceSlots_succ_of_advanceSlot :
    ∀ (count : Nat) {state mid after : BeaconState preset fork},
      advanceSlots config checks count state = .ok mid →
      advanceSlot config checks mid = .ok after →
        advanceSlots config checks (count + 1) state = .ok after
  | 0, _, _, _, computed, step => by
    simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    simp only [advanceSlots, bind_ok_iff]
    exact ⟨_, step, rfl⟩
  | count + 1, _, _, _, computed, step => by
    rw [advanceSlots, bind_ok_iff] at computed ⊢
    obtain ⟨next, nextOk, rest⟩ := computed
    exact ⟨next, nextOk, advanceSlots_succ_of_advanceSlot count rest step⟩

/-- A state some count of slot steps after a base is the base, or the base processed to a slot. -/
private theorem eq_or_processSlots_of_advanceSlots {count : Nat}
    {base state : BeaconState preset fork}
    (computed : advanceSlots config checks count base = .ok state) :
    state = base ∨ ∃ slot, processSlots config checks base slot = .ok state := by
  rcases count with _ | count
  · simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at computed
    exact .inl computed.symm
  · have slotNat := advanceSlots_slot _ computed
    simp only [processSlots, bind_ok_iff, ensure_ok_iff]
    -- The count of slots from the base to the state is the count of steps.
    exact .inr ⟨state.slot, (), UInt64.lt_iff_toNat_lt.mpr (by omega),
      by rwa [show state.slot.toNat - base.slot.toNat = count + 1 by omega]⟩

/-- Slot steps keep the current justified checkpoint, or the last step that changes it is found. -/
private theorem advanceSlots_last_justification {base : BeaconState preset fork} :
    -- Two counts of slot steps, and the states `start` and `final`.
    ∀ (count : Nat) {done : Nat} {start final : BeaconState preset fork},
      -- The state `start` is `done` slot steps after the base.
      advanceSlots config checks done base = .ok start →
      -- The state `final` is `count` slot steps after `start`.
      advanceSlots config checks count start = .ok final →
      -- The current justified checkpoint of `final` is that of `start`.
      final.currentJustifiedCheckpoint = start.currentJustifiedCheckpoint ∨
      -- Or a state `state` is some count `steps` of slot steps after the base.
      ∃ (state counted pulled : BeaconState preset fork) (steps : Nat),
        advanceSlots config checks steps base = .ok state ∧ state.slot < final.slot ∧
        -- Its slot is the last slot of an epoch.
        (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 ∧
        -- Caching that slot gives `counted`.
        processSlot state = .ok counted ∧
        -- Justification and finalization on `counted` give `pulled`.
        processJustificationAndFinalization config counted = .ok pulled ∧
        -- The current justified checkpoint of `pulled` is that of `final`.
        pulled.currentJustifiedCheckpoint = final.currentJustifiedCheckpoint ∧
        -- The current justified checkpoint of `counted` differs from that of `final`.
        counted.currentJustifiedCheckpoint ≠ final.currentJustifiedCheckpoint
  | 0, _, _, _, _, computed => by
    simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at computed
    exact .inl (computed ▸ rfl)
  | count + 1, done, start, final, before, computed => by
    simp only [advanceSlots, bind_ok_iff] at computed
    obtain ⟨next, step, rest⟩ := computed
    -- A later step that changes the checkpoint is the last one.
    rcases advanceSlots_last_justification count
        (advanceSlots_succ_of_advanceSlot done before step) rest with kept | changed
    swap
    · exact .inr changed
    have finalSlot := advanceSlots_slot count rest
    obtain ⟨run, rfl⟩ := advanceSlot_steps step
    have cachedKeeps := (frame_processSlot run.cachedOk).currentJustified
    by_cases same : run.epoched.currentJustifiedCheckpoint = start.currentJustifiedCheckpoint
    · exact .inl (kept.trans same)
    right
    obtain ⟨last, epochedOk⟩ | ⟨_, unchanged⟩ := processEpochIfLastSlot_cases run.epochedOk
    · -- The epoch step is justification, then steps that keep the checkpoint.
      obtain ⟨pulled, pulledOk, frame⟩ := processEpoch_frame epochedOk
      have lastNat := congrArg UInt64.toNat last
      rw [UInt64.toNat_mod, run.next_toNat] at lastNat
      refine ⟨start, run.cached, pulled, done, before, UInt64.lt_iff_toNat_lt.mpr ?_, lastNat,
        run.cachedOk, pulledOk, (kept.trans frame.currentJustified).symm, ?_⟩
      · rw [finalSlot]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by simp only [run.next_toNat]; omega)
      · rw [kept, cachedKeeps]
        exact Ne.symm same
    · -- Without the epoch step, the cached slot keeps the checkpoint.
      rw [unchanged] at same
      exact absurd cachedKeeps same

/-- A held state's current justified checkpoint after the anchor's epoch was set by one step. -/
private theorem Store.ForwardReachableWith.counted_of_blockState {store : Store preset}
    -- The handlers build the store from the anchor, with one check setting and a forward clock.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState) {checkpoint : Checkpoint}
    -- The epoch of the checkpoint is after the current epoch of the anchor state.
    (after : getCurrentEpoch anchorState < checkpoint.epoch) {root : Root}
    -- The store holds the state `held` for the block `root`.
    {held : BeaconState preset fork} (found : store.blockStates[root]? = some ⟨fork, held⟩)
    -- The current justified checkpoint of `held` is the checkpoint.
    (same : held.currentJustifiedCheckpoint = checkpoint) :
    -- The store holds a state `base` for some block `root`.
    ∃ (root : Root) (base counted pulled : BeaconState preset fork),
      store.blockStates[root]? = some ⟨fork, base⟩ ∧
      -- The state `counted` that justification runs on is `base` itself.
      (counted = base ∨
        -- Or the store holds a child `child` of `root`, under `childRoot`.
        ∃ (state : BeaconState preset fork) (childRoot : Root) (child : ForkedBeaconBlock preset),
          store.blocks[childRoot]? = some child ∧ child.parentRoot = root ∧
          -- A state `state` is at a slot before that of the child.
          state.slot < child.slot ∧
          -- That state is `base`, or `base` processed to a later slot.
          (state = base ∨ ∃ slot, processSlots config checks base slot = .ok state) ∧
          -- Its slot is the last slot of an epoch.
          (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 ∧
          -- Caching that slot gives `counted`.
          processSlot state = .ok counted) ∧
      -- Justification and finalization on `counted` give `pulled`.
      processJustificationAndFinalization config counted = .ok pulled ∧
      -- The current justified checkpoint of `pulled` is the checkpoint.
      pulled.currentJustifiedCheckpoint = checkpoint ∧
      -- The current justified checkpoint of `counted` differs from the checkpoint.
      counted.currentJustifiedCheckpoint ≠ checkpoint := by
  induction hslot : held.slot.toNat using Nat.strong_induction_on generalizing root held with
  | _ n ih =>
  obtain ⟨block, blockFound⟩ := reached.reachable.known_of_blockState found
  obtain ⟨block, rfl⟩ := reached.reachable.block_of_fork blockFound
  obtain ⟨kept, keptFound, isAnchor, notAnchor⟩ := reached.blockStatesFromParents blockFound
  simp only [found, Option.some.injEq, ForkedBeaconState.mk.injEq, heq_eq_eq, true_and]
      at keptFound
  subst keptFound
  by_cases anchored : block = anchorBlock
  · -- The anchor state's justified epoch is at most its previous epoch, so not after its epoch.
    have settled : held.currentJustifiedCheckpoint.epoch ≤ getPreviousEpoch anchorState := by
      rw [isAnchor anchored]
      exact sound.settled
    rw [same] at settled
    exact absurd (UInt64.le_trans settled (getPreviousEpoch_le _)) (UInt64.not_le.mpr after)
  obtain ⟨parent, _, engine, signed, rfl, message, parentFound, transition⟩ := notAnchor anchored
  obtain ⟨run, rfl⟩ := stateTransition_steps transition
  -- The block keeps the checkpoint of the state at its slot.
  have blockKeeps := (frame_processBlock run.block.processedOk).currentJustified
  have slotsOk := run.advancedOk
  simp only [processSlots, bind_ok_iff, ensure_ok_iff] at slotsOk
  obtain ⟨-, -, advancedOk⟩ := slotsOk
  rcases advanceSlots_last_justification _ (done := 0) rfl advancedOk with kept |
      ⟨state, counted, pulled, steps, reach, below, last, countedOk, pulledOk, pulledSame,
        countedOther⟩
  · -- No slot changes the checkpoint, so the parent state has it, at an earlier slot.
    obtain ⟨lower, atBlock⟩ := stateTransition_slot transition
    rw [← atBlock] at lower
    exact ih _ (hslot ▸ UInt64.lt_iff_toNat_lt.mp lower) parentFound
      (by rw [← kept, ← blockKeeps, same]) rfl
  · refine ⟨block.parentRoot, parent, counted, pulled, parentFound,
      .inr ⟨state, root, ⟨fork, block⟩, blockFound, rfl, ?_,
        eq_or_processSlots_of_advanceSlots reach, last, countedOk⟩, pulledOk, ?_, ?_⟩
    · show state.slot < block.slot
      rw [← message, ← run.advanced_slot]
      exact below
    · rw [pulledSame, ← blockKeeps, same]
    · rw [← same, blockKeeps]
      exact countedOther

/-- The store's justified checkpoint after the anchor's epoch was set anew by one justification. -/
theorem Store.ForwardReachableWith.justified_counted {store : Store preset}
    -- The handlers build the store from the anchor, with one check setting and a forward clock.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- The epoch of the justified checkpoint of the store is after the anchor's current epoch.
    (after : getCurrentEpoch anchorState < store.justifiedCheckpoint.epoch) :
    -- The store holds a state `base` for some block `root`.
    ∃ (root : Root) (base counted pulled : BeaconState preset fork),
      store.blockStates[root]? = some ⟨fork, base⟩ ∧
      -- The state `counted` that justification runs on is `base`, as when a tip is pulled up.
      (counted = base ∨
        -- Or the store holds a child `child` of `root`, under `childRoot`.
        ∃ (state : BeaconState preset fork) (childRoot : Root) (child : ForkedBeaconBlock preset),
          store.blocks[childRoot]? = some child ∧ child.parentRoot = root ∧
          -- A state `state` is at a slot before that of the child.
          state.slot < child.slot ∧
          -- That state is `base`, or `base` processed to a later slot.
          (state = base ∨ ∃ slot, processSlots config checks base slot = .ok state) ∧
          -- Its slot is the last slot of an epoch.
          (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 ∧
          -- Caching that slot gives `counted`.
          processSlot state = .ok counted) ∧
      -- Justification and finalization on `counted` give `pulled`.
      processJustificationAndFinalization config counted = .ok pulled ∧
      -- The current justified checkpoint of `pulled` is the justified checkpoint of the store.
      pulled.currentJustifiedCheckpoint = store.justifiedCheckpoint ∧
      -- The current justified checkpoint of `counted` differs from that of the store.
      counted.currentJustifiedCheckpoint ≠ store.justifiedCheckpoint := by
  rcases reached.reachable.justified_origins _ (.inl rfl) with ⟨_, -, anchored⟩ |
      ⟨root, state, found, same⟩ | ⟨root, state, pulled, found, pulledOk, same⟩
  · -- The anchor checkpoint is at the anchor's epoch.
    rw [anchored] at after
    exact absurd after (UInt64.lt_irrefl _)
  · exact reached.counted_of_blockState sound after found same.symm
  · by_cases kept : state.currentJustifiedCheckpoint = store.justifiedCheckpoint
    · exact reached.counted_of_blockState sound after found kept
    · exact ⟨root, state, state, pulled, found, .inl rfl, pulledOk, same.symm, kept⟩

/-- Caching a slot keeps the root read at an earlier slot that stays in the buffer of roots.

The cache writes only the position of the state's own slot.

A slot exactly one buffer length earlier shares that position, so it is excluded. -/
private theorem getBlockRootAtSlot_of_processSlot {state counted : BeaconState preset fork}
    {query : Slot} {root : Root}
    (cached : processSlot state = .ok counted)
    (read : getBlockRootAtSlot counted query = .ok root)
    (recent : state.slot.toNat < query.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat) :
    getBlockRootAtSlot state query = .ok root := by
  obtain ⟨_, -, written⟩ := processSlot_blockRoots cached
  obtain ⟨before, fits, within, readOk⟩ := getBlockRootAtSlot_ok_iff.mp read
  rw [processSlot_slot cached] at before within
  -- The written position and the read position differ modulo the buffer length.
  have other : state.slot % preset.SLOTS_PER_HISTORICAL_ROOT ≠
      query % preset.SLOTS_PER_HISTORICAL_ROOT := by
    intro same
    have same' := congrArg UInt64.toNat same
    rw [UInt64.toNat_mod, UInt64.toNat_mod] at same'
    exact Nat.mod_ne_of_sub_lt before (by omega) same'
  rw [readCircular_writeCircular_of_ne written other] at readOk
  exact getBlockRootAtSlot_ok_iff.mpr ⟨before, fits, within, readOk⟩

/-- A history root read after empty slots from a held state agrees with the ancestor walk.

The anchor's latest header must be the anchor block's, with a zero state root. -/
private theorem Store.ReachableAt.processSlots_history_ancestor {store : Store preset}
    -- The handlers build the store from the anchor.
    (reachable : Store.ReachableAt config anchorState anchorBlock store)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The latest header of the anchor state is that of the anchor block, save the state root.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    -- The state root of that header is zero.
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- No block that the store holds has a zero state root.
    (nonzero : ∀ (r : Root) (b : ForkedBeaconBlock preset), store.blocks[r]? = some b →
      b.stateRoot ≠ Vector.replicate 32 0)
    {root readRoot : Root} {state advanced : BeaconState preset fork} {slot query : Slot}
    -- The store holds the state `state` for the block `root`.
    (stored : store.blockStates[root]? = some ⟨fork, state⟩)
    -- The slots process `state` to the later slot `slot`, which gives `advanced`.
    (computed : processSlots config checks state slot = .ok advanced)
    -- The state `advanced` reads `readRoot` as the block root at the slot `query`.
    (read : getBlockRootAtSlot advanced query = .ok readRoot)
    -- The slot `query` is at or after the slot of the anchor state.
    (later : anchorState.slot ≤ query) :
    -- The ancestor of `root` at the slot `query` has the root `readRoot`.
    (·.root) <$> store.getAncestor fork { root } query = .ok readRoot := by
  have lookahead : lookaheadState config checks state slot = .ok advanced :=
    lookaheadState_eq_ok_iff.mpr (.inl ⟨(processSlots_slot computed).1, computed⟩)
  by_cases old : query < state.slot
  -- An earlier slot was already in the held state's history.
  · have run := computed
    simp only [processSlots, bind_ok_iff, ensure_ok_iff] at run
    obtain ⟨_, -, advancedOk⟩ := run
    exact reachable.blockState_history_ancestor (UInt64.le_of_eq anchorSlot) nonzero stored
      (getBlockRootAtSlot_of_advanceSlots advancedOk read old) later _
  · obtain ⟨block, found⟩ := reachable.known_of_blockState stored
    obtain ⟨block, rfl⟩ := reachable.block_of_fork found
    -- The held state's header is its block's, with a zero state root, anchor included.
    have zero : state.latestBlockHeader.stateRoot = Vector.replicate 32 0 := by
      by_cases same : block = anchorBlock
      · obtain ⟨post, postOk, anchored, -⟩ := reachable.blockStatesFromParents found
        simp only [stored, Option.some.injEq, ForkedBeaconState.mk.injEq, heq_eq_eq, true_and]
            at postOk
        rw [postOk, anchored same]
        exact anchorZero
      · rw [(reachable.blockState_header found stored same).2.2.choose_spec.2]
    obtain ⟨-, headerSlot, proposer, parent, body⟩ :=
      reachable.blockState_latestBlockHeader anchorSlot anchorHeader found stored
    have stateRooted := reachable.blockState_root found stored
    simp only [ForkedBeaconBlock.stateRoot_mk] at stateRooted
    -- Empty slots fill the zero state root with the block's state root.
    have filled := processSlots_latestBlockHeader_of_zero zero stateRooted
      (nonzero _ _ found) computed
    have cachedRoot := getBlockRootAtSlot_processSlots_header stateRooted (nonzero _ _ found)
      computed read (UInt64.not_lt.mp old)
    -- So the root read is the block's own root, which the store holds.
    have blockHash := (BeaconBlock.hashTreeRoot_header body).trans (reachable.root found)
    simp only [filled, headerSlot, proposer, parent, blockHash, Except.ok.injEq] at cachedRoot
    rw [cachedRoot] at found
    exact reachable.lookahead_history_ancestor_of_held (UInt64.le_of_eq anchorSlot) nonzero
      reachable stored found lookahead read later _

/-- A block root that a counted state reads after the anchor slot is held. -/
theorem Store.ForwardReachableWith.counted_history {store : Store preset}
    -- The handlers build the store from the anchor, all with the signature checks `checks`.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor's latest header must be the anchor block's, which the anchor store does not check.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    -- Its state root is zero as in a block's post-state, also not checked by the anchor store.
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- No block that the store holds has a zero state root.
    (nonzero : ∀ (r : Root) (b : ForkedBeaconBlock preset), store.blocks[r]? = some b →
      b.stateRoot ≠ Vector.replicate 32 0)
    {root readRoot : Root} {base state counted : BeaconState preset fork} {slot : Slot}
    {epoch : Epoch}
    -- The store holds the state `base` of the root `root`.
    (held : store.blockStates[root]? = some ⟨fork, base⟩)
    -- The state `state` is `base`, or `base` processed up to the slot `slot`.
    (advanced : state = base ∨ processSlots config checks base slot = .ok state)
    -- The counted state is `base`, or `state` after one slot step, which caches its roots.
    (cached : counted = base ∨ processSlot state = .ok counted)
    -- When the count caches a slot, the read slot must stay less than one buffer length behind.
    (recent : processSlot state = .ok counted → ∀ start,
      -- The read slot `start` is the first slot of the epoch.
      computeStartSlotAtEpoch preset epoch = .ok start →
        -- The state's slot, where caching writes, is less than `start` plus one buffer length.
        state.slot.toNat < start.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The counted state gives `readRoot` as the block root at the start of the epoch.
    (read : getBlockRoot counted epoch = .ok readRoot)
    -- The start of the epoch is at or after the slot of the anchor state.
    (afterAnchor : ∀ start, computeStartSlotAtEpoch preset epoch = .ok start →
      anchorState.slot ≤ start) :
    -- The store holds a block at the read root.
    (∃ b, store.blocks[readRoot]? = some b) ∧
      -- The store's walk from the held root reaches the read root.
      store.getCheckpointBlock fork root epoch = .ok readRoot := by
  have reachable := reached.reachable
  obtain ⟨start, startOk, startRead⟩ := getBlockRoot_ok_iff.mp read
  have later := afterAnchor start startOk
  have ancestorLe := UInt64.le_of_eq anchorSlot
  -- Every case reduces to the walk from the held root at the start of the epoch.
  have walk : (·.root) <$> store.getAncestor fork ⟨root, .pending⟩ start = .ok readRoot := by
    rcases cached with rfl | cachedOk
    · exact reachable.blockState_history_ancestor ancestorLe nonzero held startRead later _
    · have stateRead := getBlockRootAtSlot_of_processSlot cachedOk startRead
        (recent cachedOk start startOk)
      rcases advanced with rfl | slotsOk
      · exact reachable.blockState_history_ancestor ancestorLe nonzero held stateRead later _
      · exact reachable.processSlots_history_ancestor anchorSlot anchorHeader anchorZero nonzero
          held slotsOk stateRead later
  cases ancestor : store.getAncestor fork ⟨root, .pending⟩ start with
  | error error => simp [ancestor, Functor.map, Except.map] at walk
  | ok node =>
    simp only [ancestor, Functor.map, Except.map, Except.ok.injEq] at walk
    obtain ⟨block, found, -⟩ := Store.getAncestor_le ancestor
    refine ⟨⟨block, walk ▸ found⟩, ?_⟩
    simp [Store.getCheckpointBlock, startOk, ancestor, walk, Except.mapError, bind,
      Except.bind, pure, Except.pure]

/-! ## The state of a vote's target, and the vote as a statement -/

/-- The state of a vote's target runs to a held parent state advanced to a later slot. -/
theorem Store.ForwardReachableWith.target_run_of_parent {store : Store preset}
    -- The handlers build the store from the anchor, with one check setting and a forward clock.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The roots, states, epoch and slots of the run.
    {parentRoot targetRoot : Root} {slot : Slot}
    {parent advanced base : BeaconState preset fork} {epoch : Epoch} {start : Slot}
    -- The store holds the state `parent` for the block `parentRoot`.
    (parentHeld : store.blockStates[parentRoot]? = some ⟨fork, parent⟩)
    -- The slots process `parent` to the later slot `slot`, which gives `advanced`.
    (slotsOk : processSlots config checks parent slot = .ok advanced)
    -- The epoch starts at the slot `start`.
    (startOk : computeStartSlotAtEpoch preset epoch = .ok start)
    -- That start is before the slot `slot`.
    (before : start < slot)
    -- The target root is the checkpoint block of `parentRoot` for the epoch.
    (target : store.getCheckpointBlock fork parentRoot epoch = .ok targetRoot)
    -- The store holds the state `base` for the target root.
    (baseFound : store.blockStates[targetRoot]? = some ⟨fork, base⟩) :
    -- The state `base`, advanced to the slot `start` unless already there or later, is `boundary`.
    ∃ boundary, lookaheadState config checks base start = .ok boundary ∧
      -- The run keeps every earlier key, the fork versions and the genesis validators root.
      RunKept boundary advanced ∧ SigningContextKept boundary advanced := by
  have reachable := reached.reachable
  -- The parent block is held.
  obtain ⟨parentBlock, parentFound⟩ := reachable.known_of_blockState parentHeld
  -- The relation that the run keeps.
  let R := fun (s t : BeaconState preset fork) => RunKept s t ∧ SigningContextKept s t
  have toAdvanced : R parent advanced :=
    ⟨runKept_processSlots slotsOk, signingContextKept_processSlots slotsOk⟩
  by_cases late : start < parentBlock.slot
  · -- The target is at or below the parent's slot: the checkpoint prefix runs to the parent.
    obtain ⟨boundary, boundaryOk, toParent⟩ :=
      reached.relation_of_checkpointPrefix (checkpoint := ⟨epoch, targetRoot⟩) R
        (fun s => ⟨RunKept.refl s, SigningContextKept.refl s⟩)
        (fun one two => ⟨one.1.trans two.1, one.2.trans two.2⟩)
        (fun ok => ⟨runKept_stateTransition ok, signingContextKept_stateTransition ok⟩)
        (fun midOk atOrAfter ok => relation_of_processSlots_of_stateTransition R
          (fun one two => ⟨one.1.trans two.1, one.2.trans two.2⟩)
          (fun ok => ⟨runKept_processSlots ok, signingContextKept_processSlots ok⟩)
          (fun ok => ⟨runKept_processBlock ok, signingContextKept_processBlock ok⟩)
          midOk atOrAfter ok)
        anchorSlot target parentFound startOk (UInt64.le_of_lt late) baseFound parentHeld
    exact ⟨boundary, boundaryOk, toParent.1.trans toAdvanced.1, toParent.2.trans toAdvanced.2⟩
  · -- The parent is at or below the start, so it is the target.
    have walk :
        (·.root) <$> store.getAncestor fork ⟨parentRoot, .pending⟩ start = .ok targetRoot := by
      simp only [Store.getCheckpointBlock, startOk, Except.mapError, bind, Except.bind] at target
      exact target
    rw [Store.getAncestor_of_le parentFound (UInt64.not_lt.mp late)] at walk
    simp only [Functor.map, Except.map, Except.ok.injEq] at walk
    rw [← walk, parentHeld] at baseFound
    simp only [Option.some.injEq, ForkedBeaconState.mk.injEq, heq_eq_eq, true_and] at baseFound
    subst baseFound
    by_cases belowStart : parent.slot < start
    · -- The slots to the start are the first part of the slots to the later slot.
      obtain ⟨mid, midOk, restOk⟩ := processSlots_split belowStart before slotsOk
      exact ⟨mid, lookaheadState_eq_ok_iff.mpr (.inl ⟨belowStart, midOk⟩),
        runKept_processSlots restOk, signingContextKept_processSlots restOk⟩
    · exact ⟨parent, lookaheadState_eq_ok_iff.mpr (.inr ⟨UInt64.not_lt.mp belowStart, rfl⟩),
        toAdvanced⟩

/-- The state of a vote's target runs to the state before a held block that carries the vote. -/
private theorem Store.ForwardReachableWith.target_run {store : Store preset}
    -- The handlers build the store from the anchor, with one check setting and a forward clock.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The roots, the block, the states, the epoch, the slot and the payload status of the run.
    {blockRoot targetRoot : Root} {block : ForkedBeaconBlock preset}
    {parent advanced base : BeaconState preset fork} {epoch : Epoch} {start : Slot}
    {status : PayloadStatus}
    -- The store holds `block` under `blockRoot`.
    (found : store.blocks[blockRoot]? = some block)
    -- The store holds the state `parent` for the parent of the block.
    (parentHeld : store.blockStates[block.parentRoot]? = some ⟨fork, parent⟩)
    -- The slots process `parent` to the slot of the block, which gives `advanced`.
    (slotsOk : processSlots config checks parent block.slot = .ok advanced)
    -- The epoch starts at the slot `start`.
    (startOk : computeStartSlotAtEpoch preset epoch = .ok start)
    -- That start is before the slot of the block.
    (before : start < block.slot)
    -- The ancestor of the block at the slot `start` has the target root.
    (walk : (·.root) <$>
      store.getAncestor fork { root := blockRoot, payloadStatus := status } start = .ok targetRoot)
    -- The store holds the state `base` for the target root.
    (baseFound : store.blockStates[targetRoot]? = some ⟨fork, base⟩) :
    -- The state `base`, advanced to the slot `start` unless already there or later, is `boundary`.
    ∃ boundary, lookaheadState config checks base start = .ok boundary ∧
      -- The run keeps every earlier key, the fork versions and the genesis validators root.
      RunKept boundary advanced ∧ SigningContextKept boundary advanced := by
  have reachable := reached.reachable
  -- The parent block is held, below the block.
  obtain ⟨parentBlock, parentFound⟩ := reachable.known_of_blockState parentHeld
  have parentLe := reachable.slot_le_of_blockState anchorSlot parentFound parentHeld
  have parentLt : parent.slot < block.slot := (processSlots_slot slotsOk).1
  have lower : parentBlock.slot < block.slot := UInt64.lt_of_le_of_lt parentLe parentLt
  -- The walk from the block steps to its parent, so the target is the parent's checkpoint block.
  rw [Store.getAncestor_step found (UInt64.not_le.mpr before) parentFound lower,
    Store.getAncestor_root ⟨block.parentRoot, parentPayloadStatus fork block parentBlock⟩ .pending]
    at walk
  have target : store.getCheckpointBlock fork block.parentRoot epoch = .ok targetRoot := by
    simp only [Store.getCheckpointBlock, startOk, Except.mapError, bind, Except.bind]
    exact walk
  exact reached.target_run_of_parent anchorSlot parentHeld slotsOk startOk before target baseFound

/-- The least inclusion delay of an attestation is at least one slot, before PQ and from PQ.

So an attestation in a block is of an earlier slot than the block. -/
structure Preset.InclusionDelayPositive (preset : Preset) : Prop where
  delay : 1 ≤ preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat
  delayPq : 1 ≤ preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat

/-- At each fork the least inclusion delay is at least one slot. -/
theorem Preset.InclusionDelayPositive.atFork {preset : Preset}
    (positive : preset.InclusionDelayPositive) (fork : Fork) :
    1 ≤ (minAttestationInclusionDelay preset fork).toNat := by
  unfold minAttestationInclusionDelay
  split
  · exact positive.delayPq
  · exact positive.delay

/-- The mainnet inclusion delay is positive. -/
theorem Preset.inclusionDelayPositive_mainnet : Preset.mainnet.InclusionDelayPositive := by
  constructor <;> decide

/-- The minimal inclusion delay is positive. -/
theorem Preset.inclusionDelayPositive_minimal : Preset.minimal.InclusionDelayPositive := by
  constructor <;> decide

end EthLib.Consensus

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- A vote of a held block, for a target the store reaches, is a statement of a sent message. -/
theorem Execution.exists_sent_of_votesBelow {anchor : Store preset}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts from the anchor.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- A slot has a positive duration.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- There are more than `MIN_SEED_LOOKAHEAD + 2` epochs of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The least inclusion delay of an attestation is at least one slot.
    (delay : preset.InclusionDelayPositive)
    -- The validator `w` is honest.
    {w : ValidatorIndex} (honest : w ∈ J) {k : ℕ}
    -- No block that its store holds at event `k` has the parent root of the anchor.
    (absent : ((e.world k).state w).blocks[anchorBlock.parentRoot]? = none)
    -- Each held state is before the first slot of the next fork, if any.
    (early : ∀ next ∈ config.nextConsensusFork fork,
      ∀ (root : Root) (state : BeaconState preset fork),
      ((e.world k).state w).blockStates[root]? = some ⟨fork, state⟩ →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    {root : Root} {vote : ValidatorIndex × AttestationData} {slot : Slot}
    -- An attestation of a held block at or below `root` casts the vote.
    (cast : vote ∈ ((e.world k).state w).votesBelow fork config checks root)
    -- The store's checkpoint block of the target epoch, on the chain of `root`, is the target root.
    (target : ((e.world k).state w).getCheckpointBlock fork root vote.2.target.epoch =
      .ok vote.2.target.root)
    -- The current slot of the store is `slot`.
    (slotOk : ((e.world k).state w).getCurrentSlot config = .ok slot) :
    -- Some message sent in the first `k` events carries the vote among its statements.
    ∃ m ∈ (e.world k).sent, vote ∈ statements config checks anchorState anchorBlock m ∧
      -- The slot of the vote is before the store's current slot, by the inclusion delay.
      vote.2.slot < slot := by
  have reached := e.forwardReachableWith
    (fun u hu => (start u hu) ▸ Store.ForwardReachableWith.anchor anchored) k w honest
  have reachable := reached.reachable
  obtain ⟨blockRoot, block, parent, advanced, found, below, parentHeld, slotsOk, attestation,
    included, dataEq, indices, indicesOk, member⟩ := cast
  -- The block is not the anchor, whose parent the store does not hold.
  have notAnchor : block ≠ anchorBlock := by
    rintro rfl
    obtain ⟨_, held⟩ := reachable.known_of_blockState parentHeld
    rw [absent] at held
    cases held
  rcases e.exists_signed_of_blocks found with ⟨initial, -⟩ |
      ⟨signed, pre, post, seen, message, -, preHeld, transitioned, -⟩
  · -- The store at the start holds only the anchor block.
    obtain ⟨anchorRoot, -, blocks, -⟩ := getForkchoiceStore_maps anchored
    rw [start w honest, blocks, Std.TreeMap.getElem?_insert] at initial
    split at initial
    · exact (notAnchor (by simpa using (Option.some.inj initial).symm)).elim
    · simp at initial
  simp only [Forked.mk.injEq, heq_eq_eq, true_and] at message
  simp only [ForkedBeaconBlock.parentRoot_mk] at preHeld
  rw [parentHeld, Option.some.injEq] at preHeld
  subst preHeld
  -- The parent's state is of the store fork, so the slots cross no upgrade.
  obtain ⟨transitionRun, -⟩ :=
    stateTransition_steps (stateTransition_of_stateTransitionAcross transitioned)
  have slotsOk' := transitionRun.advancedOk
  have blockOk := transitionRun.block.processedOk
  rw [message] at slotsOk' blockOk
  rw [slotsOk, Except.ok.injEq] at slotsOk'
  -- The block ran on the state at its slot, which the slots reach.
  --
  -- Rewrite the left side only: the run's type names the state at the slot.
  conv at blockOk => lhs; rw [← slotsOk']
  -- The block accepted the attestation, in a recent epoch and late enough.
  --
  -- Before PQ it checked the signature on its own state.
  obtain ⟨input, started, recent, epochEq, late, checkedAt⟩ :=
    processBlock_attestation_checked apart blockOk included
  have blockSlot : advanced.slot = block.slot := (processSlots_slot slotsOk).2
  -- The target is the store's walk from the root, at the start of the target epoch.
  have targetCopy := target
  simp only [Store.getCheckpointBlock, bind_ok_iff, mapError_ok_iff, pure, Except.pure,
    Except.ok.injEq] at targetCopy
  obtain ⟨first, firstOk, node, walk, rooted⟩ := targetCopy
  rw [dataEq] at firstOk rooted
  have firstNat := (computeStartSlotAtEpoch_ok_iff.mp firstOk).2
  have firstLe : first.toNat ≤ attestation.data.slot.toNat := by
    rw [firstNat, epochEq]
    simp only [computeEpochAtSlot, UInt64.toNat_div]
    exact Nat.div_mul_le_self _ _
  have delayNat := delay.atFork fork
  have before : first < block.slot := UInt64.lt_iff_toNat_lt.mpr (by
    rw [← blockSlot]
    omega)
  -- The walk from the root passes the block, so the target is the block's walk too.
  obtain ⟨reach, reachWalk, reachRoot⟩ := Store.getAncestor_of_isAncestor found below
  rw [Store.getAncestor_trans (UInt64.le_of_lt before) reachWalk] at walk
  have blockWalk : (·.root) <$> ((e.world k).state w).getAncestor fork
      ⟨blockRoot, reach.payloadStatus⟩ first = .ok attestation.data.target.root := by
    rw [← reachRoot, ← Store.getAncestor_root, walk]
    simp [Functor.map, Except.map, rooted]
  obtain ⟨targetBlock, targetFound, -⟩ := Store.getAncestor_le walk
  rw [rooted] at targetFound
  obtain ⟨value, atFork⟩ := reachable.block_of_fork targetFound
  obtain ⟨base, baseFound, -, -⟩ := reachable.blockStatesFromParents (atFork ▸ targetFound)
  obtain ⟨boundary, boundaryOk, run, keys⟩ := reached.target_run (UInt64.le_of_eq anchorSlot)
    found parentHeld slotsOk firstOk before blockWalk baseFound
  -- The target state reads the same attesters, as the run keeps the committees of the epoch.
  have boundaryLe : first ≤ boundary.slot := by
    rcases lookaheadState_eq_ok_iff.mp boundaryOk with ⟨-, boundaryOk⟩ | ⟨late, rfl⟩
    · exact UInt64.le_of_eq (processSlots_slot boundaryOk).2.symm
    · exact late
  have epochNat : (computeEpochAtSlot preset attestation.data.slot).toNat ≤
      (getCurrentEpoch boundary).toNat := by
    rw [← epochEq, getCurrentEpoch_toNat]
    have := UInt64.le_iff_toNat_le.mp boundaryLe
    rw [firstNat] at this
    exact (Nat.le_div_iff_mul_le positive).mpr this
  have recentNat : (getCurrentEpoch advanced).toNat ≤
      (computeEpochAtSlot preset attestation.data.slot).toNat + 1 := by
    rw [← epochEq]
    rcases recent with previous | current
    · rw [previous, getPreviousEpoch_toNat]
      omega
    · rw [current]
      omega
  have epochFits := (computeEpochAtSlot preset attestation.data.slot).toNat_lt
  have attesters := run.getAttestingIndices_eq (config := config) (attestation := attestation)
    (by omega)
    (UInt64.le_iff_toNat_le.mpr (by rw [activityFixedEpoch_toNat]; omega)) (by omega)
  -- The target state reads an indexed form of the attesters, with the data of the attestation.
  obtain ⟨indexed', listed, indexedData, signedAt, attestersAt⟩ :
      ∃ indexed' : IndexedAttestation preset fork,
        indexed'.attestingIndices.data = indices.toArray ∧ indexed'.data = attestation.data ∧
        (∀ before : fork < .pq,
          getIndexedAttestation config boundary attestation (.absent before) = .ok indexed' ∧
            isValidIndexedAttestation config checks boundary indexed' = .ok true) ∧
        (.pq ≤ fork →
          getAttestingIndices config boundary attestation =
              .ok indexed'.attestingIndices.data.toList ∧
            indexed'.attestingIndices.data.toList ≠ [] ∧ indexed'.data = attestation.data) := by
    by_cases bls : fork < .pq
    · obtain ⟨checked, indexed, site, indexedOk, valid⟩ := checkedAt bls
      have boundaryIndexed :
          getIndexedAttestation config boundary attestation (.absent bls) = .ok indexed := by
        rw [← indexedOk]
        simp only [getIndexedAttestation, ← attesters]
      -- The signature checked in the block holds in the target state.
      --
      -- The check reads only the signers' keys, the fork versions and the genesis validators root.
      --
      -- The run from the target state to the block keeps those.
      have frame : Frame advanced checked :=
        (frame_operationsInput started).toFrame.trans site.frame
      obtain ⟨indexed', indexedOk', listed, indexedData, -⟩ :=
        getIndexedAttestation_of_getAttestingIndices (.absent bls)
          (attesters.symm.trans indicesOk)
      have same : indexed' = indexed := Except.ok.inj (indexedOk'.symm.trans boundaryIndexed)
      subst same
      have boundaryValid : isValidIndexedAttestation config checks boundary indexed' = .ok true :=
        isValidIndexedAttestation_of_keys bls valid (List.prefix_refl _)
          (keys.keys.trans frame.pubkeysPrefix)
          (keys.forkVersions.symm.trans frame.forkVersions.symm)
          (keys.genesisValidatorsRoot.symm.trans frame.genesisValidatorsRoot.symm)
          (fun index inside => by
            rw [listed] at inside
            exact lt_size_of_mem_getActiveValidatorIndices
              (mem_getActiveValidatorIndices_of_getAttestingIndices
                (attesters.symm.trans indicesOk) (by simpa using inside)))
      exact ⟨indexed', listed, indexedData, fun _ => ⟨boundaryIndexed, boundaryValid⟩,
        fun later => absurd later (Nat.not_le.mpr bls)⟩
    · -- From PQ the target state reads the attesters, and the vote names one of them.
      obtain ⟨indexed', -, listed, indexedData, -⟩ :=
        getIndexedAttestation_of_getAttestingIndices (fun _ => ⟨#[], Nat.zero_le _⟩)
          (attesters.symm.trans indicesOk)
      have attestersEq : indexed'.attestingIndices.data.toList = indices := by
        rw [listed, List.toList_toArray]
      refine ⟨indexed', listed, indexedData, fun pq => absurd pq bls,
        fun _ => ⟨?_, ?_, indexedData⟩⟩
      · rw [attestersEq]
        exact attesters.symm.trans indicesOk
      · rw [attestersEq]
        exact List.ne_nil_of_mem member
  -- The store reads the attestation in that state, before PQ with a valid signature.
  --
  -- The block's own state is held at its slot, so the start of the target epoch is before the fork.
  obtain ⟨blockState, blockStateFound, -⟩ := reachable.blockStatesFromParents found
  have blockStateSlot := reachable.blockState_slot_eq anchorSlot found blockStateFound
  have computed : ((e.world k).state w).computeCheckpointState config checks
      attestation.data.target = .ok ⟨fork, boundary⟩ :=
    Store.forkedBlockStateAtEpoch_of_lookaheadState baseFound firstOk (fun next scheduled => by
      have := early next scheduled _ _ blockStateFound
      rw [blockStateSlot] at this
      exact Nat.lt_trans (UInt64.lt_iff_toNat_lt.mp before) this) boundaryOk
  obtain ⟨withTarget, targetState, stored, read⟩ :=
    Store.exists_storeTargetCheckpointState computed
  have targetOk := e.targetState_fixedChecks anchored start honest stored read
  rw [show ((e.world k).state w).forkedBlockStateAtEpoch config checks attestation.data.target.root
    attestation.data.target.epoch = .ok ⟨fork, boundary⟩ from computed, Except.ok.injEq] at targetOk
  subst targetOk
  -- So the vote is a statement of the block in the sense of the network model.
  have reads : ReadsAttestation config checks ((e.world k).state w) attestation indexed' :=
    ⟨withTarget, _, stored, read, signedAt, attestersAt⟩
  -- The block's message is in the store's view, so it was sent.
  --
  -- The block's message carries the vote, and the block came before the store's slot.
  refine ⟨.block signed, e.view_subset_sent k w seen, .inl ⟨attestation, message ▸ included,
    _, indexed', reachable, reads, ?_, ?_⟩, ?_⟩
  · rw [listed]
    simpa using member
  · rw [dataEq, indexedData]
  · obtain ⟨current, currentOk, blocks, -⟩ :=
      reached.forwardReachable.slots_le_current slots (UInt64.le_of_eq anchorSlot)
    rw [slotOk, Except.ok.injEq] at currentOk
    subst currentOk
    have : block.slot.toNat ≤ slot.toNat :=
      UInt64.le_iff_toNat_le.mp (blocks blockRoot ⟨fork, block⟩ found)
    rw [dataEq]
    exact UInt64.lt_iff_toNat_lt.mpr (by rw [← blockSlot] at this; omega)

end EthLib.Consensus.Models.Network
