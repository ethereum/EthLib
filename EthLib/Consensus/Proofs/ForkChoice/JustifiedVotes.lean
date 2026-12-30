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

A store's justified or finalized checkpoint after the anchor was justified by one count of votes.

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
def Store.votesBelow (store : Store preset fork) (config : Config) (checks : SignatureChecks)
    (root : Root) : Set (ValidatorIndex × AttestationData) :=
  {vote | ∃ (blockRoot : Root) (block : BeaconBlock preset fork)
      (parent advanced : BeaconState preset fork),
    store.blocks[blockRoot]? = some block ∧
    store.isAncestor { root } { root := blockRoot } = .ok true ∧
    store.blockStates[block.parentRoot]? = some parent ∧
    processSlots config checks parent block.slot = .ok advanced ∧
    vote ∈ blockVotes advanced block}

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
    (pending : PendingVoted votes state)
    -- In the first two epochs, the two justified checkpoints of `state` are equal.
    (early : JustifiedEarly state)
    -- The slots process `state` to the later slot `slot`, which gives `after`.
    (computed : processSlots config checks state slot = .ok after) :
    -- From Altair, each target flag of `after` comes from a vote of `votes`.
    TargetFlagsVoted votes after ∧
      -- Before Altair, each pending attestation of `after` is a vote of `votes` for its link.
      PendingVoted votes after ∧
      -- In the first two epochs, the two justified checkpoints of `after` are equal.
      JustifiedEarly after := by
  simp only [processSlots, bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨_, -, slots⟩ := computed
  exact ⟨TargetFlagsVoted.of_advanceSlots positive window early flags slots,
    fun before => PendingVoted.of_advanceSlots before apart early pending slots before,
    early.of_advanceSlots slots⟩

/-- The participation of a held state is backed by two kinds of votes. -/
theorem Store.ForwardReachableWith.held_participation {store : Store preset fork}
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
    (pending : PendingVoted votes anchorState)
    -- In the first two epochs, the two justified checkpoints of the anchor state are equal.
    (early : JustifiedEarly anchorState)
    {root : Root} {base : BeaconState preset fork}
    -- The store holds the state `base` for the block `root`.
    (held : store.blockStates[root]? = some base) :
    -- From Altair, each target flag of `base` comes from a vote of one of the two sets below.
    TargetFlagsVoted ({vote | vote.2.target.epoch ≤ getCurrentEpoch anchorState} ∪
        -- The second set holds the votes of the held blocks at or below `root`.
        store.votesBelow config checks root) base ∧
      -- Before Altair, each pending attestation of `base` is a vote of those sets for its link.
      PendingVoted ({vote | vote.2.target.epoch ≤ getCurrentEpoch anchorState} ∪
        store.votesBelow config checks root) base ∧
      -- In the first two epochs, the two justified checkpoints of `base` are equal.
      JustifiedEarly base := by
  have reachable := reached.reachable
  induction hslot : base.slot.toNat using Nat.strong_induction_on generalizing root base with
  | _ n ih =>
  obtain ⟨block, found⟩ := reachable.known_of_blockState held
  obtain ⟨kept, keptFound, isAnchor, notAnchor⟩ := reached.blockStatesFromParents found
  rw [held, Option.some.injEq] at keptFound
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
      (Store.Reachable.slot_le_of_blockState anchorSlot reachable parentKnown parentFound)
      lowerSlot
    have below : {vote : ValidatorIndex × AttestationData |
          vote.2.target.epoch ≤ getCurrentEpoch anchorState} ∪
        store.votesBelow config checks block.parentRoot ⊆
        {vote | vote.2.target.epoch ≤ getCurrentEpoch anchorState} ∪
          store.votesBelow config checks root := by
      refine Set.union_subset_union_right _ ?_
      rintro vote ⟨blockRoot, voter, parent, voterAdvanced, voterFound, descends, rest⟩
      exact ⟨blockRoot, voter, parent, voterAdvanced, voterFound,
        Store.isAncestor_of_parent found parentKnown parentLower descends, rest⟩
    -- The block's own votes are below its root, as it descends from itself.
    have own : blockVotes run.advanced block ⊆
        {vote | vote.2.target.epoch ≤ getCurrentEpoch anchorState} ∪
          store.votesBelow config checks root := fun vote cast =>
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

/-- One count over held data set the checkpoint as the current justified one.

The count ran on a held state, or at the last slot of an epoch on the way to a held child. -/
private def Store.CountedBy (store : Store preset fork) (config : Config)
    (checks : SignatureChecks) (checkpoint : Checkpoint) : Prop :=
  ∃ (root : Root) (base counted pulled : BeaconState preset fork),
    store.blockStates[root]? = some base ∧
    (counted = base ∨
      ∃ (state : BeaconState preset fork) (childRoot : Root) (child : BeaconBlock preset fork),
        store.blocks[childRoot]? = some child ∧ child.parentRoot = root ∧
        state.slot < child.slot ∧
        (state = base ∨ ∃ slot, processSlots config checks base slot = .ok state) ∧
        (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 ∧
        processSlot state = .ok counted) ∧
    processJustificationAndFinalization counted = .ok pulled ∧
    pulled.currentJustifiedCheckpoint = checkpoint ∧
    counted.currentJustifiedCheckpoint ≠ checkpoint

/-- The three checkpoints of a state share one property. -/
private structure CheckpointFields (Q : Checkpoint → Prop) (state : BeaconState preset fork) :
    Prop where
  previousJustified : Q state.previousJustifiedCheckpoint
  currentJustified : Q state.currentJustifiedCheckpoint
  finalized : Q state.finalizedCheckpoint

/-- A step that keeps the checkpoints keeps the property. -/
private theorem CheckpointFields.of_frame {Q : Checkpoint → Prop}
    {state after : BeaconState preset fork} (fields : CheckpointFields Q state)
    (frame : Frame state after) : CheckpointFields Q after where
  previousJustified := by rw [frame.previousJustified]; exact fields.previousJustified
  currentJustified := by rw [frame.currentJustified]; exact fields.currentJustified
  finalized := by rw [frame.finalized]; exact fields.finalized

/-- A count keeps the property when a checkpoint it newly justifies has it. -/
private theorem CheckpointFields.of_count {Q : Checkpoint → Prop}
    {state after : BeaconState preset fork} (fields : CheckpointFields Q state)
    (counted : processJustificationAndFinalization state = .ok after)
    (new : after.currentJustifiedCheckpoint ≠ state.currentJustifiedCheckpoint →
      Q after.currentJustifiedCheckpoint) : CheckpointFields Q after := by
  have current : Q after.currentJustifiedCheckpoint := by
    by_cases same : after.currentJustifiedCheckpoint = state.currentJustifiedCheckpoint
    · rw [same]; exact fields.currentJustified
    · exact new same
  rcases processJustificationAndFinalization_reads counted with ⟨-, same⟩ |
    ⟨-, _, _, _, _, _, _, _, _, _, _, weighed⟩
  · exact same ▸ fields
  -- The new previous checkpoint is the old current one; the finalized is one of the old three.
  obtain ⟨previous, -, finalized, -⟩ := weighJustificationAndFinalization_checkpoints weighed
  refine { previousJustified := ?_, currentJustified := current, finalized := ?_ }
  · rw [previous]; exact fields.currentJustified
  · rcases finalized with same | same | same <;> rw [same]
    exacts [fields.finalized, fields.previousJustified, fields.currentJustified]

/-- Slot steps keep the property when each count that moves the justified checkpoint gives it. -/
private theorem CheckpointFields.of_slots {Q : Checkpoint → Prop}
    {base : BeaconState preset fork} {bound : Nat}
    -- Each count before the bound, at an epoch's last slot, that moves the checkpoint gives it.
    (new : ∀ {steps : Nat} {state counted pulled : BeaconState preset fork},
      advanceSlots config checks steps base = .ok state → state.slot.toNat < bound →
      (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      processSlot state = .ok counted →
      processJustificationAndFinalization counted = .ok pulled →
      pulled.currentJustifiedCheckpoint ≠ counted.currentJustifiedCheckpoint →
        Q pulled.currentJustifiedCheckpoint) :
    -- Slot steps from a state reached from the base, up to the bound, keep the property.
    ∀ (count : Nat) {done : Nat} {start final : BeaconState preset fork},
      advanceSlots config checks done base = .ok start →
      advanceSlots config checks count start = .ok final →
      final.slot.toNat ≤ bound → CheckpointFields Q start → CheckpointFields Q final
  | 0, _, _, _, _, computed, _, fields => by
    simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ fields
  | count + 1, done, start, final, before, computed, le, fields => by
    have finalSlot := advanceSlots_slot _ computed
    simp only [advanceSlots, bind_ok_iff] at computed
    obtain ⟨next, step, rest⟩ := computed
    refine CheckpointFields.of_slots new count
      (advanceSlots_succ_of_advanceSlot done before step) rest le ?_
    obtain ⟨run, rfl⟩ := advanceSlot_steps step
    have cached := fields.of_frame (frame_processSlot run.cachedOk)
    obtain ⟨last, epochedOk⟩ | ⟨_, unchanged⟩ := processEpochIfLastSlot_cases run.epochedOk
    · -- The epoch step is a count, then steps that keep the checkpoints.
      obtain ⟨pulled, pulledOk, frame⟩ := processEpoch_frame epochedOk
      have lastNat := congrArg UInt64.toNat last
      rw [UInt64.toNat_mod, run.next_toNat] at lastNat
      have counted := (cached.of_count pulledOk
        (new before (by omega) lastNat run.cachedOk pulledOk)).of_frame frame.toFrame
      exact { previousJustified := counted.previousJustified
              currentJustified := counted.currentJustified, finalized := counted.finalized }
    · rw [← unchanged] at cached
      exact { previousJustified := cached.previousJustified
              currentJustified := cached.currentJustified, finalized := cached.finalized }

/-- Each checkpoint of a held state after the anchor's epoch was set by one count. -/
private theorem Store.ForwardReachableWith.held_checkpointFields {store : Store preset fork}
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    (sound : Invariant anchorState) {root : Root} {held : BeaconState preset fork}
    (found : store.blockStates[root]? = some held) :
    CheckpointFields (fun checkpoint => getCurrentEpoch anchorState < checkpoint.epoch →
      store.CountedBy config checks checkpoint) held := by
  induction hslot : held.slot.toNat using Nat.strong_induction_on generalizing root held with
  | _ n ih =>
  obtain ⟨block, blockFound⟩ := reached.reachable.known_of_blockState found
  obtain ⟨kept, keptFound, isAnchor, notAnchor⟩ := reached.blockStatesFromParents blockFound
  rw [found, Option.some.injEq] at keptFound
  subst keptFound
  by_cases anchored : block = anchorBlock
  · -- The anchor state's checkpoints are at most its previous epoch, so not after its epoch.
    rw [isAnchor anchored]
    have settled := UInt64.le_trans sound.settled (getPreviousEpoch_le _)
    have current := sound.ordered.2
    have previous := UInt64.le_trans sound.ordered.1 current
    exact { previousJustified := fun lt => absurd (UInt64.le_trans current settled)
              (UInt64.not_le.mpr lt)
            currentJustified := fun lt => absurd settled (UInt64.not_le.mpr lt)
            finalized := fun lt => absurd (UInt64.le_trans previous settled)
              (UInt64.not_le.mpr lt) }
  obtain ⟨parent, _, engine, signed, rfl, message, parentFound, transition⟩ :=
    notAnchor anchored
  obtain ⟨lower, atBlock⟩ := stateTransition_slot transition
  obtain ⟨run, rfl⟩ := stateTransition_steps transition
  have slotsOk := run.advancedOk
  simp only [processSlots, bind_ok_iff, ensure_ok_iff] at slotsOk
  obtain ⟨-, -, advancedOk⟩ := slotsOk
  rw [← atBlock] at lower
  -- The parent state is earlier; the slots up to the block and the block keep the property.
  have start := ih _ (hslot ▸ UInt64.lt_iff_toNat_lt.mp lower) parentFound rfl
  refine (CheckpointFields.of_slots (bound := run.advanced.slot.toNat) ?_ _ (done := 0) rfl
    advancedOk (Nat.le_refl _) start).of_frame (frame_processBlock run.block.processedOk)
  intro steps state counted pulled reach below last countedOk pulledOk moved _
  refine ⟨block.parentRoot, parent, counted, pulled, parentFound,
    .inr ⟨state, root, block, blockFound, rfl, ?_, eq_or_processSlots_of_advanceSlots reach,
      last, countedOk⟩, pulledOk, rfl, moved.symm⟩
  rw [← message, ← run.advanced_slot]
  exact UInt64.lt_iff_toNat_lt.mpr below

/-- The store's justified checkpoint after the anchor's epoch was set anew by one justification. -/
theorem Store.ForwardReachableWith.justified_counted {store : Store preset fork}
    -- The handlers build the store from the anchor, with one check setting and a forward clock.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- The epoch of the justified checkpoint of the store is after the anchor's current epoch.
    (after : getCurrentEpoch anchorState < store.justifiedCheckpoint.epoch) :
    -- The store holds a state `base` for some block `root`.
    ∃ (root : Root) (base counted pulled : BeaconState preset fork),
      store.blockStates[root]? = some base ∧
      -- The state `counted` that justification runs on is `base`, as when a tip is pulled up.
      (counted = base ∨
        -- Or the store holds a child `child` of `root`, under `childRoot`.
        ∃ (state : BeaconState preset fork) (childRoot : Root) (child : BeaconBlock preset fork),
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
      processJustificationAndFinalization counted = .ok pulled ∧
      -- The current justified checkpoint of `pulled` is the justified checkpoint of the store.
      pulled.currentJustifiedCheckpoint = store.justifiedCheckpoint ∧
      -- The current justified checkpoint of `counted` differs from that of the store.
      counted.currentJustifiedCheckpoint ≠ store.justifiedCheckpoint := by
  rcases reached.reachable.justified_origins _ (.inl rfl) with ⟨_, -, anchored⟩ |
      ⟨root, state, found, same⟩ | ⟨root, state, pulled, found, pulledOk, same⟩
  · -- The anchor checkpoint is at the anchor's epoch.
    rw [anchored] at after
    exact absurd after (UInt64.lt_irrefl _)
  · rw [same] at after ⊢
    exact (reached.held_checkpointFields sound found).currentJustified after
  · rw [same] at after ⊢
    exact ((reached.held_checkpointFields sound found).of_count pulledOk fun moved _ =>
      ⟨root, state, state, pulled, found, .inl rfl, pulledOk, rfl, moved.symm⟩).currentJustified
        after

/-- The store's finalized checkpoint after the anchor's epoch was justified by one count. -/
theorem Store.ForwardReachableWith.finalized_counted {store : Store preset fork}
    -- The handlers build the store from the anchor, with one check setting and a forward clock.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- The epoch of the finalized checkpoint of the store is after the anchor's current epoch.
    (after : getCurrentEpoch anchorState < store.finalizedCheckpoint.epoch) :
    -- The store holds a state `base` for some block `root`.
    ∃ (root : Root) (base counted pulled : BeaconState preset fork),
      store.blockStates[root]? = some base ∧
      -- The state `counted` that justification runs on is `base`, as when a tip is pulled up.
      (counted = base ∨
        -- Or the store holds a child `child` of `root`, under `childRoot`.
        ∃ (state : BeaconState preset fork) (childRoot : Root) (child : BeaconBlock preset fork),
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
      processJustificationAndFinalization counted = .ok pulled ∧
      -- The current justified checkpoint of `pulled` is the finalized checkpoint of the store.
      pulled.currentJustifiedCheckpoint = store.finalizedCheckpoint ∧
      -- The current justified checkpoint of `counted` differs from it.
      counted.currentJustifiedCheckpoint ≠ store.finalizedCheckpoint := by
  rcases reached.reachable.finalized_origins _ (.inl rfl) with ⟨_, -, anchored⟩ |
      ⟨root, state, found, same⟩ | ⟨root, state, pulled, found, pulledOk, same⟩
  · -- The anchor checkpoint is at the anchor's epoch.
    rw [anchored] at after
    exact absurd after (UInt64.lt_irrefl _)
  · rw [same] at after ⊢
    exact (reached.held_checkpointFields sound found).finalized after
  · rw [same] at after ⊢
    exact ((reached.held_checkpointFields sound found).of_count pulledOk fun moved _ =>
      ⟨root, state, state, pulled, found, .inl rfl, pulledOk, rfl, moved.symm⟩).finalized after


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

/-- A history root read after empty slots from a held state agrees with the ancestor walk. -/
private theorem Store.Reachable.processSlots_history_ancestor {store : Store preset fork}
    -- The handlers build the store from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store)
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
    (nonzero : ∀ (r : Root) (b : BeaconBlock preset fork), store.blocks[r]? = some b →
      b.stateRoot ≠ Vector.replicate 32 0)
    {root readRoot : Root} {state advanced : BeaconState preset fork} {slot query : Slot}
    -- The store holds the state `state` for the block `root`.
    (stored : store.blockStates[root]? = some state)
    -- The slots process `state` to the later slot `slot`, which gives `advanced`.
    (computed : processSlots config checks state slot = .ok advanced)
    -- The state `advanced` reads `readRoot` as the block root at the slot `query`.
    (read : getBlockRootAtSlot advanced query = .ok readRoot)
    -- The slot `query` is at or after the slot of the anchor state.
    (later : anchorState.slot ≤ query) :
    -- The ancestor of `root` at the slot `query` has the root `readRoot`.
    (·.root) <$> store.getAncestor { root } query = .ok readRoot := by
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
    -- The held state's header is its block's, with a zero state root, anchor included.
    have zero : state.latestBlockHeader.stateRoot = Vector.replicate 32 0 := by
      by_cases same : block = anchorBlock
      · obtain ⟨post, postOk, anchored, -⟩ := reachable.blockStatesFromParents found
        rw [stored, Option.some.injEq] at postOk
        rw [postOk, anchored same]
        exact anchorZero
      · rw [(reachable.blockState_header found stored same).2.2.choose_spec.2]
    obtain ⟨-, headerSlot, proposer, parent, body⟩ :=
      reachable.blockState_latestBlockHeader anchorSlot anchorHeader found stored
    have stateRooted := reachable.blockState_root found stored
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
theorem Store.ForwardReachableWith.counted_history {store : Store preset fork}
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
    (nonzero : ∀ (r : Root) (b : BeaconBlock preset fork), store.blocks[r]? = some b →
      b.stateRoot ≠ Vector.replicate 32 0)
    {root readRoot : Root} {base state counted : BeaconState preset fork} {slot : Slot}
    {epoch : Epoch}
    -- The store holds the state `base` of the root `root`.
    (held : store.blockStates[root]? = some base)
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
      store.getCheckpointBlock root epoch = .ok readRoot := by
  have reachable := reached.reachable
  obtain ⟨start, startOk, startRead⟩ := getBlockRoot_ok_iff.mp read
  have later := afterAnchor start startOk
  have ancestorLe := UInt64.le_of_eq anchorSlot
  -- Every case reduces to the walk from the held root at the start of the epoch.
  have walk : (·.root) <$> store.getAncestor ⟨root, .pending⟩ start = .ok readRoot := by
    rcases cached with rfl | cachedOk
    · exact reachable.blockState_history_ancestor ancestorLe nonzero held startRead later _
    · have stateRead := getBlockRootAtSlot_of_processSlot cachedOk startRead
        (recent cachedOk start startOk)
      rcases advanced with rfl | slotsOk
      · exact reachable.blockState_history_ancestor ancestorLe nonzero held stateRead later _
      · exact reachable.processSlots_history_ancestor anchorSlot anchorHeader anchorZero nonzero
          held slotsOk stateRead later
  cases ancestor : store.getAncestor ⟨root, .pending⟩ start with
  | error error => simp [ancestor, Functor.map, Except.map] at walk
  | ok node =>
    simp only [ancestor, Functor.map, Except.map, Except.ok.injEq] at walk
    obtain ⟨block, found, -⟩ := Store.getAncestor_le ancestor
    refine ⟨⟨block, walk ▸ found⟩, ?_⟩
    simp [Store.getCheckpointBlock, startOk, ancestor, walk, Except.mapError, bind,
      Except.bind, pure, Except.pure]

/-- A count that justified a checkpoint after the anchor's epoch reads it on the store's walk.

The count runs in the checkpoint's epoch or the next one, after the first two epochs.

Its participation is backed by votes up to the anchor's epoch or by votes of held blocks. -/
theorem Store.ForwardReachableWith.counted_reads {store : Store preset fork}
    -- A set of votes.
    {votes : Set (ValidatorIndex × AttestationData)}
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
    (nonzero : ∀ (r : Root) (b : BeaconBlock preset fork), store.blocks[r]? = some b →
      b.stateRoot ≠ Vector.replicate 32 0)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of block roots covers at least two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- There are more than `MIN_SEED_LOOKAHEAD + 2` epochs of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- From Altair, each target flag of the anchor state comes from a vote of `votes`.
    (flags : TargetFlagsVoted votes anchorState)
    -- Before Altair, each pending attestation of the anchor state votes in `votes` for its link.
    (pending : PendingVoted votes anchorState)
    -- In the first two epochs, the two justified checkpoints of the anchor state are equal.
    (early : JustifiedEarly anchorState) {checkpoint : Checkpoint}
    -- The epoch of the checkpoint is after the anchor's current epoch.
    (after : getCurrentEpoch anchorState < checkpoint.epoch)
    {root : Root} {base counted pulled : BeaconState preset fork}
    -- The store holds the state `base` for the block `root`.
    (held : store.blockStates[root]? = some base)
    -- The state `counted` that justification runs on is `base`.
    (shape : counted = base ∨
      -- Or the store holds a child `child` of `root`, under `childRoot`.
      ∃ (state : BeaconState preset fork) (childRoot : Root) (child : BeaconBlock preset fork),
        store.blocks[childRoot]? = some child ∧ child.parentRoot = root ∧
        -- A state `state` is at a slot before that of the child.
        state.slot < child.slot ∧
        -- That state is `base`, or `base` processed to a later slot.
        (state = base ∨ ∃ slot, processSlots config checks base slot = .ok state) ∧
        -- Its slot is the last slot of an epoch.
        (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 ∧
        -- Caching that slot gives `counted`.
        processSlot state = .ok counted)
    -- Justification and finalization on `counted` give `pulled`.
    (pulledOk : processJustificationAndFinalization counted = .ok pulled)
    -- The current justified checkpoint of `pulled` is the checkpoint.
    (pulledSame : pulled.currentJustifiedCheckpoint = checkpoint)
    -- The current justified checkpoint of `counted` differs from the checkpoint.
    (changed : counted.currentJustifiedCheckpoint ≠ checkpoint) :
    -- The count is after the first two epochs.
    GENESIS_EPOCH + 1 < getCurrentEpoch counted ∧
      -- Its epoch is at most one after the checkpoint's epoch.
      (getCurrentEpoch counted).toNat ≤ checkpoint.epoch.toNat + 1 ∧
      -- Its epoch is at least the checkpoint's epoch.
      checkpoint.epoch.toNat ≤ (getCurrentEpoch counted).toNat ∧
      -- The store's walk from `root` reaches the checkpoint's root at its epoch.
      store.getCheckpointBlock root checkpoint.epoch = .ok checkpoint.root ∧
      -- From Altair, each target flag of `counted` comes from a vote of one of the two sets.
      TargetFlagsVoted ({vote | vote.2.target.epoch ≤ getCurrentEpoch anchorState} ∪
        -- The second set holds the votes of the held blocks at or below `root`.
        store.votesBelow config checks root) counted ∧
      -- Before Altair, each pending attestation of `counted` is a vote of those sets.
      PendingVoted ({vote | vote.2.target.epoch ≤ getCurrentEpoch anchorState} ∪
        store.votesBelow config checks root) counted := by
  -- The count moved the checkpoint, to the counting state's current or previous epoch.
  have moved : pulled.currentJustifiedCheckpoint ≠ counted.currentJustifiedCheckpoint :=
    fun same => changed (same.symm.trans pulledSame)
  obtain ⟨⟨countedLater, countedUpper, countedLower⟩, rootRead⟩ :
      (GENESIS_EPOCH + 1 < getCurrentEpoch counted ∧
        (getCurrentEpoch counted).toNat ≤ checkpoint.epoch.toNat + 1 ∧
        checkpoint.epoch.toNat ≤ (getCurrentEpoch counted).toNat) ∧
      getBlockRoot counted checkpoint.epoch = .ok checkpoint.root := by
    rcases processJustificationAndFinalization_reads pulledOk with ⟨-, same⟩ |
      ⟨late, _, _, _, _, _, _, _, _, _, _, weighed⟩
    · exact (moved (same ▸ rfl)).elim
    rcases weighJustificationAndFinalization_currentJustified weighed with ⟨same, -⟩ |
      ⟨current, -, -, -, -, -, epochEq, rootOk⟩
    · exact (moved same).elim
    refine ⟨?_, pulledSame ▸ rootOk⟩
    rw [← pulledSame, epochEq]
    refine ⟨late, ?_⟩
    cases current
    · simp only [Bool.false_eq_true, ↓reduceIte, getPreviousEpoch_toNat]
      have := UInt64.lt_iff_toNat_lt.mp late
      simp only [GENESIS_EPOCH] at this
      omega
    · simp
  -- The participation of the held state is backed by early or held votes.
  obtain ⟨baseFlags, basePending, baseEarly⟩ := reached.held_participation
    (UInt64.le_of_eq anchorSlot) positive window apart flags pending early held
  -- The counting state is the held state, or one cached slot of a state on its way to a child.
  have shapeCopy := shape
  obtain ⟨state, path, cached, sameSlot⟩ : ∃ state,
      (state = base ∨ ∃ slot, processSlots config checks base slot = .ok state) ∧
        (counted = base ∨ processSlot state = .ok counted) ∧ state.slot = counted.slot := by
    rcases shapeCopy with rfl | ⟨state, -, -, -, -, -, path, -, countedOk⟩
    · exact ⟨counted, .inl rfl, .inl rfl, rfl⟩
    · exact ⟨state, path, .inr countedOk, (processSlot_slot countedOk).symm⟩
  -- The slots and the cached slot keep the backing.
  have backed : TargetFlagsVoted ({vote | vote.2.target.epoch ≤ getCurrentEpoch anchorState} ∪
        store.votesBelow config checks root) counted ∧
      PendingVoted ({vote | vote.2.target.epoch ≤ getCurrentEpoch anchorState} ∪
        store.votesBelow config checks root) counted := by
    rcases shape with rfl | ⟨state, -, -, -, -, -, path, -, countedOk⟩
    · exact ⟨baseFlags, basePending⟩
    · obtain ⟨stateFlags, statePending, -⟩ :
          TargetFlagsVoted _ state ∧ PendingVoted _ state ∧ JustifiedEarly state := by
        rcases path with rfl | ⟨_, slotsOk⟩
        · exact ⟨baseFlags, basePending, baseEarly⟩
        · exact votedParticipation_processSlots positive window apart baseFlags basePending
            baseEarly slotsOk
      exact ⟨stateFlags.of_processSlot positive window countedOk,
        statePending.of_processSlot countedOk⟩
  -- The store walks from the counting root to the checkpoint, less than a buffer back.
  obtain ⟨reachedSlot, path'⟩ : ∃ reachedSlot,
      state = base ∨ processSlots config checks base reachedSlot = .ok state := by
    rcases path with same | ⟨reachedSlot, slotsOk⟩
    · exact ⟨0, .inl same⟩
    · exact ⟨reachedSlot, .inr slotsOk⟩
  have walk := (reached.counted_history anchorSlot anchorHeader anchorZero nonzero held path'
    cached
    (fun _ start startOk => by
      have startNat := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
      have epochLe := countedUpper
      rw [getCurrentEpoch_toNat] at epochLe
      have slotLt := Nat.lt_div_mul_add (a := counted.slot.toNat) positive
      have spread := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat epochLe
      rw [Nat.add_mul, Nat.one_mul] at spread
      rw [startNat, sameSlot]
      omega)
    rootRead
    (fun start startOk => by
      have startNat := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
      have epochLt := UInt64.lt_iff_toNat_lt.mp after
      rw [getCurrentEpoch_toNat] at epochLt
      have slotLt := Nat.lt_div_mul_add (a := anchorState.slot.toNat) positive
      have spread :=
        Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat (Nat.succ_le_of_lt epochLt)
      rw [Nat.succ_mul] at spread
      exact UInt64.le_iff_toNat_le.mpr (by rw [startNat]; omega))).2
  exact ⟨countedLater, countedUpper, countedLower, walk, backed⟩

/-! ## The state of a vote's target, and the vote as a statement -/

/-- The state of a vote's target runs to a held parent state advanced to a later slot. -/
theorem Store.ForwardReachableWith.target_run_of_parent {store : Store preset fork}
    -- The handlers build the store from the anchor, with one check setting and a forward clock.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The roots, states, epoch and slots of the run.
    {parentRoot targetRoot : Root} {slot : Slot}
    {parent advanced base : BeaconState preset fork} {epoch : Epoch} {start : Slot}
    -- The store holds the state `parent` for the block `parentRoot`.
    (parentHeld : store.blockStates[parentRoot]? = some parent)
    -- The slots process `parent` to the later slot `slot`, which gives `advanced`.
    (slotsOk : processSlots config checks parent slot = .ok advanced)
    -- The epoch starts at the slot `start`.
    (startOk : computeStartSlotAtEpoch preset epoch = .ok start)
    -- That start is before the slot `slot`.
    (before : start < slot)
    -- The target root is the checkpoint block of `parentRoot` for the epoch.
    (target : store.getCheckpointBlock parentRoot epoch = .ok targetRoot)
    -- The store holds the state `base` for the target root.
    (baseFound : store.blockStates[targetRoot]? = some base) :
    -- The state `base`, advanced to the slot `start` unless already there or later, is `boundary`.
    ∃ boundary, lookaheadState config checks base start = .ok boundary ∧
      -- The run from `boundary` to `advanced` keeps the inputs of the committees.
      RunKept boundary advanced ∧
      -- The run keeps every earlier key, the fork versions and the genesis validators root.
      SigningContextKept boundary advanced := by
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
    have walk : (·.root) <$> store.getAncestor ⟨parentRoot, .pending⟩ start = .ok targetRoot := by
      simp only [Store.getCheckpointBlock, startOk, Except.mapError, bind, Except.bind] at target
      exact target
    rw [Store.getAncestor_of_le parentFound (UInt64.not_lt.mp late)] at walk
    simp only [Functor.map, Except.map, Except.ok.injEq] at walk
    rw [← walk, parentHeld, Option.some.injEq] at baseFound
    subst baseFound
    by_cases belowStart : parent.slot < start
    · -- The slots to the start are the first part of the slots to the later slot.
      obtain ⟨mid, midOk, restOk⟩ := processSlots_split belowStart before slotsOk
      exact ⟨mid, lookaheadState_eq_ok_iff.mpr (.inl ⟨belowStart, midOk⟩),
        runKept_processSlots restOk, signingContextKept_processSlots restOk⟩
    · exact ⟨parent, lookaheadState_eq_ok_iff.mpr (.inr ⟨UInt64.not_lt.mp belowStart, rfl⟩),
        toAdvanced⟩

/-- The state of a vote's target runs to the state before a held block that carries the vote. -/
private theorem Store.ForwardReachableWith.target_run {store : Store preset fork}
    -- The handlers build the store from the anchor, with one check setting and a forward clock.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The roots, the block, the states, the epoch, the slot and the payload status of the run.
    {blockRoot targetRoot : Root} {block : BeaconBlock preset fork}
    {parent advanced base : BeaconState preset fork} {epoch : Epoch} {start : Slot}
    {status : PayloadStatus}
    -- The store holds `block` under `blockRoot`.
    (found : store.blocks[blockRoot]? = some block)
    -- The store holds the state `parent` for the parent of the block.
    (parentHeld : store.blockStates[block.parentRoot]? = some parent)
    -- The slots process `parent` to the slot of the block, which gives `advanced`.
    (slotsOk : processSlots config checks parent block.slot = .ok advanced)
    -- The epoch starts at the slot `start`.
    (startOk : computeStartSlotAtEpoch preset epoch = .ok start)
    -- That start is before the slot of the block.
    (before : start < block.slot)
    -- The ancestor of the block at the slot `start` has the target root.
    (walk : (·.root) <$> store.getAncestor { root := blockRoot, payloadStatus := status } start =
        .ok targetRoot)
    -- The store holds the state `base` for the target root.
    (baseFound : store.blockStates[targetRoot]? = some base) :
    -- The state `base`, advanced to the slot `start` unless already there or later, is `boundary`.
    ∃ boundary, lookaheadState config checks base start = .ok boundary ∧
      -- The run from `boundary` to `advanced` keeps the inputs of the committees.
      RunKept boundary advanced ∧
      -- The run keeps every earlier key, the fork versions and the genesis validators root.
      SigningContextKept boundary advanced := by
  have reachable := reached.reachable
  -- The parent block is held, below the block.
  obtain ⟨parentBlock, parentFound⟩ := reachable.known_of_blockState parentHeld
  have parentLe := reachable.slot_le_of_blockState anchorSlot parentFound parentHeld
  have parentLt : parent.slot < block.slot := (processSlots_slot slotsOk).1
  have lower : parentBlock.slot < block.slot := UInt64.lt_of_le_of_lt parentLe parentLt
  -- The walk from the block steps to its parent, so the target is the parent's checkpoint block.
  rw [Store.getAncestor_step found (UInt64.not_le.mpr before) parentFound lower,
    Store.getAncestor_root ⟨block.parentRoot, parentPayloadStatus block parentBlock⟩ .pending]
    at walk
  have target : store.getCheckpointBlock block.parentRoot epoch = .ok targetRoot := by
    simp only [Store.getCheckpointBlock, startOk, Except.mapError, bind, Except.bind]
    exact walk
  exact reached.target_run_of_parent anchorSlot parentHeld slotsOk startOk before target baseFound

/-- The least inclusion delay of an attestation is at least one slot.

So an attestation in a block is of an earlier slot than the block. -/
structure Preset.InclusionDelayPositive (preset : Preset) : Prop where
  delay : 1 ≤ preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat

/-- The mainnet inclusion delay is positive. -/
theorem Preset.inclusionDelayPositive_mainnet : Preset.mainnet.InclusionDelayPositive := by
  constructor; decide

/-- The minimal inclusion delay is positive. -/
theorem Preset.inclusionDelayPositive_minimal : Preset.minimal.InclusionDelayPositive := by
  constructor; decide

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
theorem Execution.exists_sent_of_votesBelow {anchor : Store preset fork}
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
    {root : Root} {vote : ValidatorIndex × AttestationData} {slot : Slot}
    -- An attestation of a held block at or below `root` casts the vote.
    (cast : vote ∈ ((e.world k).state w).votesBelow config checks root)
    -- The store's checkpoint block of the target epoch, on the chain of `root`, is the target root.
    (target : ((e.world k).state w).getCheckpointBlock root vote.2.target.epoch =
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
    · exact (notAnchor (Option.some.inj initial).symm).elim
    · simp at initial
  rw [parentHeld, Option.some.injEq] at preHeld
  subst preHeld
  obtain ⟨transitionRun, -⟩ := stateTransition_steps transitioned
  have slotsOk' := transitionRun.advancedOk
  have blockOk := transitionRun.block.processedOk
  rw [message] at slotsOk' blockOk
  rw [slotsOk, Except.ok.injEq] at slotsOk'
  -- The block ran on the state at its slot, which the slots reach.
  --
  -- Rewrite the left side only: the run's type names the state at the slot.
  conv at blockOk => lhs; rw [← slotsOk']
  -- The block checked the attestation, in a recent epoch and late enough.
  --
  -- It checked the signature on its own state.
  obtain ⟨input, checked, indexed, started, site, indexedOk, valid, recent, epochEq, late⟩ :=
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
  have delayNat := delay.delay
  have before : first < block.slot := UInt64.lt_iff_toNat_lt.mpr (by
    rw [← blockSlot]
    omega)
  -- The walk from the root passes the block, so the target is the block's walk too.
  obtain ⟨reach, reachWalk, reachRoot⟩ := Store.getAncestor_of_isAncestor found below
  rw [Store.getAncestor_trans (UInt64.le_of_lt before) reachWalk] at walk
  have blockWalk : (·.root) <$> ((e.world k).state w).getAncestor
      ⟨blockRoot, reach.payloadStatus⟩ first = .ok attestation.data.target.root := by
    rw [← reachRoot, ← Store.getAncestor_root, walk]
    simp [Functor.map, Except.map, rooted]
  obtain ⟨targetBlock, targetFound, -⟩ := Store.getAncestor_le walk
  rw [rooted] at targetFound
  obtain ⟨base, baseFound, -, -⟩ := reachable.blockStatesFromParents targetFound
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
  have attesters := run.getAttestingIndices_eq (attestation := attestation) (by omega)
    (UInt64.le_iff_toNat_le.mpr (by rw [activityFixedEpoch_toNat]; omega)) (by omega)
  have boundaryIndexed : getIndexedAttestation boundary attestation = .ok indexed := by
    rw [← indexedOk]
    simp only [getIndexedAttestation, ← attesters]
  -- The signature checked in the block holds in the target state.
  --
  -- The check reads only the signers' keys, the fork versions and the genesis validators root.
  --
  -- The run from the target state to the block keeps those.
  have frame : Frame advanced checked := (frame_operationsInput started).toFrame.trans site.frame
  obtain ⟨indexed', indexedOk', listed, indexedData, -⟩ :=
    getIndexedAttestation_of_getAttestingIndices (attesters.symm.trans indicesOk)
  have same : indexed' = indexed := Except.ok.inj (indexedOk'.symm.trans boundaryIndexed)
  subst same
  have boundaryValid : isValidIndexedAttestation config checks boundary indexed' = .ok true :=
    isValidIndexedAttestation_of_keys valid (List.prefix_refl _)
      (keys.keys.trans frame.pubkeysPrefix)
      (keys.forkVersions.symm.trans frame.forkVersions.symm)
      (keys.genesisValidatorsRoot.symm.trans frame.genesisValidatorsRoot.symm)
      (fun index inside => by
        rw [listed] at inside
        exact lt_size_of_mem_getActiveValidatorIndices
          (mem_getActiveValidatorIndices_of_getAttestingIndices (attesters.symm.trans indicesOk)
            (by simpa using inside)))
  -- The store reads the attestation in that state, with a valid signature.
  have computed : ((e.world k).state w).computeCheckpointState config checks
      attestation.data.target = .ok boundary := by
    unfold Store.computeCheckpointState Store.blockStateAtEpoch
    rw [Store.blockState_ok_iff.mpr baseFound]
    simp only [firstOk, Except.mapError, bind, Except.bind]
    exact boundaryOk
  obtain ⟨withTarget, targetState, stored, read⟩ := Store.exists_storeTargetCheckpointState computed
  obtain ⟨base', first', baseFound', firstOk', targetOk⟩ :=
    e.targetState_fixedChecks anchored start honest stored read
  rw [baseFound, Option.some.injEq] at baseFound'
  rw [firstOk, Except.ok.injEq] at firstOk'
  subst baseFound' firstOk'
  rw [boundaryOk, Except.ok.injEq] at targetOk
  subst targetOk
  -- So the vote is a statement of the block in the sense of the network model.
  have reads : ReadsAttestation config checks ((e.world k).state w) attestation indexed' :=
    ⟨withTarget, _, stored, read, boundaryIndexed, boundaryValid⟩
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
    have := UInt64.le_iff_toNat_le.mp (blocks blockRoot block found)
    rw [dataEq]
    exact UInt64.lt_iff_toNat_lt.mpr (by rw [← blockSlot] at this; omega)

end EthLib.Consensus.Models.Network
