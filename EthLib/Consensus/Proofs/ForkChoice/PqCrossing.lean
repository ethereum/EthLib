module

public import EthLib.Consensus.Proofs.ForkChoice.ReachableForks
public import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
public import EthLib.Consensus.Proofs.Transition.OnForkSchedule

/-!
# `Consensus.Proofs.ForkChoice.PqCrossing`

A block runs from the state of its parent, which may be of an earlier fork.

So the first PQ block may build on a Heze block: it runs from the Heze state, across the upgrade.

That block keeps the votes of the payload committee on its Heze parent.

The payload timeliness of the parent still reads those votes at the Heze committee size.

The state of a target checkpoint crosses the upgrades from the state of its block to its epoch.

So it is of the fork of that epoch, which may be earlier than the fork of the attestation.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork} (config : Config)

namespace Store

/-- A new PQ block on a Heze parent of a reachable store runs across the upgrade.

The store holds the Heze state of the parent, and the block runs from it.

The store keeps the PQ state after the block at its root.

The block keeps the votes of the payload committee on its parent, and their verdict.

The verdict is a majority of the votes at the Heze committee size, not at the PQ one. -/
theorem onBlock_first_pq_keeps_parent_votes {anchorFork : Fork}
    {anchorState : BeaconState preset anchorFork} {anchorBlock : BeaconBlock preset anchorFork}
    {store after : Store preset}
    {checks : SignatureChecks} {sources : BlockSources preset .pq}
    {signed : SignedBeaconBlock preset .pq} {parent : BeaconBlock preset .hegota}
    {blockRoot : Root} {votes : Array (Option Bool)}
    (reachable : Reachable config anchorState anchorBlock store)
    (held : store.blocks[signed.message.parentRoot]? = some ⟨.hegota, parent⟩)
    (rooted : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (accepted : store.onBlock config checks sources signed = .ok after)
    (voted : store.payloadTimelinessVote[signed.message.parentRoot]? = some votes)
    (verified : store.isPayloadVerified signed.message.parentRoot = true) (timely : Bool) :
    (∃ parentState,
        store.blockStates[signed.message.parentRoot]? = some ⟨.hegota, parentState⟩ ∧
        ∃ state, stateTransitionAcross config checks sources.engine ⟨.hegota, parentState⟩
          signed true = .ok state ∧ after.blockStates[blockRoot]? = some ⟨.pq, state⟩) ∧
      after.payloadTimelinessVote[signed.message.parentRoot]? = some votes ∧
      after.payloadTimeliness signed.message.parentRoot timely =
        .ok (decide ((ptcSize preset .hegota).toNat / 2 <
          votes.toList.countP (· == some timely))) := by
  -- The parent is held, so the new block is another block and leaves its votes alone.
  have known : store.blocks.contains signed.message.parentRoot := by
    simp [Std.TreeMap.contains_eq_isSome_getElem?, held]
  have kept := onBlock_votes_of_pq (root := signed.message.parentRoot) (by decide) accepted known
    (by decide)
  have verdict := onBlock_payloadVerdicts_of_pq (root := signed.message.parentRoot) (by decide)
    accepted known (by decide) timely
  -- The parent of a reachable store has its state, and its votes the size of its committee.
  obtain ⟨parentState, parentKnown⟩ := reachable.blockState_of_block held
  have sized := reachable.payloadTimelinessVote_size held voted
  -- The block ran from the state of its parent, the Heze one.
  obtain ⟨-, -, pre, state, found, transition, stored⟩ := onBlock_new rooted new accepted
  cases found.symm.trans parentKnown
  refine ⟨⟨parentState, parentKnown, state, transition, stored⟩, kept.1.trans voted, ?_⟩
  rw [verdict.1]
  -- The verdict is a majority over `n / 2` of the `n` positions, for the votes as they were.
  have denominator : PAYLOAD_TIMELY_THRESHOLD_DENOMINATOR.toNat = 2 := by decide
  have majority := ptcMajority_iff (denominator := PAYLOAD_TIMELY_THRESHOLD_DENOMINATOR)
    (votes := votes) (value := timely)
  rw [denominator, sized] at majority
  simp only [payloadTimeliness, ptcVotes, voted, verified, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
  exact Bool.eq_iff_iff.mpr (majority.trans decide_eq_true_iff.symm)

/-- The state of a checkpoint is the state of its block advanced across the upgrades to its epoch.

It is then of the fork of that epoch, when the forks start in order.

The state of the block must be on the schedule and before the start of the epoch.

That fork may be earlier than the fork of a vote for the checkpoint. -/
theorem computeCheckpointState_forkAtEpoch {store : Store preset} {checks : SignatureChecks}
    {target : Checkpoint} {base advanced : ForkedBeaconState preset} {start : Slot}
    -- The consensus forks of the config start in the order of the timeline.
    (ordered : config.ForkEpochsOrdered)
    -- The store holds the state `base` for the block of the checkpoint.
    (found : store.blockStates[target.root]? = some base)
    -- That state is of the fork of the epoch of its slot.
    (on : OnForkSchedule config base)
    -- The epoch of the checkpoint starts at the slot `start`.
    (startOk : computeStartSlotAtEpoch preset target.epoch = .ok start)
    -- The slot of that state is before `start`.
    (earlier : base.state.slot < start)
    -- Its slots and upgrades up to `start` give the state `advanced`.
    (slots : processSlotsAcross config checks base start = .ok advanced) :
    -- The state of the checkpoint is `advanced`.
    store.computeCheckpointState config checks target = .ok advanced ∧
      -- It is of the fork of the epoch of the checkpoint.
      advanced.fork = config.consensusForkAtEpoch target.epoch := by
  refine ⟨forkedBlockStateAtEpoch_ok_iff.mpr
    ⟨base, start, found, startOk, .inr ⟨earlier, slots⟩⟩, ?_⟩
  -- The slots keep the state on the schedule, and they end at the start of the epoch.
  have reached : OnForkSchedule config advanced :=
    processSlotsAcross_onForkSchedule ordered on slots
  -- The start of the epoch is after a slot, so an epoch has slots.
  have positive : 0 < preset.SLOTS_PER_EPOCH := by
    have startNat := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
    have := UInt64.lt_iff_toNat_lt.mp earlier
    refine UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun zero => ?_)
    rw [zero, Nat.mul_zero] at startNat
    omega
  unfold OnForkSchedule at reached
  rw [reached, (processSlotsAcross_slot slots).2,
    computeEpochAtSlot_computeStartSlotAtEpoch positive startOk]

/-- A block state at the first slot of the epoch of a checkpoint is its state as is.

On the schedule, that state is of the fork of the epoch too. -/
theorem computeCheckpointState_forkAtEpoch_of_start {store : Store preset}
    {checks : SignatureChecks} {target : Checkpoint} {base : ForkedBeaconState preset}
    (positive : 0 < preset.SLOTS_PER_EPOCH)
    (found : store.blockStates[target.root]? = some base) (on : OnForkSchedule config base)
    (startOk : computeStartSlotAtEpoch preset target.epoch = .ok base.state.slot) :
    store.computeCheckpointState config checks target = .ok base ∧
      base.fork = config.consensusForkAtEpoch target.epoch := by
  refine ⟨forkedBlockStateAtEpoch_ok_iff.mpr
    ⟨base, _, found, startOk, .inl ⟨UInt64.le_refl _, rfl⟩⟩, ?_⟩
  unfold OnForkSchedule at on
  rw [on, computeEpochAtSlot_computeStartSlotAtEpoch positive startOk]

end Store

end EthLib.Consensus
