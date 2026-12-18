module

public import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
public import EthLib.Consensus.Proofs.ForkChoice.VoteOrigins

/-!
# Proofs: the target state of a vote and the head state agree on the committees of its epoch

A vote passed the committee check in the state of its target.

The fast confirmation rule reads the committees of the slot of the vote in the state of the head.

Take a block that both the voted block and the head descend from.

When the vote is at most one epoch after that block, the two states agree on those committees.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset}

/-- A walk from another payload status of the start reaches the same root. -/
private theorem Store.getAncestor_ok_of_status {node reached : ForkChoiceNode} {slot : Slot}
    (status : PayloadStatus) (walk : store.getAncestor fork node slot = .ok reached) :
    ∃ other, store.getAncestor fork ⟨node.root, status⟩ slot = .ok other ∧
      other.root = reached.root := by
  have same := Store.getAncestor_root (fork := fork) (store := store) node status slot
  rw [walk] at same
  cases other : store.getAncestor fork ⟨node.root, status⟩ slot with
  | error e => simp [other, Functor.map, Except.map] at same
  | ok other' =>
    rw [other] at same
    simp only [Functor.map, Except.map, Except.ok.injEq] at same
    exact ⟨other', rfl, same.symm⟩

/-- A state at the start of the epoch of a slot is in that epoch. -/
private theorem getCurrentEpoch_eq_of_start {slot start : Slot} {state : BeaconState preset fork}
    (startOk : computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok start)
    (atStart : state.slot = start) :
    (getCurrentEpoch state).toNat = (computeEpochAtSlot preset slot).toNat := by
  obtain ⟨-, value⟩ := computeStartSlotAtEpoch_ok_iff.mp startOk
  rw [getCurrentEpoch_toNat, atStart, value]
  rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | positive
  · rw [computeEpochAtSlot, UInt64.toNat_div, zero, Nat.div_zero, Nat.div_zero]
  · exact Nat.mul_div_cancel _ positive

/-- A known block's state runs to the head state and to the state of a vote's target block. -/
private theorem Store.ForwardReachableWith.runs_of_voteOrigin {checks : SignatureChecks}
    -- The slot of the anchor block is at most the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store is built from the anchor with one setting `checks` of the signature checks.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- Take a known block, the head, a voted node, a vote and the states read below.
    {root head : Root} {block : ForkedBeaconBlock preset} {voted : ForkChoiceNode}
    {validator : ValidatorIndex} {attestation : Attestation preset fork}
    {targetState headState base : BeaconState preset fork} {start : Slot}
    -- The store holds `block` at `root`.
    (found : store.blocks[root]? = some block)
    -- The head descends from the block at `root`.
    (headDescends : store.isAncestor fork ⟨head, .pending⟩ ⟨root, .pending⟩ = .ok true)
    -- The attestation has the facts behind a vote of `validator`: block, target, committee, slot.
    (origin : store.VoteOrigin config validator attestation)
    -- The node `voted` has the root of the block that the attestation votes for.
    (votedRoot : voted.root = attestation.data.beaconBlockRoot)
    -- The node `voted` descends from the block at `root`.
    (voteDescends : store.isAncestor fork voted ⟨root, .pending⟩ = .ok true)
    -- The store caches `targetState` as the state of the target of the attestation.
    (targetFound : store.checkpointStates[attestation.data.target]? = some ⟨fork, targetState⟩)
    -- The store holds `headState` at `head`.
    (headFound : store.blockStates[head]? = some ⟨fork, headState⟩)
    -- The store holds the state `base` at the target root.
    (baseFound : store.blockStates[attestation.data.target.root]? = some ⟨fork, base⟩)
    -- The start slot of the target epoch is `start`.
    (startOk : computeStartSlotAtEpoch preset attestation.data.target.epoch = .ok start) :
    -- The block is at or before the start of the target epoch, with the facts below.
    (block.slot ≤ start ∧ ∃ common targetBlock,
        -- The store holds the state `common` at `root`.
        store.blockStates[root]? = some ⟨fork, common⟩ ∧
        -- The store holds the target block `targetBlock` at the target root.
        store.blocks[attestation.data.target.root]? = some targetBlock ∧
        targetBlock.slot ≤ start ∧ RunKept common base ∧ RunKept common headState ∧
        -- When the target block is the anchor block, the head state can follow `base`.
        (targetBlock = ⟨fork, anchorBlock⟩ → RunKept base headState)) ∨
      -- The head state can then follow the target state by slots and blocks.
      (start < block.slot ∧ RunKept targetState headState) := by
  have reachable := reached.reachable
  -- The target is the ancestor of the voted block at the start of the epoch of the vote.
  have targetWalk := origin.targetRoot
  simp only [Store.getCheckpointBlock, bind_ok_iff, mapError_ok_iff, pure, Except.pure,
    Except.ok.injEq] at targetWalk
  obtain ⟨start', startOk', node, walk, rooted⟩ := targetWalk
  rw [startOk, Except.ok.injEq] at startOk'
  subst startOk'
  -- The voted block and the head walk back to the block at its slot.
  obtain ⟨votedReach, votedWalk, votedRooted⟩ := Store.getAncestor_of_isAncestor found voteDescends
  obtain ⟨voteReach, voteWalk, voteRooted⟩ :=
    Store.getAncestor_ok_of_status .pending votedWalk
  rw [votedRoot] at voteWalk
  obtain ⟨headReach, headWalk, headRooted⟩ := Store.getAncestor_of_isAncestor found headDescends
  obtain ⟨headBlock, headBlockFound, headAbove⟩ := Store.slot_le_of_isAncestor found headDescends
  rw [← rooted] at baseFound
  -- The target block is at or before the start of the target epoch.
  by_cases low : block.slot ≤ start
  · -- The block is the ancestor of the target block at its slot: both states run from its state.
    rw [Store.getAncestor_trans low walk] at voteWalk
    obtain ⟨targetBlock, targetBlockFound, targetBlockLe⟩ := Store.getAncestor_le walk
    obtain ⟨block, rfl⟩ := reachable.block_of_fork found
    obtain ⟨common, commonFound, -, -⟩ := reachable.blockStatesFromParents found
    have commonAt := commonFound
    rw [← votedRooted, ← voteRooted] at commonFound
    have toTarget := reachable.runKept_of_getAncestor anchorSlot voteWalk baseFound commonFound
    rw [voteRooted, votedRooted, ← headRooted] at commonFound
    have toHead := reachable.runKept_of_getAncestor anchorSlot headWalk headFound commonFound
    refine .inl ⟨low, common, targetBlock, commonAt, rooted ▸ targetBlockFound, targetBlockLe,
      toTarget, toHead, fun anchor => ?_⟩
    -- The target block is the anchor, so it is the block, and its state runs to the head.
    have anchorLe := reachable.anchorSlot_le anchorSlot found
    rw [Store.getAncestor_of_le targetBlockFound (anchor ▸ anchorLe), Except.ok.injEq]
      at voteWalk
    subst voteWalk
    rw [voteRooted, votedRooted, ← headRooted] at baseFound
    exact reachable.runKept_of_getAncestor anchorSlot headWalk headFound baseFound
  · -- The target block is the ancestor of the head at the start, so the target state runs on.
    have above := UInt64.not_le.mp low
    have voteTrans := Store.getAncestor_trans (UInt64.le_of_lt above) voteWalk
    rw [walk] at voteTrans
    obtain ⟨reach, reachWalk, reachRooted⟩ :=
      Store.getAncestor_ok_of_status headReach.payloadStatus voteTrans.symm
    have sameNode : (⟨voteReach.root, headReach.payloadStatus⟩ : ForkChoiceNode) = headReach := by
      rw [voteRooted, votedRooted, ← headRooted]
    rw [sameNode] at reachWalk
    have checkpoint : store.getCheckpointBlock fork head attestation.data.target.epoch =
        .ok attestation.data.target.root := by
      simp only [Store.getCheckpointBlock, bind_ok_iff, mapError_ok_iff, pure, Except.pure,
        Except.ok.injEq]
      exact ⟨start, startOk, reach,
        (Store.getAncestor_trans (UInt64.le_of_lt above) headWalk).trans reachWalk,
        reachRooted.trans rooted⟩
    exact .inr ⟨above, reached.runKept_of_checkpointState anchorSlot checkpoint headBlockFound
      startOk (UInt64.le_trans (UInt64.le_of_lt above) headAbove) targetFound headFound⟩

/-- The target state of a vote and the head state agree on the committees of its epoch. -/
theorem Store.ForwardReachableWith.committeesKept_of_voteOrigin {checks : SignatureChecks}
    -- The slot of the anchor block is at most the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store is built by running every handler with one setting of the signature checks.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The value of `MIN_SEED_LOOKAHEAD` is at least one epoch.
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The value of `MAX_SEED_LOOKAHEAD` is at least one epoch.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The ring of mixes is longer than the minimum lookahead plus one epoch.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 1 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {root head : Root} {block : ForkedBeaconBlock preset} {voted : ForkChoiceNode}
    {validator : ValidatorIndex} {attestation : Attestation preset fork}
    {targetState headState : BeaconState preset fork}
    -- The store holds a block `block` at the root `root`.
    (found : store.blocks[root]? = some block)
    -- The head descends from that block.
    (headDescends : store.isAncestor fork ⟨head, .pending⟩ ⟨root, .pending⟩ = .ok true)
    -- The vote passed the committee check in the state of its target.
    (origin : store.VoteOrigin config validator attestation)
    -- The node `voted` has the root of the block the vote is for.
    (votedRoot : voted.root = attestation.data.beaconBlockRoot)
    -- The voted node descends from the block at `root`.
    (voteDescends : store.isAncestor fork voted ⟨root, .pending⟩ = .ok true)
    -- The epoch of the vote is at most one after the epoch of that block.
    (near : (computeEpochAtSlot preset attestation.data.slot).toNat ≤
      (computeEpochAtSlot preset block.slot).toNat + 1)
    -- The store holds `targetState` as the state of the target checkpoint of the vote.
    (targetFound : store.checkpointStates[attestation.data.target]? = some ⟨fork, targetState⟩)
    -- The store holds `headState` for the head, where the rule reads the vote's committees.
    (headFound : store.blockStates[head]? = some ⟨fork, headState⟩)
    -- The head state must be before the mix that the seed of the epoch reads is written again.
    (headInRing : (getCurrentEpoch headState).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      (computeEpochAtSlot preset attestation.data.slot).toNat +
        preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    -- Each committee of a slot in the epoch of the vote is the same in both states.
    CommitteesKept config (computeEpochAtSlot preset attestation.data.slot) targetState headState ∧
      -- The count of committees per slot of that epoch is the same in both states.
      getCommitteeCountPerSlot config headState (computeEpochAtSlot preset attestation.data.slot) =
        getCommitteeCountPerSlot config targetState
          (computeEpochAtSlot preset attestation.data.slot) := by
  have reachable := reached.reachable
  -- The target state is the state of the target block, perhaps processed to the start.
  obtain ⟨base, start, baseFound, startOk, fromBlock⟩ :=
    reached.checkpointStatesFromBlocks targetFound
  have startEpoch := startOk
  rw [origin.targetEpoch] at startEpoch
  -- The epoch of the vote is that of its first slot, which is no later than the target state.
  have targetEpochLe := reached.epoch_le_of_checkpointState targetFound origin.targetEpoch
  rcases reached.runs_of_voteOrigin anchorSlot found headDescends origin votedRoot voteDescends
      targetFound headFound baseFound startOk with
    ⟨-, common, targetBlock, commonFound, targetBlockFound, targetBlockLe, toTarget, toHead,
      anchorRun⟩ | ⟨-, run⟩
  · have commonLe := reachable.slot_le_of_blockState anchorSlot found commonFound
    have blockEpochLe : (computeEpochAtSlot preset block.slot).toNat ≤
        (getCurrentEpoch common).toNat := by
      rw [getCurrentEpoch_toNat]
      exact epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp commonLe)
    have final : (computeEpochAtSlot preset attestation.data.slot).toNat ≤
        (getCurrentEpoch common).toNat + preset.MIN_SEED_LOOKAHEAD.toNat := by omega
    have fixed := le_activityFixedEpoch (state := common)
      (epoch := computeEpochAtSlot preset attestation.data.slot) maxLookahead (by omega)
    rcases fromBlock with ⟨baseLe, rfl⟩ | ⟨-, _, -, slotsOk⟩
    · obtain ⟨targetBlock, rfl⟩ := reachable.block_of_fork targetBlockFound
      by_cases anchor : targetBlock = anchorBlock
      · -- The target block is the anchor, and its state runs on to the head.
        exact (anchorRun (anchor ▸ rfl)).committees_count (by omega)
          (le_activityFixedEpoch maxLookahead (by omega)) headInRing
      · -- Otherwise the target state is at the slot of the target block, the start.
        obtain ⟨kept, keptFound, -, notAnchor⟩ := reachable.blockStatesFromParents targetBlockFound
        simp only [baseFound, Option.some.injEq, ForkedBeaconState.mk.injEq, heq_eq_eq, true_and]
            at keptFound
        subst keptFound
        obtain ⟨_, _, _, _, -, message, -, transition⟩ := notAnchor anchor
        have atStart : targetState.slot = start := UInt64.le_antisymm
          ((stateTransition_slot transition).2 ▸ message ▸ targetBlockLe) baseLe
        have := getCurrentEpoch_eq_of_start startEpoch atStart
        exact toTarget.committees_agree toHead final fixed (by omega) headInRing
    · have := getCurrentEpoch_eq_of_start startEpoch (processSlots_slot slotsOk).2
      exact (toTarget.trans (runKept_processSlots slotsOk)).committees_agree toHead final fixed
        (by omega) headInRing
  · exact run.committees_count (by omega) (le_activityFixedEpoch maxLookahead (by omega))
      headInRing

/-- A voter is active in the head state before its target, or its activation epoch is the target. -/
theorem Store.ForwardReachableWith.active_or_newlyActive_of_voteOrigin {checks : SignatureChecks}
    -- The slot of the anchor block is at most the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store is built by running every handler with one setting of the signature checks.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The value of `MAX_SEED_LOOKAHEAD` is at least one epoch.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {root head : Root} {block : ForkedBeaconBlock preset} {validator : ValidatorIndex}
    {attestation : Attestation preset fork} {targetState headState : BeaconState preset fork}
    {previous : Epoch}
    -- The store holds a block `block` at the root `root`.
    (found : store.blocks[root]? = some block)
    -- The head descends from that block.
    (headDescends : store.isAncestor fork ⟨head, .pending⟩ ⟨root, .pending⟩ = .ok true)
    -- The vote passed the committee check in the state of its target.
    (origin : store.VoteOrigin config validator attestation)
    -- The block the vote is for descends from the block at `root`.
    (voteDescends : store.isAncestor fork ⟨attestation.data.beaconBlockRoot, .pending⟩
      ⟨root, .pending⟩ = .ok true)
    -- The target epoch is at most two epochs after the epoch of that block.
    (horizon : attestation.data.target.epoch.toNat ≤
      (computeEpochAtSlot preset block.slot).toNat + 2)
    -- The epoch `previous` is the one just before the target epoch.
    (before : previous.toNat + 1 = attestation.data.target.epoch.toNat)
    -- The store holds `targetState` as the state of the target checkpoint of the vote.
    (targetFound : store.checkpointStates[attestation.data.target]? = some ⟨fork, targetState⟩)
    -- The store holds `headState` as the state of the head block.
    (headFound : store.blockStates[head]? = some ⟨fork, headState⟩) :
    -- Either the voter is active in the head state in the epoch `previous`.
    validator ∈ getActiveValidatorIndices headState previous ∨
      -- Or the target state holds a record `voter` at the position of the voter.
      ∃ voter : Validator, targetState.validators.data[validator.toNat]? = some voter ∧
        -- Its activation epoch is the target epoch.
        voter.activationEpoch = attestation.data.target.epoch := by
  -- Within two epochs, the two states agree on activity before the target, so in `previous`.
  have reachable := reached.reachable
  -- The target state is the state of the target block, perhaps processed to the start.
  obtain ⟨base, start, baseFound, startOk, fromBlock⟩ :=
    reached.checkpointStatesFromBlocks targetFound
  -- The two states have the same active validators in the epoch before the target.
  have same : getActiveValidatorIndices headState previous =
      getActiveValidatorIndices targetState previous := by
    rcases reached.runs_of_voteOrigin anchorSlot found headDescends origin rfl voteDescends
        targetFound headFound baseFound startOk with
      ⟨-, common, -, commonFound, -, -, toTarget, toHead, -⟩ | ⟨-, run⟩
    · -- Both states run from the state of the block, which keeps activity a little past it.
      have commonLe := reachable.slot_le_of_blockState anchorSlot found commonFound
      have blockEpochLe : (computeEpochAtSlot preset block.slot).toNat ≤
          (getCurrentEpoch common).toNat := by
        rw [getCurrentEpoch_toNat]
        exact epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp commonLe)
      have fixed := le_activityFixedEpoch (state := common) (epoch := previous) maxLookahead
        (by omega)
      have baseToTarget : RunKept base targetState := by
        rcases fromBlock with ⟨-, rfl⟩ | ⟨-, _, -, slotsOk⟩
        · exact RunKept.refl _
        · exact runKept_processSlots slotsOk
      rw [toHead.active.getActiveValidatorIndices_eq fixed,
        (toTarget.trans baseToTarget).active.getActiveValidatorIndices_eq fixed]
    · -- The target state is at or after the start of the target epoch, and runs to the head.
      have targetEpochLe := reached.epoch_le_of_checkpointState targetFound origin.targetEpoch
      rw [← origin.targetEpoch] at targetEpochLe
      exact run.active.getActiveValidatorIndices_eq
        (le_activityFixedEpoch maxLookahead (by omega))
  rw [same]
  -- The voter is in a committee of the target epoch, so active then in the target state.
  obtain ⟨stored, index, committee, storedFound, -, committeeOk, member⟩ :=
    origin.exists_mem_committee
  simp only [targetFound, Option.some.injEq] at storedFound
  subst storedFound
  have activeAtTarget := mem_getActiveValidatorIndices_of_getBeaconCommittee committeeOk member
  obtain ⟨voter, voterFound, isActive⟩ := (mem_iff_of_getActiveValidatorIndicesChecked_ok
    (getActiveValidatorIndicesChecked_of_getBeaconCommittee committeeOk)).mp activeAtTarget
  rw [← origin.targetEpoch] at isActive
  by_cases fresh : voter.activationEpoch = attestation.data.target.epoch
  · exact .inr ⟨voter, voterFound, fresh⟩
  · -- Active at the target epoch and activated before it, so active in the epoch before.
    refine .inl (mem_getActiveValidatorIndices_of_isActiveAt
      (isActiveAt_eq_true_iff.mpr ⟨voter, voterFound, ?_⟩))
    have notSame : voter.activationEpoch.toNat ≠ attestation.data.target.epoch.toNat :=
      fun eq => fresh (UInt64.toNat_inj.mp eq)
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
      UInt64.lt_iff_toNat_lt] at isActive ⊢
    omega

end EthLib.Consensus
