module

public import EthLib.Consensus.Proofs.ForkChoice.CommitteeAgreement
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Sets
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Supporters

/-!
# Proofs: each supporter of a tested block is in the committees that the rule reads

Lemmas 4 and 3 of [arXiv 2405.00549v4][fcr] need each supporter of the block in a set `W`.

For a range of the adversary with part of an epoch, `W` is the active members of its committees.

Each supporter is a member of the committees that the rule reads, with no assumption.

[fcr]: https://arxiv.org/abs/2405.00549v4
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models Models.ForkChoice

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset} {optimistic : OptimisticStore preset fork}

/-- In a range of slots without a whole epoch, each slot is at most one epoch after the start.

So is the slot after the end. -/
theorem epochAtSlot_le_of_not_isFullValidatorSetCovered {startSlot endSlot slot : Slot}
    (partialRange : isFullValidatorSetCovered preset startSlot endSlot = .ok false)
    (le : slot.toNat ≤ endSlot.toNat + 1) :
    (computeEpochAtSlot preset slot).toNat ≤ (computeEpochAtSlot preset startSlot).toNat + 1 := by
  simp only [isFullValidatorSetCovered, bind_ok_iff, mapError_ok_iff] at partialRange
  obtain ⟨afterFirst, first, lastOfFirst, last, afterEnd, after, notLater⟩ := partialRange
  have one : (1 : UInt64).toNat = 1 := rfl
  rw [Uint64.addChecked_ok_iff] at first after
  rw [Uint64.subChecked_ok_iff] at last
  rw [one] at last after
  have notLater : (afterEnd / preset.SLOTS_PER_EPOCH).toNat ≤
      (lastOfFirst / preset.SLOTS_PER_EPOCH).toNat := by
    simpa [pure, Except.pure, computeEpochAtSlot, UInt64.lt_iff_toNat_lt] using notLater
  rw [UInt64.toNat_div, UInt64.toNat_div] at notLater
  simp only [computeEpochAtSlot, UInt64.toNat_div]
  rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | positive
  · simp [zero]
  calc slot.toNat / preset.SLOTS_PER_EPOCH.toNat
      ≤ afterEnd.toNat / preset.SLOTS_PER_EPOCH.toNat := Nat.div_le_div_right (by omega)
    _ ≤ lastOfFirst.toNat / preset.SLOTS_PER_EPOCH.toNat := notLater
    _ ≤ (startSlot.toNat + preset.SLOTS_PER_EPOCH.toNat) / preset.SLOTS_PER_EPOCH.toNat :=
      Nat.div_le_div_right (by omega)
    _ = startSlot.toNat / preset.SLOTS_PER_EPOCH.toNat + 1 := Nat.add_div_right _ positive

/-- Each supporter of a block is a member of the committees that the rule reads for a range. -/
theorem Store.ForwardReachableWith.supportersOf_mem_committees_of_near
    {checks : SignatureChecks}
    -- The anchor block is not after its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store is built with one setting of the checks.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The value of `MIN_SEED_LOOKAHEAD` is at least one epoch.
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The value of `MAX_SEED_LOOKAHEAD` is at least one epoch.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The ring of mixes is longer than the minimum lookahead plus two epochs.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {head root : Root} {block : ForkedBeaconBlock preset}
    {stateFork : Fork} {balanceSource : BeaconState preset stateFork}
    {currentSlot startSlot lastSlot : Slot} {participants : Std.TreeSet ValidatorIndex}
    -- The current slot of the store is `currentSlot`.
    (slotOk : store.getCurrentSlot config = .ok currentSlot)
    -- The store holds the block `block` at `root`.
    (blockOk : store.block root = .ok block)
    -- The range starts at or before the slot of the block.
    (startLe : startSlot ≤ block.slot)
    -- The range ends at the last slot before the current one.
    (lastOk : subChecked currentSlot 1 = .ok lastSlot)
    -- The head descends from the block.
    (descends : store.isAncestor fork { root := head } { root } = .ok true)
    -- The current slot is at most one epoch after the start of the range.
    (near : (computeEpochAtSlot preset currentSlot).toNat ≤
      (computeEpochAtSlot preset startSlot).toNat + 1)
    -- The rule reads the committees in the state of the head.
    (participantsOk : store.getCommitteesBetweenSlots config fork head startSlot lastSlot =
      .ok participants)
    -- The next fork, if any, starts after the current epoch.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork,
      (computeEpochAtSlot preset currentSlot).toNat < next.2.toNat) :
    -- Each supporter of the block in the tally of `balanceSource` is in `participants`.
    ∀ v ∈ store.supportersOf fork balanceSource { root }, v ∈ participants := by
  intro v supporter
  have found : store.blocks[root]? = some block := Store.block_ok_iff.mp blockOk
  -- The vote of the supporter comes from an attestation of a slot of the range.
  obtain ⟨attestation, latest, origin, low, high⟩ :=
    reached.forwardReachable.votesHaveOrigins.slot_mem_range_of_mem_supportersOf blockOk startLe
      slotOk lastOk supporter
  -- It votes for a node that descends from the block.
  obtain ⟨message, voted, latest', -, supported, voteDescends⟩ :=
    store.exists_of_voteCountsFor (store.voteCountsFor_of_mem_supportersOf supporter)
  rw [latest, Option.some.injEq] at latest'
  subst latest'
  have votedRoot : voted.root = attestation.data.beaconBlockRoot :=
    Store.getSupportedNode_root supported
  -- The head has a state, at or before the current slot.
  obtain ⟨headBlock, headBlockFound, -⟩ := Store.slot_le_of_isAncestor found descends
  obtain ⟨value, atFork⟩ := reached.reachable.block_of_fork headBlockFound
  obtain ⟨headState, headFound, -, -⟩ :=
    reached.reachable.blockStatesFromParents (atFork ▸ headBlockFound)
  have headLe := reached.forwardReachable.slot_le_of_blockState_of_getCurrentSlot headFound
    slotOk
  -- The vote is at most one epoch after the block, and the head state one epoch after the vote.
  --
  -- The head state is at or before the current slot, which gives the second bound.
  obtain ⟨lastLe, lastValue⟩ := subChecked_ok_iff.mp lastOk
  have one : (1 : UInt64).toNat = 1 := rfl
  rw [one] at lastLe lastValue
  rw [UInt64.le_iff_toNat_le] at low high startLe headLe
  have voteNear := epoch_le_of_slot_le (preset := preset) attestation.data.slot currentSlot
    (by omega)
  have startBlock := epoch_le_of_slot_le (preset := preset) startSlot block.slot startLe
  have startVote := epoch_le_of_slot_le (preset := preset) startSlot attestation.data.slot low
  have headCurrent : (getCurrentEpoch headState).toNat ≤
      (computeEpochAtSlot preset currentSlot).toNat := by
    rw [getCurrentEpoch_toNat]
    exact epoch_le_of_slot_le _ _ headLe
  -- The store checks each vote against the committees in the state of its target.
  --
  -- The target state and the head state agree on the committees of the vote.
  obtain ⟨targetState, index, committee, targetFound, below, committeeOk, member⟩ :=
    origin.exists_mem_committee
  -- The target epoch is at most the current one, so no upgrade comes before it.
  obtain ⟨targetValue, rfl⟩ := reached.reachable.checkpointState_of_fork
    (fun next scheduled => by
      have := forkWindow next scheduled
      rw [origin.targetEpoch]
      omega) targetFound
  obtain ⟨kept, count⟩ := reached.committeesKept_of_voteOrigin anchorSlot minLookahead
    maxLookahead (by omega) found descends origin votedRoot voteDescends (by omega) targetFound
    headFound (by omega)
  rw [← UInt64.le_iff_toNat_le] at low high
  exact Store.mem_getCommitteesBetweenSlots participantsOk low high
    headFound (count ▸ below)
    ((kept _ _ rfl).trans committeeOk) member

/-- Each supporter of a block is a member of the committees that the rule reads for a range. -/
theorem Store.ForwardReachableWith.supportersOf_mem_committees {checks : SignatureChecks}
    -- The anchor block is not after its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store is built with one setting of the checks.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The value of `MIN_SEED_LOOKAHEAD` is at least one epoch.
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The value of `MAX_SEED_LOOKAHEAD` is at least one epoch.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The ring of mixes is longer than the minimum lookahead plus two epochs.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {head root : Root} {block : ForkedBeaconBlock preset}
    {stateFork : Fork} {balanceSource : BeaconState preset stateFork}
    {currentSlot startSlot lastSlot : Slot} {participants : Std.TreeSet ValidatorIndex}
    -- The current slot of the store is `currentSlot`.
    (slotOk : store.getCurrentSlot config = .ok currentSlot)
    -- The store holds the block `block` at `root`.
    (blockOk : store.block root = .ok block)
    -- The range starts at or before the slot of the block.
    (startLe : startSlot ≤ block.slot)
    -- The range ends at the last slot before the current one.
    (lastOk : subChecked currentSlot 1 = .ok lastSlot)
    -- The head descends from the block.
    (descends : store.isAncestor fork { root := head } { root } = .ok true)
    -- The range holds no whole epoch.
    (partialRange : isFullValidatorSetCovered preset startSlot lastSlot = .ok false)
    -- The rule reads the committees in the state of the head.
    (participantsOk : store.getCommitteesBetweenSlots config fork head startSlot lastSlot =
      .ok participants)
    -- The next fork, if any, starts after the current epoch.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork,
      (computeEpochAtSlot preset currentSlot).toNat < next.2.toNat) :
    -- Each supporter of the block in the tally of `balanceSource` is in `participants`.
    ∀ v ∈ store.supportersOf fork balanceSource { root }, v ∈ participants :=
  reached.supportersOf_mem_committees_of_near anchorSlot minLookahead maxLookahead ring slotOk
    blockOk startLe lastOk descends
    -- A range without a whole epoch ends at most one epoch after its start.
    (epochAtSlot_le_of_not_isFullValidatorSetCovered partialRange (by
      obtain ⟨-, value⟩ := subChecked_ok_iff.mp lastOk
      simp only [UInt64.toNat_one] at value
      omega))
    participantsOk forkWindow

/-- Lemmas 4 and 3 for a confirmed block whose range of the adversary holds part of an epoch. -/
theorem Store.ForwardReachableWith.lt_two_mul_honest_supportersOf_of_partialRange
    {checks : SignatureChecks} {J : Set ValidatorIndex} [DecidablePred (· ∈ J)]
    -- The anchor block must not be after its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store must be built with one setting of the checks.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The value of `MIN_SEED_LOOKAHEAD` must be at least one epoch.
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The value of `MAX_SEED_LOOKAHEAD` must be at least one epoch.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The ring of mixes must be longer than the minimum lookahead plus two epochs.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {head root : Root} {stateFork : Fork} {balanceSource : BeaconState preset stateFork}
    {currentSlot firstSlot lastSlot startSlot : Slot} {block parentBlock : ForkedBeaconBlock preset}
    -- The participants are a set of indices; the theorem proves that each supporter is one.
    {participants : Std.TreeSet ValidatorIndex}
    {proposerScore maximumSupport discount adversary : Gwei}
    -- Each position of the registry of the source of balances must fit a 64-bit index.
    (indexable : balanceSource.RegistryIndexable)
    -- The current slot of the store is `currentSlot`.
    (slotOk : store.getCurrentSlot config = .ok currentSlot)
    -- The store holds the block `block` at `root`.
    (blockOk : store.block root = .ok block)
    -- The store holds the parent of the block.
    (parentOk : store.block block.parentRoot = .ok parentBlock)
    -- The proposer score is read from the source of balances.
    (boostOk : computeProposerScore config balanceSource = .ok proposerScore)
    -- The first slot is the one after the parent's slot.
    (firstOk : addChecked parentBlock.slot 1 = .ok firstSlot)
    -- The range ends at the slot before the current one.
    (lastOk : subChecked currentSlot 1 = .ok lastSlot)
    -- The maximum support is the weight of the committees from the first to the last slot.
    (maximumOk :
      store.computeCommitteeWeightBetweenSlots config fork head balanceSource firstSlot lastSlot =
        .ok maximumSupport)
    -- The discount is the votes for the parent from the empty slots, less their adversarial weight.
    (discountOk :
      store.computeEmptySlotSupportDiscount config fork head balanceSource root = .ok discount)
    -- The adversary is the largest weight that the adversary can give the block.
    (adversaryOk : store.getAdversarialWeight config fork head balanceSource root = .ok adversary)
    -- The range starts at or before the slot of the block.
    (startLe : startSlot ≤ block.slot)
    -- The adversary of the range must be that of the block, as for the range that the rule uses.
    (rangeOk : store.computeAdversarialWeight config fork head balanceSource startSlot lastSlot =
      .ok adversary)
    -- The range must hold no whole epoch.
    (partialRange : isFullValidatorSetCovered preset startSlot lastSlot = .ok false)
    -- The participants are the members of the committees of the range, read in the head state.
    (participantsOk : store.getCommitteesBetweenSlots config fork head startSlot lastSlot =
      .ok participants)
    -- The next fork, if any, starts after the current epoch.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork,
      (computeEpochAtSlot preset currentSlot).toNat < next.2.toNat)
    -- The head descends from the block.
    (descends : store.isAncestor fork { root := head } { root } = .ok true)
    -- The store finds the block one-confirmed.
    (confirmed : store.isOneConfirmed config optimistic head balanceSource
      (store.tallyVotes fork balanceSource) root = .ok true)
    -- Assume that each effective balance of the source is a whole number of increments.
    (aligned : EffectiveBalancesAligned balanceSource)
    -- An increment must be a whole number of 100 Gwei, as 10^9 Gwei in the presets is.
    --
    -- The Phase 0 beacon chain specification sets the increment, §Presets, Gwei values.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    -- Assume that no known equivocator is honest.
    (dishonest : ∀ v ∈ store.equivocatingIndices, v ∉ J)
    -- Assume that the Byzantine validators hold at most β of the stake of `W`, Assumption 2.
    (byzantine : ByzantineStakeAtMost (fun v => balanceAt balanceSource v.toNat)
      -- Here `W` is the active members of the range's committees, as in Section 2.1 of the paper.
      (Store.activeMembers balanceSource participants) J
      -- Here β is the threshold of the configuration, in percent.
      config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat 100) :
    -- The maximum support plus the proposer score is less than the discount plus twice a stake.
    maximumSupport.toNat + proposerScore.toNat <
      -- A validator weighs its effective balance in the source of balances, and is active there.
      discount.toNat + 2 * stake (fun v => balanceAt balanceSource v.toNat)
        -- The stake is that of the honest validators the tally of the source counts for the block.
        {v ∈ store.supportersOf fork balanceSource { root } | v ∈ J} :=
  Store.lt_two_mul_honest_supportersOf_of_isOneConfirmed indexable slotOk blockOk parentOk boostOk
    firstOk lastOk maximumOk discountOk adversaryOk rangeOk participantsOk confirmed
    (reached.supportersOf_mem_committees anchorSlot minLookahead maxLookahead ring slotOk
      blockOk startLe lastOk descends partialRange participantsOk forkWindow)
    aligned increment dishonest byzantine

end EthLib.Consensus
