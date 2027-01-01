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
  {store : Store preset fork} {optimistic : OptimisticStore preset fork}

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
    {head root : Root} {block : BeaconBlock preset fork} {balanceSource : BeaconState preset fork}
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
    (descends : store.isAncestor { root := head } { root } = .ok true)
    -- The current slot is at most one epoch after the start of the range.
    (near : (computeEpochAtSlot preset currentSlot).toNat ≤
      (computeEpochAtSlot preset startSlot).toNat + 1)
    -- The rule reads the committees in the state of the head.
    (participantsOk : store.getCommitteesBetweenSlots head startSlot lastSlot = .ok participants) :
    -- Each supporter of the block in the tally of `balanceSource` is in `participants`.
    ∀ v ∈ store.supportersOf balanceSource { root }, v ∈ participants := by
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
  obtain ⟨headState, headFound, -, -⟩ := reached.reachable.blockStatesFromParents headBlockFound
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
  obtain ⟨kept, count⟩ := reached.committeesKept_of_voteOrigin anchorSlot minLookahead
    maxLookahead (by omega) found descends origin votedRoot voteDescends (by omega) targetFound
    headFound (by omega)
  rw [← UInt64.le_iff_toNat_le] at low high
  exact Store.mem_getCommitteesBetweenSlots participantsOk low high
    (Store.blockState_ok_iff.mpr headFound) (count ▸ below)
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
    {head root : Root} {block : BeaconBlock preset fork} {balanceSource : BeaconState preset fork}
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
    (descends : store.isAncestor { root := head } { root } = .ok true)
    -- The range holds no whole epoch.
    (partialRange : isFullValidatorSetCovered preset startSlot lastSlot = .ok false)
    -- The rule reads the committees in the state of the head.
    (participantsOk : store.getCommitteesBetweenSlots head startSlot lastSlot = .ok participants) :
    -- Each supporter of the block in the tally of `balanceSource` is in `participants`.
    ∀ v ∈ store.supportersOf balanceSource { root }, v ∈ participants :=
  reached.supportersOf_mem_committees_of_near anchorSlot minLookahead maxLookahead ring slotOk
    blockOk startLe lastOk descends
    -- A range without a whole epoch ends at most one epoch after its start.
    (epochAtSlot_le_of_not_isFullValidatorSetCovered partialRange (by
      obtain ⟨-, value⟩ := subChecked_ok_iff.mp lastOk
      simp only [UInt64.toNat_one] at value
      omega))
    participantsOk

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
    {head root : Root} {balanceSource : BeaconState preset fork}
    {currentSlot firstSlot lastSlot startSlot : Slot} {block parentBlock : BeaconBlock preset fork}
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
    (maximumOk : store.computeCommitteeWeightBetweenSlots head balanceSource firstSlot lastSlot =
      .ok maximumSupport)
    -- The discount is the votes for the parent from the empty slots, less their adversarial weight.
    (discountOk :
      store.computeEmptySlotSupportDiscount config head balanceSource root = .ok discount)
    -- The adversary is the largest weight that the adversary can give the block.
    (adversaryOk : store.getAdversarialWeight config head balanceSource root = .ok adversary)
    -- The range starts at or before the slot of the block.
    (startLe : startSlot ≤ block.slot)
    -- The adversary of the range must be that of the block, as for the range that the rule uses.
    (rangeOk : store.computeAdversarialWeight config head balanceSource startSlot lastSlot =
      .ok adversary)
    -- The range must hold no whole epoch.
    (partialRange : isFullValidatorSetCovered preset startSlot lastSlot = .ok false)
    -- The participants are the members of the committees of the range, read in the head state.
    (participantsOk : store.getCommitteesBetweenSlots head startSlot lastSlot = .ok participants)
    -- The head descends from the block.
    (descends : store.isAncestor { root := head } { root } = .ok true)
    -- The store finds the block one-confirmed.
    (confirmed : store.isOneConfirmed config optimistic head balanceSource
      (store.tallyVotes balanceSource) root = .ok true)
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
        {v ∈ store.supportersOf balanceSource { root } | v ∈ J} :=
  Store.lt_two_mul_honest_supportersOf_of_isOneConfirmed indexable slotOk blockOk parentOk boostOk
    firstOk lastOk maximumOk discountOk adversaryOk rangeOk participantsOk confirmed
    (reached.supportersOf_mem_committees anchorSlot minLookahead maxLookahead ring slotOk
      blockOk startLe lastOk descends partialRange participantsOk)
    aligned increment dishonest byzantine

/-! ## Confirmation margins across batches of attester slashings -/

section SlashingMargin

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {s t : Store preset fork} {src : BeaconState preset fork} {head root : Root}
  {b parent : BeaconBlock preset fork} {now : Slot}

private abbrev EquivocatorGrowth (s t : Store preset fork) : Prop :=
  (∃ ids, t = { s with equivocatingIndices := ids }) ∧
    ∀ v ∈ s.equivocatingIndices, v ∈ t.equivocatingIndices

private theorem equivocatorGrowth_of_foldlM {batch : List (AttesterSlashing preset fork)}
    (run : batch.foldlM (fun st item => st.onAttesterSlashing config checks item) s = .ok t) :
    EquivocatorGrowth s t := by
  induction batch generalizing s with
  | nil =>
    have eq : s = t := Except.ok.inj run
    subst t
    exact ⟨⟨s.equivocatingIndices, rfl⟩, fun _ h => h⟩
  | cons item rest ih =>
    rw [List.foldlM_cons, bind_ok_iff] at run
    obtain ⟨mid, step, tail⟩ := run
    obtain ⟨⟨ids, eq⟩, grow⟩ := ih tail
    refine ⟨⟨ids, ?_⟩, fun v h => grow v ?_⟩
    · rw [eq, (Store.onAttesterSlashing_eq_ok_iff.mp step).2.2]
      rfl
    · exact (Store.mem_equivocatingIndices_of_onAttesterSlashing step).mpr (.inl h)

private theorem getCommitteesBetweenSlots_of_growth (grow : EquivocatorGrowth s t) {i j : Slot} :
    t.getCommitteesBetweenSlots head i j = s.getCommitteesBetweenSlots head i j := by
  obtain ⟨ids, rfl⟩ := grow.1
  rfl

private theorem computeCommitteeWeightBetweenSlots_of_growth (grow : EquivocatorGrowth s t)
    {i j : Slot} :
    t.computeCommitteeWeightBetweenSlots head src i j =
      s.computeCommitteeWeightBetweenSlots head src i j := by
  simp only [Store.computeCommitteeWeightBetweenSlots, Store.computeCommitteeWeightAndMembers,
    getCommitteesBetweenSlots_of_growth grow]

private theorem voteCountsFor_of_growth (grow : EquivocatorGrowth s t) {node : ForkChoiceNode}
    {v : ValidatorIndex} (vote : s.voteCountsFor node v = true)
    (clean : v ∉ t.equivocatingIndices) :
    t.voteCountsFor node v = true := by
  obtain ⟨ids, rfl⟩ := grow.1
  obtain ⟨msg, tip, latest, -, supported, desc⟩ := s.exists_of_voteCountsFor vote
  refine Store.voteCountsFor_of_check _ latest (by simpa using clean) ?_
  refine bind_ok_iff.mpr ⟨tip, supported, ?_⟩
  simp only [Store.isAncestor, bind_ok_iff] at desc ⊢
  obtain ⟨block, found, reached, walk, test⟩ := desc
  exact ⟨block, found, reached, Store.getAncestor_of_blocks (store := s) (fun h => h) walk, test⟩

private theorem supportersOf_subset_of_growth (grow : EquivocatorGrowth s t)
    (indexable : src.RegistryIndexable) {node : ForkChoiceNode}
    {members : Std.TreeSet ValidatorIndex} (cover : ∀ v ∈ s.supportersOf src node, v ∈ members) :
    s.supportersOf src node ⊆ t.supportersOf src node ∪ t.equivocatorsOf src members := by
  intro v hv
  by_cases known : v ∈ t.equivocatingIndices
  · apply Finset.mem_union_right
    refine Finset.mem_filter.mpr ⟨?_, known⟩
    rw [Store.activeMembers, Finset.mem_filter, List.mem_toFinset, Std.TreeSet.mem_toList]
    exact ⟨cover v hv, Store.isActiveAt_of_mem_supportersOf indexable hv⟩
  · apply Finset.mem_union_left
    simp only [Store.supportersOf, List.mem_toFinset, List.mem_map, List.mem_filter] at hv ⊢
    obtain ⟨entry, ⟨inside, counts⟩, rfl⟩ := hv
    exact ⟨entry, ⟨inside, voteCountsFor_of_growth grow counts known⟩, rfl⟩

private theorem parentVotersOf_subset_of_growth (grow : EquivocatorGrowth s t)
    {members : Std.TreeSet ValidatorIndex} :
    s.parentVotersOf src members b parent ⊆
      t.parentVotersOf src members b parent ∪ t.equivocatorsOf src members := by
  obtain ⟨ids, rfl⟩ := grow.1
  intro v hv
  obtain ⟨active, unslashed, -, supports⟩ := Finset.mem_filter.mp hv
  rw [Finset.mem_union, Store.parentVotersOf, Store.equivocatorsOf, Finset.mem_filter,
    Finset.mem_filter]
  by_cases known : v ∈ ids
  · exact .inr ⟨active, known⟩
  · exact .inl ⟨active, unslashed, known, supports⟩

private theorem stake_add_equivocators_le (grow : EquivocatorGrowth s t)
    {members : Std.TreeSet ValidatorIndex} {old new : Finset ValidatorIndex}
    (dis : Disjoint old (s.equivocatorsOf src members))
    (move : old ⊆ new ∪ t.equivocatorsOf src members) (wt : ValidatorIndex → Nat) :
    stake wt old + stake wt (s.equivocatorsOf src members) ≤
      stake wt new + stake wt (t.equivocatorsOf src members) := by
  have sub : old ∪ s.equivocatorsOf src members ⊆ new ∪ t.equivocatorsOf src members := by
    intro v hv
    rcases Finset.mem_union.mp hv with voter | known
    · exact move voter
    · obtain ⟨active, h⟩ := Finset.mem_filter.mp known
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨active, grow.2 v h⟩)
  have sum : stake wt (old ∪ s.equivocatorsOf src members) =
      stake wt old + stake wt (s.equivocatorsOf src members) := Finset.sum_union dis
  rw [← sum]
  exact (stake_mono sub).trans (stake_union_le _ _)

private theorem excess_loss_bound {u v q r a : Nat} (paid : u + q ≤ v + r) :
    u + (a - r) ≤ v + (a - q) + ((r - a) - (q - a)) := by
  omega

private theorem rangeLoss_of_growth {i j : Slot} {adv0 adv1 : Gwei}
    {old new : Finset ValidatorIndex}
    -- Only the set of known equivocators grows.
    (grow : EquivocatorGrowth s t)
    -- The old adversarial weight is `adv0`.
    (before : s.computeAdversarialWeight config head src i j = .ok adv0)
    -- The new adversarial weight is `adv1`.
    (after : t.computeAdversarialWeight config head src i j = .ok adv1)
    -- Old voters either remain or become known equivocators in these committees.
    (charge : ∀ members, s.getCommitteesBetweenSlots head i j = .ok members →
      Disjoint old (s.equivocatorsOf src members) ∧
      old ⊆ new ∪ t.equivocatorsOf src members) :
    -- The increase in excess equivocation bounds the net loss.
    ∃ w q0 q1 : Gwei, s.computeCommitteeWeightBetweenSlots head src i j = .ok w ∧
      s.getEquivocationScore head src i j = .ok q0 ∧
      t.getEquivocationScore head src i j = .ok q1 ∧
      stake (fun v => balanceAt src v.toNat) old + adv1.toNat ≤
        stake (fun v => balanceAt src v.toNat) new + adv0.toNat +
          ((q1.toNat - w.toNat / 100 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat) -
            (q0.toNat - w.toNat / 100 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat)) := by
  obtain ⟨w, a, q0, weight, share, read0, rfl⟩ := Store.computeAdversarialWeight_steps before
  obtain ⟨w', a', q1, weight', share', read1, rfl⟩ := Store.computeAdversarialWeight_steps after
  rw [computeCommitteeWeightBetweenSlots_of_growth grow, weight, Except.ok.injEq] at weight'
  subst w'
  rw [share, Except.ok.injEq] at share'
  subst a'
  obtain ⟨members, ok, st0⟩ := Store.exists_stake_equivocatorsOf_of_getEquivocationScore read0
  obtain ⟨others, ok', st1⟩ := Store.exists_stake_equivocatorsOf_of_getEquivocationScore read1
  rw [getCommitteesBetweenSlots_of_growth grow, ok, Except.ok.injEq] at ok'
  subst others
  obtain ⟨dis, move⟩ := charge members ok
  have paid := stake_add_equivocators_le grow dis move (fun v => balanceAt src v.toNat)
  rw [st0, st1] at paid
  refine ⟨w, q0, q1, weight, read0, read1, ?_⟩
  have hundred : UInt64.toNat 100 = 100 := rfl
  rw [toNat_saturatingSub, toNat_saturatingSub, (mulChecked_ok_iff.mp share).2,
    UInt64.toNat_div, hundred]
  exact excess_loss_bound paid

private theorem block_of_growth (grow : EquivocatorGrowth s t) : t.block = s.block := by
  obtain ⟨ids, rfl⟩ := grow.1
  rfl

private theorem subChecked_eq_sub {a b c : Slot} (ok : subChecked a b = .ok c) : c = a - b := by
  obtain ⟨le, val⟩ := subChecked_ok_iff.mp ok
  exact UInt64.toNat_inj.mp (val.trans (UInt64.toNat_sub_of_le a b
    (UInt64.le_iff_toNat_le.mpr le)).symm)

private theorem gapLoss_of_growth {disc0 disc1 : Gwei}
    -- Slashing preserves blocks and can only add equivocators.
    (grow : EquivocatorGrowth s t)
    -- The block and its parent delimit the gap.
    (blockOk : s.block root = .ok b)
    -- The parent block is stored.
    (parentOk : s.block b.parentRoot = .ok parent)
    -- The slot after the parent fits in 64 bits.
    (firstOk : addChecked parent.slot 1 = .ok (parent.slot + 1))
    -- The old discount is `disc0`.
    (before : s.computeEmptySlotSupportDiscount config head src root = .ok disc0)
    -- The new discount is `disc1`.
    (after : t.computeEmptySlotSupportDiscount config head src root = .ok disc1) :
    -- The loss of discount is at most the excess increase in the gap.
    ∃ z r0 r1 : Gwei,
      s.computeCommitteeWeightBetweenSlots head src (parent.slot + 1) (b.slot - 1) = .ok z ∧
      s.getEquivocationScore head src (parent.slot + 1) (b.slot - 1) = .ok r0 ∧
      t.getEquivocationScore head src (parent.slot + 1) (b.slot - 1) = .ok r1 ∧
      disc0.toNat ≤ disc1.toNat +
        ((r1.toNat - z.toNat / 100 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat) -
          (r0.toNat - z.toNat / 100 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat)) := by
  obtain ⟨last, members, adv, sub, ok, a0, val0, -⟩ :=
    Store.exists_stake_parentVotersOf_of_computeEmptySlotSupportDiscount
      blockOk parentOk firstOk before
  obtain ⟨last', others, adv', sub', ok', a1, val1, -⟩ :=
    Store.exists_stake_parentVotersOf_of_computeEmptySlotSupportDiscount
      (by rw [block_of_growth grow, blockOk]) (by rw [block_of_growth grow, parentOk]) firstOk after
  obtain rfl := subChecked_eq_sub sub
  obtain rfl := subChecked_eq_sub sub'
  rw [getCommitteesBetweenSlots_of_growth grow, ok, Except.ok.injEq] at ok'
  subst others
  have charge := rangeLoss_of_growth (old := s.parentVotersOf src members b parent)
      (new := t.parentVotersOf src members b parent) grow a0 a1 (by
    intro set found
    rw [ok, Except.ok.injEq] at found
    subst set
    refine ⟨Finset.disjoint_left.mpr ?_, parentVotersOf_subset_of_growth grow⟩
    intro v voter known
    exact (Store.mem_parentVotersOf.mp voter).2.2.1 (Finset.mem_filter.mp known).2)
  obtain ⟨z, r0, r1, weight, read0, read1, loss⟩ := charge
  refine ⟨z, r0, r1, weight, read0, read1, ?_⟩
  omega

/-- The start slot of the fast-confirmation voting window for a block and its parent. -/
def confirmationWindowStart (b parent : BeaconBlock preset fork) : Slot :=
  if computeEpochAtSlot preset parent.slot < computeEpochAtSlot preset b.slot then
    computeEpochAtSlot preset b.slot * preset.SLOTS_PER_EPOCH
  else
    b.slot

private theorem confirmationWindowStart_facts (b parent : BeaconBlock preset fork) :
    confirmationWindowStart b parent ≤ b.slot ∧
    computeEpochAtSlot preset (confirmationWindowStart b parent) =
      computeEpochAtSlot preset b.slot := by
  have pos : 0 < preset.SLOTS_PER_EPOCH :=
    UInt64.lt_iff_toNat_lt.mpr preset.slotsPerEpoch_toNat_pos
  have ok := computeStartSlotAtEpoch_computeEpochAtSlot (preset := preset) b.slot
  unfold confirmationWindowStart
  split
  · exact ⟨UInt64.le_iff_toNat_le.mpr (computeStartSlotAtEpoch_le_lt pos ok).1,
      computeEpochAtSlot_computeStartSlotAtEpoch pos ok⟩
  · exact ⟨UInt64.le_refl _, rfl⟩

private theorem getAdversarialWeight_eq_window {last : Slot}
    (clock : s.getCurrentSlot config = .ok now) (blockOk : s.block root = .ok b)
    (parentOk : s.block b.parentRoot = .ok parent) (lastOk : subChecked now 1 = .ok last) :
    s.getAdversarialWeight config head src root =
      s.computeAdversarialWeight config head src (confirmationWindowStart b parent) last := by
  have epoch : s.getBlockEpoch root = .ok (computeEpochAtSlot preset b.slot) := by
    simp only [Store.getBlockEpoch, blockOk, bind, Except.bind, pure, Except.pure]
  have prev : s.getBlockEpoch b.parentRoot = .ok (computeEpochAtSlot preset parent.slot) := by
    simp only [Store.getBlockEpoch, parentOk, bind, Except.bind, pure, Except.pure]
  unfold confirmationWindowStart
  split
  · rename_i lt
    exact Store.getAdversarialWeight_of_lt clock blockOk epoch prev lt
      (computeStartSlotAtEpoch_computeEpochAtSlot b.slot) lastOk
  · rename_i ge
    exact Store.getAdversarialWeight_of_not_lt clock blockOk epoch prev ge lastOk

private theorem safetyThreshold_parts {h : Gwei}
    -- The current slot determines the end of the voting window.
    (clock : s.getCurrentSlot config = .ok now)
    -- The block is held in the store.
    (blockOk : s.block root = .ok b)
    -- The parent determines where to start counting empty slots.
    (parentOk : s.block b.parentRoot = .ok parent)
    -- The rule returns this threshold without an arithmetic error.
    (read : s.computeSafetyThreshold config head root src = .ok h) :
    -- Recover the checked inputs and keep both bounds from rounding down.
    ∃ boost m disc adv : Gwei, computeProposerScore config src = .ok boost ∧
      addChecked parent.slot 1 = .ok (parent.slot + 1) ∧ subChecked now 1 = .ok (now - 1) ∧
      s.computeCommitteeWeightBetweenSlots head src (parent.slot + 1) (now - 1) = .ok m ∧
      s.computeEmptySlotSupportDiscount config head src root = .ok disc ∧
      s.computeAdversarialWeight config head src (confirmationWindowStart b parent) (now - 1) =
        .ok adv ∧
      2 * h.toNat + disc.toNat ≤ m.toNat + boost.toNat + 2 * adv.toNat ∧
      m.toNat + boost.toNat + 2 * adv.toNat ≤ 2 * h.toNat + disc.toNat + 1 := by
  obtain ⟨n, block, prev, boost, first, last, m, disc, adv, time, found, prior, score,
    add, sub, weight, discount, adversary⟩ := Store.computeSafetyThreshold_eq_ok read
  rw [clock, Except.ok.injEq] at time
  subst n
  rw [blockOk, Except.ok.injEq] at found
  subst block
  rw [parentOk, Except.ok.injEq] at prior
  subst prev
  obtain rfl := Except.ok.inj (add.symm.trans (addChecked_of_lt (addChecked_ok_iff.mp add).1))
  obtain rfl := subChecked_eq_sub sub
  refine ⟨boost, m, disc, adv, score, add, sub, weight, discount,
    (getAdversarialWeight_eq_window clock blockOk parentOk sub).symm.trans adversary, ?_⟩
  rw [Store.computeSafetyThreshold_of_steps clock blockOk parentOk score add sub weight
    discount adversary] at read
  split at read
  · cases read
  · rename_i fits
    simp only [bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at read
    obtain ⟨base, baseOk, twice, twiceOk, total, totalOk, rfl⟩ := read
    rw [addChecked_ok_iff] at baseOk totalOk
    rw [mulChecked_ok_iff, show UInt64.toNat 2 = 2 from rfl] at twiceOk
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at fits
    have le : disc ≤ total := UInt64.le_iff_toNat_le.mpr (by omega)
    rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ le, show UInt64.toNat 2 = 2 from rfl]
    omega

private theorem isOneConfirmed_parts {opt : OptimisticStore preset fork} {kept : Bool}
    (found : s.block root = .ok b)
    (test : s.isOneConfirmed config opt head src (s.tallyVotes src) root = .ok kept) :
    ∃ v h : Gwei, s.getAttestationScore { root := root } src = .ok v ∧
      s.computeSafetyThreshold config head root src = .ok h ∧
      (kept = true ↔ h < v ∧ opt.isPendingOptimistic config root b = false) := by
  simp only [Store.isOneConfirmed, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at test
  obtain ⟨v, support, h, bound, block, ok, rfl⟩ := test
  rw [found, Except.ok.injEq] at ok
  subst block
  exact ⟨v, h, support, bound, by simp⟩

private theorem combine_margin_loss {v0 v1 h0 h1 d0 d1 a0 a1 base x y : Nat}
    (old : base + 2 * a0 ≤ 2 * h0 + d0 + 1) (new : 2 * h1 + d1 ≤ base + 2 * a1)
    (block : v0 + a1 ≤ v1 + a0 + x) (gap : d0 ≤ d1 + y) :
    v0 + h1 ≤ v1 + h0 + x + (y + 1) / 2 := by
  omega

end SlashingMargin

/-- Fast-confirmation margins survive a slashing batch up to excess equivocation in both windows. -/
theorem Store.isOneConfirmed_of_onAttesterSlashing_foldlM
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {anchor : BeaconState preset fork} {ab : BeaconBlock preset fork}
    {s t : Store preset fork} {opt : OptimisticStore preset fork}
    {src : BeaconState preset fork} {head root : Root}
    {b parent : BeaconBlock preset fork} {now : Slot} {kept : Bool}
    (batch : List (AttesterSlashing preset fork))
    -- Every slashing in the batch is accepted by the store.
    (run : batch.foldlM (fun st item => st.onAttesterSlashing config checks item) s = .ok t)
    -- The original store was built with a forward clock and fixed signature checks.
    (reach : Store.ForwardReachableWith config checks anchor ab s)
    -- The anchor block is no later than the anchor state.
    (anchored : ab.slot ≤ anchor.slot)
    -- Every position of the balance source fits a validator index.
    (indexable : src.RegistryIndexable)
    -- The minimum seed lookahead is at least one epoch.
    (lo : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The maximum seed lookahead is at least one epoch.
    (hi : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The mix ring retains the seeds needed for committee agreement.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The current slot determines the end of the voting window.
    (clock : s.getCurrentSlot config = .ok now)
    -- The store holds the block being tested.
    (blockOk : s.block root = .ok b)
    -- Its parent determines the skipped slots.
    (parentOk : s.block b.parentRoot = .ok parent)
    -- The head descends from the tested block.
    (desc : s.isAncestor { root := head } { root := root } = .ok true)
    -- The current epoch is at most one past the block's epoch.
    (near : (computeEpochAtSlot preset now).toNat ≤ (computeEpochAtSlot preset b.slot).toNat + 1)
    -- The original tally confirms the block.
    (confirmed : s.isOneConfirmed config opt head src (s.tallyVotes src) root = .ok true)
    -- The rule returns a verdict on the new tally.
    (retest : t.isOneConfirmed config opt head src (t.tallyVotes src) root = .ok kept) :
    -- Both committee windows recover their weights and equivocation scores, bounding margin loss.
    ∃ w q0 q1 z r0 r1 v0 v1 h0 h1 : Gwei,
      s.computeCommitteeWeightBetweenSlots head src (confirmationWindowStart b parent) (now - 1) =
        .ok w ∧
      s.getEquivocationScore head src (confirmationWindowStart b parent) (now - 1) = .ok q0 ∧
      t.getEquivocationScore head src (confirmationWindowStart b parent) (now - 1) = .ok q1 ∧
      s.computeCommitteeWeightBetweenSlots head src (parent.slot + 1) (b.slot - 1) = .ok z ∧
      s.getEquivocationScore head src (parent.slot + 1) (b.slot - 1) = .ok r0 ∧
      t.getEquivocationScore head src (parent.slot + 1) (b.slot - 1) = .ok r1 ∧
      s.getAttestationScore { root := root } src = .ok v0 ∧
      t.getAttestationScore { root := root } src = .ok v1 ∧
      s.computeSafetyThreshold config head root src = .ok h0 ∧
      t.computeSafetyThreshold config head root src = .ok h1 ∧
      h0 < v0 ∧
      v0.toNat + h1.toNat ≤
        v1.toNat + h0.toNat +
          ((q1.toNat - w.toNat / 100 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat) -
            (q0.toNat - w.toNat / 100 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat)) +
          (((r1.toNat - z.toNat / 100 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat) -
            (r0.toNat - z.toNat / 100 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat)) + 1) / 2 ∧
      (h0.toNat +
          ((q1.toNat - w.toNat / 100 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat) -
            (q0.toNat - w.toNat / 100 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat)) +
          (((r1.toNat - z.toNat / 100 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat) -
            (r0.toNat - z.toNat / 100 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat)) + 1) / 2 <
        v0.toNat → kept = true) := by
  have grow := equivocatorGrowth_of_foldlM run
  have clock' : t.getCurrentSlot config = .ok now := by
    obtain ⟨ids, rfl⟩ := grow.1
    exact clock
  have block' : t.block root = .ok b := by rw [block_of_growth grow, blockOk]
  have parent' : t.block b.parentRoot = .ok parent := by rw [block_of_growth grow, parentOk]
  obtain ⟨v0, h0, votes0, bound0, test0⟩ := isOneConfirmed_parts blockOk confirmed
  obtain ⟨v1, h1, votes1, bound1, test1⟩ := isOneConfirmed_parts block' retest
  obtain ⟨above, valid⟩ := test0.mp rfl
  obtain ⟨boost, m, disc0, adv0, score, firstOk, lastOk, weight, gap0, range0, -, upper⟩ :=
    safetyThreshold_parts clock blockOk parentOk bound0
  obtain ⟨boost', m', disc1, adv1, score', -, -, weight', gap1, range1, lower, -⟩ :=
    safetyThreshold_parts clock' block' parent' bound1
  rw [score, Except.ok.injEq] at score'
  subst boost'
  rw [computeCommitteeWeightBetweenSlots_of_growth grow, weight, Except.ok.injEq] at weight'
  subst m'
  obtain ⟨z, r0, r1, wz, gr0, gr1, gap⟩ := gapLoss_of_growth grow blockOk parentOk firstOk gap0 gap1
  obtain ⟨startLe, sameEpoch⟩ := confirmationWindowStart_facts b parent
  let node : ForkChoiceNode := { root := root }
  obtain ⟨w, q0, q1, ww, qr0, qr1, loss⟩ := rangeLoss_of_growth
    (old := s.supportersOf src node) (new := t.supportersOf src node) grow range0 range1 (by
      intro members read
      refine ⟨Store.disjoint_supportersOf_equivocatorsOf, supportersOf_subset_of_growth grow
        indexable ?_⟩
      exact reach.supportersOf_mem_committees_of_near anchored lo hi ring clock blockOk startLe
        lastOk desc (by rw [sameEpoch]; exact near) read)
  rw [Store.stake_supportersOf indexable votes0, Store.stake_supportersOf indexable votes1] at loss
  have margin := combine_margin_loss upper lower loss gap
  refine ⟨w, q0, q1, z, r0, r1, v0, v1, h0, h1, ww, qr0, qr1, wz, gr0, gr1,
    votes0, votes1, bound0, bound1, above, margin, ?_⟩
  intro surplus
  refine test1.mpr ⟨UInt64.lt_iff_toNat_lt.mpr ?_, valid⟩
  omega

end EthLib.Consensus
