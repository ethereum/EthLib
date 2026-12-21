module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Indicators
public import EthLib.Consensus.Proofs.ForkChoice.Supporters

/-!
# Proofs: the sets of validators behind the numbers of the fast confirmation rule

The fast confirmation rule of [arXiv 2405.00549v4][fcr] compares numbers that the store computes.

Its proof reasons about sets of validators: the supporters of a block, the equivocators, and `W`.

Here `W` is a set of validators whose stake the store's weight of a range of slots covers.

This file builds each set from the store and shows that its stake is the store's number.

No theorem relates the vote that the store holds for an honest voter to its last vote.

[fcr]: https://arxiv.org/abs/2405.00549v4
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models Models.ForkChoice

variable {preset : Preset} {fork : Fork}

namespace Store

/-- The members of some committees that are active in a source of balances. -/
def activeMembers {stateFork : Fork} (balanceSource : BeaconState preset stateFork)
    (participants : Std.TreeSet ValidatorIndex) : Finset ValidatorIndex :=
  participants.toList.toFinset.filter
    (isActiveAt balanceSource (getCurrentEpoch balanceSource) ·.toNat)

/-- A validator is an active member of some committees when it is one of them, held by the source.

It must be active there in the epoch of that source. -/
theorem mem_activeMembers {stateFork : Fork} {balanceSource : BeaconState preset stateFork}
    {participants : Std.TreeSet ValidatorIndex} {v : ValidatorIndex} :
    v ∈ activeMembers balanceSource participants ↔ v ∈ participants ∧ ∃ validator,
      balanceSource.validators.data[v.toNat]? = some validator ∧
        isActiveValidator validator (getCurrentEpoch balanceSource) = true := by
  rw [activeMembers, Finset.mem_filter, List.mem_toFinset, Std.TreeSet.mem_toList]
  refine and_congr_right fun _ => ?_
  cases found : balanceSource.validators.data[v.toNat]? <;> simp [isActiveAt, found]

variable (store : Store preset)

/-- The known equivocators among the members of some committees active in a source of balances.
-/
def equivocatorsOf {stateFork : Fork} (balanceSource : BeaconState preset stateFork)
    (participants : Std.TreeSet ValidatorIndex) : Finset ValidatorIndex :=
  (activeMembers balanceSource participants).filter (· ∈ store.equivocatingIndices)

variable {store}

/-- The store's weight of the known equivocators of some committees is their stake.

A validator weighs its effective balance in the source of balances. -/
theorem stake_equivocatorsOf {stateFork : Fork} {balanceSource : BeaconState preset stateFork}
    {participants : Std.TreeSet ValidatorIndex} {score : Gwei}
    (computed : store.getEquivocationScoreOf balanceSource participants = .ok score) :
    stake (fun v => balanceAt balanceSource v.toNat)
      (store.equivocatorsOf balanceSource participants) = score.toNat := by
  simp only [getEquivocationScoreOf, bind_ok_iff] at computed
  obtain ⟨active, activeOk, summed⟩ := computed
  -- The filter keeps the known equivocators of the committees that are active.
  have members : active.toFinset = store.equivocatorsOf balanceSource participants := by
    ext v
    simp only [List.mem_toFinset, equivocatorsOf, Finset.mem_filter, mem_activeMembers]
    constructor
    · intro member
      have kept := mem_of_filterM_ok activeOk member
      have passes := passes_of_mem_filterM_ok activeOk member
      simp only [List.mem_filter, decide_eq_true_eq] at kept
      refine ⟨⟨Std.TreeSet.mem_toList.mp kept.1, ?_⟩, kept.2⟩
      cases found : balanceSource.validators.data[v.toNat]? with
      | none => simp [validatorAt, getValidator, Except.mapError, found, bind,
          Except.bind] at passes
      | some validator =>
        exact ⟨validator, rfl, by
          simpa [validatorAt, getValidator, Except.mapError, found, bind, Except.bind, pure,
            Except.pure] using passes⟩
    · rintro ⟨⟨inside, validator, found, isActive⟩, equivocating⟩
      refine mem_filterM_ok_of_test activeOk
        (List.mem_filter.mpr ⟨Std.TreeSet.mem_toList.mpr inside, by simpa using equivocating⟩) ?_
      simp [validatorAt, getValidator, Except.mapError, found, isActive, bind, Except.bind, pure,
        Except.pure]
  have distinct : active.Nodup :=
    ((sublist_of_filterM_ok activeOk).trans List.filter_sublist).nodup
      (Std.TreeSet.distinct_toList.imp Std.ReflCmp.ne_of_cmp_ne_eq)
  rw [← members, stake, List.sum_toFinset _ distinct]
  exact (toNat_eq_of_sumGwei summed fun _ _ _ valueOk =>
    toNat_eq_balanceAt_of_effectiveBalance valueOk).symm

/-- The store's equivocation score of a range of slots is the stake of known equivocators.

They are the known equivocators of the committees that the store reads for the range.

These supply the equivocator term of arXiv 2405.00549v4, Definition 5. -/
theorem exists_stake_equivocatorsOf_of_getEquivocationScore {head : Root}
    {stateFork : Fork} {balanceSource : BeaconState preset stateFork}
    {startSlot endSlot : Slot} {score : Gwei}
    (computed :
      store.getEquivocationScore config fork head balanceSource startSlot endSlot = .ok score) :
    ∃ participants,
      store.getCommitteesBetweenSlots config fork head startSlot endSlot = .ok participants ∧
        stake (fun v => balanceAt balanceSource v.toNat)
          (store.equivocatorsOf balanceSource participants) = score.toNat := by
  simp only [getEquivocationScore, bind_ok_iff] at computed
  obtain ⟨participants, participantsOk, scoreOk⟩ := computed
  exact ⟨participants, participantsOk, stake_equivocatorsOf scoreOk⟩

/-- The known equivocators of some committees are among their active members. -/
theorem equivocatorsOf_subset_activeMembers
    {stateFork : Fork} {balanceSource : BeaconState preset stateFork}
    {participants : Std.TreeSet ValidatorIndex} :
    store.equivocatorsOf balanceSource participants ⊆ activeMembers balanceSource participants :=
  Finset.filter_subset _ _

/-- No known equivocator supports a node. -/
theorem disjoint_supportersOf_equivocatorsOf
    {tallyFork : Fork} {state : BeaconState preset tallyFork}
    {stateFork : Fork} {balanceSource : BeaconState preset stateFork}
    {node : ForkChoiceNode} {participants : Std.TreeSet ValidatorIndex} :
    Disjoint (store.supportersOf fork state node)
      (store.equivocatorsOf balanceSource participants) := by
  refine Finset.disjoint_left.mpr fun v supporter equivocator => ?_
  have known : store.equivocatingIndices.contains v = true := by
    simpa using (Finset.mem_filter.mp equivocator).2
  obtain ⟨-, -, -, honest, -⟩ :=
    store.exists_of_voteCountsFor (store.voteCountsFor_of_mem_supportersOf supporter)
  rw [honest] at known
  exact absurd known (by simp)

variable {config : Config} {optimistic : OptimisticStore preset fork}

/-- With aligned effective balances, each stake is a whole number of 100 Gwei.

An increment must be a whole number of 100 Gwei.

This controls the rounded Byzantine share for arXiv 2405.00549v4, Definition 5. -/
private theorem balanceAt_mod_of_aligned
    {stateFork : Fork} {balanceSource : BeaconState preset stateFork}
    (aligned : EffectiveBalancesAligned balanceSource)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0) (index : ℕ) :
    balanceAt balanceSource index % 100 = 0 :=
  Nat.mod_eq_zero_of_dvd (dvd_balanceAt_of_aligned aligned (Nat.dvd_of_mod_eq_zero increment) _)

/-- Lemmas 4 and 3 for a confirmed block, with any set `W` whose stake the store's weight covers. -/
theorem lt_two_mul_honest_supportersOf_of_weighed {J : Set ValidatorIndex}
    [DecidablePred (· ∈ J)] {W : Finset ValidatorIndex} {head root : Root}
    {stateFork : Fork} {balanceSource : BeaconState preset stateFork}
    {currentSlot firstSlot lastSlot startSlot : Slot} {block parentBlock : ForkedBeaconBlock preset}
    {proposerScore maximumSupport discount adversary : Gwei}
    -- Each position of the registry of the source of balances must fit a 64-bit index.
    (indexable : balanceSource.RegistryIndexable)
    -- The current slot of the store is `currentSlot`.
    (slotOk : store.getCurrentSlot config = .ok currentSlot)
    -- The store holds `block` at `root`.
    (blockOk : store.block root = .ok block)
    -- The store holds `parentBlock` at the parent root of `block`.
    (parentOk : store.block block.parentRoot = .ok parentBlock)
    -- The proposer boost from the source of balances is `proposerScore`.
    (boostOk : computeProposerScore config balanceSource = .ok proposerScore)
    -- The slot after the parent is `firstSlot`, with no overflow.
    (firstOk : addChecked parentBlock.slot 1 = .ok firstSlot)
    -- The slot before the current slot is `lastSlot`, with no underflow.
    (lastOk : subChecked currentSlot 1 = .ok lastSlot)
    -- The store weighs the committees of slots `firstSlot` to `lastSlot` at `maximumSupport`.
    (maximumOk :
      store.computeCommitteeWeightBetweenSlots config fork head balanceSource firstSlot lastSlot =
        .ok maximumSupport)
    -- The store's discount of the block for the empty slots before it is `discount`.
    (discountOk :
      store.computeEmptySlotSupportDiscount config fork head balanceSource root = .ok discount)
    -- The store's adversarial weight of the block is `adversary`.
    (adversaryOk : store.getAdversarialWeight config fork head balanceSource root = .ok adversary)
    -- Slots `startSlot` to `lastSlot` must have the block's adversary, as the rule's range has.
    (rangeOk : store.computeAdversarialWeight config fork head balanceSource startSlot lastSlot =
      .ok adversary)
    -- The rule confirms the block, with the votes of the tally of the source, as its handler does.
    (confirmed : store.isOneConfirmed config optimistic head balanceSource
      (store.tallyVotes fork balanceSource) root = .ok true)
    -- `W` must hold each supporter.
    (supportersIn : store.supportersOf fork balanceSource { root } ⊆ W)
    -- `W` must hold each active member of the committees of the range.
    (membersIn : ∀ participants,
      store.getCommitteesBetweenSlots config fork head startSlot lastSlot = .ok participants →
        activeMembers balanceSource participants ⊆ W)
    -- The store's weight of the range must cover the stake of `W`.
    (weighed : ∀ weight,
      store.computeCommitteeWeightBetweenSlots config fork head balanceSource startSlot lastSlot =
        .ok weight →
        stake (fun v => balanceAt balanceSource v.toNat) W ≤ weight.toNat)
    -- Each effective balance of the source must be a whole number of increments.
    (aligned :
      -- The rule's source, a justified checkpoint state, has it when reachable with whole maxima.
      EffectiveBalancesAligned balanceSource)
    -- An increment must be a whole number of 100 Gwei, as 10^9 Gwei in the presets is.
    --
    -- The Phase 0 beacon chain specification sets the increment, §Presets, Gwei values.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    -- No known equivocator is honest.
    (dishonest : ∀ v ∈ store.equivocatingIndices, v ∉ J)
    -- The Byzantine validators, those outside `J`, hold at most β of the stake of `W`.
    (byzantine : ByzantineStakeAtMost (fun v => balanceAt balanceSource v.toNat) W J
      -- Here β is the threshold of the configuration, in percent.
      config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat 100) :
    -- The committee weight since the parent, plus the boost, is the store's `Φ`.
    maximumSupport.toNat + proposerScore.toNat <
      -- Twice the stake is added, a validator weighing its effective balance in the source.
      discount.toNat + 2 * stake (fun v => balanceAt balanceSource v.toNat)
        -- The set holds the block's supporters in `J`, as the tally of the source counts them.
        {v ∈ store.supportersOf fork balanceSource { root } | v ∈ J} := by
  -- The store reads the support, the threshold, the weight and the equivocators.
  obtain ⟨support, threshold, supportOk, thresholdOk, -⟩ :=
    exists_threshold_lt_of_isOneConfirmed confirmed
  obtain ⟨weight, equivocation, weightOk, equivocationOk⟩ := computeAdversarialWeight_eq_ok rangeOk
  obtain ⟨participants, participantsOk, equivocators⟩ :=
    exists_stake_equivocatorsOf_of_getEquivocationScore equivocationOk
  -- Each effective balance is a whole number of increments, so of 100 Gwei.
  have whole : ∀ v ∈ W, balanceAt balanceSource v.toNat % 100 = 0 := fun v _ =>
    balanceAt_mod_of_aligned aligned increment _
  exact lt_two_mul_honest_support_of_isOneConfirmed slotOk blockOk parentOk boostOk firstOk lastOk
    maximumOk discountOk adversaryOk rangeOk weightOk equivocationOk thresholdOk
    -- A supporter of a node counts in a state, and its vote counts for the node.
    -- The supporters' stake is the store's votes for the node, at every fork.
    supportOk confirmed (stake_supportersOf indexable supportOk)
    equivocators supportersIn
    (equivocatorsOf_subset_activeMembers.trans (membersIn participants participantsOk))
    (weighed weight weightOk) whole disjoint_supportersOf_equivocatorsOf
    (fun v member => dishonest v (Finset.mem_filter.mp member).2) byzantine

/-- Lemmas 4 and 3 for a confirmed block, with `W` the active committee members of a range. -/
theorem lt_two_mul_honest_supportersOf_of_isOneConfirmed {J : Set ValidatorIndex}
    [DecidablePred (· ∈ J)] {head root : Root}
    {stateFork : Fork} {balanceSource : BeaconState preset stateFork}
    {currentSlot firstSlot lastSlot startSlot : Slot} {block parentBlock : ForkedBeaconBlock preset}
    {participants : Std.TreeSet ValidatorIndex}
    {proposerScore maximumSupport discount adversary : Gwei}
    -- Each position of the registry of the source of balances must fit a 64-bit index.
    (indexable : balanceSource.RegistryIndexable)
    -- The current slot of the store is `currentSlot`.
    (slotOk : store.getCurrentSlot config = .ok currentSlot)
    -- The store holds `block` at `root`.
    (blockOk : store.block root = .ok block)
    -- The store holds `parentBlock` at the parent root of `block`.
    (parentOk : store.block block.parentRoot = .ok parentBlock)
    -- The proposer boost from the source of balances is `proposerScore`.
    (boostOk : computeProposerScore config balanceSource = .ok proposerScore)
    -- The slot after the parent is `firstSlot`, with no overflow.
    (firstOk : addChecked parentBlock.slot 1 = .ok firstSlot)
    -- The slot before the current slot is `lastSlot`, with no underflow.
    (lastOk : subChecked currentSlot 1 = .ok lastSlot)
    -- The store weighs the committees of slots `firstSlot` to `lastSlot` at `maximumSupport`.
    (maximumOk :
      store.computeCommitteeWeightBetweenSlots config fork head balanceSource firstSlot lastSlot =
        .ok maximumSupport)
    -- The store's discount of the block for the empty slots before it is `discount`.
    (discountOk :
      store.computeEmptySlotSupportDiscount config fork head balanceSource root = .ok discount)
    -- The store's adversarial weight of the block is `adversary`.
    (adversaryOk : store.getAdversarialWeight config fork head balanceSource root = .ok adversary)
    -- Slots `startSlot` to `lastSlot` must have the block's adversary, as the rule's range has.
    (rangeOk : store.computeAdversarialWeight config fork head balanceSource startSlot lastSlot =
      .ok adversary)
    -- The members of the committees of the slots from `startSlot` to `lastSlot` are `participants`.
    (participantsOk : store.getCommitteesBetweenSlots config fork head startSlot lastSlot =
      -- It is in the head's committees, as in its target's when the head descends from the block.
      .ok participants)
    -- The rule confirms the block, with the votes of the tally of the source, as its handler does.
    (confirmed : store.isOneConfirmed config optimistic head balanceSource
      (store.tallyVotes fork balanceSource) root = .ok true)
    -- Each supporter must be a member of the committees of the range.
    (supportersIn : ∀ v ∈ store.supportersOf fork balanceSource { root }, v ∈ participants)
    -- Each effective balance of the source must be a whole number of increments.
    (aligned : EffectiveBalancesAligned balanceSource)
    -- An increment must be a whole number of 100 Gwei, as 10^9 Gwei in the presets is.
    --
    -- The Phase 0 beacon chain specification sets the increment, §Presets, Gwei values.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    -- No known equivocator is honest.
    (dishonest : ∀ v ∈ store.equivocatingIndices, v ∉ J)
    -- The Byzantine validators, outside `J`, hold at most β of the stake of `W`, Assumption 2.
    (byzantine : ByzantineStakeAtMost (fun v => balanceAt balanceSource v.toNat)
      -- `W` holds the committee members active in the source, the usual `W` of Section 2.1.
      (activeMembers balanceSource participants) J
      -- Here β is the threshold of the configuration, in percent.
      config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat 100) :
    -- The committee weight since the parent, plus the boost, is the store's `Φ`.
    maximumSupport.toNat + proposerScore.toNat <
      -- Twice the stake is added, a validator weighing its effective balance in the source.
      discount.toNat + 2 * stake (fun v => balanceAt balanceSource v.toNat)
        -- This covers each supporter of the block's pending node in the tally of the source.
        {v ∈ store.supportersOf fork balanceSource { root } | v ∈ J} := by
  refine lt_two_mul_honest_supportersOf_of_weighed indexable slotOk blockOk parentOk boostOk firstOk
    lastOk maximumOk discountOk adversaryOk rangeOk confirmed
    (fun v member => Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
      (Std.TreeSet.mem_toList.mpr (supportersIn v member)),
        isActiveAt_of_mem_supportersOf indexable member⟩)
    (fun found foundOk => ?_)
    (fun weight weightOk => stake_le_computeCommitteeWeightBetweenSlots participantsOk weightOk
      fun v member => mem_activeMembers.mp member) aligned increment dishonest byzantine
  rw [participantsOk, Except.ok.injEq] at foundOk
  exact foundOk ▸ Finset.Subset.refl _

/-- Lemmas 4 and 3 for a confirmed block whose range of the adversary holds a whole epoch. -/
theorem lt_two_mul_honest_supportersOf_of_covered {J : Set ValidatorIndex}
    [DecidablePred (· ∈ J)] {head root : Root}
    {stateFork : Fork} {balanceSource : BeaconState preset stateFork}
    {currentSlot firstSlot lastSlot startSlot : Slot} {block parentBlock : ForkedBeaconBlock preset}
    {proposerScore maximumSupport discount adversary : Gwei}
    -- Each position of the registry of the source of balances must fit a 64-bit index.
    (indexable : balanceSource.RegistryIndexable)
    -- The current slot of the store is `currentSlot`.
    (slotOk : store.getCurrentSlot config = .ok currentSlot)
    -- The store holds `block` at `root`.
    (blockOk : store.block root = .ok block)
    -- The store holds `parentBlock` at the parent root of `block`.
    (parentOk : store.block block.parentRoot = .ok parentBlock)
    -- The proposer boost from the source of balances is `proposerScore`.
    (boostOk : computeProposerScore config balanceSource = .ok proposerScore)
    -- The slot after the parent is `firstSlot`, with no overflow.
    (firstOk : addChecked parentBlock.slot 1 = .ok firstSlot)
    -- The slot before the current slot is `lastSlot`, with no underflow.
    (lastOk : subChecked currentSlot 1 = .ok lastSlot)
    -- The store weighs the committees of slots `firstSlot` to `lastSlot` at `maximumSupport`.
    (maximumOk :
      store.computeCommitteeWeightBetweenSlots config fork head balanceSource firstSlot lastSlot =
        .ok maximumSupport)
    -- The store's discount of the block for the empty slots before it is `discount`.
    (discountOk :
      store.computeEmptySlotSupportDiscount config fork head balanceSource root = .ok discount)
    -- The store's adversarial weight of the block is `adversary`.
    (adversaryOk : store.getAdversarialWeight config fork head balanceSource root = .ok adversary)
    -- Slots `startSlot` to `lastSlot` must have the block's adversary, as the rule's range has.
    (rangeOk : store.computeAdversarialWeight config fork head balanceSource startSlot lastSlot =
      .ok adversary)
    -- The range holds a whole epoch, so the store weighs it by the source's total active balance.
    (covered : isFullValidatorSetCovered preset startSlot lastSlot = .ok true)
    -- The rule confirms the block, with the votes of the tally of the source, as its handler does.
    (confirmed : store.isOneConfirmed config optimistic head balanceSource
      (store.tallyVotes fork balanceSource) root = .ok true)
    -- Each effective balance of the source must be a whole number of increments.
    (aligned : EffectiveBalancesAligned balanceSource)
    -- An increment must be a whole number of 100 Gwei, as 10^9 Gwei in the presets is.
    --
    -- The Phase 0 beacon chain specification sets the increment, §Presets, Gwei values.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    -- No known equivocator is honest.
    (dishonest : ∀ v ∈ store.equivocatingIndices, v ∉ J)
    -- Byzantine validators hold at most β of `W`'s stake; the tally counts departed members too.
    (byzantine : ByzantineStakeAtMost (fun v => balanceAt balanceSource v.toNat)
      -- `W` is the source's active set; with static validators, it is Assumption 2's set.
      (getActiveValidatorIndices balanceSource (getCurrentEpoch balanceSource)).toFinset
      -- `J` is the honest set; with departed members outside it, this bound implies Assumption 2.
      J
      -- Here β is the threshold of the configuration, in percent.
      config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat 100) :
    -- The committee weight since the parent, plus the boost, is the store's `Φ`.
    maximumSupport.toNat + proposerScore.toNat <
      -- Twice the stake is added, a validator weighing its effective balance in the source.
      discount.toNat + 2 * stake (fun v => balanceAt balanceSource v.toNat)
        -- The set holds the block's supporters in `J`, as the tally of the source counts them.
        {v ∈ store.supportersOf fork balanceSource { root } | v ∈ J} :=
  lt_two_mul_honest_supportersOf_of_weighed indexable slotOk blockOk parentOk boostOk firstOk lastOk
    maximumOk discountOk adversaryOk rangeOk confirmed
    (fun _ member => List.mem_toFinset.mpr (mem_getActiveValidatorIndices_of_isActiveAt
      (isActiveAt_of_mem_supportersOf indexable member)))
    (fun _ _ _ member => List.mem_toFinset.mpr (mem_getActiveValidatorIndices_of_isActiveAt
      (Finset.mem_filter.mp member).2))
    (fun _ weightOk => stake_le_computeCommitteeWeightBetweenSlots_of_covered covered weightOk)
    aligned increment dishonest byzantine

variable (store) in
/-- The voters for the parent of a block among the members of some committees.

A voter is a member whose vote the store's discount of the block counts.

This set differs from the supporters of the parent that Lemmas 4 and 3 count.

These voters supply the discount of arXiv 2405.00549v4, Definition 5. -/
def parentVotersOf (fork : Fork) {stateFork : Fork} (balanceSource : BeaconState preset stateFork)
    (participants : Std.TreeSet ValidatorIndex) (block parentBlock : ForkedBeaconBlock preset) :
    Finset ValidatorIndex :=
  (activeMembers balanceSource participants).filter fun v =>
    -- The source of balances holds it, not slashed and active in its epoch.
    --
    -- The store does not know it to equivocate.
    balanceSource.validators.data[v.toNat]?.any (!·.slashed) ∧ v ∉ store.equivocatingIndices ∧
      -- Its latest message supports a node of the parent itself, not a descendant of one.
      --
      -- That node is the parent's pending node, or the node of the parent that the block builds on.
      --
      -- Before Gloas the two are the same node.
      --
      -- The supporters of a node also hold the validators that vote for its descendants.
      store.latestMessages[v]?.any fun message =>
        (store.getSupportedNode fork message).toOption.any
          (· ∈ [{ root := block.parentRoot },
            ⟨block.parentRoot, parentPayloadStatus fork block parentBlock⟩])

/-- Membership in the voters for a parent of arXiv 2405.00549v4, Definition 5. -/
theorem mem_parentVotersOf {stateFork : Fork} {balanceSource : BeaconState preset stateFork}
    {participants : Std.TreeSet ValidatorIndex} {block parentBlock : ForkedBeaconBlock preset}
    {v : ValidatorIndex} :
    -- A validator is such a voter exactly when the four conditions below hold.
    v ∈ store.parentVotersOf fork balanceSource participants block parentBlock ↔
      -- The validator is a member of the committees.
      v ∈ participants ∧
      -- The source holds it, not slashed and active in the epoch of that source.
      (∃ validator, balanceSource.validators.data[v.toNat]? = some validator ∧
        validator.slashed = false ∧
        isActiveValidator validator (getCurrentEpoch balanceSource) = true) ∧
      -- The store does not know it to equivocate.
      v ∉ store.equivocatingIndices ∧
      -- Its latest message supports the parent's pending node, or the node the block builds on.
      ∃ message supported, store.latestMessages[v]? = some message ∧
        store.getSupportedNode fork message = .ok supported ∧
        (supported = ⟨block.parentRoot, .pending⟩ ∨
          supported = ⟨block.parentRoot, parentPayloadStatus fork block parentBlock⟩) := by
  rw [parentVotersOf, Finset.mem_filter, mem_activeMembers]
  have supports : (store.latestMessages[v]?.any fun message =>
      (store.getSupportedNode fork message).toOption.any
        (· ∈ [⟨block.parentRoot, .pending⟩,
          ⟨block.parentRoot, parentPayloadStatus fork block parentBlock⟩])) = true ↔
      ∃ message supported, store.latestMessages[v]? = some message ∧
        store.getSupportedNode fork message = .ok supported ∧
        (supported = ⟨block.parentRoot, .pending⟩ ∨
          supported = ⟨block.parentRoot, parentPayloadStatus fork block parentBlock⟩) := by
    cases latest : store.latestMessages[v]? with
    | none => simp
    | some message =>
      cases supportedOk : store.getSupportedNode fork message <;>
        simp [supportedOk, Except.toOption]
  rw [supports]
  constructor
  · rintro ⟨⟨inside, validator, found, isActive⟩, unslashed, notKnown, supporting⟩
    exact ⟨inside, ⟨validator, found, by simpa [found] using unslashed, isActive⟩, notKnown,
      supporting⟩
  · rintro ⟨inside, ⟨validator, found, unslashed, isActive⟩, notKnown, supporting⟩
    exact ⟨⟨inside, validator, found, isActive⟩, by simp [found, unslashed], notKnown, supporting⟩

/-- The store's discount of a block is the stake of the voters for its parent, less an adversary. -/
theorem exists_stake_parentVotersOf_of_computeEmptySlotSupportDiscount {head root : Root}
    {stateFork : Fork} {balanceSource : BeaconState preset stateFork} {firstSlot : Slot}
    {block parentBlock : ForkedBeaconBlock preset} {discount : Gwei}
    -- The store holds `block` at `root`.
    (blockOk : store.block root = .ok block)
    -- The store holds `parentBlock` at the parent root of `block`.
    (parentOk : store.block block.parentRoot = .ok parentBlock)
    -- The slot after the parent is `firstSlot`, with no overflow.
    (firstOk : addChecked parentBlock.slot 1 = .ok firstSlot)
    -- The store's discount of the block for the empty slots before it is `discount`.
    (discountOk :
      store.computeEmptySlotSupportDiscount config fork head balanceSource root = .ok discount) :
    -- With the two slots in any order, a last slot, committee members and an adversary exist.
    ∃ lastSlot participants adversary,
      -- The slot before the block is `lastSlot`, with no underflow.
      subChecked block.slot 1 = .ok lastSlot ∧
      -- The committee members of the slots between the blocks are `participants`, empty if none.
      store.getCommitteesBetweenSlots config fork head firstSlot lastSlot = .ok participants ∧
      -- The adversary is the store's adversarial weight of those slots.
      store.computeAdversarialWeight config fork head balanceSource firstSlot lastSlot =
        .ok adversary ∧
      -- The discount is the stake below less the adversary, or zero when the adversary is larger.
      discount.toNat =
        -- A validator weighs its effective balance in the source of balances.
        stake (fun v => balanceAt balanceSource v.toNat)
          -- The voters for the parent come from those members.
          (store.parentVotersOf fork balanceSource participants block parentBlock) -
            adversary.toNat ∧
      -- If the parent is earlier, both counted nodes are ancestors of the block's pending node.
      (parentBlock.slot < block.slot →
        ∀ node ∈ [{ root := block.parentRoot },
          ⟨block.parentRoot, parentPayloadStatus fork block parentBlock⟩],
          store.isAncestor fork { root } node = .ok true) := by
  have ancestry : parentBlock.slot < block.slot →
      ∀ node ∈ [⟨block.parentRoot, .pending⟩,
        ⟨block.parentRoot, parentPayloadStatus fork block parentBlock⟩],
        store.isAncestor fork ⟨root, .pending⟩ node = .ok true := by
    intro lower node member
    rcases List.mem_pair.mp member with rfl | rfl
    · exact isAncestor_pending_parent_of_slot_lt (block_ok_iff.mp blockOk)
        (block_ok_iff.mp parentOk) lower
    · exact isAncestor_of_getAncestor (getAncestor_parent_of_slot_lt
        (block_ok_iff.mp blockOk) (block_ok_iff.mp parentOk) lower)
  obtain ⟨same, zero⟩ | ⟨parentNodes, lastEmpty, parentSupport, adversary, gloasNodes,
    beforeNodes, lastEmptyOk, supportOk, adversaryOk, final⟩ :=
      computeEmptySlotSupportDiscount_steps blockOk parentOk firstOk discountOk
  · -- The block is at the slot after its parent: the range ends before it starts.
    subst zero
    rw [addChecked_ok_iff, UInt64.toNat_one] at firstOk
    have lastOk : subChecked block.slot 1 = .ok parentBlock.slot := by
      rw [subChecked_ok_iff, UInt64.toNat_one, ← same]
      omega
    have empty : parentBlock.slot < firstSlot := by
      rw [UInt64.lt_iff_toNat_lt]
      omega
    -- Committees without a member have no voter.
    have noVoter : store.parentVotersOf fork balanceSource ∅ block parentBlock = ∅ :=
      Finset.eq_empty_of_forall_notMem fun v member =>
        absurd (mem_parentVotersOf.mp member).1 Std.TreeSet.not_mem_emptyc
    exact ⟨parentBlock.slot, ∅, 0, lastOk, getCommitteesBetweenSlots_of_gt empty,
      computeAdversarialWeight_of_gt empty, (by rw [noVoter, stake_empty]; rfl), ancestry⟩
  subst final
  -- The votes that the store counts are the stake of the voters for its list of nodes.
  obtain ⟨participants, voters, participantsOk, members, staked⟩ :=
    exists_stake_of_getNodeSupportBetweenSlots supportOk
  refine ⟨lastEmpty, participants, adversary, lastEmptyOk, participantsOk, adversaryOk, ?_,
    ancestry⟩
  rw [toNat_saturatingSub, ← staked]
  congr 2
  ext v
  rw [members, mem_parentVotersOf]
  refine and_congr_right fun inside => ?_
  -- A member shows that the parent is at an earlier slot than the block.
  have lower := lt_of_mem_getCommitteesBetweenSlots firstOk lastEmptyOk participantsOk inside
  -- The store's list holds the same nodes as the two nodes of the parent.
  by_cases gloas : .glamsterdam ≤ fork
  · obtain ⟨parentNode, walk, listed⟩ := gloasNodes gloas
    rw [getAncestor_parent_of_slot_lt (block_ok_iff.mp blockOk) (block_ok_iff.mp parentOk)
      lower, Except.ok.injEq] at walk
    subst walk listed
    simp only [List.mem_pair]
  · rw [beforeNodes gloas]
    simp only [List.mem_singleton,
      parentPayloadStatus_of_lt (block := block) (parent := parentBlock)
        (Nat.lt_of_not_le gloas), or_self]

/-- The store's discount of a block is at most the honest stake of the voters for its parent. -/
theorem le_honest_parentVotersOf_of_computeEmptySlotSupportDiscount {J : Set ValidatorIndex}
    [DecidablePred (· ∈ J)] {head root : Root}
    {stateFork : Fork} {balanceSource : BeaconState preset stateFork}
    {firstSlot lastSlot : Slot} {block parentBlock : ForkedBeaconBlock preset}
    {participants : Std.TreeSet ValidatorIndex} {discount : Gwei}
    -- The store holds `block` at `root`.
    (blockOk : store.block root = .ok block)
    -- The store holds `parentBlock` at the parent root of `block`.
    (parentOk : store.block block.parentRoot = .ok parentBlock)
    -- The slot after the parent is `firstSlot`, with no overflow.
    (firstOk : addChecked parentBlock.slot 1 = .ok firstSlot)
    -- The slot before the block is `lastSlot`, with no underflow.
    (lastOk : subChecked block.slot 1 = .ok lastSlot)
    -- The voters come from the committees of the slots between the parent and the block.
    (participantsOk : store.getCommitteesBetweenSlots config fork head firstSlot lastSlot =
      .ok participants)
    -- The store's discount of the block for the empty slots before it is `discount`.
    (discountOk :
      store.computeEmptySlotSupportDiscount config fork head balanceSource root = .ok discount)
    -- Each effective balance of the source must be a whole number of increments.
    (aligned : EffectiveBalancesAligned balanceSource)
    -- An increment must be a whole number of 100 Gwei, as 10^9 Gwei in the presets is.
    --
    -- The Phase 0 beacon chain specification sets the increment, §Presets, Gwei values.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    -- No known equivocator is honest.
    (dishonest : ∀ v ∈ store.equivocatingIndices, v ∉ J)
    -- The Byzantine validators, outside `J`, hold at most β of the stake of the active members.
    (byzantine :
      -- The adversary's own range may differ, and Lemmas 4 and 3 need this bound for it too.
      ByzantineStakeAtMost (fun v => balanceAt balanceSource v.toNat)
        -- Those are the active members of the committees above.
        (activeMembers balanceSource participants) J
        -- Here β is the threshold of the configuration, in percent.
        config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat 100) :
    -- A validator weighs its effective balance in the source of balances, and is active there.
    discount.toNat ≤ stake (fun v => balanceAt balanceSource v.toNat)
      -- These are the voters in `J` by the store's votes; an honest one may have voted later.
      {v ∈ store.parentVotersOf fork balanceSource participants block parentBlock | v ∈ J} := by
  obtain ⟨last, found, adversary, lastFound, foundOk, adversaryOk, equation, -⟩ :=
    exists_stake_parentVotersOf_of_computeEmptySlotSupportDiscount blockOk parentOk firstOk
      -- The discount is at most the stake below, the honest bound of Definition 5 under Assumption
      -- 2.
      discountOk
  rw [lastOk, Except.ok.injEq] at lastFound
  subst lastFound
  rw [participantsOk, Except.ok.injEq] at foundOk
  subst foundOk
  -- The store reads the weight and the known equivocators of the committees.
  obtain ⟨weight, equivocation, weightOk, equivocationOk⟩ :=
    computeAdversarialWeight_eq_ok adversaryOk
  obtain ⟨counted, countedOk, equivocators⟩ :=
    exists_stake_equivocatorsOf_of_getEquivocationScore equivocationOk
  rw [participantsOk, Except.ok.injEq] at countedOk
  subst countedOk
  -- The adversary and the equivocators cover the Byzantine share of the active members.
  have cover := threshold_mul_stake_le_of_computeAdversarialWeight weightOk equivocationOk
    adversaryOk
    (stake_le_computeCommitteeWeightBetweenSlots participantsOk weightOk
      fun v member => mem_activeMembers.mp member)
    fun v _ => balanceAt_mod_of_aligned aligned increment _
  rw [← equivocators] at cover
  -- No voter is a known equivocator, so the Byzantine voters fit under the adversary.
  rw [equation]
  exact sub_le_honest_support byzantine (Finset.filter_subset _ _)
    equivocatorsOf_subset_activeMembers
    (Finset.disjoint_left.mpr fun v voter equivocator =>
      (mem_parentVotersOf.mp voter).2.2.1 (Finset.mem_filter.mp equivocator).2)
    (fun v member => dishonest v (Finset.mem_filter.mp member).2) cover

end Store

end EthLib.Consensus
