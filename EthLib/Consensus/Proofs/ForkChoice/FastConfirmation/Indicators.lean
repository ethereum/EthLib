module

public import EthLib.Base.Proofs.FilterM
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Basic
public import EthLib.Consensus.Proofs.Models.ForkChoice.HonestSupport
public import EthLib.Consensus.Proofs.Transition.FfgStake
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Proofs: the indicators that the fast confirmation rule computes

The rule confirms a block when its support from the store exceeds its safety threshold.

That check is Definition 4 of the fast confirmation paper, [arXiv 2405.00549v4][fcr].

The file also states the two FFG tests of the rule on the target of the current epoch.

[fcr]: https://arxiv.org/abs/2405.00549v4
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models Models.ForkChoice

variable {preset : Preset} {fork : Fork}

/-- The effective balance that the store reads for a validator is its weight as a stake.

This is the effective-balance assignment of arXiv 2405.00549v4, Section 2.1. -/
theorem toNat_eq_balanceAt_of_effectiveBalance {state : BeaconState preset fork}
    {index : ValidatorIndex} {value : Gwei}
    (valueOk : (do return (← validatorAt state index).effectiveBalance :
      Except ForkChoiceError Gwei) = .ok value) :
    value.toNat = balanceAt state index.toNat := by
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at valueOk
  obtain ⟨validator, found, rfl⟩ := valueOk
  simp [balanceAt, validatorAt_ok_iff.mp found]

namespace Store

variable {config : Config} {store : Store preset fork} {optimistic : OptimisticStore preset fork}

/-- The store's adversary for a range of slots, step by step. -/
theorem computeAdversarialWeight_steps {head : Root} {balanceSource : BeaconState preset fork}
    {startSlot endSlot : Slot} {adversary : Gwei}
    -- The store computes `adversary` for the slots from `startSlot` to `endSlot`.
    (result : store.computeAdversarialWeight config head balanceSource startSlot endSlot =
      .ok adversary) :
    -- There are a committee weight, a share of it and a weight of equivocators.
    ∃ weight share equivocation,
      -- The store weighs the committees of the range at `weight`.
      store.computeCommitteeWeightBetweenSlots head balanceSource startSlot endSlot =
        .ok weight ∧
      -- The share is `weight / 100`, rounded down, times the threshold, within 64 bits.
      mulChecked (weight / 100) config.CONFIRMATION_BYZANTINE_THRESHOLD = .ok share ∧
      -- The known equivocators among the members of those committees weigh `equivocation`.
      store.getEquivocationScore head balanceSource startSlot endSlot = .ok equivocation ∧
      -- The adversary is the share less the equivocators, or 0 when they weigh more.
      adversary = saturatingSub share equivocation := by
  simp only [computeAdversarialWeight, bind_ok_iff, mapError_ok_iff] at result
  obtain ⟨⟨weight, members⟩, pairOk, share, shareOk, rest⟩ := result
  -- The members come from the weight, or are read again when the weight did not need them.
  obtain ⟨participants, found, rest⟩ :
      ∃ participants, store.getCommitteesBetweenSlots head startSlot endSlot = .ok participants ∧
        ∃ equivocation,
          store.getEquivocationScoreOf balanceSource participants = .ok equivocation ∧
            adversary = saturatingSub share equivocation := by
    cases members with
    | none =>
      simp only [bind_ok_iff] at rest
      obtain ⟨participants, found, equivocation, equivocationOk, final⟩ := rest
      simp only [pure, Except.pure, Except.ok.injEq] at final
      exact ⟨participants, found, equivocation, equivocationOk, final.symm⟩
    | some members =>
      simp only [pure, Except.pure, bind, Except.bind] at rest
      split at rest
      · cases rest
      · rename_i equivocation equivocationOk
        simp only [Except.ok.injEq] at rest
        exact ⟨members, getCommitteesBetweenSlots_of_computeCommitteeWeightAndMembers pairOk,
          equivocation, equivocationOk, rest.symm⟩
  obtain ⟨equivocation, equivocationOk, final⟩ := rest
  refine ⟨weight, share, equivocation, ?_, shareOk, ?_, final⟩
  · simp [computeCommitteeWeightBetweenSlots, pairOk, bind, Except.bind, pure, Except.pure]
  · simp [getEquivocationScore, found, equivocationOk, bind, Except.bind]

/-- The store's adversary for a range of slots: its share of the weight, less the equivocators. -/
theorem computeAdversarialWeight_share {head : Root} {balanceSource : BeaconState preset fork}
    {startSlot endSlot : Slot} {weight equivocation adversary : Gwei}
    -- The store weighs the committees of the slots from `startSlot` to `endSlot` at `weight`.
    (weightOk : store.computeCommitteeWeightBetweenSlots head balanceSource startSlot endSlot =
      .ok weight)
    -- The known equivocators among the members of those committees weigh `equivocation`.
    (equivocationOk :
      store.getEquivocationScore head balanceSource startSlot endSlot = .ok equivocation)
    -- The store computes `adversary` for the range.
    (result : store.computeAdversarialWeight config head balanceSource startSlot endSlot =
      .ok adversary) :
    -- The share is `weight / 100`, rounded down, times the threshold in percent.
    weight.toNat / 100 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤
      -- It is at most the adversary plus the weight of the equivocators.
      adversary.toNat + equivocation.toNat := by
  obtain ⟨e, share, q, eOk, shareOk, qOk, rfl⟩ := computeAdversarialWeight_steps result
  rw [weightOk, Except.ok.injEq] at eOk
  subst eOk
  rw [equivocationOk, Except.ok.injEq] at qOk
  subst qOk
  rw [mulChecked_ok_iff] at shareOk
  rw [toNat_saturatingSub, shareOk.2, UInt64.toNat_div]
  have hundred : UInt64.toNat 100 = 100 := rfl
  rw [hundred]
  omega

/-- The adversary of a block in a later epoch than its parent counts from the start of its epoch. -/
theorem getAdversarialWeight_of_lt {head root : Root} {balanceSource : BeaconState preset fork}
    {currentSlot startSlot lastSlot : Slot} {block : BeaconBlock preset fork}
    {epoch parentEpoch : Epoch}
    -- The current slot of the store is `currentSlot`.
    (slotOk : store.getCurrentSlot config = .ok currentSlot)
    -- The store holds the block of `root`.
    (blockOk : store.block root = .ok block)
    -- The block is of epoch `epoch`.
    (epochOk : store.getBlockEpoch root = .ok epoch)
    -- Its parent is of epoch `parentEpoch`.
    (parentEpochOk : store.getBlockEpoch block.parentRoot = .ok parentEpoch)
    -- The parent is of an earlier epoch than the block.
    (later : parentEpoch < epoch)
    -- The epoch of the block starts at slot `startSlot`.
    (startOk : computeStartSlotAtEpoch preset epoch = .ok startSlot)
    -- The range ends at `lastSlot`, the last slot before the current one.
    (lastOk : subChecked currentSlot 1 = .ok lastSlot) :
    -- The adversary of the block is that of the slots from `startSlot` to `lastSlot`.
    store.getAdversarialWeight config head balanceSource root =
      store.computeAdversarialWeight config head balanceSource startSlot lastSlot := by
  simp [getAdversarialWeight, slotOk, blockOk, epochOk, parentEpochOk, later, startOk, lastOk,
    bind, Except.bind, Except.mapError]

/-- The adversary of a block in the epoch of its parent counts from the slot of the block. -/
theorem getAdversarialWeight_of_not_lt {head root : Root} {balanceSource : BeaconState preset fork}
    {currentSlot lastSlot : Slot} {block : BeaconBlock preset fork} {epoch parentEpoch : Epoch}
    -- The current slot of the store is `currentSlot`.
    (slotOk : store.getCurrentSlot config = .ok currentSlot)
    -- The store holds the block of `root`.
    (blockOk : store.block root = .ok block)
    -- The block is of epoch `epoch`.
    (epochOk : store.getBlockEpoch root = .ok epoch)
    -- Its parent is of epoch `parentEpoch`.
    (parentEpochOk : store.getBlockEpoch block.parentRoot = .ok parentEpoch)
    -- The parent is of no earlier epoch than the block.
    (notLater : ¬parentEpoch < epoch)
    -- The range ends at `lastSlot`, the last slot before the current one.
    (lastOk : subChecked currentSlot 1 = .ok lastSlot) :
    -- The adversary of the block is that of the slots from the slot of the block to `lastSlot`.
    store.getAdversarialWeight config head balanceSource root =
      store.computeAdversarialWeight config head balanceSource block.slot lastSlot := by
  simp [getAdversarialWeight, slotOk, blockOk, epochOk, parentEpochOk, notLater, lastOk,
    bind, Except.bind, pure, Except.pure, Except.mapError]

/-- The store's safety threshold from its terms, each from its own step. -/
theorem computeSafetyThreshold_of_steps {head root : Root}
    {balanceSource : BeaconState preset fork} {currentSlot firstSlot lastSlot : Slot}
    {block parentBlock : BeaconBlock preset fork}
    {proposerScore maximumSupport discount adversary : Gwei}
    -- The current slot of the store is `currentSlot`.
    (slotOk : store.getCurrentSlot config = .ok currentSlot)
    -- The store holds the block of `root`.
    (blockOk : store.block root = .ok block)
    -- It holds the parent of the block too.
    (parentOk : store.block block.parentRoot = .ok parentBlock)
    -- The boost from the source of balances is `proposerScore`.
    (boostOk : computeProposerScore config balanceSource = .ok proposerScore)
    -- The range since the parent starts at `firstSlot`, the slot after the parent.
    (firstOk : addChecked parentBlock.slot 1 = .ok firstSlot)
    -- It ends at `lastSlot`, the last slot before the current one.
    (lastOk : subChecked currentSlot 1 = .ok lastSlot)
    -- The committees of that range weigh `maximumSupport`.
    (weightOk : store.computeCommitteeWeightBetweenSlots head balanceSource firstSlot lastSlot =
      .ok maximumSupport)
    -- The discount of the block for its empty slots is `discount`.
    (discountOk :
      store.computeEmptySlotSupportDiscount config head balanceSource root = .ok discount)
    -- The adversary of the block is `adversary`.
    (adversaryOk : store.getAdversarialWeight config head balanceSource root = .ok adversary) :
    -- The store computes the safety threshold of the block as follows.
    store.computeSafetyThreshold config head root balanceSource =
      -- A discount above the committee weight since the parent is an error of the store.
      if discount > maximumSupport then .error (.supportDiscountAboveMaximum root) else do
        -- Otherwise `Φ` is the weight plus the boost, an addition that can leave 64 bits.
        let withBoost ← (addChecked maximumSupport proposerScore).mapError .arith
        -- The adversary is doubled, which can also fail by leaving 64 bits.
        let doubled ← (mulChecked 2 adversary).mapError .arith
        -- The threshold adds `Φ` and twice the adversary, which can fail in the same way.
        let bound ← (addChecked withBoost doubled).mapError .arith
        -- It takes the discount off `Φ` in that sum, then halves it, rounding down.
        return (bound - discount) / 2 := by
  simp only [computeSafetyThreshold, slotOk, blockOk, parentOk, boostOk, firstOk, lastOk,
    weightOk, discountOk, adversaryOk, Except.mapError, bind, Except.bind]
  split <;> rfl

/-- A safety threshold that the store computes has a discount at most the weight since the parent.
-/
theorem discount_le_of_computeSafetyThreshold {head root : Root}
    {balanceSource : BeaconState preset fork} {currentSlot firstSlot lastSlot : Slot}
    {block parentBlock : BeaconBlock preset fork}
    {proposerScore maximumSupport discount adversary threshold : Gwei}
    -- The current slot of the store is `currentSlot`.
    (slotOk : store.getCurrentSlot config = .ok currentSlot)
    -- The store holds the block of `root`.
    (blockOk : store.block root = .ok block)
    -- It holds the parent of the block too.
    (parentOk : store.block block.parentRoot = .ok parentBlock)
    -- The boost from the source of balances is `proposerScore`.
    (boostOk : computeProposerScore config balanceSource = .ok proposerScore)
    -- The range since the parent starts at `firstSlot`, the slot after the parent.
    (firstOk : addChecked parentBlock.slot 1 = .ok firstSlot)
    -- It ends at `lastSlot`, the last slot before the current one.
    (lastOk : subChecked currentSlot 1 = .ok lastSlot)
    -- The committees of that range weigh `maximumSupport`.
    (weightOk : store.computeCommitteeWeightBetweenSlots head balanceSource firstSlot lastSlot =
      .ok maximumSupport)
    -- The discount of the block for its empty slots is `discount`.
    (discountOk :
      store.computeEmptySlotSupportDiscount config head balanceSource root = .ok discount)
    -- The adversary of the block is `adversary`.
    (adversaryOk : store.getAdversarialWeight config head balanceSource root = .ok adversary)
    -- The store computes the safety threshold `threshold` of the block.
    (result : store.computeSafetyThreshold config head root balanceSource = .ok threshold) :
    -- The discount is at most the weight of the committees since the parent.
    discount ≤ maximumSupport := by
  rw [computeSafetyThreshold_of_steps slotOk blockOk parentOk boostOk firstOk lastOk weightOk
    discountOk adversaryOk] at result
  split at result
  · cases result
  · rename_i notAbove
    exact UInt64.not_lt.mp notAbove

/-- The store's safety threshold, doubled, covers its terms, up to the discount and one Gwei. -/
theorem computeSafetyThreshold_bound {head root : Root} {balanceSource : BeaconState preset fork}
    {currentSlot firstSlot lastSlot : Slot} {block parentBlock : BeaconBlock preset fork}
    {proposerScore maximumSupport discount adversary threshold : Gwei}
    -- The current slot of the store is `currentSlot`.
    (slotOk : store.getCurrentSlot config = .ok currentSlot)
    -- The store holds the block of `root`.
    (blockOk : store.block root = .ok block)
    -- It holds the parent of the block too.
    (parentOk : store.block block.parentRoot = .ok parentBlock)
    -- The boost from the source of balances is `proposerScore`.
    (boostOk : computeProposerScore config balanceSource = .ok proposerScore)
    -- The range since the parent starts at `firstSlot`, the slot after the parent.
    (firstOk : addChecked parentBlock.slot 1 = .ok firstSlot)
    -- It ends at `lastSlot`, the last slot before the current one.
    (lastOk : subChecked currentSlot 1 = .ok lastSlot)
    -- The committees of that range weigh `maximumSupport`.
    (weightOk : store.computeCommitteeWeightBetweenSlots head balanceSource firstSlot lastSlot =
      .ok maximumSupport)
    -- The discount of the block for its empty slots is `discount`.
    (discountOk :
      store.computeEmptySlotSupportDiscount config head balanceSource root = .ok discount)
    -- The adversary of the block is `adversary`.
    (adversaryOk : store.getAdversarialWeight config head balanceSource root = .ok adversary)
    -- The store computes the safety threshold `threshold` of the block.
    (result : store.computeSafetyThreshold config head root balanceSource = .ok threshold) :
    -- The weight since the parent, the boost and twice the adversary are at most the bound below.
    maximumSupport.toNat + proposerScore.toNat + 2 * adversary.toNat ≤
      -- The bound adds twice the threshold, the discount, and one Gwei lost to rounding down.
      2 * threshold.toNat + discount.toNat + 1 := by
  rw [computeSafetyThreshold_of_steps slotOk blockOk parentOk boostOk firstOk lastOk weightOk
    discountOk adversaryOk] at result
  split at result
  · cases result
  rename_i notAbove
  simp only [bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at result
  obtain ⟨withBoost, withBoostOk, doubled, doubledOk, bound, boundOk, rfl⟩ := result
  rw [addChecked_ok_iff] at withBoostOk boundOk
  rw [mulChecked_ok_iff] at doubledOk
  have two : UInt64.toNat 2 = 2 := rfl
  rw [two] at doubledOk
  rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at notAbove
  have le : discount ≤ bound := by
    rw [UInt64.le_iff_toNat_le]
    omega
  rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ le, two]
  omega

/-- The store's safety threshold, doubled, with the discount, is at most its terms. -/
theorem computeSafetyThreshold_lower_bound {head root : Root}
    {balanceSource : BeaconState preset fork} {currentSlot firstSlot lastSlot : Slot}
    {block parentBlock : BeaconBlock preset fork}
    {proposerScore maximumSupport discount adversary threshold : Gwei}
    -- The current slot of the store is `currentSlot`.
    (slotOk : store.getCurrentSlot config = .ok currentSlot)
    -- The store holds the block of `root`.
    (blockOk : store.block root = .ok block)
    -- It holds the parent of the block too.
    (parentOk : store.block block.parentRoot = .ok parentBlock)
    -- The boost from the source of balances is `proposerScore`.
    (boostOk : computeProposerScore config balanceSource = .ok proposerScore)
    -- The range since the parent starts at `firstSlot`, the slot after the parent.
    (firstOk : addChecked parentBlock.slot 1 = .ok firstSlot)
    -- It ends at `lastSlot`, the last slot before the current one.
    (lastOk : subChecked currentSlot 1 = .ok lastSlot)
    -- The committees of that range weigh `maximumSupport`.
    (weightOk : store.computeCommitteeWeightBetweenSlots head balanceSource firstSlot lastSlot =
      .ok maximumSupport)
    -- The discount of the block for its empty slots is `discount`.
    (discountOk :
      store.computeEmptySlotSupportDiscount config head balanceSource root = .ok discount)
    -- The adversary of the block is `adversary`.
    (adversaryOk : store.getAdversarialWeight config head balanceSource root = .ok adversary)
    -- The store computes the safety threshold `threshold` of the block.
    (result : store.computeSafetyThreshold config head root balanceSource = .ok threshold) :
    -- Twice the threshold and the discount are at most the bound below, since halving rounds down.
    2 * threshold.toNat + discount.toNat ≤
      -- The bound adds the weight since the parent, the boost and twice the adversary.
      maximumSupport.toNat + proposerScore.toNat + 2 * adversary.toNat := by
  rw [computeSafetyThreshold_of_steps slotOk blockOk parentOk boostOk firstOk lastOk weightOk
    discountOk adversaryOk] at result
  split at result
  · cases result
  rename_i notAbove
  simp only [bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at result
  obtain ⟨withBoost, withBoostOk, doubled, doubledOk, bound, boundOk, rfl⟩ := result
  rw [addChecked_ok_iff] at withBoostOk boundOk
  rw [mulChecked_ok_iff] at doubledOk
  have two : UInt64.toNat 2 = 2 := rfl
  rw [two] at doubledOk
  rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at notAbove
  have le : discount ≤ bound := by
    rw [UInt64.le_iff_toNat_le]
    omega
  rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ le, two]
  omega

/-- The terms of a safety threshold that the store computes, each from its own step. -/
theorem computeSafetyThreshold_eq_ok {head root : Root} {balanceSource : BeaconState preset fork}
    {threshold : Gwei}
    -- The store computes the safety threshold `threshold` of the block of `root`.
    (result : store.computeSafetyThreshold config head root balanceSource = .ok threshold) :
    -- There are the slots, blocks and weights of each step.
    ∃ currentSlot block parentBlock proposerScore firstSlot lastSlot maximumSupport
      discount adversary,
      -- The current slot of the store is `currentSlot`.
      store.getCurrentSlot config = .ok currentSlot ∧
      -- The store holds the block of `root`.
      store.block root = .ok block ∧
      -- It holds the parent of the block too.
      store.block block.parentRoot = .ok parentBlock ∧
      -- The boost from the source of balances is `proposerScore`.
      computeProposerScore config balanceSource = .ok proposerScore ∧
      -- The range since the parent starts at `firstSlot`, the slot after the parent.
      addChecked parentBlock.slot 1 = .ok firstSlot ∧
      -- It ends at `lastSlot`, the last slot before the current one.
      subChecked currentSlot 1 = .ok lastSlot ∧
      -- The committees of that range weigh `maximumSupport`.
      store.computeCommitteeWeightBetweenSlots head balanceSource firstSlot lastSlot =
        .ok maximumSupport ∧
      -- The discount of the block for its empty slots is `discount`.
      store.computeEmptySlotSupportDiscount config head balanceSource root = .ok discount ∧
      -- The adversary of the block is `adversary`.
      store.getAdversarialWeight config head balanceSource root = .ok adversary := by
  have steps := result
  simp only [computeSafetyThreshold, bind_ok_iff, mapError_ok_iff] at steps
  obtain ⟨c, cOk, b, bOk, pb, pbOk, ps, psOk, f, fOk, l, lOk, m, mOk, d, dOk, a, aOk,
    -⟩ := steps
  exact ⟨c, b, pb, ps, f, l, m, d, a, cOk, bOk, pbOk, psOk, fOk, lOk, mOk, dOk, aOk⟩

/-- The range of slots of the adversary of a block, and the adversary over it. -/
theorem getAdversarialWeight_eq_ok {head root : Root} {balanceSource : BeaconState preset fork}
    {adversary : Gwei}
    -- The adversary of the block of `root` is `adversary`.
    (result : store.getAdversarialWeight config head balanceSource root = .ok adversary) :
    -- There are the current slot, the block and the bounds of the range.
    ∃ currentSlot block startSlot lastSlot,
      -- The current slot of the store is `currentSlot`.
      store.getCurrentSlot config = .ok currentSlot ∧
      -- The store holds the block of `root`.
      store.block root = .ok block ∧
      -- The range ends at `lastSlot`, the last slot before the current one.
      subChecked currentSlot 1 = .ok lastSlot ∧
      -- It starts at the slot of the block, or at the start of the epoch of the block.
      (startSlot = block.slot ∨
        computeStartSlotAtEpoch preset (computeEpochAtSlot preset block.slot) = .ok startSlot) ∧
      -- The store computes `adversary` for the slots from `startSlot` to `lastSlot`.
      store.computeAdversarialWeight config head balanceSource startSlot lastSlot =
        .ok adversary := by
  have steps := result
  simp only [getAdversarialWeight, bind_ok_iff] at steps
  obtain ⟨c, cOk, b, bOk, e, eOk, pe, -, range⟩ := steps
  have epoch : computeEpochAtSlot preset b.slot = e := by
    simpa [getBlockEpoch, bOk, bind, Except.bind, pure, Except.pure] using eOk
  split_ifs at range
  · simp only [bind_ok_iff, mapError_ok_iff] at range
    obtain ⟨start, startOk, l, lOk, done⟩ := range
    exact ⟨c, b, start, l, cOk, bOk, lOk, .inr (epoch ▸ startOk), done⟩
  · simp only [bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at range
    obtain ⟨start, startOk, l, lOk, done⟩ := range
    exact ⟨c, b, start, l, cOk, bOk, lOk, .inl startOk.symm, done⟩

/-- The terms of the store's adversary over a range of slots, each from its own step. -/
theorem computeAdversarialWeight_eq_ok {head : Root} {balanceSource : BeaconState preset fork}
    {startSlot endSlot : Slot} {adversary : Gwei}
    -- The store computes `adversary` for the slots from `startSlot` to `endSlot`.
    (result : store.computeAdversarialWeight config head balanceSource startSlot endSlot =
      .ok adversary) :
    -- There are a committee weight and a weight of equivocators.
    ∃ weight equivocation,
      -- The store weighs the committees of the range at `weight`.
      store.computeCommitteeWeightBetweenSlots head balanceSource startSlot endSlot =
        .ok weight ∧
      -- The known equivocators among the members of those committees weigh `equivocation`.
      store.getEquivocationScore head balanceSource startSlot endSlot = .ok equivocation := by
  obtain ⟨weight, -, equivocation, weightOk, -, equivocationOk, -⟩ :=
    computeAdversarialWeight_steps result
  exact ⟨weight, equivocation, weightOk, equivocationOk⟩

/-- A confirmed block has its support and its threshold computed, the first above. -/
theorem exists_threshold_lt_of_isOneConfirmed {head root : Root}
    {balanceSource : BeaconState preset fork} {tally : VoteTally}
    (confirmed : store.isOneConfirmed config optimistic head balanceSource tally root = .ok true) :
    ∃ support threshold, store.scoreFromTally tally { root } = .ok support ∧
      store.computeSafetyThreshold config head root balanceSource = .ok threshold ∧
      threshold < support := by
  simp only [isOneConfirmed, bind_ok_iff, pure, Except.pure, Except.ok.injEq, Bool.and_eq_true,
    decide_eq_true_eq] at confirmed
  obtain ⟨support, supportOk, threshold, thresholdOk, -, -, above, -⟩ := confirmed
  exact ⟨support, threshold, supportOk, thresholdOk, above⟩

/-- A confirmed block has support above its safety threshold. -/
theorem threshold_lt_of_isOneConfirmed {head root : Root} {balanceSource : BeaconState preset fork}
    {tally : VoteTally} {support threshold : Gwei}
    -- The support `S` of the block, from the tally, is `support`.
    (supportOk : store.scoreFromTally tally { root } = .ok support)
    -- The threshold is `threshold`, with `W` the committees since the block, all in rounded Gwei.
    (thresholdOk :
      -- `Φ` is the most weight that may vote for a sibling, plus the boost, before the discount.
      store.computeSafetyThreshold config head root balanceSource = .ok threshold)
    -- The rule confirms the block.
    (confirmed : store.isOneConfirmed config optimistic head balanceSource tally root = .ok true) :
    -- This is the paper's equation (5), `S > Φ / 2 + β W - I`, with `I` known equivocators' stake.
    threshold.toNat < support.toNat := by
  obtain ⟨support', threshold', supportOk', thresholdOk', above⟩ :=
    exists_threshold_lt_of_isOneConfirmed confirmed
  obtain rfl : support' = support := Except.ok.inj (supportOk'.symm.trans supportOk)
  obtain rfl : threshold' = threshold := Except.ok.inj (thresholdOk'.symm.trans thresholdOk)
  exact UInt64.lt_iff_toNat_lt.mp above

/-- A total balance of some indices covers the stake of a set among them. -/
theorem stake_le_of_getTotalBalance {balanceSource : BeaconState preset fork}
    {indices : List ValidatorIndex} {total : Gwei} {W : Finset ValidatorIndex}
    (totalOk : getTotalBalance balanceSource indices = .ok total) (among : ∀ v ∈ W, v ∈ indices) :
    stake (fun v => balanceAt balanceSource v.toNat) W ≤ total.toNat := by
  obtain ⟨-, -, total⟩ := getTotalBalance_ok_iff_stake.mp totalOk
  rw [total]
  exact le_max_of_le_right (stake_mono fun v member => List.mem_toFinset.mpr (among v member))

/-- A range with a whole epoch weighs at least the total stake of the active validators. -/
theorem stake_le_computeCommitteeWeightBetweenSlots_of_covered {head : Root}
    {balanceSource : BeaconState preset fork} {startSlot endSlot : Slot} {weight : Gwei}
    -- The slots from `startSlot` to `endSlot` hold a whole epoch.
    (covered : isFullValidatorSetCovered preset startSlot endSlot = .ok true)
    -- The store weighs such a range by the total active balance, at least its committees' weight.
    (weightOk : store.computeCommitteeWeightBetweenSlots head balanceSource startSlot endSlot =
      .ok weight) :
    -- The effective balances of the validators active in the source's epoch total at most `weight`.
    stake (fun v => balanceAt balanceSource v.toNat)
        (getActiveValidatorIndices balanceSource (getCurrentEpoch balanceSource)).toFinset ≤
      weight.toNat := by
  rw [computeCommitteeWeightBetweenSlots_of_covered covered, mapError_ok_iff] at weightOk
  exact stake_le_of_getTotalBalance (getTotalActiveBalance_ok weightOk)
    fun v member => List.mem_toFinset.mp member

/-- The store's weight of the committees of a range covers the stake of active members. -/
theorem stake_le_computeCommitteeWeightBetweenSlots_of_reads {head : Root}
    {balanceSource : BeaconState preset fork} {startSlot endSlot : Slot} {weight : Gwei}
    {W : Finset ValidatorIndex}
    -- The store weighs the committees of the slots from `startSlot` to `endSlot` at `weight`.
    (weightOk : store.computeCommitteeWeightBetweenSlots head balanceSource startSlot endSlot =
      .ok weight)
    -- Each validator of `W` meets the two conditions below.
    (inside : ∀ v ∈ W,
      -- It is in every set of members that the store reads for the committees of the range.
      (∀ participants,
        store.getCommitteesBetweenSlots head startSlot endSlot = .ok participants →
          v ∈ participants) ∧
      -- The source of balances holds it, active in the current epoch of that source.
      ∃ validator,
        balanceSource.validators.data[v.toNat]? = some validator ∧
          isActiveValidator validator (getCurrentEpoch balanceSource) = true) :
    -- The stake of `W`, each by its effective balance in the source, is at most `weight`.
    stake (fun v => balanceAt balanceSource v.toNat) W ≤ weight.toNat := by
  by_cases empty : endSlot < startSlot
  · have : W = ∅ := Finset.eq_empty_of_forall_notMem fun v member => by
      have := (inside v member).1 ∅ (getCommitteesBetweenSlots_of_gt empty)
      simp at this
    simp [this, stake_empty]
  -- A whole epoch weighs the total active balance, which counts every active validator.
  by_cases whole : isFullValidatorSetCovered preset startSlot endSlot = .ok true
  · refine (stake_mono fun v member => List.mem_toFinset.mpr ?_).trans
      (stake_le_computeCommitteeWeightBetweenSlots_of_covered whole weightOk)
    obtain ⟨-, validator, atIndex, isActive⟩ := inside v member
    exact mem_getActiveValidatorIndices_of_isActiveAt
      (isActiveAt_eq_true_iff.mpr ⟨validator, atIndex, isActive⟩)
  have notGt : ¬startSlot > endSlot := empty
  simp only [computeCommitteeWeightBetweenSlots, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at weightOk
  obtain ⟨⟨_, members⟩, weightOk, rfl⟩ := weightOk
  simp only [computeCommitteeWeightAndMembers, notGt, ↓reduceIte, bind_ok_iff] at weightOk
  obtain ⟨covered, coveredOk, weightOk⟩ := weightOk
  cases covered
  · -- The members of the committees count once each, when active.
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok_iff, mapError_ok_iff] at weightOk
    obtain ⟨found, foundOk, active, activeOk, total, totalOk, final⟩ := weightOk
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at final
    obtain ⟨rfl, -⟩ := final
    refine stake_le_of_getTotalBalance totalOk fun v member => ?_
    obtain ⟨inParticipants, validator, atIndex, isActive⟩ := inside v member
    refine mem_filterM_ok_of_test activeOk
      (Std.TreeSet.mem_toList.mpr (inParticipants found foundOk)) ?_
    simp [validatorAt, getValidator, Except.mapError, atIndex, isActive, bind, Except.bind, pure,
      Except.pure]
  · exact absurd coveredOk whole

/-- The store's weight of the committees of a range covers the stake of their active members. -/
theorem stake_le_computeCommitteeWeightBetweenSlots {head : Root}
    {balanceSource : BeaconState preset fork} {startSlot endSlot : Slot}
    {participants : Std.TreeSet ValidatorIndex} {weight : Gwei} {W : Finset ValidatorIndex}
    -- The members of the committees from `startSlot` to `endSlot` are `participants`.
    (participantsOk : store.getCommitteesBetweenSlots head startSlot endSlot = .ok participants)
    -- The store weighs those committees exactly, at `weight`.
    (weightOk : store.computeCommitteeWeightBetweenSlots head balanceSource startSlot endSlot =
      .ok weight)
    -- Each validator of `W` is a member that the source of balances holds, active in its epoch.
    (inside : ∀ v ∈ W, v ∈ participants ∧ ∃ validator,
      balanceSource.validators.data[v.toNat]? = some validator ∧
        isActiveValidator validator (getCurrentEpoch balanceSource) = true) :
    -- The stake of `W`, each by its effective balance in the source, is at most `weight`.
    stake (fun v => balanceAt balanceSource v.toNat) W ≤ weight.toNat := by
  refine stake_le_computeCommitteeWeightBetweenSlots_of_reads weightOk fun v member => ?_
  refine ⟨fun read readOk => ?_, (inside v member).2⟩
  rw [participantsOk, Except.ok.injEq] at readOk
  exact readOk ▸ (inside v member).1

/-- A total less the store's weight of a range's committees is at most a stake plus an excess. -/
theorem sub_computeCommitteeWeightBetweenSlots_le {head : Root}
    {balanceSource : BeaconState preset fork} {startSlot endSlot : Slot}
    {participants : Std.TreeSet ValidatorIndex} {weight : Gwei} {indices : List ValidatorIndex}
    (total : ℕ)
    -- The checked read lists the active validators, so each of them has a 64-bit index.
    (checked : getActiveValidatorIndicesChecked balanceSource (getCurrentEpoch balanceSource) =
      .ok indices)
    -- The members of the committees from `startSlot` to `endSlot` are `participants`.
    (participantsOk : store.getCommitteesBetweenSlots head startSlot endSlot = .ok participants)
    -- The store weighs those committees at `weight`.
    (weightOk : store.computeCommitteeWeightBetweenSlots head balanceSource startSlot endSlot =
      .ok weight) :
    -- The total less `weight` is at most the sum of two terms.
    total - weight.toNat ≤
      -- The first is the stake of the validators active in the source, outside the committees.
      stake (fun v => balanceAt balanceSource v.toNat)
          {v ∈ (getActiveValidatorIndices balanceSource (getCurrentEpoch balanceSource)).toFinset |
            v ∉ participants} +
        -- The second is what the total exceeds the stake of all those active validators by.
        (total - stake (fun v => balanceAt balanceSource v.toNat)
          (getActiveValidatorIndices balanceSource (getCurrentEpoch balanceSource)).toFinset) := by
  -- The weight covers the active validators inside the committees, whatever the shuffling.
  have inside := stake_le_computeCommitteeWeightBetweenSlots
    (W := {v ∈ (getActiveValidatorIndices balanceSource (getCurrentEpoch balanceSource)).toFinset |
      v ∈ participants}) participantsOk weightOk fun v member => by
    obtain ⟨active, inParticipants⟩ := Finset.mem_filter.mp member
    exact ⟨inParticipants,
      (mem_iff_of_getActiveValidatorIndicesChecked_ok checked).mp
        (by rw [getActiveValidatorIndicesChecked_ok checked]; exact List.mem_toFinset.mp active)⟩
  -- The active validators are those inside the committees and those outside.
  have split := Finset.sum_filter_add_sum_filter_not
    (getActiveValidatorIndices balanceSource (getCurrentEpoch balanceSource)).toFinset
    (· ∈ participants) (fun v => balanceAt balanceSource v.toNat)
  simp only [stake] at inside split ⊢
  omega

/-- A total less the store's weight of the committees so far is at most a stake plus an excess. -/
theorem sub_computeCommitteeWeightBetweenSlots_le_remaining {head : Root}
    {headState balanceSource : BeaconState preset fork} {epoch : Epoch}
    {startSlot endSlot nextSlot lastSlot : Slot}
    {participants remaining : Std.TreeSet ValidatorIndex} {weight : Gwei}
    {indices : List ValidatorIndex} (total : ℕ)
    -- The store's state of the head block is `headState`.
    (stateOk : store.blockState head = .ok headState)
    -- The checked read lists the active validators, so each of them has a 64-bit index.
    (checked : getActiveValidatorIndicesChecked balanceSource (getCurrentEpoch balanceSource) =
      .ok indices)
    -- Each validator active in the source of balances is active in the head state in the epoch.
    (activeIn : ∀ v ∈ getActiveValidatorIndices balanceSource (getCurrentEpoch balanceSource),
      -- With the head state as the source and its current epoch, this holds outright.
      v ∈ getActiveValidatorIndices headState epoch)
    -- The members of the committees from `startSlot` to `endSlot` are `participants`.
    (participantsOk : store.getCommitteesBetweenSlots head startSlot endSlot = .ok participants)
    -- The store weighs those committees at `weight`.
    (weightOk : store.computeCommitteeWeightBetweenSlots head balanceSource startSlot endSlot =
      .ok weight)
    -- The slots still to come start at `nextSlot`, the slot after the range.
    (next : nextSlot.toNat = endSlot.toNat + 1)
    -- Their committees up to `lastSlot` have the members `remaining`, which the rule does not read.
    (remainingOk : store.getCommitteesBetweenSlots head nextSlot lastSlot = .ok remaining)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The range starts at or before the first slot of `epoch`.
    (low : startSlot.toNat ≤ epoch.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The slots to come reach the last slot of `epoch`, so they and the range hold all its slots.
    (high : (epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat ≤ lastSlot.toNat + 1) :
    -- The total less `weight` is at most the sum of two terms.
    total - weight.toNat ≤
      -- The first is the stake of the validators active in the source, in the committees to come.
      stake (fun v => balanceAt balanceSource v.toNat)
          {v ∈ (getActiveValidatorIndices balanceSource (getCurrentEpoch balanceSource)).toFinset |
            v ∈ remaining} +
        -- The second is what the total exceeds the stake of all those active validators by.
        (total - stake (fun v => balanceAt balanceSource v.toNat)
          (getActiveValidatorIndices balanceSource (getCurrentEpoch balanceSource)).toFinset) := by
  refine (sub_computeCommitteeWeightBetweenSlots_le total checked participantsOk weightOk).trans
    (Nat.add_le_add_right (stake_mono fun v member => ?_) _)
  obtain ⟨active, outside⟩ := Finset.mem_filter.mp member
  -- An active validator outside the committees so far is in a committee of a slot to come.
  exact Finset.mem_filter.mpr ⟨active, mem_getCommitteesBetweenSlots_of_not_mem positive stateOk
    participantsOk next remainingOk low high (activeIn v (List.mem_toFinset.mp active)) outside⟩

/-- The store's votes for any of a list of nodes from the committees of a range are a stake. -/
theorem exists_stake_of_getNodeSupportBetweenSlots {head : Root}
    {balanceSource : BeaconState preset fork} {nodes : List ForkChoiceNode}
    {startSlot endSlot : Slot} {support : Gwei}
    -- The store counts the votes `support` for the nodes from the committees of the range.
    (supportOk :
      -- With the nodes of the parent, this is the observed weight of the paper's Definition 5.
      store.getNodeSupportBetweenSlots head balanceSource nodes startSlot endSlot = .ok support) :
    -- Some members `participants` and voters `voters` exist.
    ∃ (participants : Std.TreeSet ValidatorIndex) (voters : Finset ValidatorIndex),
      -- The members of the committees from `startSlot` to `endSlot` are `participants`.
      store.getCommitteesBetweenSlots head startSlot endSlot = .ok participants ∧
      -- The voters are the members of those committees whose votes the store counts.
      (∀ v, v ∈ voters ↔ v ∈ participants ∧
        -- The source of balances holds a voter, not slashed and active in the epoch of that source.
        (∃ validator, balanceSource.validators.data[v.toNat]? = some validator ∧
          validator.slashed = false ∧
          isActiveValidator validator (getCurrentEpoch balanceSource) = true) ∧
        -- The store does not know a voter to equivocate.
        v ∉ store.equivocatingIndices ∧
        -- The latest message of a voter supports one of the nodes, not a descendant of one.
        ∃ message supported, store.latestMessages[v]? = some message ∧
          store.getSupportedNode message = .ok supported ∧ supported ∈ nodes) ∧
      -- The votes are the stake of the voters, each by its effective balance in the source.
      stake (fun v => balanceAt balanceSource v.toNat) voters = support.toNat := by
  classical
  simp only [getNodeSupportBetweenSlots, bind_ok_iff] at supportOk
  obtain ⟨participants, participantsOk, counted, countedOk, summed⟩ := supportOk
  -- The filter keeps the members of the committees that the source holds, not slashed and active.
  have kept : ∀ v, v ∈ counted ↔ v ∈ participants ∧
      ∃ validator, balanceSource.validators.data[v.toNat]? = some validator ∧
        validator.slashed = false ∧
        isActiveValidator validator (getCurrentEpoch balanceSource) = true := by
    intro v
    constructor
    · intro member
      have passes := passes_of_mem_filterM_ok countedOk member
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Bool.and_eq_true,
        Bool.not_eq_true'] at passes
      obtain ⟨validator, found, unslashed, isActive⟩ := passes
      exact ⟨Std.TreeSet.mem_toList.mp (mem_of_filterM_ok countedOk member), validator,
        validatorAt_ok_iff.mp found, unslashed, isActive⟩
    · rintro ⟨inside, validator, found, unslashed, isActive⟩
      refine mem_filterM_ok_of_test countedOk (Std.TreeSet.mem_toList.mpr inside) ?_
      simp [validatorAt, getValidator, Except.mapError, found, unslashed, isActive, bind,
        Except.bind, pure, Except.pure]
  have distinct : counted.Nodup :=
    (sublist_of_filterM_ok countedOk).nodup
      (Std.TreeSet.distinct_toList.imp Std.ReflCmp.ne_of_cmp_ne_eq)
  -- The vote of a validator counts when it is no known equivocator and supports one of the nodes.
  refine ⟨participants, counted.toFinset.filter fun v => v ∉ store.equivocatingIndices ∧
    ∃ message supported, store.latestMessages[v]? = some message ∧
      store.getSupportedNode message = .ok supported ∧ supported ∈ nodes, participantsOk,
    fun v => by simp only [Finset.mem_filter, List.mem_toFinset, kept, and_assoc], ?_⟩
  -- The sum adds the effective balance of each validator whose vote counts, and nothing else.
  rw [stake, Finset.sum_filter, List.sum_toFinset _ distinct]
  -- A vote that the store does not count adds nothing.
  have nothing : ∀ {value : Gwei} {counts : Prop} [Decidable counts] {balance : ℕ},
      (pure 0 : Except ForkChoiceError Gwei) = .ok value → ¬counts →
        value.toNat = if counts then balance else 0 := by
    intro value counts _ balance valueOk fails
    simp only [pure, Except.pure, Except.ok.injEq] at valueOk
    rw [ite_eq_right fails, ← valueOk]
    rfl
  refine (toNat_eq_of_sumGwei summed fun v _ value valueOk => ?_).symm
  split at valueOk
  · rename_i latest
    refine nothing valueOk ?_
    rintro ⟨-, other, -, otherLatest, -⟩
    simp [latest] at otherLatest
  · rename_i message latest
    simp only [bind_ok_iff] at valueOk
    obtain ⟨supported, supportedOk, valueOk⟩ := valueOk
    split at valueOk
    · rename_i passes
      rw [ite_eq_left ⟨passes.2, message, supported, latest, supportedOk, passes.1⟩]
      exact toNat_eq_balanceAt_of_effectiveBalance valueOk
    · rename_i fails
      refine nothing valueOk ?_
      rintro ⟨notKnown, other, node, otherLatest, nodeOk, among⟩
      rw [latest, Option.some.injEq] at otherLatest
      subst otherLatest
      rw [supportedOk, Except.ok.injEq] at nodeOk
      subst nodeOk
      exact fails ⟨among, notKnown⟩

/-- The store's votes for any of a list of nodes from the committees of a range weigh at most them.

The weight may be that of a range from the same slot that ends later. -/
theorem getNodeSupportBetweenSlots_le {head : Root} {balanceSource : BeaconState preset fork}
    {nodes : List ForkChoiceNode} {startSlot shortEnd endSlot : Slot} {support weight : Gwei}
    (supportOk :
      store.getNodeSupportBetweenSlots head balanceSource nodes startSlot shortEnd = .ok support)
    (weightOk : store.computeCommitteeWeightBetweenSlots head balanceSource startSlot endSlot =
      .ok weight)
    (le : shortEnd ≤ endSlot) : support.toNat ≤ weight.toNat := by
  -- The votes are the stake of voters that are active members of the committees.
  obtain ⟨short, voters, shortOk, members, staked⟩ :=
    exists_stake_of_getNodeSupportBetweenSlots supportOk
  rw [← staked]
  refine stake_le_computeCommitteeWeightBetweenSlots_of_reads weightOk fun v member => ?_
  obtain ⟨inside, ⟨validator, found, -, isActive⟩, -⟩ := (members v).mp member
  exact ⟨fun long longOk => mem_getCommitteesBetweenSlots_of_le shortOk longOk le inside,
    validator, found, isActive⟩

/-- The steps of a discount that the store computes, given the block and its parent. -/
theorem computeEmptySlotSupportDiscount_steps {head root : Root}
    {balanceSource : BeaconState preset fork} {firstSlot : Slot}
    {block parentBlock : BeaconBlock preset fork} {discount : Gwei}
    -- The store holds the block of `root`.
    (blockOk : store.block root = .ok block)
    -- It holds the parent of the block too.
    (parentOk : store.block block.parentRoot = .ok parentBlock)
    -- The range since the parent starts at `firstSlot`, the slot after the parent.
    (firstOk : addChecked parentBlock.slot 1 = .ok firstSlot)
    -- The discount of the block for its empty slots is `discount`.
    (discountOk :
      store.computeEmptySlotSupportDiscount config head balanceSource root = .ok discount) :
    -- When the block is at the slot after its parent, the discount is zero.
    (firstSlot = block.slot ∧ discount = 0) ∨
      -- Otherwise the store makes a list of nodes.
      ∃ parentNodes lastSlot parentSupport adversary,
        -- From Gloas the list holds the pending node and the block's ancestor at the parent's slot.
        (.glamsterdam ≤ fork → ∃ parentNode,
          store.getAncestor { root } parentBlock.slot = .ok parentNode ∧
            parentNodes = [{ root := block.parentRoot }, parentNode]) ∧
        -- Before Gloas the list holds the pending node only.
        (¬.glamsterdam ≤ fork → parentNodes = [{ root := block.parentRoot }]) ∧
        -- The range of empty slots ends at `lastSlot`, the slot before the block.
        subChecked block.slot 1 = .ok lastSlot ∧
        -- The votes for those nodes from `firstSlot` to `lastSlot` are `parentSupport`.
        store.getNodeSupportBetweenSlots head balanceSource parentNodes firstSlot lastSlot =
          .ok parentSupport ∧
        -- The adversarial weight of the same range is `adversary`.
        store.computeAdversarialWeight config head balanceSource firstSlot lastSlot =
          .ok adversary ∧
        -- The discount of the paper's Definition 5 is the votes less the adversary, at least zero.
        discount = saturatingSub parentSupport adversary := by
  simp only [computeEmptySlotSupportDiscount, bind_ok_iff, mapError_ok_iff] at discountOk
  obtain ⟨b, bOk, pb, pbOk, f, fOk, discountOk⟩ := discountOk
  rw [blockOk, Except.ok.injEq] at bOk
  subst bOk
  rw [parentOk, Except.ok.injEq] at pbOk
  subst pbOk
  rw [firstOk, Except.ok.injEq] at fOk
  subst fOk
  split at discountOk
  · rename_i same
    simp only [pure, Except.pure, Except.ok.injEq] at discountOk
    exact .inl ⟨same, discountOk.symm⟩
  simp only [bind_ok_iff, mapError_ok_iff] at discountOk
  obtain ⟨parentNodes, nodesOk, lastEmpty, lastEmptyOk, parentSupport, supportOk, adversary,
    adversaryOk, final⟩ := discountOk
  simp only [pure, Except.pure, Except.ok.injEq] at final
  refine .inr ⟨parentNodes, lastEmpty, parentSupport, adversary, ?_, ?_, lastEmptyOk, supportOk,
    adversaryOk, final.symm⟩
  · intro gloas
    simp only [gloas, ↓reduceIte, bind_ok_iff] at nodesOk
    obtain ⟨parentNode, walk, listed⟩ := nodesOk
    simp only [pure, Except.pure, Except.ok.injEq] at listed
    exact ⟨parentNode, walk, listed.symm⟩
  · intro before
    simp only [before, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at nodesOk
    exact nodesOk.symm

/-- The store's discount of a block is at most the weight of the committees since its parent. -/
theorem computeEmptySlotSupportDiscount_le {head root : Root}
    {balanceSource : BeaconState preset fork} {currentSlot firstSlot lastSlot : Slot}
    {block parentBlock : BeaconBlock preset fork} {maximumSupport discount : Gwei}
    -- The store holds the block of `root`.
    (blockOk : store.block root = .ok block)
    -- It holds the parent of the block too.
    (parentOk : store.block block.parentRoot = .ok parentBlock)
    -- The range since the parent starts at `firstSlot`, the slot after the parent.
    (firstOk : addChecked parentBlock.slot 1 = .ok firstSlot)
    -- It ends at `lastSlot`, the slot before the slot `currentSlot`.
    (lastOk : subChecked currentSlot 1 = .ok lastSlot)
    -- The committees of that range weigh `maximumSupport`.
    (maximumOk : store.computeCommitteeWeightBetweenSlots head balanceSource firstSlot lastSlot =
      .ok maximumSupport)
    -- The discount counts the votes for the parent from the empty slots before the block.
    (discountOk :
      store.computeEmptySlotSupportDiscount config head balanceSource root = .ok discount)
    -- The block is at or before the slot `currentSlot`.
    (notFuture : block.slot ≤ currentSlot) :
    -- The discount is at most the weight.
    discount ≤ maximumSupport := by
  obtain ⟨-, zero⟩ | ⟨parentNodes, lastEmpty, parentSupport, adversary, -, -, lastEmptyOk,
    supportOk, -, final⟩ :=
      computeEmptySlotSupportDiscount_steps blockOk parentOk firstOk discountOk
  · subst zero
    exact UInt64.zero_le
  subst final
  rw [subChecked_ok_iff] at lastEmptyOk lastOk
  have le : lastEmpty ≤ lastSlot := by
    rw [UInt64.le_iff_toNat_le] at notFuture ⊢
    omega
  -- The empty slots lie in the range since the parent.
  have bounded := getNodeSupportBetweenSlots_le supportOk maximumOk le
  rw [UInt64.le_iff_toNat_le, toNat_saturatingSub]
  omega

/-- The store's check on the discount of a block passes when the block is not in the future. -/
theorem computeSafetyThreshold_of_le_currentSlot {head root : Root}
    {balanceSource : BeaconState preset fork} {currentSlot firstSlot lastSlot : Slot}
    {block parentBlock : BeaconBlock preset fork}
    {proposerScore maximumSupport discount adversary : Gwei}
    -- The current slot of the store is `currentSlot`.
    (slotOk : store.getCurrentSlot config = .ok currentSlot)
    -- The store holds the block of `root`.
    (blockOk : store.block root = .ok block)
    -- It holds the parent of the block too.
    (parentOk : store.block block.parentRoot = .ok parentBlock)
    -- The boost from the source of balances is `proposerScore`.
    (boostOk : computeProposerScore config balanceSource = .ok proposerScore)
    -- The range since the parent starts at `firstSlot`, the slot after the parent.
    (firstOk : addChecked parentBlock.slot 1 = .ok firstSlot)
    -- It ends at `lastSlot`, the last slot before the current one.
    (lastOk : subChecked currentSlot 1 = .ok lastSlot)
    -- The committees of that range weigh `maximumSupport`.
    (weightOk : store.computeCommitteeWeightBetweenSlots head balanceSource firstSlot lastSlot =
      .ok maximumSupport)
    -- The discount of the block for its empty slots is `discount`.
    (discountOk :
      store.computeEmptySlotSupportDiscount config head balanceSource root = .ok discount)
    -- The adversary of the block is `adversary`.
    (adversaryOk : store.getAdversarialWeight config head balanceSource root = .ok adversary)
    -- The block must be at or before the current slot, as the handler of blocks requires.
    (notFuture : block.slot ≤ currentSlot) :
    -- The store computes the threshold with no check on the discount, as follows.
    store.computeSafetyThreshold config head root balanceSource = (do
      -- The threshold adds the boost to the weight since the parent, which fails only past 64 bits.
      let withBoost ← (addChecked maximumSupport proposerScore).mapError .arith
      -- It doubles the adversary, which also fails only past 64 bits.
      let doubled ← (mulChecked 2 adversary).mapError .arith
      -- It adds the two, which also fails only past 64 bits.
      let bound ← (addChecked withBoost doubled).mapError .arith
      -- It takes off the discount and halves the result, rounding down.
      return (bound - discount) / 2) := by
  -- For a block at or before the current slot, the empty slots before it lie in the range.
  --
  -- Their votes then weigh no more than the range.
  --
  -- So a discount above the committee weight, an error of the store, never occurs.
  have le := computeEmptySlotSupportDiscount_le blockOk parentOk firstOk lastOk weightOk
    discountOk notFuture
  rw [computeSafetyThreshold_of_steps slotOk blockOk parentOk boostOk firstOk lastOk weightOk
    discountOk adversaryOk]
  simp only [gt_iff_lt, UInt64.not_lt.mpr le, ↓reduceIte]

/-- The Byzantine share of a set of validators is at most the store's adversary and equivocators. -/
theorem threshold_mul_stake_le_of_computeAdversarialWeight {W : Finset ValidatorIndex}
    {head : Root} {balanceSource : BeaconState preset fork} {startSlot endSlot : Slot}
    {weight equivocation adversary : Gwei}
    -- The store weighs the committees from `startSlot` to `endSlot` at `weight`.
    (weightOk : store.computeCommitteeWeightBetweenSlots head balanceSource startSlot endSlot =
      .ok weight)
    -- The equivocation score of that range is `equivocation`.
    (equivocationOk :
      store.getEquivocationScore head balanceSource startSlot endSlot = .ok equivocation)
    -- The adversary of that range is `adversary`.
    (rangeOk : store.computeAdversarialWeight config head balanceSource startSlot endSlot =
      .ok adversary)
    -- The store's weight of the range of slots must cover the stake of the set.
    (weighed : stake (fun v => balanceAt balanceSource v.toNat) W ≤ weight.toNat)
    -- Each effective balance in the set must be a whole number of 100 Gwei.
    (aligned : ∀ v ∈ W, balanceAt balanceSource v.toNat % 100 = 0) :
    -- With β the configured threshold in percent, β of the stake of `W` is at most the sum below.
    config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat *
        stake (fun v => balanceAt balanceSource v.toNat) W ≤
      -- The sum is the adversary plus the equivocators, per Assumption 2 and Definition 5.
      100 * (adversary.toNat + equivocation.toNat) := by
  set w := fun v : ValidatorIndex => balanceAt balanceSource v.toNat
  have share := computeAdversarialWeight_share weightOk equivocationOk rangeOk
  -- The weight covers the stake of `W`, and that stake is a whole number of 100 Gwei.
  have whole : 100 ∣ stake w W := Finset.dvd_sum fun v member => Nat.dvd_of_mod_eq_zero
    (aligned v member)
  -- The store rounds the weight down to 100 Gwei for its adversary.
  --
  -- The rounded weight then still covers the stake of the set.
  --
  -- An average weight per slot in place of the exact one would not cover it.
  have cover : stake w W ≤ weight.toNat / 100 * 100 := by
    obtain ⟨k, hk⟩ := whole
    rw [hk] at weighed ⊢
    rw [Nat.mul_comm 100 k]
    exact Nat.mul_le_mul_right 100 ((Nat.le_div_iff_mul_le (by norm_num)).mpr
      (by rw [Nat.mul_comm]; exact weighed))
  -- The cover of the stake gives the cover of its Byzantine share.
  calc config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat * stake w W
      ≤ config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat * (weight.toNat / 100 * 100) :=
        Nat.mul_le_mul_left _ cover
    _ = 100 * (weight.toNat / 100 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat) := by ring
    _ ≤ 100 * (adversary.toNat + equivocation.toNat) := Nat.mul_le_mul_left _ share

/-- Lemmas 4 and 3 for a block that the store confirms: honest support above half of `Φ`. -/
theorem lt_two_mul_honest_support_of_isOneConfirmed {J : Set ValidatorIndex}
    [DecidablePred (· ∈ J)] {W supporters equivocators : Finset ValidatorIndex} {head root : Root}
    {balanceSource : BeaconState preset fork} {tally : VoteTally}
    {currentSlot firstSlot lastSlot startSlot : Slot} {block parentBlock : BeaconBlock preset fork}
    {proposerScore maximumSupport discount adversary threshold support weight equivocation : Gwei}
    -- The current slot of the store is `currentSlot`.
    (slotOk : store.getCurrentSlot config = .ok currentSlot)
    -- The store holds the block of `root`.
    (blockOk : store.block root = .ok block)
    -- It holds the parent of the block too.
    (parentOk : store.block block.parentRoot = .ok parentBlock)
    -- The boost from the source of balances is `proposerScore`.
    (boostOk : computeProposerScore config balanceSource = .ok proposerScore)
    -- The range since the parent starts at `firstSlot`, the slot after the parent.
    (firstOk : addChecked parentBlock.slot 1 = .ok firstSlot)
    -- It ends at `lastSlot`, the last slot before the current one.
    (lastOk : subChecked currentSlot 1 = .ok lastSlot)
    -- The committees of that range weigh `maximumSupport`.
    (maximumOk : store.computeCommitteeWeightBetweenSlots head balanceSource firstSlot lastSlot =
      .ok maximumSupport)
    -- The discount of the block for its empty slots is `discount`.
    (discountOk :
      store.computeEmptySlotSupportDiscount config head balanceSource root = .ok discount)
    -- The adversary of the block is `adversary`.
    (adversaryOk : store.getAdversarialWeight config head balanceSource root = .ok adversary)
    -- The adversary from `startSlot` to `lastSlot` is `adversary`, the adversary of the block.
    (rangeOk : store.computeAdversarialWeight config head balanceSource startSlot lastSlot =
      .ok adversary)
    -- The store weighs the committees of that range at `weight`.
    (weightOk : store.computeCommitteeWeightBetweenSlots head balanceSource startSlot lastSlot =
      .ok weight)
    -- The equivocation score of that range is `equivocation`.
    (equivocationOk :
      store.getEquivocationScore head balanceSource startSlot lastSlot = .ok equivocation)
    -- The store computes the safety threshold `threshold` of the block.
    (thresholdOk : store.computeSafetyThreshold config head root balanceSource = .ok threshold)
    -- The support of the block from the tally is `support`.
    (supportOk : store.scoreFromTally tally { root } = .ok support)
    -- The rule confirms the block.
    (confirmed : store.isOneConfirmed config optimistic head balanceSource tally root = .ok true)
    -- The effective balances of the supporters in the source sum to the support of the block.
    (supportStake : stake (fun v => balanceAt balanceSource v.toNat) supporters = support.toNat)
    -- The equivocators are validators whose stake is that of the known equivocators in the store.
    (equivocationStake :
      stake (fun v => balanceAt balanceSource v.toNat) equivocators = equivocation.toNat)
    -- The supporters lie in a set `W`, which for a whole-epoch range may be every active validator.
    (supportersIn : supporters ⊆ W)
    -- The equivocators lie in `W` too.
    (equivocatorsIn : equivocators ⊆ W)
    -- The store's weight of the range of slots covers the stake of `W`.
    (weighed : stake (fun v => balanceAt balanceSource v.toNat) W ≤ weight.toNat)
    -- Each effective balance in `W` is a whole number of 100 Gwei.
    (aligned : ∀ v ∈ W,
      -- Effective balances are whole increments, and an increment is 10^9 Gwei in the presets.
      --
      -- The Phase 0 beacon chain specification sets the increment, §Presets, Gwei values.
      balanceAt balanceSource v.toNat % 100 = 0)
    -- The supporters and the equivocators are apart.
    (apart : Disjoint supporters equivocators)
    -- No equivocator is honest.
    (dishonest : ∀ v ∈ equivocators, v ∉ J)
    -- Byzantine validators hold at most β of `W`'s stake, Assumption 2 for the range's committees.
    (byzantine : ByzantineStakeAtMost (fun v => balanceAt balanceSource v.toNat) W J
      -- Here β is the threshold of the configuration, in percent.
      config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat 100) :
    -- The store's `Φ`, the committee weight since the parent plus the boost, is below the sum.
    maximumSupport.toNat + proposerScore.toNat <
      -- The sum is twice the honest support plus the discount, moved here so nothing truncates.
      discount.toNat + 2 * stake (fun v => balanceAt balanceSource v.toNat)
        {v ∈ supporters | v ∈ J} := by
  -- The store rounds the weight down to 100 Gwei for its adversary, which whole balances survive.
  set w := fun v : ValidatorIndex => balanceAt balanceSource v.toNat
  have bound := computeSafetyThreshold_bound slotOk blockOk parentOk boostOk firstOk lastOk
    maximumOk discountOk adversaryOk thresholdOk
  have above := threshold_lt_of_isOneConfirmed supportOk thresholdOk confirmed
  -- The store's adversary and equivocators cover the Byzantine share of `W`.
  have cover := threshold_mul_stake_le_of_computeAdversarialWeight weightOk equivocationOk rangeOk
    weighed aligned
  -- The discount is at most the committee weight, since the store checks it.
  --
  -- So nothing truncates.
  have small := UInt64.le_iff_toNat_le.mp (discount_le_of_computeSafetyThreshold slotOk blockOk
    parentOk boostOk firstOk lastOk maximumOk discountOk adversaryOk thresholdOk)
  have phi := Nat.sub_add_cancel (show discount.toNat ≤
    maximumSupport.toNat + proposerScore.toNat by omega)
  suffices maximumSupport.toNat + proposerScore.toNat - discount.toNat <
      2 * stake w {v ∈ supporters | v ∈ J} by omega
  generalize maximumSupport.toNat + proposerScore.toNat - discount.toNat = Φ at phi ⊢
  refine lt_two_mul_honest_support byzantine supportersIn equivocatorsIn apart dishonest ?_
  rw [supportStake, equivocationStake, Nat.mul_assoc 2]
  generalize config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat * stake w W = byzantineShare at cover ⊢
  omega

/-! ## The FFG indicators of the current target

The theorems above state the LMD-GHOST indicator of the rule, Definition 4 of the paper.

The rule also has two FFG indicators, which weigh the honest support against the active balance.
-/

/-- The checkpoint of an epoch in a chain carries that epoch and its checkpoint block. -/
theorem getCheckpointForBlock_eq_ok_iff {root : Root} {epoch : Epoch}
    {checkpoint : Checkpoint} :
    store.getCheckpointForBlock root epoch = .ok checkpoint ↔
      ∃ block, store.getCheckpointBlock root epoch = .ok block ∧
        checkpoint = { epoch, root := block } := by
  simp only [getCheckpointForBlock, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

/-- The current target is the checkpoint of the store's epoch in the chain of the head. -/
theorem getCurrentTarget_eq_ok_iff {head : Root} {checkpoint : Checkpoint} :
    store.getCurrentTarget config head = .ok checkpoint ↔
      ∃ epoch block, store.getCurrentStoreEpoch config = .ok epoch ∧
        store.getCheckpointBlock head epoch = .ok block ∧ checkpoint =
            { epoch, root := block } := by
  unfold getCurrentTarget
  rw [bind_ok_iff]
  simp only [getCheckpointForBlock_eq_ok_iff]
  constructor
  · rintro ⟨epoch, epochOk, block, blockOk, rfl⟩
    exact ⟨epoch, block, epochOk, blockOk, rfl⟩
  · rintro ⟨epoch, block, epochOk, blockOk, rfl⟩
    exact ⟨epoch, epochOk, block, blockOk, rfl⟩

/-- The current target carries the current epoch of the store. -/
theorem epoch_eq_of_getCurrentTarget {head : Root} {epoch : Epoch} {checkpoint : Checkpoint}
    (epochOk : store.getCurrentStoreEpoch config = .ok epoch)
    (targetOk : store.getCurrentTarget config head = .ok checkpoint) :
    checkpoint.epoch = epoch := by
  obtain ⟨epoch', block, epochOk', -, rfl⟩ := getCurrentTarget_eq_ok_iff.mp targetOk
  rw [epochOk] at epochOk'
  exact (Except.ok.inj epochOk').symm

/-- The two-thirds test accepts exactly when three times the support reaches twice the balance. -/
theorem willCurrentTargetBeJustified_eq_ok_true_iff {head : Root} :
    -- The test for the current target becoming justified accepts, asking two thirds of the balance.
    store.willCurrentTargetBeJustified config head = .ok true ↔
      -- Exactly when there are a state, a balance, a support and the two products.
      ∃ state total support twice thrice,
        -- The state of the head, pulled up to the current epoch, is `state`.
        store.getPulledUpHeadState config head = .ok state ∧
        -- The balance `total` is the total active balance of that state.
        getTotalActiveBalance state = .ok total ∧
        -- The honest votes for the current target, at the least, are `support`.
        store.computeHonestFfgSupportForCurrentTarget config head = .ok support ∧
        -- Twice the balance fits in 64 bits.
        mulChecked 2 total = .ok twice ∧
        -- Three times the support fits in 64 bits.
        mulChecked 3 support = .ok thrice ∧
        -- Three times the support reaches twice the balance.
        twice ≤ thrice := by
  simp [willCurrentTargetBeJustified, bind_ok_iff, pure, Except.pure]

/-- When the two-thirds test accepts, three times the support reaches twice the balance. -/
theorem two_mul_le_three_mul_of_willCurrentTargetBeJustified {head : Root}
    {state : BeaconState preset fork} {total support : Gwei}
    (stateOk : store.getPulledUpHeadState config head = .ok state)
    (totalOk : getTotalActiveBalance state = .ok total)
    (supportOk : store.computeHonestFfgSupportForCurrentTarget config head = .ok support)
    (justified : store.willCurrentTargetBeJustified config head = .ok true) :
    2 * total.toNat ≤ 3 * support.toNat := by
  obtain ⟨state', total', support', twice, thrice, stateOk', totalOk', supportOk', twiceOk,
    thriceOk, le⟩ := willCurrentTargetBeJustified_eq_ok_true_iff.mp justified
  obtain rfl : state' = state := by rw [stateOk] at stateOk'; exact (Except.ok.inj stateOk').symm
  obtain rfl : total' = total := by rw [totalOk] at totalOk'; exact (Except.ok.inj totalOk').symm
  obtain rfl : support' = support := by
    rw [supportOk] at supportOk'
    exact (Except.ok.inj supportOk').symm
  obtain ⟨-, twiceVal⟩ := mulChecked_ok_iff.mp twiceOk
  obtain ⟨-, thriceVal⟩ := mulChecked_ok_iff.mp thriceOk
  have two : (2 : Gwei).toNat = 2 := rfl
  have three : (3 : Gwei).toNat = 3 := rfl
  have above := UInt64.le_iff_toNat_le.mp le
  rw [twiceVal, thriceVal, two, three] at above
  exact above

/-- The one-third test accepts exactly in two cases. -/
theorem willNoConflictingCheckpointBeJustified_eq_ok_true_iff {head : Root} {target : Checkpoint}
    -- The current target of the store is `target`.
    (targetOk : store.getCurrentTarget config head = .ok target) :
    -- The test for no checkpoint in conflict with the target becoming justified accepts.
    store.willNoConflictingCheckpointBeJustified config head = .ok true ↔
      -- Exactly when the target is the unrealized justified checkpoint of the store.
      target = store.unrealizedJustifiedCheckpoint ∨
        -- Or when there are a state, a balance, a support and its triple, as below.
        ∃ state total support thrice,
          -- The state of the head, pulled up to the current epoch, is `state`.
          store.getPulledUpHeadState config head = .ok state ∧
          -- The balance `total` is the total active balance of that state.
          getTotalActiveBalance state = .ok total ∧
          -- The honest votes for the current target, at the least, are `support`.
          store.computeHonestFfgSupportForCurrentTarget config head = .ok support ∧
          -- Three times the support fits in 64 bits.
          mulChecked 3 support = .ok thrice ∧
          -- Three times the support exceeds the balance.
          total < thrice := by
  by_cases unrealized : target = store.unrealizedJustifiedCheckpoint
  · simp [willNoConflictingCheckpointBeJustified, targetOk, unrealized, bind, Except.bind, pure,
      Except.pure]
  · simp [willNoConflictingCheckpointBeJustified, targetOk, unrealized, bind_ok_iff, pure,
      Except.pure]

/-- The support of the current target is computed only once that target is. -/
private theorem exists_getCurrentTarget_of_support {head : Root} {support : Gwei}
    (supportOk : store.computeHonestFfgSupportForCurrentTarget config head = .ok support) :
    ∃ target, store.getCurrentTarget config head = .ok target := by
  simp only [computeHonestFfgSupportForCurrentTarget, getCurrentTargetScore, bind_ok_iff]
    at supportOk
  obtain ⟨-, -, -, -, -, -, -, ⟨target, targetOk, -⟩, -⟩ := supportOk
  exact ⟨target, targetOk⟩

/-- When the two-thirds test accepts, the one-third test accepts too.

The balance increment is assumed nonzero.

The total active balance is at least one increment, so it is nonzero too.

Two thirds of a nonzero balance is above a third of it.
-/
theorem willNoConflictingCheckpointBeJustified_of_willCurrentTargetBeJustified {head : Root}
    (positive : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (justified : store.willCurrentTargetBeJustified config head = .ok true) :
    store.willNoConflictingCheckpointBeJustified config head = .ok true := by
  obtain ⟨state, total, support, -, thrice, stateOk, totalOk, supportOk, -, thriceOk, -⟩ :=
    willCurrentTargetBeJustified_eq_ok_true_iff.mp justified
  obtain ⟨target, targetOk⟩ := exists_getCurrentTarget_of_support supportOk
  refine (willNoConflictingCheckpointBeJustified_eq_ok_true_iff targetOk).mpr
    (.inr ⟨state, total, support, thrice, stateOk, totalOk, supportOk, thriceOk, ?_⟩)
  -- Both indicators are only tests of the support against the balance.
  --
  -- So reaching two thirds implies the weaker test, for a nonzero balance increment.
  have above := two_mul_le_three_mul_of_willCurrentTargetBeJustified stateOk totalOk supportOk
    justified
  have least := UInt64.le_iff_toNat_le.mp (le_getTotalBalance (getTotalActiveBalance_ok totalOk))
  have nonzero : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.pos_of_ne_zero fun h => positive (UInt64.toNat_inj.mp (by simpa using h))
  obtain ⟨-, thriceVal⟩ := mulChecked_ok_iff.mp thriceOk
  have three : (3 : Gwei).toNat = 3 := rfl
  refine UInt64.lt_iff_toNat_lt.mpr ?_
  rw [thriceVal, three]
  omega

end Store

end EthLib.Consensus
