module

public import EthLib.Consensus.Proofs.Transition.Totality.ChainHolds
public import EthLib.Consensus.Proofs.Transition.Totality.EffectiveBlock
public import EthLib.Consensus.Proofs.Transition.Totality.ExitsBlock
public import EthLib.Consensus.Proofs.Transition.Totality.RegistryLoadBlock
public import EthLib.Consensus.Proofs.Transition.Totality.ShapeBlock
public import EthLib.Consensus.Proofs.Transition.Totality.SlashedBlock
public import EthLib.Consensus.Proofs.Transition.Totality.SupplyBlock
import EthLib.Consensus.Proofs.Transition.BalanceNotRaisedBlock
import EthLib.Consensus.Proofs.Transition.Totality.SlashValidator

/-!
# Proofs: a bounded block keeps the facts of a chain

A chain keeps bounds that each block may raise by a fixed step, or by what it spends.

The protocol does not cap every amount that a block brings in, such as the Gwei of its deposits.

So a block must stay within stated limits on its body, and the chain within an allowance.

A block that the transition accepts, within the limits, keeps the facts of the chain.

Within the same limits, slashing a validator succeeds at the turn of an attester slashing.

That attester slashing must name at least one validator.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The limits on a block body -/

/-- The most that one block body may carry, in the amounts that the bounds of a chain read. -/
structure BlockLimits where
  /-- The Gwei of the deposits and the deposit requests. -/
  deposits : Nat
  /-- The deposits of the deposit contract, each of which may add a validator. -/
  joins : Nat
  /-- The bound on the rise of the validators plus the pending deposits. -/
  load : Nat
  /-- The validators that the slashings name. -/
  slashings : Nat
  /-- The withdrawal requests. -/
  withdrawals : Nat

/-- A block body within the limits. -/
structure BlockBounded {fork : Fork} (limits : BlockLimits)
    (body : BeaconBlockBody preset fork) : Prop where
  /-- Its deposits and deposit requests bring in at most the limit in Gwei. -/
  deposits : blockDepositAmount body ≤ limits.deposits
  /-- It applies at most the limit of deposits of the deposit contract. -/
  joins : blockDepositCount body ≤ limits.joins
  /-- It raises the validators plus the pending deposits by at most the limit. -/
  load : blockLoadBound body ≤ limits.load
  /-- Its slashings name at most the limit of validators. -/
  slashings : blockSlashingCount body ≤ limits.slashings
  /-- It carries at most the limit of withdrawal requests. -/
  withdrawals : (blockWithdrawalRequests body).length ≤ limits.withdrawals

/-- What a block body spends: its deposits and its load. -/
def blockSpend {fork : Fork} (body : BeaconBlockBody preset fork) : ChainSpend :=
  ⟨blockDepositAmount body, blockLoadBound body⟩

/-- A block step covers the limits on a block body, for a chain within a budget.

The budget bounds the effective balances. -/
structure BlockStep.Covers (preset : Preset) (step : BlockStep) (limits : BlockLimits)
    (start : RunStart) (budget epochs : Nat) : Prop where
  -- The chain spends its deposits and load from the allowance.
  --
  -- The reserve covers one more block within the limits, outside the chain.
  /-- The reserve covers the deposits of one block. -/
  deposits : limits.deposits ≤ step.reserve.deposits
  /-- The reserve covers the load of one block. -/
  load : limits.load ≤ step.reserve.load
  -- A slashing pays at most the slashed effective balance over the quotient, which is at least 512.
  --
  -- The rise of the slashed balances, plus the potential, stays within the top of the potential.
  --
  -- So 511 times the whistleblower rewards is at most that top.
  /-- The whistleblower quotient is at least 512 at every fork. -/
  quotient : ∀ fork, 512 ≤ (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat
  /-- 511 times the whistle bound covers the top of the potential and what one block can slash. -/
  whistle : start.potentialTop preset step budget epochs +
      limits.slashings * preset.largestEffectiveBalance ≤ 511 * step.whistle
  /-- The slashed bound covers the top of the potential, the whistle bound and one block. -/
  slashed : start.potentialTop preset step budget epochs + step.whistle +
      limits.slashings * preset.largestEffectiveBalance ≤ step.slashed
  /-- The effective step covers the new validators, at `MAX_EFFECTIVE_BALANCE` for each deposit.

  From Electra a deposit of a block adds a validator with no effective balance. -/
  effective : limits.joins * preset.MAX_EFFECTIVE_BALANCE.toNat ≤ step.effective
  /-- The supply step covers the bound on what the sync aggregate of a block pays. -/
  supply : syncRewardBound preset budget ≤ step.supply
  -- In an epoch, the blocks pay at most the weight of the flags over 448 for attestations.
  --
  -- That weight is at most a bound for the active validators, plus a share for each that leaves.
  /-- The rewards step covers the bound on the weight of the flags of active validators, over 448.
  -/
  rewards : attestationWeightBound preset budget ≤ 448 * step.rewards
  /-- The departure bound covers a share for each validator at the top of the registry load.

  A validator leaves the active set at most once, and the load bounds the registry. -/
  departures : preset.departureReward * (start.chainTop preset step epochs).load ≤ step.departures
  /-- The cap of one block covers the bound on the weight of the flags at the budget, over 448.

  It is the most that the attestations of one block can pay, which the supply leaves room for. -/
  cap : flagWeightBound preset budget ≤ 448 * step.cap
  /-- The ceiling step covers the exits that a block can start.

  It covers one more epoch, and the exit cost of the registry at the budget.

  That cost reads the load at the most that the chain and one more block reach.

  It also covers the cost of each new validator, and of each withdrawal request at the budget. -/
  ceiling : 1 + budget / preset.EFFECTIVE_BALANCE_INCREMENT.toNat +
      (start.chainTop preset step epochs).load +
      limits.joins *
        (preset.largestEffectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1) +
      limits.withdrawals * (budget / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1) ≤
    step.ceiling

/-- A block step still covers the limits after the blocks spent part of its allowance. -/
theorem BlockStep.Covers.spend {step : BlockStep} {limits : BlockLimits} {start : RunStart}
    {budget epochs : Nat} (covers : step.Covers preset limits start budget epochs)
    {spent : ChainSpend} (within : spent ≤ step.allowance) :
    (step.spend spent).Covers preset limits (start.spend spent) budget epochs :=
  { covers with
    ceiling := (start.chainTop_spend preset step epochs within).symm ▸ covers.ceiling
    departures := (start.chainTop_spend preset step epochs within).symm ▸ covers.departures
    whistle := by rw [RunStart.potentialTop_spend start preset step budget epochs within]
                  exact covers.whistle
    slashed := by rw [RunStart.potentialTop_spend start preset step budget epochs within]
                  exact covers.slashed }

/-- Times 512, the whistleblower rewards for a rise of the slashed balances are at most the rise. -/
private theorem BlockStep.Covers.whistle_le {step : BlockStep} {limits : BlockLimits}
    {start : RunStart} {budget epochs : Nat}
    (covers : step.Covers preset limits start budget epochs) (fork : Fork) (rise : Nat) :
    512 * (rise / (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) ≤ rise := by
  have quotient := covers.quotient fork
  calc 512 * (rise / (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat)
      ≤ (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat *
          (rise / (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) :=
        Nat.mul_le_mul_right _ quotient
    _ ≤ rise := Nat.mul_div_le rise _

/-! ## The signers along the slots -/

/-- The signers hold at most the active balance at the end of each epoch on a run of slots.

The condition reads the state at the end of each epoch, with the roots cached. -/
def SignersAtEnds (config : Config) (checks : SignatureChecks) (forked : ForkedBeaconState preset)
    (count : Nat) : Prop :=
  ∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
    (reached.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
    ∀ cached, processSlot reached.state = .ok cached → SignersWithinActive cached

/-! ## The slots before a block -/

/-- A run of empty slots keeps the facts of a chain, with the same count of blocks.

The epoch of its last slot is at most the first epoch of the chain plus the number of epochs.

At the end of each epoch it crosses, the signers hold at most the active balance. -/
theorem ChainHolds.of_advanceSlotsAcross {start : RunStart} {step : BlockStep}
    {budget epochs lastEpoch startEpoch blocks : Nat}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch) :
    ∀ (count : Nat) {forked next : ForkedBeaconState preset},
      ChainHolds config start step budget startEpoch blocks forked.state →
      (forked.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs →
      SignersAtEnds config checks forked count →
      advanceSlotsAcross config checks count forked = .ok next →
      ChainHolds config start step budget startEpoch blocks next.state
  | 0, forked, next, holds, _, _, computed => by
    simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact holds
  | count + 1, forked, next, holds, within, signers, computed => by
    obtain ⟨reached, reachedOk, rest⟩ := bind_ok_iff.mp computed
    have stepWithin : (forked.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤
        startEpoch + epochs :=
      (Nat.div_le_div_right (by omega)).trans within
    have reachedHolds := ChainHolds.of_advanceSlotAcross conditions fits holds stepWithin
      (signers 0 (Nat.succ_pos _) forked rfl) reachedOk
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp reachedOk
    have reachedSlot : reached.state.slot.toNat = forked.state.slot.toNat + 1 := by
      rw [processUpgrades_slot upgraded]
      exact advanceSlot_slot advancedOk
    -- The rest of the run starts from the state that the slot reaches, one step later.
    have shifted : ∀ {steps after}, advanceSlotsAcross config checks steps reached = .ok after →
        advanceSlotsAcross config checks (steps + 1) forked = .ok after := fun afterOk => by
      simp only [advanceSlotsAcross, reachedOk, bind, Except.bind]
      exact afterOk
    exact ChainHolds.of_advanceSlotsAcross conditions fits count reachedHolds
      (by rwa [reachedSlot, Nat.add_right_comm, Nat.add_assoc])
      (fun steps below after afterOk => signers (steps + 1) (by omega) after (shifted afterOk))
      rest

/-! ## The bounds across one block -/

/-- A run of slots ends that many slots after its first state. -/
theorem advanceSlotsAcross_slot :
    ∀ (count : Nat) {forked next : ForkedBeaconState preset},
      advanceSlotsAcross config checks count forked = .ok next →
      next.state.slot.toNat = forked.state.slot.toNat + count
  | 0, forked, next, computed => by
    simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    rfl
  | count + 1, forked, next, computed => by
    obtain ⟨reached, reachedOk, rest⟩ := bind_ok_iff.mp computed
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp reachedOk
    have reachedSlot : reached.state.slot.toNat = forked.state.slot.toNat + 1 := by
      rw [processUpgrades_slot upgraded]
      exact advanceSlot_slot advancedOk
    rw [advanceSlotsAcross_slot count rest, reachedSlot]
    omega

/-- Each withdrawal request costs at most the cap in increments, plus one. -/
private theorem partialExitCost_le {fork : Fork} (cap : Nat) (body : BeaconBlockBody preset fork) :
    partialExitCost preset cap body ≤ (blockWithdrawalRequests body).length *
      (cap / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1) := by
  unfold partialExitCost
  exact Base.sum_map_le fun request _ =>
    Nat.add_le_add_right (Nat.div_le_div_right (min_le_right _ _)) 1

/-- Within their caps, the validators from a position on cost at most the largest cap each.

The cost counts the largest cap in increments, plus one. -/
private theorem exitCostFrom_le {fork : Fork} {state : BeaconState preset fork}
    (capped : EffectiveBalancesCapped state) (count : Nat) :
    exitCostFrom preset state count ≤ (state.validators.data.size - count) *
      (preset.largestEffectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1) := by
  unfold exitCostFrom
  have bound := Base.sum_map_le (xs := state.validators.data.toList.drop count)
    (f := fun validator =>
      validator.effectiveBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1)
    (high := preset.largestEffectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1)
    fun validator inside => by
      have registered := Array.mem_toList_iff.mp (List.mem_of_mem_drop inside)
      exact Nat.add_le_add_right (Nat.div_le_div_right
        ((UInt64.le_iff_toNat_le.mp (capped validator registered)).trans
          (maxEffectiveBalanceAtFork_le_largestEffectiveBalance preset fork validator))) 1
  simpa only [List.length_drop, Array.length_toList] using bound

/-- A bound that a block or a prefix of it reaches, plus a cost, is at most the next exit ceiling.

The bound plus the cost is at most the ceiling plus one, plus the cost owed before.

It adds a cost of the joined validators and a cost of the withdrawal requests, each within a limit.

The effective balances before are within the budget, and the registry within the load bound.

The next exit ceiling counts one more block, and any spending. -/
private theorem reached_le_ceilingAt {fork : Fork} {start : RunStart} {step : BlockStep}
    {limits : BlockLimits} {budget epochs blocks elapsed paid : Nat}
    {state : BeaconState preset fork}
    (coversCeiling : 1 + budget / preset.EFFECTIVE_BALANCE_INCREMENT.toNat +
      (start.chainTop preset step epochs).load +
      limits.joins *
        (preset.largestEffectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1) +
      limits.withdrawals * (budget / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1) ≤
    step.ceiling)
    (effectiveLe : effectiveBalanceSum state ≤ budget)
    (sizeLoad : state.validators.data.size ≤ (start.afterChain step blocks paid).load)
    {reached cost joined withdrawn : Nat}
    (costLe : reached + cost ≤
      (start.afterChain step blocks paid).ceilingAt preset budget elapsed + 1 +
        exitCost preset state + joined + withdrawn)
    (joinedLe : joined ≤ limits.joins *
      (preset.largestEffectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1))
    (partialLe : withdrawn ≤ limits.withdrawals *
      (budget / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1))
    (spent : ChainSpend) :
    reached + cost ≤
      ((start.afterChain step (blocks + 1) paid).spend spent).ceilingAt preset budget
        elapsed := by
  have loadEq : ((start.afterChain step (blocks + 1) paid).spend spent).load =
      (start.afterChain step blocks paid).load + 2 * spent.load := by
    simp only [RunStart.spend, RunStart.afterChain, RunStart.afterBlocks]
  have ceilingEq : ((start.afterChain step (blocks + 1) paid).spend spent).ceiling =
      (start.afterChain step blocks paid).ceiling + step.ceiling := by
    simp only [RunStart.spend, RunStart.afterChain, RunStart.afterBlocks, Nat.add_mul, Nat.one_mul]
    omega
  -- Blocks do not raise the load bound, which the top raises by the allowance and the reserve.
  have most :
      (start.afterChain step blocks paid).load ≤ (start.chainTop preset step epochs).load := by
    simp only [RunStart.chainTop, RunStart.spend, RunStart.afterChain, RunStart.afterBlocks]
    omega
  have exitCostLe := exitCost_le state
  have divLe : effectiveBalanceSum state / preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
      budget / preset.EFFECTIVE_BALANCE_INCREMENT.toNat := Nat.div_le_div_right effectiveLe
  have exitStepLe : (start.afterChain step blocks paid).exitStep preset budget ≤
      ((start.afterChain step (blocks + 1) paid).spend spent).exitStep preset
        budget := by
    unfold RunStart.exitStep
    omega
  have ceilingLe :
      (start.afterChain step blocks paid).ceilingAt preset budget elapsed + step.ceiling ≤
      ((start.afterChain step (blocks + 1) paid).spend spent).ceilingAt preset budget
        elapsed := by
    have := Nat.mul_le_mul_left elapsed exitStepLe
    unfold RunStart.ceilingAt
    omega
  omega

/-- A block within the limits keeps the bounds of a chain, raised by one more block and its spend.

The step covers the limits, and one more block is within the most blocks of the chain.

What the block spends is within the allowance, and moves into the start. -/
private theorem RunBounded.of_processBlock {fork : Fork} {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    {start : RunStart} {step : BlockStep} {limits : BlockLimits}
    {budget epochs lastEpoch blocks elapsed : Nat}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (covers : step.Covers preset limits start budget epochs)
    (raised : blocks + 1 ≤ preset.chainBlocks epochs)
    (spentLe : blockSpend block.body ≤ step.allowance)
    -- The increment is at most the least balance to activate.
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    -- The withdrawal delay is positive.
    (withdrawable : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (le : elapsed ≤ epochs)
    (holds : RunBounded config (start.afterChain step blocks elapsed) budget elapsed state)
    -- Once the effective balances after the block are within the budget, so is the supply.
    (supplied : effectiveBalanceSum after ≤ budget →
      balanceSum after + pendingDepositSum after ≤
        ((start.afterChain step (blocks + 1) elapsed).spend (blockSpend block.body)).supply +
          elapsed * preset.epochIssuanceBeforeAltair budget)
    -- The slashed balances after the block are within the slashed bound.
    (slashedAfter : slashedBalanceSum after ≤ start.slashed + step.slashed)
    -- The supply, with what the block can pay, is within the budget during the block.
    (capLe : balanceSum state + pendingDepositSum state + blockDepositAmount block.body +
      (slashedBalanceSum after - slashedBalanceSum state) /
        (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat +
      blockRewardCap preset state ≤ budget)
    -- The effective balances after the block are within their caps.
    (shaped : Shaped state) (cappedAfter : EffectiveBalancesCapped after)
    -- The current epoch plus one plus the longest lookahead is at most the exit ceiling.
    (first : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
      (start.afterChain step blocks elapsed).ceilingAt preset budget elapsed)
    (bounded : BlockBounded limits block.body)
    (computed : processBlock config checks engine state block = .ok after) :
    RunBounded config ((start.spend (blockSpend block.body)).afterChain
      (step.spend (blockSpend block.body)) (blocks + 1) elapsed) budget elapsed after := by
  rw [RunStart.spend_afterChain]
  obtain ⟨depositsLe, loadLe⟩ := spentLe
  have reserved : blockSpend block.body ≤ step.allowance + step.reserve :=
    ⟨Nat.le_add_right_of_le depositsLe, Nat.le_add_right_of_le loadLe⟩
  have baseRun := conditions.at (Nat.le_of_succ_le raised) (by omega : elapsed ≤ epochs + 1)
  have raisedRun := conditions.atSpend raised (by omega : elapsed ≤ epochs + 1) reserved
  -- One more block raises the bounds by its step, and its spending moves into the start.
  have supplyEq :
      ((start.afterChain step (blocks + 1) elapsed).spend (blockSpend block.body)).supply =
      (start.afterChain step blocks elapsed).supply + step.supply +
        blockDepositAmount block.body := by
    simp only [RunStart.spend, RunStart.afterChain, RunStart.afterBlocks, blockSpend, Nat.add_mul,
      Nat.one_mul]
    omega
  have effectiveEq :
      ((start.afterChain step (blocks + 1) elapsed).spend (blockSpend block.body)).effective =
      (start.afterChain step blocks elapsed).effective + step.effective := by
    simp only [RunStart.spend, RunStart.afterChain, RunStart.afterBlocks, Nat.add_mul, Nat.one_mul]
    omega
  have loadEq : ((start.afterChain step (blocks + 1) elapsed).spend (blockSpend block.body)).load =
      (start.afterChain step blocks elapsed).load + 2 * blockLoadBound block.body := by
    simp only [RunStart.spend, RunStart.afterChain, RunStart.afterBlocks, blockSpend]
  have positive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
    have := UInt64.toNat_inj.not.mpr baseRun.positive.increment
    simp only [UInt64.toNat_zero] at this
    omega
  have increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT := UInt64.lt_iff_toNat_lt.mpr positive
  have capped := shaped.capped
  have effectiveLe := holds.effective_le baseRun le
  -- The effective balances rise by at most `MAX_EFFECTIVE_BALANCE` for each new validator.
  --
  -- They also rise by at most the deposits, which the supply bound counts in full.
  have sizeLe := processBlock_validators_size_le computed
  have joinsLe := bounded.joins
  have effectiveAfter := processBlock_effectiveBalanceSum_le computed
  have depositedAfter := processBlock_effectiveBalanceSum_le_deposits computed
  have risen : (after.validators.data.size - state.validators.data.size) *
      preset.MAX_EFFECTIVE_BALANCE.toNat ≤ step.effective :=
    (Nat.mul_le_mul_right _ (by omega)).trans covers.effective
  have effectiveField : effectiveBalanceSum after ≤
        ((start.afterChain step (blocks + 1) elapsed).spend (blockSpend block.body)).effective ∨
      effectiveBalanceSum after *
          (preset.HYSTERESIS_QUOTIENT.toNat - preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat) ≤
        (((start.afterChain step (blocks + 1) elapsed).spend (blockSpend block.body)).supply +
          elapsed * preset.epochIssuanceBeforeAltair budget) *
          preset.HYSTERESIS_QUOTIENT.toNat := by
    rcases holds.effective with low | ratio
    · left
      omega
    · right
      rw [supplyEq]
      calc effectiveBalanceSum after *
            (preset.HYSTERESIS_QUOTIENT.toNat - preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat)
          ≤ (effectiveBalanceSum state + blockDepositAmount block.body) *
            (preset.HYSTERESIS_QUOTIENT.toNat - preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat) :=
            Nat.mul_le_mul_right _ depositedAfter
        _ ≤ ((start.afterChain step blocks elapsed).supply +
              elapsed * preset.epochIssuanceBeforeAltair budget) *
            preset.HYSTERESIS_QUOTIENT.toNat +
              blockDepositAmount block.body * preset.HYSTERESIS_QUOTIENT.toNat := by
            rw [Nat.add_mul]
            exact Nat.add_le_add ratio (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
        _ ≤ _ := by
            rw [← Nat.add_mul]
            exact Nat.mul_le_mul_right _ (by omega)
  have effectiveAfterLe := raisedRun.effective_le_budget le effectiveField
  -- The registry load rises by at most the load of the block, counted twice before Electra.
  have loadAfter := processBlock_registryLoad_le computed
  have factorLe : registryLoadFactor fork ≤ 2 := by
    unfold registryLoadFactor
    split <;> omega
  have loadField : registryLoadFactor fork * registryLoad after ≤
      ((start.afterChain step (blocks + 1) elapsed).spend (blockSpend block.body)).load := by
    have weighted := Nat.mul_le_mul_left (registryLoadFactor fork) loadAfter
    rw [Nat.mul_add] at weighted
    have doubled := Nat.mul_le_mul_right (blockLoadBound block.body) factorLe
    have := holds.load
    omega
  -- The exits that the block starts fit in the ceiling, raised by its step.
  have sizeLoad : state.validators.data.size ≤ (start.afterChain step blocks elapsed).load :=
    (Nat.le_add_right _ _).trans
      ((Nat.le_mul_of_pos_left _ (one_le_registryLoadFactor fork)).trans holds.load)
  obtain ⟨reached, costLe, -, exitsLe, queuesLe⟩ := processBlock_exits computed increment
    baseRun.minimum baseRun.maximum activationIncrement withdrawable
    (ceiling := (start.afterChain step blocks elapsed).ceilingAt preset budget elapsed + 1)
    (by omega)
    (fun validator member set => (holds.exits validator member set).trans (Nat.le_succ _))
    (fun electra => ⟨holds.queue electra, (holds.consolidations electra).trans (Nat.le_succ _)⟩)
    (cap := budget) capLe
  have fromLe := exitCostFrom_le cappedAfter state.validators.data.size
  have partialLe := partialExitCost_le budget block.body
  have joinsCost : (after.validators.data.size - state.validators.data.size) *
        (preset.largestEffectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1) ≤
      limits.joins *
        (preset.largestEffectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have withdrawalsCost : (blockWithdrawalRequests block.body).length *
        (budget / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1) ≤
      limits.withdrawals * (budget / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1) :=
    Nat.mul_le_mul_right _ bounded.withdrawals
  have reachedLe : reached ≤ ((start.afterChain step (blocks + 1) elapsed).spend
      (blockSpend block.body)).ceilingAt preset budget elapsed :=
    Nat.le_of_add_right_le (reached_le_ceilingAt covers.ceiling effectiveLe sizeLoad costLe
      (fromLe.trans joinsCost) (partialLe.trans withdrawalsCost) _)
  have kept := processBlock_blockKept computed
  refine ⟨?_, effectiveField, loadField, ?_, fun validator member set =>
    (exitsLe validator member set).trans reachedLe,
    fun electra => ((queuesLe electra).1.trans reachedLe).trans (Nat.le_succ _),
    fun electra => (queuesLe electra).2.trans reachedLe, ?_, ?_, ?_, ?_, ?_⟩
  · exact supplied effectiveAfterLe
  · -- A block keeps each inactivity score or sets it to zero.
    intro altair score member
    obtain ⟨index, found⟩ := Array.mem_iff_getElem?.mp member
    rcases kept.scores altair index with same | zero
    · rw [same] at found
      exact holds.scores altair score (Array.mem_of_getElem? found)
    · rw [zero, Option.some.injEq] at found
      subst found
      simp
  · rw [kept.roots]
    exact holds.roots
  · intro capella
    rw [kept.summaries]
    exact holds.summaries capella
  · intro electra
    rw [kept.depositCarry]
    exact holds.depositChurn electra
  · intro electra
    have churned := processBlock_exitBalanceToConsume_le computed increment baseRun.minimum
      baseRun.maximum activationIncrement withdrawable electra
    have ceilingChurn : exitChurnCeiling config after ≤ exitChurnBound preset config budget := by
      unfold exitChurnCeiling exitChurnBound
      omega
    exact churned.trans (max_le (holds.exitChurn electra)
      (ceilingChurn.trans (le_max_right _ _)))
  · exact slashedAfter

/-- A block keeps what the slashings of a chain charged, with one more block and its spend.

The whistleblower rewards rise by those of the block, and the slashed balances by their rise.

Beyond deposits, whistleblower and sync rewards, it pays at most the flag weight rise over 448.

That weight is read at a base reward per increment that the block keeps.

The weight after the block is within its cap, so the cap stays.

The cap is the rewards of one epoch plus the shares of those that leave now, times 448. -/
private theorem ChainCharge.of_processBlock {fork : Fork} {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    {start : RunStart} {step : BlockStep} {limits : BlockLimits}
    {budget epochs startEpoch blocks whistled raised : Nat}
    (covers : step.Covers preset limits start budget epochs)
    -- The budget covers one increment and the effective balances before and after the block.
    (budgeted : max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) ≤ budget)
    (budgetedAfter : effectiveBalanceSum after ≤ budget)
    -- The state has its shape, the caps of the preset are in order, and slashed validators exit.
    (shaped : Shaped state) (caps : CapOrder preset) (exiting : SlashedExitAssigned state)
    (withdrawable : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (charge : ChainCharge start step budget startEpoch blocks state whistled raised)
    -- After the block, flags are set only at active validators, and effective balances capped.
    (flagsAfter : FlagsActive after) (cappedAfter : EffectiveBalancesCapped after)
    (computed : processBlock config checks engine state block = .ok after) :
    ChainCharge (start.spend (blockSpend block.body)) (step.spend (blockSpend block.body)) budget
      startEpoch (blocks + 1) after
      (whistled + (slashedBalanceSum after - slashedBalanceSum state) /
        (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat)
      (raised + (slashedBalanceSum after - slashedBalanceSum state)) := by
  have epochEq : getCurrentEpoch after = getCurrentEpoch state := by
    unfold getCurrentEpoch
    rw [(frame_processBlock computed).slot]
  have perIncrement := processBlock_blockPerIncrement computed
  have mono := processBlock_slashedBalanceSum_mono computed
  have supplied := processBlock_supply_le computed
  have potential := processBlock_supplyPotential_le shaped.balancesMatch shaped.capped caps exiting
    withdrawable computed
  rw [supplyPotential_eq_shared, supplyPotential_eq_shared] at potential
  -- The sync rewards are within the supply step.
  have syncLe := (syncRewardCap_le budgeted).trans covers.supply
  -- The block keeps activity, so who left the active set, and who leaves now, stay.
  have kept := activeKept_processBlock computed
  have fixedLe := UInt64.le_iff_toNat_le.mp (getCurrentEpoch_le_activityFixedEpoch state)
  have departed := departedSince_of_activeKept kept (congrArg UInt64.toNat epochEq) fixedLe
    startEpoch
  have departing := departingAt_of_activeKept kept (epoch := (getCurrentEpoch state).toNat)
    fixedLe
  -- The weight does not fall in the block.
  --
  -- After it, the weight is within the rewards of one epoch and the shares leaving, times 448.
  have rise := processBlock_flagRewardWeight_le computed
  have weightAfter := flagRewardWeight_le_departing flagsAfter cappedAfter
    (max_le ((le_max_left _ _).trans budgeted) budgetedAfter)
  rw [perIncrement, epochEq, departing] at weightAfter
  have rewardsLe := covers.rewards
  have shareLe : preset.departureWeight ≤ 448 * preset.departureReward := by
    unfold Preset.departureReward
    omega
  have sharesLe := Nat.mul_le_mul_right (departingAt state (getCurrentEpoch state).toNat) shareLe
  rw [Nat.mul_assoc] at sharesLe
  have share := Nat.div_mul_le_self
    (flagRewardWeight preset (blockPerIncrement preset state) after -
      flagRewardWeight preset (blockPerIncrement preset state) state) 448
  have cappedBefore := Nat.min_le_left
    (flagRewardWeight preset (blockPerIncrement preset state) state)
    (448 * (step.rewards +
      preset.departureReward * departingAt state (getCurrentEpoch state).toNat))
  have weightCapped : min (flagRewardWeight preset (blockPerIncrement preset state) after)
      (448 * (step.rewards +
        preset.departureReward * departingAt state (getCurrentEpoch state).toNat)) =
      flagRewardWeight preset (blockPerIncrement preset state) after :=
    Nat.min_eq_left (by omega)
  -- A slashing pays at most the rise of the slashed balances over 512.
  have whistle := covers.whistle_le fork (slashedBalanceSum after - slashedBalanceSum state)
  have supplyBefore := charge.supply
  have potentialBefore := charge.potential
  have slashedBefore := charge.slashed
  have quotient := charge.quotient
  have supplyEq : ((start.spend (blockSpend block.body)).afterBlocks
        (step.spend (blockSpend block.body)) (blocks + 1)).supply =
      (start.afterBlocks step blocks).supply + step.supply + blockDepositAmount block.body := by
    simp only [RunStart.spend, RunStart.afterBlocks, BlockStep.spend, blockSpend, Nat.add_mul,
      Nat.one_mul]
    omega
  have spentSlashed : (start.spend (blockSpend block.body)).slashed = start.slashed := rfl
  have spentRewards : (step.spend (blockSpend block.body)).rewards = step.rewards := rfl
  refine ⟨by omega, by omega, ?_, ?_⟩
  · simp only [epochEq, perIncrement, supplyEq, departed, departing, weightCapped, spentRewards]
    clear potentialBefore potential
    omega
  · simp only [epochEq, perIncrement, supplyEq, departed, departing, weightCapped, spentRewards]
    clear supplyBefore supplied
    omega

/-- The shares of the validators that left the active set, or leave now, fit the departure bound.
-/
private theorem departed_le_departures {fork : Fork} {start : RunStart} {step : BlockStep}
    {limits : BlockLimits} {budget epochs blocks elapsed counted first : Nat}
    {state : BeaconState preset fork}
    (covers : step.Covers preset limits start budget epochs)
    (holds : RunBounded config (start.afterChain step blocks elapsed) budget counted state) :
    preset.departureReward *
      (departedSince state first + departingAt state (getCurrentEpoch state).toNat) ≤
        step.departures := by
  have size := departedSince_add_departingAt_le_size state first
  have sizeLoad := holds.size_le
  -- Blocks do not raise the load bound, which the top raises by the allowance and the reserve.
  have most :
      (start.afterChain step blocks elapsed).load ≤ (start.chainTop preset step epochs).load := by
    simp only [RunStart.chainTop, RunStart.spend, RunStart.afterChain, RunStart.afterBlocks]
    omega
  exact (Nat.mul_le_mul_left _ (size.trans (sizeLoad.trans most))).trans covers.departures

/-- A count of blocks that fits the slots since the first epoch fits the epochs of a chain.

The slot is within those epochs. -/
private theorem le_chainBlocks_of_counted {epochs startEpoch blocks slot : Nat}
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (counted : blocks ≤ slot + 1 - startEpoch * preset.SLOTS_PER_EPOCH.toNat)
    (within : slot / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs) :
    blocks ≤ preset.chainBlocks epochs := by
  have below := (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_of_le within)
  have split : (startEpoch + epochs + 1) * preset.SLOTS_PER_EPOCH.toNat =
      startEpoch * preset.SLOTS_PER_EPOCH.toNat + preset.chainBlocks epochs := by
    unfold Preset.chainBlocks
    rw [Nat.add_assoc, Nat.add_mul]
  rw [Nat.succ_eq_add_one, split] at below
  omega

/-- One more block after the slots that lead to it fits the count of a chain.

It also fits within the most blocks of the chain's epochs. -/
private theorem raised_of_slots {fork : Fork} {epochs startEpoch blocks slot : Nat}
    {forked : ForkedBeaconState preset} {advanced : BeaconState preset fork}
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (countedBefore :
      blocks ≤ forked.state.slot.toNat + 1 - startEpoch * preset.SLOTS_PER_EPOCH.toNat)
    (started : startEpoch ≤ (getCurrentEpoch advanced).toNat)
    (advancedSlot : advanced.slot.toNat = slot) (later : forked.state.slot.toNat < slot)
    (within : slot / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs) :
    blocks + 1 ≤ slot + 1 - startEpoch * preset.SLOTS_PER_EPOCH.toNat ∧
      blocks + 1 ≤ preset.chainBlocks epochs := by
  have startSlot : startEpoch * preset.SLOTS_PER_EPOCH.toNat ≤ slot := by
    have epochLe := started
    rw [getCurrentEpoch_toNat, advancedSlot] at epochLe
    exact (Nat.le_div_iff_mul_le positive).mp epochLe
  have counted : blocks + 1 ≤ slot + 1 - startEpoch * preset.SLOTS_PER_EPOCH.toNat := by
    omega
  exact ⟨counted, le_chainBlocks_of_counted positive counted within⟩

/-! ## One block -/

/-- A block that the transition accepts follows the slots that lead to its own slot.

The slots reach a state at the slot of the block, which the block then processes.

The slot of the block is after the slot of the state before it. -/
theorem stateTransitionAcross_advanced {fork : Fork} {engine : ExecutionEngine preset fork}
    {forked : ForkedBeaconState preset} {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool} {after : BeaconState preset fork}
    (computed :
      stateTransitionAcross config checks engine forked signed validateResult = .ok after) :
    ∃ advanced, forked.state.slot.toNat < signed.message.slot.toNat ∧
      advanceSlotsAcross config checks (signed.message.slot.toNat - forked.state.slot.toNat)
        forked = .ok ⟨fork, advanced⟩ ∧
      advanced.slot.toNat = signed.message.slot.toNat ∧
      processBlock config checks engine advanced signed.message = .ok after := by
  obtain ⟨advanced, slotsOk, applied⟩ := stateTransitionAcross_ok computed
  obtain ⟨run, rfl⟩ := applySignedBlock_steps applied
  have blockOk := run.processedOk
  simp only [processSlotsAcross, bind_ok_iff, ensure_ok_iff] at slotsOk
  obtain ⟨_, later, advancedOk⟩ := slotsOk
  have laterNat := UInt64.lt_iff_toNat_lt.mp later
  refine ⟨advanced, laterNat, advancedOk, ?_, blockOk⟩
  have := advanceSlotsAcross_slot _ advancedOk
  dsimp only at this
  omega

/-- A block that the transition accepts lands after the state before it, at its own slot. -/
theorem stateTransitionAcross_slot {fork : Fork} {engine : ExecutionEngine preset fork}
    {forked : ForkedBeaconState preset} {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool} {after : BeaconState preset fork}
    (computed :
      stateTransitionAcross config checks engine forked signed validateResult = .ok after) :
    forked.state.slot.toNat < signed.message.slot.toNat ∧
      after.slot.toNat = signed.message.slot.toNat := by
  obtain ⟨advanced, later, _, advancedSlot, blockOk⟩ := stateTransitionAcross_advanced computed
  rw [(frame_processBlock blockOk).slot]
  exact ⟨later, advancedSlot⟩

/-- A block within the limits keeps the facts of a chain, on a state at the slot of the block.

The facts hold at that state with some count of blocks, and after the block with one more.

One more block fits the slots since the first epoch of the chain.

What the block spends is within the allowance, and moves from the allowance into the start.

The step covers the limits, and the slot of the state is within the epochs of the chain. -/
theorem ChainHolds.of_processBlock {fork : Fork} {engine : ExecutionEngine preset fork}
    {start : RunStart} {step : BlockStep} {limits : BlockLimits}
    {budget epochs lastEpoch startEpoch blocks : Nat}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch)
    (covers : step.Covers preset limits start budget epochs)
    -- The least inclusion delay and the withdrawal delay are positive.
    (inclusion : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    (withdrawable : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The increment is at most the least balance to activate.
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    (holds : ChainHolds config start step budget startEpoch blocks state)
    (bounded : BlockBounded limits block.body)
    (spentLe : blockSpend block.body ≤ step.allowance)
    (within : state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- Assume that one more block fits the slots since the first epoch of the chain.
    (counted : blocks + 1 ≤ state.slot.toNat + 1 - startEpoch * preset.SLOTS_PER_EPOCH.toNat)
    (blockOk : processBlock config checks engine state block = .ok after) :
    ChainHolds config (start.spend (blockSpend block.body))
      (step.spend (blockSpend block.body)) budget startEpoch (blocks + 1) after := by
  -- The block keeps the slot, so the epoch too.
  have afterSlot : after.slot = state.slot := (frame_processBlock blockOk).slot
  have epochEq : getCurrentEpoch after = getCurrentEpoch state := by
    unfold getCurrentEpoch
    rw [afterSlot]
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    have := conditions.run.slots
    omega
  have started := holds.started
  have stateEpoch : (getCurrentEpoch state).toNat ≤ startEpoch + epochs := by
    rw [getCurrentEpoch_toNat]
    exact within
  -- The count with the block fits the most blocks of the chain's epochs.
  have raised := le_chainBlocks_of_counted positive counted within
  have countedAfter : blocks + 1 ≤
      after.slot.toNat + 1 - startEpoch * preset.SLOTS_PER_EPOCH.toNat := by
    rw [afterSlot]
    exact counted
  have le : (getCurrentEpoch state).toNat - startEpoch ≤ epochs := by omega
  have baseRun := conditions.at (elapsed := (getCurrentEpoch state).toNat - startEpoch)
    (Nat.le_of_succ_le raised) (by omega)
  have shaped := processBlock_shaped conditions.run.caps.compounding blockOk holds.shaped
  have budgeted : max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) ≤
      budget :=
    max_le ((le_max_left _ _).trans baseRun.effectiveStart)
      (holds.bounded.effective_le baseRun le)
  -- What the slashings charged so far stays within the top of the potential.
  obtain ⟨whistled, raised', charge⟩ := holds.charged
  have departed := departed_le_departures (first := startEpoch) covers holds.bounded
  have top := charge.le_top (Nat.le_of_succ_le raised) le departed
  rw [Nat.mul_add] at departed
  -- The block keeps activity, so who left the active set, and who leaves now, stay.
  have kept := activeKept_processBlock blockOk
  have fixedLe := UInt64.le_iff_toNat_le.mp (getCurrentEpoch_le_activityFixedEpoch state)
  have departedAfter := departedSince_of_activeKept kept (congrArg UInt64.toNat epochEq) fixedLe
    startEpoch
  have departingAfter := departingAt_of_activeKept kept
    (epoch := (getCurrentEpoch state).toNat) fixedLe
  -- The block raises the slashed balances by at most the largest cap of each named validator.
  have slashedLe := processBlock_slashedBalanceSum_le_count holds.shaped.capped blockOk
  have mono := processBlock_slashedBalanceSum_mono blockOk
  have names := Nat.mul_le_mul_right preset.largestEffectiveBalance bounded.slashings
  have whistle := covers.whistle_le fork (slashedBalanceSum after - slashedBalanceSum state)
  have whistleCover := covers.whistle
  have slashedCover := covers.slashed
  -- So the whistleblower rewards and the rise of the slashed balances stay within their bounds.
  have whistledLe : whistled + (slashedBalanceSum after - slashedBalanceSum state) /
      (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat ≤ step.whistle := by
    omega
  have raisedLe : raised' + (slashedBalanceSum after - slashedBalanceSum state) ≤
      step.slashed := by
    omega
  -- After the block, flags are set only at active validators, and effective balances capped.
  have flagsAfter := holds.flagged.of_processBlock blockOk
  have chargeOf := fun budgetedAfter => ChainCharge.of_processBlock covers budgeted budgetedAfter
    holds.shaped conditions.run.caps holds.exiting withdrawable charge flagsAfter
    shaped.capped blockOk
  -- The supply with what the block can pay fits in the budget, with the rewards of one more epoch.
  obtain ⟨depositsLe, loadLe⟩ := spentLe
  have reserved : blockSpend block.body ≤ step.allowance + step.reserve :=
    ⟨Nat.le_add_right_of_le depositsLe, Nat.le_add_right_of_le loadLe⟩
  have capRun := conditions.atSpend raised
    (by omega : (getCurrentEpoch state).toNat - startEpoch + 1 ≤ epochs + 1) reserved
  have raisedRun := conditions.atSpend raised
    (by omega : (getCurrentEpoch state).toNat - startEpoch ≤ epochs + 1) reserved
  have capBudget := capRun.supply_le_budget
  have rewardLe := blockRewardCap_le budgeted
  have flagsShare : flagWeightBound preset budget / 448 ≤ step.cap :=
    Nat.div_le_of_le_mul (by have := covers.cap; omega)
  have coversSupply := covers.supply
  have supplyBefore := charge.supply
  have capped := Nat.min_le_right
    (flagRewardWeight preset (blockPerIncrement preset state) state)
    (448 * (step.rewards +
      preset.departureReward * departingAt state (getCurrentEpoch state).toNat))
  have issuanceLe := Nat.mul_le_mul_right (preset.epochIssuanceBeforeAltair budget) le
  have split := Nat.mul_add ((getCurrentEpoch state).toNat - startEpoch) step.rewards
    (preset.epochIssuanceBeforeAltair budget)
  have succ := Nat.succ_mul ((getCurrentEpoch state).toNat - startEpoch) step.rewards
  have succ' := Nat.succ_mul ((getCurrentEpoch state).toNat - startEpoch + 1) step.rewards
  simp only [RunStart.spend, RunStart.afterChain, RunStart.afterBlocks, blockSpend, Nat.add_mul,
    Nat.one_mul] at capBudget supplyBefore
  have afterBounded := RunBounded.of_processBlock conditions covers raised ⟨depositsLe, loadLe⟩
    activationIncrement withdrawable le holds.bounded
    (fun budgetedAfter => by
      have supplyAfter := (chargeOf budgetedAfter).supply
      simp only [RunStart.spend, RunStart.afterChain, RunStart.afterBlocks, BlockStep.spend,
        blockSpend, Nat.add_mul, Nat.one_mul] at supplyAfter ⊢
      rw [epochEq, departedAfter, departingAfter] at supplyAfter
      have cappedAfter := Nat.min_le_right
        (flagRewardWeight preset (blockPerIncrement preset after) after)
        (448 * (step.rewards +
          preset.departureReward * departingAt state (getCurrentEpoch state).toNat))
      omega)
    (by have := charge.slashed; omega) (by omega) holds.shaped shaped.capped
    (baseRun.first_le_ceilingAt fits started) bounded blockOk
  -- Spending before the blocks is spending after them, so the raised conditions apply.
  rw [← RunStart.spend_afterChain] at raisedRun
  have budgetedAfter := afterBounded.effective_le raisedRun le
  have pending := processBlock_pending inclusion conditions.run.apart holds.wellFormed
    holds.resolved holds.voted holds.early blockOk
  refine ⟨by rw [epochEq]; exact started, (frame_processBlock blockOk).invariant holds.invariant,
    shaped, pending.1, pending.2.1, pending.2.2.2, pending.2.2.1, countedAfter, ?_,
    ⟨_, _, chargeOf budgetedAfter⟩,
    (Internal.CapStep.processBlock conditions.run.caps blockOk).slashed_exit_assigned withdrawable
      holds.exiting, holds.queued.processBlock withdrawable blockOk,
    flagsAfter⟩
  rw [epochEq]
  exact afterBounded

/-- A block within the limits that the transition accepts keeps the facts of a chain.

The facts hold at the state before the slots that lead to the block, with some count of blocks.

They then hold after the block, with one more block.

What the block spends is within the allowance, and moves from the allowance into the start.

The step covers the limits, and the slot of the block is within the epochs of the chain. -/
theorem ChainHolds.of_stateTransitionAcross {fork : Fork} {engine : ExecutionEngine preset fork}
    {start : RunStart} {step : BlockStep} {limits : BlockLimits}
    {budget epochs lastEpoch startEpoch blocks : Nat}
    {forked : ForkedBeaconState preset} {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool} {after : BeaconState preset fork}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch)
    (covers : step.Covers preset limits start budget epochs)
    -- The least inclusion delay and the withdrawal delay are positive.
    (inclusion : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    (withdrawable : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The increment is at most the least balance to activate.
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    (bounded : BlockBounded limits signed.message.body)
    (spentLe : blockSpend signed.message.body ≤ step.allowance)
    (within : signed.message.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- At the end of each epoch before the block, the signers hold at most the active balance.
    (signers : SignersAtEnds config checks forked
      (signed.message.slot.toNat - forked.state.slot.toNat))
    (computed :
      stateTransitionAcross config checks engine forked signed validateResult = .ok after) :
    ChainHolds config (start.spend (blockSpend signed.message.body))
      (step.spend (blockSpend signed.message.body)) budget startEpoch (blocks + 1) after := by
  obtain ⟨advanced, later, advancedOk, advancedSlot, blockOk⟩ :=
    stateTransitionAcross_advanced computed
  -- The slots before the block keep the facts, with the same count of blocks.
  have advancedHolds : ChainHolds config start step budget startEpoch blocks advanced :=
    ChainHolds.of_advanceSlotsAcross conditions fits _ holds
      (by rwa [Nat.add_sub_cancel' later.le]) signers advancedOk
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    have := conditions.run.slots
    omega
  -- The block lands in a later slot than the state before the slots, so it fits the count.
  obtain ⟨counted, -⟩ :=
    raised_of_slots positive holds.counted advancedHolds.started advancedSlot later within
  exact ChainHolds.of_processBlock conditions fits covers inclusion withdrawable
    activationIncrement advancedHolds bounded spentLe (by rw [advancedSlot]; exact within)
    (by rw [advancedSlot]; exact counted) blockOk

/-! ## One slashing in a block -/

/-- Take the state a block reaches after its proposer slashings and first `j` attester slashings.

No attester slashing needs to exist at position `j`.

When the mixes span more than the seed lookahead plus two, the proposer read there is the block's.

When the balances there match the registry, that proposer's index is inside the balances. -/
private theorem slashingTurn_proposer
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {fork : Fork} {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {advanced turn : BeaconState preset fork} {j : Nat}
    (turned : SlashingTurn config checks engine advanced block j turn)
    (balancesMatch : BalancesMatch turn) :
    getBeaconProposerIndex turn = .ok block.proposerIndex ∧
      block.proposerIndex.toNat < turn.balances.data.size := by
  obtain ⟨input, started, frameKept, -, proposerKept⟩ := slashingTurn_kept turned
  obtain ⟨run, rfl⟩ := started.exists_run
  have headerOk := run.headedOk
  obtain ⟨-, -, -, -, _, proposerFound, -⟩ := processBlockHeader_checks headerOk
  have growsExecuted : run.headed.validators.data.size ≤ run.executed.validators.data.size := by
    by_cases bellatrix : .bellatrix ≤ fork
    · exact (frame_processBlockExecution (run.executedOk bellatrix)).registryGrows
    -- Before Bellatrix the execution part is skipped.
    · exact Nat.le_of_eq (by rw [run.executedBefore (Nat.lt_of_not_le bellatrix)])
  have growsInput : run.revealed.validators.data.size ≤ run.result.validators.data.size := by
    by_cases early : fork < .hegota
    · exact (frame_processEth1Data (run.votedOk early)).registryGrows
    -- From Heze the vote is skipped.
    · exact Nat.le_of_eq (by
        rw [StateBeforeOperationsRun.result, run.votedSkipped (Nat.le_of_not_lt early)])
  have proposerRegistered : block.proposerIndex.toNat < turn.validators.data.size :=
    Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp proposerFound)).1
      ((frame_processBlockHeader headerOk).registryGrows.trans <| growsExecuted.trans <|
        (frame_processRandao run.revealedOk).registryGrows.trans <| growsInput.trans
          frameKept.registryGrows)
  refine ⟨?_, by rw [balancesMatch]; exact proposerRegistered⟩
  rw [proposerKept]
  exact (operationsInput_proposer apart started).1

/-- Take the state a block reaches after its proposer slashings and first `j` attester slashings.

The conditions of the chain hold, and one more block fits its count.

Then three bounds hold for a validator in the registry at the turn, and one for `advanced`:

- The slashed balance of the current epoch, if read, plus the effective balance is below `2^64`.
- From Altair, the whistleblower reward times the proposer weight is below `2^64`.
- Each balance at the turn plus the effective balance of the validator is below `2^64`.
- The sum of the balances at `advanced` is within the budget. -/
private theorem slashingTurn_balanceRoom {start : RunStart} {step : BlockStep}
    {limits : BlockLimits} {budget epochs lastEpoch startEpoch blocks : Nat}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (covers : step.Covers preset limits start budget epochs)
    {fork : Fork} {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {advanced turn : BeaconState preset fork} {j : Nat}
    -- The facts of the chain hold at `advanced`, after advancing the slots and before the block.
    (advancedHolds : ChainHolds config start step budget startEpoch blocks advanced)
    (raised : blocks + 1 ≤ preset.chainBlocks epochs)
    -- The epoch of `advanced` is within the epochs of the chain.
    (le : (getCurrentEpoch advanced).toNat - startEpoch ≤ epochs)
    (turned : SlashingTurn config checks engine advanced block j turn)
    -- The slashing count and the deposits of the block are within the limits.
    --
    -- The reserve of the step covers those limits.
    (counted : blockSlashingCount block.body ≤ limits.slashings)
    (deposits : blockDepositAmount block.body ≤ limits.deposits)
    {slashing : AttesterSlashing preset fork}
    (atJ : block.body.attesterSlashings.data.toList[j]? = some slashing)
    -- The attester slashing at position `j` has at least one index in its first attestation.
    (named : 1 ≤ slashing.attestation1.attestingIndices.data.size)
    {index : ValidatorIndex} {validator : Validator}
    (found : turn.validators.data[index.toNat]? = some validator) :
    -- The slashed balance of the epoch has room for the effective balance of the validator.
    (∀ amount, readCircular turn.slashings.elements (getCurrentEpoch turn) = .ok amount →
      amount.toNat + validator.effectiveBalance.toNat < 2 ^ 64) ∧
    -- From Altair, the whistleblower reward fits with the proposer weight.
    (.altair ≤ fork → (validator.effectiveBalance /
      (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT).toNat * PROPOSER_WEIGHT.toNat <
        2 ^ 64) ∧
    -- Each balance at the turn has room for it.
    (∀ (position : Nat) (balance : Gwei), turn.balances.data[position]? = some balance →
      balance.toNat + validator.effectiveBalance.toNat < 2 ^ 64) ∧
    -- The balances at `advanced` fit the budget.
    balanceSum advanced ≤ budget := by
  have baseRun := conditions.at (elapsed := (getCurrentEpoch advanced).toNat - startEpoch)
    (Nat.le_of_succ_le raised) (by omega)
  -- The block spends at most the reserve, which the conditions of the chain cover.
  have raisedRun := conditions.atSpend (elapsed := (getCurrentEpoch advanced).toNat - startEpoch)
    raised (by omega) (spent := step.reserve) ⟨Nat.le_add_left _ _, Nat.le_add_left _ _⟩
  have runBounded := advancedHolds.bounded
  -- The steps before the slashing keep the registry size and the effective balances.
  obtain ⟨sizeTurn, effectiveTurn, slashedTurn⟩ :=
    slashingTurn_slashed_le advancedHolds.shaped.capped turned
  have supplyTurn := slashingTurn_supply_le turned
  -- The validator keeps its effective balance, within the largest cap and the budget.
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have insideAdvanced : index.toNat < advanced.validators.data.size := sizeTurn ▸ inside
  have effectiveSame := effectiveTurn index.toNat insideAdvanced
  simp only [effectiveAt, found, Array.getElem?_eq_getElem insideAdvanced, Option.map_some,
    Option.getD_some] at effectiveSame
  have capLe : validator.effectiveBalance.toNat ≤ preset.largestEffectiveBalance :=
    effectiveSame.trans_le ((UInt64.le_iff_toNat_le.mp (advancedHolds.shaped.capped _
      (Array.getElem_mem insideAdvanced))).trans
        (maxEffectiveBalanceAtFork_le_largestEffectiveBalance preset fork _))
  have sumTurn : effectiveBalanceSum turn = effectiveBalanceSum advanced :=
    effectiveBalanceSum_eq_of_effectiveKept sizeTurn effectiveTurn
  have effectiveLe := runBounded.effective_le baseRun le
  have validatorLe : validator.effectiveBalance.toNat ≤ budget :=
    (effectiveBalance_le_effectiveBalanceSum (Array.mem_of_getElem? found)).trans
      (sumTurn ▸ effectiveLe)
  have tripled := baseRun.tripled
  -- The slashing at the turn supplies one name of the limit.
  have entry : ((block.body.attesterSlashings.data.toList.take j).map fun slashing =>
        slashing.attestation1.attestingIndices.data.size).sum +
      slashing.attestation1.attestingIndices.data.size ≤
        (block.body.attesterSlashings.data.toList.map fun slashing =>
          slashing.attestation1.attestingIndices.data.size).sum := by
    rw [List.map_take]
    generalize names : (block.body.attesterSlashings.data.toList.map fun slashing =>
      slashing.attestation1.attestingIndices.data.size) = sizes
    have atSizes : sizes[j]? = some slashing.attestation1.attestingIndices.data.size := by
      rw [← names, List.getElem?_map, atJ]
      rfl
    have split : sizes.take (j + 1) =
        sizes.take j ++ [slashing.attestation1.attestingIndices.data.size] := by
      rw [List.take_add_one, atSizes]
      rfl
    have whole : (sizes.take (j + 1)).sum ≤ sizes.sum := by
      conv_rhs => rw [← List.take_append_drop (j + 1) sizes]
      rw [List.sum_append]
      omega
    rw [split, List.sum_append, List.sum_singleton] at whole
    exact whole
  unfold blockSlashingCount at counted
  generalize names : block.body.proposerSlashings.data.size +
    ((block.body.attesterSlashings.data.toList.take j).map fun slashing =>
      slashing.attestation1.attestingIndices.data.size).sum = before at slashedTurn
  have oneName : before + 1 ≤ limits.slashings := by
    omega
  have namesCap : before * preset.largestEffectiveBalance + preset.largestEffectiveBalance ≤
      limits.slashings * preset.largestEffectiveBalance := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ oneName
  -- What the slashings charged before the block stays within the top of the potential.
  obtain ⟨whistled, raised', charge⟩ := advancedHolds.charged
  have departed := departed_le_departures (first := startEpoch) covers runBounded
  have top := charge.le_top (Nat.le_of_succ_le raised) le departed
  rw [Nat.mul_add] at departed
  have slashedBefore := charge.slashed
  have whistleCover := covers.whistle
  have slashedCover := covers.slashed
  have slashedRoom : (start.afterChain step blocks
      ((getCurrentEpoch advanced).toNat - startEpoch)).slashed < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (baseRun.slashed fork)
  have slashedEq : (start.afterChain step blocks
      ((getCurrentEpoch advanced).toNat - startEpoch)).slashed = start.slashed + step.slashed :=
    rfl
  -- The balances at the turn are within the budget.
  have supplyEq : ((start.afterChain step (blocks + 1)
        ((getCurrentEpoch advanced).toNat - startEpoch)).spend step.reserve).supply =
      start.supply + (blocks + 1) * step.supply +
        ((getCurrentEpoch advanced).toNat - startEpoch + 1) * step.rewards + step.departures +
        step.cap + step.whistle + step.reserve.deposits := by
    simp only [RunStart.spend, RunStart.afterChain, RunStart.afterBlocks]
  have whistle := covers.whistle_le fork (slashedBalanceSum turn - slashedBalanceSum advanced)
  have depositsLe := deposits.trans covers.deposits
  have supplyBefore := charge.supply
  have capped := Nat.min_le_right
    (flagRewardWeight preset (blockPerIncrement preset advanced) advanced)
    (448 * (step.rewards +
      preset.departureReward * departingAt advanced (getCurrentEpoch advanced).toNat))
  simp only [RunStart.afterBlocks] at supplyBefore
  have split := Nat.mul_add ((getCurrentEpoch advanced).toNat - startEpoch) step.rewards
    (preset.epochIssuanceBeforeAltair budget)
  have succ := Nat.add_one_mul ((getCurrentEpoch advanced).toNat - startEpoch) step.rewards
  have blocksSucc := Nat.add_one_mul blocks step.supply
  have budgetSupply := raisedRun.supply_le_budget
  have issuanceLe := Nat.mul_le_mul_right (preset.epochIssuanceBeforeAltair budget) le
  have balanceSumLe : balanceSum turn ≤ budget := by omega
  refine ⟨fun amount read => ?_, fun altair => ?_, fun position balance read => ?_, by omega⟩
  · -- The slashed balances plus one more largest cap are within the slashed bound.
    have entryLe : amount.toNat ≤ slashedBalanceSum turn := by
      unfold readCircular at read
      split at read
      · cases read
      · cases read
        unfold slashedBalanceSum
        exact List.le_sum_of_mem (List.mem_map_of_mem (Vector.mem_toList_iff.mpr
          (Vector.getElem_mem _)))
    omega
  · -- The whistleblower reward of one largest cap, times the proposer weight, fits.
    rw [UInt64.toNat_div]
    have weight : PROPOSER_WEIGHT.toNat = 8 := rfl
    rw [weight]
    -- The reward is at most the effective balance over 512, within the budget.
    have divLe := covers.whistle_le fork validator.effectiveBalance.toNat
    omega
  · -- Each balance is at most their sum, within the budget.
    have below := (Array.getElem?_eq_some_iff.mp read).1
    have balanceLe := balance_le_balanceSum turn below
    rw [Array.getElem?_eq_getElem below, Option.some.injEq] at read
    rw [read] at balanceLe
    omega

/-- Take the state a block reaches after its proposer slashings and first `j` attester slashings.

When the block has at most `j` attester slashings, that is the state after all of them.

The conditions of the chain hold, and one more block fits its count.

Then starting the exit of a validator in the registry at the turn succeeds. -/
private theorem slashingTurn_exitRoom {start : RunStart} {step : BlockStep}
    {limits : BlockLimits} {budget epochs lastEpoch startEpoch blocks : Nat}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The epochs of the chain end by its last epoch.
    (fits : startEpoch + epochs ≤ lastEpoch)
    -- The ceiling step covers the exits.
    (coversCeiling : 1 + budget / preset.EFFECTIVE_BALANCE_INCREMENT.toNat +
      (start.chainTop preset step epochs).load +
      limits.joins *
        (preset.largestEffectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1) +
      limits.withdrawals * (budget / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1) ≤
    step.ceiling)
    -- The withdrawal delay is positive, and an increment is at most the least balance to activate.
    (withdrawable : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    {fork : Fork} {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {advanced turn : BeaconState preset fork} {j : Nat}
    -- The facts of the chain hold at `advanced`, after advancing the slots and before the block.
    (advancedHolds : ChainHolds config start step budget startEpoch blocks advanced)
    (raised : blocks + 1 ≤ preset.chainBlocks epochs)
    -- The epoch of `advanced` is within the epochs of the chain.
    (le : (getCurrentEpoch advanced).toNat - startEpoch ≤ epochs)
    (turned : SlashingTurn config checks engine advanced block j turn)
    -- The withdrawal requests of the block are within the limit.
    (withdrawals : (blockWithdrawalRequests block.body).length ≤ limits.withdrawals)
    -- The sum of the balances at `advanced` is within the budget.
    (capped : balanceSum advanced ≤ budget)
    {index : ValidatorIndex} (inside : index.toNat < turn.validators.data.size) :
    ∃ exited, initiateValidatorExit config turn index = .ok exited := by
  have baseRun := conditions.at (elapsed := (getCurrentEpoch advanced).toNat - startEpoch)
    (Nat.le_of_succ_le raised) (by omega)
  have raisedRun := conditions.at (elapsed := (getCurrentEpoch advanced).toNat - startEpoch)
    raised (by omega)
  have runBounded := advancedHolds.bounded
  have increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT :=
    UInt64.pos_iff_ne_zero.mpr baseRun.positive.increment
  obtain ⟨sizeTurn, effectiveTurn, -⟩ := slashingTurn_slashed_le advancedHolds.shaped.capped turned
  have sumTurn : effectiveBalanceSum turn = effectiveBalanceSum advanced :=
    effectiveBalanceSum_eq_of_effectiveKept sizeTurn effectiveTurn
  have effectiveLe := runBounded.effective_le baseRun le
  have tripled := baseRun.tripled
  obtain ⟨reached, costLe, firstReached, exitsReached, queuesReached⟩ :=
    slashingTurn_exits turned increment baseRun.minimum baseRun.maximum activationIncrement
      withdrawable
      (ceiling := (start.afterChain step blocks
        ((getCurrentEpoch advanced).toNat - startEpoch)).ceilingAt preset budget
        ((getCurrentEpoch advanced).toNat - startEpoch) + 1)
      (by have := baseRun.first_le_ceilingAt fits advancedHolds.started; omega)
      (fun validator member set => (runBounded.exits validator member set).trans
        (Nat.le_succ _))
      (fun electra => ⟨runBounded.queue electra,
        (runBounded.consolidations electra).trans (Nat.le_succ _)⟩) capped
  have joined : exitCostFrom preset turn advanced.validators.data.size = 0 := by
    rw [← sizeTurn]
    unfold exitCostFrom
    rw [List.drop_eq_nil_of_le (by simp)]
    rfl
  have withdrawn : (if .glamsterdam ≤ fork then partialExitCost preset budget block.body
      else 0) ≤ limits.withdrawals * (budget / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1) := by
    split
    · exact (partialExitCost_le budget block.body).trans
        (Nat.mul_le_mul_right _ withdrawals)
    · exact Nat.zero_le _
  have reachedLe := reached_le_ceilingAt coversCeiling effectiveLe
    (RunBounded.size_le runBounded) costLe (by rw [joined]; exact Nat.zero_le _) withdrawn 0
  rw [RunStart.spend_zero] at reachedLe
  have ceilingLe : (start.afterChain step (blocks + 1)
        ((getCurrentEpoch advanced).toNat - startEpoch)).ceilingAt preset budget
        ((getCurrentEpoch advanced).toNat - startEpoch) ≤
      (start.afterChain step (blocks + 1)
        ((getCurrentEpoch advanced).toNat - startEpoch)).ceilingAt preset budget epochs := by
    unfold RunStart.ceilingAt
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _
  have exitRoom := raisedRun.exitRoom
  by_cases electra : .pectra ≤ fork
  · have registryLe : turn.validators.data.size ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat := by
      rw [sizeTurn]
      exact (RunBounded.size_le runBounded).trans baseRun.load.1
    have carriedLe := (queuesReached electra).2
    have carriedBefore := runBounded.exitChurn electra
    have ceilingChurn : exitChurnCeiling config turn ≤ exitChurnBound preset config budget := by
      unfold exitChurnCeiling exitChurnBound
      omega
    have churnRoom := baseRun.churnRoom
    have carried : (turn.exitBalanceToConsume electra).toNat +
        3 * exitChurnCeiling config turn < 2 ^ 64 := by
      have maxLe : max (advanced.exitBalanceToConsume electra).toNat
          (exitChurnCeiling config turn) ≤
          max (start.afterChain step blocks
            ((getCurrentEpoch advanced).toNat - startEpoch)).exitChurn
            (exitChurnBound preset config budget) :=
        max_le carriedBefore (ceilingChurn.trans (le_max_right _ _))
      omega
    exact initiateValidatorExit_total_of_electra electra baseRun.configPositive.exitQuotient
      registryLe (by omega)
      increment
      baseRun.minimum baseRun.maximum inside firstReached (queuesReached electra).1
      exitsReached carried (by omega)
  · obtain ⟨exited, ok, -⟩ := initiateValidatorExit_total_of_lt_electra (config := config)
      (Nat.lt_of_not_le electra) baseRun.configPositive.churn inside firstReached exitsReached
      (by omega)
    exact ⟨exited, ok⟩

/-- At the turn of an attester slashing of a block, slashing any validator in the registry succeeds.

The turn is the state that the steps before that attester slashing reach.

This says nothing about the rest of the block.

The slashings vector has a nonzero length. -/
theorem slashValidator_total_of_block [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    {start : RunStart} {step : BlockStep} {limits : BlockLimits}
    {budget epochs lastEpoch startEpoch blocks : Nat} {forked : ForkedBeaconState preset}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch)
    (covers : step.Covers preset limits start budget epochs)
    -- The withdrawal delay is positive, and an increment is at most the least balance to activate.
    (withdrawable : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    -- The facts of a chain hold before the slots that lead to the block.
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    {fork : Fork} {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {advanced turn : BeaconState preset fork} {j : Nat}
    (advancedOk : advanceSlotsAcross config checks
      (block.slot.toNat - forked.state.slot.toNat) forked = .ok ⟨fork, advanced⟩)
    (later : forked.state.slot.toNat < block.slot.toNat)
    (turned : SlashingTurn config checks engine advanced block j turn)
    -- The block is within limits that a block step covers, inside the epochs of the chain.
    (bounded : BlockBounded limits block.body)
    (within : block.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- The signers are within the active balance at each epoch end of the slots.
    (signers : SignersAtEnds config checks forked (block.slot.toNat - forked.state.slot.toNat))
    {slashing : AttesterSlashing preset fork}
    (atJ : block.body.attesterSlashings.data.toList[j]? = some slashing)
    -- That attester slashing counts at least one name, and supplies the budget of one name.
    (named : 1 ≤ slashing.attestation1.attestingIndices.data.size)
    {index : ValidatorIndex} (inside : index.toNat < turn.validators.data.size) :
    ∃ after, slashValidator config turn index = .ok after := by
  -- The slots keep the facts of the chain, and one more block fits its count.
  have advancedHolds : ChainHolds config start step budget startEpoch blocks advanced :=
    ChainHolds.of_advanceSlotsAcross conditions fits _ holds
      (by rwa [Nat.add_sub_cancel' later.le]) signers advancedOk
  have advancedSlot : advanced.slot.toNat = block.slot.toNat := by
    have := advanceSlotsAcross_slot _ advancedOk
    dsimp only at this
    omega
  have slotsPositive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    have := conditions.run.slots
    omega
  obtain ⟨-, raised⟩ := raised_of_slots slotsPositive holds.counted advancedHolds.started
    advancedSlot later within
  have advancedEpoch : (getCurrentEpoch advanced).toNat ≤ startEpoch + epochs := by
    rw [getCurrentEpoch_toNat, advancedSlot]
    exact within
  have le : (getCurrentEpoch advanced).toNat - startEpoch ≤ epochs := by omega
  -- The steps keep the slot, and the match of the registry and balance lengths.
  obtain ⟨input, started, frameKept, -, -⟩ := slashingTurn_kept turned
  have frameInput := frame_operationsInput started
  have turnSlot : turn.slot = advanced.slot := frameKept.slot.trans frameInput.slot
  have epochTurn : getCurrentEpoch turn = getCurrentEpoch advanced := by
    unfold getCurrentEpoch
    rw [turnSlot]
  have balancesMatch : BalancesMatch turn :=
    frameKept.balancesMatch (frameInput.balancesMatch advancedHolds.invariant.balancesMatch)
  have read : turn.validators.data[index.toNat]? = some turn.validators.data[index.toNat] :=
    Array.getElem?_eq_getElem inside
  have found := getValidator_eq_ok_iff.mpr read
  -- The proposer at the turn, room in the balances, and room for the exit.
  obtain ⟨turnProposer, proposerInside⟩ :=
    slashingTurn_proposer conditions.run.apart turned balancesMatch
  obtain ⟨slashedRoom, rewardRoom, balanceRoom, capped⟩ := slashingTurn_balanceRoom conditions
    covers advancedHolds raised le turned bounded.slashings
    bounded.deposits atJ named read
  have exitTurn := slashingTurn_exitRoom conditions fits covers.ceiling withdrawable
    activationIncrement advancedHolds raised le turned bounded.withdrawals capped inside
  refine slashValidator_total_of_room found ⟨exitTurn, ?_, Uint64.ne_zero_of_neZero_toNat,
    slashedRoom, rewardRoom, ⟨block.proposerIndex, _, turnProposer,
      getBalance_eq_ok_iff.mpr (Array.getElem?_eq_getElem proposerInside),
      balanceRoom _ _ (Array.getElem?_eq_getElem proposerInside)⟩,
    ⟨_, getBalance_eq_ok_iff.mpr (Array.getElem?_eq_getElem (balancesMatch ▸ inside))⟩⟩
  -- The epoch of the turn is at most the last epoch of the chain.
  have baseRun := conditions.at (elapsed := (getCurrentEpoch advanced).toNat - startEpoch)
    (Nat.le_of_succ_le raised) (by omega)
  have epochRoom := baseRun.epochRoom
  rw [epochTurn]
  omega

end EthLib.Consensus
