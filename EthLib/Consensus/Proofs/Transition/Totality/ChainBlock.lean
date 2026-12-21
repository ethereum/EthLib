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
  { deposits := blockDepositAmount body, load := blockLoadBound body }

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
  /-- The whistleblower quotient is at least 512 at every fork.

  The Phase 0 beacon chain specification sets 512, §Presets, Rewards and penalties.

  The Electra beacon chain specification sets 4096 in the same section. -/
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
  --
  -- The 448 is `(64 - 8) * 64 / 8`, from the weights 8 and 64.
  --
  -- The weights: Altair beacon chain specification, §Constants, Incentivization weights.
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

/-- Times 512, the whistleblower rewards for a rise of the slashed balances are at most the rise.

The Phase 0 beacon chain specification sets 512, §Presets, Rewards and penalties. -/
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
    ∀ cached, processSlot reached.state = .ok cached → SignersWithinActive config cached

/-! ## The slots before a block -/

/-- A run of empty slots keeps the facts of a chain, with the same count of blocks. -/
theorem ChainHolds.of_advanceSlotsAcross {start : RunStart} {step : BlockStep}
    {budget epochs lastEpoch startEpoch blocks : Nat}
    -- The chain meets its conditions.
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The chain ends by the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch) :
    -- The following holds for every count of slots and every two states `forked` and `next`.
    ∀ (count : Nat) {forked next : ForkedBeaconState preset},
      -- The state `forked` keeps the facts of the chain, after `blocks` blocks.
      ChainHolds config start step budget startEpoch blocks forked.state →
      -- The epoch of the slot reached is at most the first epoch of the chain plus `epochs`.
      (forked.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs →
      -- At the end of each epoch the slots cross, the signers hold at most the active balance.
      SignersAtEnds config checks forked count →
      -- At each slot whose upgrades reach PQ, the consolidation backlog fits.
      SlotBacklogsBounded config checks forked count →
      -- The run of `count` slots with their upgrades takes `forked` to `next`.
      advanceSlotsAcross config checks count forked = .ok next →
      -- The state `next` keeps the facts of the chain, after the same `blocks` blocks.
      ChainHolds config start step budget startEpoch blocks next.state
  | 0, forked, next, holds, _, _, _, computed => by
    simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact holds
  | count + 1, forked, next, holds, within, signers, backlogs, computed => by
    obtain ⟨reached, reachedOk, rest⟩ := bind_ok_iff.mp computed
    have stepWithin : (forked.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤
        startEpoch + epochs :=
      (Nat.div_le_div_right (by omega)).trans within
    have reachedHolds := ChainHolds.of_advanceSlotAcross conditions fits holds stepWithin
      (signers 0 (Nat.succ_pos _) forked rfl) (backlogs 0 (Nat.succ_pos _) forked rfl _ reachedOk)
      reachedOk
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
      (fun steps below after afterOk => backlogs (steps + 1) (by omega) after (shifted afterOk))
      rest

/-! ## The bounds across one block -/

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
-/
private theorem reached_le_ceilingAt
    -- The start of the bounds, the block step, the limits on a block, the counts, and a state.
    {fork : Fork} {start : RunStart} {step : BlockStep}
    {limits : BlockLimits} {budget epochs blocks elapsed paid : Nat}
    {state : BeaconState preset fork}
    -- The ceiling step covers one more epoch, the registry cost, the joins and the withdrawals.
    (coversCeiling : 1 + budget / preset.EFFECTIVE_BALANCE_INCREMENT.toNat +
      (start.chainTop preset step epochs).load +
      limits.joins *
        (preset.largestEffectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1) +
      limits.withdrawals * (budget / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1) ≤
    step.ceiling)
    -- The effective balances before are within the budget.
    (effectiveLe : effectiveBalanceSum state ≤ budget)
    -- The registry before is within the load bound.
    (sizeLoad : state.validators.data.size ≤ (start.afterChain step blocks paid).load)
    -- The bound reached, its cost, and the costs of the joined validators and the withdrawals.
    {reached cost joined withdrawn : Nat}
    -- The bound plus the cost is at most the ceiling plus one, the cost owed and the two costs.
    (costLe : reached + cost ≤
      (start.afterChain step blocks paid).ceilingAt preset budget elapsed + 1 +
        exitCost preset state + joined + withdrawn)
    -- The cost of the joined validators is within its limit.
    (joinedLe : joined ≤ limits.joins *
      (preset.largestEffectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1))
    -- The cost of the withdrawal requests is within its limit.
    (partialLe : withdrawn ≤ limits.withdrawals *
      (budget / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1))
    -- Any amount spent.
    (spent : ChainSpend) :
    -- The bound plus the cost is at most the exit ceiling with one more block and that spending.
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
-/
private theorem RunBounded.of_processBlock
    -- An engine, the states before and after, and a block.
    {fork : Fork} {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- The start of the bounds, the block step, the limits on a block, and the counts.
    {start : RunStart} {step : BlockStep} {limits : BlockLimits}
    {budget epochs lastEpoch blocks elapsed : Nat}
    -- The chain meets its conditions.
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The step covers the limits on a block body.
    (covers : step.Covers preset limits start budget epochs)
    -- One more block is within the most blocks of the chain.
    (raised : blocks + 1 ≤ preset.chainBlocks epochs)
    -- What the block spends is within the allowance.
    (spentLe : blockSpend block.body ≤ step.allowance)
    -- The increment is at most the least balance to activate.
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    -- The withdrawal delay is positive.
    (withdrawable : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The epochs elapsed are at most `epochs`.
    (le : elapsed ≤ epochs)
    -- The bounds of the run hold before the block, raised by the blocks so far.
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
    -- The state before has its shape.
    (shaped : Shaped state)
    -- The effective balances after the block are within their caps.
    (cappedAfter : EffectiveBalancesCapped after)
    -- The current epoch plus one plus the longest lookahead is at most the exit ceiling.
    (first : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
      (start.afterChain step blocks elapsed).ceilingAt preset budget elapsed)
    -- The block body is within the limits.
    (bounded : BlockBounded limits block.body)
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after) :
    -- The bounds hold after it, raised by one more block, with its spend moved into the start.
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

/-- A block keeps what the slashings of a chain charged, with one more block and its spend. -/
private theorem ChainCharge.of_processBlock
    -- An engine, the states before and after, and a block.
    {fork : Fork} {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- The start of the bounds, the block step, the limits, the counts and the charge so far.
    {start : RunStart} {step : BlockStep} {limits : BlockLimits}
    {budget epochs startEpoch blocks whistled raised : Nat}
    -- The step covers the limits on a block body.
    (covers : step.Covers preset limits start budget epochs)
    -- The budget covers one increment and the effective balances before the block.
    (budgeted : max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) ≤ budget)
    -- The budget covers the effective balances after the block.
    (budgetedAfter : effectiveBalanceSum after ≤ budget)
    -- The state has its shape.
    (shaped : Shaped state)
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each slashed validator has an assigned exit.
    (exiting : SlashedExitAssigned state)
    -- The withdrawal delay is positive.
    (withdrawable : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The slashings so far charged `whistled` rewards and a rise `raised` of the slashed balances.
    (charge : ChainCharge start step budget startEpoch blocks state whistled raised)
    -- After the block, flags are set only at active validators.
    (flagsAfter : FlagsActive after)
    -- After the block, the effective balances are within their caps.
    (cappedAfter : EffectiveBalancesCapped after)
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after) :
    -- The charge holds after the block, with one more block and its spend moved into the start.
    ChainCharge (start.spend (blockSpend block.body)) (step.spend (blockSpend block.body)) budget
      startEpoch (blocks + 1) after
      -- The whistleblower rewards rise by those of the block.
      (whistled + (slashedBalanceSum after - slashedBalanceSum state) /
        (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat)
      -- The rise of the slashed balances grows by their rise in the block.
      (raised + (slashedBalanceSum after - slashedBalanceSum state)) := by
  have epochEq : getCurrentEpoch after = getCurrentEpoch state := by
    unfold getCurrentEpoch
    rw [(frame_processBlock computed).slot]
  -- The weight is read at a base reward per increment that the block keeps.
  have perIncrement := processBlock_blockPerIncrement computed
  have mono := processBlock_slashedBalanceSum_mono computed
  -- Beyond deposits, whistleblower and sync rewards, it pays at most the flag weight rise over 448.
  --
  -- The 448 is `(64 - 8) * 64 / 8`, from the weights 8 and 64.
  --
  -- The weights: Altair beacon chain specification, §Constants, Incentivization weights.
  have supplied := processBlock_supply_le computed
  have potential := processBlock_supplyPotential_le shaped.balancesMatch shaped.capped caps exiting
    withdrawable computed
  rw [supplyPotential_eq_shared, supplyPotential_eq_shared] at potential
  -- The sync rewards are within the supply step.
  have syncLe := (syncRewardCap_le budgeted).trans covers.supply
  -- The block keeps activity, so who left the active set, and who leaves now, stay.
  have kept := activeKept_processBlock computed
  have fixedLe := UInt64.le_iff_toNat_le.mp (getCurrentEpoch_le_activityFixedEpoch state)
  have departed := departedSince_of_activeKept kept (congrArg UInt64.toNat epochEq)
    (Nat.le_succ_of_le fixedLe) startEpoch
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
  -- The weight after the block is within its cap, so the cap stays.
  have weightCapped : min (flagRewardWeight preset (blockPerIncrement preset state) after)
      (448 * (step.rewards +
        preset.departureReward * departingAt state (getCurrentEpoch state).toNat)) =
      flagRewardWeight preset (blockPerIncrement preset state) after :=
    Nat.min_eq_left (by omega)
  -- A slashing pays at most the rise of the slashed balances over 512.
  --
  -- The 512: Phase 0 beacon chain specification, §Presets, Rewards and penalties.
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
private theorem departed_le_departures
    -- The start of the bounds, the block step, the limits on a block, the counts, and a state.
    {fork : Fork} {start : RunStart} {step : BlockStep}
    {limits : BlockLimits} {budget epochs blocks elapsed counted first : Nat}
    {state : BeaconState preset fork}
    -- The step covers the limits on a block body.
    (covers : step.Covers preset limits start budget epochs)
    -- The bounds of a run hold, raised by the blocks of a chain.
    (holds : RunBounded config (start.afterChain step blocks elapsed) budget counted state) :
    -- The shares of those that left since `first`, and of those that leave now, fit the bound.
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

/-- A state at or after the first epoch of a chain is at or after its first slot. -/
theorem startSlot_le_of_started {fork : Fork} {startEpoch : Nat} {state : BeaconState preset fork}
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (started : startEpoch ≤ (getCurrentEpoch state).toNat) :
    startEpoch * preset.SLOTS_PER_EPOCH.toNat ≤ state.slot.toNat := by
  rw [getCurrentEpoch_toNat] at started
  exact (Nat.le_div_iff_mul_le positive).mp started

/-- One more block after the slots that lead to it fits the count of a chain. -/
private theorem counted_of_slots
    -- The first epoch of the chain, the blocks so far, and the states before and after the slots.
    {fork : Fork} {startEpoch blocks : Nat}
    {forked : ForkedBeaconState preset} {advanced : BeaconState preset fork}
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The blocks so far are at most one for each slot since the first epoch, before the slots.
    (countedBefore :
      blocks ≤ forked.state.slot.toNat + 1 - startEpoch * preset.SLOTS_PER_EPOCH.toNat)
    -- The state after the slots is at the first epoch of the chain or later.
    (started : startEpoch ≤ (getCurrentEpoch advanced).toNat)
    -- The slots move the slot forward.
    (later : forked.state.slot.toNat < advanced.slot.toNat) :
    -- One more block fits the slots since the first epoch, after the slots.
    blocks + 1 ≤ advanced.slot.toNat + 1 - startEpoch * preset.SLOTS_PER_EPOCH.toNat := by
  have := startSlot_le_of_started positive started
  omega

/-! ## One block -/

/-- A block that the transition accepts follows the slots that lead to its own slot. -/
theorem stateTransitionAcross_advanced
    -- An engine, the forked state before, a signed block, the flag for the checks, the result.
    {fork : Fork} {engine : ExecutionEngine preset fork}
    {forked : ForkedBeaconState preset} {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool} {after : BeaconState preset fork}
    -- The transition, across the upgrades, takes `forked` and the block to `after`.
    (computed :
      stateTransitionAcross config checks engine forked signed validateResult = .ok after) :
    -- The slot of the block is after the slot of the state before it.
    ∃ advanced, forked.state.slot.toNat < signed.message.slot.toNat ∧
      -- The slots up to the block reach a state `advanced` at the fork of the block.
      advanceSlotsAcross config checks (signed.message.slot.toNat - forked.state.slot.toNat)
        forked = .ok ⟨fork, advanced⟩ ∧
      -- That state is at the slot of the block.
      advanced.slot.toNat = signed.message.slot.toNat ∧
      -- The block then takes that state to `after`.
      processBlock config checks engine advanced signed.message = .ok after := by
  obtain ⟨advanced, slotsOk, applied⟩ := stateTransitionAcross_ok computed
  obtain ⟨run, rfl⟩ := applySignedBlock_steps applied
  have blockOk := run.processedOk
  obtain ⟨later, advancedOk⟩ := processSlotsAcross_ok_iff.mp slotsOk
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

/-- A block within the limits keeps the facts of a chain, on a state at the slot of the block. -/
theorem ChainHolds.of_processBlock
    -- An engine, the start of the bounds, the block step, the limits on a block, and the counts.
    {fork : Fork} {engine : ExecutionEngine preset fork}
    {start : RunStart} {step : BlockStep} {limits : BlockLimits}
    {budget epochs lastEpoch startEpoch blocks : Nat}
    -- The states before and after, and the block.
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- The chain meets its conditions.
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The chain ends by the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch)
    -- The step covers the limits on a block body.
    (covers : step.Covers preset limits start budget epochs)
    -- The least inclusion delay is positive.
    (inclusion : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    -- The withdrawal delay is positive.
    (withdrawable : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The increment is at most the least balance to activate.
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    -- The state at the slot of the block keeps the facts of the chain, after `blocks` blocks.
    (holds : ChainHolds config start step budget startEpoch blocks state)
    -- The block body is within the limits.
    (bounded : BlockBounded limits block.body)
    -- What the block spends is within the allowance.
    (spentLe : blockSpend block.body ≤ step.allowance)
    -- The slot of the state is within the epochs of the chain.
    (within : state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- Assume that one more block fits the slots since the first epoch of the chain.
    (counted : blocks + 1 ≤ state.slot.toNat + 1 - startEpoch * preset.SLOTS_PER_EPOCH.toNat)
    -- The block takes `state` to `after`.
    (blockOk : processBlock config checks engine state block = .ok after) :
    -- The facts hold after the block with one more block, its spend moved into the start.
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
  have departedAfter := departedSince_of_activeKept kept (congrArg UInt64.toNat epochEq)
    (Nat.le_succ_of_le fixedLe) startEpoch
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

/-- A block within the limits that the transition accepts keeps the facts of a chain. -/
theorem ChainHolds.of_stateTransitionAcross
    -- An engine, the start of the bounds, the block step, the limits on a block, and the counts.
    {fork : Fork} {engine : ExecutionEngine preset fork}
    {start : RunStart} {step : BlockStep} {limits : BlockLimits}
    {budget epochs lastEpoch startEpoch blocks : Nat}
    -- The forked state before the slots, a signed block, the flag for the checks, the result.
    {forked : ForkedBeaconState preset} {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool} {after : BeaconState preset fork}
    -- The chain meets its conditions.
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The chain ends by the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch)
    -- The step covers the limits on a block body.
    (covers : step.Covers preset limits start budget epochs)
    -- The least inclusion delay is positive.
    (inclusion : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    -- The withdrawal delay is positive.
    (withdrawable : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The increment is at most the least balance to activate.
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    -- The state before the slots that lead to the block keeps the facts, after `blocks` blocks.
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    -- The block body is within the limits.
    (bounded : BlockBounded limits signed.message.body)
    -- What the block spends is within the allowance.
    (spentLe : blockSpend signed.message.body ≤ step.allowance)
    -- The slot of the block is within the epochs of the chain.
    (within : signed.message.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- At the end of each epoch before the block, the signers hold at most the active balance.
    (signers : SignersAtEnds config checks forked
      (signed.message.slot.toNat - forked.state.slot.toNat))
    -- At a slot before the block that reaches PQ, the consolidation backlog fits.
    (backlogs : SlotBacklogsBounded config checks forked
      (signed.message.slot.toNat - forked.state.slot.toNat))
    -- The transition, across the upgrades, takes `forked` and the block to `after`.
    (computed :
      stateTransitionAcross config checks engine forked signed validateResult = .ok after) :
    -- The facts hold after the block with one more block, its spend moved into the start.
    ChainHolds config (start.spend (blockSpend signed.message.body))
      (step.spend (blockSpend signed.message.body)) budget startEpoch (blocks + 1) after := by
  obtain ⟨advanced, later, advancedOk, advancedSlot, blockOk⟩ :=
    stateTransitionAcross_advanced computed
  -- The slots before the block keep the facts, with the same count of blocks.
  have advancedHolds : ChainHolds config start step budget startEpoch blocks advanced :=
    ChainHolds.of_advanceSlotsAcross conditions fits _ holds
      (by rwa [Nat.add_sub_cancel' later.le]) signers backlogs advancedOk
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    have := conditions.run.slots
    omega
  -- The block lands in a later slot than the state before the slots, so it fits the count.
  have counted := counted_of_slots positive holds.counted advancedHolds.started
    (by rw [advancedSlot]; exact later)
  exact ChainHolds.of_processBlock conditions fits covers inclusion withdrawable
    activationIncrement advancedHolds bounded spentLe (by rw [advancedSlot]; exact within)
    counted blockOk

/-! ## One slashing in a block -/

/-- The proposer read after some slashings of a block is the block's, inside the balances. -/
private theorem slashingTurn_proposer
    -- The mixes span more than the seed lookahead plus two.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- An engine, a block, the state before it, the state at the turn, and a position `j`.
    {fork : Fork} {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {advanced turn : BeaconState preset fork} {j : Nat}
    -- `turn` follows the proposer slashings and the first `j` attester slashings, or all of them.
    (turned : SlashingTurn config checks engine advanced block j turn)
    -- At the turn, the balances match the registry.
    (balancesMatch : BalancesMatch turn) :
    -- The proposer read at the turn is the proposer of the block.
    getBeaconProposerIndex turn = .ok block.proposerIndex ∧
      -- The index of that proposer is inside the balances.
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

/-- Within the slashings of a block, slashing amounts fit below `2^64`, the balances the budget. -/
private theorem slashingTurn_balanceRoom
    -- The start of the bounds, the block step, the limits on a block, and the counts.
    {start : RunStart} {step : BlockStep}
    {limits : BlockLimits} {budget epochs lastEpoch startEpoch blocks : Nat}
    -- The chain meets its conditions.
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The step covers the limits on a block body.
    (covers : step.Covers preset limits start budget epochs)
    -- An engine, a block, the state before it, the state at the turn, and a position `j`.
    {fork : Fork} {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {advanced turn : BeaconState preset fork} {j : Nat}
    -- The facts of the chain hold at `advanced`, after advancing the slots and before the block.
    (advancedHolds : ChainHolds config start step budget startEpoch blocks advanced)
    -- One more block fits the most blocks of the chain.
    (raised : blocks + 1 ≤ preset.chainBlocks epochs)
    -- The epoch of `advanced` is within the epochs of the chain.
    (le : (getCurrentEpoch advanced).toNat - startEpoch ≤ epochs)
    -- `turn` follows the proposer slashings and the first `j` attester slashings of the block.
    (turned : SlashingTurn config checks engine advanced block j turn)
    -- The slashing count of the block is within the limit.
    (counted : blockSlashingCount block.body ≤ limits.slashings)
    -- The deposits of the block are within the limit.
    (deposits : blockDepositAmount block.body ≤ limits.deposits)
    {slashing : AttesterSlashing preset fork}
    -- The block has an attester slashing at position `j`.
    (atJ : block.body.attesterSlashings.data.toList[j]? = some slashing)
    -- The attester slashing at position `j` has at least one index in its first attestation.
    (named : 1 ≤ slashing.attestation1.attestingIndices.data.size)
    {index : ValidatorIndex} {validator : Validator}
    -- The registry at the turn holds `validator` at the position `index`.
    (found : turn.validators.data[index.toNat]? = some validator) :
    -- The slashed balance of the epoch, if read, has room for the effective balance.
    (∀ amount, readCircular turn.slashings.elements (getCurrentEpoch turn) = .ok amount →
      amount.toNat + validator.effectiveBalance.toNat < 2 ^ 64) ∧
    -- From Altair, the whistleblower reward fits with the proposer weight.
    (.altair ≤ fork → (validator.effectiveBalance /
      (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT).toNat * PROPOSER_WEIGHT.toNat <
        2 ^ 64) ∧
    -- Each balance at the turn has room for the effective balance of the validator.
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
    --
    -- The 512: Phase 0 beacon chain specification, §Presets, Rewards and penalties.
    have divLe := covers.whistle_le fork validator.effectiveBalance.toNat
    omega
  · -- Each balance is at most their sum, within the budget.
    have below := (Array.getElem?_eq_some_iff.mp read).1
    have balanceLe := balance_le_balanceSum turn below
    rw [Array.getElem?_eq_getElem below, Option.some.injEq] at read
    rw [read] at balanceLe
    omega

/-- Within the slashings of a block, starting the exit of a validator in the registry succeeds. -/
private theorem slashingTurn_exitRoom
    -- The start of the bounds, the block step, the limits on a block, and the counts.
    {start : RunStart} {step : BlockStep}
    {limits : BlockLimits} {budget epochs lastEpoch startEpoch blocks : Nat}
    -- The chain meets its conditions.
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
    -- The withdrawal delay is positive.
    (withdrawable : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The increment is at most the least balance to activate.
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    -- An engine, a block, the state before it, the state at the turn, and a position `j`.
    {fork : Fork} {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {advanced turn : BeaconState preset fork} {j : Nat}
    -- The facts of the chain hold at `advanced`, after advancing the slots and before the block.
    (advancedHolds : ChainHolds config start step budget startEpoch blocks advanced)
    -- One more block fits the most blocks of the chain.
    (raised : blocks + 1 ≤ preset.chainBlocks epochs)
    -- The epoch of `advanced` is within the epochs of the chain.
    (le : (getCurrentEpoch advanced).toNat - startEpoch ≤ epochs)
    -- `turn` follows the proposer slashings and the first `j` attester slashings, or all of them.
    (turned : SlashingTurn config checks engine advanced block j turn)
    -- The withdrawal requests of the block are within the limit.
    (withdrawals : (blockWithdrawalRequests block.body).length ≤ limits.withdrawals)
    -- The sum of the balances at `advanced` is within the budget.
    (capped : balanceSum advanced ≤ budget)
    -- A position in the registry at the turn.
    {index : ValidatorIndex} (inside : index.toNat < turn.validators.data.size) :
    -- Starting the exit of that validator at the turn succeeds.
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
-/
theorem slashValidator_total_of_block [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    -- The start of the bounds, the block step, the limits, the counts, and the state before.
    {start : RunStart} {step : BlockStep} {limits : BlockLimits}
    {budget epochs lastEpoch startEpoch blocks : Nat} {forked : ForkedBeaconState preset}
    -- The chain meets its conditions.
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The chain ends by the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch)
    -- The step covers the limits on a block body.
    (covers : step.Covers preset limits start budget epochs)
    -- The withdrawal delay is positive.
    (withdrawable : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The increment is at most the least balance to activate.
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    -- The facts of a chain hold before the slots that lead to the block.
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    -- An engine, a block, the state at its slot, the state at the turn, and a position `j`.
    {fork : Fork} {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {advanced turn : BeaconState preset fork} {j : Nat}
    -- The slots up to the block take `forked` to `advanced`, at the fork of the block.
    (advancedOk : advanceSlotsAcross config checks
      (block.slot.toNat - forked.state.slot.toNat) forked = .ok ⟨fork, advanced⟩)
    -- The slot of the block is after the slot of the state before.
    (later : forked.state.slot.toNat < block.slot.toNat)
    -- The turn is the state that the steps before the attester slashing at `j` reach.
    (turned : SlashingTurn config checks engine advanced block j turn)
    -- The block is within limits that a block step covers.
    (bounded : BlockBounded limits block.body)
    -- The slot of the block is inside the epochs of the chain.
    (within : block.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- The signers are within the active balance at each epoch end of the slots.
    (signers : SignersAtEnds config checks forked (block.slot.toNat - forked.state.slot.toNat))
    -- At a slot that reaches PQ, the consolidation backlog fits.
    (backlogs : SlotBacklogsBounded config checks forked
      (block.slot.toNat - forked.state.slot.toNat))
    {slashing : AttesterSlashing preset fork}
    -- The block has an attester slashing at position `j`.
    (atJ : block.body.attesterSlashings.data.toList[j]? = some slashing)
    -- That attester slashing counts at least one name, and supplies the budget of one name.
    (named : 1 ≤ slashing.attestation1.attestingIndices.data.size)
    -- A position in the registry at the turn.
    {index : ValidatorIndex} (inside : index.toNat < turn.validators.data.size) :
    -- Slashing that validator at the turn succeeds; this says nothing of the rest of the block.
    ∃ after, slashValidator config turn index = .ok after := by
  -- The slots keep the facts of the chain, and one more block fits its count.
  have advancedHolds : ChainHolds config start step budget startEpoch blocks advanced :=
    ChainHolds.of_advanceSlotsAcross conditions fits _ holds
      (by rwa [Nat.add_sub_cancel' later.le]) signers backlogs advancedOk
  have advancedSlot : advanced.slot.toNat = block.slot.toNat := by
    have := advanceSlotsAcross_slot _ advancedOk
    dsimp only at this
    omega
  have slotsPositive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    have := conditions.run.slots
    omega
  have raised := le_chainBlocks_of_counted slotsPositive
    (counted_of_slots slotsPositive holds.counted advancedHolds.started (by omega))
    (by rw [advancedSlot]; exact within)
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
