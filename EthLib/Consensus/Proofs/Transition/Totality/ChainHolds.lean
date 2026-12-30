module

public import EthLib.Consensus.Proofs.Transition.PendingConsolidations
public import EthLib.Consensus.Proofs.Transition.SlashedExit
public import EthLib.Consensus.Proofs.Transition.TargetUpgrades
public import EthLib.Consensus.Proofs.Transition.Totality.Departures
public import EthLib.Consensus.Proofs.Transition.Totality.FlagsActive
public import EthLib.Consensus.Proofs.Transition.Totality.PendingBlock
public import EthLib.Consensus.Proofs.Transition.Totality.PotentialBlock
public import EthLib.Consensus.Proofs.Transition.Totality.PotentialEpoch
public import EthLib.Consensus.Proofs.Transition.Totality.PotentialUpgrades
public import EthLib.Consensus.Proofs.Transition.Totality.RunStep
public import EthLib.Consensus.Proofs.Transition.Totality.RunUpgrades
public import EthLib.Consensus.Proofs.Transition.Totality.Slot
public import EthLib.Consensus.Proofs.Transition.Totality.SupplyBlock

/-!
# Proofs: the facts that a chain of slots and blocks keeps

A chain alternates runs of slots and blocks.

Its states keep the invariant, the shape of the state and the bounds of a run.

A block may raise some of those bounds, by at most a fixed amount for each block.

The rewards that blocks pay for attestations raise the supply once in each epoch instead.

The rewards for the attestations of a validator that leaves the active set are charged once.

The deposits, the slashings and the load of the blocks are charged over the whole chain.

What a block spends of them moves from an allowance into the start of the bounds.

At most one block lands in each slot, so the slots since the start bound the number of blocks.

Each empty slot keeps these facts, and succeeds, under hypotheses on the state it reaches.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The bounds that blocks raise -/

/-- Amounts that blocks spend over a whole chain, or may still spend. -/
structure ChainSpend where
  /-- The Gwei of the deposits and the deposit requests. -/
  deposits : Nat
  /-- The rise of the validators plus the pending deposits. -/
  load : Nat

/-- Nothing spent. -/
instance : Zero ChainSpend := ⟨{ deposits := 0, load := 0 }⟩

/-- Two amounts spent, added field by field. -/
instance : Add ChainSpend :=
  ⟨fun s t => { deposits := s.deposits + t.deposits, load := s.load + t.load }⟩

/-- What is left of an amount after spending another, field by field, and at least zero. -/
instance : Sub ChainSpend :=
  ⟨fun s t => { deposits := s.deposits - t.deposits, load := s.load - t.load }⟩

/-- One amount is within another in each field. -/
instance : LE ChainSpend :=
  ⟨fun s t => s.deposits ≤ t.deposits ∧ s.load ≤ t.load⟩

/-- One amount is within another when each of its fields is. -/
theorem ChainSpend.le_def {s t : ChainSpend} :
    s ≤ t ↔ s.deposits ≤ t.deposits ∧ s.load ≤ t.load :=
  Iff.rfl

/-- Nothing spent has no deposits. -/
@[simp] theorem ChainSpend.zero_deposits : (0 : ChainSpend).deposits = 0 := rfl

/-- Nothing spent raises no load. -/
@[simp] theorem ChainSpend.zero_load : (0 : ChainSpend).load = 0 := rfl

/-- The deposits of a sum are the sum of the deposits. -/
@[simp] theorem ChainSpend.add_deposits (s t : ChainSpend) :
    (s + t).deposits = s.deposits + t.deposits := rfl

/-- The load of a sum is the sum of the loads. -/
@[simp] theorem ChainSpend.add_load (s t : ChainSpend) : (s + t).load = s.load + t.load := rfl

/-- The deposits left are the difference of the deposits. -/
@[simp] theorem ChainSpend.sub_deposits (s t : ChainSpend) :
    (s - t).deposits = s.deposits - t.deposits := rfl

/-- The load left is the difference of the loads. -/
@[simp] theorem ChainSpend.sub_load (s t : ChainSpend) : (s - t).load = s.load - t.load := rfl

/-- The amounts by which blocks may raise the bounds of a run.

Some are charged in each block, one in each epoch, and the rest over the whole chain.

The slashings are not charged: the whistle and slashed bounds cover all that a chain can slash. -/
structure BlockStep where
  /-- The rise of the balances plus the pending deposits in each block, beyond what it spends. -/
  supply : Nat
  /-- The rise of the sum of the effective balances in each block. -/
  effective : Nat
  /-- The rise of the exit ceiling in each block. -/
  ceiling : Nat
  /-- The rise of the supply in each epoch, from what its blocks pay for attestations.

  It does not count the attestations of the validators that leave the active set at the epoch. -/
  rewards : Nat
  /-- A bound on what the whole chain pays for the attestations of validators that leave. -/
  departures : Nat
  /-- A bound on what one block may pay for attestations, at the budget. -/
  cap : Nat
  /-- A bound on the whistleblower rewards of the whole chain and one more block. -/
  whistle : Nat
  /-- A bound on the rise of the slashed balances over the whole chain and one more block. -/
  slashed : Nat
  /-- What the blocks of the chain may still spend, in all. -/
  allowance : ChainSpend
  /-- What one more block may spend beyond the allowance, which the conditions of a chain cover. -/
  reserve : ChainSpend

/-- The block step that raises no bound. -/
def BlockStep.zero : BlockStep :=
  { supply := 0, effective := 0, ceiling := 0, rewards := 0, departures := 0, cap := 0,
    whistle := 0, slashed := 0, allowance := 0, reserve := 0 }

/-- The block step after some blocks spent part of its allowance. -/
def BlockStep.spend (step : BlockStep) (spent : ChainSpend) : BlockStep :=
  { step with allowance := step.allowance - spent }

/-- Spending one amount and then another leaves what spending their sum leaves. -/
theorem ChainSpend.sub_sub (whole first second : ChainSpend) :
    whole - first - second = whole - (first + second) := by
  obtain ⟨_, _⟩ := whole
  obtain ⟨_, _⟩ := first
  obtain ⟨_, _⟩ := second
  show ChainSpend.mk _ _ = ChainSpend.mk _ _
  simp only [ChainSpend.mk.injEq, ChainSpend.sub_deposits, ChainSpend.sub_load,
    ChainSpend.add_deposits, ChainSpend.add_load]
  omega

/-- Spending nothing leaves the step unchanged. -/
@[simp] theorem BlockStep.spend_zero (step : BlockStep) : step.spend 0 = step := by
  obtain ⟨_, _, _, _, _, _, _, _, ⟨_, _⟩, _⟩ := step
  simp only [BlockStep.spend, BlockStep.mk.injEq, and_true, true_and]
  show ChainSpend.mk _ _ = ChainSpend.mk _ _
  simp

/-- Spending twice is spending the sum. -/
theorem BlockStep.spend_spend (step : BlockStep) (first second : ChainSpend) :
    (step.spend first).spend second = step.spend (first + second) := by
  simp only [BlockStep.spend, ChainSpend.sub_sub]

/-- The bounds at the start of a run, raised by what some blocks spend.

The supply rises by the deposits.

The load rises by twice its rise, its weight before Electra. -/
def RunStart.spend (start : RunStart) (spent : ChainSpend) : RunStart :=
  { start with
    supply := start.supply + spent.deposits
    load := start.load + 2 * spent.load }

/-- Spending nothing leaves the start unchanged. -/
@[simp] theorem RunStart.spend_zero (start : RunStart) : start.spend 0 = start := by
  cases start
  simp [RunStart.spend]

/-- Spending twice is spending the sum. -/
theorem RunStart.spend_spend (start : RunStart) (first second : ChainSpend) :
    (start.spend first).spend second = start.spend (first + second) := by
  simp only [RunStart.spend, ChainSpend.add_deposits, ChainSpend.add_load, Nat.mul_add]
  congr 1 <;> omega

/-- The bounds at the start of a run, raised by some number of blocks. -/
def RunStart.afterBlocks (start : RunStart) (step : BlockStep) (blocks : Nat) : RunStart :=
  { start with
    supply := start.supply + blocks * step.supply
    effective := start.effective + blocks * step.effective
    ceiling := start.ceiling + blocks * step.ceiling }

/-- Blocks that raise no bound leave the start unchanged. -/
theorem RunStart.afterBlocks_zero (start : RunStart) (blocks : Nat) :
    start.afterBlocks BlockStep.zero blocks = start := by
  cases start
  simp [RunStart.afterBlocks, BlockStep.zero]

/-- One more block adds the step to the supply, effective and ceiling bounds.

The other fields of the start stay as they are. -/
theorem RunStart.afterBlocks_succ (start : RunStart) (step : BlockStep) (blocks : Nat) :
    start.afterBlocks step (blocks + 1) =
      { start.afterBlocks step blocks with
        supply := (start.afterBlocks step blocks).supply + step.supply
        effective := (start.afterBlocks step blocks).effective + step.effective
        ceiling := (start.afterBlocks step blocks).ceiling + step.ceiling } := by
  simp only [RunStart.afterBlocks, Nat.add_mul, Nat.one_mul, Nat.add_assoc]

/-- The bounds at the start of a run, raised by some blocks, epochs and the slashings of a chain.

The supply rises by the rewards of each epoch so far and of the current one.

It also rises by the departure bound, the cap of one block and the whistle bound.

The slashed balances rise by the slashed bound. -/
def RunStart.afterChain (start : RunStart) (step : BlockStep) (blocks elapsed : Nat) : RunStart :=
  { start.afterBlocks step blocks with
    supply := (start.afterBlocks step blocks).supply + (elapsed + 1) * step.rewards +
      step.departures + step.cap + step.whistle
    slashed := start.slashed + step.slashed }

/-- Blocks that raise no bound leave the start unchanged, after any number of epochs. -/
theorem RunStart.afterChain_zero (start : RunStart) (blocks elapsed : Nat) :
    start.afterChain BlockStep.zero blocks elapsed = start := by
  cases start
  simp [RunStart.afterChain, RunStart.afterBlocks, BlockStep.zero]

/-- Spending before the blocks and the epochs is spending after them. -/
theorem RunStart.spend_afterChain (step : BlockStep) (start : RunStart)
    (spent : ChainSpend) (blocks elapsed : Nat) :
    (start.spend spent).afterChain (step.spend spent) blocks elapsed =
      (start.afterChain step blocks elapsed).spend spent := by
  simp only [RunStart.spend, RunStart.afterChain, RunStart.afterBlocks, BlockStep.spend]
  congr 1
  omega

/-- The bounds of a run hold for a start with larger bounds on the supply and the slashings. -/
theorem RunBounded.raise {fork : Fork} {state : BeaconState preset fork}
    {start : RunStart} {budget elapsed : Nat}
    (holds : RunBounded config start budget elapsed state) {supply slashed : Nat}
    (supplyLe : start.supply ≤ supply) (slashedLe : start.slashed ≤ slashed) :
    RunBounded config { start with supply := supply, slashed := slashed } budget elapsed state := by
  refine ⟨?_, ?_, holds.load, holds.scores, holds.exits, holds.queue, holds.consolidations,
    holds.roots, holds.summaries, holds.depositChurn, holds.exitChurn,
    holds.slashed.trans slashedLe⟩
  · have := holds.supply
    dsimp only
    omega
  · -- The ratio of the hysteresis reads the bound on the supply, which only grows.
    rcases holds.effective with low | ratio
    · exact Or.inl low
    · exact Or.inr (ratio.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right supplyLe _)))

/-- The bounds of a run hold for a start with a larger bound on the supply. -/
theorem RunBounded.raiseSupply {fork : Fork} {state : BeaconState preset fork}
    {start : RunStart} {budget elapsed : Nat}
    (holds : RunBounded config start budget elapsed state) {supply : Nat}
    (le : start.supply ≤ supply) :
    RunBounded config { start with supply := supply } budget elapsed state :=
  holds.raise le (Nat.le_refl _)

/-- The bounds of a run raised by a chain hold with the rewards of more epochs. -/
theorem RunBounded.afterChain_mono {fork : Fork} {state : BeaconState preset fork}
    {start : RunStart} {step : BlockStep} {budget blocks elapsed later counted : Nat}
    (holds : RunBounded config (start.afterChain step blocks elapsed) budget counted state)
    (le : elapsed ≤ later) :
    RunBounded config (start.afterChain step blocks later) budget counted state :=
  holds.raiseSupply (by
    have := Nat.mul_le_mul_right step.rewards (Nat.add_le_add_right le 1)
    simp only [RunStart.afterChain]
    omega)

/-- The most blocks in the first epoch of a run and the epochs after it, one in each slot. -/
def Preset.chainBlocks (preset : Preset) (epochs : Nat) : Nat :=
  (epochs + 1) * preset.SLOTS_PER_EPOCH.toNat

/-- The bounds at the start of a chain, raised by the most that the chain and one more block reach.

They count the most blocks, the rewards of the epochs, the allowance and the reserve.

They also count the departure bound, the cap of one block and the whistle bound in the supply.

They count the slashed bound in the slashed balances.

The rewards count two epochs more than the epochs after the first one.

One is the first epoch, and one is the epoch after a block, where the bound on its own cap reads. -/
def RunStart.chainTop (start : RunStart) (preset : Preset) (step : BlockStep) (epochs : Nat) :
    RunStart :=
  (start.afterChain step (preset.chainBlocks epochs) (epochs + 1)).spend
    (step.allowance + step.reserve)

/-- Spending part of the allowance moves it into the start, and keeps the top of the chain. -/
theorem RunStart.chainTop_spend (start : RunStart) (preset : Preset) (step : BlockStep)
    (epochs : Nat) {spent : ChainSpend} (within : spent ≤ step.allowance) :
    (start.spend spent).chainTop preset (step.spend spent) epochs =
      start.chainTop preset step epochs := by
  obtain ⟨deposits, load⟩ := within
  simp only [RunStart.chainTop, RunStart.spend, RunStart.afterChain, RunStart.afterBlocks,
    BlockStep.spend, ChainSpend.add_deposits, ChainSpend.add_load,
    ChainSpend.sub_deposits, ChainSpend.sub_load]
  congr 1 <;> omega

/-- A bound on the potential of a chain without the slashed balances, plus their rise.

It does not count the whistleblower rewards.

It counts the start of the supply, the allowance of deposits and the most blocks.

It counts the rewards and the issuance of each epoch after the first, and of one more.

That one more epoch covers the weight of the flags.

It counts the departure bound, for the validators that leave the active set.

It also counts twice the budget.

One covers the effective balances when the chain starts, one what the upgrade to Electra queues. -/
def RunStart.potentialTop (start : RunStart) (preset : Preset) (step : BlockStep)
    (budget epochs : Nat) : Nat :=
  start.supply + step.allowance.deposits + preset.chainBlocks epochs * step.supply +
    (epochs + 1) * (step.rewards + preset.epochIssuanceBeforeAltair budget) + step.departures +
      2 * budget

/-- Spending part of the allowance moves it into the start, and keeps the top of the potential. -/
theorem RunStart.potentialTop_spend (start : RunStart) (preset : Preset) (step : BlockStep)
    (budget epochs : Nat) {spent : ChainSpend} (within : spent ≤ step.allowance) :
    (start.spend spent).potentialTop preset (step.spend spent) budget epochs =
      start.potentialTop preset step budget epochs := by
  obtain ⟨deposits, -⟩ := within
  simp only [RunStart.potentialTop, RunStart.spend, BlockStep.spend, ChainSpend.sub_deposits]
  omega

/-- The conditions on a chain of slots and blocks that make each of its epochs and upgrades succeed.

They are the conditions of a run, at the most that the chain and one more block reach.

The exit ceiling at the start must still cover the first epoch, with no block. -/
structure ChainConditions (preset : Preset) (config : Config) (start : RunStart)
    (step : BlockStep) (budget epochs lastEpoch : Nat) : Prop where
  /-- The conditions of a run, at the most that the chain and one more block reach. -/
  run : RunConditions preset config (start.chainTop preset step epochs) budget epochs lastEpoch
  /-- The exit ceiling at the start covers the first epoch, plus one and the longest lookahead. -/
  firstStart : lastEpoch - epochs + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ start.ceiling

/-- The conditions of a chain still hold after its blocks spent part of the allowance. -/
theorem ChainConditions.spend {start : RunStart} {step : BlockStep}
    {budget epochs lastEpoch : Nat}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    {spent : ChainSpend} (within : spent ≤ step.allowance) :
    ChainConditions preset config (start.spend spent) (step.spend spent) budget epochs
      lastEpoch :=
  ⟨(start.chainTop_spend preset step epochs within).symm ▸ conditions.run, conditions.firstStart⟩

/-- The conditions of a chain hold for its start raised by blocks, rewards and some spending.

The blocks are at most the most blocks of the chain.

The epochs are at most one more than the epochs after the first one.

The spending is at most the allowance plus the reserve. -/
theorem ChainConditions.atSpend {start : RunStart} {step : BlockStep}
    {budget epochs lastEpoch blocks elapsed : Nat}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (within : blocks ≤ preset.chainBlocks epochs) (early : elapsed ≤ epochs + 1)
    {spent : ChainSpend} (spentLe : spent ≤ step.allowance + step.reserve) :
    RunConditions preset config ((start.afterChain step blocks elapsed).spend spent)
      budget epochs lastEpoch := by
  have run := conditions.run
  obtain ⟨depositsLe, loadLe⟩ := spentLe
  -- Each raised bound is monotone in the number of blocks, the epochs and the spending.
  have raised : ∀ base rise, base + blocks * rise ≤ base + preset.chainBlocks epochs * rise :=
    fun base rise => Nat.add_le_add_left (Nat.mul_le_mul_right rise within) base
  have supply : ((start.afterChain step blocks elapsed).spend spent).supply ≤
      (start.chainTop preset step epochs).supply := by
    have := raised start.supply step.supply
    have := Nat.mul_le_mul_right step.rewards (Nat.succ_le_succ early)
    simp only [RunStart.chainTop, RunStart.spend, RunStart.afterChain, RunStart.afterBlocks,
      Nat.succ_eq_add_one] at this ⊢
    omega
  have effective := raised start.effective step.effective
  have load : ((start.afterChain step blocks elapsed).spend spent).load ≤
      (start.chainTop preset step epochs).load := by
    simp only [RunStart.chainTop, RunStart.spend, RunStart.afterChain, RunStart.afterBlocks]
    omega
  have ceiling := raised start.ceiling step.ceiling
  have slashed : ((start.afterChain step blocks elapsed).spend spent).slashed ≤
      (start.chainTop preset step epochs).slashed := by
    simp only [RunStart.chainTop, RunStart.spend, RunStart.afterChain, RunStart.afterBlocks]
    omega
  have exitStep :
      ((start.afterChain step blocks elapsed).spend spent).exitStep preset budget ≤
        (start.chainTop preset step epochs).exitStep preset budget := by
    unfold RunStart.exitStep
    exact Nat.add_le_add_right (Nat.add_le_add_left load _) _
  have exitRoom := run.exitRoom
  have loadRoom := run.loadRoom
  unfold RunStart.ceilingAt at exitRoom
  exact { run with
    effectiveStart := le_trans (max_le_max le_rfl effective) run.effectiveStart
    supplyRatio := le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right supply _))
      run.supplyRatio
    supplyRoom := lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right supply _) _)
      run.supplyRoom
    firstStart := le_trans conditions.firstStart (Nat.le_add_right _ _)
    exitRoom := lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add ceiling (Nat.mul_le_mul_left epochs exitStep)) exitStep)
      _) _) exitRoom
    slashed := fun fork => lt_of_le_of_lt (Nat.mul_le_mul_right _ slashed) (run.slashed fork)
    load := ⟨le_trans load run.load.1, le_trans load run.load.2.1, le_trans load run.load.2.2⟩
    loadRoom := ⟨lt_of_le_of_lt (Nat.mul_le_mul_left _ load) loadRoom.1,
      lt_of_le_of_lt (Nat.mul_le_mul_left _ load) loadRoom.2.1,
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ load)))
        loadRoom.2.2⟩ }

/-- The conditions of a chain hold for its start raised by blocks and the rewards of epochs.

The blocks are at most the most blocks of the chain.

The epochs are at most one more than the epochs after the first one. -/
theorem ChainConditions.at {start : RunStart} {step : BlockStep}
    {budget epochs lastEpoch blocks elapsed : Nat}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (within : blocks ≤ preset.chainBlocks epochs) (early : elapsed ≤ epochs + 1) :
    RunConditions preset config (start.afterChain step blocks elapsed) budget epochs lastEpoch := by
  have run := conditions.atSpend within early (spent := 0) ⟨Nat.zero_le _, Nat.zero_le _⟩
  rwa [RunStart.spend_zero] at run

/-- The conditions of a run are those of a chain whose blocks raise no bound. -/
theorem RunConditions.toChain {start : RunStart} {budget epochs lastEpoch : Nat}
    (conditions : RunConditions preset config start budget epochs lastEpoch) :
    ChainConditions preset config start BlockStep.zero budget epochs lastEpoch := by
  refine ⟨?_, conditions.firstStart⟩
  have zero : BlockStep.zero.allowance + BlockStep.zero.reserve = 0 := rfl
  rw [RunStart.chainTop, zero, RunStart.spend_zero, RunStart.afterChain_zero]
  exact conditions

/-! ## The facts of a chain -/

/-- What a validator that leaves the active set costs the chain at most, once.

It is the bound on the weight of its flags over 448, rounded up.

The 448 is `(64 - 8) * 64 / 8`, from the weights 8 and 64.

The Altair beacon chain specification sets these weights, §Constants, Incentivization weights. -/
def Preset.departureReward (preset : Preset) : Nat :=
  (preset.departureWeight + 447) / 448

/-- What the slashings of a chain have charged so far, and the bounds that it keeps.

The whistleblower rewards so far are `whistled`, and the rise of the slashed balances `raised`.

In an epoch, the blocks pay at most the weight of the flags over 448 for attestations.

So the supply and the potential count that weight, capped.

The cap is the rewards of one epoch, plus a share for each validator that leaves at the epoch.

Those that left in past epochs count in the bound so far.

The 448 is `(64 - 8) * 64 / 8`, from the weights 8 and 64.

The Altair beacon chain specification sets these weights, §Constants, Incentivization weights. -/
structure ChainCharge (start : RunStart) (step : BlockStep) (budget startEpoch blocks : Nat)
    {fork : Fork} (state : BeaconState preset fork) (whistled raised : Nat) : Prop where
  /-- A whistleblower reward is at most the slashed effective balance over 512.

  The Phase 0 beacon chain specification sets 512, §Presets, Rewards and penalties. -/
  quotient : 512 * whistled ≤ raised
  /-- The slashed balances are within their start plus their rise. -/
  slashed : slashedBalanceSum state ≤ start.slashed + raised
  /-- Times 448, the supply is within the bound so far times 448, plus the capped weight.

  The bound so far counts the blocks, and the rewards and the issuance of the past epochs.

  It also counts the whistleblower rewards so far, and a share for each validator that left. -/
  supply : 448 * (balanceSum state + pendingDepositSum state) ≤
    448 * ((start.afterBlocks step blocks).supply + ((getCurrentEpoch state).toNat - startEpoch) *
      (step.rewards + preset.epochIssuanceBeforeAltair budget) + whistled +
        preset.departureReward * departedSince state startEpoch) +
    min (flagRewardWeight preset (blockPerIncrement preset state) state)
      (448 * (step.rewards +
        preset.departureReward * departingAt state (getCurrentEpoch state).toNat))
  /-- Times 448, the potential without the slashed balances, plus their rise, is within a bound.

  The bound is that of the supply plus twice the budget, times 448, plus the capped weight.

  Before Electra the left side also counts the budget, for what the upgrade to Electra queues. -/
  potential : 448 * (sharedPotential state (getCurrentEpoch state).toNat + raised +
      if fork < .pectra then budget else 0) ≤
    448 * ((start.afterBlocks step blocks).supply + 2 * budget +
      ((getCurrentEpoch state).toNat - startEpoch) *
        (step.rewards + preset.epochIssuanceBeforeAltair budget) + whistled +
          preset.departureReward * departedSince state startEpoch) +
    min (flagRewardWeight preset (blockPerIncrement preset state) state)
      (448 * (step.rewards +
        preset.departureReward * departingAt state (getCurrentEpoch state).toNat))

/-- The facts that each state of a chain of slots and blocks keeps.

The chain starts at a given epoch, and the bounds count the epochs since then.

They start from the bounds of the run, raised by the blocks of the chain so far.

The supply is also raised by the rewards that blocks pay for attestations, once in each epoch. -/
structure ChainHolds (config : Config) (start : RunStart) (step : BlockStep)
    (budget startEpoch blocks : Nat) {fork : Fork} (state : BeaconState preset fork) : Prop where
  /-- The state is at the first epoch of the chain or later. -/
  started : startEpoch ≤ (getCurrentEpoch state).toNat
  /-- The state keeps the invariant of the state transition. -/
  invariant : Invariant state
  /-- The state keeps its shape. -/
  shaped : Shaped state
  -- Before Altair, the pending attestations are as block processing stored and checked them.
  /-- Each pending attestation has its slot in its epoch, a nonzero delay, and a known proposer. -/
  wellFormed : PendingWellFormed state
  /-- The committee and the signers of each pending attestation succeed. -/
  resolved : PendingResolved config state
  /-- In the first two epochs after genesis, the two justified checkpoints are equal. -/
  early : JustifiedEarly state
  /-- Each pending attestation has the target and the source that its block checked. -/
  voted : PendingVoted config Set.univ state
  -- At most one block lands in each slot, so the slots since the start bound the number of blocks.
  /-- The blocks so far are at most one for each slot since the start of the first epoch. -/
  counted : blocks ≤ state.slot.toNat + 1 - startEpoch * preset.SLOTS_PER_EPOCH.toNat
  /-- The bounds hold after the epochs since the first one.

  They are raised by the blocks so far, and by the rewards of those epochs and the current one. -/
  bounded : RunBounded config
    (start.afterChain step blocks ((getCurrentEpoch state).toNat - startEpoch)) budget
    ((getCurrentEpoch state).toNat - startEpoch) state
  -- In an epoch, the blocks pay at most the rise of the weight of the flags, over 448.
  --
  -- That weight starts at zero or more, so the rises add up to at most the weight now.
  --
  -- The bounds then count the rewards of the past epochs, and not the current one.
  --
  -- The 448 is `(64 - 8) * 64 / 8`, from the weights 8 and 64.
  --
  -- The weights: Altair beacon chain specification, §Constants, Incentivization weights.
  /-- Some whistleblower rewards and some rise of the slashed balances bound the slashings so far.

  The supply and the potential stay within the bounds that they raise. -/
  charged : ∃ whistled raised, ChainCharge start step budget startEpoch blocks state whistled raised
  /-- Each slashed validator has an assigned exit. -/
  exiting : SlashedExitAssigned state
  /-- The pending consolidations are ordered, and each names two different validators. -/
  queued : PendingConsolidationsSound config state
  /-- Each validator with a participation flag set is active at the epoch of the flag. -/
  flagged : FlagsActive state

/-- Before any block, the slashings of a chain have charged nothing. -/
theorem ChainCharge.zero
    -- The start of the bounds, the block step, the budget and the first epoch of the chain.
    {start : RunStart} {step : BlockStep} {budget startEpoch : Nat}
    {fork : Fork} {state : BeaconState preset fork}
    -- The supply is within the start plus the issuance of the epochs since the first one.
    (supplied : balanceSum state + pendingDepositSum state ≤
      start.supply + ((getCurrentEpoch state).toNat - startEpoch) *
        preset.epochIssuanceBeforeAltair budget)
    -- The slashed balances are within the start.
    (slashed : slashedBalanceSum state ≤ start.slashed)
    -- Each validator has a balance.
    (matched : BalancesMatch state)
    -- The effective balances are within the budget.
    (budgeted : effectiveBalanceSum state ≤ budget) :
    -- With no block, no whistleblower reward and no rise of the slashed balances, the charge holds.
    ChainCharge start step budget startEpoch 0 state 0 0 := by
  have shared := sharedPotential_le_supply state (getCurrentEpoch state).toNat matched
  have slack : (if fork < .pectra then budget else 0) ≤ budget := by split <;> omega
  have split := Nat.mul_add ((getCurrentEpoch state).toNat - startEpoch) step.rewards
    (preset.epochIssuanceBeforeAltair budget)
  refine ⟨Nat.le_refl _, by omega, ?_, ?_⟩ <;> simp only [RunStart.afterBlocks] <;> omega

/-- Within the blocks and the epochs of a chain, the charge stays within the top of the potential.
-/
theorem ChainCharge.le_top
    -- The start of the bounds, the block step, the counts of the chain and the charge so far.
    {start : RunStart} {step : BlockStep}
    {budget epochs startEpoch blocks whistled raised : Nat} {fork : Fork}
    {state : BeaconState preset fork}
    -- The slashings so far charged `whistled` rewards and a rise `raised` of the slashed balances.
    (charge : ChainCharge start step budget startEpoch blocks state whistled raised)
    -- The blocks are at most the most blocks of the epochs.
    (within : blocks ≤ preset.chainBlocks epochs)
    -- The epochs since the first one are at most `epochs`.
    (le : (getCurrentEpoch state).toNat - startEpoch ≤ epochs)
    -- The shares of the validators that left the active set, or leave now, fit the departure bound.
    (departed : preset.departureReward *
      (departedSince state startEpoch + departingAt state (getCurrentEpoch state).toNat) ≤
        step.departures) :
    -- Times 511, the whistleblower rewards are at most the top of the potential.
    --
    -- 512 times the rewards is at most the rise, which is at most the top plus the rewards.
    --
    -- The 512: Phase 0 beacon chain specification, §Presets, Rewards and penalties.
    511 * whistled ≤ start.potentialTop preset step budget epochs ∧
      -- The rise of the slashed balances is at most that top plus the whistleblower rewards.
      raised ≤ start.potentialTop preset step budget epochs + whistled := by
  have potential := charge.potential
  have quotient := charge.quotient
  -- The capped weight is at most the rewards of one epoch and the shares leaving now, times 448.
  --
  -- The 448 is `(64 - 8) * 64 / 8`, from the weights 8 and 64.
  --
  -- The weights: Altair beacon chain specification, §Constants, Incentivization weights.
  have capped := Nat.min_le_right
    (flagRewardWeight preset (blockPerIncrement preset state) state)
    (448 * (step.rewards +
      preset.departureReward * departingAt state (getCurrentEpoch state).toNat))
  rw [Nat.mul_add] at departed
  have blocksLe := Nat.mul_le_mul_right step.supply within
  have epochsLe := Nat.mul_le_mul_right (step.rewards + preset.epochIssuanceBeforeAltair budget) le
  have split := Nat.add_one_mul epochs (step.rewards + preset.epochIssuanceBeforeAltair budget)
  simp only [RunStart.afterBlocks] at potential
  unfold RunStart.potentialTop
  constructor <;> omega

/-! ## One empty slot -/

/-- The caching of a slot keeps the pending attestations resolved. -/
private theorem PendingResolved.of_processSlot {fork : Fork}
    {state cached : BeaconState preset fork}
    (resolved : PendingResolved config state) (computed : processSlot state = .ok cached) :
    PendingResolved config cached := by
  obtain ⟨_, cachedEq⟩ := processSlot_ok computed
  intro before attestation member
  rw [cachedEq] at member
  obtain ⟨signers, ok⟩ := resolved before attestation member
  refine ⟨signers, ?_⟩
  unfold getPendingAttestingIndices at ok ⊢
  rw [CommitteesKept.of_eq (state := state) (other := cached) Iff.rfl (by rw [cachedEq])
    (by rw [cachedEq]) (computeEpochAtSlot preset attestation.data.slot) attestation.data.slot
    attestation.data.index rfl]
  exact ok

/-- The caching of a slot keeps the facts of a chain. -/
private theorem ChainHolds.of_processSlot {start : RunStart} {step : BlockStep}
    {budget startEpoch blocks : Nat} {fork : Fork} {state cached : BeaconState preset fork}
    (holds : ChainHolds config start step budget startEpoch blocks state)
    (computed : processSlot state = .ok cached) :
    ChainHolds config start step budget startEpoch blocks cached := by
  have frame := frame_processSlot computed
  have resolved := holds.resolved.of_processSlot computed
  have voted := holds.voted.of_processSlot computed
  have blocksLe := holds.counted
  have bounded := holds.bounded.of_processSlot computed
  have invariant := frame.invariant holds.invariant
  have early := holds.early.of_frame frame
  obtain ⟨whistled, raised, charge⟩ := holds.charged
  obtain ⟨_, rfl⟩ := processSlot_ok computed
  have shaped := holds.shaped
  exact ⟨holds.started, invariant, ⟨shaped.balancesMatch, shaped.participationMatches,
    shaped.inactivityScoresMatch, shaped.capped, shaped.inside⟩, holds.wellFormed, resolved,
    early, voted, blocksLe, bounded,
    ⟨whistled, raised, charge.quotient, charge.slashed, charge.supply, charge.potential⟩,
    holds.exiting, holds.queued, holds.flagged⟩

/-- A state of a chain within its epochs meets the conditions of a run at its blocks. -/
theorem ChainHolds.run
    -- The start of the bounds, the block step, the counts of the chain, and a state.
    {start : RunStart} {step : BlockStep}
    {budget epochs lastEpoch startEpoch blocks : Nat} {fork : Fork}
    {state : BeaconState preset fork}
    -- The chain meets its conditions.
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The state keeps the facts of the chain, after `blocks` blocks.
    (holds : ChainHolds config start step budget startEpoch blocks state)
    -- The current epoch is at most the first epoch of the chain plus `epochs`.
    (counted : (getCurrentEpoch state).toNat ≤ startEpoch + epochs) :
    -- The conditions of a run hold, raised by the blocks so far and the epochs since the first.
    RunConditions preset config
      (start.afterChain step blocks ((getCurrentEpoch state).toNat - startEpoch)) budget epochs
      lastEpoch := by
  have blocksLe := holds.counted
  refine conditions.at ?_ (by omega)
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    have := conditions.run.slots
    omega
  rw [getCurrentEpoch_toNat] at counted
  -- The slot is before the end of the last epoch of the chain.
  have below := (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_of_le counted)
  have split : (startEpoch + epochs + 1) * preset.SLOTS_PER_EPOCH.toNat =
      startEpoch * preset.SLOTS_PER_EPOCH.toNat + preset.chainBlocks epochs := by
    unfold Preset.chainBlocks
    rw [Nat.add_assoc, Nat.add_mul]
  rw [Nat.succ_eq_add_one, split] at below
  omega

/-- An epoch of the run, plus one and the longest lookahead, is at most the exit ceiling there. -/
theorem RunConditions.first_le_ceilingAt {start : RunStart}
    {budget epochs lastEpoch startEpoch epoch : Nat}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch) (started : startEpoch ≤ epoch) :
    epoch + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
      start.ceilingAt preset budget (epoch - startEpoch) := by
  have firstStart := conditions.firstStart
  have step : epoch - startEpoch ≤ (epoch - startEpoch) * start.exitStep preset budget :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  unfold RunStart.ceilingAt
  omega

/-- A chain of upgrades extends by one more due upgrade. -/
private theorem UpgradesPass.snoc {first reached : ForkedBeaconState preset}
    {next : {post : ForkedBeaconState preset // reached.fork < post.fork}}
    (pass : UpgradesPass config checks first reached) (due : upgradeDue config reached = true)
    (computed : upgradeNext config checks reached = .ok next) :
    UpgradesPass config checks first next.val := by
  induction pass with
  | refl forked => exact .step due computed (.refl _)
  | step stepDue stepOk rest ih => exact .step stepDue stepOk (ih due computed)

/-- What the slashings of a chain have charged, at the first slot of an epoch.

The bounds need no weight of the flags there: the rewards of the epochs so far count them. -/
private structure FreshCharge (start : RunStart) (step : BlockStep) (budget startEpoch blocks : Nat)
    {fork : Fork} (state : BeaconState preset fork) (whistled raised : Nat) : Prop where
  /-- A whistleblower reward is at most the slashed effective balance over 512.

  The Phase 0 beacon chain specification sets 512, §Presets, Rewards and penalties. -/
  quotient : 512 * whistled ≤ raised
  /-- The slashed balances are within their start plus their rise. -/
  slashed : slashedBalanceSum state ≤ start.slashed + raised
  /-- The supply is within the bound so far. -/
  supply : balanceSum state + pendingDepositSum state ≤
    (start.afterBlocks step blocks).supply + ((getCurrentEpoch state).toNat - startEpoch) *
      (step.rewards + preset.epochIssuanceBeforeAltair budget) + whistled +
        preset.departureReward * departedSince state startEpoch
  /-- The potential without the slashed balances, plus their rise, is within its bound so far. -/
  potential : sharedPotential state (getCurrentEpoch state).toNat + raised +
      (if fork < .pectra then budget else 0) ≤
    (start.afterBlocks step blocks).supply + 2 * budget +
      ((getCurrentEpoch state).toNat - startEpoch) *
        (step.rewards + preset.epochIssuanceBeforeAltair budget) + whistled +
          preset.departureReward * departedSince state startEpoch

/-- The bounds at the first slot of an epoch give those of a chain, with any weight. -/
private theorem FreshCharge.charge {start : RunStart} {step : BlockStep}
    {budget startEpoch blocks whistled raised : Nat} {fork : Fork}
    {state : BeaconState preset fork}
    (fresh : FreshCharge start step budget startEpoch blocks state whistled raised) :
    ChainCharge start step budget startEpoch blocks state whistled raised := by
  have supply := fresh.supply
  have potential := fresh.potential
  exact ⟨fresh.quotient, fresh.slashed, by omega, by omega⟩

/-- The upgrades due at a slot do not raise the potential without slashed balances, plus a slack.

The slack is the budget before Electra, and zero from Electra.

The supply must be within the budget, which covers what the upgrade to Electra queues. -/
private theorem processUpgrades_sharedPotential_le {forked after : ForkedBeaconState preset}
    {budget : Nat} (caps : CapOrder preset) (shaped : Shaped forked.state)
    (budgeted : balanceSum forked.state + pendingDepositSum forked.state ≤ budget)
    (computed : processUpgrades config checks forked = .ok after) (epoch : Nat) :
    sharedPotential after.state epoch + (if after.fork < .pectra then budget else 0) ≤
      sharedPotential forked.state epoch + (if forked.fork < .pectra then budget else 0) := by
  refine (processUpgrades_induction
    (property := fun state => Shaped state.state ∧
      balanceSum state.state + pendingDepositSum state.state ≤ budget ∧
      sharedPotential state.state epoch + (if state.fork < .pectra then budget else 0) ≤
        sharedPotential forked.state epoch + (if forked.fork < .pectra then budget else 0))
    (fun {pre post} ⟨held, supplied, bound⟩ stepOk => ?_) ⟨shaped, budgeted, Nat.le_refl _⟩
    computed).2.2
  obtain ⟨supplyLe, slashedEq⟩ := upgradeNext_supply_le stepOk
  refine ⟨upgradeNext_shaped caps stepOk held, supplyLe.trans supplied, Nat.le_trans ?_ bound⟩
  have rise := upgradeNext_supplyPotential_le caps held stepOk epoch
  rw [supplyPotential_eq_shared, supplyPotential_eq_shared, slashedEq] at rise
  have forward := post.property
  by_cases dencun : pre.fork = .dencun
  -- The upgrade to Electra queues at most the balances, within the budget, and the slack goes.
  · have later : ¬ post.val.fork < .pectra := by
      have after : Fork.dencun < post.val.fork := dencun ▸ forward
      revert after
      generalize post.val.fork = fork
      cases fork <;> decide
    have excess := slashedExcess_le_balanceSum held.balancesMatch
    rw [ite_eq_left dencun] at rise
    rw [ite_eq_right later, ite_eq_left (by rw [dencun]; decide)]
    omega
  · rw [ite_eq_right dencun] at rise
    by_cases early : post.val.fork < .pectra
    · rw [ite_eq_left early, ite_eq_left (show pre.fork < .pectra from Nat.lt_trans forward early)]
      omega
    · rw [ite_eq_right early]
      omega

/-- One slot keeps the facts of a chain, before the upgrades of the slot it reaches. -/
private theorem ChainHolds.of_advanceSlot
    -- The start of the bounds, the block step, the counts of the chain, and two states.
    {start : RunStart} {step : BlockStep}
    {budget epochs lastEpoch startEpoch blocks : Nat} {fork : Fork}
    {state advanced : BeaconState preset fork}
    -- The chain meets its conditions.
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The chain ends by the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch)
    -- The state keeps the facts of the chain, after `blocks` blocks.
    (holds : ChainHolds config start step budget startEpoch blocks state)
    -- The epoch of the next slot is at most the first epoch of the chain plus the epochs.
    (within : (state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- At the end of an epoch, the signers hold at most the active balance.
    (signers : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot state = .ok cached → SignersWithinActive config cached)
    -- The slot takes `state` to `advanced`.
    (computed : advanceSlot config checks state = .ok advanced) :
    -- The state reached keeps the facts of the chain.
    ChainHolds config start step budget startEpoch blocks advanced ∧
      -- Take the case that the slot reached starts an epoch.
      (advanced.slot.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 →
        -- A stronger bound on the supply holds there, with the rewards of past epochs only.
        (∃ whistled raised, FreshCharge start step budget startEpoch blocks advanced whistled
          raised) ∧ QuietCurrent advanced ∧ 0 < (getCurrentEpoch advanced).toNat) := by
  have stateEpoch := getCurrentEpoch_toNat state
  have advancedEpoch := getCurrentEpoch_toNat advanced
  have slot := advanceSlot_slot computed
  have bounded := holds.bounded
  have run := holds.run conditions (by
    rw [stateEpoch]
    exact (Nat.div_le_div_right (Nat.le_succ _)).trans within)
  have invariant := (advanceSlot_invariant holds.invariant computed).1
  have shaped := advanceSlot_shaped computed holds.shaped
  have wellFormed := holds.wellFormed.of_advanceSlot computed
  have flagged := holds.flagged.of_advanceSlot computed
  have resolved := holds.resolved.of_advanceSlot run.apart holds.wellFormed computed
  have early := holds.early.of_advanceSlot computed
  have voted : PendingVoted config Set.univ advanced := by
    by_cases before : fork < .altair
    · exact holds.voted.of_advanceSlot before run.apart holds.early computed
    · exact PendingVoted.of_altair (Nat.le_of_not_lt before) advanced
  -- The epoch moves on by at most one.
  have moves : (getCurrentEpoch advanced).toNat = (getCurrentEpoch state).toNat ∨
      (getCurrentEpoch advanced).toNat = (getCurrentEpoch state).toNat + 1 := by
    rw [advancedEpoch, stateEpoch, slot, Nat.succ_div]
    split <;> simp
  have started : startEpoch ≤ (getCurrentEpoch advanced).toNat := by
    have := holds.started
    omega
  -- An empty slot keeps the count of blocks, and the bound on it only grows.
  have counted : blocks ≤ advanced.slot.toNat + 1 - startEpoch * preset.SLOTS_PER_EPOCH.toNat := by
    have := holds.counted
    rw [slot]
    omega
  obtain ⟨whistled, raised, charge⟩ := holds.charged
  -- A slot keeps the assigned exits of slashed validators and the order of the pending queue.
  have exiting := (Internal.CapStep.advanceSlot computed).slashed_exit_assigned run.withdrawable
    holds.exiting
  have queued := holds.queued.advanceSlot computed
  -- The slot keeps activity up to the current epoch, so who left the active set stays.
  have kept := activeKept_advanceSlot computed
  have fixedLe := UInt64.le_iff_toNat_le.mp (getCurrentEpoch_le_activityFixedEpoch state)
  obtain ⟨slotRun, advancedEq⟩ := advanceSlot_steps computed
  have sum := slotRun.next_toNat
  have cachedHolds := holds.of_processSlot slotRun.cachedOk
  have cachedBounded := bounded.of_processSlot slotRun.cachedOk
  have cachedEpoch : (getCurrentEpoch slotRun.cached).toNat = (getCurrentEpoch state).toNat := by
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, processSlot_slot slotRun.cachedOk]
  have nextEpoch : (getCurrentEpoch advanced).toNat =
      slotRun.next.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    rw [advancedEq]
    exact getCurrentEpoch_toNat _
  obtain ⟨boundary, epochedOk⟩ | ⟨inside, unchanged⟩ :=
    processEpochIfLastSlot_cases slotRun.epochedOk
  · subst advancedEq
    have crossed := nextSlot_epoch_of_boundary sum boundary
    have nextIs : (state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat =
        (getCurrentEpoch state).toNat + 1 := by
      rw [← sum, crossed, stateEpoch]
    have startedState := holds.started
    have boundaryNat : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 := by
      have := congrArg UInt64.toNat boundary
      rwa [UInt64.toNat_mod, sum] at this
    -- The epoch keeps the bounds at the rewards of the epochs so far, one epoch further on.
    have epochBounded := RunBounded.of_processEpoch_of_run run cachedBounded
      cachedHolds.invariant cachedHolds.shaped cachedHolds.resolved (by omega)
      (by rw [cachedEpoch]; exact run.first_le_ceilingAt fits holds.started)
      (signers boundaryNat slotRun.cached slotRun.cachedOk) epochedOk
    have elapsed : (getCurrentEpoch slotRun.result).toNat - startEpoch =
        (getCurrentEpoch state).toNat - startEpoch + 1 := by
      omega
    have advancedIs : (getCurrentEpoch slotRun.result).toNat =
        (getCurrentEpoch state).toNat + 1 := by
      omega
    -- The epoch raises the supply and the potential by at most the issuance.
    have effectiveLe := cachedBounded.effective_le run (by omega)
    have budgeted :
        max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum slotRun.cached) ≤
        budget := max_le ((le_max_left _ _).trans run.effectiveStart) effectiveLe
    have tripled := run.tripled
    have within := (RunBounded.size_le cachedBounded).trans run.load.1
    have supplied := processEpoch_supply_le_of_signers within (increment_pos run.positive)
      run.fit.perIncrement (by omega) budgeted cachedHolds.shaped.participationMatches
      cachedHolds.resolved (signers boundaryNat slotRun.cached slotRun.cachedOk) epochedOk
    have potential := processEpoch_supplyPotential_le within (increment_pos run.positive)
      run.fit.perIncrement (by omega) budgeted cachedHolds.invariant.balancesMatch
      cachedHolds.queued.invariant cachedHolds.shaped.participationMatches
      cachedHolds.resolved (signers boundaryNat slotRun.cached slotRun.cachedOk) epochedOk
    have slashedLe := processEpoch_slashedBalanceSum_le epochedOk
    rw [supplyPotential_eq_shared, supplyPotential_eq_shared, cachedEpoch] at potential
    -- Before the epoch, the capped weight is at most the rewards of one epoch.
    obtain ⟨whistled, raised, charge⟩ := cachedHolds.charged
    have capped := Nat.min_le_right
      (flagRewardWeight preset (blockPerIncrement preset slotRun.cached) slotRun.cached)
      (448 * (step.rewards +
        preset.departureReward * departingAt slotRun.cached (getCurrentEpoch slotRun.cached).toNat))
    -- The validators that leave at the epoch it ends join those that left before.
    have cachedKept : ActiveKept (activityFixedEpoch state) state slotRun.cached := by
      obtain ⟨writes, cachedEq⟩ := processSlot_ok slotRun.cachedOk
      rw [cachedEq]
      exact ActiveKept.of_validators rfl _
    have departingCached := departingAt_of_activeKept cachedKept (epoch :=
      (getCurrentEpoch state).toNat) fixedLe
    have departedCached := departedSince_of_activeKept cachedKept cachedEpoch
      (Nat.le_succ_of_le fixedLe) startEpoch
    have departedNext := departedSince_of_next kept advancedIs fixedLe startedState
    have shares : preset.departureReward *
        departedSince slotRun.result startEpoch =
        preset.departureReward * departedSince slotRun.cached startEpoch + preset.departureReward *
          departingAt slotRun.cached (getCurrentEpoch slotRun.cached).toNat := by
      rw [departedNext, Nat.mul_add, cachedEpoch, departingCached, departedCached]
    have supplyBefore := charge.supply
    have potentialBefore := charge.potential
    have slashedBefore := charge.slashed
    rw [cachedEpoch] at supplyBefore potentialBefore capped shares
    have splitBefore := Nat.mul_add ((getCurrentEpoch state).toNat - startEpoch) step.rewards
      (preset.epochIssuanceBeforeAltair budget)
    have splitAfter := Nat.mul_add ((getCurrentEpoch state).toNat - startEpoch + 1) step.rewards
      (preset.epochIssuanceBeforeAltair budget)
    have rewardsAfter := Nat.add_one_mul ((getCurrentEpoch state).toNat - startEpoch) step.rewards
    have issuanceAfter := Nat.add_one_mul ((getCurrentEpoch state).toNat - startEpoch)
      (preset.epochIssuanceBeforeAltair budget)
    have fresh : FreshCharge start step budget startEpoch blocks slotRun.result
        whistled raised := by
      refine ⟨charge.quotient, ?_, ?_, ?_⟩
      · exact slashedLe.trans slashedBefore
      · show balanceSum slotRun.epoched + pendingDepositSum slotRun.epoched ≤ _
        rw [elapsed]
        omega
      · show sharedPotential slotRun.epoched _ + raised + _ ≤ _
        rw [elapsed, advancedIs]
        omega
    refine ⟨⟨started, invariant, shaped, wellFormed, resolved, early, voted,
      counted, ?_,
      ⟨whistled, raised, fresh.charge⟩, exiting, queued, flagged⟩,
      fun _ => ⟨⟨whistled, raised, fresh⟩,
        advanceSlot_quietCurrent_of_lt computed (by omega), by omega⟩⟩
    rw [elapsed]
    exact (epochBounded.withSlot slotRun.next).afterChain_mono (Nat.le_succ _)
  · -- Without the epoch step, the state after the slot is the cached state at the next slot.
    obtain ⟨writes, cachedEq⟩ := processSlot_ok slotRun.cachedOk
    have resultEq : advanced = { writes.apply state with slot := slotRun.next } := by
      rw [advancedEq, AdvanceSlotRun.result, unchanged, cachedEq]
    subst resultEq
    rw [cachedEq] at cachedBounded
    have same := nextSlot_epoch_of_inside sum inside
    have elapsed :
        (getCurrentEpoch { writes.apply state with slot := slotRun.next }).toNat - startEpoch =
        (getCurrentEpoch state).toNat - startEpoch := by
      omega
    have insideNat : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat ≠ 0 := by
      intro zero
      apply inside
      rw [← UInt64.toNat_inj, UInt64.toNat_mod, sum]
      simpa using zero
    obtain ⟨-, epochSame, -, -, -, perIncrement, weight⟩ := advanceSlot_flagsKept computed insideNat
    refine ⟨⟨started, invariant, shaped, wellFormed, resolved, early, voted,
      counted, ?_,
      ⟨whistled, raised, ?_⟩, exiting, queued, flagged⟩,
      fun zero => absurd (by rw [← sum]; exact zero) insideNat⟩
    · rw [elapsed]
      exact cachedBounded.withSlot slotRun.next
    · -- A slot inside an epoch keeps the supply, the potential and the weight of the flags.
      have epochEq : (getCurrentEpoch { writes.apply state with slot := slotRun.next }).toNat =
          (getCurrentEpoch state).toNat := by
        rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
        exact same
      have departed := departedSince_of_activeKept kept epochEq
        (Nat.le_succ_of_le fixedLe) startEpoch
      have departing := departingAt_of_activeKept kept (epoch := (getCurrentEpoch state).toNat)
        fixedLe
      refine ⟨charge.quotient, charge.slashed, ?_, ?_⟩
      · rw [elapsed, perIncrement, weight, departed, epochEq, departing]
        exact charge.supply
      · rw [epochEq, perIncrement, weight, departed, departing]
        exact charge.potential

/-- The upgrades due at a slot keep activity before its epoch, which must be positive.

The upgrade to PQ exits each unregistered validator at the fork epoch, so not before it. -/
private theorem processUpgrades_activeKept {forked after : ForkedBeaconState preset}
    (computed : processUpgrades config checks forked = .ok after)
    (started : 0 < (getCurrentEpoch forked.state).toNat) :
    ActiveKept (getCurrentEpoch forked.state - 1) forked.state after.state :=
  (processUpgrades_induction
    (property := fun upgraded =>
      ActiveKept (getCurrentEpoch forked.state - 1) forked.state upgraded.state ∧
        upgraded.state.slot = forked.state.slot)
    (fun {pre} _ ⟨active, slot⟩ stepOk => by
      have epoch : getCurrentEpoch pre.state = getCurrentEpoch forked.state := by
        unfold getCurrentEpoch
        rw [slot]
      exact ⟨active.trans (epoch ▸ activeKept_upgradeNext_before stepOk (epoch ▸ started)),
        (upgradeFrame_upgradeNext stepOk).slot.trans slot⟩)
    ⟨ActiveKept.refl _ _, rfl⟩ computed).1

/-- The upgrades due at a slot keep the facts of a chain, while the epoch is within the chain. -/
private theorem ChainHolds.of_processUpgrades
    -- The start of the bounds, the block step, the counts of the chain, and two forked states.
    {start : RunStart} {step : BlockStep}
    {budget epochs lastEpoch startEpoch blocks : Nat} {forked after : ForkedBeaconState preset}
    -- The chain meets its conditions.
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The chain ends by the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch)
    -- The current epoch is at most the first epoch of the chain plus `epochs`.
    (counted : (getCurrentEpoch forked.state).toNat ≤ startEpoch + epochs)
    -- The state keeps the facts of the chain, after `blocks` blocks.
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    -- At the first slot of an epoch, the stronger bound on the supply holds.
    (fresh : forked.state.slot.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 →
      (∃ whistled raised, FreshCharge start step budget startEpoch blocks forked.state whistled
        raised) ∧ QuietCurrent forked.state ∧ 0 < (getCurrentEpoch forked.state).toNat)
    (backlog : .pq ≤ after.fork → ConsolidationBacklogBounded config forked.state)
    -- The upgrades due take `forked` to `after`.
    (computed : processUpgrades config checks forked = .ok after) :
    -- The state after the upgrades keeps the facts of the chain.
    ChainHolds config start step budget startEpoch blocks after.state := by
  by_cases due : upgradeDue config forked = true
  swap
  · -- With no upgrade due, the state stays as it is.
    rw [processUpgrades] at computed
    simp only [due, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq]
      at computed
    subst computed
    exact holds
  -- An upgrade is due only at the first slot of an epoch, and before PQ.
  have first : forked.state.slot.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 := by
    simp only [upgradeDue, Bool.and_eq_true, beq_iff_eq] at due
    have := congrArg UInt64.toNat due.1
    simpa [UInt64.toNat_mod] using this
  have early : forked.fork < .pq := by
    obtain ⟨fork, state⟩ := forked
    cases fork <;> first
      | (dsimp only; decide)
      | simp [upgradeDue, Config.nextConsensusFork] at due
  obtain ⟨⟨whistled, raised, charge⟩, quiet, positive⟩ := fresh first
  have slotEq := processUpgrades_slot computed
  have epochEq : getCurrentEpoch after.state = getCurrentEpoch forked.state := by
    unfold getCurrentEpoch
    rw [slotEq]
  have bounded := holds.bounded
  have run := holds.run conditions counted
  have budgeted := bounded.effective_le run (by omega)
  have firstLe := run.first_le_ceilingAt fits holds.started
  -- The supply before the upgrades is within the budget, which covers what Electra queues.
  have supplyBudget := run.supply_le_budget
  have supplyBounded := bounded.supply
  have issuanceLe := Nat.mul_le_mul_right (preset.epochIssuanceBeforeAltair budget)
    (by omega : (getCurrentEpoch forked.state).toNat - startEpoch ≤ epochs)
  -- The upgrades reach PQ only at its fork epoch, which is then within the chain.
  have reached : .pq ≤ after.fork → config.PQ_FORK_EPOCH.toNat ≤ lastEpoch := fun late => by
    have atFork := (processUpgrades_epoch_of_pq (.inl early) computed).resolve_left
      (Nat.not_lt_of_le late)
    have : config.PQ_FORK_EPOCH.toNat ≤ (getCurrentEpoch forked.state).toNat := by
      simpa only [getCurrentEpoch, slotEq] using atFork
    omega
  have potentialLe := processUpgrades_sharedPotential_le (budget := budget) run.caps holds.shaped
    (by omega) computed (getCurrentEpoch forked.state).toNat
  obtain ⟨supplyLe, slashedEq⟩ := processUpgrades_supply_le computed
  have supplyBefore := charge.supply
  have potentialBefore := charge.potential
  -- The upgrades keep activity before the epoch, so who left the active set stays.
  have pred : (getCurrentEpoch forked.state - 1).toNat =
      (getCurrentEpoch forked.state).toNat - 1 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.toNat_one]; omega))
  have departed := departedSince_of_activeKept (processUpgrades_activeKept computed positive)
    (congrArg UInt64.toNat epochEq) (by omega) startEpoch
  have fresh : FreshCharge start step budget startEpoch blocks after.state whistled raised := by
    refine ⟨charge.quotient, slashedEq.trans_le charge.slashed, ?_, ?_⟩ <;>
      rw [epochEq, departed] <;> omega
  refine ⟨?_, (processUpgrades_invariant holds.invariant computed).1,
    processUpgrades_shaped run.caps computed holds.shaped,
    holds.wellFormed.of_processUpgrades computed, holds.resolved.of_processUpgrades computed,
    holds.early.of_processUpgrades computed, holds.voted.of_processUpgrades computed,
    by rw [slotEq]; exact holds.counted, ?_, ⟨whistled, raised, fresh.charge⟩,
    (Internal.CapStep.processUpgrades run.caps computed).slashed_exit_assigned
      run.withdrawable holds.exiting,
    holds.queued.processUpgrades computed (fun _ => run.withdrawable)
      (fun late => run.delays (reached late)) backlog,
    holds.flagged.of_processUpgrades holds.wellFormed computed fun _ _ => ⟨quiet, positive⟩⟩
  · rw [epochEq]
    exact holds.started
  · rw [epochEq]
    exact bounded.of_processUpgrades budgeted firstLe computed

/-- One slot of a chain keeps its facts, with the upgrades on the way. -/
theorem ChainHolds.of_advanceSlotAcross
    -- The start of the bounds, the block step, the counts of the chain, and two forked states.
    {start : RunStart} {step : BlockStep}
    {budget epochs lastEpoch startEpoch blocks : Nat} {forked next : ForkedBeaconState preset}
    -- The chain meets its conditions.
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The chain ends by the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch)
    -- The state keeps the facts of the chain, after `blocks` blocks.
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    -- The epoch of the next slot is at most the first epoch of the chain plus the epochs.
    (within : (forked.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- At the end of an epoch, the signers hold at most the active balance.
    (signers : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → SignersWithinActive config cached)
    (backlog : .pq ≤ next.fork → ConsolidationBacklogBounded config forked.state)
    -- The slot and the upgrades due take `forked` to `next`.
    (computed : advanceSlotAcross config checks forked = .ok next) :
    -- The state reached keeps the facts of the chain.
    ChainHolds config start step budget startEpoch blocks next.state := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
  have advancedEpoch : (getCurrentEpoch advanced).toNat ≤ startEpoch + epochs := by
    rw [getCurrentEpoch_toNat, advanceSlot_slot advancedOk]
    exact within
  obtain ⟨advancedHolds, fresh⟩ :=
    ChainHolds.of_advanceSlot conditions fits holds within signers advancedOk
  exact ChainHolds.of_processUpgrades (forked := ⟨forked.fork, advanced⟩) conditions fits
    advancedEpoch advancedHolds fresh (fun late => (backlog late).of_advanceSlot advancedOk)
    upgraded

/-- The upgrades keep the slot. -/
theorem UpgradesPass.slot {first reached : ForkedBeaconState preset}
    (pass : UpgradesPass config checks first reached) : reached.state.slot = first.state.slot := by
  induction pass with
  | refl => rfl
  | step _ computed _ ih => exact ih.trans (upgradeFrame_upgradeNext computed).slot

/-- At Heze, each state that the upgrades of a run of slots pass has its payments named.

That is, each valued pending payment there names a builder of the registry.

The facts on the payments of a run from genesis give it (`ForkedPaymentFacts.paymentsInside`).

A run before PQ has it by itself.
-/
def UpgradesPaid (config : Config) (checks : SignatureChecks) (forked : ForkedBeaconState preset)
    (count : Nat) : Prop :=
  ∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
    ∀ advanced, advanceSlot config checks reached.state = .ok advanced →
      ∀ upgrading, UpgradesPass config checks ⟨reached.fork, advanced⟩ upgrading →
        upgradeDue config upgrading = true → ForkedPaymentsInside upgrading

/-- A run of slots whose last slot is before the first epoch of PQ has its payments named. -/
theorem UpgradesPaid.of_lt_pq {forked : ForkedBeaconState preset} {count : Nat}
    (before : (forked.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat <
      config.PQ_FORK_EPOCH.toNat) :
    UpgradesPaid config checks forked count := by
  intro steps below reached reachedOk advanced advancedOk upgrading passes due
  refine ForkedPaymentsInside.of_lt_pq due (Nat.lt_of_le_of_lt ?_ before)
  rw [getCurrentEpoch_toNat, passes.slot]
  dsimp only
  rw [advanceSlot_slot advancedOk, advanceSlotsAcross_slot steps reachedOk]
  exact Nat.div_le_div_right (by omega)

/-- With a positive quorum, a run of slots keeps the facts on the payments. -/
private theorem paymentFacts_advanceSlotsAcross (positive : preset.PaymentQuorumPositive) :
    ∀ {steps : Nat} {forked reached : ForkedBeaconState preset}, ForkedPaymentFacts forked →
      advanceSlotsAcross config checks steps forked = .ok reached → ForkedPaymentFacts reached
  | 0, _, _, holds, computed => by
    simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact holds
  | _ + 1, _, _, holds, computed => by
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp computed
    exact paymentFacts_advanceSlotsAcross positive (holds.advanceSlotAcross positive nextOk)
      rest

/-- With a positive quorum, the upgrades that a slot passes keep the facts on the payments. -/
private theorem ForkedPaymentFacts.upgradesPass (positive : preset.PaymentQuorumPositive)
    {first reached : ForkedBeaconState preset} (pass : UpgradesPass config checks first reached)
    (holds : ForkedPaymentFacts first) : ForkedPaymentFacts reached := by
  induction pass with
  | refl => exact holds
  | step _ computed _ ih => exact ih (upgradeNext_paymentFacts positive holds computed)

/-- A run of slots from a state with the facts on the payments has its payments named.

The preset needs a positive payment quorum. -/
theorem UpgradesPaid.of_paymentFacts (positive : preset.PaymentQuorumPositive)
    {forked : ForkedBeaconState preset} {count : Nat} (holds : ForkedPaymentFacts forked) :
    UpgradesPaid config checks forked count := by
  intro _ _ reached reachedOk advanced advancedOk upgrading passes _
  have reachedHolds := paymentFacts_advanceSlotsAcross positive holds reachedOk
  exact ForkedPaymentFacts.paymentsInside (ForkedPaymentFacts.upgradesPass positive passes
    fun gloas => (reachedHolds gloas).advanceSlot positive advancedOk)

/-- A run of slots from the last state of a run from genesis has its payments named.

The preset needs a positive payment quorum and at least two slots in an epoch.

From Gloas, each registry of that state must hold at most 2^40 entries. -/
theorem UpgradesPaid.of_run (positive : preset.PaymentQuorumPositive)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {g x : ForkedBeaconState preset} {count : Nat}
    (genesis : Genesis config checks g) (run : Run config checks g x)
    (validatorsFit : .glamsterdam ≤ x.fork → x.state.validators.data.size ≤ 2 ^ 40)
    (buildersFit : ∀ gloas : .glamsterdam ≤ x.fork,
      (x.state.builders gloas).data.size ≤ 2 ^ 40) :
    UpgradesPaid config checks x count :=
  .of_paymentFacts positive (run.paymentFacts positive twoSlots genesis validatorsFit buildersFit)

/-- At each slot of a run of slots whose upgrades reach PQ, the consolidation backlog fits.

The backlog is read at the state before the slot; it binds only at the slot that enters PQ.

The bounds give it only while the exit ceiling stays small, so not at a mainnet budget.

A run whose last slot is before the first epoch of PQ has it by itself.
-/
def SlotBacklogsBounded (config : Config) (checks : SignatureChecks)
    (forked : ForkedBeaconState preset) (count : Nat) : Prop :=
  ∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
    ∀ next, advanceSlotAcross config checks reached = .ok next → .pq ≤ next.fork →
      ConsolidationBacklogBounded config reached.state

/-- A run of slots whose last slot is before the first epoch of PQ has its backlogs fit. -/
theorem SlotBacklogsBounded.of_lt_pq {forked : ForkedBeaconState preset} {count : Nat}
    (before : (forked.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat <
      config.PQ_FORK_EPOCH.toNat) :
    SlotBacklogsBounded config checks forked count := by
  intro steps below reached reachedOk next nextOk late electra early
  exfalso
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp nextOk
  -- Upgrades that reach PQ run at an epoch from the first epoch of PQ on.
  have atFork := (processUpgrades_epoch_of_pq (forked := ⟨reached.fork, advanced⟩) (.inl early)
    upgraded).resolve_left (Nat.not_lt_of_le late)
  have epochNext : (computeEpochAtSlot preset next.state.slot).toNat =
      next.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := getCurrentEpoch_toNat next.state
  have slotNext : next.state.slot.toNat = forked.state.slot.toNat + steps + 1 := by
    rw [processUpgrades_slot upgraded]
    dsimp only
    rw [advanceSlot_slot advancedOk, advanceSlotsAcross_slot steps reachedOk]
  rw [epochNext, slotNext] at atFork
  have := Nat.div_le_div_right (c := preset.SLOTS_PER_EPOCH.toNat)
    (by omega : forked.state.slot.toNat + steps + 1 ≤ forked.state.slot.toNat + count)
  omega

/-- On mainnet, every run of slots has its backlogs fit, since the fork epoch of PQ is far. -/
theorem SlotBacklogsBounded.mainnet {preset : Preset} {forked : ForkedBeaconState preset}
    {count : Nat} : SlotBacklogsBounded Config.mainnet checks forked count := by
  intro _ _ reached _ _ _ _ electra _
  have far : Config.mainnet.PQ_FORK_EPOCH.toNat = 2 ^ 64 - 1 := by decide
  have least : Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat = 256 := by decide
  have unregistered :
      Config.mainnet.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat = 2 ^ 14 := by decide
  have := (reached.state.earliestConsolidationEpoch electra).toNat_lt
  omega

/-- A run of slots that ends before PQ has its backlogs fit, since no slot reaches PQ. -/
theorem SlotBacklogsBounded.of_fork_lt_pq :
    ∀ {count : Nat} {forked final : ForkedBeaconState preset},
      advanceSlotsAcross config checks count forked = .ok final → final.fork < .pq →
      SlotBacklogsBounded config checks forked count
  | 0, _, _, _, _ => fun _ below => absurd below (Nat.not_lt_zero _)
  | count + 1, forked, final, computed, early => by
    obtain ⟨first, firstOk, rest⟩ := bind_ok_iff.mp computed
    intro steps below reached reachedOk next nextOk late
    cases steps with
    | zero =>
      simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at reachedOk
      subst reachedOk
      rw [firstOk] at nextOk
      cases nextOk
      exact absurd (Nat.le_trans late (fork_le_of_chainSteps (advanceSlotsAcross_chainSteps rest)))
        (Nat.not_le_of_lt early)
    | succ steps =>
      have shifted : advanceSlotsAcross config checks steps first = .ok reached := by
        simpa only [advanceSlotsAcross, firstOk, bind, Except.bind] using reachedOk
      exact SlotBacklogsBounded.of_fork_lt_pq rest early steps (by omega) reached shifted next
        nextOk late

/-- Slots that end before the next fork epoch stay at the fork of the state. -/
theorem advanceSlotsAcross_fork_of_before {fork : Fork} {slot : ℕ}
    -- No upgrade is due through `slot`.
    (early : ∀ next ∈ config.nextConsensusFork fork,
      slot < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) :
    -- The following holds for every count of slots and every two states `q` and `after`.
    ∀ (count : ℕ) {q : BeaconState preset fork} {after : ForkedBeaconState preset},
      -- The slots end by `slot`.
      q.slot.toNat + count ≤ slot →
      -- The slots succeed.
      advanceSlotsAcross config checks count { fork, state := q } = .ok after →
      -- The state reached is at the same fork.
      after.fork = fork
  | 0, _, _, _, computed => by
    simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    rfl
  | count + 1, q, after, within, computed => by
    obtain ⟨reached, reachedOk, rest⟩ := bind_ok_iff.mp computed
    rw [advanceSlotAcross_of_before fun next mem => by
      have := early next mem
      omega] at reachedOk
    cases advanced : advanceSlot config checks q with
    | error => simp [advanced, Except.map] at reachedOk
    | ok r =>
      simp only [advanced, Except.map, Except.ok.injEq] at reachedOk
      subst reachedOk
      exact advanceSlotsAcross_fork_of_before early count
        (by rw [advanceSlot_slot advanced]; omega) rest

/-- Slots that end before the next fork epoch have their backlogs fit, since none reaches PQ. -/
theorem SlotBacklogsBounded.of_before {fork : Fork} {slot count : ℕ}
    {q : BeaconState preset fork}
    -- No upgrade is due through `slot`.
    (early : ∀ next ∈ config.nextConsensusFork fork,
      slot < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The slots end by `slot`.
    (within : q.slot.toNat + count ≤ slot) :
    -- At each slot whose upgrades reach PQ, the consolidation backlog fits.
    SlotBacklogsBounded config checks { fork, state := q } count := by
  intro steps below reached reachedOk next nextOk late electra before
  exfalso
  have same := advanceSlotsAcross_fork_of_before early steps (by omega) reachedOk
  have slot := advanceSlotsAcross_slot steps reachedOk
  obtain ⟨_, r⟩ := reached
  dsimp only at same slot before nextOk
  subst same
  rw [advanceSlotAcross_of_before fun next mem => by
    have := early next mem
    omega] at nextOk
  cases advanced : advanceSlot config checks r with
  | error => simp [advanced, Except.map] at nextOk
  | ok after =>
    simp only [advanced, Except.map, Except.ok.injEq] at nextOk
    subst nextOk
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le before late)

/-- One slot of a chain succeeds, with the upgrades due at the slot it reaches. -/
theorem ChainHolds.advanceSlotAcross_exists_ok
    -- The encoding of the state of each fork is lawful.
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    -- Three lengths of the preset are positive.
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    -- The start of the bounds, the block step, the counts of the chain, and a forked state.
    {start : RunStart} {step : BlockStep} {budget epochs lastEpoch startEpoch blocks : Nat}
    {forked : ForkedBeaconState preset}
    -- The chain meets its conditions.
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The chain ends by the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch)
    -- The state keeps the facts of the chain, after `blocks` blocks.
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    -- From Gloas, the state is sized, so that the slot can take its root.
    (sized : .glamsterdam ≤ forked.fork → Serialization.Ssz.SszType.Sized forked.state)
    -- The epoch of the next slot is at most the first epoch of the chain plus the epochs.
    (within : (forked.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- If the slot ends an epoch, the signers there hold at most the active balance.
    (signers : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → SignersWithinActive config cached)
    -- At the end of an epoch, the draws of the epoch transition end.
    (draws : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → EpochDrawsEnd config checks cached)
    -- The draws of the upgrades due at the next slot end.
    (upgradeDraws : ∀ advanced, advanceSlot config checks forked.state = .ok advanced →
      ∀ upgrading, UpgradesPass config checks ⟨forked.fork, advanced⟩ upgrading →
        upgradeDue config upgrading = true → UpgradeDrawsEnd config upgrading)
    -- At Heze, a state that the upgrades pass has each valued pending payment name a builder.
    -- The facts on the payments give it (`ForkedPaymentFacts.paymentsInside`); the bounds do not.
    (paid : ∀ advanced, advanceSlot config checks forked.state = .ok advanced →
      ∀ upgrading, UpgradesPass config checks ⟨forked.fork, advanced⟩ upgrading →
        upgradeDue config upgrading = true → ForkedPaymentsInside upgrading)
    -- Before Altair, the epoch is within the limit before Altair.
    (limit : forked.fork < .altair →
      (getCurrentEpoch forked.state).toNat ≤ preset.epochLimitBeforeAltair) :
    -- The slot and the upgrades due succeed.
    ∃ next, advanceSlotAcross config checks forked = .ok next := by
  have started := holds.started
  have stateEpoch := getCurrentEpoch_toNat forked.state
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    have := conditions.run.slots
    omega
  have bounded := holds.bounded
  have run := holds.run conditions (by
    rw [stateEpoch]
    exact (Nat.div_le_div_right (Nat.le_succ _)).trans within)
  -- The next slot is before the end of the last epoch, so it fits in 64 bits.
  have slotFits : forked.state.slot.toNat + 1 < 2 ^ 64 := by
    have room := run.slotRoom
    have below := Nat.lt_div_mul_add (a := forked.state.slot.toNat + 1) positive
    have scaled : (forked.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat *
        preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat ≤
        (lastEpoch + preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  -- Before Gloas the preset bounds every count of the state.
  have stateSized : Serialization.Ssz.SszType.Sized forked.state :=
    if before : forked.fork < .glamsterdam then BeaconState.sized_of_lt before _
    else sized (Nat.le_of_not_lt before)
  obtain ⟨advanced, advancedOk⟩ := advanceSlot_exists_ok (config := config) (checks := checks)
    slotFits stateSized fun boundary cached cachedOk => by
      have cachedHolds := holds.of_processSlot cachedOk
      have cachedEpoch : (getCurrentEpoch cached).toNat = (getCurrentEpoch forked.state).toNat := by
        rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, processSlot_slot cachedOk]
      have cachedBounded := bounded.of_processSlot cachedOk
      have nextIs : (forked.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat =
          (getCurrentEpoch forked.state).toNat + 1 := by
        rw [stateEpoch]
        exact Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero boundary)
      exact processEpoch_exists_ok_of_run run cachedBounded cachedHolds.invariant
        cachedHolds.shaped cachedHolds.wellFormed cachedHolds.resolved
        (by omega) (by omega) (by rwa [processSlot_slot cachedOk])
        (by rw [cachedEpoch]; exact run.first_le_ceilingAt fits holds.started)
        (signers boundary cached cachedOk)
        (draws boundary cached cachedOk) (fun before => cachedEpoch ▸ limit before)
  have advancedHolds :=
    (ChainHolds.of_advanceSlot conditions fits holds within signers advancedOk).1
  have advancedEpoch : (getCurrentEpoch advanced).toNat ≤ startEpoch + epochs := by
    rw [getCurrentEpoch_toNat, advanceSlot_slot advancedOk]
    exact within
  have advancedSlot := advanceSlot_slot advancedOk
  -- The upgrades read the conditions of a run at the blocks of the state that the slot reaches.
  have advancedRun := advancedHolds.run conditions advancedEpoch
  have advancedBounded := advancedHolds.bounded
  -- Each due upgrade succeeds from a state that the upgrades pass through.
  obtain ⟨after, afterOk, -⟩ := processUpgrades_exists_ok (config := config) (checks := checks)
    (property := fun upgrading =>
      UpgradesPass config checks ⟨forked.fork, advanced⟩ upgrading ∧
        upgrading.state.slot = advanced.slot ∧
        RunBounded config
          (start.afterChain step blocks ((getCurrentEpoch advanced).toNat - startEpoch)) budget
          ((getCurrentEpoch advanced).toNat - startEpoch) upgrading.state ∧
        Shaped upgrading.state ∧ PendingResolved config upgrading.state ∧
        PendingVoted config Set.univ upgrading.state)
    ⟨.refl _, rfl, advancedBounded, advancedHolds.shaped, advancedHolds.resolved,
      advancedHolds.voted⟩
    (fun reached ⟨passes, slotEq, bounded, shaped, resolved, voted⟩ due => by
      have epochEq : getCurrentEpoch reached.state = getCurrentEpoch advanced := by
        unfold getCurrentEpoch
        rw [slotEq]
      have nonzero : reached.state.slot ≠ 0 := by
        intro zero
        have := congrArg UInt64.toNat (slotEq.symm.trans zero)
        simp only [UInt64.toNat_zero] at this
        omega
      have ready := UpgradeReady.of_run advancedRun bounded shaped resolved (by omega)
        (by rw [epochEq]; omega) (upgradeDraws advanced advancedOk reached passes due) due voted
        (fun _ => nonzero) (paid advanced advancedOk reached passes due)
      obtain ⟨next, nextOk⟩ := upgradeNext_exists_ok (config := config) (checks := checks)
        (fun _ => advancedRun.configPositive.churn) (fun _ => advancedRun.positive.increment) ready
      have altair := (upgradeNext_altair nextOk).1
      refine ⟨next, nextOk, passes.snoc due nextOk,
        (upgradeFrame_upgradeNext nextOk).slot.trans slotEq,
        bounded.of_upgradeNext (bounded.effective_le advancedRun (by omega))
          (by rw [epochEq]; exact advancedRun.first_le_ceilingAt fits advancedHolds.started)
          nextOk,
        upgradeNext_shaped advancedRun.caps nextOk shaped,
        PendingResolved.of_altair altair _, PendingVoted.of_altair altair _⟩)
  exact ⟨after, by simp only [advanceSlotAcross, advancedOk, bind, Except.bind]; exact afterOk⟩

end EthLib.Consensus
