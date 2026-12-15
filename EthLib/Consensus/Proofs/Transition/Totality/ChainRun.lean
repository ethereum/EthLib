module

public import EthLib.Consensus.Proofs.Transition.Totality.AltairWitness
public import EthLib.Consensus.Proofs.Transition.Totality.ChainBlock
public import EthLib.Consensus.Proofs.Transition.Totality.RunHypotheses
import EthLib.Consensus.Proofs.Transition.RootLinks
import EthLib.Consensus.Proofs.Transition.Totality.SignersBeforeAltair

/-!
# Proofs: every slot advance after a chain of bounded blocks succeeds

A chain starts from a state that keeps the facts of a chain.

Each of its blocks stays within the limits, and the transition accepts it.

Each block keeps the facts, with one more block in the count.

So the state at the end of the chain keeps them.

A run of slot steps and block steps keeps them too, and its next slot step succeeds.

From the state at the end of the chain, every slot advance within its epochs succeeds.

At the end of each epoch on the way, the signers must hold at most the active balance.

The draws must end, and a run before Altair must end within the epoch limit.

At Heze, the states that the upgrades pass must have their pending payments named.

On mainnet, the step covers the limits for 6500 epochs at a budget of `2^57` Gwei.

The chain then spends at most the mainnet allowance.

Before Gloas, the types of a mainnet body keep it within three of those limits.

The chain may start at any epoch up to `2^40`.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The chain -/

/-- The states that a chain of blocks reaches from a state, with its blocks and what they spend.

Each block stays within the limits, and the transition accepts it from the state before it.

At the end of each epoch before each block, the signers hold at most the active balance.

At a slot before a block that reaches PQ, the consolidation backlog fits. -/
inductive ChainReaches (config : Config) (checks : SignatureChecks) (limits : BlockLimits)
    (forked : ForkedBeaconState preset) : Nat → ChainSpend → ForkedBeaconState preset → Prop where
  /-- A chain with no block reaches the state it starts from, and spends nothing. -/
  | start : ChainReaches config checks limits forked 0 0 forked
  /-- A chain extends by one block that the transition accepts, and adds what it spends. -/
  | block {count : Nat} {spent : ChainSpend} {reached : ForkedBeaconState preset} {fork : Fork}
      {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
      {validateResult : Bool} {after : BeaconState preset fork}
      (prior : ChainReaches config checks limits forked count spent reached)
      (bounded : BlockBounded limits signed.message.body)
      (signers : SignersAtEnds config checks reached
        (signed.message.slot.toNat - reached.state.slot.toNat))
      (backlogs : SlotBacklogsBounded config checks reached
        (signed.message.slot.toNat - reached.state.slot.toNat))
      (computed :
        stateTransitionAcross config checks engine reached signed validateResult = .ok after) :
      ChainReaches config checks limits forked (count + 1) (spent + blockSpend signed.message.body)
        ⟨fork, after⟩

/-- The first of two amounts spent is within what their sum is within. -/
private theorem ChainSpend.le_of_add_le {first second whole : ChainSpend}
    (spent : first + second ≤ whole) : first ≤ whole :=
  ⟨Nat.le_of_add_right_le spent.1, Nat.le_of_add_right_le spent.2⟩

/-- The second of two amounts within the allowance is within what the first leaves of it. -/
private theorem BlockStep.le_spend_allowance {step : BlockStep} {first second : ChainSpend}
    (spent : first + second ≤ step.allowance) : second ≤ (step.spend first).allowance := by
  obtain ⟨depositsLe, loadLe⟩ := spent
  simp only [ChainSpend.add_deposits, ChainSpend.add_load] at depositsLe loadLe
  simp only [BlockStep.spend, ChainSpend.le_def, ChainSpend.sub_deposits, ChainSpend.sub_load]
  omega

/-- A chain of blocks keeps the facts of a chain, with its blocks counted.

What its blocks spend is within the allowance, and moves from the allowance into the start.

The step covers the limits, and the last slot of the chain is within its epochs.

The least inclusion delay and the withdrawal delay are positive.

The increment is at most the least balance to activate. -/
theorem ChainHolds.of_chainReaches {start : RunStart} {step : BlockStep} {limits : BlockLimits}
    {budget epochs lastEpoch startEpoch blocks count : Nat} {spent : ChainSpend}
    {forked reached : ForkedBeaconState preset}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch)
    (covers : step.Covers preset limits start budget epochs)
    (inclusion : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    (withdrawable : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    (reaches : ChainReaches config checks limits forked count spent reached)
    (spentLe : spent ≤ step.allowance)
    (within : reached.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs) :
    ChainHolds config (start.spend spent) (step.spend spent) budget startEpoch
      (blocks + count) reached.state := by
  induction reaches with
  | start =>
    rw [RunStart.spend_zero, BlockStep.spend_zero]
    exact holds
  | @block count prior reached fork engine signed validateResult after _ bounded signers backlogs
      computed priorHolds =>
    obtain ⟨later, afterSlot⟩ := stateTransitionAcross_slot computed
    have blockWithin :
        signed.message.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs := by
      rw [← afterSlot]
      exact within
    have priorLe : prior ≤ step.allowance := ChainSpend.le_of_add_le spentLe
    -- The block spends at most what the blocks before it left of the allowance.
    have blockLe : blockSpend signed.message.body ≤ (step.spend prior).allowance :=
      BlockStep.le_spend_allowance spentLe
    have next := ChainHolds.of_stateTransitionAcross (conditions.spend priorLe) fits
      (covers.spend priorLe) inclusion withdrawable activationIncrement
      (priorHolds priorLe ((Nat.div_le_div_right later.le).trans blockWithin))
      bounded blockLe blockWithin signers backlogs computed
    rw [RunStart.spend_spend, BlockStep.spend_spend] at next
    rw [← Nat.add_assoc]
    exact next

/-! ## A run with blocks -/

/-- What a step of a run spends: the deposits and the load of a block, and nothing for a slot. -/
def Step.spent {before after : ForkedBeaconState preset} :
    Step config checks before after → ChainSpend
  | .slot _ => 0
  | .block _ signed _ _ => blockSpend signed.message.body

/-- What the blocks of a run spend, added up. -/
def Run.spent {first : ForkedBeaconState preset} :
    {last : ForkedBeaconState preset} → Run config checks first last → ChainSpend
  | _, .nil => 0
  | _, .snoc pre step => pre.spent + step.spent

/-- A run whose steps spend nothing spends nothing. -/
theorem Run.spent_eq_zero {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (zero : ∀ {before after : ForkedBeaconState preset} (step : Step config checks before after),
      run.Contains step → step.spent = 0) : run.spent = 0 := by
  induction run with
  | nil => rfl
  | snoc pre step ih =>
    simp only [Run.spent, ih fun other member => zero other (.earlier member _),
      zero step (.last pre step)]
    rfl

/-- A step within the limits: the body of a block is within them, and a slot always is. -/
def Step.BlockBounded (limits : BlockLimits) {before after : ForkedBeaconState preset} :
    Step config checks before after → Prop
  | .slot _ => True
  | .block _ signed _ _ => EthLib.Consensus.BlockBounded limits signed.message.body

/-- A run whose blocks all stay within the limits. -/
def Run.BlocksBounded (limits : BlockLimits) {first last : ForkedBeaconState preset}
    (run : Run config checks first last) : Prop :=
  ∀ {before after : ForkedBeaconState preset} (step : Step config checks before after),
    run.Contains step → step.BlockBounded limits

/-- At a slot step that ends an epoch, the signers hold at most the active balance.

The condition reads the state before the step, with the roots cached.

A block step meets it. -/
def Step.SignersAtEnd {before after : ForkedBeaconState preset} :
    Step config checks before after → Prop
  | .slot _ => (before.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
    ∀ cached, processSlot before.state = .ok cached → SignersWithinActive config cached
  | .block .. => True

/-- A run whose signers hold at most the active balance at each slot step that ends an epoch. -/
def Run.SignersAtEnds {first last : ForkedBeaconState preset}
    (run : Run config checks first last) : Prop :=
  ∀ {before after : ForkedBeaconState preset} (step : Step config checks before after),
    run.Contains step → step.SignersAtEnd

/-- The signers of a run hold at most the active balance at each epoch end.

It assumes a condition on the exits in the state before each slot step that ends an epoch.

There, no unslashed validator that is active in the previous epoch exits at the current epoch.

It assumes well formed pending attestations at the first state.

Before Altair it also assumes a positive inclusion delay.

A real chain fails the condition at the end of an epoch in which such a validator exits. -/
theorem Run.signersAtEnds_of_noExitAtBoundary {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    -- Assume that, before Altair, the least inclusion delay is positive.
    (delay : first.fork < .altair → 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    -- Assume that the pending attestations of the first state are well formed.
    (wellFormed : PendingWellFormed first.state)
    -- Assume the condition on the exits in the state before each slot step that ends an epoch.
    (noExit : ∀ {before after : ForkedBeaconState preset}
      (ok : advanceSlotAcross config checks before = .ok after), run.Contains (.slot ok) →
      (before.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
        NoExitAtBoundary before.state) : run.SignersAtEnds := by
  intro before _ step member
  cases step with
  | slot ok =>
    intro ends cached cachedOk
    -- The pending attestations stay well formed up to the step, and from Altair they always are.
    have formed : PendingWellFormed before.state := by
      by_cases altair : .altair ≤ first.fork
      · exact .of_altair (Nat.le_trans altair (run.fork_le_of_contains member)) before.state
      · obtain ⟨pre, -, -⟩ := run.contains_split (.slot ok) member
        exact pendingWellFormed_of_chainSteps (delay (Nat.lt_of_not_le altair)) pre.chainSteps
          wellFormed
    exact (noExit ok member ends).signersWithinActive_of_processSlot formed cachedOk
  | block engine signed due ok => trivial

/-- A run keeps the facts of a chain, with its blocks counted.

Each block of the run stays within the limits, and what the blocks spend is within the allowance.

What the blocks spend moves from the allowance into the start.

At each slot step that ends an epoch, the signers hold at most the active balance.

If the first state is after its latest block header, one more block fits the count there. -/
theorem ChainHolds.of_run {start : RunStart} {step : BlockStep}
    {limits : BlockLimits} {budget epochs lastEpoch startEpoch blocks : Nat}
    {first last : ForkedBeaconState preset}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch)
    (covers : step.Covers preset limits start budget epochs)
    -- The least inclusion delay and the withdrawal delay are positive.
    (inclusion : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    (withdrawable : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The increment is at most the least balance to activate.
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    (holds : ChainHolds config start step budget startEpoch blocks first.state)
    -- Assume that one more block fits the count at a first state after its latest block header.
    --
    -- Such a state has no block at its slot, and the count is of the slots since the first epoch.
    (room : first.state.latestBlockHeader.slot < first.state.slot →
      blocks + 1 ≤ first.state.slot.toNat + 1 - startEpoch * preset.SLOTS_PER_EPOCH.toNat)
    (run : Run config checks first last)
    -- Each block of the run stays within the limits.
    (bounded : run.BlocksBounded limits)
    -- What the blocks of the run spend is within the allowance.
    (spentLe : run.spent ≤ step.allowance)
    -- At each slot step that ends an epoch, the signers hold at most the active balance.
    (signers : run.SignersAtEnds)
    -- Before each slot step of the run that reaches PQ, the consolidation backlog fits.
    (backlogs : ∀ {before after : ForkedBeaconState preset}
      (ok : advanceSlotAcross config checks before = .ok after), run.Contains (.slot ok) →
        .pq ≤ after.fork → ConsolidationBacklogBounded config before.state)
    -- The last slot of the run is within the epochs of the chain.
    (within : last.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs) :
    ChainHolds config (start.spend run.spent) (step.spend run.spent) budget startEpoch
      (blocks + run.blockCount) last.state := by
  induction run with
  | nil =>
    simp only [Run.spent, Run.blockCount, RunStart.spend_zero, BlockStep.spend_zero,
      Nat.add_zero]
    exact holds
  | @snoc middle last pre next ih =>
    have priorLe : pre.spent ≤ step.allowance := ChainSpend.le_of_add_le spentLe
    cases next with
    | slot ok =>
      have moved := (advanceSlotAcross_cases ok).1
      -- The slot keeps the facts, with the same count of blocks and nothing more spent.
      have priorHolds := ih (fun other member => bounded other (.earlier member _)) priorLe
        (fun other member => signers other (.earlier member _))
        (fun ok member => backlogs ok (.earlier member _))
        ((Nat.div_le_div_right (by omega)).trans within)
      have same : pre.spent + (0 : ChainSpend) = pre.spent := rfl
      simp only [Run.spent, Run.blockCount, Step.spent, same]
      exact ChainHolds.of_advanceSlotAcross (conditions.spend priorLe) fits priorHolds
        (by rw [← moved]; exact within) (signers (.slot ok) (.last pre _))
        (backlogs ok (.last pre _)) ok
    | @block fork before after engine signed due ok =>
      obtain ⟨applied, rfl⟩ := applySignedBlock_steps ok
      have blockOk := applied.processedOk
      obtain ⟨atSlot, fresh, -⟩ := processBlock_parentRoot blockOk
      have afterSlot : applied.result.slot = before.slot := (frame_processBlock blockOk).slot
      have priorHolds := ih (fun other member => bounded other (.earlier member _)) priorLe
        (fun other member => signers other (.earlier member _))
        (fun ok member => backlogs ok (.earlier member _))
        (by rw [← afterSlot]; exact within)
      -- The block spends at most what the blocks before it left of the allowance.
      have blockLe : blockSpend signed.message.body ≤ (step.spend pre.spent).allowance :=
        BlockStep.le_spend_allowance spentLe
      -- The header check puts the block after the latest block header, at a slot with no block.
      --
      -- The blocks of the run so far left that slot free, so one more block fits the count.
      have counted : blocks + pre.blockCount + 1 ≤
          before.slot.toNat + 1 - startEpoch * preset.SLOTS_PER_EPOCH.toNat := by
        have free : before.latestBlockHeader.slot < before.slot := atSlot ▸ fresh
        have slots := pre.blockCount_add_le
        simp only [free, ↓reduceIte] at slots
        have countedFirst := holds.counted
        have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
          have := conditions.run.slots
          omega
        have startSlot := startSlot_le_of_started positive holds.started
        split at slots
        · rename_i firstFree
          have := room firstFree
          omega
        · omega
      have next := ChainHolds.of_processBlock (conditions.spend priorLe) fits
        (covers.spend priorLe) inclusion withdrawable activationIncrement priorHolds
        (bounded (.block engine signed due ok) (.last pre _)) blockLe
        (by rw [← afterSlot]; exact within) counted blockOk
      rw [RunStart.spend_spend, BlockStep.spend_spend] at next
      simp only [Run.spent, Run.blockCount, Step.spent, ← Nat.add_assoc]
      exact next

/-- The slot step from the last state of a run with blocks succeeds, with the upgrades due.

The run starts from a state that keeps the facts of a chain.

Its steps meet the hypotheses of the chain.

The epoch of the next slot is within the epochs of the chain.

If the next slot ends an epoch, the signers hold at most the active balance and the draws end. -/
theorem advanceSlotAcross_exists_ok_of_run
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {start : RunStart} {step : BlockStep}
    {limits : BlockLimits} {budget epochs lastEpoch startEpoch blocks : Nat}
    {first last : ForkedBeaconState preset}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch)
    (covers : step.Covers preset limits start budget epochs)
    -- The least inclusion delay and the withdrawal delay are positive.
    (inclusion : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    (withdrawable : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The increment is at most the least balance to activate.
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    (holds : ChainHolds config start step budget startEpoch blocks first.state)
    -- Assume that one more block fits the count at a first state after its latest block header.
    --
    -- Such a state has no block at its slot, and the count is of the slots since the first epoch.
    (room : first.state.latestBlockHeader.slot < first.state.slot →
      blocks + 1 ≤ first.state.slot.toNat + 1 - startEpoch * preset.SLOTS_PER_EPOCH.toNat)
    (run : Run config checks first last)
    -- Each block of the run stays within the limits.
    (bounded : run.BlocksBounded limits)
    -- What the blocks of the run spend is within the allowance.
    (spentLe : run.spent ≤ step.allowance)
    -- At each slot step that ends an epoch, the signers hold at most the active balance.
    (signers : run.SignersAtEnds)
    -- Before each slot step of the run that reaches PQ, the consolidation backlog fits.
    (backlogs : ∀ {before after : ForkedBeaconState preset}
      (ok : advanceSlotAcross config checks before = .ok after), run.Contains (.slot ok) →
        .pq ≤ after.fork → ConsolidationBacklogBounded config before.state)
    -- From Gloas, the last state is sized, so that the slot can take its root.
    (sized : .glamsterdam ≤ last.fork → Serialization.Ssz.SszType.Sized last.state)
    -- The epoch of the next slot is at most the first epoch of the chain plus the epochs.
    (within : (last.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- If the next slot ends an epoch, the signers hold at most the active balance.
    (signersLast : (last.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot last.state = .ok cached → SignersWithinActive config cached)
    -- If the next slot ends an epoch, the draws of the epoch transition end.
    (draws : (last.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot last.state = .ok cached → EpochDrawsEnd config checks cached)
    -- The draws of the upgrades due at the next slot end.
    (upgradeDraws : ∀ advanced, advanceSlot config checks last.state = .ok advanced →
      ∀ upgrading, UpgradesPass config checks ⟨last.fork, advanced⟩ upgrading →
        upgradeDue config upgrading = true → UpgradeDrawsEnd config upgrading)
    -- At Heze, a state that the upgrades pass has each valued pending payment name a builder.
    (paid : ∀ advanced, advanceSlot config checks last.state = .ok advanced →
      ∀ upgrading, UpgradesPass config checks ⟨last.fork, advanced⟩ upgrading →
        upgradeDue config upgrading = true → ForkedPaymentsInside upgrading)
    -- Before Altair, the epoch is within the limit before Altair.
    (limit : last.fork < .altair →
      (getCurrentEpoch last.state).toNat ≤ preset.epochLimitBeforeAltair) :
    ∃ next, advanceSlotAcross config checks last = .ok next :=
  ChainHolds.advanceSlotAcross_exists_ok (conditions.spend spentLe) fits
    (ChainHolds.of_run conditions fits covers inclusion withdrawable activationIncrement holds
      room run bounded spentLe signers backlogs
      ((Nat.div_le_div_right (Nat.le_succ _)).trans within))
    sized within signersLast draws upgradeDraws paid limit

/-- The slot step after a run with blocks succeeds under a condition on the exits.

Under it, no unslashed validator active in the previous epoch exits at the current epoch.

It assumes the condition in the state before each slot step of the run that ends an epoch.

It assumes the condition in the last state too, if the next slot ends an epoch.

The condition replaces the two hypotheses on the signers of the slot step after a run with blocks.

Every other hypothesis of that slot step stays.

A real chain fails the condition at the end of an epoch in which such a validator exits. -/
theorem advanceSlotAcross_exists_ok_of_run_of_noExitAtBoundary
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {start : RunStart} {step : BlockStep}
    {limits : BlockLimits} {budget epochs lastEpoch startEpoch blocks : Nat}
    {first last : ForkedBeaconState preset}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch)
    (covers : step.Covers preset limits start budget epochs)
    -- The least inclusion delay and the withdrawal delay are positive.
    (inclusion : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    (withdrawable : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The increment is at most the least balance to activate.
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    (holds : ChainHolds config start step budget startEpoch blocks first.state)
    -- Assume that one more block fits the count at a first state after its latest block header.
    (room : first.state.latestBlockHeader.slot < first.state.slot →
      blocks + 1 ≤ first.state.slot.toNat + 1 - startEpoch * preset.SLOTS_PER_EPOCH.toNat)
    (run : Run config checks first last)
    -- Each block of the run stays within the limits.
    (bounded : run.BlocksBounded limits)
    -- What the blocks of the run spend is within the allowance.
    (spentLe : run.spent ≤ step.allowance)
    -- Assume the condition on the exits in the state before each slot step that ends an epoch.
    (noExit : ∀ {before after : ForkedBeaconState preset}
      (ok : advanceSlotAcross config checks before = .ok after), run.Contains (.slot ok) →
      (before.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
        NoExitAtBoundary before.state)
    -- Before each slot step of the run that reaches PQ, the consolidation backlog fits.
    (backlogs : ∀ {before after : ForkedBeaconState preset}
      (ok : advanceSlotAcross config checks before = .ok after), run.Contains (.slot ok) →
        .pq ≤ after.fork → ConsolidationBacklogBounded config before.state)
    -- From Gloas, the last state is sized, so that the slot can take its root.
    (sized : .glamsterdam ≤ last.fork → Serialization.Ssz.SszType.Sized last.state)
    -- The epoch of the next slot is at most the first epoch of the chain plus the epochs.
    (within : (last.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- Assume the condition on the exits in the last state, if the next slot ends an epoch.
    (noExitLast : (last.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      NoExitAtBoundary last.state)
    -- If the next slot ends an epoch, the draws of the epoch transition end.
    (draws : (last.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot last.state = .ok cached → EpochDrawsEnd config checks cached)
    -- The draws of the upgrades due at the next slot end.
    (upgradeDraws : ∀ advanced, advanceSlot config checks last.state = .ok advanced →
      ∀ upgrading, UpgradesPass config checks ⟨last.fork, advanced⟩ upgrading →
        upgradeDue config upgrading = true → UpgradeDrawsEnd config upgrading)
    -- At Heze, a state that the upgrades pass has each valued pending payment name a builder.
    (paid : ∀ advanced, advanceSlot config checks last.state = .ok advanced →
      ∀ upgrading, UpgradesPass config checks ⟨last.fork, advanced⟩ upgrading →
        upgradeDue config upgrading = true → ForkedPaymentsInside upgrading)
    -- Before Altair, the epoch is within the limit before Altair.
    (limit : last.fork < .altair →
      (getCurrentEpoch last.state).toNat ≤ preset.epochLimitBeforeAltair) :
    ∃ next, advanceSlotAcross config checks last = .ok next :=
  -- The facts of a chain hold well formed pending attestations, and the run keeps them.
  advanceSlotAcross_exists_ok_of_run conditions fits covers inclusion withdrawable
    activationIncrement holds room run bounded spentLe
    (run.signersAtEnds_of_noExitAtBoundary (fun _ => inclusion) holds.wellFormed noExit)
    backlogs sized within
    (fun ends _ cachedOk => (noExitLast ends).signersWithinActive_of_processSlot
      (pendingWellFormed_of_chainSteps inclusion run.chainSteps holds.wellFormed) cachedOk)
    draws upgradeDraws paid limit

/-! ## The slots after the chain -/

/-- A run of slots from a state of a chain succeeds and keeps the facts of the chain.

The epoch of its last slot is at most the first epoch of the chain plus the number of epochs.

It takes the hypotheses on the signers, the draws, the payments and the backlogs.

It also takes those on the sizes and the epoch limit. -/
private theorem advanceSlotsAcross_chain
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {start : RunStart} {step : BlockStep} {budget epochs lastEpoch startEpoch blocks : Nat}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch) :
    ∀ (count : Nat) {forked : ForkedBeaconState preset},
      ChainHolds config start step budget startEpoch blocks forked.state →
      (forked.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs →
      SignersAtEnds config checks forked count →
      DrawsEnd config checks forked count → UpgradesPaid config checks forked count →
      SlotBacklogsBounded config checks forked count →
      StatesSized config checks forked count → EpochLimitBeforeAltair forked count →
      ∃ after, advanceSlotsAcross config checks count forked = .ok after ∧
        ChainHolds config start step budget startEpoch blocks after.state :=
  fun count _ holds within signers draws paid backlogs sized limit =>
  advanceSlotsAcross_of_step
    (Holds := fun f => ChainHolds config start step budget startEpoch blocks f.state)
    (Ahead := fun f =>
      ((f.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
        ∀ cached, processSlot f.state = .ok cached → SignersWithinActive config cached) ∧
      ((f.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
        ∀ cached, processSlot f.state = .ok cached → EpochDrawsEnd config checks cached) ∧
      (∀ advanced, advanceSlot config checks f.state = .ok advanced →
        ∀ upgrading, UpgradesPass config checks ⟨f.fork, advanced⟩ upgrading →
          upgradeDue config upgrading = true → UpgradeDrawsEnd config upgrading) ∧
      (∀ advanced, advanceSlot config checks f.state = .ok advanced →
        ∀ upgrading, UpgradesPass config checks ⟨f.fork, advanced⟩ upgrading →
          upgradeDue config upgrading = true → ForkedPaymentsInside upgrading) ∧
      (∀ next, advanceSlotAcross config checks f = .ok next → .pq ≤ next.fork →
        ConsolidationBacklogBounded config f.state) ∧
      (.glamsterdam ≤ f.fork → Serialization.Ssz.SszType.Sized f.state))
    (fun {forked} holds stepWithin ahead stepLimit => by
      obtain ⟨stepSigners, stepDraws, stepUpgradeDraws, stepPaid, stepBacklog, stepSized⟩ := ahead
      obtain ⟨next, nextOk⟩ := ChainHolds.advanceSlotAcross_exists_ok conditions fits holds
        stepSized stepWithin stepSigners stepDraws stepUpgradeDraws stepPaid stepLimit
      exact ⟨next, nextOk, ChainHolds.of_advanceSlotAcross conditions fits holds stepWithin
        stepSigners (stepBacklog next nextOk) nextOk⟩)
    count holds within (fun steps below reached reachedOk =>
      ⟨signers steps below reached reachedOk, (draws steps below reached reachedOk).1,
        (draws steps below reached reachedOk).2, paid steps below reached reachedOk,
        backlogs steps below reached reachedOk, sized steps below reached reachedOk⟩) limit

/-- Every slot advance within the epochs of a chain succeeds, from a state of the chain.

It keeps the facts of the chain, with the same count of blocks.

At the end of each epoch on the way, the signers hold at most the active balance.

The draws end, the states on the way are sized, and before Altair the advance ends in time.

At Heze the payments are named, and at a slot that reaches PQ the consolidation backlog fits. -/
theorem ChainHolds.processSlotsAcross_exists_ok
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {start : RunStart} {step : BlockStep} {budget epochs lastEpoch startEpoch blocks : Nat}
    {forked : ForkedBeaconState preset} {slot : Slot}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch)
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    (later : forked.state.slot < slot)
    (within : slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    (signers : SignersAtEnds config checks forked (slot.toNat - forked.state.slot.toNat))
    (draws : DrawsEnd config checks forked (slot.toNat - forked.state.slot.toNat))
    (paid : UpgradesPaid config checks forked (slot.toNat - forked.state.slot.toNat))
    (backlogs : SlotBacklogsBounded config checks forked (slot.toNat - forked.state.slot.toNat))
    (sized : StatesSized config checks forked (slot.toNat - forked.state.slot.toNat))
    (limit : EpochLimitBeforeAltair forked (slot.toNat - forked.state.slot.toNat)) :
    ∃ after, processSlotsAcross config checks forked slot = .ok after ∧
      ChainHolds config start step budget startEpoch blocks after.state := by
  have ahead := UInt64.lt_iff_toNat_lt.mp later
  obtain ⟨after, afterOk, afterHolds⟩ := advanceSlotsAcross_chain conditions fits
    (slot.toNat - forked.state.slot.toNat) holds (by rwa [Nat.add_sub_cancel' ahead.le])
    signers draws paid backlogs sized limit
  refine ⟨after, ?_, afterHolds⟩
  have ensured : ensure (forked.state.slot < slot)
      (TransitionError.slotNotAfter slot forked.state.slot) = .ok () := ensure_ok_iff.mpr later
  simp only [processSlotsAcross, ensured, bind, Except.bind]
  exact afterOk

/-- After a chain of bounded blocks, every slot advance within its epochs succeeds.

The chain starts from a state that keeps the facts of a chain.

What its blocks spend is within the allowance.

The state that the advance returns keeps the facts of the chain, with its blocks counted.

What the blocks spent moves there from the allowance into the start. -/
theorem processSlotsAcross_exists_ok_of_chain
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {start : RunStart} {step : BlockStep} {limits : BlockLimits}
    {budget epochs lastEpoch startEpoch blocks count : Nat} {spent : ChainSpend}
    {forked reached : ForkedBeaconState preset} {slot : Slot}
    -- The conditions of the chain hold, and the step covers the limits.
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch)
    (covers : step.Covers preset limits start budget epochs)
    -- The least inclusion delay and the withdrawal delay are positive.
    (inclusion : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    (withdrawable : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The increment is at most the least balance to activate.
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    (reaches : ChainReaches config checks limits forked count spent reached)
    -- The blocks of the chain spend at most the allowance.
    (spentLe : spent ≤ step.allowance)
    (later : reached.state.slot < slot)
    (within : slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- At the end of each epoch of the advance, the signers hold at most the active balance.
    (signers : SignersAtEnds config checks reached (slot.toNat - reached.state.slot.toNat))
    -- The draws end, and before Altair the advance ends within the epoch limit.
    (draws : DrawsEnd config checks reached (slot.toNat - reached.state.slot.toNat))
    -- At Heze, the states that its upgrades pass have their payments named.
    (paid : UpgradesPaid config checks reached (slot.toNat - reached.state.slot.toNat))
    -- At a slot of the advance that reaches PQ, the consolidation backlog fits.
    (backlogs : SlotBacklogsBounded config checks reached (slot.toNat - reached.state.slot.toNat))
    -- The states of the advance are sized.
    (sized : StatesSized config checks reached (slot.toNat - reached.state.slot.toNat))
    (limit : EpochLimitBeforeAltair reached (slot.toNat - reached.state.slot.toNat)) :
    ∃ after, processSlotsAcross config checks reached slot = .ok after ∧
      ChainHolds config (start.spend spent) (step.spend spent) budget startEpoch
        (blocks + count) after.state := by
  have reachedWithin :
      reached.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs :=
    (Nat.div_le_div_right (UInt64.lt_iff_toNat_lt.mp later).le).trans within
  exact ChainHolds.processSlotsAcross_exists_ok (conditions.spend spentLe) fits
    (ChainHolds.of_chainReaches conditions fits covers inclusion withdrawable activationIncrement
      holds reaches spentLe reachedWithin) later within signers draws paid backlogs sized limit

/-! ## Mainnet -/

/-- Limits on a block body on mainnet.

Before Gloas, the body types bound the count of deposits, the load and the withdrawal requests.

The protocol does not cap the Gwei of the deposits, and it allows far more slashed validators. -/
def BlockLimits.mainnet : BlockLimits :=
  -- Its deposits and deposit requests bring in at most 10,000 ETH.
  { deposits := 10 ^ 13,
    -- It applies at most 16 deposits.
    joins := 16,
    -- It raises the validators plus the pending deposits by at most `2^14`.
    load := 2 ^ 14,
    -- Its slashings name at most `2^10` validators.
    slashings := 2 ^ 10,
    -- It carries at most 16 withdrawal requests.
    withdrawals := 16 }

/-- Before Gloas, every mainnet block body is within three of the mainnet limits.

It applies at most 16 deposits of the deposit contract, the most that a body holds.

It raises the load by at most `2^14`, and carries at most 16 withdrawal requests. -/
theorem blockLimits_mainnet_of_body {fork : Fork} (before : fork < .glamsterdam)
    (body : BeaconBlockBody Preset.mainnet fork) :
    blockDepositCount body ≤ BlockLimits.mainnet.joins ∧
      blockLoadBound body ≤ BlockLimits.mainnet.load ∧
      (blockWithdrawalRequests body).length ≤ BlockLimits.mainnet.withdrawals := by
  have gloas : ¬ .glamsterdam ≤ fork := Nat.not_le.mpr before
  have deposits : blockDepositCount body ≤ 16 := blockDepositCount_le body
  have requests : blockRequestCount body ≤ 2 ^ 13 + 2 := by
    unfold blockRequestCount
    split
    · rename_i electra
      have d := (body.executionRequests electra).deposits.size_le before
      have c := (body.executionRequests electra).consolidations.size_le before
      have dl : Preset.mainnet.MAX_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat = 2 ^ 13 := by decide
      have cl : Preset.mainnet.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat = 2 := by decide
      omega
    · simp
  refine ⟨deposits, ?_, ?_⟩
  · unfold blockLoadBound
    simp only [BlockLimits.mainnet]
    split <;> omega
  · unfold blockWithdrawalRequests
    simp only [BlockLimits.mainnet, gloas, dite_false]
    split
    · rename_i electra
      have w :=
        (body.executionRequests ⟨electra, Nat.lt_of_not_le gloas⟩).withdrawals.size_le before
      have wl : Preset.mainnet.MAX_WITHDRAWAL_REQUESTS_PER_PAYLOAD.toNat = 16 := by decide
      simpa using w.trans wl.le
    · simp

/-- Before Gloas, a mainnet block body is within the mainnet limits under two conditions.

Its deposits and deposit requests bring in at most `10^13` Gwei.

Its slashings name at most `2^10` validators. -/
theorem BlockBounded.mainnet {fork : Fork} (before : fork < .glamsterdam)
    {body : BeaconBlockBody Preset.mainnet fork}
    (deposits : blockDepositAmount body ≤ 10 ^ 13) (slashings : blockSlashingCount body ≤ 2 ^ 10) :
    BlockBounded BlockLimits.mainnet body :=
  have limits := blockLimits_mainnet_of_body before body
  ⟨deposits, limits.1, limits.2.1, slashings, limits.2.2⟩

/-- The step of a block on mainnet, which covers the mainnet limits at a budget of `2^57` Gwei.

The chain deposits at most a million ETH and raises the load by `2^24`.

Over the chain it may slash any number of validators, at most `2^10` a block.

The whistle and slashed bounds cover them.

One more block within the mainnet limits fits in the reserve. -/
def BlockStep.mainnet : BlockStep :=
  -- Beyond what it spends, a block raises the supply by at most 1 ETH, for the sync rewards.
  --
  -- Their bound at the budget is about 0.03 ETH.
  --
  -- The effective balances rise by at most 16 times 32 ETH.
  --
  -- The exit ceiling rises by at most `2^32` epochs.
  { supply := 10 ^ 9, effective := 16 * 32 * 10 ^ 9, ceiling := 2 ^ 32,
    -- In each epoch, the rewards for the attestations of active validators are at most 6 ETH.
    --
    -- A validator that leaves the active set costs about 0.5 ETH, once.
    --
    -- The registry load at the top of the chain is 37,781,504, so 19 million ETH covers them all.
    --
    -- The attestations of one block pay at most 70,315 ETH at the budget.
    rewards := 6 * 10 ^ 9, departures := 19 * 10 ^ 15, cap := 70315 * 10 ^ 9,
    -- The top of the potential over 6500 epochs is about 345 million ETH.
    --
    -- The whistleblower rewards of the chain are at most 778,000 ETH.
    --
    -- That covers the top plus the slashings of one block, over 511.
    --
    -- The slashed balances rise by at most 400 million ETH.
    whistle := 778 * 10 ^ 12, slashed := 4 * 10 ^ 17,
    allowance := ⟨10 ^ 15, 2 ^ 24⟩,
    reserve := ⟨10 ^ 13, 2 ^ 14⟩ }

/-- On mainnet the step covers the limits, at a budget of `2^57` Gwei and over 6500 epochs. -/
theorem blockStep_covers_mainnet (startEpoch : Nat) :
    BlockStep.mainnet.Covers Preset.mainnet BlockLimits.mainnet (RunStart.mainnet startEpoch)
      (2 ^ 57) 6500 := by
  have largest : Preset.mainnet.largestEffectiveBalance = 2048 * 10 ^ 9 := by decide
  have increment : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 10 ^ 9 := by decide
  have root : Nat.sqrt (10 ^ 9) = 31622 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have perIncrement : Preset.mainnet.largestPerIncrement = 2023907 := by
    unfold Preset.largestPerIncrement
    rw [increment, root]
    decide
  have sync : syncRewardBound Preset.mainnet (2 ^ 57) = 27115520 := by
    have root : Nat.sqrt (2 ^ 57) = 379625062 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
    unfold syncRewardBound
    rw [root]
    decide
  have weight : flagWeightBound Preset.mainnet (2 ^ 57) = 31500979682347728 := by
    unfold flagWeightBound
    rw [increment, perIncrement]
    decide
  have cap : Preset.mainnet.MAX_EFFECTIVE_BALANCE.toNat = 32 * 10 ^ 9 := by decide
  have issuance : Preset.mainnet.epochIssuanceBeforeAltair (2 ^ 57) = 24296004096 := by
    have root : Nat.sqrt (2 ^ 57) = 379625062 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
    unfold Preset.epochIssuanceBeforeAltair
    rw [root]
    decide
  have root57 : Nat.sqrt (2 ^ 57) = 379625062 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have attestation : attestationWeightBound Preset.mainnet (2 ^ 57) = 2624077733346 := by
    unfold attestationWeightBound
    rw [root57, perIncrement]
    decide
  have departure : Preset.mainnet.departureReward = 499615900 := by
    unfold Preset.departureReward Preset.departureWeight
    rw [largest, increment, perIncrement]
    decide
  have blocks : Preset.mainnet.chainBlocks 6500 = 208032 := by decide
  refine ⟨by decide, by decide, fun fork => by cases fork <;> decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · simp only [RunStart.potentialTop, BlockLimits.mainnet, BlockStep.mainnet, RunStart.mainnet,
      blocks, issuance, largest]
    omega
  · simp only [RunStart.potentialTop, BlockLimits.mainnet, BlockStep.mainnet, RunStart.mainnet,
      blocks, issuance, largest]
    omega
  · simp only [BlockLimits.mainnet, BlockStep.mainnet, cap]
    omega
  · simp only [BlockStep.mainnet, sync]
    omega
  · simp only [BlockStep.mainnet, attestation]
    omega
  · simp only [BlockStep.mainnet, RunStart.chainTop, RunStart.spend, RunStart.afterChain,
      RunStart.afterBlocks, RunStart.mainnet, ChainSpend.add_load, departure]
    omega
  · simp only [BlockStep.mainnet, weight]
    omega
  · simp only [BlockLimits.mainnet, BlockStep.mainnet, RunStart.chainTop, RunStart.spend,
      RunStart.afterChain, RunStart.afterBlocks, RunStart.mainnet, ChainSpend.add_load,
      increment, largest]
    omega

/-- On mainnet the conditions of a chain hold for 6500 epochs, from any epoch up to `2^40`.

They read the mainnet start and step, and a budget of `2^57` Gwei. -/
theorem chainConditions_mainnet {startEpoch : Nat} (early : startEpoch ≤ 2 ^ 40) :
    ChainConditions Preset.mainnet Config.mainnet (RunStart.mainnet startEpoch) BlockStep.mainnet
      (2 ^ 57) 6500 (startEpoch + 6500) := by
  have run := runConditions_mainnet early
  have root : Nat.sqrt (2 ^ 57) = 379625062 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have seed : Preset.mainnet.MIN_SEED_LOOKAHEAD.toNat = 1 := by decide
  have longest : Preset.mainnet.MAX_SEED_LOOKAHEAD.toNat = 4 := by decide
  have slots : Preset.mainnet.SLOTS_PER_EPOCH.toNat = 32 := by decide
  have roots : Preset.mainnet.SLOTS_PER_HISTORICAL_ROOT.toNat = 8192 := by decide
  have mixes : Preset.mainnet.EPOCHS_PER_HISTORICAL_VECTOR.toNat = 65536 := by decide
  have slashings : Preset.mainnet.EPOCHS_PER_SLASHINGS_VECTOR.toNat = 8192 := by decide
  have increment : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 10 ^ 9 := by decide
  have delay : Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat = 256 := by decide
  -- The top of the chain counts the most blocks, the rewards, the allowance and the reserve.
  --
  -- It also counts the departure bound, the cap of one block and the whistle bound in the supply.
  --
  -- It counts the slashed bound in the slashed balances.
  have top : RunStart.chainTop (RunStart.mainnet startEpoch) Preset.mainnet BlockStep.mainnet 6500 =
      { RunStart.mainnet startEpoch with
        supply := 36 * 10 ^ 15 + 208032 * 10 ^ 9 + (6500 + 1 + 1) * (6 * 10 ^ 9) +
          19 * 10 ^ 15 + 70315 * 10 ^ 9 +
          778 * 10 ^ 12 + (10 ^ 15 + 10 ^ 13)
        effective := 36 * 10 ^ 15 + 208032 * (16 * 32 * 10 ^ 9)
        load := 2 ^ 22 + 2 * (2 ^ 24 + 2 ^ 14)
        ceiling := startEpoch + 2 ^ 20 + 208032 * 2 ^ 32
        slashed := 36 * 10 ^ 15 + 4 * 10 ^ 17 } := by
    have blocks : Preset.mainnet.chainBlocks 6500 = 208032 := by decide
    simp only [RunStart.chainTop, RunStart.spend, RunStart.afterChain, RunStart.afterBlocks,
      RunStart.mainnet, BlockStep.mainnet, ChainSpend.add_deposits, ChainSpend.add_load, blocks]
  refine ⟨?_, ?_⟩
  · rw [top]
    clear top
    refine { run with
      effectiveStart := ?_
      supplyRatio := ?_
      supplyRoom := ?_
      horizon := ?_
      firstStart := ?_
      exitRoom := ?_
      depositRoom := ?_
      slashed := ?_
      history := ?_
      load := ?_
      loadRoom := ?_
      slotRoom := ?_
      epochRoom := ?_
      unregisteredRoom := Nat.lt_of_le_of_lt (by omega) run.unregisteredRoom
      ptcCut := fun late => run.ptcCut (by omega)
      delays := fun late => run.delays (by omega) }
    · simp only [increment]
      decide
    · simp only [Preset.epochIssuanceBeforeAltair, root]
      decide
    · simp only [Preset.epochIssuanceBeforeAltair, Preset.epochIssuance, root]
      decide
    · have horizon := run.horizon
      simp only [RunStart.mainnet] at horizon ⊢
      omega
    · simp only [longest]
      omega
    · simp only [RunStart.ceilingAt, RunStart.exitStep, increment, delay]
      omega
    · have depositRoom := run.depositRoom
      simp only [RunStart.mainnet] at depositRoom ⊢
      omega
    · intro fork
      dsimp only
      cases fork <;> decide
    · have history := run.history
      simp only [RunStart.mainnet] at history ⊢
      omega
    · dsimp only
      decide
    · dsimp only
      decide
    · rw [seed, slots, roots]
      omega
    · rw [seed, mixes, slashings]
      omega
  · simp only [RunStart.mainnet, longest]
    omega

/-- On mainnet, after a chain of blocks within the mainnet limits, the advance succeeds.

The chain starts from a state that keeps the facts of a chain, with the mainnet start and step.

The budget of effective balances is `2^57` Gwei.

It takes the hypotheses of the general theorem: signers, draws, sizes and the epoch limit. -/
theorem processSlotsAcross_exists_ok_of_chain_mainnet {startEpoch blocks count : Nat}
    {spent : ChainSpend}
    {forked reached : ForkedBeaconState Preset.mainnet} {slot : Slot}
    -- The first epoch of the chain is at most `2^40`.
    (early : startEpoch ≤ 2 ^ 40)
    (holds : ChainHolds Config.mainnet (RunStart.mainnet startEpoch) BlockStep.mainnet (2 ^ 57)
      startEpoch blocks forked.state)
    (reaches : ChainReaches Config.mainnet checks BlockLimits.mainnet forked count spent reached)
    -- The blocks of the chain spend at most the mainnet allowance.
    (spentLe : spent ≤ BlockStep.mainnet.allowance)
    (later : reached.state.slot < slot)
    -- The advance ends at most 6500 epochs past the first epoch of the chain.
    (within : slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 6500)
    (signers : SignersAtEnds Config.mainnet checks reached (slot.toNat - reached.state.slot.toNat))
    (draws : DrawsEnd Config.mainnet checks reached (slot.toNat - reached.state.slot.toNat))
    (sized : StatesSized Config.mainnet checks reached (slot.toNat - reached.state.slot.toNat))
    (limit : EpochLimitBeforeAltair reached (slot.toNat - reached.state.slot.toNat)) :
    ∃ after, processSlotsAcross Config.mainnet checks reached slot = .ok after ∧
      ChainHolds Config.mainnet
        ((RunStart.mainnet startEpoch).spend spent)
        (BlockStep.mainnet.spend spent) (2 ^ 57) startEpoch (blocks + count) after.state :=
  processSlotsAcross_exists_ok_of_chain (chainConditions_mainnet early) (Nat.le_refl _)
    (blockStep_covers_mainnet startEpoch) (by decide) (by decide) (by decide) holds reaches spentLe
    later within signers draws (UpgradesPaid.of_lt_pq (by
      have far : Config.mainnet.PQ_FORK_EPOCH.toNat = 2 ^ 64 - 1 := by decide
      have ahead := UInt64.lt_iff_toNat_lt.mp later
      rw [Nat.add_sub_cancel' ahead.le]
      omega)) .mainnet sized limit

/-- A state that keeps the facts of a run keeps those of a chain with any step, before any block.

The effective balances must be within the budget. -/
theorem RunHolds.toChainHolds_step {start : RunStart} {step : BlockStep} {budget startEpoch : Nat}
    {fork : Fork} {state : BeaconState preset fork}
    (holds : RunHolds config start budget startEpoch state)
    (budgeted : effectiveBalanceSum state ≤ budget) :
    ChainHolds config start step budget startEpoch 0 state := by
  have chain := holds.toChainHolds budgeted
  -- With no block, the chain raises the supply by the rewards and three fixed bounds.
  --
  -- They are the departure bound, the cap of one block and the whistle bound.
  have raised : ∀ elapsed, start.afterChain step 0 elapsed =
      { start with
        supply := start.supply + (elapsed + 1) * step.rewards + step.departures + step.cap +
          step.whistle
        slashed := start.slashed + step.slashed } := by
    intro elapsed
    cases start
    simp [RunStart.afterChain, RunStart.afterBlocks]
  refine ⟨chain.started, chain.invariant, chain.shaped, chain.wellFormed,
    chain.resolved, chain.early, chain.voted, chain.counted, ?_, ⟨0, 0, ?_⟩, chain.exiting,
    chain.queued, chain.flagged⟩
  · rw [raised]
    exact holds.bounded.raise (by omega) (Nat.le_add_right _ _)
  · exact ChainCharge.zero holds.bounded.supply holds.bounded.slashed
      holds.invariant.balancesMatch budgeted

/-- After a chain of blocks within the mainnet limits, the advance from the Altair witness succeeds.

The blocks of the chain spend at most the mainnet allowance.

The advance ends at most 6500 epochs past the epoch of the witness.

It takes the hypotheses of the general theorem: signers, draws, sizes and the epoch limit. -/
theorem processSlotsAcross_exists_ok_of_chain_altairWitnessState {count : Nat}
    {spent : ChainSpend} {reached : ForkedBeaconState Preset.mainnet} {slot : Slot}
    (reaches : ChainReaches Config.mainnet checks BlockLimits.mainnet ⟨.altair, altairWitnessState⟩
      count spent reached)
    (spentLe : spent ≤ BlockStep.mainnet.allowance)
    (later : reached.state.slot < slot)
    (within : slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ 74240 + 6500)
    (signers : SignersAtEnds Config.mainnet checks reached (slot.toNat - reached.state.slot.toNat))
    (draws : DrawsEnd Config.mainnet checks reached (slot.toNat - reached.state.slot.toNat))
    (sized : StatesSized Config.mainnet checks reached (slot.toNat - reached.state.slot.toNat))
    (limit : EpochLimitBeforeAltair reached (slot.toNat - reached.state.slot.toNat)) :
    ∃ after, processSlotsAcross Config.mainnet checks reached slot = .ok after ∧
      ChainHolds Config.mainnet ((RunStart.mainnet 74240).spend
        spent) (BlockStep.mainnet.spend spent) (2 ^ 57) 74240 count after.state := by
  have result := processSlotsAcross_exists_ok_of_chain_mainnet (by decide)
    (runHolds_altairWitnessState.toChainHolds_step (step := BlockStep.mainnet)
      altairWitness_effective) reaches spentLe
    later within signers draws sized limit
  rwa [Nat.zero_add] at result

end EthLib.Consensus
