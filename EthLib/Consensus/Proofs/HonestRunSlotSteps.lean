module

public import EthLib.Consensus.Proofs.HonestBlockLimits
public import EthLib.Consensus.Proofs.LivenessContinuation
public import EthLib.Consensus.Proofs.Transition.Totality.ChainRun

/-!
# Proofs: the slot step after an honest run

The honest block of the liveness model carries no slashing and no request, and from Fulu no deposit.

So the slot step after an honest run from Fulu takes no limit on the blocks of the run.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## An honest run -/

variable {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
  {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
  {signing : XmssSigning} {first last : ForkedBeaconState preset}

/-- From Fulu, a step of an honest continuation is within any limits. -/
theorem Step.Honest.blockBounded_of_fusaka {before after : ForkedBeaconState preset}
    {step : Step config checks before after}
    (honestStep : step.Honest config honest payloadVote key vrfSeed signing)
    (fulu : .fusaka ≤ before.fork) (beforePq : before.fork < .pq) (limits : BlockLimits) :
    step.BlockBounded limits := by
  cases step with
  | slot ok => trivial
  | block engine signed due ok => exact honestStep.2.1.blockBounded_of_fusaka fulu beforePq limits

/-- From Fulu, a step of an honest continuation spends nothing. -/
theorem Step.Honest.spent_eq_zero_of_fusaka {before after : ForkedBeaconState preset}
    {step : Step config checks before after}
    (honestStep : step.Honest config honest payloadVote key vrfSeed signing)
    (fulu : .fusaka ≤ before.fork) (beforePq : before.fork < .pq) : step.spent = 0 := by
  cases step with
  | slot ok => rfl
  | block engine signed due ok => exact honestStep.2.1.blockSpend_eq_zero_of_fusaka fulu beforePq

/-- The blocks of an honest run are within limits that leave room for the deposits of a block.

It assumes that the limits bound the Gwei of the deposits that each step of the run spends.

It assumes that they allow `MAX_DEPOSITS` deposits, and a load of twice that. -/
theorem Run.Honest.blocksBounded {run : Run config checks first last}
    (honestRun : run.Honest config honest payloadVote key vrfSeed signing)
    (beforePq : last.fork < .pq) {limits : BlockLimits}
    (gwei : ∀ {before after : ForkedBeaconState preset} (step : Step config checks before after),
      run.Contains step → step.spent.deposits ≤ limits.deposits)
    (joins : preset.MAX_DEPOSITS.toNat ≤ limits.joins)
    (load : 2 * preset.MAX_DEPOSITS.toNat ≤ limits.load) :
    run.BlocksBounded limits := by
  intro _ _ step member
  have spends := gwei step member
  cases step with
  | slot ok => trivial
  | block engine signed due ok =>
    exact (honestRun _ member).2.1.blockBounded
      (Nat.lt_of_le_of_lt (run.fork_le_last_of_contains member) beforePq) spends joins load

/-- From Fulu, the blocks of an honest run are within any limits. -/
theorem Run.Honest.blocksBounded_of_fusaka {run : Run config checks first last}
    (honestRun : run.Honest config honest payloadVote key vrfSeed signing)
    (fulu : .fusaka ≤ first.fork) (beforePq : last.fork < .pq) (limits : BlockLimits) :
    run.BlocksBounded limits := fun step member =>
  (honestRun step member).blockBounded_of_fusaka
    (Nat.le_trans fulu (run.fork_le_of_contains member))
    (Nat.lt_of_le_of_lt (run.fork_le_last_of_contains member) beforePq) limits

/-- From Fulu, the blocks of an honest run spend nothing. -/
theorem Run.Honest.spent_eq_zero_of_fusaka {run : Run config checks first last}
    (honestRun : run.Honest config honest payloadVote key vrfSeed signing)
    (fulu : .fusaka ≤ first.fork) (beforePq : last.fork < .pq) :
    run.spent = 0 :=
  run.spent_eq_zero fun step member =>
    (honestRun step member).spent_eq_zero_of_fusaka
      (Nat.le_trans fulu (run.fork_le_of_contains member))
      (Nat.lt_of_le_of_lt (run.fork_le_last_of_contains member) beforePq)

/-! ## The slot step after an honest run -/

/-- No slot step of a run that ends before PQ reaches PQ. -/
private theorem Run.slot_lt_pq {run : Run config checks first last} (beforePq : last.fork < .pq)
    {before after : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks before = .ok after) (member : run.Contains (.slot ok))
    (late : .pq ≤ after.fork) : False := by
  obtain ⟨-, post, -⟩ := run.contains_split _ member
  exact absurd (Nat.lt_of_le_of_lt (fork_le_of_chainSteps post.chainSteps) beforePq)
    (Nat.not_lt_of_le late)

/-- From Fulu, the slot step after an honest run succeeds, with the upgrades due. -/
theorem Run.Honest.advanceSlotAcross_exists_ok
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {start : RunStart} {step : BlockStep}
    {limits : BlockLimits} {budget epochs lastEpoch startEpoch blocks : Nat}
    {run : Run config checks first last}
    -- The blocks of the run are the honest proposer's, so they take no limit and no allowance.
    (honestRun : run.Honest config honest payloadVote key vrfSeed signing)
    -- The run starts at a fork from Fulu on and ends before PQ.
    (fulu : .fusaka ≤ first.fork) (beforePq : last.fork < .pq)
    -- The chain meets its conditions over `epochs` epochs up to `lastEpoch`, as for any run.
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The chain ends by the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch)
    -- The step covers some limits, which may all be zero.
    (covers : step.Covers preset limits start budget epochs)
    -- The least inclusion delay is positive.
    (inclusion : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    -- The withdrawal delay is positive.
    (withdrawable : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The increment is at most the least balance to activate.
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    -- The first state keeps the facts of the chain, after `blocks` blocks.
    (holds : ChainHolds config start step budget startEpoch blocks first.state)
    -- Assume one more block fits the count if the first state has no block at its slot yet.
    (room : first.state.latestBlockHeader.slot < first.state.slot →
      -- The count is of the slots from the first epoch up to the slot of the first state.
      blocks + 1 ≤ first.state.slot.toNat + 1 - startEpoch * preset.SLOTS_PER_EPOCH.toNat)
    -- Assume that the signers hold at most the active balance at each slot step that ends an epoch.
    (signers : run.SignersAtEnds)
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
        upgradeDue config upgrading = true → ForkedPaymentsInside upgrading) :
    -- The slot step from the last state succeeds, with the upgrades due.
    ∃ next, advanceSlotAcross config checks last = .ok next :=
  advanceSlotAcross_exists_ok_of_run conditions fits covers inclusion withdrawable
    activationIncrement holds room run (honestRun.blocksBounded_of_fusaka fulu beforePq limits)
    (by rw [honestRun.spent_eq_zero_of_fusaka fulu beforePq]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩)
    signers (fun ok member late => (run.slot_lt_pq beforePq ok member late).elim) sized within
    signersLast draws upgradeDraws paid
    -- A state from Fulu is not before Altair.
    (fun early => absurd (Nat.le_trans fulu (fork_le_of_chainSteps run.chainSteps))
      (Nat.not_le_of_lt (Nat.lt_trans early (by decide))))

/-- From Fulu, the slot step after an honest run succeeds under a condition on the exits. -/
theorem Run.Honest.advanceSlotAcross_exists_ok_of_noExitAtBoundary
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {start : RunStart} {step : BlockStep}
    {limits : BlockLimits} {budget epochs lastEpoch startEpoch blocks : Nat}
    {run : Run config checks first last}
    -- The blocks of the run are the honest proposer's, so they take no limit and no allowance.
    (honestRun : run.Honest config honest payloadVote key vrfSeed signing)
    -- The run starts at a fork from Fulu on and ends before PQ.
    (fulu : .fusaka ≤ first.fork) (beforePq : last.fork < .pq)
    -- The chain meets its conditions over `epochs` epochs up to `lastEpoch`, as for any run.
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The chain ends by the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch)
    -- The step covers some limits, which may all be zero.
    (covers : step.Covers preset limits start budget epochs)
    -- The least inclusion delay is positive.
    (inclusion : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    -- The withdrawal delay is positive.
    (withdrawable : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The increment is at most the least balance to activate.
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    -- The first state keeps the facts of the chain, after `blocks` blocks.
    (holds : ChainHolds config start step budget startEpoch blocks first.state)
    -- Assume that one more block fits the count at a first state after its latest block header.
    (room : first.state.latestBlockHeader.slot < first.state.slot →
      blocks + 1 ≤ first.state.slot.toNat + 1 - startEpoch * preset.SLOTS_PER_EPOCH.toNat)
    -- Assume a condition on the exits; it replaces only the two hypotheses on the signers.
    (noExit : ∀ {before after : ForkedBeaconState preset}
      -- The condition applies to each slot step `ok` that the run contains.
      (ok : advanceSlotAcross config checks before = .ok after), run.Contains (.slot ok) →
      -- That slot step ends an epoch.
      (before.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
        -- Before it, no unslashed validator active in the previous epoch exits at the current one.
        NoExitAtBoundary before.state)
    -- From Gloas, the last state is sized, so that the slot can take its root.
    (sized : .glamsterdam ≤ last.fork → Serialization.Ssz.SszType.Sized last.state)
    -- The epoch of the next slot is at most the first epoch of the chain plus the epochs.
    (within : (last.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- Assume the condition on the exits in the last state, if the next slot ends an epoch.
    (noExitLast : (last.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      -- A real chain fails it when an unslashed validator active in the previous epoch exits.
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
        upgradeDue config upgrading = true → ForkedPaymentsInside upgrading) :
    -- The slot step from the last state succeeds, with the upgrades due.
    ∃ next, advanceSlotAcross config checks last = .ok next := by
  have spent : run.spent ≤ step.allowance := by
    rw [honestRun.spent_eq_zero_of_fusaka fulu beforePq]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  -- A state from Fulu is not before Altair.
  have limit : last.fork < .altair →
      (getCurrentEpoch last.state).toNat ≤ preset.epochLimitBeforeAltair := fun early =>
    absurd (Nat.le_trans fulu (fork_le_of_chainSteps run.chainSteps))
      (Nat.not_le_of_lt (Nat.lt_trans early (by decide)))
  exact advanceSlotAcross_exists_ok_of_run_of_noExitAtBoundary conditions fits covers inclusion
    withdrawable activationIncrement holds room run
    (honestRun.blocksBounded_of_fusaka fulu beforePq limits) spent noExit
    (fun ok member late => (run.slot_lt_pq beforePq ok member late).elim) sized within
    noExitLast draws upgradeDraws paid limit

/-- On mainnet, from Fulu, the slot step from the last state of an honest run succeeds. -/
theorem Run.Honest.advanceSlotAcross_exists_ok_mainnet
    {startEpoch blocks : Nat} {first last : ForkedBeaconState Preset.mainnet}
    {run : Run Config.mainnet checks first last}
    -- The blocks of the run are the honest proposer's, so they take no limit and no allowance.
    (honestRun : run.Honest Config.mainnet honest payloadVote key vrfSeed signing)
    -- The run starts at a fork from Fulu on and ends before PQ.
    (fulu : .fusaka ≤ first.fork) (beforePq : last.fork < .pq)
    -- The first epoch of the chain is at most `2^40`.
    (early : startEpoch ≤ 2 ^ 40)
    -- The first state keeps the facts of the chain, with the mainnet start and step.
    (holds : ChainHolds Config.mainnet (RunStart.mainnet startEpoch) BlockStep.mainnet (2 ^ 57)
      -- The budget of effective balances is `2^57` Gwei, after `blocks` blocks of the chain.
      startEpoch blocks first.state)
    -- Assume that one more block fits the count at a first state after its latest block header.
    (room : first.state.latestBlockHeader.slot < first.state.slot →
      blocks + 1 ≤
        first.state.slot.toNat + 1 - startEpoch * Preset.mainnet.SLOTS_PER_EPOCH.toNat)
    -- Assume that the signers hold at most the active balance at each slot step that ends an epoch.
    (signers : run.SignersAtEnds)
    -- From Gloas, the last state is sized, so that the slot can take its root.
    (sized : .glamsterdam ≤ last.fork → Serialization.Ssz.SszType.Sized last.state)
    -- The next slot is at most 6500 epochs past the first epoch of the chain.
    (within : (last.state.slot.toNat + 1) / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤
      startEpoch + 6500)
    -- If the next slot ends an epoch, the signers hold at most the active balance.
    (signersLast : (last.state.slot.toNat + 1) % Preset.mainnet.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot last.state = .ok cached → SignersWithinActive Config.mainnet cached)
    -- If the next slot ends an epoch, the draws of the epoch transition end.
    (draws : (last.state.slot.toNat + 1) % Preset.mainnet.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot last.state = .ok cached →
        EpochDrawsEnd Config.mainnet checks cached)
    -- The draws of the upgrades due at the next slot end.
    (upgradeDraws : ∀ advanced, advanceSlot Config.mainnet checks last.state = .ok advanced →
      ∀ upgrading, UpgradesPass Config.mainnet checks ⟨last.fork, advanced⟩ upgrading →
        upgradeDue Config.mainnet upgrading = true → UpgradeDrawsEnd Config.mainnet upgrading)
    -- At Heze, a state that the upgrades pass has each valued pending payment name a builder.
    (paid : ∀ advanced, advanceSlot Config.mainnet checks last.state = .ok advanced →
      ∀ upgrading, UpgradesPass Config.mainnet checks ⟨last.fork, advanced⟩ upgrading →
        upgradeDue Config.mainnet upgrading = true → ForkedPaymentsInside upgrading) :
    -- The slot step from the last state succeeds, with the upgrades due.
    ∃ next, advanceSlotAcross Config.mainnet checks last = .ok next :=
  -- The mainnet conditions and the cover hold, and so do the two delays and the increment.
  honestRun.advanceSlotAcross_exists_ok fulu beforePq (chainConditions_mainnet early)
    (Nat.le_refl _) (blockStep_covers_mainnet startEpoch) (by decide) (by decide)
    (by decide) holds room signers sized within signersLast draws upgradeDraws paid

/-- On mainnet, from Fulu, the slot step after an honest run succeeds under a condition on exits. -/
theorem Run.Honest.advanceSlotAcross_exists_ok_mainnet_of_noExitAtBoundary
    {startEpoch blocks : Nat} {first last : ForkedBeaconState Preset.mainnet}
    {run : Run Config.mainnet checks first last}
    -- The blocks of the run are the honest proposer's, so they take no limit and no allowance.
    (honestRun : run.Honest Config.mainnet honest payloadVote key vrfSeed signing)
    -- The run starts at a fork from Fulu on and ends before PQ.
    (fulu : .fusaka ≤ first.fork) (beforePq : last.fork < .pq)
    -- The first epoch of the chain is at most `2^40`.
    (early : startEpoch ≤ 2 ^ 40)
    -- The first state keeps the facts of the chain, with the mainnet start and step.
    (holds : ChainHolds Config.mainnet (RunStart.mainnet startEpoch) BlockStep.mainnet (2 ^ 57)
      -- The budget of effective balances is `2^57` Gwei, after `blocks` blocks of the chain.
      startEpoch blocks first.state)
    -- Assume that one more block fits the count at a first state after its latest block header.
    (room : first.state.latestBlockHeader.slot < first.state.slot →
      blocks + 1 ≤
        first.state.slot.toNat + 1 - startEpoch * Preset.mainnet.SLOTS_PER_EPOCH.toNat)
    -- Assume a condition on the exits; it replaces only the two hypotheses on the signers.
    (noExit : ∀ {before after : ForkedBeaconState Preset.mainnet}
      -- The condition applies to each slot step `ok` that the run contains.
      (ok : advanceSlotAcross Config.mainnet checks before = .ok after), run.Contains (.slot ok) →
      -- That slot step ends an epoch.
      (before.state.slot.toNat + 1) % Preset.mainnet.SLOTS_PER_EPOCH.toNat = 0 →
        -- Before it, no unslashed validator active in the previous epoch exits at the current one.
        NoExitAtBoundary before.state)
    -- From Gloas, the last state is sized, so that the slot can take its root.
    (sized : .glamsterdam ≤ last.fork → Serialization.Ssz.SszType.Sized last.state)
    -- The next slot is at most 6500 epochs past the first epoch of the chain.
    (within : (last.state.slot.toNat + 1) / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤
      startEpoch + 6500)
    -- Assume the condition on the exits in the last state, if the next slot ends an epoch.
    (noExitLast : (last.state.slot.toNat + 1) % Preset.mainnet.SLOTS_PER_EPOCH.toNat = 0 →
      -- A real chain fails it when an unslashed validator active in the previous epoch exits.
      NoExitAtBoundary last.state)
    -- If the next slot ends an epoch, the draws of the epoch transition end.
    (draws : (last.state.slot.toNat + 1) % Preset.mainnet.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot last.state = .ok cached →
        EpochDrawsEnd Config.mainnet checks cached)
    -- The draws of the upgrades due at the next slot end.
    (upgradeDraws : ∀ advanced, advanceSlot Config.mainnet checks last.state = .ok advanced →
      ∀ upgrading, UpgradesPass Config.mainnet checks ⟨last.fork, advanced⟩ upgrading →
        upgradeDue Config.mainnet upgrading = true → UpgradeDrawsEnd Config.mainnet upgrading)
    -- At Heze, a state that the upgrades pass has each valued pending payment name a builder.
    (paid : ∀ advanced, advanceSlot Config.mainnet checks last.state = .ok advanced →
      ∀ upgrading, UpgradesPass Config.mainnet checks ⟨last.fork, advanced⟩ upgrading →
        upgradeDue Config.mainnet upgrading = true → ForkedPaymentsInside upgrading) :
    -- The slot step from the last state succeeds, with the upgrades due.
    ∃ next, advanceSlotAcross Config.mainnet checks last = .ok next :=
  -- The mainnet conditions and the cover hold, and so do the two delays and the increment.
  honestRun.advanceSlotAcross_exists_ok_of_noExitAtBoundary fulu beforePq
    (chainConditions_mainnet early)
    (Nat.le_refl _) (blockStep_covers_mainnet startEpoch) (by decide) (by decide) (by decide)
    holds room noExit sized within noExitLast draws upgradeDraws paid

end EthLib.Consensus
