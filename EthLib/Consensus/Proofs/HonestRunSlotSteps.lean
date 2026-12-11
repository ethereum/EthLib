module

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

/-! ## One honest block -/

section Block

variable {fork : Fork} {state : BeaconState preset fork} {key : Signatures.SecretKey}
  {block : BeaconBlock preset fork}

/-- An honest block names no validator in a slashing. -/
theorem HonestBlock.blockSlashingCount_eq_zero (honest : HonestBlock config state key block) :
    blockSlashingCount block.body = 0 := by
  simp [blockSlashingCount, honest.proposerSlashings, honest.attesterSlashings]

/-- An honest block carries no withdrawal request.

From Gloas the requests are those of the payload of its parent, and it carries none of them. -/
theorem HonestBlock.blockWithdrawalRequests_eq_nil (honest : HonestBlock config state key block) :
    blockWithdrawalRequests block.body = [] := by
  unfold blockWithdrawalRequests
  split
  · rename_i gloas
    obtain ⟨-, withdrawals, -⟩ := ExecutionRequests.isEmpty_iff.mp (honest.parentRequests gloas)
    simp [withdrawals]
  · split
    · rename_i gloas electra
      simp [(honest.requests ⟨electra, Nat.lt_of_not_le gloas⟩).2.1]
    · rfl

/-- An honest block runs no deposit request and no consolidation request. -/
theorem HonestBlock.blockRequestCount_eq_zero (honest : HonestBlock config state key block) :
    blockRequestCount block.body = 0 := by
  unfold blockRequestCount
  split
  · rename_i electra
    simp [(honest.requests electra).1, (honest.requests electra).2.2]
  · split
    · rename_i gloas
      obtain ⟨deposits, -, consolidations, -⟩ :=
        ExecutionRequests.isEmpty_iff.mp (honest.parentRequests gloas)
      simp [deposits, consolidations]
    · rfl

/-- From Fulu, an honest block brings in no Gwei of deposits. -/
theorem HonestBlock.blockDepositAmount_eq_zero_of_fusaka
    (honest : HonestBlock config state key block) (fulu : .fusaka ≤ fork) :
    blockDepositAmount block.body = 0 := by
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) fulu
  unfold blockDepositAmount
  -- It carries no deposit of the deposit contract.
  have first : (if before : fork < .hegota then
      ((block.body.deposits before).data.toList.map (·.data.amount.toNat)).sum else 0) = 0 := by
    split
    · rename_i before
      simp [honest.deposits_eq_empty_of_fusaka fulu before]
    · rfl
  rw [first, Nat.zero_add]
  -- It carries no deposit request, of its own payload or of the payload of its parent.
  split
  · rename_i gloas
    obtain ⟨deposits, -⟩ := ExecutionRequests.isEmpty_iff.mp (honest.parentRequests gloas)
    simp [deposits]
  · rename_i gloas
    simp [(honest.requests ⟨electra, Nat.lt_of_not_le gloas⟩).1]

/-- From Fulu, an honest block applies no deposit of the deposit contract. -/
theorem HonestBlock.blockDepositCount_eq_zero_of_fusaka
    (honest : HonestBlock config state key block) (fulu : .fusaka ≤ fork) :
    blockDepositCount block.body = 0 := by
  unfold blockDepositCount
  split
  · rename_i before
    simp [honest.deposits_eq_empty_of_fusaka fulu (Nat.lt_trans before (by decide))]
  · rfl

/-- An honest block is within limits that bound its deposits.

It assumes that the limits bound the Gwei of its deposits and their count.

It assumes that the limit on the load is at least that count, or twice it from Electra.

Its slashings and its withdrawal requests meet any limit. -/
theorem HonestBlock.blockBounded_of_deposits (honest : HonestBlock config state key block)
    {limits : BlockLimits}
    (gwei : blockDepositAmount block.body ≤ limits.deposits)
    (joins : blockDepositCount block.body ≤ limits.joins)
    (load : (if .pectra ≤ fork then 2 else 1) * blockDepositCount block.body ≤ limits.load) :
    BlockBounded limits block.body := by
  refine ⟨gwei, joins, ?_, ?_, ?_⟩
  -- The load counts each deposit once, or twice from Electra, and the block runs no request.
  · unfold blockLoadBound
    rw [honest.blockRequestCount_eq_zero, Nat.add_zero]
    exact load
  · rw [honest.blockSlashingCount_eq_zero]
    exact Nat.zero_le _
  · rw [honest.blockWithdrawalRequests_eq_nil]
    exact Nat.zero_le _

/-- An honest block is within limits that leave room for the deposits of one block.

It assumes that the limits bound the Gwei of its deposits.

It assumes that they allow `MAX_DEPOSITS` deposits, and a load of twice that.

The load of the block is at most twice its deposits, and before Electra it is their count. -/
theorem HonestBlock.blockBounded (honest : HonestBlock config state key block)
    {limits : BlockLimits}
    (gwei : blockDepositAmount block.body ≤ limits.deposits)
    (joins : preset.MAX_DEPOSITS.toNat ≤ limits.joins)
    (load : 2 * preset.MAX_DEPOSITS.toNat ≤ limits.load) :
    BlockBounded limits block.body :=
  honest.blockBounded_of_deposits gwei
    (Nat.le_trans (blockDepositCount_le block.body) joins)
    (Nat.le_trans
      (Nat.mul_le_mul (by split <;> decide) (blockDepositCount_le block.body)) load)

/-- From Fulu, an honest block is within any limits. -/
theorem HonestBlock.blockBounded_of_fusaka (honest : HonestBlock config state key block)
    (fulu : .fusaka ≤ fork) (limits : BlockLimits) : BlockBounded limits block.body :=
  honest.blockBounded_of_deposits
    (by rw [honest.blockDepositAmount_eq_zero_of_fusaka fulu]; exact Nat.zero_le _)
    (by rw [honest.blockDepositCount_eq_zero_of_fusaka fulu]; exact Nat.zero_le _)
    (by rw [honest.blockDepositCount_eq_zero_of_fusaka fulu]; exact Nat.zero_le _)

/-- From Fulu, an honest block spends nothing: it brings in no deposit and raises no load. -/
theorem HonestBlock.blockSpend_eq_zero_of_fusaka (honest : HonestBlock config state key block)
    (fulu : .fusaka ≤ fork) : blockSpend block.body = 0 := by
  have load : blockLoadBound block.body = 0 := by
    unfold blockLoadBound
    rw [honest.blockRequestCount_eq_zero, honest.blockDepositCount_eq_zero_of_fusaka fulu,
      Nat.mul_zero]
  unfold blockSpend
  rw [honest.blockDepositAmount_eq_zero_of_fusaka fulu, load]
  rfl

end Block

/-! ## An honest run -/

variable {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
  {key : ValidatorIndex → Signatures.SecretKey} {first last : ForkedBeaconState preset}

/-- From Fulu, a step of an honest continuation is within any limits. -/
theorem Step.Honest.blockBounded_of_fusaka {before after : ForkedBeaconState preset}
    {step : Step config checks before after}
    (honestStep : step.Honest config honest payloadVote key) (fulu : .fusaka ≤ before.fork)
    (limits : BlockLimits) : step.BlockBounded limits := by
  cases step with
  | slot ok => trivial
  | block engine signed due ok => exact honestStep.2.1.blockBounded_of_fusaka fulu limits

/-- From Fulu, a step of an honest continuation spends nothing. -/
theorem Step.Honest.spent_eq_zero_of_fusaka {before after : ForkedBeaconState preset}
    {step : Step config checks before after}
    (honestStep : step.Honest config honest payloadVote key) (fulu : .fusaka ≤ before.fork) :
    step.spent = 0 := by
  cases step with
  | slot ok => rfl
  | block engine signed due ok => exact honestStep.2.1.blockSpend_eq_zero_of_fusaka fulu

/-- The blocks of an honest run are within limits that leave room for the deposits of a block.

It assumes that the limits bound the Gwei of the deposits that each step of the run spends.

It assumes that they allow `MAX_DEPOSITS` deposits, and a load of twice that. -/
theorem Run.Honest.blocksBounded {run : Run config checks first last}
    (honestRun : run.Honest config honest payloadVote key) {limits : BlockLimits}
    (gwei : ∀ {before after : ForkedBeaconState preset} (step : Step config checks before after),
      run.Contains step → step.spent.deposits ≤ limits.deposits)
    (joins : preset.MAX_DEPOSITS.toNat ≤ limits.joins)
    (load : 2 * preset.MAX_DEPOSITS.toNat ≤ limits.load) :
    run.BlocksBounded limits := by
  intro _ _ step member
  have spends := gwei step member
  cases step with
  | slot ok => trivial
  | block engine signed due ok => exact (honestRun _ member).2.1.blockBounded spends joins load

/-- From Fulu, the blocks of an honest run are within any limits. -/
theorem Run.Honest.blocksBounded_of_fusaka {run : Run config checks first last}
    (honestRun : run.Honest config honest payloadVote key) (fulu : .fusaka ≤ first.fork)
    (limits : BlockLimits) : run.BlocksBounded limits := fun step member =>
  (honestRun step member).blockBounded_of_fusaka
    (Nat.le_trans fulu (run.fork_le_of_contains member)) limits

/-- From Fulu, the blocks of an honest run spend nothing. -/
theorem Run.Honest.spent_eq_zero_of_fusaka {run : Run config checks first last}
    (honestRun : run.Honest config honest payloadVote key) (fulu : .fusaka ≤ first.fork) :
    run.spent = 0 :=
  run.spent_eq_zero fun step member =>
    (honestRun step member).spent_eq_zero_of_fusaka
      (Nat.le_trans fulu (run.fork_le_of_contains member))

/-! ## The slot step after an honest run -/

/-- From Fulu, the slot step from the last state of an honest run succeeds, with the upgrades due.

The blocks are those of the model's honest proposer, so the run takes no limit and no allowance.

It assumes the facts of a chain at the first state, for a step that covers some limits.

It assumes the signers within the active balance at each epoch end, and that the draws end. -/
theorem Run.Honest.advanceSlotAcross_exists_ok
    [∀ fork, Serialization.Ssz.LawfulSszType (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {start : RunStart} {step : BlockStep}
    {limits : BlockLimits} {budget epochs lastEpoch startEpoch blocks : Nat}
    {run : Run config checks first last}
    (honestRun : run.Honest config honest payloadVote key)
    -- The run starts at a fork from Fulu on.
    (fulu : .fusaka ≤ first.fork)
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch)
    -- The step covers some limits, which may all be zero.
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
    -- Assume that the signers hold at most the active balance at each slot step that ends an epoch.
    (signers : run.SignersAtEnds)
    -- From Gloas, the last state is sized, so that the slot can take its root.
    (sized : .glamsterdam ≤ last.fork → Serialization.Ssz.SszType.Sized last.state)
    -- The epoch of the next slot is at most the first epoch of the chain plus the epochs.
    (within : (last.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- If the next slot ends an epoch, the signers hold at most the active balance.
    (signersLast : (last.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot last.state = .ok cached → SignersWithinActive cached)
    -- If the next slot ends an epoch, the draws of the epoch transition end.
    (draws : (last.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot last.state = .ok cached → EpochDrawsEnd config checks cached)
    -- The draws of the upgrades due at the next slot end.
    (upgradeDraws : ∀ advanced, advanceSlot config checks last.state = .ok advanced →
      ∀ upgrading, UpgradesPass config checks ⟨last.fork, advanced⟩ upgrading →
        upgradeDue config upgrading = true → UpgradeDrawsEnd upgrading) :
    ∃ next, advanceSlotAcross config checks last = .ok next :=
  advanceSlotAcross_exists_ok_of_run conditions fits covers inclusion withdrawable
    activationIncrement holds room run (honestRun.blocksBounded_of_fusaka fulu limits)
    (by rw [honestRun.spent_eq_zero_of_fusaka fulu]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩)
    signers sized within signersLast draws upgradeDraws
    -- A state from Fulu is not before Altair.
    (fun early => absurd (Nat.le_trans fulu (fork_le_of_chainSteps run.chainSteps))
      (Nat.not_le_of_lt (Nat.lt_trans early (by decide))))

/-- On mainnet, from Fulu, the slot step from the last state of an honest run succeeds.

The first state keeps the facts of a chain, with the mainnet start and step.

The budget of effective balances is `2^57` Gwei, and the chain has 6500 epochs.

It assumes the signers and the draws of the general theorem. -/
theorem Run.Honest.advanceSlotAcross_exists_ok_mainnet
    [∀ fork, Serialization.Ssz.LawfulSszType (BeaconState Preset.mainnet fork)]
    {startEpoch blocks : Nat} {first last : ForkedBeaconState Preset.mainnet}
    {run : Run Config.mainnet checks first last}
    (honestRun : run.Honest Config.mainnet honest payloadVote key)
    -- The run starts at a fork from Fulu on.
    (fulu : .fusaka ≤ first.fork)
    -- The first epoch of the chain is at most `2^40`.
    (early : startEpoch ≤ 2 ^ 40)
    (holds : ChainHolds Config.mainnet (RunStart.mainnet startEpoch) BlockStep.mainnet (2 ^ 57)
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
      ∀ cached, processSlot last.state = .ok cached → SignersWithinActive cached)
    -- If the next slot ends an epoch, the draws of the epoch transition end.
    (draws : (last.state.slot.toNat + 1) % Preset.mainnet.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot last.state = .ok cached →
        EpochDrawsEnd Config.mainnet checks cached)
    -- The draws of the upgrades due at the next slot end.
    (upgradeDraws : ∀ advanced, advanceSlot Config.mainnet checks last.state = .ok advanced →
      ∀ upgrading, UpgradesPass Config.mainnet checks ⟨last.fork, advanced⟩ upgrading →
        upgradeDue Config.mainnet upgrading = true → UpgradeDrawsEnd upgrading) :
    ∃ next, advanceSlotAcross Config.mainnet checks last = .ok next :=
  -- The mainnet conditions and the mainnet cover hold, and so do the three preset conditions.
  honestRun.advanceSlotAcross_exists_ok fulu (chainConditions_mainnet early) (Nat.le_refl _)
    (blockStep_covers_mainnet startEpoch) (by decide) (by decide) (by decide) holds room signers
    sized within signersLast draws upgradeDraws

end EthLib.Consensus
