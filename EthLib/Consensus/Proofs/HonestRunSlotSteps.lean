module

public import EthLib.Consensus.Proofs.LivenessContinuation
public import EthLib.Consensus.Proofs.Transition.Totality.ChainRun

/-!
# Proofs: the slot step after an honest run

The honest block of the liveness model carries no slashing and no request.

So its body is within the limits on a block, apart from the Gwei of its deposits before Fulu.

From Fulu it carries no deposit either, so it spends nothing.

The slot step after an honest run from Fulu then takes no limit on the blocks of the run.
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
    have empty := honest.parentRequests gloas
    simp only [ExecutionRequests.isEmpty, Bool.and_eq_true, Array.isEmpty_iff] at empty
    simp [empty.1.1.1.2]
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
      have empty := honest.parentRequests gloas
      simp only [ExecutionRequests.isEmpty, Bool.and_eq_true, Array.isEmpty_iff] at empty
      simp [empty.1.1.1.1, empty.1.1.2]
    · rfl

/-- From Fulu, an honest block carries no deposit of the deposit contract. -/
theorem HonestBlock.deposits_eq_empty_of_fusaka (honest : HonestBlock config state key block)
    (fulu : .fusaka ≤ fork) (before : fork < .hegota) :
    (block.body.deposits before).data = #[] := by
  -- From Fulu the state expects no deposit, and the block carries as many as it expects.
  have expected := honest.deposits before
  rw [expectedDepositCount_of_fusaka fulu, Except.ok.injEq] at expected
  exact Array.eq_empty_of_size_eq_zero expected.symm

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
    have empty := honest.parentRequests gloas
    simp only [ExecutionRequests.isEmpty, Bool.and_eq_true, Array.isEmpty_iff] at empty
    simp [empty.1.1.1.1]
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

It assumes that the limit on the load is at least twice that count.

Its slashings and its withdrawal requests meet any limit. -/
theorem HonestBlock.blockBounded_of_deposits (honest : HonestBlock config state key block)
    {limits : BlockLimits}
    (gwei : blockDepositAmount block.body ≤ limits.deposits)
    (joins : blockDepositCount block.body ≤ limits.joins)
    (load : 2 * blockDepositCount block.body ≤ limits.load) :
    BlockBounded limits block.body := by
  refine ⟨gwei, joins, ?_, ?_, ?_⟩
  -- The load counts each deposit once or twice, and the block runs no request.
  · unfold blockLoadBound
    rw [honest.blockRequestCount_eq_zero, Nat.add_zero]
    refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) load
    split <;> omega
  · rw [honest.blockSlashingCount_eq_zero]
    exact Nat.zero_le _
  · rw [honest.blockWithdrawalRequests_eq_nil]
    exact Nat.zero_le _

/-- An honest block is within limits that leave room for the deposits of one block.

It assumes that the limits bound the Gwei of its deposits.

It assumes that they allow `MAX_DEPOSITS` deposits, and a load of twice that. -/
theorem HonestBlock.blockBounded (honest : HonestBlock config state key block)
    {limits : BlockLimits}
    (gwei : blockDepositAmount block.body ≤ limits.deposits)
    (joins : preset.MAX_DEPOSITS.toNat ≤ limits.joins)
    (load : 2 * preset.MAX_DEPOSITS.toNat ≤ limits.load) :
    BlockBounded limits block.body :=
  honest.blockBounded_of_deposits gwei
    (Nat.le_trans (blockDepositCount_le block.body) joins)
    (Nat.le_trans (Nat.mul_le_mul_left _ (blockDepositCount_le block.body)) load)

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

/-- The blocks of an honest run are within limits that leave room for the deposits of a block.

It assumes that the limits bound the Gwei of the deposits of each block of the run.

It assumes that they allow `MAX_DEPOSITS` deposits, and a load of twice that. -/
theorem Run.Honest.blocksBounded {run : Run config checks first last}
    (honestRun : run.Honest config honest payloadVote key) {limits : BlockLimits}
    (gwei : ∀ {fork : Fork} {before after : BeaconState preset fork}
      (engine : ExecutionEngine preset fork) (signed : SignedBeaconBlock preset fork)
      (due : upgradeDue config ⟨fork, before⟩ = false)
      (ok : applySignedBlock config checks engine before signed true = .ok after),
      run.Contains (.block engine signed due ok) →
        blockDepositAmount signed.message.body ≤ limits.deposits)
    (joins : preset.MAX_DEPOSITS.toNat ≤ limits.joins)
    (load : 2 * preset.MAX_DEPOSITS.toNat ≤ limits.load) :
    run.BlocksBounded limits := by
  intro _ _ step member
  cases step with
  | slot ok => trivial
  | block engine signed due ok =>
    exact (honestRun _ member).2.1.blockBounded (gwei engine signed due ok member) joins load

/-- From Fulu, the blocks of an honest run are within any limits. -/
theorem Run.Honest.blocksBounded_of_fusaka {run : Run config checks first last}
    (honestRun : run.Honest config honest payloadVote key) (fulu : .fusaka ≤ first.fork)
    (limits : BlockLimits) : run.BlocksBounded limits := by
  intro before _ step member
  cases step with
  | slot ok => trivial
  | block engine signed due ok =>
    -- A run never lowers the fork, so the block is from Fulu too.
    obtain ⟨pre, -, -⟩ := run.contains_split _ member
    exact (honestRun _ member).2.1.blockBounded_of_fusaka
      (Nat.le_trans fulu (fork_le_of_chainSteps pre.chainSteps)) limits

/-- From Fulu, the blocks of an honest run spend nothing. -/
theorem Run.Honest.spent_eq_zero_of_fusaka {run : Run config checks first last}
    (honestRun : run.Honest config honest payloadVote key) (fulu : .fusaka ≤ first.fork) :
    run.spent = 0 := by
  induction run with
  | nil => rfl
  | snoc pre step ih =>
    have earlier := ih fun other member => honestRun other (.earlier member _)
    cases step with
    | slot ok =>
      simp only [Run.spent, Step.spent, earlier]
      rfl
    | block engine signed due ok =>
      -- A run never lowers the fork, so the block is from Fulu too.
      have here := (honestRun _ (.last pre _)).2.1.blockSpend_eq_zero_of_fusaka
        (Nat.le_trans fulu (fork_le_of_chainSteps pre.chainSteps))
      simp only [Run.spent, Step.spent, earlier, here]
      rfl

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

end EthLib.Consensus
