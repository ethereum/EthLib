module

public import EthLib.Consensus.Proofs.Transition.ChainRoots
public import EthLib.Consensus.Proofs.Transition.EpochReads
public import EthLib.Consensus.Proofs.Transition.Totality.ChainRun
public import EthLib.Consensus.Proofs.Transition.Totality.GloasSupplyBlock
import EthLib.Consensus.Proofs.Transition.BuilderRegistry
import EthLib.Consensus.Proofs.Transition.EpochRewards
import EthLib.Consensus.Proofs.Transition.PaymentFactsRun
import EthLib.Consensus.Proofs.Transition.Totality.Supply
import Mathlib.Tactic.Ring

/-!
# Proofs: a cap on net staking issuance from Electra

The mainnet bound covers runs within Electra and Fulu and separate runs within Gloas.

In Gloas, builder balances count once, including the amounts reserved for payments.

The per-epoch bound grows as the square root of a cap on the active stake.
-/

namespace EthLib.Consensus

open Base EpochStage EpochTrace

section Helpers

variable {config : Config} {checks : SignatureChecks} {fork : Fork} {stake share : ℕ}
  {state after : BeaconState Preset.mainnet fork}

/-- The validator part of the supply includes pending deposits. -/
private abbrev supplyOf (state : BeaconState Preset.mainnet fork) : ℕ :=
  balanceSum state + pendingDepositSum state

/-- The weight of the recorded votes, at the base reward that the blocks of the epoch pay. -/
private abbrev recordedVoteWeight (state : BeaconState Preset.mainnet fork) : ℕ :=
  flagRewardWeight Preset.mainnet (blockPerIncrement Preset.mainnet state) state

/-- The base rewards of one epoch at an active stake of at most `stake` Gwei. -/
private abbrev envelope (stake : ℕ) : ℕ :=
  Preset.mainnet.epochIssuanceBeforeAltair stake

/-- The active stake is at most `stake`, and the effective stake at most `share` percent of it. -/
private abbrev StakeWithin (stake share : ℕ) (state : BeaconState Preset.mainnet fork) : Prop :=
  activeBalanceTotal state ≤ stake ∧
    100 * effectiveBalanceSum state ≤ share * activeBalanceTotal state

/-- The increments of a total of at most `stake`, times the reward of one, are in the envelope. -/
private theorem increments_mul_perIncrement_le {total perIncrement : Gwei}
    (computed : getBaseRewardPerIncrement Preset.mainnet total = .ok perIncrement)
    (within : total.toNat ≤ stake) :
    total.toNat / 10^9 * perIncrement.toNat ≤ envelope stake := by
  rcases Nat.eq_zero_or_pos total.toNat with zero | positive
  · simp [zero]
  rw [toNat_getBaseRewardPerIncrement computed]
  exact (div_mul_div_sqrt_le (increment := 10^9) positive 64).trans
    (Nat.mul_le_mul_left 64 (Nat.add_le_add_right (Nat.sqrt_le_sqrt within) 2))

/-- With aligned effective balances, the active stake is a whole number of increments. -/
private theorem increment_dvd_activeBalanceTotal (invariant : Invariant state) :
    10^9 ∣ activeBalanceTotal state := by
  unfold activeBalanceTotal
  rw [show Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 10^9 from rfl]
  generalize sumEq : (Finset.sum _ _ : ℕ) = activeSum
  have divides : 10^9 ∣ activeSum := sumEq ▸ Finset.dvd_sum fun index _ => by
    cases found : state.validators.data[index]? with
    | none => simp
    | some validator =>
      exact Nat.dvd_of_mod_eq_zero ((UInt64.toNat_mod ..).symm.trans (congrArg UInt64.toNat
        (invariant.aligned maxEffectiveBalancesAligned_mainnet validator
          (Array.mem_of_getElem? found))))
  rcases max_choice (10^9) activeSum with chosen | chosen <;> rw [chosen]
  exact divides

/-- A percentage bound between two amounts holds between their increments, when one divides. -/
private theorem percent_increments_le {amount share total : ℕ} (divides : 10^9 ∣ total)
    (within : 100 * amount ≤ share * total) :
    100 * (amount / 10^9) ≤ share * (total / 10^9) := by
  obtain ⟨increments, rfl⟩ := divides
  rw [Nat.mul_div_cancel_left _ (by decide)]
  have := Nat.div_mul_le_self amount (10^9)
  have : share * (10^9 * increments) = 10^9 * (share * increments) := by ring
  omega

/-- The recorded votes of two epochs weigh at most `108 * share / 100` envelopes. -/
private theorem recordedVoteWeight_le (invariant : Invariant state)
    (within : StakeWithin stake share state) :
    100 * recordedVoteWeight state ≤ 108 * share * envelope stake := by
  have weight : recordedVoteWeight state ≤
      2 * (effectiveBalanceSum state / 10^9) * blockPerIncrement Preset.mainnet state * 54 :=
    flagRewardWeight_le ..
  have increments := percent_increments_le (increment_dvd_activeBalanceTotal invariant) within.2
  have rewards : activeBalanceTotal state / 10^9 * blockPerIncrement Preset.mainnet state ≤
      envelope stake := by
    unfold blockPerIncrement
    split
    · cases totalOk : getTotalActiveBalance state with
      | error => simp
      | ok total =>
        cases perOk : getBaseRewardPerIncrement Preset.mainnet total with
        | error => simp [perOk]
        | ok perIncrement =>
          simpa only [perOk, ← getTotalActiveBalance_toNat totalOk] using
            increments_mul_perIncrement_le perOk (getTotalActiveBalance_toNat totalOk ▸ within.1)
    · simp
  generalize envelope stake = bound at *
  generalize recordedVoteWeight state = votes at *
  generalize blockPerIncrement Preset.mainnet state = perIncrement at *
  generalize effectiveBalanceSum state / _ = effective at *
  generalize activeBalanceTotal state / _ = active at *
  calc _ ≤ 100 * (2 * effective * perIncrement * 54) := Nat.mul_le_mul_left _ weight
    _ = 108 * (100 * effective) * perIncrement := by ring
    _ ≤ 108 * (share * active) * perIncrement := by gcongr
    _ = 108 * share * (active * perIncrement) := by ring
    _ ≤ _ := by gcongr

/-- The rewards pass of an epoch adds at most `54/64 * (share/100)^2` envelopes. -/
private theorem processRewardsAndPenalties_balanceSum_le_envelope (altair : .altair ≤ fork)
    (indexable : state.RegistryIndexable) (divides : 10^9 ∣ activeBalanceTotal state)
    (within : StakeWithin stake share state) (shareAtLeastHundred : 100 ≤ share)
    (computed : processRewardsAndPenalties config state = .ok after) :
    640000 * balanceSum after ≤ 640000 * balanceSum state + 54 * share ^ 2 * envelope stake := by
  by_cases genesis : getCurrentEpoch state = GENESIS_EPOCH
  · rw [processRewardsAndPenalties_genesis config genesis] at computed
    cases computed
    omega
  -- The pass computes the participating balance of each flag, over the total active balance.
  have unfolded := computed
  simp only [processRewardsAndPenalties, genesis, altair, ↓reduceIte, ↓reduceDIte,
    bind_ok_iff] at unfolded
  obtain ⟨deltas, deltasOk, -⟩ := unfolded
  have flagDeltas := fun flagIndex => mapM_ok_of_mem deltasOk flagIndex (List.mem_finRange _)
  simp only [getFlagIndexDeltas, bind_ok_iff, liftAccessor_ok] at flagDeltas
  choose _ indices indicesOk participating participatingOk _ _ totals totalOk _ using flagDeltas
  replace totalOk := totalOk ⟨0, by decide⟩
  generalize totals ⟨0, _⟩ = total at totalOk
  have totalEq := getTotalActiveBalance_toNat totalOk
  have low : 10^9 ≤ total.toNat := (getTotalActiveBalance_bounds totalOk).1
  obtain ⟨perIncrement, perOk, -⟩ := getBaseRewardPerIncrement_eq (preset := Preset.mainnet)
    (by decide) (by decide) (UInt64.le_iff_toNat_le.mpr low)
  rw [← totalEq] at divides
  -- Each flag counts at most `share` percent of the active increments.
  have kept : ∀ flagIndex, 100 * ((participating flagIndex).toNat / 10^9) ≤
      share * (total.toNat / 10^9) := fun flagIndex => by
    refine percent_increments_le divides ?_
    obtain ⟨-, fits, value⟩ := getTotalBalance_ok_iff.mp (participatingOk flagIndex)
    have marked : sumMarked state.validators.data
        (markIndices state.validators.data.size (indices flagIndex)) ≤
          effectiveBalanceSum state := by
      rw [sumMarked_eq_sum, effectiveBalanceSum_eq_sum_range]
      refine sum_map_le_sum_map fun _ _ => ?_
      split <;> omega
    have least := Nat.mul_le_mul shareAtLeastHundred low
    have ratio := within.2
    rw [← totalEq] at ratio
    rw [value, UInt64.max_def]
    split
    · rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits]
      omega
    · change 100 * 10^9 ≤ _
      omega
  have rewards := processRewardsAndPenalties_measure_le_of_participating_share
    deltasRaise_balanceSum altair indexable computed totalOk perOk
    (fun flagIndex => ⟨_, indicesOk flagIndex, participatingOk flagIndex⟩) kept (by decide)
  have bounded := increments_mul_perIncrement_le perOk (totalEq ▸ within.1)
  have scaled := Nat.mul_le_mul_left (54 * share ^ 2) bounded
  change total.toNat / 10^9 * perIncrement.toNat ≤ _ at bounded
  change 640000 * balanceSum after ≤ 640000 * balanceSum state +
    54 * share ^ 2 * (total.toNat / 10^9 * perIncrement.toNat) at rewards
  omega

/-- An epoch transition adds at most `54/64 * (share/100)^2` envelopes to the supply. -/
private theorem processEpoch_supply_le_envelope (altair : .altair ≤ fork)
    (invariant : Invariant state) (within : StakeWithin stake share state)
    (shareAtLeastHundred : 100 ≤ share)
    (computed : processEpoch config checks state = .ok after) :
    640000 * supplyOf after ≤ 640000 * supplyOf state + 54 * share ^ 2 * envelope stake := by
  obtain ⟨scored, rewarded, head, rewardedOk, tail⟩ := processEpoch_cut .rewards computed
  -- The stages after the rewards bring no ether.
  have lowered := supply_le_of_tail altair tail
  -- Justification and the inactivity scores keep the registry, the balances and the queue.
  obtain _ | ⟨justifiedOk, _ | ⟨scoredOk, ⟨⟩⟩⟩ := head
  have justified := action_cases.mp justifiedOk
  have inactivity := action_cases.mp scoredOk
  simp only [Edge, altair, ↓reduceDIte] at justified inactivity
  have rewardsOk : processRewardsAndPenalties config scored = .ok rewarded :=
    action_cases.mp rewardedOk
  obtain ⟨-, -, -, -, -, validators, -⟩ := processJustificationAndFinalization_keeps justified
  have slot := processJustificationAndFinalization_slot justified
  have frame := processInactivityUpdates_frame inactivity
  have active : activeBalanceTotal scored = activeBalanceTotal state := by
    rw [frame]
    simp only [activeBalanceTotal, isActiveAt, getCurrentEpoch, validators, slot]
    rfl
  have effective : effectiveBalanceSum scored = effectiveBalanceSum state := by
    rw [frame]
    simp only [effectiveBalanceSum, validators]
  have same : supplyOf scored = supplyOf state := by
    rw [frame]
    obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok justified
    · rfl
    · rw [← weighJustificationAndFinalization_frame weighed]
      rfl
  have indexable := invariant.registryIndexable
  unfold BeaconState.RegistryIndexable at indexable
  rw [← validators, ← congrArg (·.validators) frame] at indexable
  have rewards := processRewardsAndPenalties_balanceSum_le_envelope altair indexable
    (active ▸ increment_dvd_activeBalanceTotal invariant)
    ⟨active ▸ within.1, by rw [active, effective]; exact within.2⟩ shareAtLeastHundred rewardsOk
  have pending : pendingDepositSum rewarded = pendingDepositSum scored :=
    pendingDepositSum_eq_of_pendingDeposits (by rw [processRewardsAndPenalties_frame rewardsOk])
  simp only [supplyOf] at *
  omega

/-- The slot step of the roots keeps what the bound reads. -/
private theorem processSlot_kept (computed : processSlot state = .ok after) :
    recordedVoteWeight after = recordedVoteWeight state ∧ supplyOf after = supplyOf state ∧
      activeBalanceTotal after = activeBalanceTotal state ∧
      effectiveBalanceSum after = effectiveBalanceSum state ∧
      getCurrentEpoch after = getCurrentEpoch state := by
  obtain ⟨_, rfl⟩ := processSlot_ok computed
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A later slot of the same epoch keeps the weight of the recorded votes. -/
private theorem recordedVoteWeight_of_slot {slot : Slot}
    (sameEpoch : getCurrentEpoch { state with slot := slot } = getCurrentEpoch state) :
    recordedVoteWeight { state with slot := slot } = recordedVoteWeight state := by
  have total : getTotalActiveBalance { state with slot := slot } = getTotalActiveBalance state := by
    unfold getTotalActiveBalance
    rw [sameEpoch]
    rfl
  simp only [recordedVoteWeight, blockPerIncrement, total]
  rfl

/-- The epoch of a state, as a number. -/
private abbrev epochOf (forked : ForkedBeaconState Preset.mainnet) : ℕ :=
  (getCurrentEpoch forked.state).toNat

/-- What each epoch may add, times 4,480,000: its flag rewards and two epochs of vote rewards. -/
private abbrev epochAllowance (share stake : ℕ) : ℕ :=
  (378 * share ^ 2 + 10800 * share) * envelope stake

/-- What a run from `first` to `last` may add, times 4,480,000.

In Gloas, `withdrawn` includes the final builder balances and `deposited` includes the initial ones.

The run slashes `slashed` Gwei of effective balance and holds `blocks` blocks. -/
private abbrev RunBound (share stake withdrawn deposited slashed blocks : ℕ)
    (first last : ForkedBeaconState Preset.mainnet) : Prop :=
  ∃ slashingRewards, 4096 * slashingRewards ≤ slashed ∧
    4480000 * (supplyOf last.state + withdrawn) + 10000 * recordedVoteWeight first.state +
        epochOf first * epochAllowance share stake ≤
      4480000 * (supplyOf first.state + deposited + slashingRewards) +
        10000 * recordedVoteWeight last.state + epochOf last * epochAllowance share stake +
        blocks * (5000 * envelope stake)

/-- Extend the bound with one block, using the supply and flows of the fork. -/
private theorem RunBound.block {engine : ExecutionEngine Preset.mainnet fork}
    -- The block and the totals before and after it.
    {block : BeaconBlock Preset.mainnet fork} {first : ForkedBeaconState Preset.mainnet}
    {withdrawn deposited slashed blocks nextWithdrawn nextDeposited : ℕ}
    -- The fork uses the Electra whistleblower quotient.
    (electra : .pectra ≤ fork)
    -- The active stake before the block is at most the cap.
    (within : activeBalanceTotal state ≤ stake)
    -- The block succeeds.
    (computed : processBlock config checks engine state block = .ok after)
    -- The bound holds through the preceding steps.
    (prior : RunBound share stake withdrawn deposited slashed blocks first { fork, state })
    -- The net rise across the block is at most its slashing, proposer and sync rewards.
    (bound : supplyOf after + nextWithdrawn + deposited ≤
      supplyOf state + withdrawn + nextDeposited +
        (slashedBalanceSum after - slashedBalanceSum state) /
          (parameters Preset.mainnet fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat +
        (flagRewardWeight Preset.mainnet (blockPerIncrement Preset.mainnet state) after -
          recordedVoteWeight state) / 448 + syncRewardCap Preset.mainnet state) :
    -- Charge the rise of the slashed balances and one more block.
    RunBound share stake nextWithdrawn nextDeposited
      (slashed + (slashedBalanceSum after - slashedBalanceSum state)) (blocks + 1)
      first { fork, state := after } := by
  -- From Electra the whistleblower quotient is `2^12`.
  have quotient : (parameters Preset.mainnet fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat = 4096 := by
    simp only [parameters, ge_iff_le, electra, ↓reduceIte]
    decide
  rw [quotient] at bound
  -- The base reward that the blocks pay is fixed in the epoch, so the weights read the same one.
  have weights : flagRewardWeight Preset.mainnet (blockPerIncrement Preset.mainnet state) after =
      recordedVoteWeight after := by
    unfold recordedVoteWeight
    rw [processBlock_blockPerIncrement computed]
  rw [weights] at bound
  -- The sync aggregate of a block pays at most one 896th of an envelope.
  have sync := syncRewardCap_le_of_total (state := state) (budget := stake) fun _ totalOk =>
    getTotalActiveBalance_toNat totalOk ▸ within
  have syncShare : 896 * syncRewardBound Preset.mainnet stake ≤ envelope stake := by
    simp only [syncRewardBound, envelope, Preset.epochIssuanceBeforeAltair]
    generalize Preset.mainnet.BASE_REWARD_FACTOR.toNat * (Nat.sqrt stake + 2) = rewards
    change 896 * (512 * (rewards * 2 / 64 / 32 / 512 + rewards * 2 / 64 / 32 / 512 * 8 / 56)) ≤
      rewards
    omega
  have votes := Nat.div_mul_le_self (recordedVoteWeight after - recordedVoteWeight state) 448
  have votesRise := processBlock_flagRewardWeight_le computed
  have perIncrement := processBlock_blockPerIncrement computed
  have epochSame : epochOf ⟨_, after⟩ = epochOf ⟨_, state⟩ :=
    congrArg (fun slot : Slot => (slot / 32).toNat) (frame_processBlock computed).slot
  obtain ⟨slashingRewards, rewardsLe, prior⟩ := prior
  refine ⟨slashingRewards + (slashedBalanceSum after - slashedBalanceSum state) / 4096,
    by omega, ?_⟩
  rw [epochSame, Nat.add_mul]
  simp only [recordedVoteWeight, perIncrement] at *
  omega

/-- A slot step keeps the bound of a run. -/
private theorem RunBound.slot {first current next : ForkedBeaconState Preset.mainnet}
    {withdrawn deposited slashed blocks : ℕ} (altair : .altair ≤ current.fork)
    (invariant : Invariant current.state) (within : StakeWithin stake share current.state)
    (shareAtLeastHundred : 100 ≤ share)
    (computed : advanceSlotAcross config checks current = .ok next)
    (bound : RunBound share stake withdrawn deposited slashed blocks first current) :
    RunBound share stake withdrawn deposited slashed blocks first next := by
  obtain ⟨fork, state⟩ := current
  obtain ⟨advanced, advancedOk, upgradedOk⟩ := bind_ok_iff.mp computed
  obtain ⟨run, rfl⟩ := advanceSlot_steps advancedOk
  have upgraded := (processUpgrades_supply_le upgradedOk).1
  have upgradedSlot := processUpgrades_slot upgradedOk
  have nextEpoch := getCurrentEpoch_toNat next.state
  rw [upgradedSlot] at nextEpoch
  change epochOf next = run.next.toNat / 32 at nextEpoch
  rw [run.next_toNat, Nat.succ_div, ← run.next_toNat] at nextEpoch
  have currentEpoch := getCurrentEpoch_toNat state
  change epochOf ⟨fork, state⟩ = state.slot.toNat / 32 at currentEpoch
  rw [← currentEpoch] at nextEpoch
  obtain ⟨votesKept, supplyKept, activeKept, effectiveKept, epochKept⟩ :=
    processSlot_kept run.cachedOk
  have votes : 100 * recordedVoteWeight state ≤ _ := recordedVoteWeight_le invariant within
  obtain ⟨slashingRewards, rewardsLe, bound⟩ := bound
  refine ⟨slashingRewards, rewardsLe, ?_⟩
  rcases processEpochIfLastSlot_cases run.epochedOk with ⟨last, epochOk⟩ | ⟨notLast, epochOk⟩
  · -- The last slot of an epoch runs the epoch transition.
    have boundary : 32 ∣ run.next.toNat := Nat.dvd_of_mod_eq_zero
      ((UInt64.toNat_mod ..).symm.trans (congrArg UInt64.toNat last))
    rw [ite_eq_left boundary] at nextEpoch
    have cachedInvariant := (frame_processSlot run.cachedOk).invariant invariant
    have epoch := processEpoch_supply_le_envelope altair cachedInvariant (stake := stake)
      (share := share) (by rw [StakeWithin, activeKept, effectiveKept]; exact within)
      shareAtLeastHundred
      epochOk
    rw [supplyKept] at epoch
    change supplyOf next.state ≤ supplyOf run.epoched at upgraded
    rw [nextEpoch, Nat.add_mul]
    have split : 1 * epochAllowance share stake =
        7 * (54 * share ^ 2 * envelope stake) + 100 * (108 * share * envelope stake) := by ring
    rw [split]
    change _ ≤ 4480000 * _ + 10000 * recordedVoteWeight state + _ + _ at bound
    omega
  · -- Any other slot keeps the epoch, the supply and the weight of the votes.
    have notBoundary : ¬ 32 ∣ run.next.toNat := fun boundary => notLast (UInt64.toNat_inj.mp
      ((UInt64.toNat_mod ..).trans (Nat.mod_eq_zero_of_dvd boundary)))
    rw [ite_eq_right notBoundary] at nextEpoch
    have result : run.result = { run.cached with slot := run.next } := by
      unfold AdvanceSlotRun.result
      rw [epochOk]
    rw [processUpgrades_of_not_due (upgradeDue_of_not_first notLast)] at upgradedOk
    cases upgradedOk
    have sameEpoch : getCurrentEpoch run.result = getCurrentEpoch state :=
      UInt64.toNat_inj.mp nextEpoch
    have votesSame : recordedVoteWeight run.result = recordedVoteWeight state := by
      rw [result] at sameEpoch ⊢
      exact (recordedVoteWeight_of_slot (sameEpoch.trans epochKept.symm)).trans votesKept
    have supplySame : supplyOf run.result = supplyOf state := by
      rw [result]
      exact supplyKept
    change 4480000 * (supplyOf run.result + _) + _ + _ ≤ _ + 10000 * recordedVoteWeight run.result +
      _ + _
    rw [votesSame, supplySame, nextEpoch]
    exact bound

end Helpers

@[expose] public section

/-- The Gwei withdrawn by the payloads of the Electra and Fulu blocks of a run. -/
def Run.payloadWithdrawals {preset : Preset} {config : Config} {checks : SignatureChecks}
    {first last : ForkedBeaconState preset} (run : Run config checks first last) : ℕ :=
  (run.stepList fun step => step.casesOn (fun _ => []) fun {fork} {_ _} _ signed _ _ =>
    if range : .pectra ≤ fork ∧ fork < .glamsterdam then
      [payloadWithdrawalAmount signed.message.body range]
    else []).sum

/-- The rise of the slashed balances over the steps of a run.

Each step counts the effective balance that it slashes, and a step that lowers them counts zero. -/
def Run.slashedRise {preset : Preset} {config : Config} {checks : SignatureChecks}
    {first last : ForkedBeaconState preset} (run : Run config checks first last) : ℕ :=
  (run.stepList fun {before after} _ =>
    [slashedBalanceSum after.state - slashedBalanceSum before.state]).sum

/-- Sum the epoch and block allowances and bound the vote weight left at the end. -/
private theorem RunBound.issued_le {config : Config} {checks : SignatureChecks}
    -- The mainnet run, stake limits and amounts on the two sides of the bound.
    {windowStart windowEnd : ForkedBeaconState Preset.mainnet}
    {stakeCap percent withdrawn deposited : ℕ} {window : Run config checks windowStart windowEnd}
    -- The run meets the bound including the recorded votes.
    (bound : RunBound percent stakeCap withdrawn deposited window.slashedRise window.blockCount
      windowStart windowEnd)
    -- The last state satisfies the transition invariant.
    (invariant : Invariant windowEnd.state)
    -- The stake limits hold there.
    (within : StakeWithin stakeCap percent windowEnd.state) :
    -- Count each epoch touched by the run.
    let epochs := epochOf windowEnd + 1 - epochOf windowStart
    -- Subtract deposits and the allowance for slashing rewards.
    let issued := supplyOf windowEnd.state + withdrawn -
      (supplyOf windowStart.state + deposited + window.slashedRise / 4096)
    -- Each epoch pays for flag rewards, vote rewards and at most 32 sync aggregates.
    4480000 * issued ≤ epochs * ((378 * percent ^ 2 + 10800 * percent + 160000) *
        Preset.mainnet.epochIssuanceBeforeAltair stakeCap) := by
  intro epochs issued
  obtain ⟨slashingRewards, rewardsLe, bound⟩ := bound
  have blocks := Nat.mul_le_mul_right (5000 * Preset.mainnet.epochIssuanceBeforeAltair stakeCap)
    (window.blockCount_le_epochs (by decide))
  have votes := recordedVoteWeight_le invariant within
  have epochLe : epochOf windowStart ≤ epochOf windowEnd :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps window.chainSteps)
  change _ ≤ epochs * 32 * _ at blocks
  change 4096 * slashingRewards ≤ window.slashedRise at rewardsLe
  change 4480000 * (supplyOf windowEnd.state + withdrawn) + _ + _ ≤ _ at bound
  have issuedEq : issued = supplyOf windowEnd.state + withdrawn -
      (supplyOf windowStart.state + deposited + window.slashedRise / 4096) := rfl
  have epochsEq : epochs + epochOf windowStart = epochOf windowEnd + 1 :=
    Nat.sub_add_cancel (Nat.le_succ_of_le epochLe)
  clear_value epochs issued
  have allowance := congrArg (· * epochAllowance percent stakeCap) epochsEq
  have split : epochAllowance percent stakeCap =
      378 * percent ^ 2 * envelope stakeCap + 100 * (108 * percent * envelope stakeCap) := by ring
  have total : epochs * ((378 * percent ^ 2 + 10800 * percent + 160000) * envelope stakeCap) =
      epochs * epochAllowance percent stakeCap + epochs * 32 * (5000 * envelope stakeCap) := by ring
  simp only [Nat.add_mul _ _ (epochAllowance _ _)] at allowance
  change 4480000 * issued ≤ epochs * ((378 * percent ^ 2 + 10800 * percent + 160000) *
    envelope stakeCap)
  rw [total]
  simp only [envelope] at *
  omega

/-- On the mainnet preset, a run in Electra and Fulu issues at most a bound for each epoch.

The bound grows as the square root of a cap on the active stake. -/
theorem netIssuance_le_of_run {config : Config} {checks : SignatureChecks}
    {genesisState windowStart windowEnd : ForkedBeaconState Preset.mainnet}
    -- The chain starts from a valid genesis state.
    (genesis : Genesis config checks genesisState)
    -- A run reaches the start of the window.
    (before : Run config checks genesisState windowStart)
    -- The window is a run from its start to its end.
    (window : Run config checks windowStart windowEnd)
    -- The window starts at Electra or later.
    (electra : .pectra ≤ windowStart.fork)
    -- The window ends before Gloas, where builder balances hold ether outside the balances.
    (beforeGloas : windowEnd.fork < .glamsterdam)
    -- A cap on the active stake in Gwei, and a percentage of it for the effective stake.
    {stakeCap percent : ℕ}
    -- The percentage is at least 100.
    (percentAtLeastHundred : 100 ≤ percent)
    -- At each state of the window, the active stake is at most the cap.
    --
    -- The effective stake of the whole registry is at most the percentage of the active stake.
    (bounded : ∀ state ∈ window.states, activeBalanceTotal state.state ≤ stakeCap ∧
      100 * effectiveBalanceSum state.state ≤ percent * activeBalanceTotal state.state) :
    -- The number of epochs that the window touches.
    let epochs := (getCurrentEpoch windowEnd.state).toNat + 1 -
      (getCurrentEpoch windowStart.state).toNat
    -- The net issuance: the rise of the supply, or zero, with the withdrawals added back.
    --
    -- It takes off the deposits, and the slashed effective balance over the whistleblower quotient.
    --
    -- That last term is an allowance for the rewards of the slashings, beyond the bound per epoch.
    --
    -- The first slashing penalty takes the same amount, and the bound does not count it.
    --
    -- Both quotients: Electra beacon chain specification, §Presets, Rewards and penalties.
    let issued := balanceSum windowEnd.state + pendingDepositSum windowEnd.state +
        window.payloadWithdrawals -
      (balanceSum windowStart.state + pendingDepositSum windowStart.state + window.spent.deposits +
        window.slashedRise / Preset.mainnet.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat)
    -- Times 4,480,000, it is at most the epochs times the allowance of an epoch, in envelopes.
    --
    -- An envelope is `64 * (isqrt S + 2)` Gwei, above the base rewards of an epoch at stake `S`.
    --
    -- The factor 64: Phase 0 beacon chain specification, §Presets, Rewards and penalties.
    --
    -- The allowance counts the flag rewards, the proposer rewards for votes, and 32 sync rewards.
    --
    -- 4,480,000 is `448 * 100^2`: a vote pays its proposer its weight over 448, and `100^2` scales.
    --
    -- The 448 is `(64 - 8) * 64 / 8`, from the weights 8 and 64.
    --
    -- 378 is `7 * 54`: the flag weights add up to 54 out of 64, and `4,480,000 / 64 / 100^2` is 7.
    --
    -- 10,800 is `100 * 108`: the votes of two epochs weigh at most `2 * 54` base rewards.
    --
    -- 160,000 is `32 * 5000`: each of 32 blocks pays at most one 896th of an envelope to sync.
    --
    -- The 32 slots of an epoch: Phase 0 beacon chain specification, §Presets, Time parameters.
    --
    -- The weights: Altair beacon chain specification, §Constants, Incentivization weights.
    4480000 * issued ≤ epochs * ((378 * percent ^ 2 + 10800 * percent + 160000) *
        Preset.mainnet.epochIssuanceBeforeAltair stakeCap) := by
  intro epochs issued
  have invariant := before.invariant genesis.invariant
  have bound : RunBound percent stakeCap window.payloadWithdrawals window.spent.deposits
      window.slashedRise window.blockCount windowStart windowEnd := by
    unfold Run.payloadWithdrawals Run.slashedRise
    clear issued epochs
    induction window with
    | nil => exact ⟨0, le_rfl, by simp [Run.stepList, Run.spent, Run.blockCount]⟩
    | @snoc current next prefixRun step induction =>
      have forkLe := fork_le_of_chainSteps prefixRun.chainSteps
      have stepBeforeGloas := Nat.lt_of_le_of_lt step.chainStep.fork_le beforeGloas
      have prefixBound := induction stepBeforeGloas fun state member =>
        bounded state (List.mem_append_left _ member)
      have currentWithin := bounded current
        (List.mem_append_left _ prefixRun.last_mem)
      simp only [Run.stepList, List.sum_append]
      cases step with
      | slot computed =>
        obtain ⟨slashingRewards, rewardsLe, bound⟩ := RunBound.slot
          (Nat.le_trans (by decide) (Nat.le_trans electra forkLe))
          (prefixRun.invariant invariant) currentWithin percentAtLeastHundred computed prefixBound
        exact ⟨slashingRewards, Nat.le_trans rewardsLe (Nat.le_add_right _ _), bound⟩
      | @block fork state after engine signed due computed =>
        obtain ⟨applied, rfl⟩ := applySignedBlock_steps computed
        have range : .pectra ≤ fork ∧ fork < .glamsterdam :=
          ⟨Nat.le_trans electra forkLe, stepBeforeGloas⟩
        have paid := processBlock_supply_add_withdrawals_le range applied.processedOk
        dsimp only
        rw [dite_eq_left range, List.sum_cons, List.sum_nil, Nat.add_zero, List.sum_cons,
          List.sum_nil, Nat.add_zero]
        apply RunBound.block range.1 currentWithin.1 applied.processedOk prefixBound
        change supplyOf applied.processed + _ + _ ≤ supplyOf state + _ +
          (_ + blockDepositAmount signed.message.body) + _ + _ + _
        dsimp only [supplyOf, recordedVoteWeight]
        omega
  exact bound.issued_le (window.invariant invariant)
    (bounded windowEnd window.last_mem)

/-- The gross amount in builder deposit requests carried by the blocks of a run. -/
def Run.builderDeposits {preset : Preset} {config : Config} {checks : SignatureChecks}
    {first last : ForkedBeaconState preset} (run : Run config checks first last) : ℕ :=
  (run.stepList fun step => step.casesOn (fun _ => []) fun _ signed _ _ =>
    [builderDepositAmount signed.message.body]).sum

/-- The Gwei newly charged by a run, even if several blocks keep the same expected withdrawals. -/
def Run.chargedWithdrawalAmount {preset : Preset} {config : Config} {checks : SignatureChecks}
    {first last : ForkedBeaconState preset} (run : Run config checks first last) : ℕ :=
  ((run.stepList Step.chargedWithdrawals).map (·.amount.toNat)).sum

/-- Carry the builder balances on the two sides of the bound, without adding reserved payments. -/
private theorem RunBound.of_gloas_run {config : Config} {checks : SignatureChecks}
    -- The chain starts at genesis.
    {genesisState first last : ForkedBeaconState Preset.mainnet}
    (genesis : Genesis config checks genesisState)
    -- The prefix reaches the first state of the window.
    (before : Run config checks genesisState first)
    -- The bound concerns the steps of this window.
    (window : Run config checks first last)
    -- Both endpoints have a builder registry.
    (gloas : .glamsterdam ≤ first.fork) (late : .glamsterdam ≤ last.fork)
    -- The validator registry fits at the end, so it fits throughout the run.
    (validatorsFit : last.state.validators.data.size ≤ 2 ^ 40)
    -- The builder registry meets the same limit.
    (buildersFit : (last.state.builders late).data.size ≤ 2 ^ 40)
    -- The percentage is at least 100.
    {stakeCap percent : ℕ} (percentAtLeastHundred : 100 ≤ percent)
    -- The stake limits hold at each state.
    (bounded : ∀ state ∈ window.states, StakeWithin stakeCap percent state.state) :
    -- Add the final builder balances to the charges and the initial ones to the deposits.
    RunBound percent stakeCap (builderBalanceSum last.state late + window.chargedWithdrawalAmount)
      (builderBalanceSum first.state gloas + window.spent.deposits + window.builderDeposits)
      window.slashedRise window.blockCount first last := by
  have invariant := before.invariant genesis.invariant
  unfold Run.builderDeposits Run.chargedWithdrawalAmount Run.slashedRise
  induction window with
  | nil => exact ⟨0, le_rfl, by simp [Run.stepList, Run.spent, Run.blockCount]⟩
  | @snoc current next prefixRun step induction =>
    have early := Nat.le_trans gloas (fork_le_of_chainSteps prefixRun.chainSteps)
    have validators := Nat.le_trans step.chainStep.registryGrows validatorsFit
    have builders := Nat.le_trans (step.chainStep.buildersGrowAcross early late) buildersFit
    have prior := induction early validators builders fun state member =>
      bounded state (List.mem_append_left _ member)
    have within := bounded current
      (List.mem_append_left _ prefixRun.last_mem)
    simp only [Run.stepList, List.map_append, List.sum_append]
    cases step with
    | slot computed =>
      -- Even at an epoch boundary a release only queues a withdrawal.
      have same : builderBalanceSum next.state late = builderBalanceSum current.state early := by
        unfold builderBalanceSum
        rw [builders_advanceSlotAcross early late computed]
      rw [same]
      obtain ⟨rewards, rewardsLe, bound⟩ := RunBound.slot (Nat.le_trans (by decide) early)
        (prefixRun.invariant invariant) within percentAtLeastHundred computed prior
      exact ⟨rewards, Nat.le_trans rewardsLe (Nat.le_add_right _ _), bound⟩
    | @block fork state after engine signed due computed =>
      -- The run from genesis to this block gives the builder debt invariant.
      have facts := (before.append prefixRun).paymentFacts paymentQuorumPositive_presets.1
        twoSlotsPerEpoch_presets.1 genesis (fun _ => validators) (fun _ => builders) early
      have paid := applySignedBlock_supply_add_chargedWithdrawals_le facts.covered validatorsFit
        buildersFit due computed
      obtain ⟨applied, rfl⟩ := applySignedBlock_steps computed
      simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
      apply RunBound.block (Nat.le_trans (by decide) early) within.1 applied.processedOk prior
      change supplyOf applied.processed + _ + _ ≤ supplyOf state + _ +
        (_ + (_ + blockDepositAmount signed.message.body) + (_ + builderDepositAmount
          signed.message.body)) + _ + _ + _
      dsimp only [ApplySignedBlockRun.result, supplyOf, recordedVoteWeight] at paid ⊢
      omega

/-- On the mainnet preset, a run within Gloas meets the net issuance bound per epoch. -/
theorem netIssuance_le_of_gloas_run {config : Config} {checks : SignatureChecks}
    -- Genesis is built from deposits.
    {genesisState : ForkedBeaconState Preset.mainnet}
    (genesis : Genesis config checks genesisState)
    -- The prefix may cross upgrades to reach Gloas.
    {first last : BeaconState Preset.mainnet .glamsterdam}
    (before : Run config checks genesisState { fork := .glamsterdam, state := first })
    -- The window stays within Gloas.
    (window : Run config checks { fork := .glamsterdam, state := first }
      { fork := .glamsterdam, state := last })
    -- The validator registry fits below the builder flag at bit 40.
    --
    -- The flag: Gloas beacon chain specification, §Constants, Index flags.
    (validatorsFit : last.validators.data.size ≤ 2 ^ 40)
    -- The builder registry meets the same limit.
    (buildersFit : (last.builders (by decide)).data.size ≤ 2 ^ 40)
    -- The cap is in Gwei and the percentage is at least 100.
    {stakeCap percent : ℕ} (percentAtLeastHundred : 100 ≤ percent)
    -- Each state meets the active stake cap and the limit on effective stake relative to it.
    (bounded : ∀ state ∈ window.states, activeBalanceTotal state.state ≤ stakeCap ∧
      100 * effectiveBalanceSum state.state ≤ percent * activeBalanceTotal state.state) :
    -- Count every epoch the window touches.
    let epochs := (getCurrentEpoch last).toNat + 1 - (getCurrentEpoch first).toNat
    -- Add back each new charge and take off the deposits and the slashing allowance.
    --
    -- The quotient: Electra beacon chain specification, §Presets, Rewards and penalties.
    let issued := balanceSum last + pendingDepositSum last + builderBalanceSum last (by decide) +
        window.chargedWithdrawalAmount -
      (balanceSum first + pendingDepositSum first + builderBalanceSum first (by decide) +
        window.spent.deposits + window.builderDeposits +
        window.slashedRise / Preset.mainnet.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat)
    -- The flag, proposer and sync rewards have the same per-epoch bound as in Electra and Fulu.
    --
    -- The comments on the Electra and Fulu statement above derive each of its numbers.
    4480000 * issued ≤ epochs * ((378 * percent ^ 2 + 10800 * percent + 160000) *
        Preset.mainnet.epochIssuanceBeforeAltair stakeCap) := by
  have bound := RunBound.of_gloas_run genesis before window (Nat.le_refl _) (Nat.le_refl _)
    validatorsFit buildersFit percentAtLeastHundred bounded
  have result := bound.issued_le (window.invariant (before.invariant genesis.invariant))
    (bounded _ window.last_mem)
  simpa only [supplyOf, epochOf, Nat.add_assoc] using! result

end

end EthLib.Consensus
