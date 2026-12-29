module

public import EthLib.Consensus.Proofs.Transition.ChainRoots
public import EthLib.Consensus.Proofs.Transition.EpochReads
public import EthLib.Consensus.Proofs.Transition.Totality.ChainRun
public import EthLib.Consensus.Proofs.Transition.Totality.SupplyBlock
import EthLib.Consensus.Proofs.Transition.EpochRewards
import EthLib.Consensus.Proofs.Transition.Totality.Supply
import Mathlib.Tactic.Ring

/-!
# Proofs: a cap on net issuance over Electra and Fulu runs

On the mainnet preset, a run within Electra and Fulu issues at most a fixed amount per epoch.

The amount grows as the square root of a cap on the active stake.
-/

namespace EthLib.Consensus

open Base EpochStage EpochTrace

section Helpers

variable {config : Config} {checks : SignatureChecks} {fork : Fork} {stake share : ℕ}
  {state after : BeaconState Preset.mainnet fork}

/-- The supply: the balances plus the pending deposits. -/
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

/-- A block pays at most its deposits, the slashing rewards, its vote rewards and the sync rewards.

The supply counts the payload withdrawals back. -/
private theorem processBlock_supply_le_envelope {engine : ExecutionEngine Preset.mainnet fork}
    {block : BeaconBlock Preset.mainnet fork}
    -- The fork is Electra or Fulu.
    (range : .pectra ≤ fork ∧ fork < .glamsterdam)
    -- The active stake before the block is at most `stake`.
    (within : activeBalanceTotal state ≤ stake)
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after) :
    -- Times 4,480,000, the supply after the block plus its payload withdrawals is at most a sum.
    4480000 * (supplyOf after + payloadWithdrawalAmount block.body range) ≤
      -- The supply before, the deposits, and the slashed rise over the whistleblower quotient.
      4480000 * (supplyOf state + blockDepositAmount block.body +
        (slashedBalanceSum after - slashedBalanceSum state) / 4096) +
      -- The rise of the weight of the votes, over 448, and one 896th of an envelope for sync.
      10000 * (recordedVoteWeight after - recordedVoteWeight state) + 5000 * envelope stake := by
  have bound := processBlock_supply_add_withdrawals_le range computed
  -- From Electra the whistleblower quotient is `2^12`.
  have quotient : (parameters Preset.mainnet fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat = 4096 := by
    simp only [parameters, ge_iff_le, range.1, ↓reduceIte]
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
  have share : 896 * syncRewardBound Preset.mainnet stake ≤ envelope stake := by
    simp only [syncRewardBound, envelope, Preset.epochIssuanceBeforeAltair]
    generalize Preset.mainnet.BASE_REWARD_FACTOR.toNat * (Nat.sqrt stake + 2) = rewards
    change 896 * (512 * (rewards * 2 / 64 / 32 / 512 + rewards * 2 / 64 / 32 / 512 * 8 / 56)) ≤
      rewards
    omega
  have votes := Nat.div_mul_le_self (recordedVoteWeight after - recordedVoteWeight state) 448
  simp only [supplyOf, recordedVoteWeight] at *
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

The run withdraws `withdrawn`, deposits `deposited`, slashes `slashed` and holds `blocks` blocks. -/
private abbrev RunBound (share stake withdrawn deposited slashed blocks : ℕ)
    (first last : ForkedBeaconState Preset.mainnet) : Prop :=
  ∃ slashingRewards, 4096 * slashingRewards ≤ slashed ∧
    4480000 * (supplyOf last.state + withdrawn) + 10000 * recordedVoteWeight first.state +
        epochOf first * epochAllowance share stake ≤
      4480000 * (supplyOf first.state + deposited + slashingRewards) +
        10000 * recordedVoteWeight last.state + epochOf last * epochAllowance share stake +
        blocks * (5000 * envelope stake)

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
        (List.mem_append_left _ (by cases prefixRun <;> simp [Run.states]))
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
        have blockBound := processBlock_supply_le_envelope range currentWithin.1 applied.processedOk
        have votesRise := processBlock_flagRewardWeight_le applied.processedOk
        have perIncrement := processBlock_blockPerIncrement applied.processedOk
        have epochSame : epochOf ⟨_, applied.processed⟩ = epochOf ⟨_, state⟩ :=
          congrArg (fun slot : Slot => (slot / 32).toNat)
            (frame_processBlock applied.processedOk).slot
        obtain ⟨slashingRewards, rewardsLe, bound⟩ := prefixBound
        dsimp only
        rw [dite_eq_left range]
        refine ⟨slashingRewards + (slashedBalanceSum applied.processed - slashedBalanceSum state) /
          4096, ?_, ?_⟩
        · change _ ≤ _ + (slashedBalanceSum applied.processed - slashedBalanceSum state + 0)
          omega
        change 4480000 * (supplyOf applied.processed +
            (_ + payloadWithdrawalAmount signed.message.body range)) + _ + _ ≤
          4480000 * (_ + (_ + blockDepositAmount signed.message.body) + _) +
            10000 * recordedVoteWeight applied.processed + epochOf ⟨_, applied.processed⟩ * _ +
            (_ + 1) * _
        rw [epochSame, Nat.add_mul]
        simp only [supplyOf, recordedVoteWeight, perIncrement] at *
        omega
  obtain ⟨slashingRewards, rewardsLe, bound⟩ := bound
  have blocks := Nat.mul_le_mul_right (5000 * Preset.mainnet.epochIssuanceBeforeAltair stakeCap)
    (window.blockCount_le_epochs (by decide))
  have votes := recordedVoteWeight_le (window.invariant invariant)
    (bounded windowEnd (by cases window <;> simp [Run.states]))
  have epochLe : epochOf windowStart ≤ epochOf windowEnd :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps window.chainSteps)
  change _ ≤ epochs * 32 * _ at blocks
  change 4096 * slashingRewards ≤ window.slashedRise at rewardsLe
  change 4480000 * (supplyOf windowEnd.state + window.payloadWithdrawals) + _ + _ ≤ _ at bound
  have issuedEq : issued = supplyOf windowEnd.state + window.payloadWithdrawals -
      (supplyOf windowStart.state + window.spent.deposits + window.slashedRise / 4096) := rfl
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

end

end EthLib.Consensus
