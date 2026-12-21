module

public import EthLib.Consensus.Proofs.Accessors
public import EthLib.Consensus.Proofs.Transition.BalanceNotRaised
public import EthLib.Consensus.Proofs.Transition.EpochDecomposition
public import EthLib.Consensus.Proofs.Transition.EpochRewards
import EthLib.Base.Proofs.Nat
import EthLib.Consensus.Proofs.Transition.RewardDeltas
public import EthLib.Consensus.Proofs.Transition.Totality.EffectiveBalances
public import EthLib.Consensus.Proofs.Transition.Totality.PendingDeposits
public import EthLib.Consensus.Proofs.Transition.Totality.Rewards
public import EthLib.Consensus.Proofs.Transition.Totality.RegistryLoad

/-!
# Proofs: the supply grows by at most the issuance over one epoch

The ceiling on a balance after the rewards grows about 4.5 times per epoch on mainnet.

So it cannot bound the next epoch.

The supply grows slowly: the sum of the balances and of the amounts of the pending deposits.

From Altair, only the rewards of the three flags raise it in the epoch transition.

The pending deposits move amounts from the queue to the balances, or drop them.

The other steps keep or lower the balances.

When no flag was set by more balance than is active, the rise over one epoch is small.

The effective balances follow the balances within the hysteresis band.

So their sum stays at most a fixed multiple of the sum of the balances, 4/3 on mainnet.

The ratio is `Q / (Q - D)` for the hysteresis quotient `Q = 4` and downward multiplier `D = 1`.

The Phase 0 beacon chain specification sets both on mainnet, §Presets, Misc.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 EpochStage EpochTrace

variable {preset : Preset} {fork : Base.Fork} {state after : BeaconState preset fork}
  {config : Config}

/-- A bound on what the rewards of one epoch add to the supply, from Altair.

It is the base reward factor times two more than the root of the active balance, times 54/64.

The weights of the three flags add up to 54, out of a denominator of 64.

The Altair beacon chain specification sets these weights, §Constants, Incentivization weights. -/
def Preset.epochIssuance (preset : Preset) (total : Nat) : Nat :=
  preset.BASE_REWARD_FACTOR.toNat * (Nat.sqrt total + 2) * 54 / 64

/-- The bound on the issuance grows with the active balance. -/
theorem Preset.epochIssuance_mono {total total' : Nat} (le : total ≤ total') :
    preset.epochIssuance total ≤ preset.epochIssuance total' := by
  unfold Preset.epochIssuance
  gcongr

/-- On mainnet, at an active balance of `2^57` Gwei, the issuance bound is below `2^35` Gwei.

That is about 1.44 * 10^8 ETH at stake, and about 20.5 ETH of rewards. -/
theorem Preset.epochIssuance_mainnet : Preset.mainnet.epochIssuance (2 ^ 57) < 2 ^ 35 := by
  have root : Nat.sqrt (2 ^ 57) = 379625062 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  simp only [Preset.epochIssuance, root]
  decide

/-- A whole number of increments within the downward band is at most a multiple of the balance.

The band is the increment over the quotient, times the multiplier. -/
private theorem aligned_mul_le {increment quotient multiplier value balance : Nat}
    (aligned : value % increment = 0)
    (band : value ≤ balance + increment / quotient * multiplier) :
    value * (quotient - multiplier) ≤ balance * quotient := by
  rcases Nat.eq_zero_or_pos value with rfl | positive
  · simp
  have large : increment ≤ value := Nat.le_of_dvd positive (Nat.dvd_of_mod_eq_zero aligned)
  have scaled : value * quotient ≤
      balance * quotient + increment / quotient * quotient * multiplier := by
    calc value * quotient ≤ (balance + increment / quotient * multiplier) * quotient :=
          Nat.mul_le_mul_right _ band
      _ = balance * quotient + increment / quotient * quotient * multiplier := by
          rw [Nat.add_mul, Nat.mul_right_comm]
  have small : increment / quotient * quotient * multiplier ≤ value * multiplier :=
    Nat.mul_le_mul_right _ ((Nat.div_mul_le_self _ _).trans large)
  rw [Nat.mul_sub]
  omega

/-- An updated effective balance is at most a multiple of the balance, if the old one is aligned.

The multiple is the hysteresis quotient over that quotient less the downward multiplier. -/
private theorem updatedEffectiveBalance_mul_le {largest balance effectiveBalance result : Gwei}
    (aligned : effectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (computed : updatedEffectiveBalance preset largest balance effectiveBalance = .ok result) :
    result.toNat *
        (preset.HYSTERESIS_QUOTIENT.toNat - preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat) ≤
      balance.toNat * preset.HYSTERESIS_QUOTIENT.toNat := by
  have band := updatedEffectiveBalance_le_add computed
  rw [Preset.downwardBand, UInt64.toNat_div] at band
  rcases updatedEffectiveBalance_eq_or_le computed with rfl | ⟨below, -⟩
  · refine aligned_mul_le (increment := preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ?_ band
    rw [← UInt64.toNat_mod, aligned]
    rfl
  · exact Nat.mul_le_mul (UInt64.le_iff_toNat_le.mp below) (Nat.sub_le _ _)

/-- The sum of the balances reads them at each position below their size. -/
private theorem balanceSum_eq_sum_range (state : BeaconState preset fork) :
    balanceSum state = ((List.range state.balances.data.size).map fun j =>
      ((state.balances.data[j]?).map (·.toNat)).getD 0).sum := by
  unfold balanceSum
  congr 1
  apply List.ext_getElem
  · simp
  · intro i first second
    simp [Array.getElem?_eq_getElem (by simpa using first)]

/-- After the update of the effective balances, their sum is at most a multiple of the balances. -/
theorem processEffectiveBalanceUpdates_effectiveBalanceSum_le
    -- The balances and the registry have the same size.
    (matched : BalancesMatch state)
    -- Each effective balance before the update is a whole number of increments.
    (aligned : EffectiveBalancesAligned state)
    -- The update of the effective balances takes `state` to `after`.
    (computed : processEffectiveBalanceUpdates state = .ok after) :
    -- The multiple is the quotient over the quotient less the downward multiplier, 4/3 on mainnet.
    --
    -- Quotient 4, multiplier 1 on mainnet: Phase 0 beacon chain specification, §Presets, Misc.
    effectiveBalanceSum after *
        (preset.HYSTERESIS_QUOTIENT.toNat - preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat) ≤
      balanceSum after * preset.HYSTERESIS_QUOTIENT.toNat := by
  -- The effective balances follow the balances within the hysteresis band.
  --
  -- Each positive effective balance is a whole number of increments.
  --
  -- So the band is a fraction of it.
  have sizes := sameSizes_processEffectiveBalanceUpdates computed
  rw [effectiveBalanceSum_eq_sum_range, balanceSum_eq_sum_range,
    processEffectiveBalanceUpdates_balances computed, sizes.1, matched,
    ← sum_map_mul_right, ← sum_map_mul_right]
  refine sum_map_le_sum_map fun index member => ?_
  have inside := List.mem_range.mp member
  have found := Array.getElem?_eq_getElem inside
  have owned := Array.getElem?_eq_getElem (xs := state.balances.data)
    (by rw [matched]; exact inside)
  obtain ⟨effectiveBalance, updated, scalar⟩ :=
    processEffectiveBalanceUpdates_effectiveBalance_eq computed found owned
  rw [updated, owned]
  exact updatedEffectiveBalance_mul_le (aligned _ (Array.getElem_mem _)) scalar

/-- A positive total times a factor, over its root, is at most the factor times the root plus 2. -/
theorem mul_div_sqrt_le {total : Nat} (positive : 0 < total) (factor : Nat) :
    total * factor / Nat.sqrt total ≤ factor * (Nat.sqrt total + 2) := by
  have rootPositive : 0 < Nat.sqrt total := Nat.sqrt_pos.mpr positive
  -- The total is below the square of the root plus one.
  have below : total ≤ Nat.sqrt total * (Nat.sqrt total + 2) := by
    have := Nat.lt_succ_sqrt total
    rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add, Nat.mul_add] at this
    rw [Nat.mul_add]
    omega
  calc total * factor / Nat.sqrt total
      ≤ Nat.sqrt total * ((Nat.sqrt total + 2) * factor) / Nat.sqrt total := by
        refine Nat.div_le_div_right ?_
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ below
    _ = factor * (Nat.sqrt total + 2) := by
        rw [Nat.mul_div_cancel_left _ rootPositive, Nat.mul_comm]

/-- Whole increments of a positive total, times one increment's share of a factor, are bounded.

The share is the increment times the factor over the root of the total.

The bound is the factor times the root plus 2. -/
theorem div_mul_div_sqrt_le {total increment : Nat} (positive : 0 < total) (factor : Nat) :
    total / increment * (increment * factor / Nat.sqrt total) ≤
      factor * (Nat.sqrt total + 2) :=
  Nat.le_trans (div_mul_div_le_mul_div _ _ _ _) (mul_div_sqrt_le positive _)

/-- The rise of the rewards over one epoch is at most the issuance bound.

The rise is one base reward per increment for each active increment, times 54/64.

The Altair beacon chain specification sets these weights, §Constants, Incentivization weights. -/
private theorem rise_le_epochIssuance {total increment : Nat} (positive : 0 < total) :
    total / increment * (increment * preset.BASE_REWARD_FACTOR.toNat / Nat.sqrt total) * 54 / 64 ≤
      preset.epochIssuance total := by
  unfold Preset.epochIssuance
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (div_mul_div_sqrt_le positive _))

/-- The base reward per increment is the increment times the factor over the root of the total.

It succeeds when the total is at least one positive increment and the product fits. -/
private theorem getBaseRewardPerIncrement_eq
    (positive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (fits : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    {total : Gwei} (low : preset.EFFECTIVE_BALANCE_INCREMENT ≤ total) :
    ∃ per, getBaseRewardPerIncrement preset total = .ok per ∧
      per.toNat = preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat /
        Nat.sqrt total.toNat := by
  have root := toNat_integerSquareroot total
  have rootPositive : 0 < Nat.sqrt total.toNat :=
    Nat.sqrt_pos.mpr (Nat.lt_of_lt_of_le positive (UInt64.le_iff_toNat_le.mp low))
  have nonzero : integerSquareroot total ≠ 0 := fun zero => by
    rw [zero, UInt64.toNat_zero] at root
    omega
  have computed : getBaseRewardPerIncrement preset total =
      .ok (preset.EFFECTIVE_BALANCE_INCREMENT * preset.BASE_REWARD_FACTOR /
        integerSquareroot total) := by
    simp only [getBaseRewardPerIncrement, liftArith, mulChecked_of_lt fits, bind, Except.bind,
      divChecked, nonzero, ite_false, Except.mapError]
  exact ⟨_, computed, toNat_getBaseRewardPerIncrement computed⟩

/-- Two states with the same registry, slot and flags have the same reads of the rewards. -/
theorem rewardReads_congr
    -- Another state of the fork.
    {other : BeaconState preset fork}
    -- The state `other` has the registry of `state`.
    (validators : other.validators = state.validators)
    -- The state `other` has the slot of `state`.
    (slot : other.slot = state.slot)
    -- The state `other` has the flags of the previous epoch of `state`, which Altair reads use.
    (previous : other.previousEpochParticipation = state.previousEpochParticipation)
    -- The state `other` has the flags of the current epoch of `state`, which Altair reads use.
    (current : other.currentEpochParticipation = state.currentEpochParticipation) :
    -- The total active balance is the same.
    getTotalActiveBalance other = getTotalActiveBalance state ∧
      -- The total balance of any indices is the same.
      (∀ indices, getTotalBalance other indices = getTotalBalance state indices) ∧
      -- The unslashed participating indices of any flag and epoch are the same.
      (∀ altair flagIndex epoch, getUnslashedParticipatingIndices other altair flagIndex epoch =
        getUnslashedParticipatingIndices state altair flagIndex epoch) ∧
      -- The previous epoch is the same.
      getPreviousEpoch other = getPreviousEpoch state := by
  refine ⟨?_, fun indices => ?_, fun altair flagIndex epoch => ?_, ?_⟩
  · simp only [getTotalActiveBalance, getActiveValidatorIndicesChecked, getTotalBalance,
      getCurrentEpoch, validators, slot]
    rfl
  · simp only [getTotalBalance, validators]
  · simp only [getUnslashedParticipatingIndices, getActiveValidatorIndicesChecked, getValidator,
      getPreviousEpoch, getCurrentEpoch, validators, slot, previous, current]
    rfl
  · simp only [getPreviousEpoch, getCurrentEpoch, slot]

/-- A step that keeps the queue of pending deposits keeps their sum. -/
theorem pendingDepositSum_eq_of_pendingDeposits
    (same : after.pendingDeposits = state.pendingDeposits) :
    pendingDepositSum after = pendingDepositSum state := by
  unfold pendingDepositSum
  rw [same]

/-- A step that keeps the balances keeps their sum. -/
theorem balanceSum_eq_of_balances (same : after.balances = state.balances) :
    balanceSum after = balanceSum state := by
  unfold balanceSum
  rw [same]

/-- The slashings never raise the sum of the balances. -/
private theorem balanceSum_processSlashings_le (computed : processSlashings state = .ok after) :
    balanceSum after ≤ balanceSum state := by
  rw [balanceSum_eq_sum_range, balanceSum_eq_sum_range, (sameSizes_processSlashings computed).2]
  refine sum_map_le_sum_map fun index _ => ?_
  cases found : after.balances.data[index]? with
  | none => exact Nat.zero_le _
  | some later =>
    obtain ⟨earlier, atState, low⟩ := balanceNotRaised_processSlashings computed index later found
    rw [atState]
    exact low

/-- A step from the registry updates to the effective balances raises no supply.

The supply is the sum of the balances and of the amounts of the pending deposits. -/
theorem supply_le_of_action {config : Config} {checks : SignatureChecks}
    {stage : EpochStage}
    (member : stage ∈ [.registry, .slashings, .eth1Reset, .pendingDeposits,
      .pendingConsolidations, .payments, .effectiveBalances])
    (computed : action config checks stage state = .ok after) :
    balanceSum after + pendingDepositSum after ≤ balanceSum state + pendingDepositSum state := by
  have edge := action_cases.mp computed
  cases stage <;> simp only [Edge] at edge <;> try (simp at member; done)
  case pendingDeposits =>
    split at edge
    · rename_i electra
      unfold pendingDepositSum
      simp only [electra, ↓reduceDIte]
      exact processPendingDeposits_total_le edge
    · subst edge
      exact Nat.le_refl _
  case payments =>
    split at edge
    · rw [processBuilderPendingPayments_eq edge]
      exact Nat.le_refl _
    · subst edge
      exact Nat.le_refl _
  all_goals
    have pending := pendingDepositSum_eq_of_pendingDeposits
      (loadKeptLaws.epochEdge (by simp) computed).2
    refine Nat.add_le_add ?_ (Nat.le_of_eq pending)
  case registry => exact Nat.le_of_eq (balanceSum_eq_of_balances
    (processRegistryUpdates_balances edge))
  case slashings => exact balanceSum_processSlashings_le edge
  case eth1Reset =>
    split at edge
    · rw [processEth1DataReset_frame edge]
      exact Nat.le_refl _
    · subst edge
      exact Nat.le_refl _
  case pendingConsolidations =>
    split at edge
    · exact Nat.le_of_eq (processPendingConsolidations_kept edge).2
    · subst edge
      exact Nat.le_refl _
  case effectiveBalances => exact Nat.le_of_eq (balanceSum_eq_of_balances
    (processEffectiveBalanceUpdates_balances edge))

/-- A stage between the rewards and the effective balance updates raises no supply. -/
theorem supply_le_of_mem_stagesBetween {config : Config} {checks : SignatureChecks}
    {stage : EpochStage} (member : stage ∈ stagesBetween .rewards .effectiveBalances)
    (computed : action config checks stage state = .ok after) :
    balanceSum after + pendingDepositSum after ≤ balanceSum state + pendingDepositSum state :=
  supply_le_of_action (by revert member; cases stage <;> decide) computed

/-- From Altair, the steps after the rewards raise no supply. -/
private theorem supply_le_of_tail {config : Config} {checks : SignatureChecks}
    (altair : .altair ≤ fork)
    (trace : EpochTrace (action config checks) (stagesAfter .rewards) state after) :
    balanceSum after + pendingDepositSum after ≤ balanceSum state + pendingDepositSum state := by
  obtain ⟨ready, middle, head, updatedOk, last⟩ :=
    trace.cut_after (last := .effectiveBalances) (by decide)
  have before := head.transport
    (fun first second =>
      balanceSum second + pendingDepositSum second ≤ balanceSum first + pendingDepositSum first)
    (fun _ => Nat.le_refl _) (fun one two => Nat.le_trans two one)
    (fun _ member _ _ ok => supply_le_of_mem_stagesBetween member ok)
  have raised := Nat.le_trans (supply_le_of_action (by simp) updatedOk) before
  -- The last steps keep the balances and the queue of pending deposits.
  have balances := balanceSum_eq_of_balances (sameBalancesRegistryScores_tail altair last).1
  have queue := last.transport LoadKept LoadKept.refl LoadKept.trans fun stage member _ _ ok => by
    by_cases rotation : stage = .participation
    · subst rotation
      have edge := action_cases.mp ok
      simp only [Edge, altair, ↓reduceDIte] at edge
      subst edge
      exact ⟨rfl, rfl⟩
    · refine loadKeptLaws.epochEdge ⟨?_, ?_, rotation, ?_⟩ ok <;>
        exact ne_of_mem_of_not_mem member (by decide)
  rw [balances, pendingDepositSum_eq_of_pendingDeposits queue.2]
  exact raised

/-- A measure that reads only the registry, the balances and the queue of pending deposits. -/
def ReadsSupply (measure : BeaconState preset fork → Nat) : Prop :=
  ∀ {a b : BeaconState preset fork}, b.validators = a.validators → b.balances = a.balances →
    b.pendingDeposits = a.pendingDeposits → measure b = measure a

/-- The supply reads only the balances and the queue of pending deposits. -/
theorem readsSupply_supply :
    ReadsSupply (preset := preset) (fork := fork) fun s => balanceSum s + pendingDepositSum s :=
  fun _ balances pending => by
    simp only [balanceSum_eq_of_balances balances, pendingDepositSum_eq_of_pendingDeposits pending]

/-- The deltas at one position raise the supply by at most the reward there. -/
theorem deltasRaise_supply :
    DeltasRaise (preset := preset) (fork := fork) fun s => balanceSum s + pendingDepositSum s :=
  fun {_ _ _ state _} computed => by
    have raised := deltasRaise_balanceSum computed
    obtain ⟨_, _, _, inside, _, rfl⟩ := applyDeltas_eq_ok_iff.mp computed
    -- A new balance keeps the queue.
    have same (balance : Gwei) :
        pendingDepositSum (state.putBalance _ inside balance) = pendingDepositSum state := rfl
    simp only [same]
    omega

/-- From Altair, the first three epoch steps raise a measure by at most the issuance bound. -/
theorem measure_le_of_head
    -- A configuration, the signature checks, and a measure of states.
    {config : Config} {checks : SignatureChecks}
    {measure : BeaconState preset fork → Nat}
    -- The deltas raise the measure by at most their rewards.
    (raise : DeltasRaise measure)
    -- The measure reads only the registry, the balances and the queue.
    (reads : ReadsSupply measure)
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The increment is positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The base reward of one increment fits.
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The total active balance of the state before the epoch succeeds with `total`.
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    -- The balance that set each flag in the previous epoch.
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    -- For each flag, the unslashed participating indices and their total balance succeed.
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex))
    -- No flag of the previous epoch was set by more balance than is active.
    (kept : ∀ flagIndex, participatingBalance flagIndex ≤ total)
    -- Justification and finalization, the update of the scores and the rewards reach `after`.
    (trace : EpochTrace (action config checks) [.justification, .inactivity, .rewards]
      state after) :
    -- The measure rises by at most the issuance bound at the total active balance.
    measure after ≤ measure state + preset.epochIssuance total.toNat := by
  obtain _ | ⟨justifiedOk, trace⟩ := trace
  obtain _ | ⟨scoredOk, trace⟩ := trace
  obtain _ | ⟨rewardedOk, trace⟩ := trace
  cases trace
  rename_i justified scored
  have justifiedEq : processJustificationAndFinalization config state = .ok justified :=
    action_cases.mp justifiedOk
  have scoredEq := action_cases.mp scoredOk
  simp only [Edge, altair, ↓reduceDIte] at scoredEq
  have rewardedEq : processRewardsAndPenalties config scored = .ok after :=
    action_cases.mp rewardedOk
  -- Justification changes only the checkpoints and their bits, and the scores only the scores.
  obtain ⟨-, -, -, -, -, validators1, -, -, previous1, current1⟩ :=
    processJustificationAndFinalization_keeps justifiedEq
  have slot1 := processJustificationAndFinalization_slot justifiedEq
  have kept1 : justified.balances = state.balances ∧
      justified.pendingDeposits = state.pendingDeposits := by
    obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok justifiedEq
    · exact ⟨rfl, rfl⟩
    · have rest := weighJustificationAndFinalization_frame weighed
      exact ⟨by rw [← rest], by rw [← rest]⟩
  have scoredFrame := processInactivityUpdates_frame scoredEq
  have field {α : Type} (read : BeaconState preset fork → α)
      (same : ∀ scores, read { justified with inactivityScores := scores } = read justified) :
      read scored = read justified := by
    rw [scoredFrame]
    exact same _
  -- So the rewards read the registry, the slot and the flags of the state before the epoch.
  obtain ⟨activeSame, totalSame, indicesSame, previousSame⟩ := rewardReads_congr
    ((field _ fun _ => rfl).trans validators1) ((field _ fun _ => rfl).trans slot1)
    ((field _ fun _ => rfl).trans previous1) ((field _ fun _ => rfl).trans current1)
  obtain ⟨perIncrement, per, perValue⟩ := getBaseRewardPerIncrement_eq increment perIncrement
    (le_getTotalBalance (getTotalActiveBalance_ok active))
  have rise := processRewardsAndPenalties_measure_le_of_participating_le raise altair
    (by
      unfold BeaconState.RegistryIndexable
      rw [(field _ fun _ => rfl).trans validators1]
      exact within.indexable)
    rewardedEq (activeSame.trans active) per
    (fun flagIndex => by
      obtain ⟨indices, listed, weighs⟩ := weighed flagIndex
      exact ⟨indices, by rw [indicesSame, previousSame]; exact listed,
        by rw [totalSame]; exact weighs⟩)
    kept increment
  have bounded := rise_le_epochIssuance (preset := preset)
    (increment := preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (Nat.lt_of_lt_of_le increment (UInt64.le_iff_toNat_le.mp
      (le_getTotalBalance (getTotalActiveBalance_ok active))))
  rw [← perValue] at bounded
  -- The scores and justification keep the registry, the balances and the queue.
  have same : measure scored = measure state :=
    reads ((field _ fun _ => rfl).trans validators1) ((field _ fun _ => rfl).trans kept1.1)
      ((field _ fun _ => rfl).trans kept1.2)
  omega

/-- From Altair, the first three epoch steps raise the supply by at most the issuance bound. -/
theorem supply_le_of_head
    -- A configuration and the signature checks.
    {config : Config} {checks : SignatureChecks}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The increment is positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The base reward of one increment fits.
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The total active balance of the state before the epoch succeeds with `total`.
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    -- The balance that set each flag in the previous epoch.
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    -- For each flag, the unslashed participating indices and their total balance succeed.
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex))
    -- No flag of the previous epoch was set by more balance than is active.
    (kept : ∀ flagIndex, participatingBalance flagIndex ≤ total)
    -- Justification and finalization, the update of the scores and the rewards reach `after`.
    (trace : EpochTrace (action config checks) [.justification, .inactivity, .rewards]
      state after) :
    -- The balances plus the pending deposits rise by at most the issuance bound at that total.
    balanceSum after + pendingDepositSum after ≤
      balanceSum state + pendingDepositSum state + preset.epochIssuance total.toNat :=
  measure_le_of_head deltasRaise_supply readsSupply_supply altair within increment perIncrement
    active weighed kept trace

/-- A new validator raises the sum of the effective balances by at most the amount it starts with.

It takes the amount rounded down to an increment, capped by its largest one. -/
theorem effectiveBalanceSum_addValidatorToRegistry_le {pubkey : Cryptography.Bls.BLSPubkey}
    {credentials : Bytes32} {amount : Gwei}
    {extras : DepositExtras}
    (added : addValidatorToRegistry state pubkey credentials amount extras = .ok after) :
    effectiveBalanceSum after ≤ effectiveBalanceSum state + amount.toNat := by
  unfold effectiveBalanceSum
  rw [addValidatorToRegistry_validators_eq_push added, Array.toList_push, List.map_append,
    List.sum_append_nat]
  refine Nat.add_le_add_left ?_ _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  exact UInt64.le_iff_toNat_le.mp (getValidatorFromDeposit_effectiveBalance_le _ _ _)

/-- A deposit raises the sum of the effective balances by at most its amount. -/
theorem effectiveBalanceSum_applyPendingDeposit_le {config : Config}
    {checks : SignatureChecks} {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    effectiveBalanceSum after ≤ effectiveBalanceSum state + deposit.amount.toNat := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact Nat.le_add_right _ _
  · unfold effectiveBalanceSum
    rw [increaseBalance_validators raised]
    exact Nat.le_add_right _ _
  · exact effectiveBalanceSum_addValidatorToRegistry_le added

/-- From Electra, the pending deposits do not raise the effective balances plus the pending amounts.

A deposit to a known validator raises only its balance.

A new validator takes an effective balance at most the amount of its deposit.

A postponed deposit stays in the queue, and a dropped one leaves it. -/
theorem processPendingDeposits_effectiveSupply_le {config : Config} {checks : SignatureChecks}
    {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after) :
    effectiveBalanceSum after + pendingDepositSum after ≤
      effectiveBalanceSum state + pendingDepositSum state := by
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied computed
  -- Deposits applied in order raise the effective balances by at most their amounts.
  have raised := foldlM_ok_le_add_sum effectiveBalanceSum (·.amount.toNat)
    (fun _ _ _ step => effectiveBalanceSum_applyPendingDeposit_le step) run.applies
  have amounts := (run.perm.map (·.amount.toNat)).sum_nat
  change effectiveBalanceSum run.next + pendingDepositSum { run.next with
    pendingDeposits := fun _ => run.pending, depositBalanceToConsume := fun _ => run.carried } ≤ _
  unfold pendingDepositSum
  simp only [electra, ↓reduceDIte]
  rw [run.split, run.pushed]
  simp only [pendingAmount, List.map_append, List.sum_append_nat] at amounts raised ⊢
  omega

/-- From Electra, the pending consolidations keep the sum of the effective balances.

They also keep the sum of the pending deposits.

They move balances, and only the next update of the effective balances reads them. -/
theorem processPendingConsolidations_effectiveSupply_eq {electra : .pectra ≤ fork}
    (computed : processPendingConsolidations state electra = .ok after) :
    effectiveBalanceSum after = effectiveBalanceSum state ∧
      pendingDepositSum after = pendingDepositSum state := by
  obtain ⟨validators, -, -, -, pending, -⟩ := processPendingConsolidations_fields computed
  exact ⟨by unfold effectiveBalanceSum; rw [validators],
    pendingDepositSum_eq_of_pendingDeposits pending⟩

/-- From Altair, the epoch transition raises the supply by at most the issuance bound. -/
theorem processEpoch_supply_le
    -- A configuration and the signature checks.
    {config : Config} {checks : SignatureChecks}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The increment is positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The base reward of one increment fits.
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The total active balance of the state before the epoch succeeds with `total`.
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    -- The balance that set each flag in the previous epoch.
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    -- For each flag, the unslashed participating indices and their total balance succeed.
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex))
    -- No flag of the previous epoch was set by more balance than is active.
    (kept : ∀ flagIndex, participatingBalance flagIndex ≤ total)
    -- The epoch transition takes `state` to `after`.
    (computed : processEpoch config checks state = .ok after) :
    -- The supply, the balances plus the pending deposits, rises by at most the issuance bound.
    balanceSum after + pendingDepositSum after ≤
      balanceSum state + pendingDepositSum state + preset.epochIssuance total.toNat := by
  obtain ⟨scored, middle, head, rewardedOk, tail⟩ := processEpoch_cut .rewards computed
  -- From Altair, only the rewards of the three flags raise the supply in the epoch transition.
  have raised := supply_le_of_head altair within increment perIncrement active weighed kept
    (head.snoc rewardedOk)
  -- The pending deposits move amounts from the queue to the balances, or drop them.
  --
  -- The other steps keep or lower the balances.
  have lowered := supply_le_of_tail altair tail
  omega

/-- From Altair, when no flag is set, no flag has more participating balance than is active. -/
theorem participatingBalance_le_of_unset
    -- The fork is Altair or later, and a flag index.
    (altair : .altair ≤ fork) {flagIndex : UInt64}
    -- No flag of the previous epoch is set.
    (previousUnset : ∀ flags ∈ (state.previousEpochParticipation altair).data, flags = 0)
    -- No flag of the current epoch is set, as in the first epoch the previous one is the current.
    (currentUnset : ∀ flags ∈ (state.currentEpochParticipation altair).data, flags = 0)
    -- The participating indices, their balance and the total active balance.
    {indices : List ValidatorIndex} {participatingBalance total : Gwei}
    -- The unslashed participating indices of the flag in the previous epoch are `indices`.
    (listed : getUnslashedParticipatingIndices state altair flagIndex (getPreviousEpoch state) =
      .ok indices)
    -- Their total balance is `participatingBalance`.
    (weighed : getTotalBalance state indices = .ok participatingBalance)
    -- The total active balance is `total`.
    (active : getTotalActiveBalance state = .ok total) :
    -- The participating balance is at most the total active balance.
    participatingBalance ≤ total := by
  -- Without a flag set, no validator participates.
  have empty : indices = [] := by
    have bits : hasFlag 0 flagIndex = false := by
      have shifted : ∀ k : UInt8, (1 <<< k : UInt8) ≠ 0 := by
        intro k h
        have := congrArg UInt8.toNat h
        rw [UInt8.toNat_shiftLeft] at this
        simp at this
        have h8 : k.toNat % 8 < 8 := Nat.mod_lt _ (by omega)
        generalize k.toNat % 8 = m at *
        rw [Nat.shiftLeft_eq, Nat.one_mul] at this
        have a := Nat.pow_lt_pow_right (by omega : 1 < 2) h8
        have b := Nat.two_pow_pos m
        omega
      have := shifted flagIndex.toUInt8
      simp only [hasFlag, flagBit]
      simp
      exact fun h => this h.symm
    -- Each listed validator has a flag set in a list of flags, and each entry is empty.
    refine List.eq_nil_iff_forall_not_mem.mpr fun index member => ?_
    obtain ⟨-, -, flags, read, set⟩ := mem_getUnslashedParticipatingIndices listed index member
    have zero : flags = 0 := by
      split at read
      · exact currentUnset _ (Array.mem_of_getElem? read)
      · exact previousUnset _ (Array.mem_of_getElem? read)
    rw [zero, bits] at set
    cases set
  subst empty
  -- So the total is the floor of one increment.
  obtain ⟨-, -, rfl⟩ := getTotalBalance_ok_iff.mp weighed
  have zero : sumMarked state.validators.data
      (markIndices state.validators.data.size []) = 0 := by
    rw [sumMarked_eq_sum]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    simp only [getElem?_markIndices]
    split_ifs <;> simp_all
  rw [zero]
  -- The active balance has the same floor.
  --
  -- So the hypothesis on the flags of the supply bound holds.
  have := le_getTotalBalance (getTotalActiveBalance_ok active)
  rw [UInt64.max_def]
  split
  · simp
  · exact this

end EthLib.Consensus
