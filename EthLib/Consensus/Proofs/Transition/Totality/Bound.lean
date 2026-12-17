module

public import EthLib.Base.Proofs.List
public import EthLib.Base.Proofs.Uint64
public import EthLib.Consensus.Config
public import EthLib.Consensus.Proofs.Accessors
public import EthLib.Consensus.Proofs.Transition.Operations
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.Order.Group.Nat

/-!
# Proofs: the bounds under which a run of slots succeeds

The steps of a run of slots divide by constants of the preset and of the configuration.

This file names, among others:

- The presets and the configurations whose divisors are all positive, as mainnet and minimal are.
- The presets whose buffer of block roots reaches the epoch before.
- The sum of the effective balances, and the sum of the slashed balances of the recent epochs.
- The sum of the larger of each balance and its effective balance.
- The sum of the amounts of the pending deposits.
- The shape of a state: lists that match the registry, capped effective balances, consolidations.
- A count: the validators plus the pending deposits, which bounds the registry.
- The bounds on the amounts of a state that a run of slots needs.

It also shows that a checked sum of a list and the total active balance succeed under such bounds.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

/-- Each constant of a preset that a run of slots divides by is positive.

The specification raises an error on a division by zero and on a remainder by zero.

In Lean a division of 64-bit integers by zero returns zero, and a remainder returns the dividend.

So with a zero divisor a step can succeed in Lean where the specification fails.

The lengths of the circular buffers are not listed here.

A read or a write fails on a zero length, so the proofs take them as separate hypotheses. -/
structure Preset.DivisorsPositive (preset : Preset) : Prop where
  -- The run computes epochs from slots.
  slotsPerEpoch : preset.SLOTS_PER_EPOCH ≠ 0
  -- It also counts balances in increments, as the slashings do at every fork.
  --
  -- The update of a balance outside its band fails on a zero increment, as the specification does.
  --
  -- So the totality of the whole update over matched states needs the increment positive.
  --
  -- A matched state has one balance for each validator.
  --
  -- With a zero increment, the whole update can still succeed, when no balance leaves its band.
  increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0
  -- The update of an effective balance fails on a zero quotient, as the specification does.
  --
  -- So the totality of the whole update over matched states needs the quotient positive.
  --
  -- The whole update of an empty registry still succeeds with a zero quotient.
  hysteresis : preset.HYSTERESIS_QUOTIENT ≠ 0
  -- The reset of the deposit votes fails on a period of no epoch, as the specification does.
  --
  -- So a proof that the reset succeeds needs the period positive.
  votingPeriod : preset.EPOCHS_PER_ETH1_VOTING_PERIOD ≠ 0
  -- The update of the history fails on a span of no epoch, as the specification does.
  --
  -- So a proof that the update succeeds needs the span positive.
  historicalPeriod : preset.SLOTS_PER_HISTORICAL_ROOT / preset.SLOTS_PER_EPOCH ≠ 0
  -- The run also starts the periods of sync committees.
  syncPeriod : preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD ≠ 0
  -- The count of committees is the active validators of a slot over the target committee size.
  committeeSize : preset.TARGET_COMMITTEE_SIZE ≠ 0
  -- The base rewards divide by the quotient of the proposer reward.
  proposerReward : preset.PROPOSER_REWARD_QUOTIENT ≠ 0
  -- The inactivity penalty divides by the quotient of its fork.
  --
  -- From Altair that division is checked, so the specification and Lean agree there.
  --
  -- A checked division fails on zero in both, but a proof that a step succeeds needs it positive.
  --
  -- So a proof that the penalty succeeds still needs the quotient positive.
  inactivityPenalty : preset.INACTIVITY_PENALTY_QUOTIENT ≠ 0
  inactivityPenaltyAltair : preset.INACTIVITY_PENALTY_QUOTIENT_ALTAIR ≠ 0
  inactivityPenaltyBellatrix : preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX ≠ 0

/-- Each divisor of the mainnet preset is positive. -/
theorem Preset.divisorsPositive_mainnet : Preset.mainnet.DivisorsPositive := by
  constructor <;> decide

/-- Each divisor of the minimal preset is positive. -/
theorem Preset.divisorsPositive_minimal : Preset.minimal.DivisorsPositive := by
  constructor <;> decide

/-- An epoch has two slots at least, and the buffer of block roots reaches the epoch before.

The epoch steps run at the last slot of an epoch.

They read the roots of the first slots of that epoch and of the one before. -/
structure Preset.RootsReachPreviousEpoch (preset : Preset) : Prop where
  -- With one slot an epoch, the first slot of the current epoch is the slot of the state.
  --
  -- The specification then refuses to read its root, which a justification of that epoch needs.
  twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat
  -- The first slot of the previous epoch is two epochs less one slot back.
  --
  -- The buffer must reach that far.
  reach : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat + 1

/-- The buffer of block roots of the mainnet preset reaches the epoch before. -/
theorem Preset.rootsReachPreviousEpoch_mainnet : Preset.mainnet.RootsReachPreviousEpoch := by
  constructor <;> decide

/-- The buffer of block roots of the minimal preset reaches the epoch before. -/
theorem Preset.rootsReachPreviousEpoch_minimal : Preset.minimal.RootsReachPreviousEpoch := by
  constructor <;> decide

/-- Each constant of a configuration that a run of slots divides by is positive.

The limits of churn divide the active validators or the active balance by a quotient.

From Gloas the churn of exits and the churn of consolidations each have their own quotient.

The inactivity penalty divides by the score bias times a quotient, with a check. -/
structure Config.DivisorsPositive (config : Config) : Prop where
  churn : config.CHURN_LIMIT_QUOTIENT ≠ 0
  churnGloas : config.CHURN_LIMIT_QUOTIENT_GLOAS ≠ 0
  consolidationChurn : config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT ≠ 0
  scoreBias : config.INACTIVITY_SCORE_BIAS ≠ 0

/-- Each divisor of the mainnet configuration is positive. -/
theorem Config.divisorsPositive_mainnet : Config.mainnet.DivisorsPositive := by
  constructor <;> decide

/-- Each divisor of the minimal configuration is positive. -/
theorem Config.divisorsPositive_minimal : Config.minimal.DivisorsPositive := by
  constructor <;> decide

/-- The churn quotient of exits and deposits is positive.

From Gloas it is the quotient of exits, and before it the quotient of the whole churn. -/
theorem Config.DivisorsPositive.exitQuotient {config : Config} {fork : Base.Fork}
    (positive : config.DivisorsPositive) :
    (if .glamsterdam ≤ fork then config.CHURN_LIMIT_QUOTIENT_GLOAS
      else config.CHURN_LIMIT_QUOTIENT) ≠ 0 := by
  split
  · exact positive.churnGloas
  · exact positive.churn

/-- The effective-balance caps of a preset are in order. -/
structure CapOrder (preset : Preset) : Prop where
  /-- The cap before Electra is at most the least balance to activate. -/
  activation : preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE
  /-- The least balance to activate is at most the cap of a compounding validator. -/
  compounding : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA

/-- The mainnet preset orders its effective-balance caps. -/
theorem CapOrder.mainnet : CapOrder Preset.mainnet := ⟨by decide, by decide⟩

/-- The minimal preset orders its effective-balance caps. -/
theorem CapOrder.minimal : CapOrder Preset.minimal := ⟨by decide, by decide⟩

/-- A fold of checked sums succeeds when the start and the list sum below 2^64.

It returns the sum on natural numbers. -/
theorem foldlM_addChecked_exists_ok (list : List UInt64) (start : UInt64)
    (fits : start.toNat + (list.map (·.toNat)).sum < 2 ^ 64) :
    ∃ sum, list.foldlM addChecked start = .ok sum ∧
      sum.toNat = start.toNat + (list.map (·.toNat)).sum := by
  induction list generalizing start with
  | nil => exact ⟨start, rfl, by simp⟩
  | cons head tail ih =>
    simp only [List.map_cons, List.sum_cons] at fits ⊢
    have step := addChecked_of_lt (a := start) (b := head) (by omega)
    obtain ⟨sum, computed, value⟩ := ih (start + head) (by rw [toNat_add_of_lt (by omega)]; omega)
    exact ⟨sum, by rw [List.foldlM_cons, step]; exact computed,
      by rw [value, toNat_add_of_lt (by omega)]; omega⟩


variable {preset : Preset} {fork : Base.Fork}

/-- The sum of the effective balances of the registry, on natural numbers. -/
def effectiveBalanceSum (state : BeaconState preset fork) : Nat :=
  (state.validators.data.toList.map (·.effectiveBalance.toNat)).sum

/-- The sum of the slashed balances of the recent epochs, on natural numbers. -/
def slashedBalanceSum (state : BeaconState preset fork) : Nat :=
  (state.slashings.elements.toList.map (·.toNat)).sum

/-- The sum of the effective balances reads the registry at each position below its size. -/
theorem effectiveBalanceSum_eq_sum_range (state : BeaconState preset fork) :
    effectiveBalanceSum state = ((List.range state.validators.data.size).map fun j =>
      ((state.validators.data[j]?).map (·.effectiveBalance.toNat)).getD 0).sum := by
  unfold effectiveBalanceSum
  congr 1
  apply List.ext_getElem
  · simp
  · intro i first second
    simp [Array.getElem?_eq_getElem (by simpa using first)]

/-- The marked sum of the effective balances is at most the sum of all of them. -/
private theorem sumMarked_le_effectiveBalanceSum {state : BeaconState preset fork}
    (marks : Array Bool) :
    sumMarked state.validators.data marks ≤ effectiveBalanceSum state := by
  rw [sumMarked_eq_sum, effectiveBalanceSum_eq_sum_range]
  refine sum_map_le_sum_map fun j _ => ?_
  split <;> omega

/-- The total active balance succeeds when the sum of the effective balances is below 2^64.

The registry must stay within its limit.

The total is then one increment, or at least one increment and at most that sum. -/
theorem getTotalActiveBalance_exists_ok {state : BeaconState preset fork}
    (within : state.RegistryWithinLimit) (summed : effectiveBalanceSum state < 2 ^ 64) :
    ∃ total, getTotalActiveBalance state = .ok total ∧
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ total ∧
      (total = preset.EFFECTIVE_BALANCE_INCREMENT ∨ total.toNat ≤ effectiveBalanceSum state) := by
  have inside : ∀ i ∈ getActiveValidatorIndices state (getCurrentEpoch state),
      i.toNat < state.validators.data.size := by
    exact fun i member => lt_size_of_mem_getActiveValidatorIndices member
  have lt := Nat.lt_of_le_of_lt (sumMarked_le_effectiveBalanceSum (state := state)
    (markIndices state.validators.data.size
      (getActiveValidatorIndices state (getCurrentEpoch state)))) summed
  have ok : getTotalActiveBalance state = .ok (max preset.EFFECTIVE_BALANCE_INCREMENT
      (sumMarked state.validators.data (markIndices state.validators.data.size
        (getActiveValidatorIndices state (getCurrentEpoch state)))).toUInt64) := by
    rw [getTotalActiveBalance, getActiveValidatorIndicesChecked_of_within within]
    exact getTotalBalance_ok_iff.mpr ⟨inside, lt, rfl⟩
  refine ⟨_, ok, le_getTotalBalance (getTotalActiveBalance_ok ok), ?_⟩
  rw [UInt64.max_def]
  split
  · right
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt lt]
    exact sumMarked_le_effectiveBalanceSum _
  · exact .inl rfl

/-- A total active balance is at least one increment.

It is at most the larger of one increment and the sum of the effective balances. -/
theorem getTotalActiveBalance_bounds {state : BeaconState preset fork} {total : Gwei}
    (computed : getTotalActiveBalance state = .ok total) :
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ total.toNat ∧
      total.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) := by
  have ok := getTotalActiveBalance_ok computed
  refine ⟨UInt64.le_iff_toNat_le.mp (le_getTotalBalance ok), ?_⟩
  obtain ⟨-, fits, rfl⟩ := getTotalBalance_ok_iff.mp ok
  have marked := sumMarked_le_effectiveBalanceSum (state := state)
    (markIndices state.validators.data.size
      (getActiveValidatorIndices state (getCurrentEpoch state)))
  rw [UInt64.max_def]
  split
  · rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits]
    omega
  · omega

/-- The total balance of indices of the registry succeeds when the effective balances fit.

Their sum must be below 2^64.

The total is then at most one increment or that sum, whichever is larger. -/
theorem getTotalBalance_exists_ok {state : BeaconState preset fork}
    {indices : List ValidatorIndex}
    (inside : ∀ index ∈ indices, index.toNat < state.validators.data.size)
    (summed : effectiveBalanceSum state < 2 ^ 64) :
    ∃ total, getTotalBalance state indices = .ok total ∧
      total.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) := by
  have bounded := sumMarked_le_effectiveBalanceSum (state := state)
    (markIndices state.validators.data.size indices)
  have lt := Nat.lt_of_le_of_lt bounded summed
  refine ⟨_, getTotalBalance_ok_iff.mpr ⟨inside, lt, rfl⟩, ?_⟩
  rw [UInt64.max_def]
  split
  · rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt lt]
    omega
  · omega

/-- From Altair, the lists of participation flags have one entry for each validator. -/
def ParticipationMatches (state : BeaconState preset fork) : Prop :=
  ∀ altair : .altair ≤ fork,
    (state.previousEpochParticipation altair).data.size = state.validators.data.size ∧
      (state.currentEpochParticipation altair).data.size = state.validators.data.size

/-- From Altair, the list of inactivity scores has one entry for each validator. -/
def InactivityScoresMatch (state : BeaconState preset fork) : Prop :=
  ∀ altair : .altair ≤ fork, (state.inactivityScores altair).data.size = state.validators.data.size

/-- Each effective balance is at most the largest one of its validator, at the fork of the state. -/
def EffectiveBalancesCapped (state : BeaconState preset fork) : Prop :=
  ∀ validator ∈ state.validators.data,
    validator.effectiveBalance ≤ maxEffectiveBalanceAtFork preset fork validator

/-- From Electra, each queued consolidation names two validators of the registry. -/
def ConsolidationsInside (state : BeaconState preset fork) : Prop :=
  ∀ electra : .pectra ≤ fork, ∀ consolidation ∈ (state.pendingConsolidations electra).data,
    consolidation.sourceIndex.toNat < state.validators.data.size ∧
      consolidation.targetIndex.toNat < state.validators.data.size

/-- The sum over the registry of the larger of each balance and its effective balance.

The registry and the balances are read in step, so an entry past the shorter list does not count. -/
def stakeSum (state : BeaconState preset fork) : Nat :=
  (state.validators.data.toList.zipWith (fun validator balance =>
    max validator.effectiveBalance.toNat balance.toNat) state.balances.data.toList).sum

/-- From Electra: the sum of the amounts of the pending deposits, and zero before. -/
def pendingDepositSum (state : BeaconState preset fork) : Nat :=
  if electra : .pectra ≤ fork then pendingAmount (state.pendingDeposits electra).data.toList
  else 0

/-- From Electra, the sum of the pending deposits reads the queue. -/
theorem pendingDepositSum_of_electra {fork : Base.Fork} {state : BeaconState preset fork}
    (electra : .pectra ≤ fork) :
    pendingDepositSum state = pendingAmount (state.pendingDeposits electra).data.toList := by
  simp [pendingDepositSum, electra]

/-- Before Electra there is no pending deposit. -/
theorem pendingDepositSum_of_lt {fork : Base.Fork} {state : BeaconState preset fork}
    (early : fork < .pectra) : pendingDepositSum state = 0 := by
  have notElectra : ¬ Base.Fork.pectra ≤ fork := Nat.not_le_of_lt early
  simp only [pendingDepositSum, notElectra, ↓reduceDIte]

/-- Two lists of slashed balances that are the same have the same sum. -/
theorem slashedBalanceSum_eq_of_slashings {fork post : Base.Fork} {state : BeaconState preset fork}
    {other : BeaconState preset post} (same : other.slashings = state.slashings) :
    slashedBalanceSum other = slashedBalanceSum state := by
  unfold slashedBalanceSum
  rw [same]

/-- The number of validators plus, from Electra, the number of pending deposits.

Each pending deposit can add at most one validator, when it is applied and leaves the queue.

So this count bounds the registry after every pending deposit is applied. -/
def registryLoad (state : BeaconState preset fork) : Nat :=
  state.validators.data.size +
    if electra : .pectra ≤ fork then (state.pendingDeposits electra).data.size else 0

/-- The bounds on the amounts of a state that a run of slots needs.

They hold a budget of Gwei, and a bound on the inactivity scores.

They are not enough alone.

A run also needs these facts:

- The budget is below a ceiling.
- The epochs of the run are within a horizon.
- The indices of the run are in range.
- The inactivity scores and the participation lists match the registry.

They leave out the balances of the builders and the churn of the consolidations.

A run of slots does no checked sum on them. -/
structure WithinBudget (budget scoreBound : Nat) (state : BeaconState preset fork) : Prop where
  -- The registry stays within its limit, and has one balance for each validator.
  within : state.RegistryWithinLimit
  matched : BalancesMatch state
  -- Each effective balance is at most the largest one of its validator.
  capped : ∀ validator ∈ state.validators.data,
    validator.effectiveBalance ≤ maxEffectiveBalanceAtFork preset fork validator
  -- The budget covers the pending deposits.
  --
  -- It also covers the larger of each balance and its effective balance.
  --
  -- The budget is an assumption about the ether at stake, not a fact that a state keeps forever.
  funded : stakeSum state + pendingDepositSum state ≤ budget
  -- The slashed balances of the recent epochs fit in the same budget, on their own.
  --
  -- A run of slots adds no pending deposit and no slashed balance, which only blocks bring.
  slashed : slashedBalanceSum state ≤ budget
  -- From Altair each inactivity score is at most a bound.
  scored : ∀ altair : .altair ≤ fork, ∀ score ∈ (state.inactivityScores altair).data,
    score.toNat ≤ scoreBound
  -- From Electra the balances left to consume for deposits and for exits fit in the budget too.
  carried : ∀ electra : .pectra ≤ fork,
    (state.depositBalanceToConsume electra).toNat ≤ budget ∧
      (state.exitBalanceToConsume electra).toNat ≤ budget

namespace WithinBudget

/-- A sum over a list is at most a sum read in step with a second list at least as long.

Each term of the first sum must be at most the term read in step with it. -/
private theorem sum_map_le_sum_zipWith {α β : Type} (f : α → Nat) (g : α → β → Nat)
    (bounded : ∀ a b, f a ≤ g a b) :
    ∀ (first : List α) (second : List β), first.length ≤ second.length →
      (first.map f).sum ≤ (first.zipWith g second).sum
  | [], _, _ => by simp
  | _ :: _, [], long => by simp at long
  | a :: first, b :: second, long => by
    simp only [List.map_cons, List.sum_cons, List.zipWith_cons_cons]
    have := sum_map_le_sum_zipWith f g bounded first second (by simpa using long)
    have := bounded a b
    omega

/-- The term of the stake sum at an index of the registry is at most the stake sum. -/
private theorem le_stakeSum {state : BeaconState preset fork} (matched : BalancesMatch state)
    (i : Nat) (inside : i < state.validators.data.size) :
    max (state.validators.data[i]).effectiveBalance.toNat
      (state.balances.data[i]'(by unfold BalancesMatch at matched; omega)).toNat ≤
      stakeSum state := by
  unfold stakeSum
  apply List.le_sum_of_mem
  rw [List.mem_iff_getElem]
  refine ⟨i, by unfold BalancesMatch at matched; simp; omega, ?_⟩
  simp

variable {budget scoreBound : Nat} {state : BeaconState preset fork}

/-- Under the bounds, each balance is at most the budget. -/
theorem balance_le (holds : WithinBudget budget scoreBound state) :
    ∀ balance ∈ state.balances.data, balance.toNat ≤ budget := by
  intro balance member
  obtain ⟨i, inside, rfl⟩ := Array.mem_iff_getElem.mp member
  have matched := holds.matched
  unfold BalancesMatch at matched
  have := le_stakeSum holds.matched i (by omega)
  have := holds.funded
  omega

/-- Under the bounds, each effective balance is at most the budget. -/
theorem effectiveBalance_le (holds : WithinBudget budget scoreBound state) :
    ∀ validator ∈ state.validators.data, validator.effectiveBalance.toNat ≤ budget := by
  intro validator member
  obtain ⟨i, inside, rfl⟩ := Array.mem_iff_getElem.mp member
  have := le_stakeSum holds.matched i inside
  have := holds.funded
  omega

/-- Under the bounds, the sum of the effective balances is at most the budget. -/
theorem effectiveBalanceSum_le (holds : WithinBudget budget scoreBound state) :
    effectiveBalanceSum state ≤ budget := by
  have matched := holds.matched
  unfold BalancesMatch at matched
  have := sum_map_le_sum_zipWith (fun validator : Validator => validator.effectiveBalance.toNat)
    (fun validator (balance : UInt64) => max validator.effectiveBalance.toNat balance.toNat)
    (fun _ _ => Nat.le_max_left _ _) state.validators.data.toList state.balances.data.toList
    (by simp [matched])
  exact Nat.le_trans this (Nat.le_trans (Nat.le_add_right _ _) holds.funded)

end WithinBudget

end EthLib.Consensus
