module

public import EthLib.Consensus.Proofs.DirectSafety.CountPath
public import EthLib.Consensus.Proofs.DirectSafety.DepartureQueue
public import EthLib.Consensus.Proofs.DirectSafety.ConsolidationPool
public import EthLib.Consensus.Proofs.DirectSafety.IntervalFunding
public import EthLib.Consensus.Proofs.DirectSafety.SourceWindows
public import EthLib.Consensus.Proofs.Transition.Totality.Bound
import EthLib.Consensus.Proofs.DirectSafety.FundingBlock
import EthLib.Consensus.Proofs.DirectSafety.FundingSlot
import EthLib.Consensus.Proofs.DirectSafety.Provenance
import EthLib.Consensus.Proofs.DirectSafety.Cohorts
public import EthLib.Consensus.Proofs.Transition.SlashedPersistence
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.BalanceCappedBlock
import EthLib.Consensus.Proofs.Transition.InactivityLeakVoter
import EthLib.Consensus.Proofs.Transition.Totality.EpochBounds
import EthLib.Consensus.Proofs.Transition.Totality.RegistryLoadBlock
import EthLib.Consensus.Proofs.Transition.ValidatorCaps
import EthLib.Consensus.Proofs.Transition.SlashedExit
import EthLib.Consensus.Proofs.Transition.WithdrawalAmounts
import Batteries.Data.UInt

/-!
# Departure charges over a funded window

The departure charges of a run are bounded by a window of queue capacity.

Here the cap on the consolidation churn of each step is derived from the funded stake of the window.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Classical

noncomputable section

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A step from a reachable state raises the funding by at most its churn and its credits. -/
theorem funding_step_of_run {g a b : ForkedBeaconState preset}
    -- A run reaches `a` from `g`.
    (reachable : Run config checks g a)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- One step goes from `a` to `b`.
    (step : Step config checks a b)
    -- Whether the deposit cap includes the Gloas activation churn cap.
    (gloas : Bool)
    -- The flag is set when `b` is at Gloas or later.
    (flag : gloas = false → b.fork < .glamsterdam)
    (within : PqUncrossed a.fork b.fork) (delays : .pq ≤ a.fork → config.WithdrawalDelaysOrdered)
    -- The withdrawal delay is at least two epochs.
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The replay of the step gives the balance events `added`.
    (added : List (BalanceEvent preset)) (addedOk : step.balanceEvents = .ok added) :
    -- The funded stake plus the deposit carry at `b` is at most that sum at `a` plus two terms.
    fundedStake b + fundingCarry b ≤ fundedStake a + fundingCarry a +
      -- The first added term is the deposit cap for each epoch the step enters.
      ((getCurrentEpoch b.state).toNat - (getCurrentEpoch a.state).toNat) *
        Apriori.depositCapFor config gloas +
      -- The second added term is the funding credits of the events.
      (added.map fundingCredit).sum := by
  have holds := (run_justified_separated reachable genesis).1
  cases step with
  | slot ok =>
    exact funding_slot gloas flag within holds.registryIndexable delay holds.balancesMatch
      holds.exitsOrdered
      (fun witness => reachable.pendingConsolidation_invariant genesis witness (by omega) delays)
      ok added addedOk
  | @block fork start _ engine signed due ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    have processed := blockRun.processedOk
    have slot := (frame_processBlock processed).slot
    have bound : fundedStake ⟨_, blockRun.processed⟩ + fundingCarry ⟨_, blockRun.processed⟩ ≤
        fundedStake ⟨fork, start⟩ + fundingCarry ⟨fork, start⟩ +
          (added.map fundingCredit).sum := by
      by_cases before : fork < .glamsterdam
      · exact funding_block before holds.balancesMatch engine signed.message
          processed added (Step.balanceEvents_block before addedOk)
      · exact funding_block_gloas (Nat.le_of_not_lt before) holds.balancesMatch engine
          signed.message processed added
          (Step.balanceEvents_block_gloas (Nat.le_of_not_lt before) addedOk)
    simpa only [getCurrentEpoch, slot, Nat.sub_self, Nat.zero_mul, Nat.add_zero] using bound

/-- With a withdrawal delay of at least two epochs, active stake fits the funded window. -/
private theorem active_stake_le_window {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a later run goes from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- Whether the deposit cap includes the Gloas activation churn cap.
    (gloas : Bool)
    -- The flag is set when `y` is at Gloas or later.
    (flag : gloas = false → y.fork < .glamsterdam) (beforePq : y.fork < .pq)
    -- The withdrawal delay is at least two epochs.
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch bound `high`; the current epoch of `y` is at most `high + 1`.
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The `events` are the balance events of the later run's steps that start by epoch `high + 1`.
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events) :
    -- The active stake of `y` is at most the funded window of `x` through epoch `high + 1`.
    Models.stake (effectiveWeight y.state) (activeKeys y.state) ≤
      -- It is the funded stake, the deposits left, a deposit cap per epoch and the credits.
      activeStakeWindowWith (config := config) gloas x high events := by
  have ⟨_, _, _, _, initialized⟩ := genesis
  apply funding_window_of_stepsWith tail gloas flag delay
    (run_justified_separated (shared.append tail) genesis).1.registryIndexable
    ((validatorKeys_prefix_and_distinct_of_genesis_chainSteps initialized
      (shared.append tail).chainSteps beforePq).2) high endEpoch events replayed
  intro a b pre step before reach added addedOk
  have early : b.fork < .pq := Nat.lt_of_le_of_lt reach beforePq
  exact funding_step_of_run (shared.append pre) genesis step gloas before (.of_lt_pq early)
    (fun late => absurd (Nat.le_trans late step.chainStep.fork_le) (Nat.not_le_of_lt early))
    delay added addedOk

private theorem registry_slot_bound {s t : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks s = .ok t) :
    t.state.slot.toNat = s.state.slot.toNat + 1 ∧
      t.state.validators.data.size ≤ s.state.validators.data.size +
        ((getCurrentEpoch t.state).toNat - (getCurrentEpoch s.state).toNat) *
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat := by
  simp only [advanceSlotAcross, bind_ok_iff] at ok
  obtain ⟨advanced, slot, upgrades⟩ := ok
  have size := processUpgrades_validators_size upgrades
  have slotEq := processUpgrades_slot upgrades
  have nextSlot := advanceSlot_slot slot
  have growth := advanceSlot_validators_size_le slot
  have epochEq : getCurrentEpoch t.state = getCurrentEpoch advanced := by
    simp only [getCurrentEpoch, slotEq]
  refine ⟨by rw [slotEq]; exact nextSlot, ?_⟩
  rw [size, epochEq]
  exact growth

/-- A block makes its own header the latest one, at the slot of the state. -/
private theorem registry_block_header {fork : Fork} {s t : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine s block = .ok t) :
    t.latestBlockHeader.slot = s.slot ∧ s.latestBlockHeader.slot < s.slot := by
  obtain ⟨atSlot, newer, -⟩ := processBlock_parentRoot ok
  obtain ⟨_, _, header⟩ := latestBlockHeader_processBlock ok
  rw [header]
  exact ⟨atSlot, atSlot ▸ newer⟩

private def registry_block_allowance (s : ForkedBeaconState preset) : Nat :=
  if s.state.latestBlockHeader.slot < s.state.slot then preset.MAX_DEPOSITS.toNat else 0

private theorem registry_run_bound {x y : ForkedBeaconState preset}
    -- A run goes from `x` to `y`.
    (tail : Run config checks x y) :
    -- The slot of `y` is at least that of `x`.
    x.state.slot.toNat ≤ y.state.slot.toNat ∧
      -- The registry size of `y` plus one block's deposits, if its slot has no block, is bounded.
      y.state.validators.data.size + registry_block_allowance y ≤
        -- The bound is the registry size of `x` plus two terms.
        x.state.validators.data.size +
          -- The first term is the block deposit limit for each slot from `x` to `y`, both included.
          (y.state.slot.toNat + 1 - x.state.slot.toNat) * preset.MAX_DEPOSITS.toNat +
          -- The second term is the pending deposit limit for each epoch the run enters.
          ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) *
            preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat := by
  induction tail with
  | nil =>
    constructor
    · exact Nat.le_refl _
    · simp only [Nat.add_sub_cancel_left, Nat.sub_self, Nat.zero_mul, Nat.add_zero, one_mul]
      unfold registry_block_allowance
      split <;> omega
  | @snoc middle last pre step ih =>
    obtain ⟨slotsUntil, bound⟩ := ih
    have epochsBefore : (getCurrentEpoch x.state).toNat ≤
        (getCurrentEpoch middle.state).toNat := by
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
      exact Nat.div_le_div_right slotsUntil
    cases step with
    | slot ok =>
      obtain ⟨slot, growth⟩ := registry_slot_bound ok
      have epochsAfter : (getCurrentEpoch middle.state).toNat ≤
          (getCurrentEpoch last.state).toNat := by
        rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
        exact Nat.div_le_div_right (by omega)
      have epochAdd : (getCurrentEpoch last.state).toNat - (getCurrentEpoch x.state).toNat =
          ((getCurrentEpoch middle.state).toNat - (getCurrentEpoch x.state).toNat) +
          ((getCurrentEpoch last.state).toNat - (getCurrentEpoch middle.state).toNat) := by omega
      have slotAdd : last.state.slot.toNat + 1 - x.state.slot.toNat =
          (middle.state.slot.toNat + 1 - x.state.slot.toNat) + 1 := by omega
      -- Advancing a slot supplies at most one fresh block allowance, even across upgrades.
      have allowance : registry_block_allowance last ≤ preset.MAX_DEPOSITS.toNat := by
        unfold registry_block_allowance
        split <;> omega
      constructor
      · omega
      · rw [slotAdd, epochAdd, Nat.add_mul, Nat.add_mul, one_mul]
        omega
    | @block fork before after engine signed due ok =>
      -- The state after the block keeps its name, so the arithmetic below sees one term.
      obtain ⟨run, done⟩ := applySignedBlock_steps ok
      have processed : processBlock config checks engine before signed.message = .ok after :=
        done ▸ run.processedOk
      have slot := (frame_processBlock processed).slot
      have header := registry_block_header processed
      have growth := Nat.le_trans (processBlock_validators_size_le processed)
        (Nat.add_le_add_left (blockDepositCount_le signed.message.body) _)
      -- A successful block consumes the allowance and forbids another block at this slot.
      have used : ¬ after.latestBlockHeader.slot < after.slot := by
        rw [header.1, slot]
        exact UInt64.lt_irrefl _
      have oldAllowance : registry_block_allowance ⟨fork, before⟩ =
          preset.MAX_DEPOSITS.toNat := by simp only [registry_block_allowance, header.2, ↓reduceIte]
      have newAllowance : registry_block_allowance ⟨fork, after⟩ = 0 := by
        simp only [registry_block_allowance, used, ↓reduceIte]
      have epoch : getCurrentEpoch after = getCurrentEpoch before := by
        simp only [getCurrentEpoch, slot]
      simp only [oldAllowance] at bound
      simp only [newAllowance, Nat.add_zero, slot, epoch]
      exact ⟨slotsUntil, by omega⟩

/-- The registry window is independent of the endpoint, including a mid-epoch start. -/
private theorem registry_le_window {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (high : Nat)
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) :
    y.state.validators.data.size ≤ registryWindow x high := by
  obtain ⟨slots, bound⟩ := registry_run_bound tail
  have epochs : (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch y.state).toNat := by
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
    exact Nat.div_le_div_right slots
  have epochCount : (getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat ≤
      driftHorizon x high := by unfold driftHorizon; omega
  have lastSlot : y.state.slot.toNat < (high + 2) * preset.SLOTS_PER_EPOCH.toNat := by
    rw [getCurrentEpoch_toNat] at endEpoch
    apply (Nat.div_lt_iff_lt_mul positive).mp
    omega
  have firstSlot : (getCurrentEpoch x.state).toNat * preset.SLOTS_PER_EPOCH.toNat ≤
      x.state.slot.toNat := by
    rw [getCurrentEpoch_toNat]
    exact Nat.div_mul_le_self _ _
  -- Include the initial slot: the run can start before that slot's block has arrived.
  have slotCount : y.state.slot.toNat + 1 - x.state.slot.toNat ≤
      driftHorizon x high * preset.SLOTS_PER_EPOCH.toNat := by
    unfold driftHorizon
    rw [Nat.sub_mul]
    omega
  have deposits := Nat.mul_le_mul_right preset.MAX_DEPOSITS.toNat slotCount
  have pending := Nat.mul_le_mul_right preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat epochCount
  unfold registryWindow
  rw [Nat.mul_add, ← Nat.mul_assoc]
  omega

/-- Before Gloas, the consolidation churn is at most the rate of a bound on the active balance. -/
private theorem consolidation_rate_le {fork : Fork}
    {s : BeaconState preset fork} (early : fork < .glamsterdam)
    {total churn : Gwei} (read : getTotalActiveBalance s = .ok total)
    (computed : getConsolidationChurnLimit config s = .ok churn)
    {stake : Nat} (bounded : total.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat stake) :
    churn.toNat ≤ consolidationRate (preset := preset) (config := config) stake := by
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt early
  -- The churn is computed, so its quotient is not 0.
  have quotient : config.CHURN_LIMIT_QUOTIENT ≠ 0 := by
    simp only [getConsolidationChurnLimit, notGloas, ↓reduceIte, bind_ok_iff] at computed
    obtain ⟨_, wholeOk, -⟩ := computed
    exact (getBalanceChurnLimit_ok_iff.mp wholeOk).choose_spec.2.1
  simp only [getConsolidationChurnLimit, notGloas, ↓reduceIte,
    getActivationExitChurnLimit, getBalanceChurnLimit, read, liftArith, Uint64.divChecked,
    quotient, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at computed
  subst churn
  have rounded : ∀ amount : Gwei, (roundToIncrement preset amount).toNat ≤ amount.toNat := by
    intro amount
    have remainder : amount % preset.EFFECTIVE_BALANCE_INCREMENT ≤ amount :=
      Base.Uint64.mod_le _ _
    simp only [roundToIncrement, UInt64.toNat_sub_of_le _ _ remainder]
    exact Nat.sub_le _ _
  have subtract : min config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT
      (roundToIncrement preset (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
        (total / config.CHURN_LIMIT_QUOTIENT))) ≤
      roundToIncrement preset (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
        (total / config.CHURN_LIMIT_QUOTIENT)) := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_min]
    exact Nat.min_le_right _ _
  rw [UInt64.toNat_sub_of_le _ _ subtract, UInt64.toNat_min]
  have upper := rounded (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
    (total / config.CHURN_LIMIT_QUOTIENT))
  rw [UInt64.toNat_max, UInt64.toNat_div] at upper
  have rate := max_le_max_left config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
    (Nat.div_le_div_right bounded (c := config.CHURN_LIMIT_QUOTIENT.toNat))
  unfold consolidationRate
  omega

/-- The consolidation churn is at most the flagged rate of a bound on the active balance.

The flag must be set from Gloas on. -/
private theorem consolidation_rate_le_with {fork : Fork}
    {s : BeaconState preset fork} (gloas : Bool) (flag : gloas = false → fork < .glamsterdam)
    {total churn : Gwei} (read : getTotalActiveBalance s = .ok total)
    (computed : getConsolidationChurnLimit config s = .ok churn)
    {stake : Nat} (bounded : total.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat stake) :
    churn.toNat ≤ consolidationRateWith (preset := preset) (config := config) gloas stake := by
  by_cases late : .glamsterdam ≤ fork
  · -- From Gloas the flag is set, and the churn is the Gloas share of the total.
    cases gloas
    · exact absurd (flag rfl) (Nat.not_lt_of_le late)
    rw [Apriori.consolidationChurnLimit_eq_gloasConsolidationChurn late read computed]
    exact (Apriori.gloasConsolidationChurn_mono bounded).trans (le_max_right _ _)
  · -- Before Gloas the churn is at most the rate of Electra.
    have electra := consolidation_rate_le (Nat.lt_of_not_ge late) read computed bounded
    cases gloas
    · exact electra
    · exact electra.trans (le_max_left _ _)

/-- Every state inside a run has active stake within the funded window of the whole run. -/
private theorem active_stake_le_window_of_prefix {g x a y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a later run goes from `x` to `a`.
    (shared : Run config checks g x) (pre : Run config checks x a)
    -- A third run goes from `a` to `y`.
    (rest : Run config checks a y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Whether the windows use the Gloas churns.
    (gloas : Bool)
    -- The flag is set when `y` is at Gloas or later.
    (flag : gloas = false → y.fork < .glamsterdam) (beforePq : y.fork < .pq)
    -- An epoch bound `high`; the current epoch of `y` is at most `high + 1`.
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- An epoch holds at least one slot.
    (slots : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (events : List (BalanceEvent preset))
    -- The `events` are the balance events of both runs' steps that start by epoch `high + 1`.
    (replayed : (pre.append rest).balanceEvents high = .ok events) :
    -- The active stake of `a` is at most the funded window of `x` through epoch `high + 1`.
    Models.stake (effectiveWeight a.state) (activeKeys a.state) ≤
      -- Below a two-epoch withdrawal delay, it is the registry window times the largest balance.
      activeStakeWindowWith (config := config) gloas x high events := by
  have ⟨_, _, _, _, initialized⟩ := genesis
  have flagA : gloas = false → a.fork < .glamsterdam := fun off =>
    Nat.lt_of_le_of_lt (fork_le_of_chainSteps rest.chainSteps) (flag off)
  have beforePqA : a.fork < .pq :=
    Nat.lt_of_le_of_lt (fork_le_of_chainSteps rest.chainSteps) beforePq
  have epochA : (getCurrentEpoch a.state).toNat ≤ high + 1 := by
    have ordered := currentEpoch_le_of_chainSteps rest.chainSteps
    rw [UInt64.le_iff_toNat_le] at ordered
    omega
  by_cases funded : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat
  · obtain ⟨prior, priorOk, initial⟩ := pre.balanceEvents_prefix rest high events replayed
    have bound := active_stake_le_window shared pre genesis gloas flagA beforePqA funded high
      epochA prior priorOk
    have credits : (prior.map fundingCredit).sum ≤ (events.map fundingCredit).sum := by
      obtain ⟨remaining, rfl⟩ := initial
      simp only [List.map_append, List.sum_append]
      omega
    simp only [activeStakeWindowWith, funded, ↓reduceIte] at bound ⊢
    omega
  -- With a shorter delay every registry entry counts with the largest effective balance.
  · have unique := (validatorKeys_prefix_and_distinct_of_genesis_chainSteps initialized
      (shared.append pre).chainSteps beforePqA).2
    have capped := (shared.append pre).effectiveBalance_capped genesis caps
    have prefixIndexable := ((shared.append pre).invariant genesis.invariant).registryIndexable
    have inside (i : ValidatorIndex)
        (member : i ∈ getActiveValidatorIndices a.state (getCurrentEpoch a.state)) :
        i.toNat < a.state.validators.data.size := by
      obtain ⟨v, found, _⟩ :=
        (mem_getActiveValidatorIndices_of_indexable prefixIndexable).mp member
      exact (Array.getElem?_eq_some_iff.mp found).1
    have cap (v : Validator) (member : v ∈ a.state.validators.data) :
        v.effectiveBalance.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat := by
      have bound := capped v member
      have activation := UInt64.le_iff_toNat_le.mp caps.activation
      have compounding := UInt64.le_iff_toNat_le.mp caps.compounding
      rw [UInt64.le_iff_toNat_le] at bound
      unfold maxEffectiveBalanceAtFork getMaxEffectiveBalance at bound
      split at bound
      · split at bound <;> omega
      · omega
    have weight : Models.stake (effectiveWeight a.state) (activeKeys a.state) ≤
        a.state.validators.data.size * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat := by
      rw [activeKeys, keys_weight _ _ unique inside]
      calc
        _ ≤ ∑ _i ∈ Finset.range a.state.validators.data.size,
            preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat := by
          apply Finset.sum_le_sum_of_injOn (fun i => i.toNat)
          · intro i _ j _ equal
            exact UInt64.toNat_inj.mp equal
          · intro i member
            obtain ⟨j, chosen, rfl⟩ := Finset.mem_image.mp member
            exact Finset.mem_range.mpr (inside j (List.mem_toFinset.mp chosen))
          · intro i member
            obtain ⟨v, found, _⟩ :=
              (mem_getActiveValidatorIndices_of_indexable prefixIndexable).mp
                (List.mem_toFinset.mp member)
            simpa only [found, Option.map_some, Option.getD_some] using
              cap v (Array.mem_of_getElem? found)
          · intro _ _ _
            exact Nat.zero_le _
        _ = _ := by simp
    have size := (registryGrows_of_chainSteps rest.chainSteps).trans
      (registry_le_window (pre.append rest) high endEpoch slots)
    exact weight.trans (by
      simpa only [activeStakeWindowWith, funded, ↓reduceIte] using
        Nat.mul_le_mul_right preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat size)

/-- The number of epochs to `high + 1`, both included, where the Electra exit churn is open at `x`.

They start at the latest of the epoch of `x`, the earliest exit epoch and the Electra fork epoch. -/
def exitHorizon (x : ForkedBeaconState preset) (high : Nat) : Nat :=
  high + 2 - max (getCurrentEpoch x.state).toNat
    (max (exitQueueStart x) config.ELECTRA_FORK_EPOCH.toNat)

/-- The number of epochs to `high + 1`, both included, where the consolidation churn is open at `x`.

They start at the latest of the epoch of `x`, the earliest consolidation epoch and the fork. -/
def consolidationHorizon (x : ForkedBeaconState preset) (high : Nat) : Nat :=
  high + 2 - max (getCurrentEpoch x.state).toNat
    (max (consolidationQueueStart x) config.ELECTRA_FORK_EPOCH.toNat)

/-- The activation and exit churn of the funded window, before Gloas.

It bounds the exit churn and the deposit churn where each step of a run starts.

At most `MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT`; on mainnet, less below `2^24` ether.

On mainnet that cap is 256 ether, and the churn divides the total by `2^16`.

The Electra and Phase 0 beacon chain specifications set them, §Configs, Validator cycle. -/
def activationExitRate (x : ForkedBeaconState preset) (high : Nat)
    (events : List (BalanceEvent preset)) : Nat :=
  Apriori.activationExitChurn preset config
    (max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      (activeStakeWindow (config := config) x high events))

/-- The exit churn that the departure window charges in each epoch where the exit queue is open.

From Electra at `x` it is the activation and exit churn of the funded window.

A window that starts before Electra charges `MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT`. -/
def exitRate (x : ForkedBeaconState preset) (high : Nat)
    (events : List (BalanceEvent preset)) : Nat :=
  if .pectra ≤ x.fork then activationExitRate (config := config) x high events
  else config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat

/-- Without Gloas, the exit churn envelope of the window is the activation and exit rate. -/
theorem exitChurnRateWith_false (x : ForkedBeaconState preset) (high : Nat)
    (events : List (BalanceEvent preset)) :
    exitChurnRateWith (config := config) false x high events =
      activationExitRate (config := config) x high events :=
  rfl

/-- Without Gloas, the activation churn envelope of the window is the activation and exit rate. -/
theorem activationRateWith_false (x : ForkedBeaconState preset) (high : Nat)
    (events : List (BalanceEvent preset)) :
    activationRateWith (config := config) false x high events =
      activationExitRate (config := config) x high events :=
  rfl

/-- Without Gloas, the exit rate of the window is that of Electra. -/
theorem exitRateWith_false (x : ForkedBeaconState preset) (high : Nat)
    (events : List (BalanceEvent preset)) :
    exitRateWith (config := config) false x high events =
      exitRate (config := config) x high events :=
  rfl

/-- A bound on the active validators of each state of the window, before Electra.

The count path starts from the validators active or scheduled at `x`, up to epoch `high + 1`.

The registry window bounds the whole registry; over a long window it is below the path. -/
def countWindow (x : ForkedBeaconState preset) (high : Nat) : Nat :=
  min (Apriori.activeCountPath config
      (Apriori.referenceCount x + Apriori.scheduledActivationCount x) (driftHorizon x high - 1))
    (registryWindow x high)

/-- The count churn of the window, before Electra: the churn of its bound on the active count. -/
def countChurn (x : ForkedBeaconState preset) (high : Nat) : Nat :=
  cohortCap config (countWindow (config := config) x high)

/-- Before Electra, each step of a run from `x` starts with at most the count window of validators.

The run ends by epoch `high + 1`. -/
private theorem activeCount_le_countWindow {g x y u w : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis (config := config) (checks := checks) g)
    (slots : 0 < preset.SLOTS_PER_EPOCH.toNat) (high : Nat)
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (step : Step config checks u w) (contained : tail.Contains step) (before : u.fork < .pectra) :
    activeCount u.state ≤ countWindow (config := config) x high := by
  obtain ⟨pre, post, _⟩ := tail.contains_split step contained
  let rest := (Run.nil.snoc step).append post
  have later := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)
  have start := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
  refine le_min ?_ ?_
  · -- The active validators follow the count path from `x`.
    exact (Apriori.Internal.activeCount_le_countPath shared genesis pre before).trans
      (Apriori.Internal.countPath_monotone _ _ (by unfold driftHorizon; omega))
  · -- The registry only grows, and its size at `y` is within the registry window.
    exact (activeCount_le_size u.state).trans ((registryGrows_of_chainSteps rest.chainSteps).trans
      (registry_le_window tail high endEpoch slots))

/-- A step of a run starts at a fork at most the fork where the run ends. -/
private theorem contains_fork_le {x y u w : ForkedBeaconState preset}
    {tail : Run config checks x y} {step : Step config checks u w}
    (contained : tail.Contains step) : u.fork ≤ y.fork := by
  obtain ⟨_, post, _⟩ := tail.contains_split step contained
  exact Nat.le_trans step.chainStep.fork_le (fork_le_of_chainSteps post.chainSteps)

/-- Where a step of a run starts, the total active balance is within the funded window. -/
private theorem total_le_window_of_contains {g x y u w : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a later run goes from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- An epoch holds at least one slot.
    (slots : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- Whether the windows use the Gloas churns.
    (gloas : Bool)
    -- The flag is set when `y` is at Gloas or later.
    (flag : gloas = false → y.fork < .glamsterdam) (beforePq : y.fork < .pq)
    -- An epoch bound `high`; the current epoch of `y` is at most `high + 1`.
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The `events` are the balance events of the later run's steps that start by epoch `high + 1`.
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events)
    -- A step goes from `u` to `w`.
    (step : Step config checks u w)
    -- The later run contains that step.
    (contained : tail.Contains step)
    -- The total active balance of `u` is `total`.
    {total : Gwei} (read : getTotalActiveBalance u.state = .ok total) :
    -- That total is at most the larger of one effective-balance increment and the funded window.
    total.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      (activeStakeWindowWith (config := config) gloas x high events) := by
  have ⟨_, _, _, _, initialized⟩ := genesis
  obtain ⟨pre, post, same⟩ := tail.contains_split step contained
  let rest := (Run.nil.snoc step).append post
  have joined : pre.append rest = tail := by
    rw [same, Run.append_assoc]
    rfl
  have unique := (validatorKeys_prefix_and_distinct_of_genesis_chainSteps initialized
    (shared.append pre).chainSteps
        (Nat.lt_of_le_of_lt (fork_le_of_chainSteps rest.chainSteps) beforePq)).2
  have bounded := active_stake_le_window_of_prefix shared pre rest genesis caps gloas flag
    beforePq high
    endEpoch slots events (joined ▸ replayed)
  obtain ⟨inside, _, totalEq⟩ :=
    getTotalBalance_ok_iff_stake.mp (getTotalActiveBalance_ok read)
  have active := keys_weight u.state _ unique inside
  rw [totalEq]
  apply max_le_max_left
  unfold activeKeys at bounded
  rw [active] at bounded
  simpa only [Models.stake, balanceAt] using bounded

/-- Where a step of a run starts, the exit churn is within the exit churn envelope of the window. -/
private theorem exit_rate_le_window {g x y u w : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a later run goes from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- An epoch holds at least one slot.
    (slots : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- Whether the windows use the Gloas churns.
    (gloas : Bool)
    -- The flag is set when `y` is at Gloas or later.
    (flag : gloas = false → y.fork < .glamsterdam) (beforePq : y.fork < .pq)
    -- An epoch bound `high`; the current epoch of `y` is at most `high + 1`.
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The `events` are the balance events of the later run's steps that start by epoch `high + 1`.
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events)
    -- A step goes from `u` to `w`.
    (step : Step config checks u w)
    -- The later run contains that step.
    (contained : tail.Contains step)
    -- The exit churn limit of `u` at its fork is `rate`.
    (rate : Gwei) (computed : exitChurnLimitAtFork config u.state = .ok rate) :
    -- That rate is at most the exit churn envelope of the funded window of `x` through `high + 1`.
    rate.toNat ≤ exitChurnRateWith (config := config) gloas x high events := by
  obtain ⟨total, read⟩ := exitChurnLimitAtFork_total_any_fork computed
  exact (Apriori.exitChurnLimitAtFork_le_exitChurnFor
      (fun off => Nat.lt_of_le_of_lt (contains_fork_le contained) (flag off)) read computed).trans
    (Apriori.exitChurnFor_mono gloas (total_le_window_of_contains shared tail genesis caps slots
      gloas flag beforePq high endEpoch events replayed step contained read))

/-- The exit churn envelope of the window is at most the exit rate of the window. -/
private theorem exitChurnRateWith_le_exitRateWith (gloas : Bool) (x : ForkedBeaconState preset)
    (high : Nat) (events : List (BalanceEvent preset)) :
    exitChurnRateWith (config := config) gloas x high events ≤
      exitRateWith (config := config) gloas x high events := by
  unfold exitRateWith
  split
  · exact Nat.le_refl _
  · exact Apriori.exitChurnFor_le_exitCapFor gloas _

/-- The departure window of a run, for a preset with a positive number of slots per epoch. -/
private theorem departure_charges_le_funded_window_of_slots {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a later run goes from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- An epoch holds at least one slot.
    (slots : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- Whether the windows use the Gloas churns.
    (gloas : Bool)
    -- The flag is set when `y` is at Gloas or later.
    (flag : gloas = false → y.fork < .glamsterdam) (beforePq : y.fork < .pq)
    -- If `x` is before Electra and `y` from Gloas, the churn constants are ordered for Gloas.
    (order : x.fork < .pectra → .glamsterdam ≤ y.fork → GloasChurnOrder config)
    -- An epoch bound `high`; the current epoch of `y` is at most `high + 1`.
    (high : Nat)
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The `events` are the balance events of the later run's steps that start by epoch `high + 1`.
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events) :
    -- The later run's departures with an exit epoch at most `high + 1` charge at most a sum.
    ((tail.departureCharges.filter fun c => c.epoch ≤ high + 1).map (·.amount)).sum ≤
      -- The first term is the balance left in the queues of `x` that open by epoch `high + 1`.
      queueCarry x high + driftHorizon x high *
        -- Before Electra at `x`, each epoch adds the count churn, at least 1, times the Phase0 cap.
        (if x.fork < .pectra then max 1 (countChurn (config := config) x high) *
          preset.MAX_EFFECTIVE_BALANCE.toNat else 0) +
      -- Each epoch where the exit queue is open adds the exit rate.
      exitHorizon (config := config) x high * exitRateWith (config := config) gloas x high events +
      -- Each epoch where the consolidation queue is open adds the consolidation rate of the window.
      consolidationHorizon (config := config) x high *
        consolidationRateWith (preset := preset) (config := config) gloas
          (activeStakeWindowWith (config := config) gloas x high events) := by
  -- Each step starts at a state of the run, whose active stake the funded window bounds.
  have rates {u w : ForkedBeaconState preset} (step : Step config checks u w)
      (contained : tail.Contains step) (rate : Gwei)
      (computed : getConsolidationChurnLimit config u.state = .ok rate) :
      rate.toNat ≤ consolidationRateWith (preset := preset) (config := config) gloas
        (activeStakeWindowWith (config := config) gloas x high events) := by
    obtain ⟨total, read⟩ := consolidationChurnLimit_total_any_fork computed
    exact consolidation_rate_le_with gloas
      (fun off => Nat.lt_of_le_of_lt (contains_fork_le contained) (flag off)) read computed
      (total_le_window_of_contains shared tail genesis caps slots gloas flag beforePq high endEpoch
        events replayed step contained read)
  -- Each step starts at a reachable state, whose registry positions fit 64 bits.
  have indexable {u w : ForkedBeaconState preset} (step : Step config checks u w)
      (contained : tail.Contains step) : u.state.RegistryIndexable := by
    obtain ⟨pre, _, _⟩ := tail.contains_split step contained
    exact (run_justified_separated (shared.append pre) genesis).1.registryIndexable
  -- Before Electra, each step starts with at most the count window of validators.
  have counted : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.fork < .pectra →
        activeCount u.state ≤ countWindow (config := config) x high :=
    fun step contained before =>
      activeCount_le_countWindow shared tail genesis slots high endEpoch step contained
        before
  -- Each queue charges its churn from where it opens at `x`, not from the epoch of `x`.
  have charges := departure_charges_le_window_from_cap shared tail genesis (.of_lt_pq beforePq)
    caps high
    (countWindow (config := config) x high) (exitRateWith (config := config) gloas x high events)
    (consolidationRateWith (preset := preset) (config := config) gloas
      (activeStakeWindowWith (config := config) gloas x high events))
    indexable counted
    (fun step contained _ rate computed =>
      (exit_rate_le_window shared tail genesis caps slots gloas flag beforePq high endEpoch events
        replayed step contained rate computed).trans
          (exitChurnRateWith_le_exitRateWith gloas x high events))
    (fun step contained _ rate computed => rates step contained rate computed) order
  have count := Nat.mul_le_mul_right (if x.fork < .pectra then
    max 1 (countChurn (config := config) x high) * preset.MAX_EFFECTIVE_BALANCE.toNat else 0)
      (Nat.sub_le_sub_left (Nat.le_max_left (getCurrentEpoch x.state).toNat (exitQueueStart x))
        (high + 2))
  -- The count churn of the window is the churn of its bound on the active count.
  have same : cohortCap config (countWindow (config := config) x high) =
      countChurn (config := config) x high := rfl
  rw [same] at charges
  unfold queueCarry exitHorizon consolidationHorizon driftHorizon
  omega

/-- The departure charges of a run fit a window of funded queue capacity. -/
theorem departure_charges_le_funded_windowWith {g x y : ForkedBeaconState preset}
    -- The run starts at a state `x` reached from genesis and ends at a state `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its caps, as both presets do.
    (caps : CapOrder preset)
    -- The preset has positive divisors, as both presets do.
    (divisors : preset.DivisorsPositive)
    -- Whether the windows use the Gloas churns.
    (gloas : Bool)
    -- The flag must be set from Gloas on: it is set when `y` is at Gloas or later.
    (flag : gloas = false → y.fork < .glamsterdam) (beforePq : y.fork < .pq)
    -- If the run crosses from before Electra into Gloas, the churn constants are assumed ordered.
    (order : x.fork < .pectra → .glamsterdam ≤ y.fork → GloasChurnOrder config) (high : Nat)
    -- The run must end by epoch `high + 1`, so `y` is in the window.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The window reads the balance events of the steps that start by epoch `high + 1`.
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events) :
    -- The charges whose exit epoch is at most `high + 1` sum to at most the bound below.
    ((tail.departureCharges.filter fun c => c.epoch ≤ high + 1).map (·.amount)).sum ≤
      -- The bound is the queue carry at `x` plus the churn of each epoch where its queue is open.
      -- Before Electra at `x`, each epoch from `x` adds the count churn of the count window.
      queueCarry x high + driftHorizon x high *
        (if x.fork < .pectra then max 1 (countChurn (config := config) x high) *
          preset.MAX_EFFECTIVE_BALANCE.toNat else 0) +
      -- Each epoch where the exit queue is open adds the flagged exit rate.
      exitHorizon (config := config) x high * exitRateWith (config := config) gloas x high events +
      -- Each epoch where the consolidation queue is open adds the flagged consolidation rate.
      consolidationHorizon (config := config) x high *
        consolidationRateWith (preset := preset) (config := config) gloas
          (activeStakeWindowWith (config := config) gloas x high events) :=
  departure_charges_le_funded_window_of_slots shared tail genesis caps
    (Nat.pos_of_ne_zero fun zero => divisors.slotsPerEpoch (UInt64.toNat_inj.mp zero)) gloas flag
    beforePq order high endEpoch events replayed

/-- Before Gloas, the departure charges of a run fit a window of funded queue capacity. -/
theorem departure_charges_le_funded_window {g x y : ForkedBeaconState preset}
    -- The run starts at a state `x` reached from genesis and ends at a state `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its caps, as both presets do.
    (caps : CapOrder preset)
    -- The preset has positive divisors, as both presets do.
    (divisors : preset.DivisorsPositive)
    -- The state `y` is before Gloas.
    (early : y.fork < .glamsterdam) (high : Nat)
    -- The run must end by epoch `high + 1`, so `y` is in the window.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The window reads the balance events of the steps that start by epoch `high + 1`.
    (events : List (BalanceEvent preset))
    -- That replay gives `events`, as it does for every run that ends before Gloas.
    (replayed : tail.balanceEvents high = .ok events) :
    -- The charges whose exit epoch is at most `high + 1` sum to at most the bound below.
    ((tail.departureCharges.filter fun c => c.epoch ≤ high + 1).map (·.amount)).sum ≤
      -- The bound is the queue carry at `x` plus the churn of each epoch where its queue is open.
      queueCarry x high + driftHorizon x high *
        -- Before Electra at `x`, each epoch from `x` adds the count churn of the count window.
        (if x.fork < .pectra then max 1 (countChurn (config := config) x high) *
          -- That churn is taken at the largest balance.
          preset.MAX_EFFECTIVE_BALANCE.toNat else 0) +
      -- Each epoch where the exit queue is open adds the exit rate, the funded churn from Electra.
      exitHorizon (config := config) x high *
        -- Before Electra at `x`, that rate is `MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT`.
        exitRate (config := config) x high events +
      -- Each epoch where the consolidation queue is open adds the consolidation rate.
      consolidationHorizon (config := config) x high *
        -- That rate bounds a step's churn from the stake at `x` and the funding the window allows.
        consolidationRate (preset := preset) (config := config)
          -- Below a 2-epoch delay it is the registry window times `MAX_EFFECTIVE_BALANCE_ELECTRA`.
          (activeStakeWindow (config := config) x high events) :=
  -- No exit of the run lands before the earliest exit epoch at `x`, whose epochs are full.
  departure_charges_le_funded_windowWith shared tail genesis caps divisors false (fun _ => early)
    (Nat.lt_trans early (by decide)) (fun _ late => absurd late (Nat.not_le_of_lt early)) high
    endEpoch events replayed

/-- Before Gloas, the funded bound on departures charged by epoch `high + 1` holds for any run. -/
theorem departure_charges_le_funded_window_of_any_end {g x y : ForkedBeaconState preset}
    -- The run starts at a state `x` reached from genesis and ends at a state `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its caps, as both presets do.
    (caps : CapOrder preset)
    -- The preset has positive divisors, as both presets do.
    (divisors : preset.DivisorsPositive)
    -- The state `y` is before Gloas.
    (early : y.fork < .glamsterdam) (high : Nat)
    -- The window reads the balance events of the steps that start by epoch `high + 1`.
    (events : List (BalanceEvent preset))
    -- That replay gives `events`, as it does for every run that ends before Gloas.
    (replayed : tail.balanceEvents high = .ok events) :
    -- The charges whose exit epoch is at most `high + 1` sum to at most the bound below.
    ((tail.departureCharges.filter fun c => c.epoch ≤ high + 1).map (·.amount)).sum ≤
      -- The bound is that of a run that ends by epoch `high + 1`, term for term.
      queueCarry x high + driftHorizon x high *
        (if x.fork < .pectra then max 1 (countChurn (config := config) x high) *
          preset.MAX_EFFECTIVE_BALANCE.toNat else 0) +
      exitHorizon (config := config) x high * exitRate (config := config) x high events +
      consolidationHorizon (config := config) x high *
        consolidationRate (preset := preset) (config := config)
          (activeStakeWindow (config := config) x high events) := by
  -- A run that ends by epoch `high + 1` is the bounded case.
  by_cases short : (getCurrentEpoch y.state).toNat ≤ high + 1
  · exact departure_charges_le_funded_window shared tail genesis caps divisors early high short
      events replayed
  -- Each charge lands a seed lookahead after the epoch where its step starts.
  have lookahead {u w : ForkedBeaconState preset} (run : Run config checks u w)
      (late : w.fork < .glamsterdam) (start : high + 1 ≤ (getCurrentEpoch u.state).toNat) :
      run.departureCharges.filter (fun c => c.epoch ≤ high + 1) = [] :=
    List.filter_eq_nil_iff.mpr fun charge member => by
      have := Run.departureCharges_epoch_ge_start_of_lt_glamsterdam run late charge member
      simp only [decide_eq_true_eq]
      omega
  by_cases after : high + 1 < (getCurrentEpoch x.state).toNat
  · -- The run starts after epoch `high + 1`, so no charge is counted.
    simp only [lookahead tail early (by omega), List.map_nil, List.sum_nil, Nat.zero_le]
  -- Cut the run at a state of epoch `high + 1`.
  --
  -- The first part then ends by epoch `high + 1`, and the rest starts at epoch `high + 1`.
  obtain ⟨z, pre, post, cut, rfl⟩ := Run.exists_epoch_split tail (high + 1) (by omega) (by omega)
  have zEarly : z.fork < .glamsterdam :=
    Nat.lt_of_le_of_lt (fork_le_of_chainSteps post.chainSteps) early
  rw [Run.departureCharges_append, List.filter_append, lookahead post early (by omega),
    List.append_nil]
  -- The window of the cut run reads a prefix of the balance events.
  obtain ⟨before, beforeOk, first⟩ := Run.balanceEvents_prefix pre post high events replayed
  have bound := departure_charges_le_funded_window shared pre genesis caps divisors zEarly high
    (by omega) before beforeOk
  -- A prefix of the events funds no more stake, so each rate is at most that of all the events.
  have funded : activeStakeWindow (config := config) x high before ≤
      activeStakeWindow (config := config) x high events := by
    obtain ⟨rest, rfl⟩ := first
    exact activeStakeWindowWith_le_append false x high before rest
  have exits : exitRate (config := config) x high before ≤
      exitRate (config := config) x high events := by
    unfold exitRate activationExitRate
    split
    · exact Apriori.Internal.exit_churn_mono (max_le_max_left _ funded)
    · exact Nat.le_refl _
  have consolidations := consolidationRateWith_mono (preset := preset) (config := config) false
    funded
  simp only [consolidationRateWith_false] at consolidations
  have := Nat.mul_le_mul_left (exitHorizon (config := config) x high) exits
  have := Nat.mul_le_mul_left (consolidationHorizon (config := config) x high) consolidations
  omega

/-! ## Source bounds over a selected execution interval

The bounds use the concrete balance replay and its funding lemmas.

The reference sets are unslashed, and a slashed flag stays set along a run.

The gain bounds are inequalities over these sets, read through one index envelope.
-/

/-- The effective-balance gains of reference-active keys that are recent at the later state. -/
private noncomputable def gaining (x y : ForkedBeaconState preset) : Nat :=
  ∑ k ∈ activeKeys x.state ∩ recentKeys y.state,
    (effectiveWeight y.state k - effectiveWeight x.state k)

/-- The boundary correction is a maximum single-epoch cohort, not cumulative exits. -/
noncomputable def boundaryWindow {x : ForkedBeaconState preset} (high : Nat) :
    {y : ForkedBeaconState preset} → Run config checks x y → Nat
  | _, .nil => boundaryStake x
  | y, .snoc pre _ =>
    if (getCurrentEpoch y.state).toNat ≤ high + 1 then
      max (boundaryWindow high pre) (boundaryStake y)
    else boundaryWindow high pre

/-- Before Electra exits spend count churn; afterwards they spend exit and consolidation churn.

It carries the exit and consolidation balance that the queues hold for the window.

The Electra churn is charged only from where its queue opens at `x`.

The epochs before are full of the exits that this window already carries.

The exit queue charges the exit rate: from Electra at `x`, the churn of the funded window. -/
def exitWindow (x : ForkedBeaconState preset) (high : Nat)
    (events : List (BalanceEvent preset)) : Nat :=
  scheduledExitCarry x high + queueCarry x high +
    -- Before Electra at `x`, each epoch charges the count churn of the count window.
    driftHorizon x high *
      (if x.fork < .pectra then max 1 (countChurn (config := config) x high) *
        preset.MAX_EFFECTIVE_BALANCE.toNat else 0) +
    exitHorizon (config := config) x high * exitRate (config := config) x high events +
    consolidationHorizon (config := config) x high *
      consolidationRate (preset := preset) (config := config)
        (activeStakeWindow (config := config) x high events)

/-- The exit window, whose churns hold from Gloas on when the flag is set.

Before Electra at `x`, exits spend count churn; afterwards they spend exit and consolidation churn.

It carries the exit and consolidation balance that the queues hold for the window. -/
def exitWindowWith (gloas : Bool) (x : ForkedBeaconState preset) (high : Nat)
    (events : List (BalanceEvent preset)) : Nat :=
  scheduledExitCarry x high + queueCarry x high +
    -- Before Electra at `x`, each epoch charges the count churn of the count window.
    driftHorizon x high *
      (if x.fork < .pectra then max 1 (countChurn (config := config) x high) *
        preset.MAX_EFFECTIVE_BALANCE.toNat else 0) +
    exitHorizon (config := config) x high * exitRateWith (config := config) gloas x high events +
    consolidationHorizon (config := config) x high *
      consolidationRateWith (preset := preset) (config := config) gloas
        (activeStakeWindowWith (config := config) gloas x high events)

/-- Without Gloas, the exit window charges the churns of Electra. -/
theorem exitWindowWith_false (x : ForkedBeaconState preset) (high : Nat)
    (events : List (BalanceEvent preset)) :
    exitWindowWith (config := config) false x high events =
      exitWindow (config := config) x high events :=
  rfl

/-- The deposit balance left at `x` and the activation and exit churn of each epoch of the window.

From Electra, the pending deposits of a run credit at most this much. -/
def depositChurnWindow (x : ForkedBeaconState preset) (high : Nat)
    (events : List (BalanceEvent preset)) : Nat :=
  (if electra : .pectra ≤ x.fork then (x.state.depositBalanceToConsume electra).toNat else 0) +
    driftHorizon x high * activationExitRate (config := config) x high events

/-- Without Gloas, the deposit churn window charges the activation and exit churn. -/
theorem depositChurnWindowWith_false (x : ForkedBeaconState preset) (high : Nat)
    (events : List (BalanceEvent preset)) :
    depositChurnWindowWith (config := config) false x high events =
      depositChurnWindow (config := config) x high events :=
  rfl

/-- Before Electra activations spend count churn; afterwards funding spends deposit churn.

Already funded inactive validators remain a carry-in because Electra activation has no count cap.

The deposit churn is charged only when the window reaches the Electra fork epoch. -/
def activationWindow (x : ForkedBeaconState preset) (high : Nat)
    (events : List (BalanceEvent preset)) : Nat :=
  -- On a reachable `x`, each scheduled validator is in the carry-in, at its largest balance.
  activationCarry x +
    (if config.ELECTRA_FORK_EPOCH.toNat ≤ high + 1 then
      depositChurnWindow (config := config) x high events else 0) +
    -- Before Electra at `x`, each epoch charges the count churn of the count window.
    (if x.fork < .pectra then driftHorizon x high * countChurn (config := config) x high *
      preset.MAX_EFFECTIVE_BALANCE.toNat else 0)

/-- The activation window, whose deposit churn holds from Gloas on when the flag is set.

Before Electra activations spend count churn; afterwards funding spends deposit churn. -/
def activationWindowWith (gloas : Bool) (x : ForkedBeaconState preset) (high : Nat)
    (events : List (BalanceEvent preset)) : Nat :=
  -- On a reachable `x`, each scheduled validator is in the carry-in, at its largest balance.
  activationCarry x +
    (if config.ELECTRA_FORK_EPOCH.toNat ≤ high + 1 then
      depositChurnWindowWith (config := config) gloas x high events else 0) +
    -- Before Electra at `x`, each epoch charges the count churn of the count window.
    (if x.fork < .pectra then driftHorizon x high * countChurn (config := config) x high *
      preset.MAX_EFFECTIVE_BALANCE.toNat else 0)

/-- Without Gloas, the activation window charges the churns of Electra. -/
theorem activationWindowWith_false (x : ForkedBeaconState preset) (high : Nat)
    (events : List (BalanceEvent preset)) :
    activationWindowWith (config := config) false x high events =
      activationWindow (config := config) x high events :=
  rfl

/-- Each source other than deposits and consolidations is charged its credit limit.

Deposits are charged here only in the cases that the comments below list. -/
def residualCredit (high : Nat) (event : BalanceEvent preset) : Nat :=
  match event.source with
  -- Consolidations move balance; the consolidation charge counts them as transfers.
  | .consolidations => 0
  -- Deposits from Electra on are charged to the deposit window, not here.
  | .deposits => if .pectra ≤ event.before.fork then 0 else
      -- Earlier deposits in a window that ends before the fork are charged per key.
      --
      -- The headroom term charges them.
      --
      -- A window that reaches the fork charges each earlier deposit in full.
      --
      -- Its funding can become effective after the fork, beyond the room its key had before.
      if high + 1 < config.ELECTRA_FORK_EPOCH.toNat then 0 else event.creditLimit
  | _ => event.creditLimit

/-- The initial excess and the pre-Electra deposits of a window before the fork, per reference key.

Other keys are charged by the activation window when they join, or by the boundary stake. -/
def depositHeadroom (x : ForkedBeaconState preset) (high : Nat)
    (events : List (BalanceEvent preset)) : Nat :=
  if high + 1 < config.ELECTRA_FORK_EPOCH.toNat then
    -- Each key active at the reference is charged its initial excess and its deposits together.
    ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map fun i =>
      min (actualBalanceAt x i.toNat - effectiveAt x i.toNat +
          (events.map fun e => if e.source = .deposits ∧ e.before.fork < .pectra then
            actualBalanceAt e.after i.toNat - actualBalanceAt e.before i.toNat else 0).sum)
        -- The charge stops at the room of the key below the cap.
        --
        -- Before Electra no effective balance exceeds the cap, so the key gains at most this room.
        (preset.MAX_EFFECTIVE_BALANCE.toNat - effectiveAt x i.toNat)).sum
  else 0

/-- Per-reference-key non-slashing debits count while the key remains in the recent support. -/
def referenceDebit (i : Nat) (event : BalanceEvent preset) : Nat :=
  if event.source == .slashings then 0 else
    match event.before.state.validators.data[i]? with
    | none => 0
    | some v => if isActiveValidator v (getCurrentEpoch event.before.state) ||
        isActiveValidator v (getPreviousEpoch event.before.state) then
        actualBalanceAt event.before i - actualBalanceAt event.after i
      else 0

/-- Per-reference-key non-slashing credits count while the key remains in the recent support. -/
def referenceCredit (i : Nat) (event : BalanceEvent preset) : Nat :=
  if event.source == .slashings then 0 else
    match event.before.state.validators.data[i]? with
    | none => 0
    | some v => if isActiveValidator v (getCurrentEpoch event.before.state) ||
        isActiveValidator v (getPreviousEpoch event.before.state) then
        actualBalanceAt event.after i - actualBalanceAt event.before i
      else 0

/-- The credit of key `i` at a slashing event, and zero at any other event. -/
def slashingCredit (i : Nat) (event : BalanceEvent preset) : Nat :=
  if event.source = .slashings then coverageDelta false event.before event.after i else 0

/-- The credits that the running value of a key counts: its reference and slashing credits. -/
def escapeCredit (i : Nat) (event : BalanceEvent preset) : Nat :=
  referenceCredit i event + slashingCredit i event

/-- The largest fall of the running value of a reference key over the prefixes of the events.

The running value moves by the reference debits and the escape credits.

A credit offsets only the debits after it, so rewards that a withdrawal takes cost nothing.

A slashing never lowers the running value, so its debits stay out of this drop. -/
abbrev escapeDrop (i : Nat) (events : List (BalanceEvent preset)) : Nat :=
  runningDrop (referenceDebit i) (escapeCredit i) events

/-- The running value of a reference key rises above the upward threshold, then falls below `E`.

`E` is its effective balance at `x`; the upward threshold is `E` plus the upward band.

The running value starts at its balance at `x` and moves by its escape credits and reference debits.

Each withdrawals event and each `.excess` event in between reads a cap above `E`.

Before Gloas, these are the withdrawals of a block and its consolidation requests. -/
def Escapes (x : ForkedBeaconState preset) (i : Nat) (events : List (BalanceEvent preset)) :
    Prop :=
  ∃ peak trough, peak ≤ trough ∧ trough < events.length ∧
    -- Before event `peak`, the running value is above the upward threshold.
    effectiveAt x i + preset.upwardBand + ((events.take peak).map (referenceDebit i)).sum <
      actualBalanceAt x i + ((events.take peak).map (escapeCredit i)).sum ∧
    -- After event `trough`, it is below the effective balance at `x`.
    actualBalanceAt x i + ((events.take (trough + 1)).map (escapeCredit i)).sum <
      effectiveAt x i + ((events.take (trough + 1)).map (referenceDebit i)).sum ∧
    -- Each withdrawal or consolidation request from `peak` to `trough` starts with a cap above `E`.
    ∀ n e, peak ≤ n → n ≤ trough → events[n]? = some e →
      -- Before Gloas, a `.excess` event is a consolidation request.
      (e.source = .withdrawals ∨ e.source = .excess) →
      ∀ w, e.before.state.validators.data[i]? = some w →
        effectiveAt x i < (maxEffectiveBalanceAtFork preset e.before.fork w).toNat

/-- An escape over some events stays an escape when more events follow. -/
private theorem Escapes.append {x : ForkedBeaconState preset} {i : Nat}
    {first : List (BalanceEvent preset)} (escaped : Escapes x i first)
    (second : List (BalanceEvent preset)) : Escapes x i (first ++ second) := by
  obtain ⟨peak, trough, order, inside, top, bottom, capped⟩ := escaped
  -- The witnesses lie in the first list, so its prefixes and members are those of the whole.
  have atPeak : (first ++ second).take peak = first.take peak :=
    List.take_append_of_le_length (by omega)
  have atTrough : (first ++ second).take (trough + 1) = first.take (trough + 1) :=
    List.take_append_of_le_length (by omega)
  refine ⟨peak, trough, order, by rw [List.length_append]; omega, by rwa [atPeak],
    by rwa [atTrough], fun n e lo hi read => ?_⟩
  rw [List.getElem?_append_left (by omega)] at read
  exact capped n e lo hi read

/-- The loss charged to a reference key: its deficit and one increment less one Gwei, or nothing.

The deficit is how far its running value is, or falls, below its effective balance at `x`.

The fall nets each credit against the debits after it, and is taken at its deepest point. -/
def keyLoss (x : ForkedBeaconState preset) (i : Nat) (events : List (BalanceEvent preset)) :
    Nat :=
  let deficit := effectiveAt x i + escapeDrop i events - actualBalanceAt x i
  -- An aligned effective balance at or below every later balance does not fall.
  if deficit = 0 then 0
  -- Inside the downward band, the effective balance falls only after a rise above the upward one.
  else if deficit ≤ preset.downwardBand ∧ ¬ Escapes x i events then 0
  else deficit + preset.EFFECTIVE_BALANCE_INCREMENT.toNat - 1

/-- The losses charged to the unslashed keys active at `x`. -/
def lossCorrection (x : ForkedBeaconState preset) (events : List (BalanceEvent preset)) : Nat :=
  ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map fun i =>
    match x.state.validators.data[i.toNat]? with
    | none => 0
    | some v => if v.slashed then 0 else keyLoss x i.toNat events).sum

/-- More events never lower the charge of a key: its deficit only grows and an escape stays. -/
theorem keyLoss_le_append (x : ForkedBeaconState preset) (i : Nat)
    (first second : List (BalanceEvent preset)) :
    keyLoss x i first ≤ keyLoss x i (first ++ second) := by
  have drop : escapeDrop i first ≤ escapeDrop i (first ++ second) :=
    runningDrop_le_append _ _ first second
  unfold keyLoss
  dsimp only
  by_cases one : Escapes x i first
  · have two := Escapes.append one second
    simp only [one, two, not_true_eq_false, and_false, ↓reduceIte]
    split_ifs <;> omega
  · by_cases two : Escapes x i (first ++ second) <;>
      simp only [one, two, not_true_eq_false, not_false_eq_true, and_false, and_true,
        ↓reduceIte] <;>
      split_ifs <;> omega

private structure intervalLoss_SiteStep (a b : ForkedBeaconState preset) : Prop where
  lifecycle : RegistryLifecycle a.state b.state
  epoch : getCurrentEpoch a.state = getCurrentEpoch b.state
  matched : BalancesMatch a.state → BalancesMatch b.state
  ordered : ExitsOrdered a.state → ExitsOrdered b.state
  fork_le : a.fork ≤ b.fork
  slashed : SlashedPersistence a.state b.state

private theorem intervalLoss_SiteStep.refl (a : ForkedBeaconState preset) :
    intervalLoss_SiteStep a a := ⟨.refl _, rfl, id, id, Nat.le_refl _, .refl _⟩

private theorem intervalLoss_SiteStep.trans {a b c : ForkedBeaconState preset}
    (ab : intervalLoss_SiteStep a b) (bc : intervalLoss_SiteStep b c) :
    intervalLoss_SiteStep a c :=
  ⟨ab.lifecycle.trans bc.lifecycle, ab.epoch.trans bc.epoch,
    bc.matched ∘ ab.matched, bc.ordered ∘ ab.ordered, Nat.le_trans ab.fork_le bc.fork_le,
    ab.slashed.trans bc.slashed⟩

private theorem intervalLoss_SiteStep.of_frame {fork : Fork}
    {a b : BeaconState preset fork} (life : RegistryLifecycle a b) (frame : Frame a b) :
    intervalLoss_SiteStep ⟨fork, a⟩ ⟨fork, b⟩ := by
  refine ⟨life, ?_, frame.balancesMatch, frame.exitsOrdered, Nat.le_refl _,
    .of_frame frame⟩
  simp [getCurrentEpoch, frame.slot]

private inductive intervalLoss_SlashingSite (config : Config) (checks : SignatureChecks) :
    ForkedBeaconState preset → ForkedBeaconState preset → Nat → Prop where
  | delayed {fork : Fork} {s t : BeaconState preset fork}
      (ok : processSlashings s = .ok t) :
      intervalLoss_SlashingSite config checks ⟨fork, s⟩ ⟨fork, t⟩ 0
  | proposer {fork : Fork} {s t : BeaconState preset fork} {sl : ProposerSlashing _}
      (ok : processProposerSlashing config checks s sl = .ok t) {credit debit : Nat}
      (limits : slashingLimits [sl.signedHeader1.message.proposerIndex] s = .ok (credit, debit)) :
      intervalLoss_SlashingSite config checks ⟨fork, s⟩ ⟨fork, t⟩ credit
  | attester {fork : Fork} {s t : BeaconState preset fork} {sl : AttesterSlashing preset fork}
      (ok : processAttesterSlashing config checks s sl = .ok t) {credit debit : Nat}
      (limits : slashingLimits (slashingIndices sl) s = .ok (credit, debit)) :
      intervalLoss_SlashingSite config checks ⟨fork, s⟩ ⟨fork, t⟩ credit

private def intervalLoss_ReplaySites {config : Config} {checks : SignatureChecks}
    (start : ForkedBeaconState preset)
    {fork : Fork} (pre : BalanceReplay preset fork) : Prop :=
  intervalLoss_SiteStep start ⟨fork, pre.1⟩ ∧
    (∀ e ∈ pre.2, intervalLoss_SiteStep start e.before ∧
      intervalLoss_SiteStep e.before e.after ∧ intervalLoss_SiteStep e.after ⟨fork, pre.1⟩ ∧
      (e.source = .slashings →
        intervalLoss_SlashingSite config checks e.before e.after e.creditLimit)) ∧
    ∀ i : Nat, (pre.2.countP fun e =>
      !(e.before.state.validators.data[i]?.map (·.slashed)).getD true &&
        (e.after.state.validators.data[i]?.map (·.slashed)).getD false) ≤
      if (pre.1.validators.data[i]?.map (·.slashed)).getD false then 1 else 0

private theorem intervalLoss_flag_mono {a b : ForkedBeaconState preset}
    (kept : SlashedPersistence a.state b.state) (i : Nat)
    (flag : (a.state.validators.data[i]?.map (·.slashed)).getD false = true) :
    (b.state.validators.data[i]?.map (·.slashed)).getD false = true := by
  cases read : a.state.validators.data[i]? with
  | none => simp [read] at flag
  | some v =>
    have slashed : v.slashed = true := by simpa [read] using flag
    obtain ⟨w, found, marked⟩ := kept i v read slashed
    simp [found, marked]

private theorem intervalLoss_count_carry {a b : ForkedBeaconState preset}
    -- Each validator slashed at `a` stays slashed at the same index at `b`.
    (kept : SlashedPersistence a.state b.state)
    -- A list of balance events.
    (events : List (BalanceEvent preset))
    -- Per index `i`, at most 1 event slashes validator `i` if it is slashed at `a`, else none.
    (bound : ∀ i : Nat, (events.countP fun e =>
      !(e.before.state.validators.data[i]?.map (·.slashed)).getD true &&
        (e.after.state.validators.data[i]?.map (·.slashed)).getD false) ≤
      if (a.state.validators.data[i]?.map (·.slashed)).getD false then 1 else 0) :
    -- That count is at most 1 if the validator is slashed at `b`, and 0 otherwise.
    ∀ i : Nat, (events.countP fun e =>
      !(e.before.state.validators.data[i]?.map (·.slashed)).getD true &&
        (e.after.state.validators.data[i]?.map (·.slashed)).getD false) ≤
      if (b.state.validators.data[i]?.map (·.slashed)).getD false then 1 else 0 := by
  intro i
  have prior := bound i
  by_cases flag : (a.state.validators.data[i]?.map (·.slashed)).getD false = true
  · simpa [flag, intervalLoss_flag_mono kept i flag] using prior
  · simp only [Bool.eq_false_iff.mpr flag, Bool.false_eq_true, ↓reduceIte] at prior
    omega

private theorem intervalLoss_count_record {a b : ForkedBeaconState preset}
    -- Each validator slashed at `a` stays slashed at the same index at `b`.
    (kept : SlashedPersistence a.state b.state)
    -- A list of balance events.
    (events : List (BalanceEvent preset))
    -- Per index `i`, at most 1 event slashes validator `i` if it is slashed at `a`, else none.
    (bound : ∀ i : Nat, (events.countP fun e =>
      !(e.before.state.validators.data[i]?.map (·.slashed)).getD true &&
        (e.after.state.validators.data[i]?.map (·.slashed)).getD false) ≤
      if (a.state.validators.data[i]?.map (·.slashed)).getD false then 1 else 0)
    -- One more event starts at `a`.
    (event : BalanceEvent preset) (before : event.before = a)
    -- That event ends at `b`.
    (after : event.after = b) :
    -- With that event appended, the count is at most 1 if slashed at `b`, and 0 otherwise.
    ∀ i : Nat, ((events ++ [event]).countP fun e =>
      !(e.before.state.validators.data[i]?.map (·.slashed)).getD true &&
        (e.after.state.validators.data[i]?.map (·.slashed)).getD false) ≤
      if (b.state.validators.data[i]?.map (·.slashed)).getD false then 1 else 0 := by
  intro i
  have carried := intervalLoss_count_carry kept events bound i
  have prior := bound i
  subst a
  subst b
  simp only [List.countP_append, List.countP_cons, List.countP_nil]
  cases first : event.before.state.validators.data[i]? with
  | none => simpa [first] using carried
  | some v =>
    cases flag : v.slashed <;>
      cases last : (event.after.state.validators.data[i]?.map (·.slashed)).getD false <;>
      simp only [first, Option.map_some, Option.getD_some, flag, last,
        Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at prior carried ⊢ <;> omega

/-- A step keeps the effective balances, and with ordered caps it lowers no cap. -/
private def intervalLoss_KeepStep {fork : Fork} (a b : BeaconState preset fork) : Prop :=
  EffectiveKept a b ∧ (preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA →
    ∀ (i : Nat) (v : Validator), a.validators.data[i]? = some v →
      ∃ w, b.validators.data[i]? = some w ∧
        maxEffectiveBalanceAtFork preset fork v ≤ maxEffectiveBalanceAtFork preset fork w)

private theorem intervalLoss_KeepStep.of_data {fork : Fork} {a b : BeaconState preset fork}
    (same : b.validators.data = a.validators.data) : intervalLoss_KeepStep a b :=
  ⟨effectiveKept_data same, fun _ _ v found => ⟨v, same ▸ found, UInt64.le_refl _⟩⟩

private theorem intervalLoss_KeepStep.trans {fork : Fork} {a b c : BeaconState preset fork}
    (one : intervalLoss_KeepStep a b) (two : intervalLoss_KeepStep b c)
    (grows : a.validators.data.size ≤ b.validators.data.size) : intervalLoss_KeepStep a c := by
  refine ⟨EffectiveKept.trans one.1 two.1 grows, fun compounding i v found => ?_⟩
  obtain ⟨w, read, first⟩ := one.2 compounding i v found
  obtain ⟨z, read', second⟩ := two.2 compounding i w read
  exact ⟨z, read', UInt64.le_trans first second⟩

/-- An event that lowers no balance of the registry at its start. -/
private def intervalLoss_Rises (e : BalanceEvent preset) : Prop :=
  ∀ i, i < e.before.state.validators.data.size →
    actualBalanceAt e.before i ≤ actualBalanceAt e.after i

/-- Rewards and deposits lower no balance, and `.consolidations` records a pending pass.

No event of a block or an epoch is a fork crossing. -/
private def intervalLoss_Plain (e : BalanceEvent preset) : Prop :=
  (e.source = .rewards → intervalLoss_Rises e) ∧ (e.source = .deposits → intervalLoss_Rises e) ∧
    (e.source = .consolidations → ∃ (fork : Fork) (a b : BeaconState preset fork)
      (electra : .pectra ≤ fork), e.before = ⟨fork, a⟩ ∧ e.after = ⟨fork, b⟩ ∧
        processPendingConsolidations a electra = .ok b) ∧
    e.source ≠ .crossing

/-- A balance that each value at its position bounds from below does not fall. -/
private theorem intervalLoss_balance_le {fork : Fork} {s t : BeaconState preset fork} {i : Nat}
    (rises : ∀ earlier, s.balances.data[i]? = some earlier →
      ∃ later, t.balances.data[i]? = some later ∧ earlier ≤ later) :
    actualBalanceAt ⟨fork, s⟩ i ≤ actualBalanceAt ⟨fork, t⟩ i := by
  cases found : s.balances.data[i]? with
  | none => simp [actualBalanceAt, found]
  | some earlier =>
    obtain ⟨later, read, le⟩ := rises earlier found
    simp only [actualBalanceAt, found, read, Option.map_some, Option.getD_some]
    exact UInt64.le_iff_toNat_le.mp le

private theorem intervalLoss_increase {fork : Fork} {s t : BeaconState preset fork}
    {index : ValidatorIndex} {amount : Gwei} (ok : increaseBalance s index amount = .ok t)
    (i : Nat) : actualBalanceAt ⟨fork, s⟩ i ≤ actualBalanceAt ⟨fork, t⟩ i := by
  cases found : s.balances.data[i]? with
  | none => simp [actualBalanceAt, found]
  | some balance =>
    obtain ⟨raised, located, value⟩ := balance_increaseBalance ok found
    simp only [actualBalanceAt, found, located, Option.map_some, Option.getD_some]
    omega

/-- The withdrawals of a block run from `s` to `t`, after its header.

Before Gloas the header runs from the start of the block.

From Gloas the payload of the parent runs first. -/
private def intervalLoss_WithdrawalSite {fork : Fork} (start s t : BeaconState preset fork) :
    Prop :=
  ∃ (block : BeaconBlock preset fork) (engine : ExecutionEngine preset fork)
    (bellatrix : .bellatrix ≤ fork),
    ((fork < .glamsterdam ∧ processBlockHeader start block = .ok s) ∨
      ∃ (gloas : .glamsterdam ≤ fork) (parented : BeaconState preset fork),
        processParentExecutionPayload config checks start gloas block.body = .ok parented ∧
          processBlockHeader parented block = .ok s) ∧
      processBlockExecution config checks engine s block.body bellatrix = .ok t

/-- An `.excess` event of a block runs from `s` to `t`, as one consolidation request. -/
private def intervalLoss_ExcessSite {fork : Fork} (s t : BeaconState preset fork) : Prop :=
  ∃ (electra : .pectra ≤ fork) (request : ConsolidationRequest),
    processConsolidationRequest config s electra request = .ok t

/-- An event of a block, from the start `start` of the block.

The step to its start keeps the effective balances and the caps. -/
private def intervalLoss_BlockEvent {fork : Fork} (start : BeaconState preset fork)
    (e : BalanceEvent preset) : Prop :=
  ∃ s t : BeaconState preset fork, e.before = ⟨fork, s⟩ ∧ e.after = ⟨fork, t⟩ ∧
    intervalLoss_KeepStep start s ∧
    (e.source = .withdrawals →
      intervalLoss_WithdrawalSite (config := config) (checks := checks) start s t) ∧
    (e.source = .excess →
      intervalLoss_ExcessSite (config := config) s t) ∧
    intervalLoss_Plain e ∧
    (e.source = .slashings → s.validators.data.size = start.validators.data.size ∧
      ((∃ sl, processProposerSlashing config checks s sl = .ok t) ∨
        ∃ sl, processAttesterSlashing config checks s sl = .ok t)) ∧
    e.source ≠ .consolidations ∧
    (e.source ≠ .penalties ∧ e.source ≠ .inactivity) ∧
    ((e.source = .withdrawals ∨ e.source = .excess ∨ e.source = .penalties ∨
      e.source = .inactivity ∨ e.source = .crossing) → e.creditLimit = 0)

/-- An event of an epoch records no withdrawal and no request, and its slashings are delayed. -/
private def intervalLoss_EpochEvent (e : BalanceEvent preset) : Prop :=
  e.source ≠ .withdrawals ∧ e.source ≠ .excess ∧
    (e.source = .slashings → ∃ (fork : Fork) (a b : BeaconState preset fork),
      e.before = ⟨fork, a⟩ ∧ e.after = ⟨fork, b⟩ ∧ processSlashings a = .ok b) ∧
    intervalLoss_Plain e ∧
    ((e.source = .withdrawals ∨ e.source = .excess ∨ e.source = .penalties ∨
      e.source = .inactivity ∨ e.source = .crossing) → e.creditLimit = 0)

/-- The replay of a block keeps its sites, with the facts of each event from the block start. -/
private def intervalLoss_BlockSites {fork : Fork} (start : BeaconState preset fork)
    (pre : BalanceReplay preset fork) : Prop :=
  intervalLoss_ReplaySites (config := config) (checks := checks) ⟨fork, start⟩ pre ∧
    intervalLoss_KeepStep start pre.1 ∧
    ∀ e ∈ pre.2, intervalLoss_BlockEvent (config := config) (checks := checks) start e

/-- A recorded event appends one event from the input of its action to the output. -/
private theorem intervalLoss_record_event {fork : Fork} {source : BalanceSource}
    {limits : BeaconState preset fork → Except TransitionError (Nat × Nat)}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    -- A property of events.
    {pre post : BalanceReplay preset fork} (P : BalanceEvent preset → Prop)
    -- Every event already in the replay has the property.
    (prior : ∀ e ∈ pre.2, P e)
    -- The event from the current state to any output of the action, with its limits, has it.
    (added : ∀ t credit debit, limits pre.1 = .ok (credit, debit) → action pre.1 = .ok t →
      P { source
          before := ⟨fork, pre.1⟩
          after := ⟨fork, t⟩
          creditLimit := credit
          debitLimit := debit })
    -- Recording the action gives the replay `post`.
    (ok : recordBalance source limits action pre = .ok post) :
    -- Every event of `post` has the property.
    ∀ e ∈ post.2, P e := by
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨⟨credit, debit⟩, limited, after, computed, rfl⟩ := ok
  intro e member
  rcases List.mem_append.mp member with old | new
  · exact prior e old
  · obtain rfl := List.mem_singleton.mp new
    exact added after credit debit limited computed

private theorem intervalLoss_carry_event {fork : Fork}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    {pre post : BalanceReplay preset fork} (P : BalanceEvent preset → Prop)
    (prior : ∀ e ∈ pre.2, P e) (ok : carryBalance action pre = .ok post) : ∀ e ∈ post.2, P e := by
  simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨_, _, rfl⟩ := ok
  exact prior

private theorem intervalLoss_sites_record {fork : Fork}
    {start : ForkedBeaconState preset} {source : BalanceSource}
    {limits : BeaconState preset fork → Except TransitionError (Nat × Nat)}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    -- The action keeps the step facts, such as validator epochs, the epoch and set slashed flags.
    (preserves : ∀ s t, action s = .ok t → intervalLoss_SiteStep ⟨fork, s⟩ ⟨fork, t⟩)
    {pre post : BalanceReplay preset fork}
    -- The replay `pre` has its site facts from `start`.
    (prior : intervalLoss_ReplaySites (config := config) (checks := checks) start pre)
    -- A slashing event of the action, with its credit limit, is one of the slashing sites.
    (classified : ∀ s t credit debit, limits s = .ok (credit, debit) →
      action s = .ok t → source = .slashings →
        intervalLoss_SlashingSite config checks ⟨fork, s⟩ ⟨fork, t⟩ credit)
    -- Recording the action gives the replay `post`.
    (ok : recordBalance source limits action pre = .ok post) :
    -- The replay `post` has its site facts from `start`.
    intervalLoss_ReplaySites (config := config) (checks := checks) start post := by
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨⟨credit, debit⟩, limited, after, computed, rfl⟩ := ok
  have kept := preserves pre.1 after computed
  refine ⟨prior.1.trans kept, ?_,
    intervalLoss_count_record kept.slashed _ prior.2.2 _ rfl rfl⟩
  intro e member
  rcases List.mem_append.mp member with old | added
  · obtain ⟨first, middle, last, source⟩ := prior.2.1 e old
    exact ⟨first, middle, last.trans kept, source⟩
  · have same := List.mem_singleton.mp added
    subst e
    exact ⟨prior.1, kept, .refl _, classified _ _ _ _ limited computed⟩

private theorem intervalLoss_sites_carry {fork : Fork}
    {start : ForkedBeaconState preset}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    -- The action keeps the step facts, such as validator epochs, the epoch and set slashed flags.
    (preserves : ∀ s t, action s = .ok t → intervalLoss_SiteStep ⟨fork, s⟩ ⟨fork, t⟩)
    {pre post : BalanceReplay preset fork}
    -- The replay `pre` has its site facts from `start`.
    (prior : intervalLoss_ReplaySites (config := config) (checks := checks) start pre)
    -- Running the action without recording an event gives the replay `post`.
    (ok : carryBalance action pre = .ok post) :
    -- The replay `post` has its site facts from `start`.
    intervalLoss_ReplaySites (config := config) (checks := checks) start post := by
  simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨after, computed, rfl⟩ := ok
  have kept := preserves pre.1 after computed
  refine ⟨prior.1.trans kept, ?_, intervalLoss_count_carry kept.slashed _ prior.2.2⟩
  intro e member
  obtain ⟨first, middle, last, source⟩ := prior.2.1 e member
  exact ⟨first, middle, last.trans kept, source⟩

private theorem intervalLoss_sites_fold {fork : Fork} {α : Type}
    (action : BeaconState preset fork → α → Except TransitionError (BeaconState preset fork))
    (preserves : ∀ s item t, action s item = .ok t →
      intervalLoss_SiteStep ⟨fork, s⟩ ⟨fork, t⟩ ∧ intervalLoss_KeepStep s t)
    (items : List α) {s t : BeaconState preset fork}
    (ok : items.foldlM action s = .ok t) :
    intervalLoss_SiteStep ⟨fork, s⟩ ⟨fork, t⟩ ∧ intervalLoss_KeepStep s t :=
  foldlM_ok_rel (fun a b => intervalLoss_SiteStep ⟨fork, a⟩ ⟨fork, b⟩ ∧ intervalLoss_KeepStep a b)
    (fun _ => ⟨.refl _, .of_data rfl⟩)
    (fun one two => ⟨one.1.trans two.1, one.2.trans two.2 one.1.lifecycle.size_le⟩) preserves ok

private theorem intervalLoss_block_carry {fork : Fork} {start : BeaconState preset fork}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    -- The action keeps the step facts and the effective balances, and lowers no cap.
    (preserves : ∀ s t, action s = .ok t →
      intervalLoss_SiteStep ⟨fork, s⟩ ⟨fork, t⟩ ∧ intervalLoss_KeepStep s t)
    {pre post : BalanceReplay preset fork}
    -- The replay `pre` has its block sites from the block start `start`.
    (prior : intervalLoss_BlockSites (config := config) (checks := checks) start pre)
    -- Running the action without recording an event gives the replay `post`.
    (ok : carryBalance action pre = .ok post) :
    -- The replay `post` has its block sites from `start`.
    intervalLoss_BlockSites (config := config) (checks := checks) start post := by
  have sites := intervalLoss_sites_carry (fun _ _ ok => (preserves _ _ ok).1) prior.1 ok
  have events := intervalLoss_carry_event _ prior.2.2 ok
  simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨after, computed, rfl⟩ := ok
  exact ⟨sites, prior.2.1.trans (preserves _ _ computed).2 prior.1.1.lifecycle.size_le, events⟩

private theorem intervalLoss_block_record {fork : Fork} {start : BeaconState preset fork}
    {source : BalanceSource}
    {limits : BeaconState preset fork → Except TransitionError (Nat × Nat)}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    -- The action keeps the step facts, such as validator epochs, the epoch and set slashed flags.
    (preserves : ∀ s t, action s = .ok t → intervalLoss_SiteStep ⟨fork, s⟩ ⟨fork, t⟩)
    -- The action keeps the effective balances and lowers no cap.
    (keeps : ∀ s t, action s = .ok t → intervalLoss_KeepStep s t)
    -- A slashing event of the action, with its credit limit, is one of the slashing sites.
    (classified : ∀ s t credit debit, limits s = .ok (credit, debit) →
      action s = .ok t → source = .slashings →
        intervalLoss_SlashingSite config checks ⟨fork, s⟩ ⟨fork, t⟩ credit)
    {pre post : BalanceReplay preset fork}
    -- The replay `pre` has its block sites from the block start `start`.
    (prior : intervalLoss_BlockSites (config := config) (checks := checks) start pre)
    -- Each output of the action on the current state is a site of the event's source.
    (provenance : ∀ t, action pre.1 = .ok t →
      -- A withdrawal event runs the withdrawals of the block after its header.
      (source = .withdrawals →
        intervalLoss_WithdrawalSite (config := config) (checks := checks) start pre.1 t) ∧
      -- An excess event runs one consolidation request.
      (source = .excess →
        intervalLoss_ExcessSite (config := config) pre.1 t) ∧
      -- The event, with any limits, has the plain facts of an event of a block or an epoch.
      ∀ credit debit, intervalLoss_Plain
        { source
          before := ⟨fork, pre.1⟩
          after := ⟨fork, t⟩
          creditLimit := credit
          debitLimit := debit })
    -- Recording the action gives the replay `post`.
    (ok : recordBalance source limits action pre = .ok post)
    -- A slashing event starts at the registry size of `start`, and its action is one slashing.
    (sized : source = .slashings → pre.1.validators.data.size = start.validators.data.size ∧
      ∀ t, action pre.1 = .ok t →
        ((∃ sl, processProposerSlashing config checks pre.1 sl = .ok t) ∨
          ∃ sl, processAttesterSlashing config checks pre.1 sl = .ok t) := by
      intro h; cases h)
    -- The source is neither penalties nor inactivity.
    (free : source ≠ .penalties ∧ source ≠ .inactivity := by decide)
    -- The source is not the pending consolidations.
    (notPending : source ≠ .consolidations := by decide)
    -- Withdrawals, excess, penalties, inactivity and fork crossings have a credit limit of 0.
    (zeroCredit : ∀ credit debit, limits pre.1 = .ok (credit, debit) →
      (source = .withdrawals ∨ source = .excess ∨ source = .penalties ∨
        source = .inactivity ∨ source = .crossing) → credit = 0 := by
      intro credit debit limited outside
      rcases outside with h | h | h | h | h <;> cases h) :
    -- The replay `post` has its block sites from `start`.
    intervalLoss_BlockSites (config := config) (checks := checks) start post := by
  have sites := intervalLoss_sites_record preserves prior.1 classified ok
  have events := intervalLoss_record_event _ prior.2.2
    (fun t credit debit limited computed => ⟨pre.1, t, rfl, rfl, prior.2.1,
      (provenance t computed).1,
      (provenance t computed).2.1, (provenance t computed).2.2 credit debit,
      (fun source => ⟨(sized source).1, (sized source).2 t computed⟩), notPending, free,
      zeroCredit credit debit limited⟩) ok
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨_, _, after, computed, rfl⟩ := ok
  exact ⟨sites, prior.2.1.trans (keeps _ _ computed) prior.1.1.lifecycle.size_le, events⟩

private theorem intervalLoss_sites_rewards {fork : Fork}
    {start : ForkedBeaconState preset} {pre post : BalanceReplay preset fork}
    (initial : intervalLoss_ReplaySites (config := config) (checks := checks) start pre ∧
      ∀ e ∈ pre.2, intervalLoss_EpochEvent e)
    (ok : replayRewards (config := config) pre = .ok post) :
    intervalLoss_ReplaySites (config := config) (checks := checks) start post ∧
      ∀ e ∈ post.2, intervalLoss_EpochEvent e :=
  replayRewards_induction (fun next =>
      intervalLoss_ReplaySites (config := config) (checks := checks) start next ∧
        ∀ e ∈ next.2, intervalLoss_EpochEvent e)
    (fun prior ok => ⟨intervalLoss_sites_record (fun s t computed => by
      have computed := liftAccessor_ok.mp computed
      apply intervalLoss_SiteStep.of_frame _ (frame_increaseBalance computed).toFrame
      obtain ⟨_, set⟩ := increaseBalance_ok computed
      obtain ⟨_, rfl⟩ := setBalance_ok set
      exact .of_data rfl) prior.1 (fun _ _ _ _ _ _ h => by cases h) ok,
      intervalLoss_record_event _ prior.2 (fun _ _ _ _ computed => by
        exact ⟨nofun, nofun, nofun,
          ⟨fun _ i _ => intervalLoss_increase (liftAccessor_ok.mp computed) i,
            nofun, nofun, nofun⟩, by simp⟩)
        ok⟩)
    (fun penalty prior ok => ⟨intervalLoss_sites_record (fun s t computed => by
      have computed := liftAccessor_ok.mp computed
      apply intervalLoss_SiteStep.of_frame _ (frame_decreaseBalance computed).toFrame
      obtain ⟨_, set⟩ := decreaseBalance_ok computed
      obtain ⟨_, rfl⟩ := setBalance_ok set
      exact .of_data rfl) prior.1
        (fun _ _ _ _ _ _ h => by rcases penalty with rfl | rfl <;> cases h) ok,
      intervalLoss_record_event _ prior.2
        (fun _ _ _ limited _ => by
          have zero := (Prod.mk.inj (Except.ok.inj limited)).1.symm
          rcases penalty with rfl | rfl <;>
            exact ⟨nofun, nofun, nofun, ⟨nofun, nofun, nofun, nofun⟩, fun _ => zero⟩)
        ok⟩)
    initial ok

private theorem intervalLoss_sites_justification {fork : Fork}
    {s t : BeaconState preset fork}
    (ok : processJustificationAndFinalization config s = .ok t) :
    intervalLoss_SiteStep ⟨fork, s⟩ ⟨fork, t⟩ := by
  obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok ok
  · exact .refl _
  · have rest := weighJustificationAndFinalization_frame weighed
    rw [← rest]
    exact ⟨.of_data rfl, rfl, id, id, Nat.le_refl _, .of_data rfl⟩

/-- A later state keeps each withdrawable epoch, or sets it after `bound`. -/
private def intervalLoss_Late (bound : Nat) {f g : Fork} (s : BeaconState preset f)
    (t : BeaconState preset g) : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    ∃ w : Validator, t.validators.data[i]? = some w ∧
      (w.withdrawableEpoch = v.withdrawableEpoch ∨ bound < w.withdrawableEpoch.toNat)

private theorem intervalLoss_Late.refl (bound : Nat) {f : Fork} (s : BeaconState preset f) :
    intervalLoss_Late bound s s := fun _ v found => ⟨v, found, .inl rfl⟩

private theorem intervalLoss_Late.trans {bound : Nat} {f g h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset g} {u : BeaconState preset h}
    (one : intervalLoss_Late bound s t) (two : intervalLoss_Late bound t u) :
    intervalLoss_Late bound s u := by
  intro i v found
  obtain ⟨w, middle, first⟩ := one i v found
  obtain ⟨z, last, second⟩ := two i w middle
  refine ⟨z, last, ?_⟩
  rcases second with same | late
  · rw [same]
    exact first
  · exact .inr late

private theorem intervalLoss_Late.of_data {bound : Nat} {f g : Fork} {s : BeaconState preset f}
    {t : BeaconState preset g} (same : t.validators.data = s.validators.data) :
    intervalLoss_Late bound s t :=
  fun _ v found => ⟨v, by rw [same]; exact found, .inl rfl⟩

/-- A replay keeps each withdrawable epoch of `start` in its state and events, or sets it late. -/
private def intervalLoss_LateReplay (bound : Nat) {fork : Fork} (start : BeaconState preset fork)
    (pre : BalanceReplay preset fork) : Prop :=
  intervalLoss_Late bound start pre.1 ∧ ∀ e ∈ pre.2, intervalLoss_Late bound start e.before.state

private theorem intervalLoss_LateReplay.record {bound : Nat} {fork : Fork}
    {start : BeaconState preset fork} {source : BalanceSource}
    {limits : BeaconState preset fork → Except TransitionError (Nat × Nat)}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    {pre post : BalanceReplay preset fork}
    -- The replay `pre` keeps each withdrawable epoch of `start`, or sets it after `bound`.
    (prior : intervalLoss_LateReplay bound start pre)
    -- The action on the current state keeps each withdrawable epoch, or sets it after `bound`.
    (keeps : ∀ t, action pre.1 = .ok t → intervalLoss_Late bound pre.1 t)
    -- Recording the action gives the replay `post`.
    (ok : recordBalance source limits action pre = .ok post) :
    -- The replay `post` keeps each withdrawable epoch of `start`, or sets it after `bound`.
    intervalLoss_LateReplay bound start post := by
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨⟨credit, debit⟩, _, after, computed, rfl⟩ := ok
  refine ⟨prior.1.trans (keeps after computed), fun e member => ?_⟩
  rcases List.mem_append.mp member with old | added
  · exact prior.2 e old
  · obtain rfl := List.mem_singleton.mp added
    exact prior.1

private theorem intervalLoss_LateReplay.carry {bound : Nat} {fork : Fork}
    {start : BeaconState preset fork}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    {pre post : BalanceReplay preset fork} (prior : intervalLoss_LateReplay bound start pre)
    (keeps : ∀ t, action pre.1 = .ok t → intervalLoss_Late bound pre.1 t)
    (ok : carryBalance action pre = .ok post) : intervalLoss_LateReplay bound start post := by
  simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨after, computed, rfl⟩ := ok
  exact ⟨prior.1.trans (keeps after computed), prior.2⟩

private theorem intervalLoss_LateReplay.appended {bound : Nat} {fork : Fork}
    {start : BeaconState preset fork} {pre : BalanceReplay preset fork}
    {b : BeaconState preset fork} {event : BalanceEvent preset}
    (prior : intervalLoss_LateReplay bound start pre) (stepped : intervalLoss_Late bound pre.1 b)
    (before : event.before = ⟨fork, pre.1⟩) :
    intervalLoss_LateReplay bound start (b, pre.2 ++ [event]) := by
  refine ⟨prior.1.trans stepped, fun e member => ?_⟩
  rcases List.mem_append.mp member with old | added
  · exact prior.2 e old
  · obtain rfl := List.mem_singleton.mp added
    rw [before]
    exact prior.1

private theorem intervalLoss_LateReplay.rewards {bound : Nat} {fork : Fork}
    {start : BeaconState preset fork} {pre post : BalanceReplay preset fork}
    (prior : intervalLoss_LateReplay bound start pre)
    (ok : replayRewards (config := config) pre = .ok post) :
    intervalLoss_LateReplay bound start post :=
  replayRewards_induction (fun next => intervalLoss_LateReplay bound start next)
    (fun prior ok => prior.record (fun _ computed => .of_data (congrArg (·.data)
      (increaseBalance_validators (liftAccessor_ok.mp computed)))) ok)
    (fun _ prior ok => prior.record (fun _ computed => .of_data (congrArg (·.data)
      (decreaseBalance_validators (liftAccessor_ok.mp computed)))) ok) prior ok

/-- Applying the pending deposits keeps each withdrawable epoch of the registry. -/
private theorem intervalLoss_late_deposits {bound : Nat} {fork : Fork}
    {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} (ok : processPendingDeposits config checks s electra = .ok t) :
    intervalLoss_Late bound s t := by
  intro i v found
  exact ⟨v, processPendingDeposits_getElem? ok i v found, .inl rfl⟩

/-- The replay of an epoch keeps its sites, one replay stage at a time. -/
private theorem intervalLoss_sites_epoch {fork : Fork} {s : BeaconState preset fork}
    {post : BalanceReplay preset fork}
    -- The balance replay of the epoch processing of `s` gives `post`.
    (ok : epochBalanceReplay (config := config) (checks := checks) s = .ok post) :
    -- The replay has its site facts from `s`.
    intervalLoss_ReplaySites (config := config) (checks := checks) ⟨fork, s⟩ post ∧
      -- Each event records no withdrawal and no request, and its slashings are delayed.
      (∀ e ∈ post.2, intervalLoss_EpochEvent e) ∧
      -- From Electra, each withdrawable epoch of `s` stays in the replay, or is set after a bound.
      (.pectra ≤ fork → intervalLoss_LateReplay ((getCurrentEpoch s).toNat +
        -- The bound is the current epoch of `s` plus the seed lookahead and the withdrawal delay.
        preset.MAX_SEED_LOOKAHEAD.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) s
        post) := by
  refine (epochBalanceReplay_trace ok).transport
    (fun a b => intervalLoss_ReplaySites (config := config) (checks := checks) ⟨fork, s⟩ a ∧
        (∀ e ∈ a.2, intervalLoss_EpochEvent e) ∧
        (.pectra ≤ fork → intervalLoss_LateReplay ((getCurrentEpoch s).toNat +
          preset.MAX_SEED_LOOKAHEAD.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) s
          a) →
      intervalLoss_ReplaySites (config := config) (checks := checks) ⟨fork, s⟩ b ∧
        (∀ e ∈ b.2, intervalLoss_EpochEvent e) ∧
        (.pectra ≤ fork → intervalLoss_LateReplay ((getCurrentEpoch s).toNat +
          preset.MAX_SEED_LOOKAHEAD.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) s
          b))
    (fun _ => id) (fun one two held => two (one held)) ?_
      ⟨⟨.refl _, by simp, by simp⟩, by simp, fun _ => ⟨.refl _ _, by simp⟩⟩
  intro k member pre after step heldAll
  obtain ⟨heldSites, heldEvents, heldLate⟩ := heldAll
  have base : intervalLoss_ReplaySites (config := config) (checks := checks) ⟨fork, s⟩ after ∧
      ∀ e ∈ after.2, intervalLoss_EpochEvent e := by
    have held : intervalLoss_ReplaySites (config := config) (checks := checks) ⟨fork, s⟩ pre ∧
        ∀ e ∈ pre.2, intervalLoss_EpochEvent e := ⟨heldSites, heldEvents⟩
    have carried {action : BeaconState preset fork →
          Except TransitionError (BeaconState preset fork)}
        (preserves : ∀ s t, action s = .ok t → intervalLoss_SiteStep ⟨fork, s⟩ ⟨fork, t⟩)
        (ok : carryBalance action pre = .ok after) :=
      And.intro (intervalLoss_sites_carry preserves held.1 ok)
        (intervalLoss_carry_event _ held.2 ok)
    -- A stage that keeps the validators and forms a frame keeps the sites.
    have kept {k : EpochStage} {a b : BeaconState preset fork}
        (edge : EpochStage.Edge config checks k a b)
        (other : k ≠ .registry ∧ k ≠ .pendingDeposits ∧ k ≠ .effectiveBalances)
        (frame : Frame a b) : intervalLoss_SiteStep ⟨fork, a⟩ ⟨fork, b⟩ :=
      .of_frame (.of_data (congrArg (·.data) (edge.validators_eq other))) frame
    -- A pending stage appends one event between its input and its output.
    have appended {a b : BeaconState preset fork} {events : List (BalanceEvent preset)}
        (prior : intervalLoss_ReplaySites (config := config) (checks := checks) ⟨fork, s⟩
          (a, events))
        (epochs : ∀ e ∈ events, intervalLoss_EpochEvent e)
        (stepped : intervalLoss_SiteStep ⟨fork, a⟩ ⟨fork, b⟩) (event : BalanceEvent preset)
        (before : event.before = ⟨fork, a⟩) (endpoint : event.after = ⟨fork, b⟩)
        (source : event.source ≠ .slashings) (plain : intervalLoss_EpochEvent event) :
        intervalLoss_ReplaySites (config := config) (checks := checks) ⟨fork, s⟩
          (b, events ++ [event]) ∧ ∀ e ∈ events ++ [event], intervalLoss_EpochEvent e := by
      refine ⟨⟨prior.1.trans stepped, ?_,
        intervalLoss_count_record stepped.slashed _ prior.2.2 event before endpoint⟩, ?_⟩
      · intro e member
        rcases List.mem_append.mp member with old | added
        · obtain ⟨first, middle, last, kind⟩ := prior.2.1 e old
          exact ⟨first, middle, last.trans stepped, kind⟩
        · obtain rfl := List.mem_singleton.mp added
          rw [before, endpoint]
          exact ⟨prior.1, stepped, .refl _, fun h => False.elim (source h)⟩
      · intro e member
        rcases List.mem_append.mp member with old | added
        · exact epochs e old
        · rw [List.mem_singleton.mp added]
          exact plain
    cases k <;> simp only [epochReplayAction] at step
    case justification =>
      exact carried (fun _ _ ok => intervalLoss_sites_justification ok) step
    case inactivity =>
      split at step
      · rename_i altair
        exact carried (fun _ _ ok => kept (k := .inactivity)
          (by simp only [EpochStage.Edge, altair, ↓reduceDIte]; exact ok) ⟨nofun, nofun, nofun⟩
          (frame_processInactivityUpdates ok).toFrame) step
      · cases step; exact held
    case rewards => exact intervalLoss_sites_rewards held step
    case registry =>
      exact carried (fun _ _ ok => .of_frame
        (registryLifecycle_processRegistryUpdates ok) (frame_processRegistryUpdates ok).toFrame)
        step
    case slashings =>
      exact ⟨intervalLoss_sites_record (fun _ _ ok => kept (k := .slashings) ok
        ⟨nofun, nofun, nofun⟩ (frame_processSlashings ok).toFrame) held.1
        (fun _ _ credit debit limited ok _ => by
          simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at limited
          obtain ⟨_, _, rfl, _⟩ := limited
          exact .delayed ok) step,
        intervalLoss_record_event _ held.2
          (fun _ _ _ _ ok => by
            exact ⟨nofun, nofun, fun _ => ⟨_, _, _, rfl, rfl, ok⟩,
              ⟨nofun, nofun, nofun, nofun⟩, by simp⟩)
          step⟩
    case eth1Reset =>
      split at step
      · rename_i before
        exact carried (fun _ _ ok => kept (k := .eth1Reset)
          (by simp only [EpochStage.Edge, before, ↓reduceDIte]; exact ok) ⟨nofun, nofun, nofun⟩
          (frame_processEth1DataReset ok).toFrame) step
      · cases step; exact held
    case pendingDeposits =>
      split at step
      · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
        obtain ⟨deposited, depositOk, rfl⟩ := step
        exact appended held.1 held.2 (.of_frame (registryLifecycle_processPendingDeposits depositOk)
          (frame_processPendingDeposits depositOk).toFrame) _ rfl rfl nofun ⟨nofun, nofun, nofun,
          ⟨nofun, fun _ _ inside => intervalLoss_balance_le
            (processPendingDeposits_balanceNotLowered depositOk inside).2.1, nofun, nofun⟩,
          by simp⟩
      · cases step; exact held
    case pendingConsolidations =>
      split at step
      · rename_i electra
        simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
        obtain ⟨consolidated, consolidationOk, rfl⟩ := step
        exact appended held.1 held.2 (.of_frame
          (RegistryLifecycle.of_data (by
            rw [(processPendingConsolidations_kept consolidationOk).1]))
          (frame_processPendingConsolidations consolidationOk).toFrame) _ rfl rfl nofun
          ⟨nofun, nofun, nofun,
            ⟨nofun, nofun, fun _ => ⟨_, _, _, electra, rfl, rfl, consolidationOk⟩, nofun⟩,
            by simp⟩
      · cases step; exact held
    all_goals simp [EpochStage.prefixStages] at member
  refine ⟨base.1, base.2, fun electra => ?_⟩
  have lateHeld := heldLate electra
  have epoch : getCurrentEpoch s = getCurrentEpoch pre.1 := heldSites.1.epoch
  have keptLate {k : EpochStage} {a b : BeaconState preset fork}
      (edge : EpochStage.Edge config checks k a b)
      (other : k ≠ .registry ∧ k ≠ .pendingDeposits ∧ k ≠ .effectiveBalances) {bound : Nat} :
      intervalLoss_Late bound a b := .of_data (congrArg (·.data) (edge.validators_eq other))
  cases k <;> simp only [epochReplayAction] at step
  case justification =>
    exact lateHeld.carry (fun t ok => by
      obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok ok
      · exact .refl _ _
      · have rest := weighJustificationAndFinalization_frame weighed
        rw [← rest]
        exact .of_data rfl) step
  case inactivity =>
    split at step
    · rename_i altair
      exact lateHeld.carry (fun t ok => keptLate (k := .inactivity)
        (by simp only [EpochStage.Edge, altair, ↓reduceDIte]; exact ok) ⟨nofun, nofun, nofun⟩)
        step
    · cases step; exact lateHeld
  case rewards => exact lateHeld.rewards step
  case registry =>
    exact lateHeld.carry (fun t ok i v found => by
      by_cases far : v.exitEpoch = FAR_FUTURE_EPOCH
      · obtain ⟨w, read, kept | late⟩ :=
          processRegistryUpdates_withdrawableEpoch_of_unassigned_late electra ok i v found far
        · exact ⟨w, read, .inl kept⟩
        · rw [epoch]
          exact ⟨w, read, .inr late⟩
      · obtain ⟨w, read, same⟩ :=
          processRegistryUpdates_withdrawableEpoch_of_assigned electra ok i v found far
        exact ⟨w, read, .inl same⟩) step
  case slashings =>
    exact lateHeld.record (fun t ok => keptLate (k := .slashings) ok ⟨nofun, nofun, nofun⟩) step
  case eth1Reset =>
    split at step
    · rename_i before
      exact lateHeld.carry (fun t ok => keptLate (k := .eth1Reset)
        (by simp only [EpochStage.Edge, before, ↓reduceDIte]; exact ok) ⟨nofun, nofun, nofun⟩)
        step
    · cases step; exact lateHeld
  case pendingDeposits =>
    split at step
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
      obtain ⟨deposited, depositOk, rfl⟩ := step
      exact lateHeld.appended (intervalLoss_late_deposits depositOk) rfl
    · exact absurd electra ‹_›
  case pendingConsolidations =>
    split at step
    · rename_i electra
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
      obtain ⟨consolidated, consolidationOk, rfl⟩ := step
      exact lateHeld.appended (.of_data (by
        rw [(processPendingConsolidations_kept consolidationOk).1])) rfl
    · exact absurd electra ‹_›
  all_goals simp [EpochStage.prefixStages] at member

/-- The balance replay of an epoch records no withdrawals. -/
theorem epochBalanceReplay_no_withdrawals {fork : Fork} {s : BeaconState preset fork}
    {post : BalanceReplay preset fork}
    (ok : epochBalanceReplay (config := config) (checks := checks) s = .ok post) :
    ∀ e ∈ post.2, e.source ≠ .withdrawals :=
  fun e member => ((intervalLoss_sites_epoch ok).2.1 e member).1

private theorem intervalLoss_sites_block {fork : Fork} {s : BeaconState preset fork}
    (early : fork < .glamsterdam) (engine : ExecutionEngine preset fork)
    (block : BeaconBlock preset fork) {post : BalanceReplay preset fork}
    (ok : blockBalanceReplay (config := config) (checks := checks)
      early engine s block = .ok post) :
    intervalLoss_BlockSites (config := config) (checks := checks) s post := by
  unfold blockBalanceReplay at ok
  obtain ⟨headed, headerOk, ok⟩ := bind_ok_iff.mp ok
  have initial : intervalLoss_BlockSites (config := config) (checks := checks) s (s, []) :=
    ⟨⟨.refl _, by simp, by simp⟩, .of_data rfl, by simp⟩
  have header : processBlockHeader s block = .ok headed.1 := by
    have copy := headerOk
    simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at copy
    obtain ⟨_, computed, rfl⟩ := copy
    exact computed
  have headedSites := intervalLoss_block_carry (fun _ _ ok => ⟨.of_frame
    (registryLifecycle_processBlockHeader ok) (frame_processBlockHeader ok).toFrame,
    by obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok; exact .of_data rfl⟩)
    initial headerOk
  by_cases bellatrix : .bellatrix ≤ fork
  case' pos =>
    simp only [bellatrix, ↓reduceDIte] at ok
    obtain ⟨executed, executionOk, rest⟩ := bind_ok_iff.mp ok
    have executedSites := intervalLoss_block_record (fun _ _ ok => .of_frame
      (.of_data (congrArg (·.data) (processBlockExecution_validators ok)))
      (frame_processBlockExecution ok).toFrame)
      (fun _ _ ok => .of_data (congrArg (·.data) (processBlockExecution_validators ok)))
      (fun _ _ _ _ _ _ h => by cases h) headedSites
      (fun _ ok => by exact ⟨fun _ => ⟨block, engine, bellatrix, .inl ⟨early, header⟩, ok⟩, nofun,
        fun _ _ => ⟨nofun, nofun, nofun, nofun⟩⟩) executionOk
      (zeroCredit := by
        intro credit debit limited _
        split at limited
        · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at limited
          obtain ⟨_, _, zero, _⟩ := limited
          exact zero.symm
        · exact (Prod.mk.inj (Except.ok.inj limited)).1.symm)
    have executedSize : executed.1.validators.data.size = s.validators.data.size := by
      simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at executionOk
      obtain ⟨_, _, after, computed, rfl⟩ := executionOk
      exact (congrArg (·.data.size) (processBlockExecution_validators computed)).trans
        (sameSizes_processBlockHeader header).1
  case' neg =>
    simp only [bellatrix, ↓reduceDIte, pure, Except.pure, bind_ok_iff,
      Except.ok.injEq, exists_eq_left'] at ok
    have rest := ok
    have executedSites := headedSites
    have executedSize := (sameSizes_processBlockHeader header).1
  all_goals
    try simp only [bind_ok_iff] at rest
    obtain ⟨randao, randaoOk, voted, votedOk, expected, _, _, _,
      proposed, proposedOk, attested, attestedOk, rewarded, rewardedOk, deposited, depositOk,
      exited, exitOk, changed, changedOk, rest⟩ := rest
    have randaoSites := intervalLoss_block_carry (fun _ _ ok => ⟨.of_frame
      (registryLifecycle_processRandao ok) (frame_processRandao ok).toFrame, by
        obtain ⟨_, rfl⟩ := processRandao_eq ok
        exact .of_data rfl⟩) executedSites randaoOk
    have votedSites := intervalLoss_block_carry (fun _ _ ok => ⟨.of_frame
      (registryLifecycle_processEth1Data ok) (frame_processEth1Data ok).toFrame,
      .of_data (congrArg (·.validators.data) (processEth1Data_eq ok).2.2)⟩)
      randaoSites votedOk
    have votedSize : voted.1.validators.data.size = s.validators.data.size := by
      simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at votedOk randaoOk
      obtain ⟨_, randaoComputed, rfl⟩ := randaoOk
      obtain ⟨_, votedComputed, rfl⟩ := votedOk
      exact (sameSizes_processEth1Data votedComputed).1.trans
        ((sameSizes_processRandao randaoComputed).1.trans executedSize)
    have proposedSites := foldlM_ok_invariant
      (fun pre => intervalLoss_BlockSites (config := config) (checks := checks) s pre ∧
        pre.1.validators.data.size = s.validators.data.size)
      (fun _ _ _ h ok => ⟨intervalLoss_block_record (fun _ _ ok => .of_frame
        (registryLifecycle_processProposerSlashing ok) (frame_processProposerSlashing ok).toFrame)
        (fun _ _ ok => ⟨effectiveKept_proposerSlashing ok,
          fun _ => processProposerSlashing_validatorCap_mono ok⟩)
        (fun _ _ _ _ limited ok _ => .proposer ok limited) h.1
        (fun _ _ => by exact ⟨nofun, nofun, fun _ _ => ⟨nofun, nofun, nofun, nofun⟩⟩) ok
        (fun _ => ⟨h.2, fun _ computed => .inl ⟨_, computed⟩⟩), by
          simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
          obtain ⟨_, _, after, computed, rfl⟩ := ok
          exact (sameSizes_processProposerSlashing computed).1.trans h.2⟩)
      ⟨votedSites, votedSize⟩ proposedOk
    have attestedSites := foldlM_ok_invariant
      (fun pre => intervalLoss_BlockSites (config := config) (checks := checks) s pre ∧
        pre.1.validators.data.size = s.validators.data.size)
      (fun _ _ _ h ok => ⟨intervalLoss_block_record (fun _ _ ok => .of_frame
        (registryLifecycle_processAttesterSlashing ok) (frame_processAttesterSlashing ok).toFrame)
        (fun _ _ ok => ⟨effectiveKept_attesterSlashing ok,
          fun _ => processAttesterSlashing_validatorCap_mono ok⟩)
        (fun _ _ _ _ limited ok _ => .attester ok limited) h.1
        (fun _ _ => by exact ⟨nofun, nofun, fun _ _ => ⟨nofun, nofun, nofun, nofun⟩⟩) ok
        (fun _ => ⟨h.2, fun _ computed => .inr ⟨_, computed⟩⟩), by
          simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
          obtain ⟨_, _, after, computed, rfl⟩ := ok
          exact (sameSizes_processAttesterSlashing computed).1.trans h.2⟩)
      proposedSites attestedOk
    have rewardedSites := foldlM_ok_invariant
      (intervalLoss_BlockSites (config := config) (checks := checks) s)
      (fun _ _ _ h ok => intervalLoss_block_record (fun _ _ ok => .of_frame
        (registryLifecycle_processAttestation ok) (frame_processAttestation ok))
        (fun _ _ ok => .of_data (congrArg (·.data) (processAttestation_registry ok).1))
        (fun _ _ _ _ _ _ h => by cases h) h (fun _ ok => by exact ⟨nofun, nofun, fun _ _ =>
          ⟨fun _ i _ => intervalLoss_balance_le (balanceRises_processAttestation ok i), nofun,
            nofun, nofun⟩⟩) ok)
      attestedSites.1 rewardedOk
    have depositedSites := foldlM_ok_invariant
      (intervalLoss_BlockSites (config := config) (checks := checks) s)
      (fun _ _ _ h ok => intervalLoss_block_record (fun _ _ ok => .of_frame
        (registryLifecycle_processDeposit ok) (frame_processDeposit ok).toFrame)
        (fun _ _ ok => ⟨effectiveKept_processDeposit ok,
          fun _ => processDeposit_validatorCap_mono ok⟩)
        (fun _ _ _ _ _ _ h => by cases h) h (fun _ ok => by exact ⟨nofun, nofun, fun _ _ =>
          ⟨nofun, fun _ _ inside => intervalLoss_balance_le (balanceRises_processDeposit ok inside),
            nofun, nofun⟩⟩) ok)
      rewardedSites depositOk
    have exitedSites := intervalLoss_block_carry (fun _ _ ok =>
      intervalLoss_sites_fold _ (fun _ _ _ ok => ⟨.of_frame
        (registryLifecycle_processVoluntaryExit ok) (frame_processVoluntaryExit ok).toFrame,
        effectiveKept_voluntaryExit ok, fun _ => processVoluntaryExit_validatorCap_mono ok⟩)
        _ (by simpa only [← Array.foldlM_toList] using ok)) depositedSites exitOk
    have changedSites := intervalLoss_block_carry (fun _ _ ok => by
      unfold processBlsToExecutionChanges at ok
      exact intervalLoss_sites_fold _ (fun _ _ _ ok => ⟨.of_frame
        (registryLifecycle_processBlsToExecutionChange ok)
        (frame_processBlsToExecutionChange ok).toFrame,
        effectiveKept_blsChange ok, fun _ => processBlsToExecutionChange_validatorCap_mono ok⟩)
        _ (by simpa only [← Array.foldlM_toList] using ok)) exitedSites changedOk
    by_cases electra : .pectra ≤ fork
    case' pos =>
      simp only [electra, ↓reduceDIte, bind_ok_iff] at rest
      obtain ⟨deposits, depositRequestOk, withdrawals, withdrawalOk,
        requested, consolidations, rest⟩ := rest
      have depositsSites := intervalLoss_block_carry (fun _ _ ok =>
        intervalLoss_sites_fold _ (fun _ _ _ ok => ⟨.of_frame
          (registryLifecycle_processDepositRequest ok) (frame_processDepositRequest ok).toFrame,
          .of_data (congrArg (·.data) (validators_processDepositRequest ok))⟩)
          _ (by simpa only [← Array.foldlM_toList] using ok)) changedSites depositRequestOk
      have withdrawalsSites := intervalLoss_block_carry (fun _ _ ok =>
        intervalLoss_sites_fold _ (fun _ _ _ ok => ⟨.of_frame
          (registryLifecycle_processWithdrawalRequest ok)
          (frame_processWithdrawalRequest ok).toFrame,
          effectiveKept_withdrawalRequest ok,
          fun _ => processWithdrawalRequest_validatorCap_mono ok⟩)
          _ (by simpa only [← Array.foldlM_toList] using ok)) depositsSites withdrawalOk
      have requestedSites := foldlM_ok_invariant
        (intervalLoss_BlockSites (config := config) (checks := checks) s)
        (fun _ request _ h ok => intervalLoss_block_record (fun _ _ ok => .of_frame
          (registryLifecycle_processConsolidationRequest ok)
          (frame_processConsolidationRequest ok).toFrame)
          (fun _ _ ok => ⟨effectiveKept_consolidationRequest ok,
            fun compounding => processConsolidationRequest_validatorCap_mono compounding ok⟩)
          (fun _ _ _ _ _ _ h => by cases h) h
          (fun _ ok => by exact ⟨nofun, fun _ => ⟨electra, request, ok⟩,
            fun _ _ => ⟨nofun, nofun, nofun, nofun⟩⟩) ok
          (zeroCredit := by
            intro credit debit limited _
            exact (Prod.mk.inj (Except.ok.inj limited)).1.symm))
          withdrawalsSites consolidations
    case' neg =>
      simp only [electra, ↓reduceDIte, pure, Except.pure, bind_ok_iff,
        Except.ok.injEq, exists_eq_left'] at rest
      have requestedSites := changedSites
    all_goals
      split at rest
      · exact intervalLoss_block_record (fun _ _ ok => .of_frame
          (by obtain ⟨_, rfl⟩ := processSyncAggregate_eq ok; exact .of_data rfl)
          (frame_processSyncAggregate ok).toFrame)
          (fun _ _ ok => by obtain ⟨_, rfl⟩ := processSyncAggregate_eq ok; exact .of_data rfl)
          (fun _ _ _ _ _ _ h => by cases h) requestedSites
          (fun _ _ => by exact ⟨nofun, nofun, fun _ _ => ⟨nofun, nofun, nofun, nofun⟩⟩) rest
      · cases rest; exact requestedSites

/-- The payload of the parent keeps the sites, the effective balances, the caps and the size. -/
private theorem intervalLoss_parent_step {fork : Fork} {s t : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks s gloas body = .ok t) :
    (intervalLoss_SiteStep ⟨fork, s⟩ ⟨fork, t⟩ ∧ intervalLoss_KeepStep s t) ∧
      t.validators.data.size = s.validators.data.size :=
  processParentExecutionPayload_step_of (fun a b =>
      (intervalLoss_SiteStep ⟨fork, a⟩ ⟨fork, b⟩ ∧ intervalLoss_KeepStep a b) ∧
        b.validators.data.size = a.validators.data.size)
    (fun _ => ⟨⟨.refl _, .of_data rfl⟩, rfl⟩)
    (fun one two => ⟨⟨one.1.1.trans two.1.1, one.1.2.trans two.1.2 one.1.1.lifecycle.size_le⟩,
      two.2.trans one.2⟩)
    (fun frame same => ⟨⟨.of_frame (.of_data (congrArg (·.data) same)) frame.toFrame,
      .of_data (congrArg (·.data) same)⟩, congrArg (·.data.size) same⟩)
    (fun ok => ⟨⟨.of_frame (registryLifecycle_processWithdrawalRequest ok)
      (frame_processWithdrawalRequest ok).toFrame, effectiveKept_withdrawalRequest ok,
      fun _ => processWithdrawalRequest_validatorCap_mono ok⟩,
      (sameSizes_processWithdrawalRequest ok).1⟩)
    (fun ok => ⟨⟨.of_frame (registryLifecycle_processConsolidationRequest ok)
      (frame_processConsolidationRequest ok).toFrame, effectiveKept_consolidationRequest ok,
      fun compounding => processConsolidationRequest_validatorCap_mono compounding ok⟩,
      (sameSizes_processConsolidationRequest ok).1⟩)
    (fun ok => ⟨⟨.of_frame (registryLifecycle_processVoluntaryExitRequest ok)
      (frame_processVoluntaryExitRequest ok).toFrame, effectiveKept_voluntaryExitRequest ok,
      fun _ => processVoluntaryExitRequest_validatorCap_mono ok⟩,
      (sameSizes_processVoluntaryExitRequest ok).1⟩) ok

/-- From Gloas, the replay of the payload of the parent keeps the sites of a block.

Each consolidation request of the parent records its own event. -/
private theorem intervalLoss_sites_parent {fork : Fork} {start : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    {pre post : BalanceReplay preset fork}
    (prior : intervalLoss_BlockSites (config := config) (checks := checks) start pre)
    (ok : parentBalanceReplay (config := config) (checks := checks) gloas body pre = .ok post) :
    intervalLoss_BlockSites (config := config) (checks := checks) start post := by
  -- A step that keeps the registry and forms a block frame keeps the sites.
  have keep {a b : BeaconState preset fork} (frame : BlockFrame a b)
      (same : b.validators = a.validators) :
      intervalLoss_SiteStep ⟨fork, a⟩ ⟨fork, b⟩ ∧ intervalLoss_KeepStep a b :=
    ⟨.of_frame (.of_data (congrArg (·.data) same)) frame.toFrame,
      .of_data (congrArg (·.data) same)⟩
  unfold parentBalanceReplay at ok
  obtain ⟨parented, parentedOk, ok⟩ := bind_ok_iff.mp ok
  dsimp only at ok
  split at ok
  · cases ok
    exact intervalLoss_block_carry
      (action := (processParentExecutionPayload config checks · gloas body))
      (fun _ _ ok => (intervalLoss_parent_step ok).1) prior
      (by simp only [carryBalance, parentedOk, bind, Except.bind, pure, Except.pure])
  obtain ⟨carried, carriedOk, rest⟩ := bind_ok_iff.mp ok
  obtain ⟨recorded, recordedOk, last⟩ := bind_ok_iff.mp rest
  -- The payment of the builder, the deposit requests and the withdrawal requests record nothing.
  have carriedSites := intervalLoss_block_carry (fun a b step => by
      simp only [bind_ok_iff] at step
      obtain ⟨settled, settledOk, deposited, depositsOk, withdrawalsOk⟩ := step
      have one := keep (frame_settleParentPayment settledOk)
        (by rw [settleParentPayment_eq settledOk])
      have two := intervalLoss_sites_fold _ (fun _ _ _ ok =>
        keep (frame_processDepositRequest ok) (validators_processDepositRequest ok)) _ depositsOk
      have three := intervalLoss_sites_fold _ (fun _ _ _ ok => ⟨.of_frame
          (registryLifecycle_processWithdrawalRequest ok)
          (frame_processWithdrawalRequest ok).toFrame,
          effectiveKept_withdrawalRequest ok,
          fun _ => processWithdrawalRequest_validatorCap_mono ok⟩) _ withdrawalsOk
      have tail := two.1.trans three.1
      have tailKeep := two.2.trans three.2 two.1.lifecycle.size_le
      exact ⟨one.1.trans tail, one.2.trans tailKeep one.1.lifecycle.size_le⟩)
    prior carriedOk
  -- Each consolidation request records its own event.
  have recordedSites := foldlM_ok_invariant (b := carried) (b' := recorded)
    (intervalLoss_BlockSites (config := config) (checks := checks) start)
    (fun _ request _ h ok => intervalLoss_block_record (fun _ _ ok => .of_frame
      (registryLifecycle_processConsolidationRequest ok)
      (frame_processConsolidationRequest ok).toFrame)
      (fun _ _ ok => ⟨effectiveKept_consolidationRequest ok,
        fun compounding => processConsolidationRequest_validatorCap_mono compounding ok⟩)
      (fun _ _ _ _ _ _ h => by cases h) h
      (fun _ ok => by exact ⟨nofun, fun _ => ⟨_, request, ok⟩,
        fun _ _ => ⟨nofun, nofun, nofun, nofun⟩⟩) ok
      (zeroCredit := by
        intro credit debit limited _
        exact (Prod.mk.inj (Except.ok.inj limited)).1.symm))
    carriedSites recordedOk
  -- The requests of builders and the record of the payload keep the registry.
  refine intervalLoss_block_carry (fun a b step => ?_) recordedSites last
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
  obtain ⟨builderDeposited, buildersOk, exited, exitsOk, registered, registeredOk,
    requested, requestedOk, bits, -, recordedState⟩ := step
  have one := intervalLoss_sites_fold _ (fun _ _ _ ok => keep
    (frame_processBuilderDepositRequest ok)
    (by obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok; rfl)) _ buildersOk
  have two := intervalLoss_sites_fold _ (fun _ _ _ ok => keep
    (frame_processBuilderExitRequest ok)
    (by obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok; rfl)) _ exitsOk
  -- The PQ registrations write only their own lists.
  have pq := keep (a := exited) (b := registered)
    (by
      obtain ⟨_, _, rfl⟩ := processParentPqRegistrations_eq registeredOk
      exact BlockFrame.of_validators ⟨rfl, rfl⟩ (pqRegistrations := fun _ =>
        processParentPqRegistrations_distinct registeredOk))
    (by obtain ⟨_, _, rfl⟩ := processParentPqRegistrations_eq registeredOk; rfl)
  -- Each voluntary exit request starts an exit, as a withdrawal request does.
  have exits := processParentVoluntaryExits_rel (fun a b : BeaconState preset fork =>
      intervalLoss_SiteStep ⟨fork, a⟩ ⟨fork, b⟩ ∧ intervalLoss_KeepStep a b)
    (fun _ => ⟨.refl _, .of_data rfl⟩)
    (fun one two => ⟨one.1.trans two.1, one.2.trans two.2 one.1.lifecycle.size_le⟩)
    (fun ok => ⟨.of_frame (registryLifecycle_processVoluntaryExitRequest ok)
      (frame_processVoluntaryExitRequest ok).toFrame, effectiveKept_voluntaryExitRequest ok,
      fun _ => processVoluntaryExitRequest_validatorCap_mono ok⟩) requestedOk
  have three := keep (a := requested) (b := b)
    (by subst recordedState; exact BlockFrame.of_validators ⟨rfl, rfl⟩)
    (by subst recordedState; rfl)
  have last := pq.1.trans (exits.1.trans three.1)
  have lastKeep := pq.2.trans (exits.2.trans three.2 exits.1.lifecycle.size_le)
    pq.1.lifecycle.size_le
  have middle := two.1.trans last
  have middleKeep := two.2.trans lastKeep two.1.lifecycle.size_le
  exact ⟨one.1.trans middle, one.2.trans middleKeep one.1.lifecycle.size_le⟩

private theorem intervalLoss_sites_block_gloas {fork : Fork} {s : BeaconState preset fork}
    (gloas : .glamsterdam ≤ fork) (engine : ExecutionEngine preset fork)
    (block : BeaconBlock preset fork) {post : BalanceReplay preset fork}
    (ok : gloasBlockBalanceReplay (config := config) (checks := checks)
      gloas engine s block = .ok post) :
    intervalLoss_BlockSites (config := config) (checks := checks) s post := by
  simp only [gloasBlockBalanceReplay, bind_ok_iff] at ok
  obtain ⟨paid, paidOk, headed, headedOk, executed, executedOk, randao, randaoOk, voted,
    votedOk, proposed, proposedOk, attested, attestedOk, rewarded, rewardedOk, exited, exitOk,
    changed, changedOk, witnessed, witnessedOk, syncOk⟩ := ok
  have initial : intervalLoss_BlockSites (config := config) (checks := checks) s (s, []) :=
    ⟨⟨.refl _, by simp, by simp⟩, .of_data rfl, by simp⟩
  have parent : processParentExecutionPayload config checks s gloas block.body = .ok paid.1 :=
    parentBalanceReplay_parent paidOk
  have paidSites := intervalLoss_sites_parent initial paidOk
  have header : processBlockHeader paid.1 block = .ok headed.1 := by
    have copy := headedOk
    simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at copy
    obtain ⟨_, computed, rfl⟩ := copy
    exact computed
  have headedSites := intervalLoss_block_carry (fun _ _ ok => ⟨.of_frame
    (registryLifecycle_processBlockHeader ok) (frame_processBlockHeader ok).toFrame,
    by obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok; exact .of_data rfl⟩)
    paidSites headedOk
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) gloas
  have executedSites := intervalLoss_block_record (fun _ _ ok => .of_frame
    (.of_data (congrArg (·.data) (processBlockExecution_validators ok)))
    (frame_processBlockExecution ok).toFrame)
    (fun _ _ ok => .of_data (congrArg (·.data) (processBlockExecution_validators ok)))
    (fun _ _ _ _ _ _ h => by cases h) headedSites
    (fun _ ok => by exact ⟨fun _ => ⟨block, engine, bellatrix,
      .inr ⟨gloas, paid.1, parent, header⟩, ok⟩, nofun,
      fun _ _ => ⟨nofun, nofun, nofun, nofun⟩⟩) executedOk
    (zeroCredit := by
      intro credit debit limited _
      simp only [gloasWithdrawalLimits] at limited
      split at limited
      · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at limited
        obtain ⟨_, _, zero, _⟩ := limited
        exact zero.symm
      · exact (Prod.mk.inj (Except.ok.inj limited)).1.symm)
  have executedSize : executed.1.validators.data.size = s.validators.data.size := by
    have copy := executedOk
    simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at copy
    obtain ⟨_, _, after, computed, rfl⟩ := copy
    exact (congrArg (·.data.size) (processBlockExecution_validators computed)).trans
      ((sameSizes_processBlockHeader header).1.trans (intervalLoss_parent_step parent).2)
  have randaoSites := intervalLoss_block_carry (fun _ _ ok => ⟨.of_frame
    (registryLifecycle_processRandao ok) (frame_processRandao ok).toFrame, by
      obtain ⟨_, rfl⟩ := processRandao_eq ok
      exact .of_data rfl⟩) executedSites randaoOk
  have randaoSize : randao.1.validators.data.size = s.validators.data.size := by
    simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at randaoOk
    obtain ⟨_, randaoComputed, rfl⟩ := randaoOk
    exact (sameSizes_processRandao randaoComputed).1.trans executedSize
  -- The vote runs only before Heze.
  obtain ⟨votedSites, votedSize⟩ : intervalLoss_BlockSites (config := config) (checks := checks)
      s voted ∧ voted.1.validators.data.size = s.validators.data.size := by
    split at votedOk
    · refine ⟨intervalLoss_block_carry (fun _ _ ok => ⟨.of_frame
        (registryLifecycle_processEth1Data ok) (frame_processEth1Data ok).toFrame,
        .of_data (congrArg (·.validators.data) (processEth1Data_eq ok).2.2)⟩)
        randaoSites votedOk, ?_⟩
      simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at votedOk
      obtain ⟨_, votedComputed, rfl⟩ := votedOk
      exact (sameSizes_processEth1Data votedComputed).1.trans randaoSize
    · simp only [pure, Except.pure, Except.ok.injEq] at votedOk
      subst votedOk
      exact ⟨randaoSites, randaoSize⟩
  have proposedSites := foldlM_ok_invariant
    (fun pre => intervalLoss_BlockSites (config := config) (checks := checks) s pre ∧
      pre.1.validators.data.size = s.validators.data.size)
    (fun _ _ _ h ok => ⟨intervalLoss_block_record (fun _ _ ok => .of_frame
      (registryLifecycle_processProposerSlashing ok) (frame_processProposerSlashing ok).toFrame)
      (fun _ _ ok => ⟨effectiveKept_proposerSlashing ok,
        fun _ => processProposerSlashing_validatorCap_mono ok⟩)
      (fun _ _ _ _ limited ok _ => .proposer ok limited) h.1
      (fun _ _ => by exact ⟨nofun, nofun, fun _ _ => ⟨nofun, nofun, nofun, nofun⟩⟩) ok
      (fun _ => ⟨h.2, fun _ computed => .inl ⟨_, computed⟩⟩), by
        simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
        obtain ⟨_, _, after, computed, rfl⟩ := ok
        exact (sameSizes_processProposerSlashing computed).1.trans h.2⟩)
    ⟨votedSites, votedSize⟩ proposedOk
  have attestedSites := foldlM_ok_invariant
    (fun pre => intervalLoss_BlockSites (config := config) (checks := checks) s pre ∧
      pre.1.validators.data.size = s.validators.data.size)
    (fun _ _ _ h ok => ⟨intervalLoss_block_record (fun _ _ ok => .of_frame
      (registryLifecycle_processAttesterSlashing ok) (frame_processAttesterSlashing ok).toFrame)
      (fun _ _ ok => ⟨effectiveKept_attesterSlashing ok,
        fun _ => processAttesterSlashing_validatorCap_mono ok⟩)
      (fun _ _ _ _ limited ok _ => .attester ok limited) h.1
      (fun _ _ => by exact ⟨nofun, nofun, fun _ _ => ⟨nofun, nofun, nofun, nofun⟩⟩) ok
      (fun _ => ⟨h.2, fun _ computed => .inr ⟨_, computed⟩⟩), by
        simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
        obtain ⟨_, _, after, computed, rfl⟩ := ok
        exact (sameSizes_processAttesterSlashing computed).1.trans h.2⟩)
    proposedSites attestedOk
  have rewardedSites := foldlM_ok_invariant
    (intervalLoss_BlockSites (config := config) (checks := checks) s)
    (fun _ _ _ h ok => intervalLoss_block_record (fun _ _ ok => .of_frame
      (registryLifecycle_processAttestation ok) (frame_processAttestation ok))
      (fun _ _ ok => .of_data (congrArg (·.data) (processAttestation_registry ok).1))
      (fun _ _ _ _ _ _ h => by cases h) h (fun _ ok => by exact ⟨nofun, nofun, fun _ _ =>
        ⟨fun _ i _ => intervalLoss_balance_le (balanceRises_processAttestation ok i), nofun,
          nofun, nofun⟩⟩) ok)
    attestedSites.1 rewardedOk
  have exitedSites := intervalLoss_block_carry (fun _ _ ok =>
    intervalLoss_sites_fold _ (fun _ _ _ ok => ⟨.of_frame
      (registryLifecycle_processVoluntaryExit ok) (frame_processVoluntaryExit ok).toFrame,
      effectiveKept_voluntaryExit ok, fun _ => processVoluntaryExit_validatorCap_mono ok⟩)
      _ (by simpa only [← Array.foldlM_toList] using ok)) rewardedSites exitOk
  have changedSites := intervalLoss_block_carry (fun _ _ ok => by
    unfold processBlsToExecutionChanges at ok
    exact intervalLoss_sites_fold _ (fun _ _ _ ok => ⟨.of_frame
      (registryLifecycle_processBlsToExecutionChange ok)
      (frame_processBlsToExecutionChange ok).toFrame,
      effectiveKept_blsChange ok, fun _ => processBlsToExecutionChange_validatorCap_mono ok⟩)
      _ (by simpa only [← Array.foldlM_toList] using ok)) exitedSites changedOk
  -- A payload attestation changes nothing in the state.
  have witnessedSites := intervalLoss_block_carry (fun a b ok => by
    have same : b = a := foldlM_ok_rel (fun a b : BeaconState preset fork => b = a)
      (fun _ => rfl) (fun one two => two.trans one)
      (fun _ _ _ ok => processPayloadAttestation_eq ok)
      (by simpa only [← Array.foldlM_toList] using ok)
    subst same
    exact ⟨.refl _, .of_data rfl⟩) changedSites witnessedOk
  -- PQ has no sync aggregate.
  split at syncOk
  · exact intervalLoss_block_record (fun _ _ ok => .of_frame
      (by obtain ⟨_, rfl⟩ := processSyncAggregate_eq ok; exact .of_data rfl)
      (frame_processSyncAggregate ok).toFrame)
      (fun _ _ ok => by obtain ⟨_, rfl⟩ := processSyncAggregate_eq ok; exact .of_data rfl)
      (fun _ _ _ _ _ _ h => by cases h) witnessedSites
      (fun _ _ => by exact ⟨nofun, nofun, fun _ _ => ⟨nofun, nofun, nofun, nofun⟩⟩) syncOk
  · cases syncOk
    exact witnessedSites

private theorem intervalLoss_sites_upgradeNext {s : ForkedBeaconState preset}
    {t : { t : ForkedBeaconState preset // s.fork < t.fork }}
    (ok : upgradeNext config checks s = .ok t) (early : t.val.fork < .pq) :
    intervalLoss_SiteStep s t.val := by
  have frame := upgradeFrame_upgradeNext ok
  refine ⟨registryLifecycle_upgradeNext ok early, ?_, frame.balancesMatch, frame.exitsOrdered,
    Nat.le_of_lt t.property, .of_upgradeFrame frame⟩
  simp [getCurrentEpoch, frame.slot]

private theorem intervalLoss_sites_upgrades {s t : ForkedBeaconState preset}
    -- The fork upgrades due at `s` give `t`.
    (ok : processUpgrades config checks s = .ok t) (within : PqUncrossed s.fork t.fork) :
    -- The balance replay of the upgrades gives some events.
    ∃ events, upgradeBalanceReplay (config := config) (checks := checks) s = .ok events ∧
      -- Each event keeps those facts from `s` to its start, across it and to `t`.
      intervalLoss_SiteStep s t ∧ (∀ e ∈ events, intervalLoss_SiteStep s e.before ∧
        intervalLoss_SiteStep e.before e.after ∧ intervalLoss_SiteStep e.after t ∧
        -- Each event starts at Deneb and ends at Electra or later.
        e.source = .crossing ∧ e.before.fork = .dencun ∧ .pectra ≤ e.after.fork ∧
          -- Each event has a credit limit of 0.
          e.creditLimit = 0) ∧
      -- No event slashes a validator.
      (∀ i : Nat, (events.countP fun e =>
        !(e.before.state.validators.data[i]?.map (·.slashed)).getD true &&
          (e.after.state.validators.data[i]?.map (·.slashed)).getD false) = 0) ∧
      -- Each slashed flag of `t` is that of `s`, and the same positions are filled.
      ∀ i : Nat, t.state.validators.data[i]?.map (·.slashed) =
        s.state.validators.data[i]?.map (·.slashed) := by
  fun_induction processUpgrades config checks s generalizing t with
  | case1 s due ih =>
    obtain ⟨next, nextOk, restOk⟩ := bind_ok_iff.mp ok
    have finalEarly : t.fork < .pq :=
      within.resolve_right (Nat.not_le_of_lt (fork_lt_pq_of_upgradeNext nextOk))
    obtain ⟨events, replay, last, sites, counts, flags⟩ := ih next restOk (.inl finalEarly)
    have first := intervalLoss_sites_upgradeNext nextOk
      (Nat.lt_of_le_of_lt (processUpgrades_fork_le restOk) finalEarly)
    have finalFlags : ∀ i : Nat, t.state.validators.data[i]?.map (·.slashed) =
        s.state.validators.data[i]?.map (·.slashed) :=
      fun i => (flags i).trans ((upgradeFrame_upgradeNext nextOk).slashed i)
    rw [upgradeBalanceReplay]
    simp only [due, ↓reduceIte, nextOk, bind, Except.bind, replay]
    split
    · rename_i dencun
      split
      · rename_i electra
        refine ⟨_, rfl, first.trans last, ?_, ?_, finalFlags⟩
        case refine_2 =>
          intro i
          have same := (upgradeFrame_upgradeNext nextOk).slashed i
          cases a : s.state.validators.data[i]? <;>
            cases b : next.val.state.validators.data[i]? <;>
            simp_all [slashedFlagAt]
        intro e member
        rcases List.mem_cons.mp member with rfl | member
        · exact ⟨.refl _, first, last, rfl, dencun, electra, rfl⟩
        · obtain ⟨a, b, c, source⟩ := sites e member
          exact ⟨first.trans a, b, c, source⟩
      · refine ⟨_, rfl, first.trans last, ?_, counts, finalFlags⟩
        intro e member
        obtain ⟨a, b, c, source⟩ := sites e member
        exact ⟨first.trans a, b, c, source⟩
    · refine ⟨_, rfl, first.trans last, ?_, counts, finalFlags⟩
      intro e member
      obtain ⟨a, b, c, source⟩ := sites e member
      exact ⟨first.trans a, b, c, source⟩
  | case2 s due =>
    cases ok
    refine ⟨[], ?_, .refl _, by simp, by simp, fun _ => rfl⟩
    rw [upgradeBalanceReplay]
    simp [due, pure, Except.pure]

private def intervalLoss_EventBetween {config : Config} {checks : SignatureChecks}
    (x y : ForkedBeaconState preset)
    (e : BalanceEvent preset) : Prop :=
  RegistryLifecycle x.state e.before.state ∧
    RegistryLifecycle e.before.state e.after.state ∧
    RegistryLifecycle e.after.state y.state ∧ ExitsOrdered e.before.state ∧
    BalancesMatch e.after.state ∧
    (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch e.before.state).toNat ∧
    (getCurrentEpoch e.before.state).toNat ≤ (getCurrentEpoch y.state).toNat ∧
    SlashedPersistence e.before.state e.after.state ∧ SlashedPersistence e.after.state y.state ∧
    (e.source = .slashings →
      intervalLoss_SlashingSite config checks e.before e.after e.creditLimit) ∧
    e.before.fork ≤ y.fork ∧
    ((e.source = .crossing ∧ e.before.fork = .dencun ∧ .pectra ≤ e.after.fork ∧
        e.creditLimit = 0) ∨
      intervalLoss_BlockEvent (config := config) (checks := checks) x.state e ∨
      intervalLoss_EpochEvent e) ∧ SlashedPersistence x.state e.before.state ∧
    (e.source = .consolidations →
      (getCurrentEpoch e.before.state).toNat < (getCurrentEpoch y.state).toNat) ∧
    (e.source = .crossing → x.fork < .pectra ∧ .pectra ≤ y.fork) ∧
    x.fork ≤ e.before.fork ∧
    (e.source = .consolidations →
      intervalLoss_Late ((getCurrentEpoch e.before.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat +
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) x.state e.before.state)

private theorem intervalLoss_sites_between {x y : ForkedBeaconState preset}
    {e : BalanceEvent preset}
    -- The step facts hold from `x` to the start of the event.
    (first : intervalLoss_SiteStep x e.before)
    -- The step facts hold across the event.
    (middle : intervalLoss_SiteStep e.before e.after)
    -- The step facts hold from the end of the event to `y`.
    (last : intervalLoss_SiteStep e.after y)
    -- The registry and the balances of `x` have one entry for each validator.
    (matched : BalancesMatch x.state)
    -- Each validator of `x` may withdraw no earlier than it exits.
    (ordered : ExitsOrdered x.state)
    -- A slashing event, with its credit limit, is one of the slashing sites.
    (source : e.source = .slashings →
      intervalLoss_SlashingSite config checks e.before e.after e.creditLimit)
    -- The event is an event of a block that starts at `x`.
    (kind : intervalLoss_BlockEvent (config := config) (checks := checks) x.state e) :
    -- The event lies between `x` and `y`: its registry, epochs, slashed flags and forks fit.
    intervalLoss_EventBetween (config := config) (checks := checks) x y e := by
  refine ⟨first.lifecycle, middle.lifecycle, last.lifecycle, first.ordered ordered,
    middle.matched (first.matched matched), ?_, ?_, middle.slashed,
    last.slashed, source, Nat.le_trans middle.fork_le last.fork_le, .inr (.inl kind),
    first.slashed, ?_, ?_, first.fork_le, ?_⟩
  · rw [first.epoch]
  · rw [middle.epoch, last.epoch]
  · obtain ⟨_, _, _, _, _, _, _, _, _, notPending, _⟩ := kind
    exact fun pending => False.elim (notPending pending)
  · obtain ⟨_, _, _, _, _, _, _, plain, _⟩ := kind
    exact fun crossing => False.elim (plain.2.2.2 crossing)
  · obtain ⟨_, _, _, _, _, _, _, _, _, notPending, _⟩ := kind
    exact fun pending => False.elim (notPending pending)

/-- At every fork, the replay of a block keeps its sites. -/
private theorem intervalLoss_block_sites {fork : Fork} {start after : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    {due : upgradeDue config ⟨fork, start⟩ = false}
    {ok : applySignedBlock config checks engine start signed true = .ok after}
    {events : List (BalanceEvent preset)}
    (replayed : (Step.block engine signed due ok).balanceEvents = .ok events) :
    intervalLoss_BlockSites (config := config) (checks := checks) start (after, events) := by
  by_cases pre : fork < .glamsterdam
  · obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    obtain ⟨recorded, replay⟩ := blockBalanceReplay_result _ _ pre engine signed.message
      run.processedOk
    simp only [Step.balanceEvents, pre, ↓reduceDIte, replay, bind, Except.bind,
      pure, Except.pure, Except.ok.injEq] at replayed
    subst replayed
    exact intervalLoss_sites_block pre engine signed.message replay
  · have gloas : .glamsterdam ≤ fork := Nat.le_of_not_lt pre
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    obtain ⟨recorded, replay⟩ := gloasBlockBalanceReplay_result _ _ gloas engine
      signed.message run.processedOk
    simp only [Step.balanceEvents, pre, ↓reduceDIte, replay, bind,
      Except.bind, pure, Except.pure, Except.ok.injEq] at replayed
    subst replayed
    exact intervalLoss_sites_block_gloas gloas engine signed.message replay

private theorem intervalLoss_step_sites {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (within : PqUncrossed x.fork y.fork) (holds : Invariant x.state)
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events) :
    (∀ e ∈ events, intervalLoss_EventBetween (config := config) (checks := checks) x y e) ∧
    ∀ i : Nat, (events.countP fun e =>
      !(e.before.state.validators.data[i]?.map (·.slashed)).getD true &&
        (e.after.state.validators.data[i]?.map (·.slashed)).getD false) ≤ 1 := by
  have matched := holds.balancesMatch
  have ordered := holds.exitsOrdered
  cases step with
  | @block fork start after engine signed due ok =>
    -- Before Gloas and from Gloas, the replay of the block keeps its sites.
    have sites := intervalLoss_block_sites replayed
    refine ⟨?_, fun i => Nat.le_trans (sites.1.2.2 i) (by split <;> omega)⟩
    intro e member
    obtain ⟨first, middle, last, source⟩ := sites.1.2.1 e member
    exact intervalLoss_sites_between first middle last matched ordered source
      (sites.2.2 e member)
  | slot ok =>
    obtain ⟨advanced, cached, crossings, advanceOk, upgrades, cachedOk, crossingOk, split⟩ :=
      Step.balanceEvents_slot_any_fork ok replayed
    obtain ⟨sited, sitedOk, crossingStep, crossingSites, crossingCounts, upgradeFlags⟩ :=
      intervalLoss_sites_upgrades upgrades within
    obtain rfl : crossings = sited := Except.ok.inj (crossingOk.symm.trans sitedOk)
    obtain ⟨_, cachedEq⟩ := processSlot_ok cachedOk
    have cachedStep : intervalLoss_SiteStep x ⟨x.fork, cached⟩ := by
      rw [cachedEq]
      exact ⟨.of_data rfl, rfl, id, id, Nat.le_refl _, .of_data rfl⟩
    have advanceLife := registryLifecycle_advanceSlot advanceOk
    have advanceEpoch := UInt64.le_iff_toNat_le.mp (Step.slot ok).chainStep.currentEpoch_le
    have advancedHolds := (advanceSlot_invariant holds advanceOk).1
    have advancedSlashed : SlashedPersistence x.state advanced := by
      intro i v found flag
      obtain ⟨w, read, marked⟩ := (Step.slot ok).slashedPersistence i v found flag
      have same := upgradeFlags i
      rw [read] at same
      obtain ⟨z, located, slashed⟩ := Option.map_eq_some_iff.mp same.symm
      exact ⟨z, located, slashed.trans marked⟩
    have crossingBound : ∀ e ∈ crossings,
        intervalLoss_EventBetween (config := config) (checks := checks) x y e := by
      intro e member
      obtain ⟨first, middle, last, source⟩ := crossingSites e member
      refine ⟨advanceLife.trans first.lifecycle, middle.lifecycle, last.lifecycle,
        ?_, ?_, ?_, ?_, middle.slashed, last.slashed, (fun h => by rw [source.1] at h; cases h),
        Nat.le_trans middle.fork_le last.fork_le, .inl source,
        advancedSlashed.trans first.slashed,
        (fun pending => by rw [source.1] at pending; cases pending), ?_, first.fork_le,
        (fun h => by rw [source.1] at h; cases h)⟩
      · exact first.ordered advancedHolds.exitsOrdered
      · exact middle.matched (first.matched advancedHolds.balancesMatch)
      · rw [middle.epoch, last.epoch]
        exact advanceEpoch
      · rw [middle.epoch, last.epoch]
      · intro _
        exact ⟨Nat.lt_of_le_of_lt first.fork_le (source.2.1 ▸ (by decide)),
          Nat.le_trans source.2.2.1 last.fork_le⟩
    rcases split with ⟨-, rfl⟩ |
      ⟨middle, paid, updated, recorded, recordOk, -, paidValidators, -, -, updatedOk, validators,
        -, rfl, next, sum, nextSlot, boundary, _⟩
    · exact ⟨crossingBound, fun i => by rw [crossingCounts]; omega⟩
    have sites := intervalLoss_sites_epoch recordOk
    refine ⟨?_, fun i => ?_⟩
    case refine_2 =>
      rw [List.countP_append, crossingCounts, Nat.add_zero]
      exact Nat.le_trans (sites.1.2.2 i) (by split <;> omega)
    -- The builder payments keep the validators; the updates then give those after the slot.
    have finishLife : RegistryLifecycle middle advanced :=
      (RegistryLifecycle.of_data (congrArg (·.data) paidValidators)).trans
        ((registryLifecycle_processEffectiveBalanceUpdates updatedOk).trans
          (.of_data (congrArg (·.data) validators)))
    have finishSlashed : SlashedPersistence middle advanced :=
      (SlashedPersistence.of_data (congrArg (·.data) paidValidators)).trans
        ((SlashedPersistence.of_frame
          (frame_processEffectiveBalanceUpdates updatedOk).toFrame).trans
          (.of_data (congrArg (·.data) validators)))
    intro e member
    rcases List.mem_append.mp member with member | member
    · obtain ⟨first, during, last, source⟩ := sites.1.2.1 e member
      have initial := cachedStep.trans first
      refine ⟨initial.lifecycle, during.lifecycle,
        (last.lifecycle.trans finishLife).trans crossingStep.lifecycle,
        initial.ordered ordered, during.matched (initial.matched matched), ?_, ?_,
        during.slashed, (last.slashed.trans finishSlashed).trans crossingStep.slashed, source,
        Nat.le_trans (Nat.le_trans during.fork_le last.fork_le) crossingStep.fork_le,
        .inr (.inr (sites.2.1 e member)), initial.slashed, ?_, ?_, initial.fork_le, ?_⟩
      · rw [initial.epoch]
      · rw [← initial.epoch]; exact advanceEpoch
      · intro _
        have epochs := nextSlot_epoch_of_boundary sum boundary
        rw [← initial.epoch, getCurrentEpoch_toNat, getCurrentEpoch_toNat,
          processUpgrades_slot upgrades, nextSlot]
        omega
      · exact fun crossing => False.elim ((sites.2.1 e member).2.2.2.1.2.2.2 crossing)
      · intro cons
        obtain ⟨_, _, _, electra, atFork, _⟩ := (sites.2.1 e member).2.2.2.1.2.2.1 cons
        have atLeast : .pectra ≤ e.before.fork := by rw [atFork]; exact electra
        have electra : .pectra ≤ x.fork :=
          Nat.le_trans atLeast (Nat.le_trans during.fork_le last.fork_le)
        have cachedLate : intervalLoss_Late ((getCurrentEpoch cached).toNat +
            preset.MAX_SEED_LOOKAHEAD.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
            x.state cached := .of_data (by rw [cachedEq])
        rw [← first.epoch]
        exact cachedLate.trans ((sites.2.2 electra).2 e member)
    · exact crossingBound e member

/-- A replay event inherits registry, exit-order, balance and epoch bounds.

The run must not cross the upgrade to PQ. -/
theorem replay_event_provenance_any_fork {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a later run goes from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    (within : PqUncrossed x.fork y.fork)
    -- An epoch bound `high`; the current epoch of `y` is at most `high + 1`.
    (high : Nat)
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The `events` are the balance events of the later run's steps that start by epoch `high + 1`.
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events)
    -- An event of those events.
    (event : BalanceEvent preset) (member : event ∈ events) :
    -- Each validator of `x` keeps its index and assigned epochs up to the start of the event.
    RegistryLifecycle x.state event.before.state ∧
      -- Each validator keeps its index and assigned epochs across the event.
      RegistryLifecycle event.before.state event.after.state ∧
      -- Each validator keeps its index and assigned epochs from the end of the event to `y`.
      RegistryLifecycle event.after.state y.state ∧ ExitsOrdered event.before.state ∧
      -- At its end, the registry and the balances have one entry for each validator.
      BalancesMatch event.after.state ∧
      -- The event starts at an epoch at least that of `x`.
      (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch event.before.state).toNat ∧
      -- The event starts at an epoch at most that of `y`.
      (getCurrentEpoch event.before.state).toNat ≤ (getCurrentEpoch y.state).toNat := by
  have runEpoch {a b : ForkedBeaconState preset} (run : Run config checks a b) :
      (getCurrentEpoch a.state).toNat ≤ (getCurrentEpoch b.state).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps run.chainSteps)
  induction tail generalizing events with
  | nil => cases replayed; simp at member
  | @snoc middle last pre step ih =>
    have selected := (UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le).trans endEpoch
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    simp only [selected, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
    obtain ⟨added, addedOk, rfl⟩ := rest
    rcases List.mem_append.mp member with old | added
    · obtain ⟨first, during, final, ordered, matched, lo, hi⟩ :=
        ih (within.prefix step.chainStep.fork_le) selected prior priorOk old
      exact ⟨first, during, final.trans (RegistryLifecycle.chainStep step.chainStep
          (within.suffix (fork_le_of_chainSteps pre.chainSteps))),
        ordered, matched, lo, hi.trans (UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le)⟩
    · obtain ⟨first, during, final, ordered, matched, lo, hi, _⟩ :=
        (intervalLoss_step_sites step (within.suffix (fork_le_of_chainSteps pre.chainSteps))
          (run_justified_separated (shared.append pre) genesis).1 addedOk).1 event added
      exact ⟨(pre.registryLifecycle (within.prefix step.chainStep.fork_le)).trans first, during,
        final, ordered, matched, (runEpoch pre).trans lo, hi⟩

/-- Before Heze, a replay event inherits registry, exit-order, balance and epoch bounds. -/
theorem replay_event_provenance_of_lt_hegota {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a later run goes from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The state `y` is before Heze.
    (early : y.fork < .hegota)
    -- An epoch bound `high`; the current epoch of `y` is at most `high + 1`.
    (high : Nat)
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The `events` are the balance events of the later run's steps that start by epoch `high + 1`.
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events)
    -- An event of those events.
    (event : BalanceEvent preset) (member : event ∈ events) :
    -- Each validator of `x` keeps its index and assigned epochs up to the start of the event.
    RegistryLifecycle x.state event.before.state ∧
      -- Each validator keeps its index and assigned epochs across the event.
      RegistryLifecycle event.before.state event.after.state ∧
      -- Each validator keeps its index and assigned epochs from the end of the event to `y`.
      RegistryLifecycle event.after.state y.state ∧ ExitsOrdered event.before.state ∧
      -- At its end, the registry and the balances have one entry for each validator.
      BalancesMatch event.after.state ∧
      -- The event starts at an epoch at least that of `x`.
      (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch event.before.state).toNat ∧
      -- The event starts at an epoch at most that of `y`.
      (getCurrentEpoch event.before.state).toNat ≤ (getCurrentEpoch y.state).toNat :=
  replay_event_provenance_any_fork shared tail genesis (.inl (Nat.lt_trans early (by decide))) high
    endEpoch events replayed event member

/-- Before Gloas, a replay event inherits registry, exit-order, balance and epoch bounds. -/
theorem replay_event_provenance {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a later run goes from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The state `y` is before Gloas.
    (early : y.fork < .glamsterdam)
    -- An epoch bound `high`; the current epoch of `y` is at most `high + 1`.
    (high : Nat)
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The `events` are the balance events of the later run's steps that start by epoch `high + 1`.
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events)
    -- An event of those events.
    (event : BalanceEvent preset) (member : event ∈ events) :
    -- Each validator of `x` keeps its index and assigned epochs up to the start of the event.
    RegistryLifecycle x.state event.before.state ∧
      -- Each validator keeps its index and assigned epochs across the event.
      RegistryLifecycle event.before.state event.after.state ∧
      -- Each validator keeps its index and assigned epochs from the end of the event to `y`.
      RegistryLifecycle event.after.state y.state ∧ ExitsOrdered event.before.state ∧
      -- At its end, the registry and the balances have one entry for each validator.
      BalancesMatch event.after.state ∧
      -- The event starts at an epoch at least that of `x`.
      (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch event.before.state).toNat ∧
      -- The event starts at an epoch at most that of `y`.
      (getCurrentEpoch event.before.state).toNat ≤ (getCurrentEpoch y.state).toNat :=
  replay_event_provenance_any_fork shared tail genesis (.inl (Nat.lt_trans early (by decide))) high
    endEpoch events replayed event member

private theorem intervalLoss_event_slashed {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a later run goes from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    (within : PqUncrossed x.fork y.fork)
    -- An epoch bound `high`; the current epoch of `y` is at most `high + 1`.
    (high : Nat)
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The `events` are the balance events of the later run's steps that start by epoch `high + 1`.
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events)
    -- An event of those events.
    (event : BalanceEvent preset) (member : event ∈ events) :
    -- Each validator slashed at the start of the event stays slashed at its end.
    SlashedPersistence event.before.state event.after.state ∧
      -- Each validator slashed at the end of the event stays slashed at `y`.
      SlashedPersistence event.after.state y.state ∧
      -- A slashing event, with its credit limit, is one of the slashing sites.
      (event.source = .slashings →
        intervalLoss_SlashingSite config checks event.before event.after event.creditLimit) := by
  induction tail generalizing events with
  | nil => cases replayed; simp at member
  | @snoc middle last pre step ih =>
    have selected := (UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le).trans endEpoch
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    simp only [selected, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
    obtain ⟨added, addedOk, rfl⟩ := rest
    rcases List.mem_append.mp member with old | added
    · obtain ⟨during, final, source⟩ :=
        ih (within.prefix step.chainStep.fork_le) selected prior priorOk old
      exact ⟨during, final.trans step.slashedPersistence, source⟩
    · obtain ⟨_, _, _, _, _, _, _, during, final, source, _, _⟩ :=
        (intervalLoss_step_sites step (within.suffix (fork_le_of_chainSteps pre.chainSteps))
          (run_justified_separated (shared.append pre) genesis).1 addedOk).1 event added
      exact ⟨during, final, source⟩

/-- The fork before a replay event is no later than the run's endpoint fork.

The tail run ends before PQ or starts from it. -/
theorem replay_event_fork_le_any_fork {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis (config := config) (checks := checks) g)
    (within : PqUncrossed x.fork y.fork) (high : Nat)
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events)
    (event : BalanceEvent preset) (member : event ∈ events) : event.before.fork ≤ y.fork := by
  induction tail generalizing events with
  | nil => cases replayed; simp at member
  | @snoc middle last pre step ih =>
    have selected := (UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le).trans endEpoch
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    simp only [selected, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
    obtain ⟨added, addedOk, rfl⟩ := rest
    rcases List.mem_append.mp member with old | added
    · exact Nat.le_trans
        (ih (within.prefix step.chainStep.fork_le) selected prior priorOk old)
        step.chainStep.fork_le
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, bound, -⟩ :=
        (intervalLoss_step_sites step (within.suffix (fork_le_of_chainSteps pre.chainSteps))
          (run_justified_separated (shared.append pre) genesis).1 addedOk).1 event added
      exact bound

/-- Before Heze, the fork before a replay event is no later than the run's endpoint fork. -/
theorem replay_event_fork_le_of_lt_hegota {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis (config := config) (checks := checks) g)
    (early : y.fork < .hegota) (high : Nat)
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events)
    (event : BalanceEvent preset) (member : event ∈ events) : event.before.fork ≤ y.fork :=
  replay_event_fork_le_any_fork shared tail genesis (.inl (Nat.lt_trans early (by decide))) high
    endEpoch events replayed event member

/-- Before Gloas, the fork before a replay event is no later than the run's endpoint fork. -/
theorem replay_event_fork_le {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis (config := config) (checks := checks) g)
    (early : y.fork < .glamsterdam) (high : Nat)
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events)
    (event : BalanceEvent preset) (member : event ∈ events) : event.before.fork ≤ y.fork :=
  replay_event_fork_le_any_fork shared tail genesis (.inl (Nat.lt_trans early (by decide))) high
    endEpoch events replayed event member

private theorem intervalLoss_zero_credit (e : BalanceEvent preset)
    (bound : e.credits ≤ e.creditLimit) (zero : e.creditLimit = 0) :
    ∀ i, actualBalanceAt e.after i ≤ actualBalanceAt e.before i := by
  intro i
  have point : actualBalanceAt e.after i - actualBalanceAt e.before i ≤ e.credits := by
    by_cases within : i < e.after.state.balances.data.size
    · exact Finset.single_le_sum (f := fun j =>
        actualBalanceAt e.after j - actualBalanceAt e.before j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr within)
    · simp [actualBalanceAt, Array.getElem?_eq_none (Nat.le_of_not_lt within)]
  omega

private theorem intervalLoss_upgrade_sources {s : ForkedBeaconState preset}
    {events : List (BalanceEvent preset)}
    (ok : upgradeBalanceReplay (config := config) (checks := checks) s = .ok events) :
    ∀ e ∈ events, e.source = .crossing := by
  fun_induction upgradeBalanceReplay (config := config) (checks := checks) s
      generalizing events with
  | case1 s due ih =>
    obtain ⟨next, _, rest⟩ := bind_ok_iff.mp ok
    obtain ⟨prior, priorOk, last⟩ := bind_ok_iff.mp rest
    have sources := ih next priorOk
    repeat' split at last
    all_goals cases last; simpa using sources
  | case2 => cases ok; simp

private theorem intervalLoss_step_deposit_epoch {x y : ForkedBeaconState preset}
    -- One step goes from `x` to `y`.
    (step : Step config checks x y)
    -- The state `x` has the properties that each valid block keeps.
    (holds : Invariant x.state)
    -- The replay of the step gives the events `events`.
    {events : List (BalanceEvent preset)}
    (replayed : step.balanceEvents = .ok events)
    -- An event `e` is one of those events.
    (e : BalanceEvent preset) (member : e ∈ events)
    -- That event is a deposit event.
    (deposit : e.source = .deposits)
    -- The event starts at Electra or later.
    (electra : .pectra ≤ e.before.fork) :
    -- Either the event raises no balance.
    (∀ i, actualBalanceAt e.after i ≤ actualBalanceAt e.before i) ∨
      -- Or it starts at an epoch before the current epoch of `y`.
      (getCurrentEpoch e.before.state).toNat < (getCurrentEpoch y.state).toNat := by
  cases step with
  | @block fork start _ engine signed due ok =>
    -- A deposit event of a block credits nothing from Electra, before and from Gloas.
    by_cases before : fork < .glamsterdam
    · have replay := Step.balanceEvents_block before replayed
      exact Or.inl (intervalLoss_zero_credit e
        (blockBalanceReplay_bounded before engine signed.message
          holds.balancesMatch replay e member).1
        (funding_block_events before engine signed.message replay e member deposit electra))
    · have gloas : .glamsterdam ≤ fork := Nat.le_of_not_lt before
      have replay := Step.balanceEvents_block_gloas gloas replayed
      exact Or.inl (intervalLoss_zero_credit e
        (gloasBlockBalanceReplay_bounded gloas engine signed.message
          holds.balancesMatch replay e member).1
        (funding_block_events_gloas gloas engine signed.message replay e member deposit
          electra))
  | slot ok =>
    obtain ⟨advanced, advanceOk, upgrades⟩ := bind_ok_iff.mp ok
    obtain ⟨crossings, crossingOk, _⟩ := upgradeBalanceReplay_bounded upgrades
    have sources := intervalLoss_upgrade_sources crossingOk
    obtain ⟨run, afterEq⟩ := advanceSlot_steps advanceOk
    have nextOk := run.liftedNextOk
    obtain ⟨boundary, epochOk⟩ | ⟨boundary, _⟩ := processEpochIfLastSlot_cases run.epochedOk
    · obtain ⟨middle, updated, recorded, recordOk, _⟩ :=
        epochBalanceReplay_result run.cached run.epoched epochOk
      have eventEq := Except.ok.inj (replayed.symm.trans
        (Step.balanceEvents_epoch_slot ok run.cachedOk
          nextOk boundary recordOk advanceOk crossingOk))
      rw [eventEq] at member
      rcases List.mem_append.mp member with member | member
      · have sites := intervalLoss_sites_epoch recordOk
        have epochEq := (sites.1.2.1 e member).1.epoch
        have sum := run.next_toNat
        have epochs := nextSlot_epoch_of_boundary sum boundary
        have cachedSlot := (frame_processSlot run.cachedOk).slot
        apply Or.inr
        rw [← epochEq, getCurrentEpoch_toNat, cachedSlot,
          getCurrentEpoch_toNat, processUpgrades_slot upgrades, afterEq,
          AdvanceSlotRun.result]
        dsimp only
        omega
      · have := sources e member
        simp_all
    · have eventEq : events = crossings := by
        simpa [Step.balanceEvents, run.cachedOk, nextOk,
          boundary, advanceOk, crossingOk, pure, Except.pure, bind, Except.bind] using
          replayed.symm
      have := sources e (eventEq ▸ member)
      simp_all

private theorem replay_electra_deposit_epoch {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a later run goes from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- An epoch bound `high`; the current epoch of `y` is at most `high + 1`.
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The `events` are the balance events of the later run's steps that start by epoch `high + 1`.
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events)
    -- An event `event` is one of those events.
    (event : BalanceEvent preset) (member : event ∈ events)
    -- That event is a deposit event.
    (deposit : event.source = .deposits)
    -- The event starts at Electra or later.
    (electra : .pectra ≤ event.before.fork) :
    -- Either the event raises no balance.
    (∀ i, actualBalanceAt event.after i ≤ actualBalanceAt event.before i) ∨
      -- Or it starts at an epoch before the current epoch of `y`.
      (getCurrentEpoch event.before.state).toNat < (getCurrentEpoch y.state).toNat := by
  induction tail generalizing events with
  | nil => cases replayed; simp at member
  | @snoc middle last pre step ih =>
    have selected := (UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le).trans endEpoch
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    simp only [selected, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
    obtain ⟨added, addedOk, rfl⟩ := rest
    rcases List.mem_append.mp member with old | added
    · rcases ih selected prior priorOk old with zero | strict
      · exact Or.inl zero
      · exact Or.inr (strict.trans_le (UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le))
    · exact intervalLoss_step_deposit_epoch step
        (run_justified_separated (shared.append pre) genesis).1 addedOk event added deposit electra

/-- The reference loss as a sum over the active indices of the reference state. -/
private theorem intervalLoss_reference_indices {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`.
    (shared : Run config checks g x)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g) (beforePq : x.fork < .pq) :
    -- The reference loss from `x` to `y` is a sum over the validators active at `x`.
    referenceLoss x y =
      ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map fun i =>
        match x.state.validators.data[i.toNat]? with
        -- An index with no validator contributes nothing.
        | none => 0
        -- A validator slashed at `x`, or whose key is slashed at `y`, contributes nothing.
        | some v => if v.slashed = true ∨ ∃ w ∈ y.state.validators.data.toList,
            w.pubkey = v.pubkey ∧ w.slashed = true then 0 else
          -- Otherwise it gives its weight at `x` less its weight among the recent keys of `y`.
          effectiveWeight x.state v.pubkey -
            Models.supported (recentKeys y.state) (effectiveWeight y.state) v.pubkey).sum := by
  have ⟨_, _, _, _, initialized⟩ := genesis
  classical
  have indexable := (shared.invariant genesis.invariant).registryIndexable
  have unique := (validatorKeys_prefix_and_distinct_of_genesis_chainSteps initialized
      shared.chainSteps beforePq).2
  have distinct : (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).Nodup := by
    simpa [List.Nodup] using
      (getActiveValidatorIndices_sorted_of_indexable indexable _).imp UInt64.ne_of_lt
  unfold referenceLoss unslashedKeys
  rw [Finset.filter_filter, Finset.sum_filter, activeKeys,
    keys_sum x.state _ unique (fun i member => by
      obtain ⟨v, found, _⟩ := (mem_getActiveValidatorIndices_of_indexable indexable).mp member
      exact (Array.getElem?_eq_some_iff.mp found).1), List.sum_toFinset _ distinct]
  congr 1
  apply List.map_congr_left
  intro i member
  cases found : x.state.validators.data[i.toNat]? with
  | none => rfl
  | some v =>
    -- With distinct keys, the key of the validator at the index is slashed when it is.
    have present : v ∈ x.state.validators.data.toList := by
      simpa using Array.mem_of_getElem? found
    have slashedX : SlashedAt x.state v.pubkey ↔ v.slashed = true :=
      ⟨fun ⟨u, inside, key, flag⟩ => List.inj_on_of_nodup_map unique inside present key ▸ flag,
        fun flag => ⟨v, present, rfl, flag⟩⟩
    simp only [Option.map_some, Option.getD_some]
    by_cases flag : v.slashed = true <;>
      by_cases later : SlashedAt y.state v.pubkey <;>
      simp_all [SlashedAt]

private theorem effectiveWeight_at {fork : Fork} (s : BeaconState preset fork)
    (unique : PubkeysDistinct s) (i : Nat) (v : Validator)
    (found : s.validators.data[i]? = some v) :
    effectiveWeight s v.pubkey = effectiveAt ⟨fork, s⟩ i := by
  rw [effectiveWeight_of_member unique (by simpa using Array.mem_of_getElem? found)]
  simp [effectiveAt, found]

private theorem intervalLoss_recent_supported (y : ForkedBeaconState preset)
    -- Each position of the registry of `y` fits a 64-bit validator index.
    (indexable : y.state.RegistryIndexable)
    -- No two validators of `y` have the same public key.
    (unique : PubkeysDistinct y.state)
    -- The validator at index `i` of `y` is `w`.
    (i : ValidatorIndex) (w : Validator) (found : y.state.validators.data[i.toNat]? = some w)
    -- It is active at the current or at the previous epoch of `y`.
    (recent : isActiveValidator w (getCurrentEpoch y.state) = true ∨
      isActiveValidator w (getPreviousEpoch y.state) = true)
    -- No validator of `y` with its key is slashed.
    (unslashed : ¬ SlashedAt y.state w.pubkey) :
    -- The weight of its key among the recent keys of `y` is the effective balance at index `i`.
    Models.supported (recentKeys y.state) (effectiveWeight y.state) w.pubkey =
      effectiveAt y i.toNat := by
  have selected (epoch : Epoch) (active : isActiveValidator w epoch = true) :
      w.pubkey ∈ keysAt y.state (getActiveValidatorIndices y.state epoch) :=
    (mem_keysAt_epoch_of_indexable indexable epoch w.pubkey).mpr ⟨i.toNat, w, found, rfl, active⟩
  have member : w.pubkey ∈ recentKeys y.state := by
    unfold recentKeys
    refine Finset.mem_filter.mpr ⟨?_, unslashed⟩
    rcases recent with current | previous
    · exact Finset.mem_union_left _ (selected _ current)
    · exact Finset.mem_union_right _ (selected _ previous)
  rw [Models.supported, ite_eq_left member]
  exact effectiveWeight_at y.state unique i.toNat w found

private theorem intervalLoss_sum_bound {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`.
    (shared : Run config checks g x)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g) (beforePq : x.fork < .pq)
    -- A list of balance events, and a departure charge for each index.
    (events : List (BalanceEvent preset)) (departure : ValidatorIndex → Nat)
    -- Two facts hold for each `v` active at `x` whose key no slashed validator of `y` holds.
    (pointwise : ∀ i ∈ getActiveValidatorIndices x.state (getCurrentEpoch x.state),
      ∀ v, x.state.validators.data[i.toNat]? = some v →
      (¬ ∃ w ∈ y.state.validators.data.toList, w.pubkey = v.pubkey ∧ w.slashed = true) →
      -- The validator `v` is not slashed at `x`.
      v.slashed = false ∧
      -- Its weight at `x` less its weight among the recent keys of `y` is bounded.
      effectiveWeight x.state v.pubkey -
          Models.supported (recentKeys y.state) (effectiveWeight y.state) v.pubkey ≤
        -- The bound is its departure charge plus its key loss over the events.
        departure i +
          keyLoss x i.toNat events) :
    -- The reference loss from `x` to `y` is at most a sum of two terms.
    referenceLoss x y ≤
      -- The first term is the departure charges of the indices active at `x`.
      ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map departure).sum +
        -- The second term is the losses of the unslashed validators active at `x`.
        lossCorrection x events := by
  rw [intervalLoss_reference_indices shared genesis beforePq]
  unfold lossCorrection
  rw [← List.sum_map_add]
  apply List.sum_le_sum
  intro i member
  obtain ⟨v, found, _⟩ :=
    (mem_getActiveValidatorIndices_of_indexable
      (shared.invariant genesis.invariant).registryIndexable).mp member
  simp only [found]
  split
  · exact Nat.zero_le _
  · rename_i unslashed
    obtain ⟨flag, bound⟩ := pointwise i member v found (fun later => unslashed (.inr later))
    simpa only [flag, Bool.false_eq_true, ↓reduceIte] using bound

private theorem intervalLoss_charge_sum (charges : List DepartureCharge) (indices : Finset Nat)
    (high : Nat) :
    (∑ i ∈ indices, match charges.find? (fun c => c.index == i) with
      | some c => if c.epoch ≤ high + 1 then c.amount else 0
      | none => 0) ≤ ((charges.filter fun c => c.epoch ≤ high + 1).map (·.amount)).sum := by
  induction charges with
  | nil => simp
  | cons charge rest ih =>
    have pointwise (i : Nat) :
        (match (charge :: rest).find? (fun c => c.index == i) with
        | some c => if c.epoch ≤ high + 1 then c.amount else 0
        | none => 0) ≤
        (if i = charge.index then if charge.epoch ≤ high + 1 then charge.amount else 0 else 0) +
        (match rest.find? (fun c => c.index == i) with
        | some c => if c.epoch ≤ high + 1 then c.amount else 0
        | none => 0) := by
      by_cases same : charge.index = i
      · subst i
        simp only [List.find?_cons, beq_self_eq_true, ↓reduceIte]
        omega
      · simp [same, Ne.symm same]
    have bound := Finset.sum_le_sum (fun i (_ : i ∈ indices) => pointwise i)
    rw [Finset.sum_add_distrib] at bound
    have single : (∑ i ∈ indices,
        if i = charge.index then if charge.epoch ≤ high + 1 then charge.amount else 0 else 0) ≤
        (if charge.epoch ≤ high + 1 then charge.amount else 0) := by
      by_cases present : charge.index ∈ indices
      · rw [Finset.sum_eq_single charge.index
          (fun i _ different => by simp [different]) (by simp [present])]
        simp
      · have zero : (∑ i ∈ indices,
            if i = charge.index then
              if charge.epoch ≤ high + 1 then charge.amount else 0 else 0) = 0 :=
          Finset.sum_eq_zero fun i member => by
            have different : i ≠ charge.index := fun same => present (same ▸ member)
            simp [different]
        rw [zero]
        exact Nat.zero_le _
    by_cases same : charge.epoch ≤ high + 1
    · simp only [List.filter_cons, decide_eq_true_eq, same, ↓reduceIte,
        List.map_cons, List.sum_cons]
      simp only [same, ↓reduceIte] at single bound
      omega
    · simp only [List.filter_cons, decide_eq_true_eq, same, ↓reduceIte]
      simp only [same, ↓reduceIte] at single bound
      omega

private theorem intervalLoss_charge_active_sum (x : ForkedBeaconState preset)
    (indexable : x.state.RegistryIndexable) (charges : List DepartureCharge) (high : Nat) :
    ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map fun i =>
      match charges.find? (fun c => c.index == i.toNat) with
      | some c => if c.epoch ≤ high + 1 then c.amount else 0
      | none => 0).sum ≤
        ((charges.filter fun c => c.epoch ≤ high + 1).map (·.amount)).sum := by
  have distinct : (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).Nodup := by
    simpa [List.Nodup] using
      (getActiveValidatorIndices_sorted_of_indexable indexable _).imp UInt64.ne_of_lt
  have injective : Function.Injective UInt64.toNat := fun _ _ h => UInt64.toNat_inj.mp h
  have natDistinct := distinct.map injective
  have bound := intervalLoss_charge_sum charges
    ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map UInt64.toNat).toFinset high
  rw [List.sum_toFinset _ natDistinct, List.map_map] at bound
  exact bound

private theorem intervalLoss_scheduled_sum (x : ForkedBeaconState preset)
    (indexable : x.state.RegistryIndexable) (high : Nat) :
    ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map fun i =>
      (x.state.validators.data[i.toNat]?.map fun v =>
        if v.exitEpoch != FAR_FUTURE_EPOCH && v.exitEpoch.toNat ≤ high + 1 then
          v.effectiveBalance.toNat else 0).getD 0).sum = scheduledExitCarry x high := by
  let selected (v : Validator) : Bool :=
    v.exitEpoch != FAR_FUTURE_EPOCH && v.exitEpoch.toNat ≤ high + 1
  let weight (v : Validator) := if selected v then v.effectiveBalance.toNat else 0
  have filtered {α β : Type} (items : List α) (f : α → Option β) (g : β → Nat) :
      ((items.filterMap f).map g).sum =
        (items.map fun a => ((f a).map g).getD 0).sum := by
    induction items with
    | nil => rfl
    | cons a rest ih => cases h : f a <;> simp [h, ih]
  unfold getActiveValidatorIndices
  rw [filtered]
  have same : (x.state.validators.data.toList.zipIdx.map fun p =>
      ((if isActiveValidator p.1 (getCurrentEpoch x.state) then some p.2.toUInt64 else none).map
        fun i => (x.state.validators.data[i.toNat]?.map weight).getD 0).getD 0) =
      x.state.validators.data.toList.map fun v =>
        if isActiveValidator v (getCurrentEpoch x.state) then weight v else 0 := by
    conv_rhs => rw [← List.zipIdx_map_fst 0 x.state.validators.data.toList, List.map_map]
    apply List.map_congr_left
    rintro ⟨v, i⟩ member
    have found := List.mem_zipIdx_iff_getElem?.mp member
    have inside := (List.getElem?_eq_some_iff.mp found).1
    have bounded : i < 2 ^ 64 := lt_of_lt_of_le inside indexable
    have found' : x.state.validators.data[i]? = some v := by simpa using found
    cases active : isActiveValidator v (getCurrentEpoch x.state) <;>
      simp [active, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' bounded, found']
  change (x.state.validators.data.toList.zipIdx.map _).sum = _
  rw [same]
  have sumFiltered (vs : List Validator) :
      (vs.map fun v => if isActiveValidator v (getCurrentEpoch x.state) then weight v else 0).sum =
        ((vs.filter fun v => isActiveValidator v (getCurrentEpoch x.state) && selected v).map
          (·.effectiveBalance.toNat)).sum := by
    simp only [weight, Base.sum_map_ite_eq_sum_filter, Bool.decide_eq_true, List.filter_filter,
      Bool.and_comm]
  rw [sumFiltered]
  unfold scheduledExitCarry
  simp only [selected, Bool.and_assoc]
  rw [List.sum_eq_foldl, List.foldl_map]

private theorem intervalLoss_sum_departures {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a later run goes from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g) (beforePq : x.fork < .pq)
    -- An epoch bound and a list of balance events.
    (high : Nat) (events : List (BalanceEvent preset))
    -- Two facts hold for each `v` active at `x` whose key no slashed validator of `y` holds.
    (pointwise : ∀ i ∈ getActiveValidatorIndices x.state (getCurrentEpoch x.state),
      ∀ v, x.state.validators.data[i.toNat]? = some v →
      (¬ ∃ w ∈ y.state.validators.data.toList, w.pubkey = v.pubkey ∧ w.slashed = true) →
      -- The validator `v` is not slashed at `x`.
      v.slashed = false ∧
      -- Its weight at `x`, less that among the recent keys of `y`, is at most a sum of three terms.
      effectiveWeight x.state v.pubkey -
          Models.supported (recentKeys y.state) (effectiveWeight y.state) v.pubkey ≤
        -- The first term is its effective balance if `x` set its exit epoch at most `high + 1`.
        (if v.exitEpoch != FAR_FUTURE_EPOCH && v.exitEpoch.toNat ≤ high + 1 then
          v.effectiveBalance.toNat else 0) +
        -- The second term is its first charge in the later run, if its epoch is at most `high + 1`.
        (match tail.departureCharges.find? (fun c => c.index == i.toNat) with
        | some c => if c.epoch ≤ high + 1 then c.amount else 0
        | none => 0) +
        -- The third term is its key loss over the events.
        keyLoss x i.toNat events) :
    -- The first term is the effective balances active at `x` with an exit epoch by `high + 1`.
    referenceLoss x y ≤ scheduledExitCarry x high +
      -- The second term is the later run's departure charges with an epoch at most `high + 1`.
      ((tail.departureCharges.filter fun c => c.epoch ≤ high + 1).map (·.amount)).sum +
      -- The third term is the losses of the unslashed validators active at `x`.
      lossCorrection x events := by
  let inherited (i : ValidatorIndex) :=
    (x.state.validators.data[i.toNat]?.map fun v =>
      if v.exitEpoch != FAR_FUTURE_EPOCH && v.exitEpoch.toNat ≤ high + 1 then
        v.effectiveBalance.toNat else 0).getD 0
  let charged (i : ValidatorIndex) :=
    match tail.departureCharges.find? (fun c => c.index == i.toNat) with
    | some c => if c.epoch ≤ high + 1 then c.amount else 0
    | none => 0
  have indexable := (shared.invariant genesis.invariant).registryIndexable
  have bounded := intervalLoss_sum_bound shared genesis beforePq events
    (fun i => inherited i + charged i) (fun i member v found unslashed => by
      simpa [inherited, found, charged] using pointwise i member v found unslashed)
  rw [List.sum_map_add] at bounded
  have initial := intervalLoss_scheduled_sum x indexable high
  have added := intervalLoss_charge_active_sum x indexable tail.departureCharges high
  change _ = scheduledExitCarry x high at initial
  change ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map charged).sum ≤ _
    at added
  change ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map inherited).sum = _
    at initial
  omega

/-- A key active at a state and in the recent support of a later one is in it in between. -/
theorem recent_between_of_active {f h j : Fork}
    -- Three states, and three validators `v`, `w` and `z`.
    (s : BeaconState preset f) (middle : BeaconState preset h) (t : BeaconState preset j)
    (v w z : Validator)
    -- Each assigned epoch of `v` stays in `w`.
    (first : ValidatorLifecycle v w)
    -- Each assigned epoch of `w` stays in `z`.
    (last : ValidatorLifecycle w z)
    -- The current epoch of `s` is at most that of the middle state.
    (epochsBefore : (getCurrentEpoch s).toNat ≤ (getCurrentEpoch middle).toNat)
    -- The current epoch of the middle state is at most that of `t`.
    (epochsAfter : (getCurrentEpoch middle).toNat ≤ (getCurrentEpoch t).toNat)
    -- The validator `v` is active in the current epoch of `s`.
    (active : isActiveValidator v (getCurrentEpoch s) = true)
    -- The validator `z` is active in the current or the previous epoch of `t`.
    (recent : isActiveValidator z (getCurrentEpoch t) = true ∨
      isActiveValidator z (getPreviousEpoch t) = true) :
    -- The validator `w` is active in the current or the previous epoch of the middle state.
    isActiveValidator w (getCurrentEpoch middle) = true ∨
      isActiveValidator w (getPreviousEpoch middle) = true := by
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := by decide
  have activated := Consensus.Internal.assigned_of_active active
  have activation := first.activationEpoch activated
  have finalActivation := last.activationEpoch (activation ▸ activated)
  by_cases assigned : w.exitEpoch = FAR_FUTURE_EPOCH
  · have bound := v.exitEpoch.toNat_lt
    have epoch := (getCurrentEpoch middle).toNat_lt
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq,
      UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, getPreviousEpoch_toNat] at active ⊢
    rw [activation, assigned]
    rw [far]
    omega
  · have exit := last.exitEpoch assigned
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq,
      UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, getPreviousEpoch_toNat] at active recent ⊢
    rw [activation]
    rw [exit, finalActivation, activation] at recent
    rcases recent with current | previous <;> omega

private theorem intervalLoss_recent_unassigned {f h : Fork}
    -- Two states, and two validators `v` and `w`.
    (s : BeaconState preset f) (t : BeaconState preset h) (v w : Validator)
    -- Each assigned epoch of `v` stays in `w`.
    (life : ValidatorLifecycle v w)
    -- The current epoch of `s` is at most that of `t`.
    (epochs : (getCurrentEpoch s).toNat ≤ (getCurrentEpoch t).toNat)
    -- The validator `v` is active in the current epoch of `s`.
    (active : isActiveValidator v (getCurrentEpoch s) = true)
    -- The validator `w` has no exit epoch assigned.
    (unset : w.exitEpoch = FAR_FUTURE_EPOCH) :
    -- The validator `w` is active in the current or the previous epoch of `t`.
    isActiveValidator w (getCurrentEpoch t) = true ∨
      isActiveValidator w (getPreviousEpoch t) = true := by
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := by decide
  have bound := v.exitEpoch.toNat_lt
  have epochBound := (getCurrentEpoch t).toNat_lt
  have activated := Consensus.Internal.assigned_of_active active
  have activation := life.activationEpoch activated
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq,
    UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, getPreviousEpoch_toNat] at active ⊢
  rw [activation, unset, far]
  omega

private theorem intervalLoss_exit_of_not_recent {f h : Fork}
    -- Two states, and two validators `v` and `w`.
    (s : BeaconState preset f) (t : BeaconState preset h) (v w : Validator)
    -- Each assigned epoch of `v` stays in `w`.
    (life : ValidatorLifecycle v w)
    -- The current epoch of `s` is at most that of `t`.
    (epochs : (getCurrentEpoch s).toNat ≤ (getCurrentEpoch t).toNat)
    -- The validator `v` is active in the current epoch of `s`.
    (active : isActiveValidator v (getCurrentEpoch s) = true)
    -- The validator `w` is active in neither the current nor the previous epoch of `t`.
    (notRecent : ¬ (isActiveValidator w (getCurrentEpoch t) = true ∨
      isActiveValidator w (getPreviousEpoch t) = true)) :
    -- The validator `w` has an exit epoch assigned.
    w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      -- That exit epoch is at most the current epoch of `t`.
      w.exitEpoch.toNat ≤ (getCurrentEpoch t).toNat := by
  have assigned : w.exitEpoch ≠ FAR_FUTURE_EPOCH := fun unset =>
    notRecent (intervalLoss_recent_unassigned s t v w life epochs active unset)
  refine ⟨assigned, ?_⟩
  have activated := Consensus.Internal.assigned_of_active active
  have activation := life.activationEpoch activated
  have notActive : ¬ isActiveValidator w (getCurrentEpoch t) = true :=
    fun h => notRecent (Or.inl h)
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq,
    UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at active notActive
  rw [activation] at notActive
  omega

private theorem intervalLoss_supported_events {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a branch continues it to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    (within : PqUncrossed x.fork y.fork)
    -- An epoch bound `high`; the current epoch of `y` is at most `high + 1`.
    (high : Nat)
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The `events` are the balance events of the branch steps that start by epoch `high + 1`.
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events)
    -- The validator at index `i` is `v` in `x`.
    (i : Nat) (v z : Validator) (found : x.state.validators.data[i]? = some v)
    -- The validator at index `i` is `z` in `y`.
    (located : y.state.validators.data[i]? = some z)
    -- The validator `v` is active in the current epoch of `x`.
    (active : isActiveValidator v (getCurrentEpoch x.state) = true)
    -- The validator `z` is active in the current or the previous epoch of `y`.
    (recent : isActiveValidator z (getCurrentEpoch y.state) = true ∨
      isActiveValidator z (getPreviousEpoch y.state) = true) :
    -- Before each event, index `i` holds a validator `w`.
    ∀ event ∈ events, ∃ w, event.before.state.validators.data[i]? = some w ∧
      -- That validator is active in the current or the previous epoch of that state.
      (isActiveValidator w (getCurrentEpoch event.before.state) = true ∨
        isActiveValidator w (getPreviousEpoch event.before.state) = true) := by
  intro event member
  obtain ⟨first, during, last, _, _, lo, hi⟩ :=
    replay_event_provenance_any_fork shared tail genesis within high endEpoch
      events replayed event member
  obtain ⟨w, middle, firstLife⟩ := first.validators i v found
  obtain ⟨final, finalFound, lastLife⟩ := (during.trans last).validators i w middle
  have same := Option.some.inj (finalFound.symm.trans located)
  subst final
  exact ⟨w, middle, recent_between_of_active x.state event.before.state y.state
    v w z firstLife lastLife lo hi active recent⟩

private theorem intervalLoss_delayed_slashing {fork : Fork} {s t : BeaconState preset fork}
    (indexable : s.RegistryIndexable) (ok : processSlashings s = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v)
    (notDue : ¬ SlashingPenaltyDue preset (getCurrentEpoch s) v) :
    actualBalanceAt ⟨fork, t⟩ i = actualBalanceAt ⟨fork, s⟩ i := by
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  by_cases electra : .pectra ≤ fork
  · obtain ⟨_, _, _, _, entries⟩ :=
      processSlashings_balances_of_electra electra indexable ok
    obtain ⟨w, located, balance⟩ := (entries i).1 inside
    have same : w = v := Option.some.inj (located.symm.trans found)
    subst w
    simp only [notDue, ↓reduceIte] at balance
    simp [actualBalanceAt, balance]
  · obtain ⟨_, _, _, _, entries⟩ :=
      processSlashings_balances_of_lt_electra (Nat.lt_of_not_ge electra) ok
    obtain ⟨w, located, balance⟩ := (entries i).1 inside
    have same : w = v := Option.some.inj (located.symm.trans found)
    subst w
    simp only [notDue, ↓reduceIte] at balance
    simp [actualBalanceAt, balance]

/-- A slashing debits only the slashed key, by at most its effective balance over the quotient. -/
private theorem slashValidator_balance_le {fork : Fork} {s t : BeaconState preset fork}
    -- The slashed index and the optional whistleblower.
    {index : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    -- Slashing that index takes `s` to `t`.
    (ok : slashValidator config s index whistleblower = .ok t)
    -- Any position `i`, in the registry or not.
    (i : Nat) :
    -- The balance at `i` falls by at most the amount below.
    actualBalanceAt ⟨fork, s⟩ i ≤ actualBalanceAt ⟨fork, t⟩ i +
      -- At the slashed index, it is its effective balance over a quotient.
      if index.toNat = i then effectiveAt ⟨fork, s⟩ i /
        -- The quotient is the minimum slashing penalty quotient.
        (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat
      -- At every other index it is zero: the balance stays or grows.
      else 0 := by
  split
  · rename_i same
    subst same
    obtain ⟨run, -⟩ := slashValidator_ok ok
    obtain ⟨v, found, _⟩ := initiateValidatorExit_ok run.exitedOk
    have bound := (initial_slashing_bounds s t index whistleblower v found ok).1
    have effective : effectiveAt ⟨fork, s⟩ index.toNat = v.effectiveBalance.toNat := by
      simp [effectiveAt, getValidator_eq_ok_iff.mp found]
    rw [effective]
    by_cases inside : index.toNat < s.balances.data.size
    · have single := Finset.single_le_sum (f := fun j =>
        actualBalanceAt ⟨fork, s⟩ j - actualBalanceAt ⟨fork, t⟩ j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr inside)
      simp only [balanceDebits] at bound
      omega
    · simp [actualBalanceAt, Array.getElem?_eq_none (Nat.le_of_not_lt inside)]
  rename_i different
  rw [Nat.add_zero]
  obtain ⟨run, final⟩ := slashValidator_ok ok
  have first : run.marked.balances = s.balances := by
    obtain ⟨_, marked⟩ := setValidator_ok run.markedOk
    simpa only [marked, BeaconState.putValidator] using coverage_exit run.exitedOk
  have debit : actualBalanceAt ⟨fork, run.lowered⟩ i = actualBalanceAt ⟨fork, s⟩ i := by
    obtain ⟨inside, lowered⟩ := decreaseBalance_eq_ok_iff.mp run.loweredOk
    simp [lowered, actualBalanceAt, BeaconState.putBalance, different, first]
  have one := intervalLoss_increase run.raisedOk i
  have two := intervalLoss_increase run.whistleblowerPaidOk i
  -- From Gloas the result also cancels builder payments, which leaves every balance.
  have last : actualBalanceAt ⟨fork, t⟩ i = actualBalanceAt ⟨fork, run.whistleblowerPaid⟩ i := by
    simp only [final, actualBalanceAt, run.balances_result]
  omega

/-- A fold of slashings debits a key only if it slashes that key, by at most its share. -/
private theorem slashIfSlashable_balance_le {fork : Fork} {s t : BeaconState preset fork}
    -- Any validator index `i`.
    (i : ValidatorIndex)
    -- The indices to slash, and whether any validator was slashed, before and after the fold.
    (indices : List ValidatorIndex) (flag finalFlag : Bool)
    -- Slashing each slashable index of the list in turn takes `s` to `t`.
    (ok : indices.foldlM (slashIfSlashable config) (s, flag) = .ok (t, finalFlag)) :
    -- The balance at `i` falls by at most the amount below.
    actualBalanceAt ⟨fork, s⟩ i.toNat ≤ actualBalanceAt ⟨fork, t⟩ i.toNat +
      -- If the validator at `i` is unslashed in `s` and slashed in `t`, the amount is its share.
      if slashedFlag s i = .ok false ∧ slashedFlag t i = .ok true then
        -- The share is its effective balance in `s` over the minimum slashing penalty quotient.
        effectiveAt ⟨fork, s⟩ i.toNat /
          (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat
      -- Otherwise it is zero: the balance stays or grows.
      else 0 := by
  induction indices generalizing s flag with
  | nil => cases ok; exact Nat.le_add_right _ _
  | cons index rest ih =>
    obtain ⟨⟨middle, nextFlag⟩, first, tail⟩ := bind_ok_iff.mp ok
    have later := ih nextFlag tail
    have persists := (foldlM_slashIfSlashable rest tail).2.1 i
    obtain ⟨run, ⟨slashable, slashed, -⟩ | ⟨-, rfl, -⟩⟩ := slashIfSlashable_cases first
    · have found := run.validatorOk
      have step := slashValidator_balance_le slashed i.toNat
      by_cases same : index = i
      · subst same
        have marked := (slashValidator_slashedFlag slashed).1
        have unmarked : slashedFlag s index = .ok false := by
          simp only [isSlashableValidator, Bool.and_eq_true, Bool.not_eq_true'] at slashable
          simp [slashedFlag, found, Except.map, slashable.1.1]
        simp only [marked, unmarked, persists marked, Except.ok.injEq, Bool.true_eq_false,
          false_and, and_self, ↓reduceIte] at later step ⊢
        omega
      · have different : index.toNat ≠ i.toNat := fun equal => same (UInt64.toNat_inj.mp equal)
        have flagged : slashedFlag middle i = slashedFlag s i := by
          exact slashedFlag_eq_of_slashed
            ((slashValidator_slashedFlag slashed).2 i.toNat (Ne.symm different))
        have effective :
            effectiveAt ⟨fork, middle⟩ i.toNat = effectiveAt ⟨fork, s⟩ i.toNat := by
          by_cases inside : i.toNat < s.validators.data.size
          · exact effectiveKept_slash slashed i.toNat inside
          · have sizes := (sameSizes_slashValidator slashed).1
            simp [effectiveAt, sizes, Nat.le_of_not_lt inside]
        rw [flagged, effective] at later
        simp only [different, ↓reduceIte, Nat.add_zero] at step
        omega
    · exact later

/-- Initial slashings charge only keys that they newly slash. -/
private theorem intervalLoss_initial_slashing_balance {fork : Fork}
    {s t : BeaconState preset fork}
    -- A proposer slashing or an attester slashing takes `s` to `t`.
    (site : (∃ sl, processProposerSlashing config checks s sl = .ok t) ∨
      ∃ sl, processAttesterSlashing config checks s sl = .ok t)
    (i : ValidatorIndex) (v : Validator)
    -- The validator at index `i` is `v` in `s`.
    (found : s.validators.data[i.toNat]? = some v) :
    -- The balance at `i` falls by at most the amount below.
    actualBalanceAt ⟨fork, s⟩ i.toNat ≤ actualBalanceAt ⟨fork, t⟩ i.toNat +
      -- If `v` is unslashed and `i` is slashed in `t`, it is the effective balance over a quotient.
      if v.slashed = false ∧ slashedFlag t i = .ok true then effectiveAt ⟨fork, s⟩ i.toNat /
        -- The quotient is the minimum slashing penalty quotient.
        (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat
      -- Otherwise it is zero: the balance stays or grows.
      else 0 := by
  rcases site with ⟨_, ok⟩ | ⟨_, ok⟩
  · obtain ⟨run, -⟩ := processProposerSlashing_steps ok
    have slashed := slashValidator_of_processProposerSlashing ok
    have read := run.proposerOk
    have slashable := run.slashable
    generalize run.proposer = named at read slashable
    have bound := slashValidator_balance_le slashed i.toNat
    split at bound
    · rename_i same
      rw [UInt64.toNat_inj.mp same] at slashed read
      rw [getValidator_eq_ok_iff, found, Option.some.injEq] at read
      subst read
      cases flag : v.slashed
      · simpa [flag, (slashValidator_slashedFlag slashed).1] using bound
      · simp [isSlashableValidator, flag] at slashable
    · omega
  · have folded := foldlM_slashIfSlashable_of_processAttesterSlashing ok
    have read : slashedFlag s i = .ok v.slashed := by
      simp [slashedFlag, getValidator, found, Except.map]
    have bound := slashIfSlashable_balance_le i _ false true folded
    rw [read] at bound
    cases slashedV : v.slashed <;> simpa [slashedV] using bound

private theorem intervalLoss_SlashingSite.credit {a b : ForkedBeaconState preset} {credit : Nat}
    (site : intervalLoss_SlashingSite config checks a b credit) :
    credit ≤ ∑ i ∈ Finset.range a.state.validators.data.size,
      if !(a.state.validators.data[i]?.map (·.slashed)).getD true &&
          (b.state.validators.data[i]?.map (·.slashed)).getD false then effectiveAt a i /
        (EthLib.Consensus.parameters preset a.fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat else 0 := by
  cases site with
  | delayed _ => exact Nat.zero_le _
  | proposer ok limits => exact slashingLimits_support (.inl ⟨_, rfl, ok⟩) limits
  | attester ok limits => exact slashingLimits_support (.inr ⟨_, rfl, ok⟩) limits

/-- A slashing site lowers a key only when it slashes it, unless its delayed penalty is due. -/
private theorem intervalLoss_SlashingSite.balance_le {a b : ForkedBeaconState preset} {credit : Nat}
    -- The slashings of an epoch, a proposer slashing or an attester slashing take `a` to `b`.
    (site : intervalLoss_SlashingSite config checks a b credit)
    -- Each position of the registry of `a` fits a 64-bit validator index.
    (indexable : a.state.RegistryIndexable)
    -- The validator at index `i` is `v` in `a`.
    (i : ValidatorIndex) (v : Validator) (found : a.state.validators.data[i.toNat]? = some v)
    -- The delayed slashing penalty of `v` is not due at the current epoch of `a`.
    (notDue : ¬ SlashingPenaltyDue preset (getCurrentEpoch a.state) v) :
    -- The balance at `i` falls by at most the amount below.
    actualBalanceAt a i.toNat ≤ actualBalanceAt b i.toNat +
      -- If `v` is unslashed and `i` is slashed in `b`, it is the effective balance over a quotient.
      if v.slashed = false ∧ slashedFlag b.state i = .ok true then effectiveAt a i.toNat /
        -- The quotient is the minimum slashing penalty quotient.
        (EthLib.Consensus.parameters preset a.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat
      -- Otherwise it is zero: the balance stays or grows.
      else 0 := by
  cases site with
  | delayed ok =>
    have kept := intervalLoss_delayed_slashing indexable ok i.toNat v found notDue
    dsimp only at kept ⊢
    omega
  | proposer ok _ => exact intervalLoss_initial_slashing_balance (.inl ⟨_, ok⟩) i v found
  | attester ok _ => exact intervalLoss_initial_slashing_balance (.inr ⟨_, ok⟩) i v found

/-- A slashing site lowers a key unslashed at its start only if it slashes that key. -/
private theorem intervalLoss_SlashingSite.debit {a b : ForkedBeaconState preset} {credit : Nat}
    -- The slashings of an epoch, a proposer slashing or an attester slashing take `a` to `b`.
    (site : intervalLoss_SlashingSite config checks a b credit)
    -- Each position of the registry of `a` fits a 64-bit validator index.
    (indexable : a.state.RegistryIndexable)
    -- The validator at index `i` is unslashed in `a`.
    (i : ValidatorIndex) (unslashed : slashedFlag a.state i = .ok false) :
    -- The balance at `i` falls by at most the amount below.
    actualBalanceAt a i.toNat ≤ actualBalanceAt b i.toNat +
      -- If `i` is slashed in `b`, it is the effective balance in `a` over a quotient.
      if slashedFlag b.state i = .ok true then effectiveAt a i.toNat /
        -- The quotient is the minimum slashing penalty quotient.
        (EthLib.Consensus.parameters preset a.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat
      -- Otherwise it is zero: the balance stays or grows.
      else 0 := by
  cases found : getValidator a.state i with
  | error _ => simp [slashedFlag, found, Except.map] at unslashed
  | ok v =>
    simp [slashedFlag, found, Except.map] at unslashed
    simpa [unslashed] using site.balance_le indexable i v (getValidator_eq_ok_iff.mp found)
      (by simp [SlashingPenaltyDue, unslashed])

/-- Block slashings cannot apply an initial penalty to an already-slashed key. -/
theorem _root_.EthLib.Consensus.Step.block_balanceEvents_slashed_nondebit {fork : Fork}
    -- Two states `s` and `t` of one fork, and an execution engine.
    {s t : BeaconState preset fork} {engine : ExecutionEngine preset fork}
    -- Take a signed block `signed` of the fork; no fork upgrade is due at `s`.
    {signed : SignedBeaconBlock preset fork} {due : upgradeDue config ⟨fork, s⟩ = false}
    -- The signed block takes `s` to `t`, with the execution engine.
    {ok : applySignedBlock config checks engine s signed true = .ok t}
    {events : List (BalanceEvent preset)}
    -- The replay of that block step gives the balance events `events`.
    (replayed : (Step.block engine signed due ok).balanceEvents = .ok events) :
    -- Take each slashing event, and the validator `v` at an index `i` before it.
    ∀ e ∈ events, e.source = .slashings → ∀ (i : ValidatorIndex) (v : Validator),
      -- Assume `v` is at `i` before the event and is already slashed.
      e.before.state.validators.data[i.toNat]? = some v → v.slashed = true →
        -- Then the balance at `i` does not fall over the event.
        actualBalanceAt e.before i.toNat ≤ actualBalanceAt e.after i.toNat := by
  have sites := intervalLoss_block_sites replayed
  intro e member source i v found slashed
  obtain ⟨a, b, before, after, _, _, _, _, operation, _⟩ := sites.2.2 e member
  rcases e with ⟨tag, start, finish, credit, debit⟩
  dsimp only at before after
  subst start
  subst finish
  have bound := intervalLoss_initial_slashing_balance (operation source).2 i v found
  simpa [slashed] using bound

/-- The Gloas replay of a block records no penalty or inactivity event. -/
private theorem gloasBlockBalanceReplay_no_penalties {fork : Fork}
    {s : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {post : BalanceReplay preset fork}
    (replayed : gloasBlockBalanceReplay (config := config) (checks := checks) gloas engine
      s block = .ok post) :
    ∀ e ∈ post.2, e.source ≠ .penalties ∧ e.source ≠ .inactivity := by
  let P : BalanceEvent preset → Prop := fun e =>
    e.source ≠ .penalties ∧ e.source ≠ .inactivity
  simp only [gloasBlockBalanceReplay, bind_ok_iff] at replayed
  obtain ⟨paid, paidOk, headed, headedOk, executed, executedOk, revealed, revealedOk, voted,
    votedOk, proposed, proposedOk, slashed, slashedOk, attested, attestedOk, exited, exitedOk,
    changed, changedOk, payloads, payloadsOk, syncOk⟩ := replayed
  -- Each recorded source is neither a penalty nor an inactivity source.
  have record {source : BalanceSource}
      {limits : BeaconState preset fork → Except TransitionError (Nat × Nat)}
      {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
      {pre post : BalanceReplay preset fork} (kept : source ≠ .penalties ∧ source ≠ .inactivity)
      (prior : ∀ e ∈ pre.2, P e) (ok : recordBalance source limits action pre = .ok post) :
      ∀ e ∈ post.2, P e :=
    intervalLoss_record_event P prior (fun _ _ _ _ _ => kept) ok
  have fold {α : Type} {source : BalanceSource} (kept : source ≠ .penalties ∧ source ≠ .inactivity)
      {limits : α → BeaconState preset fork → Except TransitionError (Nat × Nat)}
      {action : α → BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
      {xs : List α} {pre post : BalanceReplay preset fork} (prior : ∀ e ∈ pre.2, P e)
      (ok : xs.foldlM (fun pre x => recordBalance source (limits x) (action x) pre) pre =
        .ok post) : ∀ e ∈ post.2, P e :=
    foldlM_ok_invariant (fun pre => ∀ e ∈ pre.2, P e)
      (fun _ _ _ prior ok => record kept prior ok) prior ok
  have start : ∀ e ∈ (s, ([] : List (BalanceEvent preset))).2, P e := by simp
  -- The passes run in the order of the replay.
  --
  -- The payload of the parent records only events of the excess source.
  have paidFree : ∀ e ∈ paid.2, P e := fun e member =>
    (parentBalanceReplay_sources paidOk e member).elim (by simp) fun excess => by
      simp only [P, excess]
      decide
  have one := intervalLoss_carry_event P paidFree headedOk
  have two := intervalLoss_carry_event P (record (by decide) one executedOk) revealedOk
  -- The vote runs only before Heze.
  have votedFree : ∀ e ∈ voted.2, P e := by
    split at votedOk
    · exact intervalLoss_carry_event P two votedOk
    · simp only [pure, Except.pure, Except.ok.injEq] at votedOk
      exact votedOk ▸ two
  have three := fold (by decide) (fold (by decide) votedFree proposedOk) slashedOk
  have four := intervalLoss_carry_event P (intervalLoss_carry_event P
    (fold (by decide) three attestedOk) exitedOk) changedOk
  have five := intervalLoss_carry_event P four payloadsOk
  -- PQ has no sync aggregate.
  split at syncOk
  · exact record (by decide) five syncOk
  · cases syncOk
    exact five

/-- A successfully replayed block records no penalty or inactivity event. -/
theorem _root_.EthLib.Consensus.Step.block_balanceEvents_no_penalties {fork : Fork}
    {s t : BeaconState preset fork} {engine : ExecutionEngine preset fork}
    {signed : SignedBeaconBlock preset fork} {due : upgradeDue config ⟨fork, s⟩ = false}
    {ok : applySignedBlock config checks engine s signed true = .ok t}
    {events : List (BalanceEvent preset)}
    (replayed : (Step.block engine signed due ok).balanceEvents = .ok events) :
    ∀ e ∈ events, e.source ≠ .penalties ∧ e.source ≠ .inactivity := by
  by_cases early : fork < .glamsterdam
  swap
  · -- From Gloas the Gloas replay runs.
    exact gloasBlockBalanceReplay_no_penalties
      (Step.balanceEvents_block_gloas (Nat.le_of_not_lt early) replayed)
  intro e mem
  obtain ⟨_, _, _, _, _, _, _, _, _, _, free, _⟩ :=
    (intervalLoss_sites_block early engine signed.message (Step.balanceEvents_block early
        replayed)).2.2 e mem
  exact free

/-- A slashing site lowers no key that is unslashed at both its ends. -/
private theorem intervalLoss_SlashingSite.nondebit {a b : ForkedBeaconState preset} {credit : Nat}
    -- The slashings of an epoch, a proposer slashing or an attester slashing take `a` to `b`.
    (site : intervalLoss_SlashingSite config checks a b credit)
    -- Each position of the registry of `a` fits a 64-bit validator index.
    (indexable : a.state.RegistryIndexable)
    -- An index `i` and its validators `v` and `w`.
    (i : ValidatorIndex) (v w : Validator)
    -- The validator at `i` is `v` in `a`.
    (before : a.state.validators.data[i.toNat]? = some v)
    -- The validator at `i` is `w` in `b`.
    (after : b.state.validators.data[i.toNat]? = some w)
    -- The validator `v` is unslashed.
    (first : v.slashed = false)
    -- The validator `w` is unslashed.
    (last : w.slashed = false) :
    -- The balance at `i` does not fall.
    actualBalanceAt a i.toNat ≤ actualBalanceAt b i.toNat := by
  simpa [slashedFlag, getValidator, after, last, Except.map] using
    site.debit indexable i (by simp [slashedFlag, getValidator, before, first, Except.map])

/-- At every fork, the execution part of a block pays the expected withdrawals or keeps balances. -/
private theorem intervalLoss_execution_balance {fork : Fork} {s t : BeaconState preset fork}
    -- An execution engine, and the body of a block.
    {engine : ExecutionEngine preset fork} {body : BeaconBlockBody preset fork}
    -- The fork is Bellatrix or later.
    {bellatrix : .bellatrix ≤ fork}
    -- The execution part of the block takes `s` to `t`.
    (ok : processBlockExecution config checks engine s body bellatrix = .ok t) :
    -- Either the fork is before Capella, or at Gloas or later.
    ((fork < .shapella ∨ .glamsterdam ≤ fork) ∧
        -- Every balance then stays.
        ∀ i, actualBalanceAt ⟨fork, t⟩ i = actualBalanceAt ⟨fork, s⟩ i) ∨
      -- Or the fork is Capella or later, and `s` expects the withdrawals `expected`.
      ∃ (capella : .shapella ≤ fork) (expected : ExpectedWithdrawals),
        getExpectedWithdrawals s capella = .ok expected ∧
        -- Then, before Gloas or at a non-builder index, the balance drops by those withdrawals.
        ∀ i : ValidatorIndex, (fork < .glamsterdam ∨ isBuilderIndex i = false) →
          actualBalanceAt ⟨fork, t⟩ i.toNat =
            actualBalanceAt ⟨fork, s⟩ i.toNat - withdrawnFrom expected.withdrawals i := by
  obtain ⟨run, rfl⟩ := processBlockExecution_ok ok
  -- The fields written after the withdrawals keep the balances.
  have written (i : Nat) : actualBalanceAt ⟨fork, run.result⟩ i =
      actualBalanceAt ⟨fork, run.withdrawn⟩ i := rfl
  by_cases capella : .shapella ≤ fork
  · have withdrawnOk := run.withdrawnOk capella
    rcases processWithdrawals_balance_any_fork withdrawnOk with
      ⟨⟨gloas, -⟩, same⟩ | ⟨expected, found, paid⟩
    · -- From Gloas, after a parent without its payload, the withdrawals keep the state.
      exact .inl ⟨.inr gloas, fun i => by rw [written, same]⟩
    refine .inr ⟨capella, expected, found, fun i named => ?_⟩
    rw [written]
    cases read : s.balances.data[i.toNat]? with
    | none =>
      have sizes := (sameSizes_processWithdrawals withdrawnOk).2
      have outside := Array.getElem?_eq_none_iff.mp read
      have gone : run.withdrawn.balances.data[i.toNat]? = none :=
        Array.getElem?_eq_none_iff.mpr (by omega)
      simp [actualBalanceAt, read, gone]
    | some balance =>
      simp [(paid named read).2, actualBalanceAt, read]
  · -- Before Capella no withdrawals run, and the fields written after them keep the balances.
    have same := run.withdrawnBefore (Nat.lt_of_not_le capella)
    refine .inl ⟨.inl (Nat.lt_of_not_le capella), fun i => ?_⟩
    rw [written, same]

/-- At every fork, only reward, sync, slashing, deposit and consolidation events have credit. -/
theorem _root_.EthLib.Consensus.Step.balanceEvents_credit_sources_any_fork
    {x y : ForkedBeaconState preset} (step : Step config checks x y)
    -- The step does not cross into PQ.
    (within : PqUncrossed x.fork y.fork) (holds : Invariant x.state)
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events) :
    ∀ e ∈ events, x.fork ≤ e.before.fork ∧
      (0 < e.creditLimit → e.source = .rewards ∨ e.source = .sync ∨
        e.source = .slashings ∨ e.source = .deposits ∨ e.source = .consolidations) := by
  intro e member
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, kind, _, _, _, fork, _⟩ :=
    (intervalLoss_step_sites step within holds replayed).1 e member
  refine ⟨fork, ?_⟩
  intro positive
  have zero : (e.source = .withdrawals ∨ e.source = .excess ∨ e.source = .penalties ∨
      e.source = .inactivity ∨ e.source = .crossing) → e.creditLimit = 0 := by
    rcases kind with crossing | block | epoch
    · exact fun _ => crossing.2.2.2
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, zero⟩ := block
      exact zero
    · exact epoch.2.2.2.2
  cases source : e.source <;> simp_all

/-- Before Heze, only reward, sync, slashing, deposit and consolidation events have credit. -/
theorem _root_.EthLib.Consensus.Step.balanceEvents_credit_sources_of_lt_hegota
    {x y : ForkedBeaconState preset} (step : Step config checks x y)
    (early : y.fork < .hegota) (holds : Invariant x.state)
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events) :
    ∀ e ∈ events, x.fork ≤ e.before.fork ∧
      (0 < e.creditLimit → e.source = .rewards ∨ e.source = .sync ∨
        e.source = .slashings ∨ e.source = .deposits ∨ e.source = .consolidations) :=
  step.balanceEvents_credit_sources_any_fork (.inl (Nat.lt_trans early (by decide))) holds replayed

/-- Before Gloas, only reward, sync, slashing, deposit and consolidation events have credit. -/
theorem _root_.EthLib.Consensus.Step.balanceEvents_credit_sources
    {x y : ForkedBeaconState preset} (step : Step config checks x y)
    (early : y.fork < .glamsterdam) (holds : Invariant x.state)
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events) :
    ∀ e ∈ events, x.fork ≤ e.before.fork ∧
      (0 < e.creditLimit → e.source = .rewards ∨ e.source = .sync ∨
        e.source = .slashings ∨ e.source = .deposits ∨ e.source = .consolidations) :=
  step.balanceEvents_credit_sources_any_fork (.inl (Nat.lt_trans early (by decide))) holds replayed

/-- At every fork, a withdrawals event follows the header and pays withdrawals or keeps balances. -/
theorem _root_.EthLib.Consensus.Step.balanceEvents_withdrawals_any_fork
    -- A step takes `x` to `y`.
    {x y : ForkedBeaconState preset} (step : Step config checks x y)
    -- The step does not cross into PQ.
    (within : PqUncrossed x.fork y.fork)
    -- The state `x` has the properties that each valid block keeps.
    (holds : Invariant x.state)
    -- The replay of the step gives the balance events `events`.
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events) :
    -- Each withdrawals event has a block, and starts at a state `s` of the fork of `x`.
    ∀ e ∈ events, e.source = .withdrawals → ∃ (block : BeaconBlock preset x.fork)
      (s : BeaconState preset x.fork), e.before = ⟨x.fork, s⟩ ∧
      -- Before Gloas, the header of the block takes `x` to `s`.
      ((x.fork < .glamsterdam ∧ processBlockHeader x.state block = .ok s) ∨
        -- From Gloas, the payload of the parent runs first, and then the header leads to `s`.
        ∃ (gloas : .glamsterdam ≤ x.fork) (parented : BeaconState preset x.fork),
          processParentExecutionPayload config checks x.state gloas block.body = .ok parented ∧
            processBlockHeader parented block = .ok s) ∧
      -- Either the fork is before Capella or at Gloas or later, and every balance stays.
      (((x.fork < .shapella ∨ .glamsterdam ≤ x.fork) ∧
          ∀ i, actualBalanceAt e.after i = actualBalanceAt e.before i) ∨
        -- Or the fork is Capella or later, and `s` expects the withdrawals `expected`.
        ∃ (capella : .shapella ≤ x.fork) (expected : ExpectedWithdrawals),
          getExpectedWithdrawals s capella = .ok expected ∧
          -- Then, before Gloas or at a non-builder index, the balance drops by those withdrawals.
          ∀ i : ValidatorIndex, (x.fork < .glamsterdam ∨ isBuilderIndex i = false) →
            actualBalanceAt e.after i.toNat =
              actualBalanceAt e.before i.toNat - withdrawnFrom expected.withdrawals i) := by
  intro e member source
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, kind, _⟩ :=
    (intervalLoss_step_sites step within holds replayed).1 e member
  rcases kind with crossing | ⟨s, t, atStart, atEnd, -, paid, -, -, -⟩ | epoch
  · rw [crossing.1] at source; cases source
  · obtain ⟨block, engine, bellatrix, header, executed⟩ := paid source
    refine ⟨block, s, atStart, header, ?_⟩
    rw [atStart, atEnd]
    exact intervalLoss_execution_balance executed
  · exact absurd source epoch.1

/-- From Gloas, the execution stage keeps every balance after a parent without its payload. -/
private theorem intervalLoss_execution_parentEmpty {fork : Fork} {s t : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork}
    (ok : processBlockExecution config checks engine s body bellatrix = .ok t)
    (gloas : .glamsterdam ≤ fork) (empty : isParentBlockFull s gloas = false) (i : Nat) :
    actualBalanceAt ⟨fork, t⟩ i = actualBalanceAt ⟨fork, s⟩ i := by
  obtain ⟨run, rfl⟩ := processBlockExecution_ok ok
  -- The fields written after the withdrawals keep the balances.
  have written : actualBalanceAt ⟨fork, run.result⟩ i =
      actualBalanceAt ⟨fork, run.withdrawn⟩ i := rfl
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) gloas
  have withdrawnOk := run.withdrawnOk capella
  have same : s = run.withdrawn :=
    Except.ok.inj ((processWithdrawals_of_parentEmpty (capella := capella) _ gloas empty).symm.trans
      withdrawnOk)
  rw [written, ← same]

/-- From Gloas, a withdrawals event keeps every balance after a parent without its payload. -/
theorem _root_.EthLib.Consensus.Step.balanceEvents_withdrawals_parentEmpty
    {x y : ForkedBeaconState preset} (step : Step config checks x y)
    -- The step does not cross into PQ.
    (within : PqUncrossed x.fork y.fork) (holds : Invariant x.state)
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events) :
    ∀ e ∈ events, e.source = .withdrawals → ∀ gloas : .glamsterdam ≤ e.before.fork,
      isParentBlockFull e.before.state gloas = false →
        ∀ i, actualBalanceAt e.after i = actualBalanceAt e.before i := by
  intro e member source gloas empty i
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, kind, _⟩ :=
    (intervalLoss_step_sites step within holds replayed).1 e member
  rcases kind with crossing | ⟨s, t, atStart, atEnd, -, paid, -, -, -⟩ | epoch
  · rw [crossing.1] at source; cases source
  · obtain ⟨block, engine, bellatrix, header, executed⟩ := paid source
    rcases e with ⟨tag, start, finish, debit, credit⟩
    dsimp only at atStart atEnd gloas empty ⊢
    subst atStart atEnd
    exact intervalLoss_execution_parentEmpty executed gloas empty i
  · exact absurd source epoch.1

/-- The balance events of a step, read per key, at every fork. -/
theorem _root_.EthLib.Consensus.Step.balanceEvents_sites_any_fork
    {x y : ForkedBeaconState preset}
    -- A step takes `x` to `y`.
    (step : Step config checks x y)
    -- The step does not cross into PQ.
    (within : PqUncrossed x.fork y.fork)
    -- The state `x` has the properties that each valid block keeps.
    (holds : Invariant x.state)
    -- `MIN_ACTIVATION_BALANCE` is at most `MAX_EFFECTIVE_BALANCE_ELECTRA`.
    (compounding : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    {events : List (BalanceEvent preset)}
    -- The replay of the step gives the balance events `events`.
    (replayed : step.balanceEvents = .ok events) :
    -- Each event `e` of the replay has the properties below.
    ∀ e ∈ events,
      -- Take a slashing event and an index `i` of the registry at the start of the step.
      (e.source = .slashings → ∀ i : ValidatorIndex, i.toNat < x.state.validators.data.size →
        -- Assume the key at `i` is unslashed at the start of the event.
        slashedFlag e.before.state i = .ok false →
        -- Then the balance at `i` falls by at most the amount below.
        actualBalanceAt e.before i.toNat ≤ actualBalanceAt e.after i.toNat +
          -- If the event slashes the key, it is its effective balance at `x` over a quotient.
          if slashedFlag e.after.state i = .ok true then effectiveAt x i.toNat /
            -- The quotient is the minimum slashing penalty quotient.
            (EthLib.Consensus.parameters preset x.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat
          -- Otherwise it is zero, so only a slashing of the key lowers its balance.
          else 0) ∧
      -- A withdrawals event has a block, and starts at a state `s` of the fork of `x`.
      (e.source = .withdrawals → ∃ (block : BeaconBlock preset x.fork)
        (s : BeaconState preset x.fork), e.before = ⟨x.fork, s⟩ ∧
        -- Before Gloas, the header of the block takes `x` to `s`.
        ((x.fork < .glamsterdam ∧ processBlockHeader x.state block = .ok s) ∨
          -- Or the fork is Gloas or later, with a state `parented`.
          ∃ (gloas : .glamsterdam ≤ x.fork) (parented : BeaconState preset x.fork),
            -- The payload of the parent runs first, and takes `x` to `parented`.
            processParentExecutionPayload config checks x.state gloas block.body = .ok parented ∧
              -- The header of the block then takes `parented` to `s`.
              processBlockHeader parented block = .ok s) ∧
        -- Either the fork is before Capella or at Gloas or later, and every balance stays.
        (((x.fork < .shapella ∨ .glamsterdam ≤ x.fork) ∧
            ∀ i, actualBalanceAt e.after i = actualBalanceAt e.before i) ∨
          -- Or the fork is Capella or later, with expected withdrawals `expected`.
          ∃ (capella : .shapella ≤ x.fork) (expected : ExpectedWithdrawals),
            -- The state `s` expects the withdrawals `expected`.
            getExpectedWithdrawals s capella = .ok expected ∧
            -- Then, before Gloas or at a non-builder index, the balance drops by those withdrawals.
            ∀ i : ValidatorIndex, (x.fork < .glamsterdam ∨ isBuilderIndex i = false) →
              actualBalanceAt e.after i.toNat =
                actualBalanceAt e.before i.toNat - withdrawnFrom expected.withdrawals i)) ∧
      -- A consolidation request event either keeps the balance at each index.
      (e.source = .excess → ∀ i, actualBalanceAt e.after i = actualBalanceAt e.before i ∨
        -- Or it caps that balance at the activation balance.
        (actualBalanceAt e.after i =
            min (actualBalanceAt e.before i) preset.MIN_ACTIVATION_BALANCE.toNat ∧
          -- It caps only a key whose cap at the step's start is at most the activation balance.
          ∀ v, x.state.validators.data[i]? = some v →
            maxEffectiveBalanceAtFork preset x.fork v ≤ preset.MIN_ACTIVATION_BALANCE)) ∧
      -- Rewards and deposits lower no balance of the registry at the start of the step.
      (e.source = .rewards ∨ e.source = .deposits → ∀ i, i < x.state.validators.data.size →
        -- Then the balance at `i` does not fall over the event.
        actualBalanceAt e.before i ≤ actualBalanceAt e.after i) ∧
      -- Take a pending consolidations event, an index `i` and a validator `v`.
      (e.source = .consolidations → ∀ (i : Nat) (v : Validator),
        -- Assume `v` is at `i` at the start of the event.
        e.before.state.validators.data[i]? = some v →
        -- Assume `v` is slashed, or is not withdrawable in the epoch after the event's start.
        (v.slashed = true ∨ getCurrentEpoch e.before.state + 1 < v.withdrawableEpoch) →
        actualBalanceAt e.before i ≤ actualBalanceAt e.after i) ∧
      -- Take a slashing event, an index `i` and a validator `v`.
      (e.source = .slashings → ∀ (i : ValidatorIndex) (v : Validator),
        -- Assume `v` is at `i` at the start of the event and is already slashed.
        e.before.state.validators.data[i.toNat]? = some v → v.slashed = true →
        -- Assume the slashing penalty of `v` is not due at the epoch of the event's start.
        ¬ SlashingPenaltyDue preset (getCurrentEpoch e.before.state) v →
        actualBalanceAt e.before i.toNat ≤ actualBalanceAt e.after i.toNat) ∧
      -- A fork crossing records an event only at the upgrade from Deneb to Electra.
      (e.source = .crossing → e.before.fork = .dencun ∧ .pectra ≤ e.after.fork) ∧
      -- Exits are ordered before each event.
      ExitsOrdered e.before.state ∧
      -- The registry lifecycle holds from `x` to the event, across it and from it to `y`.
      RegistryLifecycle x.state e.before.state ∧
      RegistryLifecycle e.before.state e.after.state ∧
      RegistryLifecycle e.after.state y.state ∧
      -- Slashed persistence holds from `x` to the event, across it and from it to `y`.
      SlashedPersistence x.state e.before.state ∧
      SlashedPersistence e.before.state e.after.state ∧
      SlashedPersistence e.after.state y.state ∧
      -- Each registry index becomes slashed in at most one event.
      (∀ i : Nat, (events.countP fun event =>
        !(event.before.state.validators.data[i]?.map (·.slashed)).getD true &&
          (event.after.state.validators.data[i]?.map (·.slashed)).getD false) ≤ 1) ∧
      -- A slashing credit limit is supported by newly slashed keys at that site.
      (e.source = .slashings → e.creditLimit ≤
        ∑ i ∈ Finset.range e.before.state.validators.data.size,
          if !(e.before.state.validators.data[i]?.map (·.slashed)).getD true &&
              (e.after.state.validators.data[i]?.map (·.slashed)).getD false then
            effectiveAt e.before i /
              (EthLib.Consensus.parameters preset
                e.before.fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat else 0) ∧
      -- A positive slashing credit limit has the step's initial effective balances at every index.
      (e.source = .slashings → 0 < e.creditLimit →
        ∀ i : Nat, effectiveAt e.before i = effectiveAt x i) ∧
      -- A slashing event with a positive credit limit starts at the fork of `x`.
      (e.source = .slashings → 0 < e.creditLimit → e.before.fork = x.fork) ∧
      -- The event starts at an epoch at most the current epoch of `y`.
      (getCurrentEpoch e.before.state).toNat ≤ (getCurrentEpoch y.state).toNat ∧
      -- A pending consolidations event starts at an epoch before the current epoch of `y`.
      (e.source = .consolidations →
        (getCurrentEpoch e.before.state).toNat < (getCurrentEpoch y.state).toNat) ∧
      -- A fork crossing event occurs only in a step from before Electra to Electra or later.
      (e.source = .crossing → x.fork < .pectra ∧ .pectra ≤ y.fork) := by
  have final : y.state.RegistryIndexable :=
    (Run.invariant holds (Run.nil.snoc step)).registryIndexable
  intro e member
  have sites := intervalLoss_step_sites step within holds replayed
  obtain ⟨grown, duringLife, finalLife, ordered, _, _, epochBound,
    duringSlashed, finalSlashed, site, forkLe, kind, prefixSlashed, pendingEpoch, crossed, _⟩ :=
      sites.1 e member
  have indexable : e.before.state.RegistryIndexable :=
    Nat.le_trans duringLife.size_le (Nat.le_trans finalLife.size_le final)
  -- An event of a block or an epoch has the plain facts; a crossing has the upgrade.
  have plain : (e.source = .crossing ∧ e.before.fork = .dencun ∧ .pectra ≤ e.after.fork) ∨
      intervalLoss_Plain e := by
    rcases kind with crossing | ⟨_, _, _, _, _, _, _, plain, _⟩ | epoch
    · exact .inl ⟨crossing.1, crossing.2.1, crossing.2.2.1⟩
    · exact .inr plain
    · exact .inr epoch.2.2.2.1
  have bridge : e.source = .slashings → 0 < e.creditLimit →
      (∀ i : Nat, effectiveAt e.before i = effectiveAt x i) ∧ e.before.fork = x.fork := by
    intro source positive
    rcases kind with crossing | ⟨s, t, atStart, _, keep, _, _, _, size, _⟩ | epoch
    · rw [crossing.1] at source; cases source
    · refine ⟨?_, by rw [atStart]⟩
      intro i
      rw [atStart]
      by_cases inside : i < x.state.validators.data.size
      · exact keep.1 i inside
      · simp [effectiveAt, (size source).1, Nat.le_of_not_lt inside]
    · obtain ⟨_, a, b, atStart, atEnd, slashOk⟩ := epoch.2.2.1 source
      have same := EpochStage.Edge.validators_eq (config := config) (checks := checks)
        (stage := .slashings) slashOk ⟨nofun, nofun, nofun⟩
      have bound := (site source).credit
      rw [atStart, atEnd, same] at bound
      have zero (j : Nat) :
          (!(a.validators.data[j]?.map (·.slashed)).getD true &&
            (a.validators.data[j]?.map (·.slashed)).getD false) = false := by
        cases found : a.validators.data[j]? with
        | none => simp
        | some v => cases flag : v.slashed <;> simp [flag]
      simp only [zero, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero] at bound
      omega
  refine ⟨fun source i inside unslashed => ?_, fun source => ?_, fun source i => ?_,
    fun source i inside => ?_, fun source i v found waiting => ?_,
    fun source i v found slashed due => by
      simpa [slashed] using (site source).balance_le indexable i v found due,
    (fun source => ?_), ordered, grown, duringLife, finalLife, prefixSlashed,
    duringSlashed, finalSlashed, sites.2, (fun source => (site source).credit),
    (fun source positive => (bridge source positive).1),
    (fun source positive => (bridge source positive).2), epochBound, pendingEpoch, crossed⟩
  rotate_left 3
  · rcases plain with crossing | plain
    · rcases source with source | source <;> rw [crossing.1] at source <;> cases source
    · rcases source with source | source
      · exact plain.1 source i (Nat.lt_of_lt_of_le inside grown.size_le)
      · exact plain.2.1 source i (Nat.lt_of_lt_of_le inside grown.size_le)
  · rcases plain with crossing | plain
    · rw [crossing.1] at source; cases source
    · obtain ⟨fork, a, b, electra, atStart, atEnd, ok⟩ := plain.2.2.1 source
      rw [atStart] at found waiting
      rw [atStart, atEnd]
      exact intervalLoss_balance_le fun _ held =>
        let ⟨now, read, le⟩ := balance_processPendingConsolidations ok found waiting held
        ⟨now, read, UInt64.le_iff_toNat_le.mpr le⟩
  · rcases plain with crossing | plain
    · exact crossing.2
    · exact absurd source plain.2.2.2
  · have bound := (site source).debit indexable i unslashed
    by_cases newly : slashedFlag e.after.state i = .ok true
    · rcases kind with crossing | ⟨s, t, atStart, atEnd, keep, -, -, -, -⟩ | epoch
      · rw [crossing.1] at source; cases source
      · rw [atStart] at bound unslashed ⊢
        simp only [newly, ↓reduceIte] at bound ⊢
        rw [keep.1 i.toNat inside] at bound
        exact bound
      · obtain ⟨_, a, b, atStart, atEnd, slashOk⟩ := epoch.2.2.1 source
        have same := EpochStage.Edge.validators_eq (config := config) (checks := checks)
          (stage := .slashings) slashOk ⟨nofun, nofun, nofun⟩
        rw [atStart] at unslashed
        rw [atEnd] at newly
        simp only [slashedFlag] at unslashed newly
        rw [getValidator_of_validators_eq same, unslashed] at newly
        cases newly
    · simpa [newly] using bound
  · exact step.balanceEvents_withdrawals_any_fork within holds replayed e member source
  · rcases kind with crossing | ⟨s, t, atStart, atEnd, keep, -, request, -, -⟩ | epoch
    · rw [crossing.1] at source; cases source
    · obtain ⟨electra, request, ok⟩ := request source
      rw [atStart, atEnd]
      rcases consolidationRequest_balance ok i with same | ⟨capped, v, found, eth1⟩
      · exact .inl same
      · refine .inr ⟨capped, fun w located => ?_⟩
        obtain ⟨z, read, mono⟩ := keep.2 compounding i w located
        rw [found, Option.some.injEq] at read
        subst z
        have plain : hasCompoundingWithdrawalCredential v = false := by
          simp only [hasEth1WithdrawalCredential, beq_iff_eq] at eth1
          simp [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential, eth1,
            ETH1_ADDRESS_WITHDRAWAL_PREFIX, COMPOUNDING_WITHDRAWAL_PREFIX]
        simpa [maxEffectiveBalanceAtFork, electra, getMaxEffectiveBalance, plain] using mono
    · exact absurd source epoch.2.1

/-- The balance events of a step, read per key, before Gloas. -/
theorem _root_.EthLib.Consensus.Step.balanceEvents_sites {x y : ForkedBeaconState preset}
    -- A step takes `x` to `y`.
    (step : Step config checks x y)
    -- The state `y` is before Gloas.
    (early : y.fork < .glamsterdam)
    -- The state `x` has the properties that each valid block keeps.
    (holds : Invariant x.state)
    -- `MIN_ACTIVATION_BALANCE` is at most `MAX_EFFECTIVE_BALANCE_ELECTRA`.
    (compounding : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    {events : List (BalanceEvent preset)}
    -- The replay of the step gives the balance events `events`.
    (replayed : step.balanceEvents = .ok events) :
    -- Each event `e` of the replay has the properties below.
    ∀ e ∈ events,
      -- Take a slashing event and an index `i` of the registry at the start of the step.
      (e.source = .slashings → ∀ i : ValidatorIndex, i.toNat < x.state.validators.data.size →
        -- Assume the key at `i` is unslashed at the start of the event.
        slashedFlag e.before.state i = .ok false →
        -- Then the balance at `i` falls by at most the amount below.
        actualBalanceAt e.before i.toNat ≤ actualBalanceAt e.after i.toNat +
          -- If the event slashes the key, it is its effective balance at `x` over a quotient.
          if slashedFlag e.after.state i = .ok true then effectiveAt x i.toNat /
            -- The quotient is the minimum slashing penalty quotient.
            (EthLib.Consensus.parameters preset x.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat
          -- Otherwise it is zero, so only a slashing of the key lowers its balance.
          else 0) ∧
      -- A withdrawals event has a block, and starts at a state `s` of the fork of `x`.
      (e.source = .withdrawals → ∃ (block : BeaconBlock preset x.fork)
        (s : BeaconState preset x.fork),
        -- The event starts at `s`, and the header of the block takes `x` to `s`.
        e.before = ⟨x.fork, s⟩ ∧ processBlockHeader x.state block = .ok s ∧
        -- Either every balance stays.
        ((∀ i, actualBalanceAt e.after i = actualBalanceAt e.before i) ∨
          -- Or the fork is Capella or later, with expected withdrawals `expected`.
          ∃ (capella : .shapella ≤ x.fork) (expected : ExpectedWithdrawals),
            -- The state `s` expects the withdrawals `expected`.
            getExpectedWithdrawals s capella = .ok expected ∧
            -- Then the balance at each index drops by those withdrawals.
            ∀ i : ValidatorIndex, actualBalanceAt e.after i.toNat =
              actualBalanceAt e.before i.toNat - withdrawnFrom expected.withdrawals i)) ∧
      -- A consolidation request event either keeps the balance at each index.
      (e.source = .excess → ∀ i, actualBalanceAt e.after i = actualBalanceAt e.before i ∨
        -- Or it caps that balance at the activation balance.
        (actualBalanceAt e.after i =
            min (actualBalanceAt e.before i) preset.MIN_ACTIVATION_BALANCE.toNat ∧
          -- It caps only a key whose cap at the step's start is at most the activation balance.
          ∀ v, x.state.validators.data[i]? = some v →
            maxEffectiveBalanceAtFork preset x.fork v ≤ preset.MIN_ACTIVATION_BALANCE)) ∧
      -- Rewards and deposits lower no balance of the registry at the start of the step.
      (e.source = .rewards ∨ e.source = .deposits → ∀ i, i < x.state.validators.data.size →
        -- Then the balance at `i` does not fall over the event.
        actualBalanceAt e.before i ≤ actualBalanceAt e.after i) ∧
      -- Take a pending consolidations event, an index `i` and a validator `v`.
      (e.source = .consolidations → ∀ (i : Nat) (v : Validator),
        -- Assume `v` is at `i` at the start of the event.
        e.before.state.validators.data[i]? = some v →
        -- Assume `v` is slashed, or is not withdrawable in the epoch after the event's start.
        (v.slashed = true ∨ getCurrentEpoch e.before.state + 1 < v.withdrawableEpoch) →
        actualBalanceAt e.before i ≤ actualBalanceAt e.after i) ∧
      -- Take a slashing event, an index `i` and a validator `v`.
      (e.source = .slashings → ∀ (i : ValidatorIndex) (v : Validator),
        -- Assume `v` is at `i` at the start of the event and is already slashed.
        e.before.state.validators.data[i.toNat]? = some v → v.slashed = true →
        -- Assume the slashing penalty of `v` is not due at the epoch of the event's start.
        ¬ SlashingPenaltyDue preset (getCurrentEpoch e.before.state) v →
        actualBalanceAt e.before i.toNat ≤ actualBalanceAt e.after i.toNat) ∧
      -- A fork crossing records an event only at the upgrade from Deneb to Electra.
      (e.source = .crossing → e.before.fork = .dencun ∧ .pectra ≤ e.after.fork) ∧
      -- Exits are ordered before each event.
      ExitsOrdered e.before.state ∧
      -- The registry lifecycle holds from `x` to the event, across it and from it to `y`.
      RegistryLifecycle x.state e.before.state ∧
      RegistryLifecycle e.before.state e.after.state ∧
      RegistryLifecycle e.after.state y.state ∧
      -- Slashed persistence holds from `x` to the event, across it and from it to `y`.
      SlashedPersistence x.state e.before.state ∧
      SlashedPersistence e.before.state e.after.state ∧
      SlashedPersistence e.after.state y.state ∧
      -- Each registry index becomes slashed in at most one event.
      (∀ i : Nat, (events.countP fun event =>
        !(event.before.state.validators.data[i]?.map (·.slashed)).getD true &&
          (event.after.state.validators.data[i]?.map (·.slashed)).getD false) ≤ 1) ∧
      -- A slashing credit limit is supported by newly slashed keys at that site.
      (e.source = .slashings → e.creditLimit ≤
        ∑ i ∈ Finset.range e.before.state.validators.data.size,
          if !(e.before.state.validators.data[i]?.map (·.slashed)).getD true &&
              (e.after.state.validators.data[i]?.map (·.slashed)).getD false then
            effectiveAt e.before i /
              (EthLib.Consensus.parameters preset
                e.before.fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat else 0) ∧
      -- A positive slashing credit limit has the step's initial effective balances at every index.
      (e.source = .slashings → 0 < e.creditLimit →
        ∀ i : Nat, effectiveAt e.before i = effectiveAt x i) ∧
      -- A slashing event with a positive credit limit starts at the fork of `x`.
      (e.source = .slashings → 0 < e.creditLimit → e.before.fork = x.fork) ∧
      -- The event starts at an epoch at most the current epoch of `y`.
      (getCurrentEpoch e.before.state).toNat ≤ (getCurrentEpoch y.state).toNat ∧
      -- A pending consolidations event starts at an epoch before the current epoch of `y`.
      (e.source = .consolidations →
        (getCurrentEpoch e.before.state).toNat < (getCurrentEpoch y.state).toNat) ∧
      -- A fork crossing event occurs only in a step from before Electra to Electra or later.
      (e.source = .crossing → x.fork < .pectra ∧ .pectra ≤ y.fork) := by
  have before : x.fork < .glamsterdam := Nat.lt_of_le_of_lt step.chainStep.fork_le early
  intro e member
  obtain ⟨slash, withdrawals, rest⟩ :=
    step.balanceEvents_sites_any_fork (.inl (Nat.lt_trans early (by decide))) holds compounding
      replayed e member
  refine ⟨slash, fun source => ?_, rest⟩
  obtain ⟨block, s, atStart, ⟨-, header⟩ | ⟨gloas, -⟩, paid⟩ := withdrawals source
  · refine ⟨block, s, atStart, header, ?_⟩
    rcases paid with ⟨-, same⟩ | ⟨capella, expected, found, paid⟩
    · exact .inl same
    · exact .inr ⟨capella, expected, found, fun i => paid i (.inl before)⟩
  · exact absurd gloas (Nat.not_le_of_lt before)

/-- A consolidation request leaves a balance, or caps it at the activation balance. -/
theorem _root_.EthLib.Consensus.Step.balanceEvents_excess_cap {x y : ForkedBeaconState preset}
    -- A step takes `x` to `y`.
    (step : Step config checks x y)
    -- The step does not cross into PQ.
    (within : PqUncrossed x.fork y.fork)
    -- The state `x` has the properties that each valid block keeps.
    (holds : Invariant x.state)
    -- The replay of the step gives the balance events `events`.
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events)
    -- An event `e` is one of those events.
    (e : BalanceEvent preset) (member : e ∈ events)
    -- That event is of the excess source, and `i` is an index.
    (source : e.source = .excess) (i : Nat) :
    -- Either the balance at `i` stays over the event.
    actualBalanceAt e.after i = actualBalanceAt e.before i ∨
      -- Or it is capped at the minimum activation balance.
      (actualBalanceAt e.after i =
          min (actualBalanceAt e.before i) preset.MIN_ACTIVATION_BALANCE.toNat ∧
        -- The validator at `i` before the event then has a largest effective balance at most that.
        ∀ v, e.before.state.validators.data[i]? = some v →
          maxEffectiveBalanceAtFork preset e.before.fork v ≤
            preset.MIN_ACTIVATION_BALANCE) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, kind, -⟩ :=
    (intervalLoss_step_sites step within holds replayed).1 e member
  rcases kind with crossing | ⟨s, t, atStart, atEnd, -, -, request, -, -⟩ | epoch
  · rw [crossing.1] at source; cases source
  · obtain ⟨electra, request, ok⟩ := request source
    rw [atStart, atEnd]
    rcases consolidationRequest_balance ok i with same | ⟨capped, v, found, eth1⟩
    · exact .inl same
    · -- The request caps a key with execution credentials, whose cap is the activation balance.
      refine .inr ⟨capped, fun w located => ?_⟩
      rw [found, Option.some.injEq] at located
      subst w
      have plain : hasCompoundingWithdrawalCredential v = false := by
        simp only [hasEth1WithdrawalCredential, beq_iff_eq] at eth1
        simp [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential, eth1,
          ETH1_ADDRESS_WITHDRAWAL_PREFIX, COMPOUNDING_WITHDRAWAL_PREFIX]
      simp [maxEffectiveBalanceAtFork, electra, getMaxEffectiveBalance, plain]
  · exact absurd source epoch.2.1

/-- At a pending-consolidation event, a key keeps its withdrawable epoch or has it set late. -/
theorem _root_.EthLib.Consensus.Step.consolidation_withdrawable {x y : ForkedBeaconState preset}
    -- A step takes `x` to `y`.
    (step : Step config checks x y)
    -- The step does not cross into PQ.
    (within : PqUncrossed x.fork y.fork)
    -- The state `x` has the properties that each valid block keeps.
    (holds : Invariant x.state)
    -- The withdrawal delay is at least one epoch.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The replay of the step gives the balance events `events`.
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events)
    -- The event `e` is one of those events.
    {e : BalanceEvent preset} (member : e ∈ events)
    -- That event is of the pending-consolidation source.
    (source : e.source = .consolidations)
    -- The validator at index `i` is `v` in `x`.
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v) :
    -- Before the event, index `i` holds a validator `u`.
    ∃ u : Validator, e.before.state.validators.data[i]? = some u ∧
      -- Either its withdrawable epoch is that of `v`.
      (u.withdrawableEpoch = v.withdrawableEpoch ∨
        -- Or its withdrawable epoch is past the epoch after the current one of that state.
        (getCurrentEpoch e.before.state).toNat + 1 < u.withdrawableEpoch.toNat) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, late⟩ :=
    (intervalLoss_step_sites step within holds replayed).1 e member
  obtain ⟨u, read, same | after⟩ := late source i v found
  · exact ⟨u, read, .inl same⟩
  · exact ⟨u, read, .inr (by omega)⟩

private theorem intervalLoss_event_nondebit {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a branch continues it to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    (within : PqUncrossed x.fork y.fork)
    -- An epoch bound `high`; the current epoch of `y` is at most `high + 1`.
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The `events` are the balance events of the branch steps that start by epoch `high + 1`.
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events)
    -- An index `i` and its validators `v` and `w`.
    (i : ValidatorIndex) (v w : Validator)
    -- The validator at `i` is `v` in `x`.
    (found : x.state.validators.data[i.toNat]? = some v)
    -- The validator at `i` is `w` in `y`.
    (located : y.state.validators.data[i.toNat]? = some w)
    -- The validator `w` is unslashed.
    (unslashed : w.slashed = false)
    -- The `event` is one of those events.
    (event : BalanceEvent preset) (member : event ∈ events)
    -- That event is of the slashings source.
    (source : event.source = .slashings) :
    -- The balance at `i` does not fall over the event.
    actualBalanceAt event.before i.toNat ≤ actualBalanceAt event.after i.toNat := by
  obtain ⟨first, during, last, _⟩ := replay_event_provenance_any_fork shared tail genesis
    within high endEpoch events replayed event member
  obtain ⟨before, beforeFound, _⟩ := first.validators i.toNat v found
  obtain ⟨after, afterFound, _⟩ := during.validators i.toNat before beforeFound
  obtain ⟨eventKeeps, finalKeeps, site⟩ := intervalLoss_event_slashed shared tail genesis
    within high endEpoch events replayed event member
  -- The registry only grows to `y`, whose positions fit 64 bits.
  have indexable : event.before.state.RegistryIndexable :=
    (during.trans last).size_le.trans
      (run_justified_separated (shared.append tail) genesis).1.registryIndexable
  have notSlashed {f : Fork} {s : BeaconState preset f} (keeps : SlashedPersistence s y.state)
      (v : Validator) (found : s.validators.data[i.toNat]? = some v) : v.slashed = false := by
    cases flag : v.slashed with
    | false => rfl
    | true =>
      obtain ⟨last, lastFound, slashed⟩ := keeps i.toNat v found flag
      have same := Option.some.inj (lastFound.symm.trans located)
      subst last
      simp [unslashed] at slashed
  exact (site source).nondebit indexable i before after beforeFound afterFound
    (notSlashed (eventKeeps.trans finalKeeps) before beforeFound)
    (notSlashed finalKeeps after afterFound)

private theorem intervalLoss_rounding (before after deficit increment : Nat)
    (positive : 0 < increment) (alignedBefore : before % increment = 0)
    (alignedAfter : after % increment = 0)
    (bound : before - after ≤ deficit + (increment - 1)) :
    before - after ≤ if deficit = 0 then 0 else deficit + increment - 1 := by
  split
  · rename_i zero
    have divides : increment ∣ before - after :=
      Nat.dvd_sub (Nat.dvd_of_mod_eq_zero alignedBefore) (Nat.dvd_of_mod_eq_zero alignedAfter)
    by_cases loss : 0 < before - after
    · have least := Nat.le_of_dvd loss divides
      omega
    · omega
  · omega

/-- Every effective balance of a reachable state is a whole number of increments.

This holds when the largest effective balances of the preset are whole numbers of increments. -/
theorem reachable_effective_alignment {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (aligned : MaxEffectiveBalancesAligned preset) (v : Validator)
    (found : v ∈ x.state.validators.data.toList) :
    v.effectiveBalance.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 := by
  have member : v ∈ x.state.validators.data := by simpa using found
  obtain ⟨i, hi, eq⟩ := Array.mem_iff_getElem.mp member
  have read : x.state.validators.data[i]? = some v := by simp [hi, eq]
  simpa [effectiveAt, read] using (run.invariant genesis.invariant).effective_aligned aligned i

namespace Internal

/-- A key is in the recent support of a state: active at its current or previous epoch. -/
def Recent (i : Nat) (s : ForkedBeaconState preset) : Prop :=
  ∃ v, s.state.validators.data[i]? = some v ∧
    (isActiveValidator v (getCurrentEpoch s.state) = true ∨
      isActiveValidator v (getPreviousEpoch s.state) = true)

/-- A slashing event, or an event out of the recent support, charges a key nothing. -/
theorem reference_zero (i : Nat) (e : BalanceEvent preset)
    (quiet : e.source = .slashings ∨ ¬ Recent i e.before) :
    referenceDebit i e = 0 ∧ referenceCredit i e = 0 := by
  unfold referenceDebit referenceCredit
  by_cases slash : e.source = .slashings
  · simp [slash]
  · have absent := quiet.resolve_left slash
    cases found : e.before.state.validators.data[i]? with
    | none => simp [slash]
    | some v =>
      have off : ¬ (isActiveValidator v (getCurrentEpoch e.before.state) = true ∨
          isActiveValidator v (getPreviousEpoch e.before.state) = true) :=
        fun on => absent ⟨v, found, on⟩
      simp only [not_or, Bool.not_eq_true] at off
      simp [slash, off.1, off.2]

/-- Another event in the recent support charges a key its balance change. -/
theorem reference_live (i : Nat) (e : BalanceEvent preset)
    (slash : e.source ≠ .slashings) (recent : Recent i e.before) :
    referenceDebit i e = actualBalanceAt e.before i - actualBalanceAt e.after i ∧
      referenceCredit i e = actualBalanceAt e.after i - actualBalanceAt e.before i := by
  obtain ⟨v, found, on⟩ := recent
  unfold referenceDebit referenceCredit
  simp [slash, found, on]

/-- The balances of a key along events from `b` to `c`, each event starting where the last ends. -/
def Linked (i : Nat) : Nat → Nat → List (BalanceEvent preset) → Prop
  | b, c, [] => c = b
  | b, c, e :: rest => actualBalanceAt e.before i = b ∧ Linked i (actualBalanceAt e.after i) c rest

/-- No events are linked from a balance to itself. -/
theorem Linked.nil (i b : Nat) : Linked (preset := preset) i b b [] := rfl

/-- Two linked lists of events join at their common balance. -/
theorem Linked.append {i : Nat} :
    ∀ {b c d : Nat} {first second : List (BalanceEvent preset)},
      Linked i b c first → Linked i c d second → Linked i b d (first ++ second)
  | _, _, _, [], _, one, two => by
    change _ = _ at one
    subst one
    exact two
  | _, _, _, _ :: _, _, one, two => ⟨one.1, Linked.append one.2 two⟩

/-- A chain of events, by its ends and its consecutive pairs, is linked for each key. -/
theorem Linked.of_chain (i : Nat) :
    ∀ {b c : Nat} {events : List (BalanceEvent preset)},
      (events = [] → c = b) → (∀ e ∈ events.head?, actualBalanceAt e.before i = b) →
      (∀ e ∈ events.getLast?, actualBalanceAt e.after i = c) →
      events.IsChain (fun e e' => ∀ j, actualBalanceAt e.after j = actualBalanceAt e'.before j) →
      Linked i b c events
  | _, _, [], empty, _, _, _ => empty rfl
  | _, _, [e], _, head, last, _ => ⟨head e (by simp), (last e (by simp)).symm⟩
  | _, _, e :: e' :: rest, _, head, last, chain => by
    refine ⟨head e (by simp), Linked.of_chain i nofun ?_ ?_ (List.isChain_cons_cons.mp chain).2⟩
    · intro d member
      obtain rfl : e' = d := by simpa using member
      exact ((List.isChain_cons_cons.mp chain).1 i).symm
    · intro d member
      exact last d (by simpa [List.getLast?_cons_cons] using member)

/-- The events of a step are linked from its start to its end, for each key, at every fork. -/
theorem step_linked_any_fork {m n : ForkedBeaconState preset} (step : Step config checks m n)
    {events : List (BalanceEvent preset)}
    (replayed : step.balanceEvents = .ok events) (i : Nat) :
    Linked i (actualBalanceAt m i) (actualBalanceAt n i) events := by
  obtain ⟨p, first, second, -, rfl, nilOne, headOne, lastOne, chainOne, nilTwo, headTwo, lastTwo,
    chainTwo, -⟩ := step.balanceChain replayed
  exact (Linked.of_chain i (fun h => nilOne h i) (fun e h => headOne e h i)
    (fun e h => lastOne e h i) chainOne).append (Linked.of_chain i (fun h => nilTwo h i)
      (fun e h => headTwo e h i) (fun e h => lastTwo e h i) chainTwo)

/-- The events of a step are linked from its start to its end, for each key.

The hypothesis on the fork is no longer needed. -/
theorem step_linked {m n : ForkedBeaconState preset} (step : Step config checks m n)
    (_early : n.fork < .glamsterdam) {events : List (BalanceEvent preset)}
    (replayed : step.balanceEvents = .ok events) (i : Nat) :
    Linked i (actualBalanceAt m i) (actualBalanceAt n i) events :=
  step_linked_any_fork step replayed i

/-- Over events linked from `b` to `c`, the start and the credits equal the end and the debits. -/
theorem Linked.net {i : Nat} :
    ∀ {b c : Nat} {events : List (BalanceEvent preset)}, Linked i b c events →
      b + (events.map fun e => coverageDelta false e.before e.after i).sum =
        c + (events.map fun e => coverageDelta true e.before e.after i).sum
  | _, _, [], linked => by
    change _ = _ at linked
    subst linked
    simp
  | _, _, e :: _, linked => by
    have later := Linked.net linked.2
    have start := linked.1
    have credit : coverageDelta false e.before e.after i =
        actualBalanceAt e.after i - actualBalanceAt e.before i := rfl
    have debit : coverageDelta true e.before e.after i =
        actualBalanceAt e.before i - actualBalanceAt e.after i := rfl
    simp only [List.map_cons, List.sum_cons]
    omega

end Internal

/-- Each withdrawal or request of the events reads a cap of the key at least its cap at `p`. -/
private def intervalLoss_CapsAfter (i : Nat) (p : ForkedBeaconState preset)
    (events : List (BalanceEvent preset)) : Prop :=
  ∀ e ∈ events, (e.source = .withdrawals ∨ e.source = .excess) →
    ∀ u, p.state.validators.data[i]? = some u →
      ∃ w, e.before.state.validators.data[i]? = some w ∧
        maxEffectiveBalanceAtFork preset p.fork u ≤
          maxEffectiveBalanceAtFork preset e.before.fork w

private theorem intervalLoss_CapsAfter.nil (i : Nat) (p : ForkedBeaconState preset) :
    intervalLoss_CapsAfter i p [] := fun _ member => by cases member

private theorem intervalLoss_CapsAfter.sub {i : Nat} {p : ForkedBeaconState preset}
    {small large : List (BalanceEvent preset)} (within : ∀ e ∈ small, e ∈ large)
    (capped : intervalLoss_CapsAfter i p large) : intervalLoss_CapsAfter i p small :=
  fun e member => capped e (within e member)

/-- The events of a step, split at the state inside it, net the balance changes of a key. -/
private theorem intervalLoss_step_split {m n : ForkedBeaconState preset}
    -- A step takes `m` to `n`.
    (step : Step config checks m n)
    -- The step does not cross into PQ.
    (within : PqUncrossed m.fork n.fork)
    -- The state `m` has the properties that each valid block keeps.
    (holds : Invariant m.state)
    -- The preset orders its effective-balance caps.
    (caps : CapOrder preset) {events : List (BalanceEvent preset)}
    -- The replay of the step gives the balance events `events`, and `i` is an index.
    (replayed : step.balanceEvents = .ok events) (i : Nat) :
    -- The balance path of the step is `[m, n]` with `p = m`, or `[m, p, n]`.
    ∃ p first second, (step.balancePath = [m, n] ∧ p = m ∨ step.balancePath = [m, p, n]) ∧
      -- The events split into a first part and a second part.
      events = first ++ second ∧
      -- The first part chains the balance at `i` from `m` to `p`, event after event.
      Internal.Linked i (actualBalanceAt m i) (actualBalanceAt p i) first ∧
      -- The second part chains the balance at `i` from `p` to `n`.
      Internal.Linked i (actualBalanceAt p i) (actualBalanceAt n i) second ∧
      -- If the path is `[m, p, n]`, the second part holds only fork crossings.
      (step.balancePath = [m, p, n] → ∀ e ∈ second, e.source = .crossing) ∧
      -- Each withdrawal or consolidation request reads a cap of `i` at least its cap at `m`.
      intervalLoss_CapsAfter i m events := by
  obtain ⟨p, first, second, path, split, nilOne, headOne, lastOne, chainOne, nilTwo, headTwo,
    lastTwo, chainTwo, crossings⟩ := step.balanceChain replayed
  refine ⟨p, first, second, path, split,
    Internal.Linked.of_chain i (fun h => nilOne h i) (fun e h => headOne e h i)
      (fun e h => lastOne e h i) chainOne,
    Internal.Linked.of_chain i (fun h => nilTwo h i) (fun e h => headTwo e h i)
      (fun e h => lastTwo e h i) chainTwo, crossings, ?_⟩
  intro e member source u found
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, kind, -⟩ :=
    (intervalLoss_step_sites step within holds replayed).1 e member
  rcases kind with ⟨crossing, -⟩ | ⟨s, t, atStart, -, keep, -⟩ | ⟨notWithdrawal, notExcess, -⟩
  · -- A fork crossing is neither a withdrawal nor a request.
    rcases source with source | source <;> rw [source] at crossing <;> cases crossing
  · -- An event of a block starts after a part of the block that lowers no cap.
    rw [atStart]
    exact keep.2 caps.compounding i u found
  · -- An epoch records no withdrawal and no request.
    rcases source with source | source
    · exact absurd source notWithdrawal
    · exact absurd source notExcess

private theorem intervalLoss_pair_two {α : Type} {p q a b : α} (sub : [p, q].Sublist [a, b]) :
    p = a ∧ q = b := by
  simp only [List.sublist_cons_iff, List.cons.injEq] at sub
  grind

private theorem intervalLoss_pair_three {α : Type} {p q a b c : α}
    (sub : [p, q].Sublist [a, b, c]) : (p = a ∧ q = b) ∨ (p = a ∧ q = c) ∨ (p = b ∧ q = c) := by
  simp only [List.sublist_cons_iff, List.cons.injEq] at sub
  grind

/-- The events of a run, split at any two states of its balance path in order. -/
private theorem intervalLoss_run_split {g x : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`.
    (shared : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its caps; `high` is an epoch bound and `i` a registry position.
    (caps : CapOrder preset) (high i : Nat) :
    -- Take a branch from `x` to `y`.
    ∀ {y : ForkedBeaconState preset} (tail : Run config checks x y), PqUncrossed x.fork y.fork →
      -- Assume the current epoch of `y` is at most `high + 1`.
      (getCurrentEpoch y.state).toNat ≤ high + 1 →
      -- Take the balance events of the branch steps that start by epoch `high + 1`.
      ∀ {events : List (BalanceEvent preset)}, tail.balanceEvents high = .ok events →
        -- The events chain the balance at `i` from `x` to `y`, event after event.
        Internal.Linked i (actualBalanceAt x i) (actualBalanceAt y i) events ∧
        -- At each state `p` of the balance path, the events split into two parts.
        (∀ p ∈ tail.balancePath, ∃ a b, events = a ++ b ∧
          -- The first part chains the balance at `i` from `x` to `p`.
          Internal.Linked i (actualBalanceAt x i) (actualBalanceAt p i) a ∧
          -- The second part chains it from `p` to `y`.
          Internal.Linked i (actualBalanceAt p i) (actualBalanceAt y i) b ∧
          -- Each withdrawal or request of the second part reads a cap at least that at `p`.
          intervalLoss_CapsAfter i p b) ∧
        -- At two states `p` and `q` of the path in order, the events split into three parts.
        ∀ p q, [p, q].Sublist tail.balancePath → ∃ a b c, events = a ++ b ++ c ∧
          Internal.Linked i (actualBalanceAt x i) (actualBalanceAt p i) a ∧
          -- The second part chains it from `p` to `q`.
          Internal.Linked i (actualBalanceAt p i) (actualBalanceAt q i) b ∧
          intervalLoss_CapsAfter i p b := by
  intro y tail
  induction tail with
  | nil =>
    intro _ _ events replayed
    cases replayed
    refine ⟨Internal.Linked.nil i _, fun p member => ?_, fun p q sub => ?_⟩
    · simp only [Run.balancePath, List.mem_singleton] at member
      subst p
      exact ⟨[], [], rfl, Internal.Linked.nil i _, Internal.Linked.nil i _,
        intervalLoss_CapsAfter.nil i _⟩
    · have short := sub.length_le
      simp [Run.balancePath] at short
  | @snoc m n pre step ih =>
    intro within endEpoch events replayed
    have selected := (UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le).trans endEpoch
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    simp only [selected, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
    obtain ⟨added, addedOk, rfl⟩ := rest
    obtain ⟨whole, ones, twos⟩ :=
      ih (within.prefix step.chainStep.fork_le) selected priorOk
    have holds := (run_justified_separated (shared.append pre) genesis).1
    obtain ⟨p', first, second, path, rfl, one, two, crossings, capped⟩ :=
      intervalLoss_step_split step (within.suffix (fork_le_of_chainSteps pre.chainSteps)) holds
        caps addedOk i
    have stepNet := Internal.Linked.append one two
    -- Each withdrawal or request of the step reads a cap at least that of an earlier state.
    have lift : ∀ p ∈ pre.balancePath, ∀ b, intervalLoss_CapsAfter i p b →
        intervalLoss_CapsAfter i p (b ++ (first ++ second)) := by
      intro p member b earlier e inside source u found
      rcases List.mem_append.mp inside with old | new
      · exact earlier e old source u found
      · obtain ⟨w, read, le⟩ := pre.validatorCap_mono_of_mem_balancePath caps i member u found
        obtain ⟨z, read', le'⟩ := capped e new source w read
        exact ⟨z, read', UInt64.le_trans le le'⟩
    -- After the state inside a slot, the step records only fork crossings.
    have quiet : step.balancePath = [m, p', n] → intervalLoss_CapsAfter i p' second := by
      intro mid e inside source
      have crossing := crossings mid e inside
      rcases source with source | source <;> rw [source] at crossing <;> cases crossing
    have capsFirst : intervalLoss_CapsAfter i m first :=
      intervalLoss_CapsAfter.sub (fun e h => List.mem_append_left _ h) capped
    refine ⟨Internal.Linked.append whole stepNet, fun p member => ?_, fun p q sub => ?_⟩
    · simp only [Run.balancePath, List.mem_append] at member
      rcases member with member | member
      · obtain ⟨a, b, split, toP, fromP, capsP⟩ := ones p member
        exact ⟨a, b ++ (first ++ second), by rw [split, List.append_assoc], toP,
          Internal.Linked.append fromP stepNet, lift p member b capsP⟩
      · rcases path with ⟨path, rfl⟩ | path <;> rw [path] at member <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        · rcases member with rfl | rfl
          · exact ⟨prior, first ++ second, rfl, whole, stepNet, capped⟩
          · exact ⟨prior ++ (first ++ second), [], (List.append_nil _).symm,
              Internal.Linked.append whole stepNet, Internal.Linked.nil i _,
              intervalLoss_CapsAfter.nil i _⟩
        · rcases member with rfl | rfl | rfl
          · exact ⟨prior, first ++ second, rfl, whole, stepNet, capped⟩
          · exact ⟨prior ++ first, second, (List.append_assoc _ _ _).symm,
              Internal.Linked.append whole one, two, quiet path⟩
          · exact ⟨prior ++ (first ++ second), [], (List.append_nil _).symm,
              Internal.Linked.append whole stepNet, Internal.Linked.nil i _,
              intervalLoss_CapsAfter.nil i _⟩
    · simp only [Run.balancePath] at sub
      obtain ⟨l₁, l₂, pair, left, right⟩ := List.sublist_append_iff.mp sub
      rcases l₁ with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · -- Both states lie in the step.
        simp only [List.nil_append] at pair
        rw [← pair] at right
        rcases path with ⟨path, rfl⟩ | path <;> rw [path] at right
        · obtain ⟨rfl, rfl⟩ := intervalLoss_pair_two right
          exact ⟨prior, first ++ second, [], by simp, whole, stepNet, capped⟩
        · rcases intervalLoss_pair_three right with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨prior, first, second, by simp, whole, one, capsFirst⟩
          · exact ⟨prior, first ++ second, [], by simp, whole, stepNet, capped⟩
          · exact ⟨prior ++ first, second, [], by simp, Internal.Linked.append whole one, two,
              quiet path⟩
      · -- The first state lies before the step and the second in it.
        simp only [List.singleton_append, List.cons.injEq] at pair
        obtain ⟨rfl, rfl⟩ := pair
        have member := List.singleton_sublist.mp left
        have inside := List.singleton_sublist.mp right
        obtain ⟨a, b, split, toP, fromP, capsP⟩ := ones _ member
        have later := lift _ member b capsP
        rcases path with ⟨path, rfl⟩ | path <;> rw [path] at inside <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
        · rcases inside with rfl | rfl
          · exact ⟨a, b, first ++ second, by simp [split], toP, fromP, capsP⟩
          · exact ⟨a, b ++ (first ++ second), [], by simp [split], toP,
              Internal.Linked.append fromP stepNet, later⟩
        · rcases inside with rfl | rfl | rfl
          · exact ⟨a, b, first ++ second, by simp [split], toP, fromP, capsP⟩
          · exact ⟨a, b ++ first, second, by simp [split], toP,
              Internal.Linked.append fromP one,
              intervalLoss_CapsAfter.sub (fun e h => by simp only [List.mem_append] at h ⊢; tauto)
                later⟩
          · exact ⟨a, b ++ (first ++ second), [], by simp [split], toP,
              Internal.Linked.append fromP stepNet, later⟩
      · -- Both states lie before the step.
        simp only [List.cons_append, List.cons.injEq] at pair
        obtain ⟨rfl, rfl, empty⟩ := pair
        obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp empty.symm
        obtain ⟨a', b', c', split, toP, toQ, capsP⟩ := twos _ _ left
        exact ⟨a', b', c' ++ (first ++ second), by simp [split], toP, toQ, capsP⟩

/-- A key recent at each event and never lowered by a slashing: its credits and debits are exact. -/
private theorem intervalLoss_tracked {i : Nat} {events : List (BalanceEvent preset)}
    -- Before each event, the validator at `i` is active in the current or the previous epoch.
    (supported : ∀ event ∈ events, ∃ v, event.before.state.validators.data[i]? = some v ∧
      (isActiveValidator v (getCurrentEpoch event.before.state) = true ∨
        isActiveValidator v (getPreviousEpoch event.before.state) = true))
    -- No slashing event lowers the balance at `i`.
    (slashings : ∀ event ∈ events, event.source = .slashings →
      actualBalanceAt event.before i ≤ actualBalanceAt event.after i) :
    -- At each event, the escape credit of `i` is the rise of its balance.
    ∀ e ∈ events, escapeCredit i e = coverageDelta false e.before e.after i ∧
      -- The reference debit of `i` is the fall of its balance.
      referenceDebit i e = coverageDelta true e.before e.after i := by
  intro e member
  by_cases slashed : e.source = .slashings
  · -- A slashing counts only as a slashing credit, and it lowers no balance of the key.
    obtain ⟨debit, credit⟩ := Internal.reference_zero i e (.inl slashed)
    have still := Nat.sub_eq_zero_of_le (slashings e member slashed)
    simp [escapeCredit, slashingCredit, coverageDelta, slashed, debit, credit, still]
  · -- Another event of a recent key counts its whole balance change.
    obtain ⟨debit, credit⟩ := Internal.reference_live i e slashed (supported e member)
    simp [escapeCredit, slashingCredit, coverageDelta, slashed, debit, credit]

private theorem intervalLoss_effective_loss {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a branch continues it to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its caps.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    (within : PqUncrossed x.fork y.fork)
    -- An epoch bound `high`; the current epoch of `y` is at most `high + 1`.
    (high : Nat)
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The validator at index `i` is `v` in `x`.
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    -- The validator `v` has an activation epoch assigned.
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- The `events` are the balance events of the branch steps that start by epoch `high + 1`.
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events)
    -- Before each event, the validator at `i` is active in the current or the previous epoch.
    (supported : ∀ event ∈ events, ∃ v, event.before.state.validators.data[i]? = some v ∧
      (isActiveValidator v (getCurrentEpoch event.before.state) = true ∨
        isActiveValidator v (getPreviousEpoch event.before.state) = true))
    -- No slashing event lowers the balance at `i`.
    (slashings : ∀ event ∈ events, event.source = .slashings →
      actualBalanceAt event.before i ≤ actualBalanceAt event.after i) :
    -- The fall of the effective balance at `i` from `x` to `y` is at most the loss charged to it.
    effectiveAt x i - effectiveAt y i ≤ keyLoss x i events := by
  -- The escape drop of the key is its balance drop, so it covers every balance of the path.
  have tracked := intervalLoss_tracked supported slashings
  have covered : ∀ p ∈ tail.balancePath,
      actualBalanceAt x i ≤ actualBalanceAt p i + escapeDrop i events := fun p member =>
    (balance_le_add_balanceDrop tail high endEpoch replayed i p member).trans
      (Nat.add_le_add_left (runningDrop_mono fun e inside =>
        ⟨(tracked e inside).2.ge, (tracked e inside).1.le⟩) _)
  have first := reachable_effective_alignment shared genesis aligned v
    (by simpa using Array.mem_of_getElem? found)
  obtain ⟨w, located, _⟩ := (tail.registryLifecycle within).validators i v found
  have last := reachable_effective_alignment (shared.append tail) genesis aligned w
    (by simpa using Array.mem_of_getElem? located)
  rcases Nat.eq_zero_or_pos preset.EFFECTIVE_BALANCE_INCREMENT.toNat with zero | increment
  · -- With a zero increment, aligned effective balances are zero, so nothing is lost.
    rw [zero, Nat.mod_zero] at first
    have nothing : effectiveAt x i = 0 := by simp [effectiveAt, found, first]
    rw [nothing, Nat.zero_sub]
    exact Nat.zero_le _
  have bound := effective_loss_from_floor shared tail genesis caps increment i v found
    activated _ covered
  have rounded := intervalLoss_rounding (effectiveAt x i) (effectiveAt y i)
    (effectiveAt x i + escapeDrop i events - actualBalanceAt x i) _ increment
    (by simpa [effectiveAt, found] using first) (by simpa [effectiveAt, located] using last)
    (by omega)
  unfold keyLoss
  dsimp only
  split
  · rename_i nothing
    simpa [nothing] using rounded
  · split
    · -- Inside the downward band and without an escape, the effective balance does not fall.
      rename_i inside
      obtain ⟨band, calm⟩ := inside
      have alignedX : effectiveAt x i % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 := by
        simpa [effectiveAt, found] using first
      have capX : effectiveAt x i ≤ (maxEffectiveBalanceAtFork preset x.fork v).toNat := by
        have capped := shared.effectiveBalance_capped genesis caps v (Array.mem_of_getElem? found)
        simpa [effectiveAt, found] using UInt64.le_iff_toNat_le.mp capped
      suffices kept : effectiveAt x i ≤ effectiveAt y i by omega
      refine tail.effectiveAt_ge_of_noEscape caps i v found activated alignedX capX
        (fun p member => by have := covered p member; omega) ?_
      -- A rise above the upward threshold, then a fall below `E`, would be an escape.
      intro p q sub peak ⟨u, atP, above⟩
      refine Nat.le_of_not_lt fun below => calm ?_
      obtain ⟨a, b, c, split, toP, toQ, capsP⟩ :=
        (intervalLoss_run_split shared genesis caps high i tail within endEpoch replayed).2.2
          p q sub
      replace toP := toP.net
      replace toQ := toQ.net
      -- The balance changes from `p` to `q`, so some event lies between them.
      have size : 0 < b.length := by
        rcases b with _ | ⟨_, _⟩
        · simp only [List.map_nil, List.sum_nil, Nat.add_zero] at toQ
          omega
        · simp
      have sumCredit : ∀ l : List (BalanceEvent preset), (∀ e ∈ l, e ∈ events) →
          (l.map (escapeCredit i)).sum =
          (l.map fun e => coverageDelta false e.before e.after i).sum := fun l within =>
        congrArg List.sum (List.map_congr_left fun e inside => (tracked e (within e inside)).1)
      have sumDebit : ∀ l : List (BalanceEvent preset), (∀ e ∈ l, e ∈ events) →
          (l.map (referenceDebit i)).sum =
          (l.map fun e => coverageDelta true e.before e.after i).sum := fun l within =>
        congrArg List.sum (List.map_congr_left fun e inside => (tracked e (within e inside)).2)
      have inA : ∀ e ∈ a, e ∈ events := fun e h => by
        rw [split]
        exact List.mem_append_left _ (List.mem_append_left _ h)
      have inAB : ∀ e ∈ a ++ b, e ∈ events := fun e h => by
        rw [split]
        exact List.mem_append_left _ h
      have takeA : events.take a.length = a := by
        rw [split]
        simp
      have takeAB : events.take (a.length + b.length - 1 + 1) = a ++ b := by
        rw [split, Nat.sub_add_cancel (by omega), List.take_append_of_le_length (by simp)]
        exact List.take_of_length_le (by simp)
      unfold Escapes
      refine ⟨a.length, a.length + b.length - 1, by omega, ?_, ?_, ?_, ?_⟩
      · rw [split]
        simp only [List.length_append]
        omega
      · rw [takeA, sumCredit a inA, sumDebit a inA]
        omega
      · rw [takeAB, sumCredit _ inAB, sumDebit _ inAB]
        simp only [List.map_append, List.sum_append]
        omega
      · intro n e lo hi read source z located'
        have middle : e ∈ b := by
          rw [split, List.append_assoc, List.getElem?_append_right lo,
            List.getElem?_append_left (by omega)] at read
          exact List.mem_of_getElem? read
        obtain ⟨z', located'', grows⟩ := capsP e middle source u atP
        obtain rfl := Option.some.inj (located''.symm.trans located')
        exact Nat.lt_of_lt_of_le above (UInt64.le_iff_toNat_le.mp grows)
    · rename_i positive _
      simpa [positive] using rounded

private theorem intervalLoss_effective_loss_prefix {g x a y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a branch continues it through `a`.
    (shared : Run config checks g x) (pre : Run config checks x a)
    -- The branch goes on from `a` to `y`.
    (post : Run config checks a y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its caps.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The state `a` is before PQ.
    (beforePq : a.fork < .pq)
    -- An epoch bound `high`; the current epoch of `a` is at most `high + 1`.
    (high : Nat) (endEpoch : (getCurrentEpoch a.state).toNat ≤ high + 1)
    -- The validator at index `i` is `v` in `x`.
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    -- The validator `v` has an activation epoch assigned.
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (events : List (BalanceEvent preset))
    -- The `events` are those of the whole branch whose steps start by epoch `high + 1`.
    (replayed : (pre.append post).balanceEvents high = .ok events)
    -- Before each event up to `a`, the validator at `i` is active in the current or previous epoch.
    (supported : ∀ prior, pre.balanceEvents high = .ok prior → ∀ event ∈ prior,
      ∃ v, event.before.state.validators.data[i]? = some v ∧
        (isActiveValidator v (getCurrentEpoch event.before.state) = true ∨
          isActiveValidator v (getPreviousEpoch event.before.state) = true))
    -- No slashing event up to `a` lowers the balance at `i`.
    (slashings : ∀ prior, pre.balanceEvents high = .ok prior → ∀ event ∈ prior,
      event.source = .slashings → actualBalanceAt event.before i ≤ actualBalanceAt event.after i) :
    -- The fall of the effective balance at `i` from `x` to `a` is at most the loss charged to it.
    effectiveAt x i - effectiveAt a i ≤ keyLoss x i events := by
  obtain ⟨prior, priorOk, initialEvents⟩ := pre.balanceEvents_prefix post high events replayed
  have bounded := intervalLoss_effective_loss shared pre genesis caps aligned (.inl beforePq) high
    endEpoch i v found activated prior priorOk (supported prior priorOk) (slashings prior priorOk)
  obtain ⟨rest, rfl⟩ := initialEvents
  exact bounded.trans (keyLoss_le_append x i prior rest)

private theorem intervalLoss_retained {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a branch continues it to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its effective-balance caps.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The state `y` is before PQ.
    (beforePq : y.fork < .pq)
    -- An epoch bound `high`; the current epoch of `y` is at most `high + 1`.
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The `events` are the balance events of the branch steps that start by epoch `high + 1`.
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events)
    -- An index `i` and its validators `v` and `w`.
    (i : ValidatorIndex) (v w : Validator)
    -- The validator at `i` is `v` in `x`.
    (found : x.state.validators.data[i.toNat]? = some v)
    -- The validator at `i` is `w` in `y`.
    (located : y.state.validators.data[i.toNat]? = some w)
    -- The validator `v` is active in the current epoch of `x`.
    (active : isActiveValidator v (getCurrentEpoch x.state) = true)
    -- The validator `w` is active in the current or the previous epoch of `y`.
    (recent : isActiveValidator w (getCurrentEpoch y.state) = true ∨
      isActiveValidator w (getPreviousEpoch y.state) = true)
    -- No slashing event lowers the balance at `i`.
    (slashings : ∀ event ∈ events, event.source = .slashings →
      actualBalanceAt event.before i.toNat ≤ actualBalanceAt event.after i.toNat)
    -- No validator of `y` with the public key of `v` is slashed.
    (unslashed : ¬ SlashedAt y.state v.pubkey) :
    -- Its weight at `x` less its weight among the recent keys of `y` is at most the loss of `i`.
    effectiveWeight x.state v.pubkey -
        Models.supported (recentKeys y.state) (effectiveWeight y.state) v.pubkey ≤
      keyLoss x i.toNat events := by
  have ⟨_, _, _, _, initialized⟩ := genesis
  have supported := intervalLoss_supported_events shared tail genesis (.inl beforePq) high
    endEpoch events replayed i.toNat v w found located active recent
  have activated := Consensus.Internal.assigned_of_active active
  obtain ⟨last, lastFound, key⟩ := validators_getElem?_of_validatorKeys_prefix
      (validatorKeys_prefix_and_distinct_of_chainSteps tail.chainSteps (.inl beforePq)).1 found
  have same := Option.some.inj (lastFound.symm.trans located)
  subst last
  have uniqueX := (validatorKeys_prefix_and_distinct_of_genesis_chainSteps initialized
      shared.chainSteps
        (Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) beforePq)).2
  have uniqueY := (validatorKeys_prefix_and_distinct_of_genesis_chainSteps initialized
      (shared.append tail).chainSteps beforePq).2
  rw [effectiveWeight_at x.state uniqueX i.toNat v found,
    ← key, intervalLoss_recent_supported y
      (run_justified_separated (shared.append tail) genesis).1.registryIndexable uniqueY
      i w located recent (by rw [key]; exact unslashed)]
  exact intervalLoss_effective_loss shared tail genesis caps aligned
    (.inl beforePq) high endEpoch i.toNat v found activated events replayed supported slashings

/-- A key active at `x` and active and unslashed at `y` loses at most its charge.

The run must not cross the upgrade to PQ. -/
theorem effectiveFall_le_keyLoss_any_fork {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a branch continues it to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its caps.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    (within : PqUncrossed x.fork y.fork)
    -- An epoch bound `high`; the current epoch of `y` is at most `high + 1`.
    (high : Nat)
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The `events` are the balance events of the branch steps that start by epoch `high + 1`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- An index `i` and its validators `v` and `w`.
    (i : ValidatorIndex) (v w : Validator)
    -- The validator at `i` is `v` in `x`.
    (found : x.state.validators.data[i.toNat]? = some v)
    -- The validator at `i` is `w` in `y`.
    (located : y.state.validators.data[i.toNat]? = some w)
    -- The validator `v` is active in the current epoch of `x`.
    (active : isActiveValidator v (getCurrentEpoch x.state) = true)
    -- The validator `w` is active in the current epoch of `y`.
    (activeY : isActiveValidator w (getCurrentEpoch y.state) = true)
    -- The validator `w` is unslashed.
    (unslashed : w.slashed = false) :
    -- The fall of the effective balance at `i` from `x` to `y` is at most the loss charged to it.
    effectiveAt x i.toNat - effectiveAt y i.toNat ≤ keyLoss x i.toNat events := by
  -- Every event finds the key active at its start, in its current or previous epoch.
  have supported := intervalLoss_supported_events shared tail genesis within high
    endEpoch events replayed i.toNat v w found located active (.inl activeY)
  -- A key unslashed at `y` loses nothing at a slashing event.
  exact intervalLoss_effective_loss shared tail genesis caps aligned
    within high endEpoch i.toNat v found (Consensus.Internal.assigned_of_active active) events
    replayed supported fun event member source =>
      intervalLoss_event_nondebit shared tail genesis within high endEpoch events replayed
        i v w found located unslashed event member source

/-- Before Gloas, a key active at `x` and active and unslashed at `y` loses at most its charge. -/
theorem effectiveFall_le_keyLoss {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a branch continues it to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its caps.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The state `y` is before Gloas.
    (early : y.fork < .glamsterdam)
    -- An epoch bound `high`; the current epoch of `y` is at most `high + 1`.
    (high : Nat)
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The `events` are the balance events of the branch steps that start by epoch `high + 1`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- An index `i` and its validators `v` and `w`.
    (i : ValidatorIndex) (v w : Validator)
    -- The validator at `i` is `v` in `x`.
    (found : x.state.validators.data[i.toNat]? = some v)
    -- The validator at `i` is `w` in `y`.
    (located : y.state.validators.data[i.toNat]? = some w)
    -- The validator `v` is active in the current epoch of `x`.
    (active : isActiveValidator v (getCurrentEpoch x.state) = true)
    -- The validator `w` is active in the current epoch of `y`.
    (activeY : isActiveValidator w (getCurrentEpoch y.state) = true)
    -- The validator `w` is unslashed.
    (unslashed : w.slashed = false) :
    -- The fall of the effective balance at `i` from `x` to `y` is at most the loss charged to it.
    effectiveAt x i.toNat - effectiveAt y i.toNat ≤ keyLoss x i.toNat events :=
  effectiveFall_le_keyLoss_any_fork shared tail genesis caps aligned
    (.inl (Nat.lt_trans early (by decide))) high endEpoch replayed i v w found located active
    activeY unslashed

private theorem intervalLoss_departing {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a branch continues it to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its effective-balance caps.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The state `y` is before PQ.
    (beforePq : y.fork < .pq)
    -- An epoch bound `high`; the current epoch of `y` is at most `high + 1`.
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The `events` are the balance events of the branch steps that start by epoch `high + 1`.
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events)
    -- The validator at index `i` is `v` in `x`.
    (i : ValidatorIndex) (v : Validator) (found : x.state.validators.data[i.toNat]? = some v)
    -- The validator `v` is active in the current epoch of `x`.
    (active : isActiveValidator v (getCurrentEpoch x.state) = true)
    -- The `charge` is a departure charge of the branch.
    (charge : DepartureCharge) (member : charge ∈ tail.departureCharges)
    -- That charge is for index `i`.
    (index : charge.index = i.toNat)
    -- Up to a state where the key has no exit, no slashing lowers its balance.
    (slashings : ∀ a, ∀ pre : Run config checks x a, ∀ post : Run config checks a y,
      pre.append post = tail → ∀ w, a.state.validators.data[i.toNat]? = some w →
      w.exitEpoch = FAR_FUTURE_EPOCH → ∀ prior, pre.balanceEvents high = .ok prior →
      ∀ event ∈ prior, event.source = .slashings →
        actualBalanceAt event.before i.toNat ≤ actualBalanceAt event.after i.toNat) :
    -- The weight of the public key of `v` at `x` is at most the charge plus the loss of `i`.
    effectiveWeight x.state v.pubkey ≤ charge.amount + keyLoss x i.toNat events := by
  have ⟨_, _, _, _, initialized⟩ := genesis
  obtain ⟨a, b, pre, step, post, equal, first, last, before, after, unset,
    assigned, amount, epoch⟩ := tail.departure_charge_site charge member
  rw [index] at before after
  have decomposed : pre.append ((Run.nil.snoc step).append post) = tail :=
    (pre.snoc_append_eq step post).symm.trans equal
  let rest := (Run.nil.snoc step).append post
  have epochs (p q : ForkedBeaconState preset) (run : Run config checks p q) :
      (getCurrentEpoch p.state).toNat ≤ (getCurrentEpoch q.state).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps run.chainSteps)
  have lastEpoch := (epochs a y rest).trans endEpoch
  have beforePqA : a.fork < .pq :=
    Nat.lt_of_le_of_lt (fork_le_of_chainSteps rest.chainSteps) beforePq
  obtain ⟨w, located, life⟩ := (pre.registryLifecycle (.inl beforePqA)).validators i.toNat v found
  have same := Option.some.inj (located.symm.trans before)
  subst w
  have recent := intervalLoss_recent_unassigned x.state a.state v first life
    (epochs x a pre) active unset
  have activated := Consensus.Internal.assigned_of_active active
  have bound := intervalLoss_effective_loss_prefix shared pre rest genesis caps aligned
    beforePqA high lastEpoch i.toNat v found activated events
    (decomposed ▸ replayed) (fun prior priorOk =>
      intervalLoss_supported_events shared pre genesis (.inl beforePqA) high lastEpoch
        prior priorOk i.toNat v first found before active recent)
    (slashings a pre rest decomposed first before unset)
  have uniqueX := (validatorKeys_prefix_and_distinct_of_genesis_chainSteps initialized
      shared.chainSteps (Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps)
        beforePq)).2
  rw [effectiveWeight_at x.state uniqueX i.toNat v found]
  have baseline : effectiveAt a i.toNat = charge.amount := by
    simp [effectiveAt, before, amount]
  rw [baseline] at bound
  change effectiveAt x i.toNat ≤ _
  omega

private theorem intervalLoss_pointwise {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a branch continues it to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its effective-balance caps.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The state `y` is before PQ.
    (beforePq : y.fork < .pq)
    -- An epoch bound `high`; the current epoch of `y` is at most `high + 1`.
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The `events` are the balance events of the branch steps that start by epoch `high + 1`.
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events)
    -- The validator at index `i` is `v` in `x`.
    (i : ValidatorIndex) (v : Validator) (found : x.state.validators.data[i.toNat]? = some v)
    -- The validator `v` is active in the current epoch of `x`.
    (active : isActiveValidator v (getCurrentEpoch x.state) = true)
    -- Up to any state of the branch, no slashing lowers the balance at `i`.
    (slashings : ∀ a, ∀ pre : Run config checks x a, ∀ post : Run config checks a y,
      pre.append post = tail → ∀ prior, pre.balanceEvents high = .ok prior →
      ∀ event ∈ prior, event.source = .slashings →
        actualBalanceAt event.before i.toNat ≤ actualBalanceAt event.after i.toNat)
    -- No validator of `y` with the public key of `v` is slashed.
    (unslashed : ¬ SlashedAt y.state v.pubkey) :
    -- Its weight at `x`, less its weight among the recent keys of `y`, is at most a sum.
    effectiveWeight x.state v.pubkey -
        Models.supported (recentKeys y.state) (effectiveWeight y.state) v.pubkey ≤
      -- The first term is the effective balance of `v`, if `v` has an assigned exit by `high + 1`.
      (if v.exitEpoch != FAR_FUTURE_EPOCH && v.exitEpoch.toNat ≤ high + 1 then
        v.effectiveBalance.toNat else 0) +
      -- The second term is the first departure charge of `i`, if its epoch is at most `high + 1`.
      (match tail.departureCharges.find? (fun c => c.index == i.toNat) with
      -- With a first charge `c`, it is the amount of `c` if its epoch is at most `high + 1`.
      | some c => if c.epoch ≤ high + 1 then c.amount else 0
      -- With no charge of `i`, it is zero.
      | none => 0) +
      -- The third term is the loss charged to index `i`.
      keyLoss x i.toNat events := by
  have ⟨_, _, _, _, initialized⟩ := genesis
  obtain ⟨w, located, life⟩ := (tail.registryLifecycle (.inl beforePq)).validators i.toNat v found
  by_cases recent : isActiveValidator w (getCurrentEpoch y.state) = true ∨
      isActiveValidator w (getPreviousEpoch y.state) = true
  · have bound := intervalLoss_retained shared tail genesis caps aligned beforePq high
      endEpoch events replayed i v w found located active recent
      (slashings y tail .nil rfl events replayed) unslashed
    omega
  · have epochs : (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch y.state).toNat :=
      UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
    obtain ⟨assigned, exited⟩ :=
      intervalLoss_exit_of_not_recent x.state y.state v w life epochs active recent
    have baseline := tail.departure_baseline i.toNat (Array.getElem?_eq_some_iff.mp found).1 w
      located assigned (.inl beforePq)
    cases chosen : tail.departureCharges.find? (fun c => c.index == i.toNat) with
    | some charge =>
      rw [chosen] at baseline
      obtain ⟨index, epoch⟩ := baseline
      have bound := intervalLoss_departing shared tail genesis caps aligned beforePq high
        endEpoch events replayed i v found active charge (List.mem_of_find?_eq_some chosen)
        index fun a pre post equal _ _ _ => slashings a pre post equal
      have within : charge.epoch ≤ high + 1 := by omega
      simp only [within, ↓reduceIte]
      omega
    | none =>
      rw [chosen] at baseline
      obtain ⟨old, before, exit⟩ := baseline
      have same := Option.some.inj (before.symm.trans found)
      subst old
      have initialAssigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH := by simpa [exit] using assigned
      have within : v.exitEpoch.toNat ≤ high + 1 := by rw [exit]; omega
      have selected : (v.exitEpoch != FAR_FUTURE_EPOCH && v.exitEpoch.toNat ≤ high + 1) = true :=
        by simp [initialAssigned, within]
      simp only [selected, ↓reduceIte]
      have uniqueX := (validatorKeys_prefix_and_distinct_of_genesis_chainSteps initialized
        shared.chainSteps (Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps)
          beforePq)).2
      have weight := effectiveWeight_at x.state uniqueX
        i.toNat v found
      have value : effectiveWeight x.state v.pubkey = v.effectiveBalance.toNat := by
        simpa [effectiveAt, found] using weight
      rw [value]
      omega

private theorem intervalLoss_departure_bound {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a branch continues it to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its effective-balance caps.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The state `y` is before PQ.
    (beforePq : y.fork < .pq)
    -- An epoch bound `high`; the current epoch of `y` is at most `high + 1`.
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The `events` are the balance events of the branch steps that start by epoch `high + 1`.
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events) :
    -- The reference loss is at most the stake active at `x` and set to exit by epoch `high + 1`.
    referenceLoss x y ≤ scheduledExitCarry x high +
      -- Add the departure charges of the branch at an epoch at most `high + 1`.
      ((tail.departureCharges.filter fun c => c.epoch ≤ high + 1).map (·.amount)).sum +
      -- Add the losses charged to the unslashed validators active at `x`.
      lossCorrection x events := by
  apply intervalLoss_sum_departures shared tail genesis
    (Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) beforePq) high events
  intro i member v found unslashed
  obtain ⟨w, located, key⟩ := validators_getElem?_of_validatorKeys_prefix
      (validatorKeys_prefix_and_distinct_of_chainSteps tail.chainSteps (.inl beforePq)).1 found
  have finalFlag : w.slashed = false := by
    cases flag : w.slashed with
    | false => rfl
    | true => exact False.elim (unslashed ⟨w, by simpa using Array.mem_of_getElem? located,
        key, flag⟩)
  have initialFlag : v.slashed = false := by
    cases flag : v.slashed with
    | false => rfl
    | true =>
      obtain ⟨last, lastFound, slashed⟩ := tail.slashedPersistence i.toNat v found flag
      have same := Option.some.inj (lastFound.symm.trans located)
      subst last
      simp [finalFlag] at slashed
  refine ⟨initialFlag, ?_⟩
  obtain ⟨old, oldFound, active⟩ :=
    (mem_getActiveValidatorIndices_of_indexable
      (shared.invariant genesis.invariant).registryIndexable).mp member
  have same := Option.some.inj (oldFound.symm.trans found)
  subst old
  refine intervalLoss_pointwise shared tail genesis caps aligned beforePq high endEpoch
    events replayed i v found active ?_ unslashed
  intro a pre post equal prior priorOk event eventMember source
  have epochBound : (getCurrentEpoch a.state).toNat ≤ high + 1 := by
    have monotone : (getCurrentEpoch a.state).toNat ≤ (getCurrentEpoch y.state).toNat :=
      UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps post.chainSteps)
    omega
  have beforePqA : a.fork < .pq :=
    Nat.lt_of_le_of_lt (fork_le_of_chainSteps post.chainSteps) beforePq
  obtain ⟨middle, middleFound, _⟩ :=
    (pre.registryLifecycle (.inl beforePqA)).validators i.toNat v found
  have middleFlag : middle.slashed = false := by
    cases flag : middle.slashed with
    | false => rfl
    | true =>
      obtain ⟨last, lastFound, slashed⟩ :=
        post.slashedPersistence i.toNat middle middleFound flag
      have same := Option.some.inj (lastFound.symm.trans located)
      subst last
      simp [finalFlag] at slashed
  exact intervalLoss_event_nondebit shared pre genesis (.inl beforePqA) high epochBound
    prior priorOk i v middle found middleFound middleFlag event eventMember source

/-- A charge of a key active at `x` drops below its effective balance at `x` by at most its loss. -/
theorem _root_.EthLib.Consensus.Run.departureDrop_le_keyLoss {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a branch continues it to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its caps.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The withdrawal delay must be positive, so a slashing assigns an exit.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The state `y` is before PQ.
    (beforePq : y.fork < .pq)
    -- An epoch bound `high`; the current epoch of `y` is at most `high + 1`.
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The `events` are the balance events of the branch steps that start by epoch `high + 1`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- The predicate `keep` chooses the exit epochs that count.
    (keep : Nat → Prop) [DecidablePred keep] :
    -- The drop is at most a sum over the charges whose exit epoch `keep` selects.
    tail.departureDrop keep ≤ ((tail.departureCharges.filter fun c => keep c.epoch).map fun c =>
      -- The term of a charge depends on whether its key is active in the current epoch of `x`.
      if ((x.state.validators.data[c.index]?).map fun v =>
          isActiveValidator v (getCurrentEpoch x.state)) = some true
      -- Another key adds its effective balance at `x` less the one before its exit is assigned.
      then keyLoss x c.index events else effectiveAt x c.index - c.amount).sum := by
  have ⟨_, _, _, _, initialized⟩ := genesis
  refine List.sum_le_sum fun c member => ?_
  have charged := (List.mem_filter.mp member).1
  split
  · rename_i activeAt
    obtain ⟨v, found, active⟩ := Option.map_eq_some_iff.mp activeAt
    -- The key is in the registry of `x`, whose positions fit 64 bits.
    have indexable := (shared.invariant genesis.invariant).registryIndexable
    have numeric := toNat_toUInt64_of_indexable indexable (Array.getElem?_eq_some_iff.mp found).1
    have foundI : x.state.validators.data[c.index.toUInt64.toNat]? = some v := by
      rw [numeric]; exact found
    have bound := intervalLoss_departing shared tail genesis caps aligned beforePq high endEpoch
      events replayed c.index.toUInt64 v foundI active c charged numeric.symm
      (fun a pre post _ w located unset prior priorOk event inside source => by
        -- A key without an exit is not slashed, so a slashing does not lower its balance.
        have unslashed : w.slashed = false := by
          cases flag : w.slashed with
          | false => rfl
          | true =>
            exact absurd unset (run_slashed_exit_assigned (shared.append pre) genesis caps delay
              _ w located flag)
        have epochs : (getCurrentEpoch a.state).toNat ≤ high + 1 :=
          (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps post.chainSteps)).trans
            endEpoch
        exact intervalLoss_event_nondebit shared pre genesis
          (.inl (Nat.lt_of_le_of_lt (fork_le_of_chainSteps post.chainSteps) beforePq)) high epochs
          prior priorOk
          c.index.toUInt64 v w foundI located unslashed event inside source)
    have uniqueX := (validatorKeys_prefix_and_distinct_of_genesis_chainSteps initialized
      shared.chainSteps
      (Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) beforePq)).2
    rw [effectiveWeight_at x.state uniqueX _ v foundI, numeric] at bound
    change effectiveAt x c.index ≤ _ at bound
    omega
  · exact le_rfl

/-- Bound exits and retained-key losses, omitting keys with slashing evidence. -/
private theorem nonaccountable_losses_over_interval {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a branch continues it to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset meets the parameters of the bound.
    (parameters : Parameters preset)
    -- The preset orders its effective-balance caps.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- Whether the windows use the Gloas churns.
    (gloas : Bool)
    -- The flag is set when `y` is at Gloas or later.
    (flag : gloas = false → y.fork < .glamsterdam) (beforePq : y.fork < .pq)
    -- If `x` is before Electra and `y` from Gloas, the churn constants are ordered for Gloas.
    (order : x.fork < .pectra → .glamsterdam ≤ y.fork → GloasChurnOrder config)
    -- An epoch bound `high`; the current epoch of `y` is at most `high + 1`.
    (high : Nat)
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The `events` are the balance events of the branch steps that start by epoch `high + 1`.
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events) :
    -- The reference loss from `x` to `y` is at most the exit window plus the losses.
    referenceLoss x y ≤
      -- Both may charge a key with a deficit before it departs; the reference loss counts it once.
      exitWindowWith (config := config) gloas x high events + lossCorrection x events := by
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    have slots := parameters.slots
    omega
  -- The funded window bounds the departure charges; add scheduled exits and retained losses.
  have charges := departure_charges_le_funded_window_of_slots shared tail genesis caps positive
    gloas flag beforePq order high endEpoch events replayed
  have losses := intervalLoss_departure_bound shared tail genesis caps aligned
    beforePq high endEpoch events replayed
  unfold exitWindowWith
  omega

private theorem intervalGain_existing_funding {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (i : Nat) (present : i < x.state.validators.data.size) :
    effectiveAt y i ≤ max (effectiveAt x i) (actualBalanceAt x i) +
      pathCredits i tail.balancePath := by
  -- Effective stake above actual balance is retained until a later update lowers it.
  have gain := effective_gain_from_balance tail i present
  omega

private theorem intervalGain_no_reentry {x y : ForkedBeaconState preset}
    -- Each validator of `x` stays at its index in `y` with its assigned epochs.
    (kept : RegistryLifecycle x.state y.state) (i : Nat) (v w : Validator)
    -- The validator at index `i` is `v` in `x`.
    (before : x.state.validators.data[i]? = some v)
    -- The validator at index `i` is `w` in `y`.
    (after : y.state.validators.data[i]? = some w)
    -- The validator `v` has an exit epoch assigned.
    (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH)
    -- That exit epoch is at most the previous epoch of `y`.
    (exited : v.exitEpoch.toNat ≤ (getPreviousEpoch y.state).toNat) :
    -- The validator `w` is not active in the current epoch of `y`.
    isActiveValidator w (getCurrentEpoch y.state) = false ∧
      -- Nor is it active in the previous epoch of `y`.
      isActiveValidator w (getPreviousEpoch y.state) = false := by
  obtain ⟨last, found, lifecycle⟩ := kept.validators i v before
  have same : last = w := Option.some.inj (found.symm.trans after)
  have exit := same ▸ lifecycle.exitEpoch assigned
  have previous : (getPreviousEpoch y.state).toNat ≤ (getCurrentEpoch y.state).toNat := by
    rw [getPreviousEpoch_toNat]
    omega
  have currentExit : ¬ getCurrentEpoch y.state < w.exitEpoch := by
    rw [exit, UInt64.lt_iff_toNat_lt]
    omega
  have previousExit : ¬ getPreviousEpoch y.state < w.exitEpoch := by
    rw [exit, UInt64.lt_iff_toNat_lt]
    omega
  simp [isActiveValidator, currentExit, previousExit]

private theorem intervalGain_carry_cases {x y : ForkedBeaconState preset}
    -- A run leads from `x` to `y`.
    (tail : Run config checks x y)
    -- An epoch holds at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- A registry index and its validators at the two ends.
    (i : Nat) (v w : Validator)
    -- The validator at index `i` in `x` is `v`.
    (before : x.state.validators.data[i]? = some v)
    -- The validator at index `i` in `y` is `w`.
    (after : y.state.validators.data[i]? = some w)
    -- The validator `v` is not active in the current epoch of `x`.
    (inactive : isActiveValidator v (getCurrentEpoch x.state) = false)
    -- The validator `w` is active in the current or the previous epoch of `y`.
    (recent : isActiveValidator w (getCurrentEpoch y.state) = true ∨
      isActiveValidator w (getPreviousEpoch y.state) = true)
    -- The run does not cross into PQ.
    (within : PqUncrossed x.fork y.fork) :
    -- Either `v` is active in the previous epoch of `x`.
    isActiveValidator v (getPreviousEpoch x.state) = true ∨
      -- Or its activation epoch is after the current epoch of `x`.
      getCurrentEpoch x.state < v.activationEpoch := by
  have epochs : (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch y.state).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  obtain ⟨last, found, lifecycle⟩ := (tail.registryLifecycle within).validators i v before
  have same : last = w := Option.some.inj (found.symm.trans after)
  subst last
  by_cases future : getCurrentEpoch x.state < v.activationEpoch
  · exact Or.inr future
  left
  have bounded : (getCurrentEpoch x.state).toNat < FAR_FUTURE_EPOCH.toNat := by
    have ne := getCurrentEpoch_ne_farFuture twoSlots x.state
    have bound := (getCurrentEpoch x.state).toNat_lt_size
    have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    have different : (getCurrentEpoch x.state).toNat ≠ FAR_FUTURE_EPOCH.toNat := by
      exact fun h => ne (UInt64.toNat_inj.mp h)
    simp only [UInt64.size] at bound
    omega
  have assigned : v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
    rw [UInt64.lt_iff_toNat_lt] at future
    intro eq
    rw [eq] at future
    omega
  have activation := lifecycle.activationEpoch assigned
  have exitAssigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH := by
    simp only [isActiveValidator, Bool.and_eq_false_iff, decide_eq_false_iff_not,
      UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at inactive
    rw [UInt64.lt_iff_toNat_lt] at future
    intro eq
    rw [eq] at inactive
    omega
  have exit := lifecycle.exitEpoch exitAssigned
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq,
    UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, getPreviousEpoch_toNat,
    activation, exit] at recent ⊢
  simp only [isActiveValidator, Bool.and_eq_false_iff, decide_eq_false_iff_not,
    UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at inactive
  rw [UInt64.lt_iff_toNat_lt] at future
  omega

private theorem intervalGain_withdrawn_excluded {x y : ForkedBeaconState preset}
    -- Each validator of `x` stays at its index in `y`, with its assigned epochs.
    (kept : RegistryLifecycle x.state y.state)
    -- An epoch holds at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- In `x`, no validator exits after its withdrawable epoch.
    (ordered : ExitsOrdered x.state)
    -- A registry index and its validators at the two ends.
    (i : Nat) (v w : Validator)
    -- The validator at index `i` in `x` is `v`.
    (before : x.state.validators.data[i]? = some v)
    -- The validator at index `i` in `y` is `w`.
    (after : y.state.validators.data[i]? = some w)
    -- The withdrawable epoch of `v` is at or before the current epoch of `x`.
    (withdrawn : v.withdrawableEpoch.toNat ≤ (getCurrentEpoch x.state).toNat)
    -- The current epoch of `y` is after that of `x`.
    (later : (getCurrentEpoch x.state).toNat < (getCurrentEpoch y.state).toNat) :
    -- The validator `w` is not active in the current epoch of `y`.
    isActiveValidator w (getCurrentEpoch y.state) = false ∧
      -- Nor is it active in the previous epoch of `y`.
      isActiveValidator w (getPreviousEpoch y.state) = false := by
  have exit := UInt64.le_iff_toNat_le.mp (ordered v (Array.mem_of_getElem? before))
  have assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH := by
    have ne := getCurrentEpoch_ne_farFuture twoSlots x.state
    have bound := (getCurrentEpoch x.state).toNat_lt_size
    have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    have different : (getCurrentEpoch x.state).toNat ≠ FAR_FUTURE_EPOCH.toNat := by
      exact fun h => ne (UInt64.toNat_inj.mp h)
    simp only [UInt64.size] at bound
    intro eq
    rw [eq] at exit
    omega
  apply intervalGain_no_reentry kept i v w before after assigned
  rw [getPreviousEpoch_toNat]
  omega

private theorem intervalGain_recent_not_withdrawn {x y : ForkedBeaconState preset}
    -- Each validator of `x` stays at its index in `y`, with its assigned epochs.
    (kept : RegistryLifecycle x.state y.state)
    -- An epoch holds at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- In `x`, no validator exits after its withdrawable epoch.
    (ordered : ExitsOrdered x.state)
    -- A registry index and its validators at the two ends.
    (i : Nat) (v w : Validator)
    -- The validator at index `i` in `x` is `v`.
    (before : x.state.validators.data[i]? = some v)
    -- The validator at index `i` in `y` is `w`.
    (after : y.state.validators.data[i]? = some w)
    -- The current epoch of `y` is after that of `x`.
    (later : (getCurrentEpoch x.state).toNat < (getCurrentEpoch y.state).toNat)
    -- The validator `w` is active in the current or the previous epoch of `y`.
    (recent : isActiveValidator w (getCurrentEpoch y.state) = true ∨
      isActiveValidator w (getPreviousEpoch y.state) = true) :
    -- The withdrawable epoch of `v` is after the current epoch of `x`.
    (getCurrentEpoch x.state).toNat < v.withdrawableEpoch.toNat := by
  by_contra withdrawn
  have excluded := intervalGain_withdrawn_excluded kept twoSlots ordered i v w before after
    (by omega) later
  rcases recent with current | previous
  · simp [excluded.1] at current
  · simp [excluded.2] at previous

private theorem intervalGain_index_bound {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a later run goes from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- An epoch holds at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (beforePq : y.fork < .pq)
    -- A registry index and its validator in `y`.
    (i : Nat) (w : Validator)
    -- The validator at index `i` in `y` is `w`.
    (after : y.state.validators.data[i]? = some w)
    -- The validator `w` is active in the current or the previous epoch of `y`.
    (recent : isActiveValidator w (getCurrentEpoch y.state) = true ∨
      isActiveValidator w (getPreviousEpoch y.state) = true) :
    -- The effective balance at `i` in `y`, less that in `x` if active at `x`, is at most a sum.
    effectiveAt y i -
        (if (x.state.validators.data[i]?.map fun v =>
          isActiveValidator v (getCurrentEpoch x.state)).getD false then effectiveAt x i else 0) ≤
      -- The sum is a funding of index `i` in `x` plus the credits at `i` along the run.
      (match x.state.validators.data[i]? with
      -- With no validator at `i` in `x`, the funding is zero.
      | none => 0
      -- First come validators active in the current epoch of `x`.
      | some v => if isActiveValidator v (getCurrentEpoch x.state) then
          -- Their funding is the balance above the effective balance.
          actualBalanceAt x i - effectiveAt x i
        -- Next come validators active in the previous epoch or activating after the current one.
        else if isActiveValidator v (getPreviousEpoch x.state) ||
            getCurrentEpoch x.state < v.activationEpoch then
          -- Their funding is the larger of the effective balance and the balance.
          max (effectiveAt x i) (actualBalanceAt x i)
        -- Otherwise the funding is zero.
        else 0) + pathCredits i tail.balancePath := by
  -- Admissions spend later credits; existing inactive keys retain their initial funding.
  cases before : x.state.validators.data[i]? with
  | none =>
    have absent : x.state.validators.data.size ≤ i := by
      simpa using (Array.getElem?_eq_none_iff.mp before)
    have bound := joining_growth_from_admission shared tail genesis i absent
    simpa only [Option.map_none, Option.getD_none, Bool.false_eq_true, ↓reduceIte,
      Nat.sub_zero, Nat.zero_add] using bound
  | some v =>
    have present := (Array.getElem?_eq_some_iff.mp before).1
    cases active : isActiveValidator v (getCurrentEpoch x.state) with
    | true =>
      simpa only [Option.map_some, Option.getD_some, active, ↓reduceIte]
        using effective_gain_from_balance tail i present
    | false =>
      have carried := intervalGain_carry_cases tail twoSlots i v w before after active recent
        (.inl beforePq)
      have selected : (isActiveValidator v (getPreviousEpoch x.state) ||
          getCurrentEpoch x.state < v.activationEpoch) = true := by
        simpa only [Bool.or_eq_true, decide_eq_true_eq] using carried
      simpa only [Option.map_some, Option.getD_some, active, Bool.false_eq_true,
        ↓reduceIte, Nat.sub_zero, selected]
        using intervalGain_existing_funding tail i present

/-- With distinct keys, a registered key is active exactly when its validator is active.

Each position of the registry must fit 64 bits. -/
theorem activeKey_iff_of_indexable {fork : Fork} (s : BeaconState preset fork)
    (indexable : s.RegistryIndexable) (unique : PubkeysDistinct s)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) :
    v.pubkey ∈ activeKeys s ↔ isActiveValidator v (getCurrentEpoch s) = true :=
  mem_keysAt_epoch_iff indexable unique found _

/-- With distinct keys, a registered key is active exactly when its validator is active. -/
theorem intervalGain_active_key {fork : Fork} (s : BeaconState preset fork)
    (early : fork < .glamsterdam) (unique : PubkeysDistinct s)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) :
    v.pubkey ∈ activeKeys s ↔ isActiveValidator v (getCurrentEpoch s) = true :=
  activeKey_iff_of_indexable s
    (BeaconState.RegistryWithinLimit.indexable (s.validators.size_le early)) unique i v found

private theorem intervalGain_reference_at {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis (config := config) (checks := checks) g) (beforePq : y.fork < .pq)
    (i : Nat) (w : Validator) (after : y.state.validators.data[i]? = some w) :
    Models.supported (activeKeys x.state) (effectiveWeight x.state) w.pubkey =
      (if (x.state.validators.data[i]?.map fun v =>
        isActiveValidator v (getCurrentEpoch x.state)).getD false then effectiveAt x i else 0) := by
  have ⟨_, _, _, _, initialized⟩ := genesis
  have uniqueX := (validatorKeys_prefix_and_distinct_of_genesis_chainSteps initialized
      shared.chainSteps
        (Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) beforePq)).2
  have uniqueY := (validatorKeys_prefix_and_distinct_of_genesis_chainSteps initialized
      (shared.append tail).chainSteps beforePq).2
  have indexable := (shared.invariant genesis.invariant).registryIndexable
  have sameIndex {j : Nat} {v : Validator} (before : x.state.validators.data[j]? = some v)
      (key : v.pubkey = w.pubkey) : j = i := by
    obtain ⟨last, found, preserved⟩ := validators_getElem?_of_validatorKeys_prefix
      (validatorKeys_prefix_and_distinct_of_chainSteps tail.chainSteps
        (.inl beforePq)).1 before
    obtain ⟨hj, lastEq⟩ := Array.getElem?_eq_some_iff.mp found
    obtain ⟨hi, wEq⟩ := Array.getElem?_eq_some_iff.mp after
    exact uniqueY.eq_of_getElem_eq
      (by simpa [validatorKeys] using hj) (by simpa [validatorKeys] using hi)
      (by simpa [validatorKeys, lastEq, wEq] using preserved.trans key)
  cases before : x.state.validators.data[i]? with
  | none =>
    have absent : w.pubkey ∉ activeKeys x.state := by
      intro member
      simp only [activeKeys, keysAt, List.mem_toFinset, List.mem_filterMap] at member
      obtain ⟨j, active, key⟩ := member
      obtain ⟨v, found, _⟩ := (mem_getActiveValidatorIndices_of_indexable indexable).mp active
      have same := sameIndex found (by simpa [found] using key)
      rw [same, before] at found
      cases found
    simp [Models.supported, absent]
  | some v =>
    obtain ⟨last, found, preserved⟩ := validators_getElem?_of_validatorKeys_prefix
      (validatorKeys_prefix_and_distinct_of_chainSteps tail.chainSteps
        (.inl beforePq)).1 before
    have same : last = w := Option.some.inj (found.symm.trans after)
    have key : w.pubkey = v.pubkey := same ▸ preserved
    rw [key]
    simp only [Models.supported, activeKey_iff_of_indexable x.state indexable uniqueX
      i v before, effectiveWeight_at x.state uniqueX i v before,
      Option.map_some, Option.getD_some]

private theorem intervalGain_recent_key {fork : Fork} (s : BeaconState preset fork)
    (indexable : s.RegistryIndexable)
    (key : Cryptography.Bls.BLSPubkey) :
    key ∈ activeKeys s ∪ keysAt s (getActiveValidatorIndices s (getPreviousEpoch s)) ↔
      ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
      (isActiveValidator v (getCurrentEpoch s) = true ∨
        isActiveValidator v (getPreviousEpoch s) = true) := by
  simp only [Finset.mem_union, activeKeys, mem_keysAt_epoch_of_indexable indexable]
  constructor
  · rintro (⟨i, v, found, keyEq, active⟩ | ⟨i, v, found, keyEq, active⟩)
    · exact ⟨i, v, found, keyEq, Or.inl active⟩
    · exact ⟨i, v, found, keyEq, Or.inr active⟩
  · rintro ⟨i, v, found, keyEq, active | active⟩
    · exact Or.inl ⟨i, v, found, keyEq, active⟩
    · exact Or.inr ⟨i, v, found, keyEq, active⟩

private def intervalGain_indices (y : ForkedBeaconState preset) : Finset Nat :=
  (Finset.range y.state.validators.data.size).filter fun i =>
    ∃ w, y.state.validators.data[i]? = some w ∧
      (isActiveValidator w (getCurrentEpoch y.state) = true ∨
        isActiveValidator w (getPreviousEpoch y.state) = true)

/-- The reference gain is at most a sum over the indices recent at the later state.

It is an inequality: the slashed recent keys add terms to the index sum but not to the gain. -/
private theorem intervalGain_reference_sum {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a later run goes from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g) (beforePq : y.fork < .pq) :
    -- The reference gain from `x` to `y` is at most a sum over the indices recent at `y`.
    referenceGain x y ≤ ∑ i ∈ intervalGain_indices y,
      -- Each term is the effective balance in `y`, less that in `x` if active at `x`.
      (effectiveAt y i -
        (if (x.state.validators.data[i]?.map fun v =>
          isActiveValidator v (getCurrentEpoch x.state)).getD false then
            effectiveAt x i else 0)) := by
  have ⟨_, _, _, _, initialized⟩ := genesis
  have unique := (validatorKeys_prefix_and_distinct_of_genesis_chainSteps initialized
      (shared.append tail).chainSteps beforePq).2
  have indexable := (run_justified_separated (shared.append tail) genesis).1.registryIndexable
  have inside (i) (h : i ∈ intervalGain_indices y) : i < y.state.validators.data.size :=
    Finset.mem_range.mp (Finset.mem_filter.mp h).1
  let key (i : Nat) (h : i ∈ intervalGain_indices y) :=
    (y.state.validators.data[i]'(inside i h)).pubkey
  classical
  -- A recent key is unslashed now, so it was unslashed at the reference by forward persistence.
  --
  -- Its support over the unslashed reference keys is then its support over the active keys.
  have support : ∀ k ∈ recentKeys y.state,
      Models.supported (unslashedKeys x.state) (effectiveWeight x.state) k =
        Models.supported (activeKeys x.state) (effectiveWeight x.state) k := by
    intro k member
    unfold recentKeys at member
    have unslashedX : ¬ SlashedAt x.state k := fun slashed =>
      (Finset.mem_filter.mp member).2
        (slashedAt_forward tail slashed (.inl beforePq))
    unfold Models.supported unslashedKeys
    simp only [Finset.mem_filter, unslashedX, not_false_eq_true, and_true]
  -- The unslashed recent keys are among all recent keys, whose sum is the index envelope.
  have subset : recentKeys y.state ⊆ activeKeys y.state ∪
      keysAt y.state (getActiveValidatorIndices y.state (getPreviousEpoch y.state)) := by
    unfold recentKeys
    exact Finset.filter_subset _ _
  unfold referenceGain
  rw [Finset.sum_congr rfl (fun k member => by rw [support k member])]
  refine (Finset.sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => Nat.zero_le _)).trans
    (Nat.le_of_eq ?_)
  symm
  -- Unique keys and preserved registry positions identify the reference subtraction.
  apply Finset.sum_bij key
  · intro i hi
    obtain ⟨w, found, recent⟩ := (Finset.mem_filter.mp hi).2
    apply (intervalGain_recent_key y.state indexable _).mpr
    refine ⟨i, w, found, ?_, recent⟩
    simp only [key, (Array.getElem?_eq_some_iff.mp found).2]
  · intro i hi j hj equal
    exact unique.eq_of_getElem_eq
      (by simpa [validatorKeys] using inside i hi)
      (by simpa [validatorKeys] using inside j hj)
      (by simpa [validatorKeys, key] using equal)
  · intro k hk
    obtain ⟨i, w, found, same, recent⟩ :=
      (intervalGain_recent_key y.state indexable k).mp hk
    have hi : i ∈ intervalGain_indices y := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Array.getElem?_eq_some_iff.mp found).1, w, found, recent⟩
    refine ⟨i, hi, ?_⟩
    simpa only [key, (Array.getElem?_eq_some_iff.mp found).2] using same
  · intro i hi
    obtain ⟨w, found, _⟩ := (Finset.mem_filter.mp hi).2
    have keyEq : key i hi = w.pubkey := by
      simp only [key, (Array.getElem?_eq_some_iff.mp found).2]
    rw [keyEq, effectiveWeight_at y.state unique i w found,
      intervalGain_reference_at shared tail genesis beforePq i w found]

private def intervalGain_initial (x : ForkedBeaconState preset) (i : Nat) : Nat :=
  match x.state.validators.data[i]? with
  | none => 0
  | some v => if isActiveValidator v (getCurrentEpoch x.state) then
      actualBalanceAt x i - effectiveAt x i
    else if isActiveValidator v (getPreviousEpoch x.state) ||
        getCurrentEpoch x.state < v.activationEpoch then
      max (effectiveAt x i) (actualBalanceAt x i)
    else 0

private theorem intervalGain_path_bound {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis (config := config) (checks := checks) g)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (beforePq : y.fork < .pq) :
    referenceGain x y ≤ (∑ i ∈ intervalGain_indices y, intervalGain_initial x i) +
      ∑ i ∈ intervalGain_indices y, pathCredits i tail.balancePath := by
  refine (intervalGain_reference_sum shared tail genesis beforePq).trans ?_
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i member
  obtain ⟨w, found, recent⟩ := (Finset.mem_filter.mp member).2
  exact intervalGain_index_bound shared tail genesis twoSlots beforePq i w found recent

private theorem intervalGain_excess_sum (x : ForkedBeaconState preset)
    (indexable : x.state.RegistryIndexable) :
    initialExcess x = ∑ i ∈ Finset.range x.state.validators.data.size,
      (x.state.validators.data[i]?.map fun v =>
        if isActiveValidator v (getCurrentEpoch x.state) then
          actualBalanceAt x i - effectiveAt x i else 0).getD 0 := by
  have filterSum {α : Type} (xs : List α) (f : α → Option Nat) :
      (xs.filterMap f).sum = (xs.map fun a => (f a).getD 0).sum := by
    induction xs with
    | nil => rfl
    | cons a xs ih => cases h : f a <;> simp [h, ih]
  unfold initialExcess getActiveValidatorIndices
  rw [List.map_filterMap, filterSum]
  have zipped := funding_sum_zipIdx x.state.validators.data.toList
    (fun v i => if isActiveValidator v (getCurrentEpoch x.state) then
      actualBalanceAt x i - effectiveAt x i else 0)
  simp only [Array.length_toList, Array.getElem?_toList] at zipped
  rw [← zipped]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨v, i⟩ member
  have found := List.mem_zipIdx_iff_getElem?.mp member
  have inside := (List.getElem?_eq_some_iff.mp found).1
  have small : i < 2 ^ 64 := Nat.lt_of_lt_of_le (by simpa using inside) indexable
  have numeric : i.toUInt64.toNat = i := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' small]
  dsimp only [Function.comp_def]
  split <;> simp_all
  simp only [Nat.mod_eq_of_lt small]

private theorem intervalGain_initial_sum (x : ForkedBeaconState preset)
    (indexable : x.state.RegistryIndexable) :
    (∑ i ∈ Finset.range x.state.validators.data.size, intervalGain_initial x i) =
      activationCarry x + initialExcess x := by
  rw [intervalGain_excess_sum x indexable]
  unfold activationCarry
  rw [funding_sum_zipIdx x.state.validators.data.toList
    (fun v i => if isActiveValidator v (getCurrentEpoch x.state) then 0
      else if isActiveValidator v (getPreviousEpoch x.state) ||
          getCurrentEpoch x.state < v.activationEpoch then
        max (effectiveAt x i) (actualBalanceAt x i) else 0)]
  simp only [Array.length_toList, Array.getElem?_toList]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases found : x.state.validators.data[i]? with
  | none => simp [intervalGain_initial, found]
  | some v =>
    cases active : isActiveValidator v (getCurrentEpoch x.state) <;>
      simp [intervalGain_initial, found, active]

private theorem intervalGain_initial_subset (x y : ForkedBeaconState preset)
    (indexable : x.state.RegistryIndexable) :
    (∑ i ∈ intervalGain_indices y, intervalGain_initial x i) ≤
      activationCarry x + initialExcess x := by
  rw [← intervalGain_initial_sum x indexable]
  apply Finset.sum_le_sum_of_ne_zero
  intro i _ nonzero
  apply Finset.mem_range.mpr
  by_contra outside
  have absent : x.state.validators.data[i]? = none := Array.getElem?_eq_none_iff.mpr (by omega)
  simp [intervalGain_initial, absent] at nonzero

private theorem intervalGain_replay_bound {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a later run goes from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- An epoch holds at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (beforePq : y.fork < .pq)
    -- An epoch bound `high`.
    (high : Nat)
    -- The current epoch of `y` is at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The `events` are the balance events of the later run's steps that start by epoch `high + 1`.
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events) :
    -- The first two terms are the activation carry at `x` and its active excess balance.
    referenceGain x y ≤ activationCarry x + initialExcess x +
      -- The third term is the credits of the events at the indices recent at `y`.
      (events.map fun e => ∑ i ∈ intervalGain_indices y,
        (actualBalanceAt e.after i - actualBalanceAt e.before i)).sum := by
  have gain := intervalGain_path_bound shared tail genesis twoSlots beforePq
  have initial := intervalGain_initial_subset x y
    (shared.invariant genesis.invariant).registryIndexable
  -- Keep the endpoint support restriction when replacing path credits by replay credits.
  have covered : (∑ i ∈ intervalGain_indices y, pathCredits i tail.balancePath) ≤
      ∑ i ∈ intervalGain_indices y,
        (events.map fun e => actualBalanceAt e.after i - actualBalanceAt e.before i).sum := by
    apply Finset.sum_le_sum
    intro i _
    exact coverage_run tail high endEpoch replayed false i
  have exchange : (∑ i ∈ intervalGain_indices y,
      (events.map fun e => actualBalanceAt e.after i - actualBalanceAt e.before i).sum) =
      (events.map fun e => ∑ i ∈ intervalGain_indices y,
        (actualBalanceAt e.after i - actualBalanceAt e.before i)).sum := by
    clear replayed covered
    induction events with
    | nil => simp
    | cons e rest ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
  rw [exchange] at covered
  omega

/-- A balance event credits a set of indices at most its credits to the indices not withdrawable. -/
theorem selected_deposit_le
    -- A set `S` of registry indices and a balance event `e`.
    (S : Finset Nat) (e : BalanceEvent preset)
    -- After the event, the registry and the balances have one entry for each validator.
    (matched : BalancesMatch e.after.state)
    -- Before the event, each index of `S` is absent from the registry or not yet withdrawable.
    (selected : ∀ i ∈ S, (e.before.state.validators.data[i]?.map (fun v =>
        decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch e.before.state).toNat))).getD
          false = false) :
    -- The event credits `S` at most what it credits the indices not withdrawable before it.
    (∑ i ∈ S, (actualBalanceAt e.after i - actualBalanceAt e.before i)) ≤
      -- For a deposit event from Electra, that bound is its funding credit.
      ∑ i ∈ Finset.range e.after.state.validators.data.size,
        if (e.before.state.validators.data[i]?.map (fun v =>
            decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch e.before.state).toNat))).getD
            false then 0 else actualBalanceAt e.after i - actualBalanceAt e.before i := by
  calc
    _ = ∑ i ∈ S,
        if (e.before.state.validators.data[i]?.map (fun v =>
            decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch e.before.state).toNat))).getD
            false then 0 else actualBalanceAt e.after i - actualBalanceAt e.before i := by
      apply Finset.sum_congr rfl
      intro i member
      simp only [selected i member, Bool.false_eq_true, ↓reduceIte]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_ne_zero
      intro i _ nonzero
      apply Finset.mem_range.mpr
      by_contra outside
      have absent : e.after.state.balances.data[i]? = none :=
        Array.getElem?_eq_none_iff.mpr (by dsimp [BalancesMatch] at matched; omega)
      simp only [actualBalanceAt, absent, Option.map_none, Option.getD_none, Nat.zero_sub,
        ite_self] at nonzero
      exact nonzero rfl

private theorem intervalGain_selected_deposit (y : ForkedBeaconState preset)
    -- An epoch holds at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- A balance event `e`.
    (e : BalanceEvent preset)
    -- Each validator before the event stays at its index in `y`, with its assigned epochs.
    (kept : RegistryLifecycle e.before.state y.state)
    -- Before the event, no validator exits after its withdrawable epoch.
    (ordered : ExitsOrdered e.before.state)
    -- The current epoch of `y` is after that before the event.
    (later : (getCurrentEpoch e.before.state).toNat < (getCurrentEpoch y.state).toNat)
    -- After the event, the registry and the balances have one entry for each validator.
    (matched : BalancesMatch e.after.state) :
    -- The credits of the event to the indices recent at `y` are at most a sum.
    (∑ i ∈ intervalGain_indices y, (actualBalanceAt e.after i - actualBalanceAt e.before i)) ≤
      -- That sum is its credits to the indices not withdrawable before it.
      ∑ i ∈ Finset.range e.after.state.validators.data.size,
        if (e.before.state.validators.data[i]?.map (fun v =>
            decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch e.before.state).toNat))).getD
            false then 0 else actualBalanceAt e.after i - actualBalanceAt e.before i :=
  selected_deposit_le _ e matched fun i member => by
    cases found : e.before.state.validators.data[i]? with
    | none => rfl
    | some v =>
      obtain ⟨w, after, recent⟩ := (Finset.mem_filter.mp member).2
      have notWithdrawn := intervalGain_recent_not_withdrawn kept twoSlots ordered i v w
        found after later recent
      simp only [Option.map_some, Option.getD_some, decide_eq_false_iff_not]
      omega

private theorem intervalGain_event_credit (y : ForkedBeaconState preset)
    (e : BalanceEvent preset) (bounded : e.credits ≤ e.creditLimit) :
    (∑ i ∈ intervalGain_indices y, (actualBalanceAt e.after i - actualBalanceAt e.before i)) ≤
      e.creditLimit := by
  apply le_trans (b := e.credits) _ bounded
  unfold BalanceEvent.credits
  apply Finset.sum_le_sum_of_ne_zero
  intro i _ nonzero
  apply Finset.mem_range.mpr
  by_contra outside
  have absent : e.after.state.balances.data[i]? = none :=
    Array.getElem?_eq_none_iff.mpr (by omega)
  simp [actualBalanceAt, absent] at nonzero

private theorem intervalGain_residual_other (high : Nat)
    (e : BalanceEvent preset) (other : e.source ≠ .deposits ∧ e.source ≠ .consolidations) :
    residualCredit (config := config) high e = e.creditLimit := by
  cases source : e.source <;> simp_all [residualCredit]

private theorem intervalGain_residual_deposit (high : Nat)
    (e : BalanceEvent preset) (deposit : e.source = .deposits) :
    residualCredit (config := config) high e =
      if .pectra ≤ e.before.fork then 0 else
        if high + 1 < config.ELECTRA_FORK_EPOCH.toNat then 0 else e.creditLimit := by
  simp only [residualCredit, deposit]

private theorem intervalGain_preupgrade_credit (y : ForkedBeaconState preset) (high : Nat)
    (e : BalanceEvent preset) (deposit : e.source = .deposits)
    (before : e.before.fork < .pectra)
    (crossing : config.ELECTRA_FORK_EPOCH.toNat ≤ high + 1)
    (bounded : e.credits ≤ e.creditLimit) :
    (∑ i ∈ intervalGain_indices y, (actualBalanceAt e.after i - actualBalanceAt e.before i)) ≤
      residualCredit (config := config) high e := by
  rw [intervalGain_residual_deposit high e deposit]
  have notElectra : ¬ Fork.pectra ≤ e.before.fork := Nat.not_le.mpr before
  have notBefore : ¬ high + 1 < config.ELECTRA_FORK_EPOCH.toNat := by omega
  simp only [notElectra, notBefore, ↓reduceIte]
  exact intervalGain_event_credit y e bounded

private theorem intervalGain_crossing_sources
    -- A state `y`, an epoch bound `high` and a list of balance events.
    (y : ForkedBeaconState preset) (high : Nat)
    (events : List (BalanceEvent preset))
    -- The Electra fork epoch is at most `high + 1`.
    (crossing : config.ELECTRA_FORK_EPOCH.toNat ≤ high + 1)
    -- Each event credits at most its credit limit.
    (bounded : ∀ e ∈ events, e.credits ≤ e.creditLimit)
    (depositBudget : Nat)
    -- The deposit events from Electra credit the indices recent at `y` at most `depositBudget`.
    (deposits : (events.map fun e =>
      if e.source = .deposits ∧ .pectra ≤ e.before.fork then
        ∑ i ∈ intervalGain_indices y, (actualBalanceAt e.after i - actualBalanceAt e.before i)
      else 0).sum ≤ depositBudget)
    (transferBudget : Nat)
    -- The consolidation events credit the indices recent at `y` at most `transferBudget`.
    (transfers : (events.map fun e => if e.source = .consolidations then
      ∑ i ∈ intervalGain_indices y, (actualBalanceAt e.after i - actualBalanceAt e.before i)
      else 0).sum ≤ transferBudget) :
    -- The credits of the events to the indices recent at `y` are at most a sum of three terms.
    (events.map fun e => ∑ i ∈ intervalGain_indices y,
      (actualBalanceAt e.after i - actualBalanceAt e.before i)).sum ≤
      -- The first two terms are the deposit budget and the residual credits of the events.
      depositBudget + (events.map (residualCredit (config := config) high)).sum +
        -- The third term is the transfer budget.
        transferBudget := by
  have pointwise : ∀ e ∈ events,
      (∑ i ∈ intervalGain_indices y,
        (actualBalanceAt e.after i - actualBalanceAt e.before i)) ≤
      (if e.source = .deposits ∧ .pectra ≤ e.before.fork then
        ∑ i ∈ intervalGain_indices y, (actualBalanceAt e.after i - actualBalanceAt e.before i)
      else 0) + residualCredit (config := config) high e +
      (if e.source = .consolidations then
        ∑ i ∈ intervalGain_indices y, (actualBalanceAt e.after i - actualBalanceAt e.before i)
      else 0) := by
    intro e member
    by_cases deposit : e.source = .deposits
    · by_cases electra : .pectra ≤ e.before.fork
      · simp only [deposit, electra, and_self, ↓reduceIte]
        omega
      · simp only [deposit, electra, and_false, ↓reduceIte, Nat.zero_add]
        exact intervalGain_preupgrade_credit y high e deposit (Nat.lt_of_not_le electra) crossing
          (bounded e member)
    · by_cases transfer : e.source = .consolidations
      -- A consolidation is charged as a transfer.
      · simp only [↓reduceIte, transfer]
        omega
      · simp only [deposit, false_and, ↓reduceIte, transfer, Nat.zero_add, Nat.add_zero]
        rw [intervalGain_residual_other high e ⟨deposit, transfer⟩]
        exact intervalGain_event_credit y e (bounded e member)
  have sum := List.sum_le_sum pointwise
  rw [List.sum_map_add, List.sum_map_add] at sum
  omega

/-- From Electra, the pending deposits of a run credit at most its deposit churn window. -/
private theorem funding_deposit_le_churnWindow {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a later run goes from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- An epoch holds at least one slot.
    (slots : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- Whether the windows use the Gloas churns.
    (gloas : Bool)
    -- The flag is set when `y` is at Gloas or later.
    (flag : gloas = false → y.fork < .glamsterdam) (beforePq : y.fork < .pq)
    -- An epoch bound `high`.
    (high : Nat)
    -- The current epoch of `y` is at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The `events` are the balance events of the later run's steps that start by epoch `high + 1`.
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events) :
    -- Take the credits of the Electra deposit events to the indices not withdrawable before them.
    (events.map fun e =>
      if e.source = .deposits ∧ .pectra ≤ e.before.fork then
        ∑ i ∈ Finset.range e.after.state.validators.data.size,
          if (e.before.state.validators.data[i]?.map (fun v =>
            decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch e.before.state).toNat))).getD
            false then 0 else actualBalanceAt e.after i - actualBalanceAt e.before i
      -- They are at most the deposit churn window of `x` through epoch `high + 1`.
      else 0).sum ≤ depositChurnWindowWith (config := config) gloas x high events :=
  -- The activation churn envelope of the funded window bounds the deposit churn of each epoch.
  funding_deposit_capacity_rate shared tail genesis (absurd · (Nat.not_le_of_lt beforePq)) high
    endEpoch events replayed
    (activationRateWith (config := config) gloas x high events)
    (fun _ step contained aFork _ cached reset _ validators slot trace churnOk => by
      obtain ⟨_, read, bound⟩ := Apriori.depositChurn_le_activationChurnFor_of_stages
        (fun off => Nat.lt_of_le_of_lt aFork (flag off)) cached reset validators slot trace
        churnOk
      exact bound.trans (Apriori.activationChurnFor_mono gloas (total_le_window_of_contains
        shared tail genesis caps slots gloas flag beforePq high endEpoch events replayed step
        contained read)))

private theorem intervalGain_crossing_endpoint {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a later run goes from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- An epoch holds at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- Whether the windows use the Gloas churns.
    (gloas : Bool) (beforePq : y.fork < .pq)
    -- An epoch bound `high`.
    (high : Nat)
    -- The current epoch of `y` is at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The `events` are the balance events of the later run's steps that start by epoch `high + 1`.
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events)
    -- The Electra fork epoch is at most `high + 1`.
    (crossing : config.ELECTRA_FORK_EPOCH.toNat ≤ high + 1)
    -- Each event credits at most its credit limit.
    (bounded : ∀ e ∈ events, e.credits ≤ e.creditLimit)
    -- The deposit events from Electra credit the indices recent at `y` at most the deposit window.
    (deposits : (events.map fun e =>
      if e.source = .deposits ∧ .pectra ≤ e.before.fork then
        ∑ i ∈ intervalGain_indices y, (actualBalanceAt e.after i - actualBalanceAt e.before i)
      else 0).sum ≤ depositChurnWindowWith (config := config) gloas x high events)
    -- The consolidation events credit the indices recent at `y` at most the consolidation charge.
    (transfers : (events.map fun e => if e.source = .consolidations then
      ∑ i ∈ intervalGain_indices y, (actualBalanceAt e.after i - actualBalanceAt e.before i)
      else 0).sum ≤ consolidationCharge x events) :
    -- The first term is the activation window.
    referenceGain x y ≤ activationWindowWith (config := config) gloas x high events +
      -- The next terms are the active excess balance at `x` and the residual credits of the events.
      initialExcess x + (events.map (residualCredit (config := config) high)).sum +
      -- The last term is the consolidation charge.
      consolidationCharge x events := by
  have gain := intervalGain_replay_bound shared tail genesis twoSlots beforePq high endEpoch
    events replayed
  have sources := intervalGain_crossing_sources y high events crossing bounded
    (depositChurnWindowWith (config := config) gloas x high events) deposits _ transfers
  unfold activationWindowWith
  simp only [crossing, ↓reduceIte]
  omega

private theorem intervalGain_deposit_filter_sum (y : ForkedBeaconState preset)
    -- An epoch holds at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- A list of balance events.
    (events : List (BalanceEvent preset))
    -- Each deposit event from Electra meets one of two cases.
    (sites : ∀ e ∈ events, e.source = .deposits → .pectra ≤ e.before.fork →
      -- Either it raises no balance.
      (∀ i, actualBalanceAt e.after i ≤ actualBalanceAt e.before i) ∨
      -- Or each validator before it stays in `y`, and none exits after its withdrawable epoch.
      (RegistryLifecycle e.before.state y.state ∧ ExitsOrdered e.before.state ∧
        -- In that case, it starts at an epoch before the current epoch of `y`.
        (getCurrentEpoch e.before.state).toNat < (getCurrentEpoch y.state).toNat ∧
        -- In that case, it also ends with one balance for each validator.
        BalancesMatch e.after.state)) :
    -- The credits of those events to the indices recent at `y` are at most a sum.
    (events.map fun e => if e.source = .deposits ∧ .pectra ≤ e.before.fork then
      ∑ i ∈ intervalGain_indices y, (actualBalanceAt e.after i - actualBalanceAt e.before i)
      else 0).sum ≤
    -- That sum is their credits to the indices not withdrawable before them.
    (events.map fun e => if e.source = .deposits ∧ .pectra ≤ e.before.fork then
      ∑ i ∈ Finset.range e.after.state.validators.data.size,
        if (e.before.state.validators.data[i]?.map (fun v =>
          decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch e.before.state).toNat))).getD
          false then 0 else actualBalanceAt e.after i - actualBalanceAt e.before i
      else 0).sum := by
  apply List.sum_le_sum
  intro e member
  split
  · rename_i selected
    rcases sites e member selected.1 selected.2 with zero | ⟨kept, ordered, later, matched⟩
    · simp only [Nat.sub_eq_zero_of_le (zero _), Finset.sum_const_zero, Nat.zero_le]
    · exact intervalGain_selected_deposit y twoSlots e kept ordered later matched
  · exact Nat.le_refl _

private theorem intervalGain_deposit_sites {x y : ForkedBeaconState preset}
    -- A list of balance events.
    (events : List (BalanceEvent preset))
    -- Each event meets the facts below.
    (provenance : ∀ e ∈ events,
      -- Each validator of `x` stays in the state before the event.
      RegistryLifecycle x.state e.before.state ∧
      -- Each validator before the event stays after it.
      RegistryLifecycle e.before.state e.after.state ∧
      -- Each validator after the event stays in `y`.
      RegistryLifecycle e.after.state y.state ∧
      -- Before it, no validator exits after its withdrawable epoch.
      ExitsOrdered e.before.state ∧
      -- After it, the registry and the balances have one entry for each validator.
      BalancesMatch e.after.state ∧
      -- It starts at an epoch at least the current epoch of `x`.
      (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch e.before.state).toNat ∧
      -- It starts at an epoch at most the current epoch of `y`.
      (getCurrentEpoch e.before.state).toNat ≤ (getCurrentEpoch y.state).toNat)
    -- Each deposit event from Electra meets one of two cases.
    (epochs : ∀ e ∈ events, e.source = .deposits → .pectra ≤ e.before.fork →
      -- Either it raises no balance.
      (∀ i, actualBalanceAt e.after i ≤ actualBalanceAt e.before i) ∨
      -- Or it starts at an epoch before the current epoch of `y`.
      (getCurrentEpoch e.before.state).toNat < (getCurrentEpoch y.state).toNat) :
    -- Each deposit event from Electra meets one of two cases.
    ∀ e ∈ events, e.source = .deposits → .pectra ≤ e.before.fork →
      -- Either it raises no balance.
      (∀ i, actualBalanceAt e.after i ≤ actualBalanceAt e.before i) ∨
      -- Or each validator before it stays in `y`, and none exits after its withdrawable epoch.
      (RegistryLifecycle e.before.state y.state ∧ ExitsOrdered e.before.state ∧
        -- In that case, it starts at an epoch before the current epoch of `y`.
        (getCurrentEpoch e.before.state).toNat < (getCurrentEpoch y.state).toNat ∧
        -- In that case, it also ends with one balance for each validator.
        BalancesMatch e.after.state) := by
  intro e member deposit electra
  rcases epochs e member deposit electra with zero | later
  · exact Or.inl zero
  · obtain ⟨_, first, last, ordered, matched, _⟩ := provenance e member
    exact Or.inr ⟨first.trans last, ordered, later, matched⟩

/-- At every fork, a deposit event of a run credits recent indices at most its funding credit. -/
theorem _root_.EthLib.Consensus.Run.deposit_credit_le_funding_any_fork
    {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a later run goes from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- An epoch holds at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (within : PqUncrossed x.fork y.fork)
    -- An epoch bound `high`.
    (high : Nat)
    -- The current epoch of `y` is at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The `events` are the balance events of the later run's steps that start by epoch `high + 1`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- A set `S` of registry indices.
    (S : Finset Nat)
    -- The validator at each index of `S` is active in the current or the previous epoch of `y`.
    (recent : ∀ i ∈ S, ∃ w, y.state.validators.data[i]? = some w ∧
      (isActiveValidator w (getCurrentEpoch y.state) = true ∨
        isActiveValidator w (getPreviousEpoch y.state) = true)) :
    -- Take each deposit event from Electra.
    ∀ e ∈ events, e.source = .deposits → .pectra ≤ e.before.fork →
      -- Its credits to the indices of `S` are at most its funding credit.
      ∑ i ∈ S, (actualBalanceAt e.after i - actualBalanceAt e.before i) ≤
        funding_deposit_credit e := by
  intro e member deposit electra
  rcases replay_electra_deposit_epoch shared tail genesis high endEpoch events replayed e
    member deposit electra with zero | later
  · exact (Finset.sum_eq_zero fun i _ => Nat.sub_eq_zero_of_le (zero i)).trans_le (Nat.zero_le _)
  · obtain ⟨_, first, last, ordered, matched, _⟩ :=
      replay_event_provenance_any_fork shared tail genesis within high endEpoch events
        replayed e member
    have selected := intervalGain_selected_deposit y twoSlots e (first.trans last) ordered later
      matched
    have subset : S ⊆ intervalGain_indices y := fun i hi => by
      obtain ⟨w, found, active⟩ := recent i hi
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Array.getElem?_eq_some_iff.mp found).1, w, found, active⟩
    exact (Finset.sum_le_sum_of_subset subset).trans
      (selected.trans (le_of_eq (ite_eq_left ⟨deposit, electra⟩).symm))

/-- A deposit event of a run credits the indices recent at its end at most its funding credit. -/
theorem _root_.EthLib.Consensus.Run.deposit_credit_le_funding {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a later run goes from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The state `y` is before Gloas.
    (early : y.fork < .glamsterdam)
    -- An epoch holds at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- An epoch bound `high`.
    (high : Nat)
    -- The current epoch of `y` is at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The `events` are the balance events of the later run's steps that start by epoch `high + 1`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- A set `S` of registry indices.
    (S : Finset Nat)
    -- The validator at each index of `S` is active in the current or the previous epoch of `y`.
    (recent : ∀ i ∈ S, ∃ w, y.state.validators.data[i]? = some w ∧
      (isActiveValidator w (getCurrentEpoch y.state) = true ∨
        isActiveValidator w (getPreviousEpoch y.state) = true)) :
    -- Take each deposit event from Electra.
    ∀ e ∈ events, e.source = .deposits → .pectra ≤ e.before.fork →
      -- Its credits to the indices of `S` are at most its funding credit.
      ∑ i ∈ S, (actualBalanceAt e.after i - actualBalanceAt e.before i) ≤
        funding_deposit_credit e :=
  Run.deposit_credit_le_funding_any_fork shared tail genesis twoSlots
    (.inl (Nat.lt_trans early (by decide))) high endEpoch replayed S recent

/-- A pass lowers only a source of its queue, which has exited by the epoch of the pass. -/
private theorem consolidationPool_lowered_exited {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    -- The pass over the pending consolidations takes `s` to `t`.
    (ok : processPendingConsolidations s electra = .ok t)
    -- In `s`, pending sources are distinct, activated, and withdrawable a delay or more after exit.
    (holds : PendingConsolidationInvariant config s)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch holds at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The pass lowers the balance at index `i`.
    {i : Nat} (lowered : actualBalanceAt ⟨fork, t⟩ i < actualBalanceAt ⟨fork, s⟩ i) :
    -- Then `s` holds a validator `v` at index `i`.
    ∃ v, s.validators.data[i]? = some v ∧
      -- Its exit epoch is assigned.
      v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      -- That exit epoch is at most the current epoch of `s`.
      v.exitEpoch.toNat ≤ (getCurrentEpoch s).toNat := by
  obtain ⟨result, passed, balances, -⟩ := processPendingConsolidations_pass ok
  by_contra absent
  -- Each source of the key must wait, or it would have exited.
  have waiting : ∀ c ∈ (s.pendingConsolidations electra).data.toList,
      c.sourceIndex.toNat = i → ∀ w, s.validators.data[i]? = some w →
        getCurrentEpoch s + 1 < w.withdrawableEpoch := by
    intro c member same w found
    by_contra ready
    obtain ⟨v, read, -, ordered, assigned⟩ := (holds electra).2 c member
    rw [same, found, Option.some.injEq] at read
    subst read
    refine absent ⟨w, found, assigned, ?_⟩
    -- The next epoch does not wrap around.
    have far := getCurrentEpoch_succ_lt_farFuture twoSlots s
    have le := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp ready)
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by
      change _ < 2 ^ 64 - 1 at far
      omega)] at le
    omega
  have kept := passPendingConsolidations_balanceNotLowered_of_waiting passed waiting
  have rises := intervalLoss_balance_le (s := s) (t := t) (i := i) fun earlier found => by
    obtain ⟨later, read, le⟩ := kept earlier found
    exact ⟨later, by rw [balances]; exact read, le⟩
  omega

/-- At each consolidation event of a step, the pending queue keeps its source invariant. -/
private theorem consolidationPool_step_invariant {x y : ForkedBeaconState preset}
    (step : Step config checks x y)
    (holds : PendingConsolidationInvariant config x.state)
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events) :
    ∀ e ∈ events, e.source = .consolidations →
      PendingConsolidationInvariant config e.before.state := by
  cases step with
  | block engine signed due ok =>
    -- At every fork, a block records no consolidation event.
    exact fun e member source =>
      absurd source (Step.block_balanceEvents_no_consolidations replayed e member)
  | slot ok =>
    obtain ⟨advanced, cached, crossings, -, -, cachedOk, crossingOk, split⟩ :=
      Step.balanceEvents_slot_any_fork ok replayed
    -- The upgrades record only crossings.
    have crossed : ∀ e ∈ crossings, e.source ≠ .consolidations := fun e member source => by
      have crossing := upgradeBalanceReplay_crossing crossingOk e member
      rw [source] at crossing
      cases crossing
    rcases split with ⟨-, rfl⟩ |
      ⟨middle, -, -, recorded, recordOk, -, -, -, -, -, -, -, rfl, -, -, -, -, cutOk⟩
    · exact fun e member source => absurd source (crossed e member)
    obtain ⟨reset, deposited, epoch, depositedOk, -, equal⟩ := funding_epoch_site cutOk recordOk
    -- The slot processing writes only roots, so the queue and its sources are those of the step.
    have cachedHolds : PendingConsolidationInvariant config cached := by
      obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
      exact holds
    -- The stages before the pending deposits keep the invariant.
    have resetHolds : PendingConsolidationInvariant config reset :=
      epoch.trace.transport
        (fun a b => PendingConsolidationInvariant config a → PendingConsolidationInvariant config b)
        (fun _ => id) (fun one two => two ∘ one)
        (fun _ _ _ _ computed =>
          (EpochStage.action_cases.mp computed).pendingConsolidationInvariant)
        cachedHolds
    intro e member source
    rcases List.mem_append.mp member with inner | outer
    · rw [equal] at inner
      by_cases electra : .pectra ≤ x.fork
      · simp only [electra, ↓reduceDIte, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at inner
        rcases inner with (rewarded | rfl) | rfl | rfl
        · rcases replayRewards_sources (by simp) epoch.replay e rewarded with h | h | h <;>
            rw [h] at source <;> cases source
        · cases source
        · cases source
        · simp only [EpochStage.Edge, electra, ↓reduceDIte] at depositedOk
          exact resetHolds.pendingDeposits depositedOk
      · simp only [electra, ↓reduceDIte, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, List.append_nil] at inner
        rcases inner with rewarded | rfl
        · rcases replayRewards_sources (by simp) epoch.replay e rewarded with h | h | h <;>
            rw [h] at source <;> cases source
        · cases source
    · exact absurd source (crossed e outer)

/-- A consolidation event of a run is a pass at Electra or later, before the end of the run. -/
private theorem consolidationPool_event_facts {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a later run goes from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g) (beforePq : y.fork < .pq)
    -- An epoch bound `high`.
    (high : Nat)
    -- The current epoch of `y` is at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The `events` are the balance events of the later run's steps that start by epoch `high + 1`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- The event `e` is one of them.
    (e : BalanceEvent preset) (member : e ∈ events)
    -- Its source is the consolidations.
    (source : e.source = .consolidations) :
    -- With a positive withdrawal delay, its queue keeps its source invariant.
    (0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
      PendingConsolidationInvariant config e.before.state) ∧
      -- It runs in an epoch before the current epoch of `y`.
      (getCurrentEpoch e.before.state).toNat < (getCurrentEpoch y.state).toNat ∧
      -- Each validator before it lives on to `y`, at its index, with its assigned epochs.
      RegistryLifecycle e.before.state y.state ∧
      -- Its two states `a` and `b` share one fork, at Electra or later.
      ∃ (fork : Fork) (a b : BeaconState preset fork) (electra : .pectra ≤ fork),
        e.before = ⟨fork, a⟩ ∧ e.after = ⟨fork, b⟩ ∧
          -- The pass over the pending consolidations takes `a` to `b`.
          processPendingConsolidations a electra = .ok b := by
  induction tail generalizing events with
  | nil => cases replayed; simp at member
  | @snoc middle last pre step ih =>
    have selected := (UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le).trans endEpoch
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    simp only [selected, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
    obtain ⟨added, addedOk, rfl⟩ := rest
    rcases List.mem_append.mp member with old | added
    · obtain ⟨holds, lt, life, plain⟩ :=
        ih (Nat.lt_of_le_of_lt step.chainStep.fork_le beforePq) selected priorOk old
      exact ⟨holds,
        Nat.lt_of_lt_of_le lt (UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le),
        life.trans (RegistryLifecycle.chainStep step.chainStep (.inl beforePq)), plain⟩
    · obtain ⟨_, during, final, _, _, _, _, _, _, _, _, kind, _, pending, _⟩ :=
        (intervalLoss_step_sites step (.inl beforePq)
          (run_justified_separated (shared.append pre) genesis).1 addedOk).1 e added
      refine ⟨fun delay => consolidationPool_step_invariant step
          ((shared.append pre).pendingConsolidationsOrdered_of_lt_pq genesis delay
            (Nat.lt_of_le_of_lt step.chainStep.fork_le beforePq)).1 addedOk e added
          source, pending source, during.trans final, ?_⟩
      rcases kind with crossing | block | epoch
      · rw [crossing.1] at source
        cases source
      · obtain ⟨_, _, _, _, _, _, _, _, _, notPending, _⟩ := block
        exact absurd source notPending
      · exact epoch.2.2.2.1.2.2.1 source

/-- A consolidation event of a run starts at Electra or later. -/
theorem _root_.EthLib.Consensus.Run.consolidation_event_electra
    {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a later run goes from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    (within : PqUncrossed x.fork y.fork)
    -- An epoch bound `high`.
    (high : Nat)
    -- The current epoch of `y` is at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The `events` are the balance events of the later run's steps that start by epoch `high + 1`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- The event `e` is one of them.
    (e : BalanceEvent preset) (member : e ∈ events)
    -- Its source is the consolidations.
    (source : e.source = .consolidations) :
    -- The state before `e` is at Electra or later.
    .pectra ≤ e.before.fork := by
  induction tail generalizing events with
  | nil => cases replayed; simp at member
  | @snoc middle last pre step ih =>
    have selected := (UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le).trans endEpoch
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    simp only [selected, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
    obtain ⟨added, addedOk, rfl⟩ := rest
    rcases List.mem_append.mp member with old | added
    · exact ih (within.prefix step.chainStep.fork_le) selected priorOk old
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, kind, -⟩ :=
        (intervalLoss_step_sites step (within.suffix (fork_le_of_chainSteps pre.chainSteps))
          (run_justified_separated (shared.append pre) genesis).1 addedOk).1 e added
      rcases kind with crossing | block | epoch
      · rw [crossing.1] at source
        cases source
      · obtain ⟨_, _, _, _, _, _, _, _, _, notPending, _⟩ := block
        exact absurd source notPending
      · obtain ⟨fork, a, -, electra, before, -⟩ := epoch.2.2.2.1.2.2.1 source
        rw [before]
        exact electra

/-- A run that ends before Electra has no consolidation event. -/
theorem _root_.EthLib.Consensus.Run.no_consolidation_event_before_electra
    {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a later run goes from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The run ends before Electra.
    (before : y.fork < .pectra)
    -- An epoch bound `high`.
    (high : Nat)
    -- The current epoch of `y` is at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The `events` are the balance events of the later run's steps that start by epoch `high + 1`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    -- No event has the consolidations as its source.
    ∀ e ∈ events, e.source ≠ .consolidations := by
  intro e member source
  have beforePq : y.fork < .pq := Nat.lt_trans before (by decide)
  have electra := Run.consolidation_event_electra shared tail genesis (.inl beforePq) high endEpoch
    replayed e member source
  have bounded := replay_event_fork_le_any_fork shared tail genesis (.inl beforePq) high endEpoch
    events replayed e member
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans electra bounded) before)

/-- At every fork, the consolidation events of a run credit recent indices at most the pool. -/
theorem _root_.EthLib.Consensus.Run.consolidation_credits_le_pool_any_fork
    {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a later run goes from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch holds at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (beforePq : y.fork < .pq)
    -- An epoch bound `high`.
    (high : Nat)
    -- The current epoch of `y` is at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The `events` are the balance events of the later run's steps that start by epoch `high + 1`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- A set `S` of registry indices.
    (S : Finset Nat)
    -- The validator at each index of `S` is active in the current or the previous epoch of `y`.
    (recent : ∀ i ∈ S, ∃ w, y.state.validators.data[i]? = some w ∧
      (isActiveValidator w (getCurrentEpoch y.state) = true ∨
        isActiveValidator w (getPreviousEpoch y.state) = true)) :
    -- The consolidation events credit the indices of `S` at most the pool.
    (events.map fun e => if e.source = .consolidations then
      ∑ i ∈ S, (actualBalanceAt e.after i - actualBalanceAt e.before i) else 0).sum ≤
      -- The pool holds what the sources of those events can pay out.
      consolidationPool x events := by
  refine DirectSafety.consolidation_credits_le_pool_of_conserved x events S (fun i => ?_)
    (tail.consolidation_credits_eq_debits_any_fork high replayed) ?_
  · have conserved := tail.balanceEvents_conserved high endEpoch replayed i
    omega
  -- A source that a pass pays out has exited by then, so it is not recent.
  intro e member source i inS
  by_contra lowered
  obtain ⟨holds, later, life, fork, a, b, electra, beforeEq, afterEq, ok⟩ :=
    consolidationPool_event_facts shared tail genesis beforePq high endEpoch replayed e member
      source
  replace holds := holds delay
  rw [beforeEq] at holds later life
  change (getCurrentEpoch a).toNat < _ at later
  rw [beforeEq, afterEq] at lowered
  obtain ⟨v, found, assigned, exited⟩ :=
    consolidationPool_lowered_exited ok holds delay twoSlots (Nat.lt_of_not_le lowered)
  obtain ⟨w, located, recent⟩ := recent i inS
  -- The source exits before the last two epochs of the run, so it is not recent.
  have gone := intervalGain_no_reentry (x := ⟨fork, a⟩) life i v w found located assigned
    (by rw [getPreviousEpoch_toNat]; omega)
  rcases recent with current | previous
  · simp [gone.1] at current
  · simp [gone.2] at previous

/-- The consolidation events of a run credit the indices recent at its end at most the pool. -/
theorem _root_.EthLib.Consensus.Run.consolidation_credits_le_pool
    {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a later run goes from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch holds at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The state `y` is before Gloas.
    (early : y.fork < .glamsterdam)
    -- An epoch bound `high`.
    (high : Nat)
    -- The current epoch of `y` is at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The `events` are the balance events of the later run's steps that start by epoch `high + 1`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- A set `S` of registry indices.
    (S : Finset Nat)
    -- The validator at each index of `S` is active in the current or the previous epoch of `y`.
    (recent : ∀ i ∈ S, ∃ w, y.state.validators.data[i]? = some w ∧
      (isActiveValidator w (getCurrentEpoch y.state) = true ∨
        isActiveValidator w (getPreviousEpoch y.state) = true)) :
    -- The consolidation events credit the indices of `S` at most the pool.
    (events.map fun e => if e.source = .consolidations then
      ∑ i ∈ S, (actualBalanceAt e.after i - actualBalanceAt e.before i) else 0).sum ≤
      -- The pool holds what the sources of those events can pay out.
      consolidationPool x events :=
  Run.consolidation_credits_le_pool_any_fork shared tail genesis delay twoSlots
    (Nat.lt_trans early (by decide)) high endEpoch replayed S recent

private theorem intervalGain_events_bounded {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis (config := config) (checks := checks) g) (high : Nat)
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events) :
    EventsBounded events := by
  obtain ⟨actual, actualOk, bounded⟩ := shared.balanceEvents_bounded_any_fork tail genesis high
  cases Except.ok.inj (actualOk.symm.trans replayed)
  exact bounded

private theorem intervalGain_crossing_of_interfaces {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a later run goes from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch holds at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Whether the windows use the Gloas churns.
    (gloas : Bool)
    -- The flag is set when `y` is at Gloas or later.
    (flag : gloas = false → y.fork < .glamsterdam) (beforePq : y.fork < .pq)
    -- An epoch bound `high`.
    (high : Nat)
    -- The current epoch of `y` is at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The `events` are the balance events of the later run's steps that start by epoch `high + 1`.
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events)
    -- The Electra fork epoch is at most `high + 1`.
    (crossing : config.ELECTRA_FORK_EPOCH.toNat ≤ high + 1) :
    -- The first term is the activation window.
    referenceGain x y ≤ activationWindowWith (config := config) gloas x high events +
      -- The next terms are the active excess balance at `x` and the residual credits of the events.
      initialExcess x + (events.map (residualCredit (config := config) high)).sum +
      -- The last term is the consolidation charge.
      consolidationCharge x events := by
  have bounded (e) (member : e ∈ events) : e.credits ≤ e.creditLimit :=
    (intervalGain_events_bounded shared tail genesis high events replayed e member).1
  apply intervalGain_crossing_endpoint shared tail genesis twoSlots gloas beforePq high endEpoch
    events replayed crossing bounded
  -- The consolidations credit the recent keys at most their credit limits and their pool.
  case transfers =>
    refine le_min ?_ (Run.consolidation_credits_le_pool_any_fork shared tail genesis delay
      twoSlots beforePq high endEpoch replayed _ fun i member => ?_)
    · unfold consolidationCredits
      apply List.sum_le_sum
      intro e member
      split
      · exact intervalGain_event_credit y e (bounded e member)
      · exact Nat.le_refl _
    · obtain ⟨-, w, found, active⟩ := Finset.mem_filter.mp member
      exact ⟨w, found, active⟩
  exact (intervalGain_deposit_filter_sum y twoSlots events
    (intervalGain_deposit_sites events
      (replay_event_provenance_any_fork shared tail genesis (.inl beforePq) high endEpoch events
        replayed)
      (replay_electra_deposit_epoch shared tail genesis high endEpoch
        events replayed))).trans
      (funding_deposit_le_churnWindow shared tail genesis caps (by omega) gloas flag beforePq high
        endEpoch events replayed)

private theorem intervalGain_joining_split {x y : ForkedBeaconState preset}
    -- A run leads from `x` to `y`.
    (tail : Run config checks x y)
    -- Two bounds.
    (newBound carryBound : Nat)
    -- The keys recent at `y` but not at `x` weigh at most `newBound` at `y`.
    (newKeys : Models.stake (effectiveWeight y.state)
      (recentKeys y.state \ recentKeys x.state) ≤ newBound)
    -- The keys recent at both but not active at `x` weigh at most `carryBound` at `y`.
    (oldKeys : Models.stake (effectiveWeight y.state)
      ((recentKeys y.state ∩ recentKeys x.state) \ activeKeys x.state) ≤ carryBound)
    -- The step does not cross into PQ.
    (within : PqUncrossed x.fork y.fork) :
    -- The keys recent at `y` but not active at `x` weigh at most the two bounds together at `y`.
    Models.stake (effectiveWeight y.state) (recentKeys y.state \ activeKeys x.state) ≤
      newBound + carryBound := by
  -- A key recent now and active at the reference was unslashed there, so recent there too.
  have active : ∀ k ∈ recentKeys y.state, k ∈ activeKeys x.state → k ∈ recentKeys x.state := by
    intro k recent member
    unfold recentKeys at recent ⊢
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ member, fun slashed =>
      (Finset.mem_filter.mp recent).2 (slashedAt_forward tail slashed within)⟩
  have partition : recentKeys y.state \ activeKeys x.state =
      (recentKeys y.state \ recentKeys x.state) ∪
        ((recentKeys y.state ∩ recentKeys x.state) \ activeKeys x.state) := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro ⟨recent, inactive⟩
      by_cases old : k ∈ recentKeys x.state
      · exact Or.inr ⟨⟨recent, old⟩, inactive⟩
      · exact Or.inl ⟨recent, old⟩
    · rintro (⟨recent, fresh⟩ | ⟨⟨recent, _⟩, inactive⟩)
      · exact ⟨recent, fun h => fresh (active k recent h)⟩
      · exact ⟨recent, inactive⟩
  have disjoint : Disjoint (recentKeys y.state \ recentKeys x.state)
      ((recentKeys y.state ∩ recentKeys x.state) \ activeKeys x.state) := by
    apply Finset.disjoint_left.mpr
    intro k first last
    exact (Finset.mem_sdiff.mp first).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp last).1).2
  unfold Models.stake at *
  rw [partition, Finset.sum_union disjoint]
  exact Nat.add_le_add newKeys oldKeys

/-- The reference gain splits into the gains of reference-active keys and the joining stake.

It is an inequality over the unslashed recent keys.

A recent key is unslashed now, so by forward persistence it was unslashed at the reference.

The run must not cross into PQ, whose upgrade rewrites every key and moves exits. -/
private theorem intervalGain_reference_partition {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (within : PqUncrossed x.fork y.fork) :
    referenceGain x y ≤ gaining x y +
      Models.stake (effectiveWeight y.state) (recentKeys y.state \ activeKeys x.state) := by
  classical
  have partition : recentKeys y.state =
      (recentKeys y.state ∩ activeKeys x.state) ∪
        (recentKeys y.state \ activeKeys x.state) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have disjoint : Disjoint (recentKeys y.state ∩ activeKeys x.state)
      (recentKeys y.state \ activeKeys x.state) := by
    apply Finset.disjoint_left.mpr
    intro k first last
    exact (Finset.mem_sdiff.mp last).2 (Finset.mem_inter.mp first).2
  unfold referenceGain
  conv_lhs => rw [partition, Finset.sum_union disjoint]
  apply Nat.add_le_add
  · unfold gaining
    rw [Finset.inter_comm]
    apply Finset.sum_le_sum
    intro k member
    obtain ⟨active, recent⟩ := Finset.mem_inter.mp member
    unfold recentKeys at recent
    have unslashedX : ¬ SlashedAt x.state k := fun slashed =>
      (Finset.mem_filter.mp recent).2 (slashedAt_forward tail slashed within)
    have reference : k ∈ unslashedKeys x.state := by
      unfold unslashedKeys
      exact Finset.mem_filter.mpr ⟨active, unslashedX⟩
    simp [Models.supported, reference]
  · unfold Models.stake
    apply Finset.sum_le_sum
    intro k member
    have absent : k ∉ unslashedKeys x.state := fun reference => (Finset.mem_sdiff.mp member).2
      (by unfold unslashedKeys at reference; exact (Finset.mem_filter.mp reference).1)
    simp [Models.supported, absent]

private theorem intervalGain_active_sum (x : ForkedBeaconState preset)
    (unique : PubkeysDistinct x.state) (indexable : x.state.RegistryIndexable)
    (f : Cryptography.Bls.BLSPubkey → Nat) :
    (∑ k ∈ activeKeys x.state, f k) =
      ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map fun i =>
        (x.state.validators.data[i.toNat]?.map fun v => f v.pubkey).getD 0).sum := by
  let indices := getActiveValidatorIndices x.state (getCurrentEpoch x.state)
  have nodup : indices.Nodup := by
    simpa [indices, List.Nodup] using
      (getActiveValidatorIndices_sorted_of_indexable indexable (getCurrentEpoch x.state)).imp
        UInt64.ne_of_lt
  rw [activeKeys, keys_sum x.state _ unique (fun i member => by
      obtain ⟨v, found, _⟩ := (mem_getActiveValidatorIndices_of_indexable indexable).mp member
      exact (Array.getElem?_eq_some_iff.mp found).1),
    List.sum_toFinset _ nodup]

/-- Before Electra a reference-active key gains at most its credits and its room below the cap. -/
private theorem intervalGain_active_path {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset) (early : y.fork < .pectra) :
    gaining x y ≤ ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map fun i =>
      min (actualBalanceAt x i.toNat - effectiveAt x i.toNat + pathCredits i.toNat tail.balancePath)
        (preset.MAX_EFFECTIVE_BALANCE.toNat - effectiveAt x i.toNat)).sum := by
  have ⟨_, _, _, _, initialized⟩ := genesis
  have uniqueX := (validatorKeys_prefix_and_distinct_of_genesis_chainSteps initialized
      shared.chainSteps
        (Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) (Nat.lt_trans early
          (by decide)))).2
  have uniqueY := (validatorKeys_prefix_and_distinct_of_genesis_chainSteps initialized
      (shared.append tail).chainSteps (Nat.lt_trans early (by decide))).2
  have capped := (shared.append tail).effectiveBalance_capped genesis caps
  have allKeys : gaining x y ≤ ∑ k ∈ activeKeys x.state,
      (effectiveWeight y.state k - effectiveWeight x.state k) := by
    apply Finset.sum_le_sum_of_subset
    exact Finset.inter_subset_left
  apply allKeys.trans
  have indexable := (shared.invariant genesis.invariant).registryIndexable
  rw [intervalGain_active_sum x uniqueX indexable]
  apply List.sum_le_sum
  intro i member
  obtain ⟨v, before, _⟩ :=
    (mem_getActiveValidatorIndices_of_indexable
      (shared.invariant genesis.invariant).registryIndexable).mp member
  obtain ⟨w, after, key⟩ := validators_getElem?_of_validatorKeys_prefix
      (validatorKeys_prefix_and_distinct_of_chainSteps tail.chainSteps
        (.inl (Nat.lt_trans early (by decide)))).1 before
  have first := effectiveWeight_at x.state uniqueX i.toNat v before
  have last := effectiveWeight_at y.state uniqueY i.toNat w after
  have gain := intervalGain_existing_funding tail i.toNat
    (Array.getElem?_eq_some_iff.mp before).1
  -- Before Electra the cap of every validator is the maximum effective balance.
  have cap : effectiveAt y i.toNat ≤ preset.MAX_EFFECTIVE_BALANCE.toNat := by
    have bound := capped w (Array.mem_of_getElem? after)
    have notElectra : ¬ Fork.pectra ≤ y.fork := Nat.not_le_of_lt early
    simp only [maxEffectiveBalanceAtFork, notElectra, ↓reduceIte] at bound
    simpa only [effectiveAt, after, Option.map_some, Option.getD_some] using
      UInt64.le_iff_toNat_le.mp bound
  simp only [before, Option.map_some, Option.getD_some]
  rw [first, ← key, last]
  have etaX : (⟨x.fork, x.state⟩ : ForkedBeaconState preset) = x := by cases x; rfl
  have etaY : (⟨y.fork, y.state⟩ : ForkedBeaconState preset) = y := by cases y; rfl
  rw [etaX, etaY]
  exact le_min (by omega) (by omega)

private theorem intervalGain_active_event (x : ForkedBeaconState preset)
    (indexable : x.state.RegistryIndexable) (e : BalanceEvent preset)
    (bounded : e.credits ≤ e.creditLimit) :
    ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map fun i =>
      actualBalanceAt e.after i.toNat - actualBalanceAt e.before i.toNat).sum ≤ e.creditLimit := by
  let indices := getActiveValidatorIndices x.state (getCurrentEpoch x.state)
  have nodup : indices.Nodup := by
    simpa [indices, List.Nodup] using
      (getActiveValidatorIndices_sorted_of_indexable indexable (getCurrentEpoch x.state)).imp
        UInt64.ne_of_lt
  rw [← List.sum_toFinset _ nodup]
  have injective : Function.Injective UInt64.toNat := fun _ _ h => UInt64.toNat_inj.mp h
  rw [← Finset.sum_image (f := fun i => actualBalanceAt e.after i - actualBalanceAt e.before i)
    (g := UInt64.toNat) (fun _ _ _ _ h => injective h)]
  apply le_trans (b := e.credits) _ bounded
  unfold BalanceEvent.credits
  apply Finset.sum_le_sum_of_ne_zero
  intro i _ nonzero
  apply Finset.mem_range.mpr
  by_contra outside
  have absent : e.after.state.balances.data[i]? = none :=
    Array.getElem?_eq_none_iff.mpr (by omega)
  simp [actualBalanceAt, absent] at nonzero

/-- Before Electra the reference-active gain is charged the initial excess and the credits. -/
private theorem intervalGain_active_residual {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a later run goes from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The run ends before Electra.
    (early : y.fork < .pectra)
    -- An epoch bound `high`.
    (high : Nat)
    -- The current epoch of `y` is at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The Electra fork epoch is after `high + 1`.
    (preFork : high + 1 < config.ELECTRA_FORK_EPOCH.toNat)
    -- The `events` are the balance events of the later run's steps that start by epoch `high + 1`.
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events) :
    gaining x y ≤ (events.map (residualCredit (config := config) high)).sum +
      -- The second term is the deposit headroom, per validator at most its room below the cap.
      depositHeadroom (config := config) x high events := by
  have gloas : y.fork < .glamsterdam := Nat.lt_trans early (by decide)
  let indices := getActiveValidatorIndices x.state (getCurrentEpoch x.state)
  let deposit (e : BalanceEvent preset) : Prop := e.source = .deposits ∧ e.before.fork < .pectra
  let credit (e : BalanceEvent preset) (i : Nat) : Nat :=
    actualBalanceAt e.after i - actualBalanceAt e.before i
  -- Every deposit of a run that ends before Electra is a deposit before Electra.
  have earlier (e) (member : e ∈ events) (source : e.source = .deposits) : deposit e :=
    ⟨source, Nat.lt_of_le_of_lt
      (replay_event_fork_le shared tail genesis gloas high endEpoch events replayed e member)
      early⟩
  have exchange {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
      (xs.map fun a => (ys.map (f a)).sum).sum =
        (ys.map fun b => (xs.map fun a => f a b).sum).sum := by
    induction xs with
    | nil => simp
    | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih, List.sum_map_add]
  -- Per key, split the credits into deposits and the rest, and cap only the deposits.
  have perKey : ∀ i ∈ indices,
      min (actualBalanceAt x i.toNat - effectiveAt x i.toNat +
          pathCredits i.toNat tail.balancePath)
        (preset.MAX_EFFECTIVE_BALANCE.toNat - effectiveAt x i.toNat) ≤
      (events.map fun e => if deposit e then 0 else credit e i.toNat).sum +
        min (actualBalanceAt x i.toNat - effectiveAt x i.toNat +
            (events.map fun e => if deposit e then credit e i.toNat else 0).sum)
          (preset.MAX_EFFECTIVE_BALANCE.toNat - effectiveAt x i.toNat) := by
    intro i _
    have covered := coverage_run tail high endEpoch replayed false i.toNat
    simp only [coveragePath, coverageDelta, Bool.false_eq_true, ↓reduceIte] at covered
    have split : (events.map fun e => credit e i.toNat).sum =
        (events.map fun e => if deposit e then 0 else credit e i.toNat).sum +
          (events.map fun e => if deposit e then credit e i.toNat else 0).sum := by
      rw [← List.sum_map_add]
      congr 1
      apply List.map_congr_left
      intro e _
      split <;> simp
    change _ ≤ (events.map fun e => credit e i.toNat).sum at covered
    rw [split] at covered
    rcases Nat.le_total (actualBalanceAt x i.toNat - effectiveAt x i.toNat +
        (events.map fun e => if deposit e then credit e i.toNat else 0).sum)
      (preset.MAX_EFFECTIVE_BALANCE.toNat - effectiveAt x i.toNat) with small | large
    · rw [min_eq_left small]
      exact (min_le_left _ _).trans (by omega)
    · rw [min_eq_right large]
      exact (min_le_right _ _).trans (by omega)
  -- The non-deposit credits of each event are within its residual charge.
  have rest : (indices.map fun i =>
      (events.map fun e => if deposit e then 0 else credit e i.toNat).sum).sum ≤
      -- The first term is the residual credits of the events.
      (events.map (residualCredit (config := config) high)).sum := by
    rw [exchange]
    apply List.sum_le_sum
    intro e member
    by_cases charged : deposit e
    · simp [charged]
    · simp only [charged, ↓reduceIte]
      have source : e.source ≠ .deposits := fun source => charged (earlier e member source)
      -- A run that ends before Electra has no pass of pending consolidations.
      have transfer : e.source ≠ .consolidations := fun transfer => by
        obtain ⟨-, -, -, fork, a, b, electra, beforeEq, -⟩ := consolidationPool_event_facts shared
          tail genesis (Nat.lt_trans early (by decide)) high endEpoch replayed e member transfer
        have atMost := replay_event_fork_le shared tail genesis gloas high endEpoch events replayed
          e member
        rw [beforeEq] at atMost
        exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans electra atMost) early) (by decide)
      rw [intervalGain_residual_other high e ⟨source, transfer⟩]
      exact intervalGain_active_event x (shared.invariant genesis.invariant).registryIndexable e
        (intervalGain_events_bounded shared tail genesis high
          events replayed e member).1
  refine (intervalGain_active_path shared tail genesis caps early).trans ?_
  refine (List.sum_le_sum perKey).trans ?_
  rw [List.sum_map_add]
  have headroom : depositHeadroom (config := config) x high events = (indices.map fun i =>
      min (actualBalanceAt x i.toNat - effectiveAt x i.toNat +
          (events.map fun e => if deposit e then credit e i.toNat else 0).sum)
        (preset.MAX_EFFECTIVE_BALANCE.toNat - effectiveAt x i.toNat)).sum := by
    simp only [depositHeadroom, preFork, ↓reduceIte]
    rfl
  rw [headroom]
  omega

/-- Before Electra, the boundary stake and `T` per scheduled validator fit the activation carry.

Here `T` is `MAX_EFFECTIVE_BALANCE`.

Both come from validators inactive at the current epoch of `x`, and no validator is in both.

A scheduled validator keeps at least `T` of effective balance, so its carry is at least `T`. -/
private theorem intervalGain_boundary_scheduled_carry {g x : ForkedBeaconState preset}
    (shared : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    (early : x.fork < .pectra) :
    boundaryStake x + preset.MAX_EFFECTIVE_BALANCE.toNat * Apriori.scheduledActivationCount x ≤
      activationCarry x := by
  have ⟨_, _, _, _, initialized⟩ := genesis
  have unique := (validatorKeys_prefix_and_distinct_of_genesis_chainSteps initialized
    shared.chainSteps (Nat.lt_trans early (by decide))).2
  refine Nat.add_le_add_right
    (boundaryStake_le_cohort x (Nat.lt_trans early (by decide)) unique) _ |>.trans ?_
  let selected := fun v : Validator =>
    v.activationEpoch.toNat < (getCurrentEpoch x.state).toNat &&
      v.exitEpoch.toNat == (getCurrentEpoch x.state).toNat
  let scheduled := fun v : Validator =>
    decide (getCurrentEpoch x.state < v.activationEpoch) && v.activationEpoch != FAR_FUTURE_EPOCH
  have filtered (vs : List Validator) :
      ((vs.filter selected).map (·.effectiveBalance.toNat)).sum =
        (vs.map fun v => if selected v then v.effectiveBalance.toNat else 0).sum := by
    simpa only [Bool.decide_eq_true] using
      (Base.sum_map_ite_eq_sum_filter (selected · = true) (·.effectiveBalance.toNat) vs).symm
  have counted (vs : List Validator) : preset.MAX_EFFECTIVE_BALANCE.toNat * vs.countP scheduled =
      (vs.map fun v => if scheduled v then preset.MAX_EFFECTIVE_BALANCE.toNat else 0).sum := by
    induction vs with
    | nil => simp
    | cons v rest ih => cases chosen : scheduled v <;>
        simp [chosen, Nat.mul_add, ih, Nat.add_comm]
  have forget (f : Validator → Nat) : (x.state.validators.data.toList.zipIdx.map fun (v, _) =>
      f v) = x.state.validators.data.toList.map f :=
    (List.map_map (f := Prod.fst) (g := f)).symm.trans
      (congrArg (List.map _) (List.zipIdx_map_fst 0 _))
  unfold inheritedCohort activationCarry Apriori.scheduledActivationCount
  rw [← List.foldl_map (f := fun v : Validator => v.effectiveBalance.toNat)
    (g := fun n v => n + v), ← List.sum_eq_foldl, filtered, counted, ← forget, ← forget,
    ← List.sum_map_add]
  apply List.sum_le_sum
  rintro ⟨v, i⟩ member
  have found : x.state.validators.data[i]? = some v := by
    simpa using List.mem_zipIdx_iff_getElem?.mp member
  have effective : effectiveAt x i = v.effectiveBalance.toNat := by simp [effectiveAt, found]
  by_cases cohort : selected v = true
  · -- A validator of the exiting cohort is active only at the previous epoch.
    have membership : v.activationEpoch.toNat < (getCurrentEpoch x.state).toNat ∧
        v.exitEpoch.toNat = (getCurrentEpoch x.state).toNat := by
      simpa [selected] using cohort
    obtain ⟨previous, inactive⟩ := (previous_only_iff_exit x.state v).mpr membership
    have notScheduled : scheduled v = false := by
      simp only [scheduled, Bool.and_eq_false_iff, decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt]
      omega
    simp only [cohort, ↓reduceIte, notScheduled, Bool.false_eq_true, Nat.add_zero, inactive,
      previous, Bool.true_or, effective]
    exact Nat.le_max_left _ _
  · by_cases chosen : scheduled v = true
    · -- A scheduled validator is not active yet, and keeps at least `T`.
      have both := chosen
      simp only [scheduled, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at both
      have inactive : isActiveValidator v (getCurrentEpoch x.state) = false := by
        simp only [isActiveValidator, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        exact Or.inl (UInt64.not_le.mpr both.1)
      have reserve := UInt64.le_iff_toNat_le.mp
        (shared.scheduled_activation_reserve genesis caps aligned early i v found both.1 both.2)
      simp only [cohort, Bool.false_eq_true, ↓reduceIte, chosen, Nat.zero_add, inactive,
        both.1, decide_true, Bool.or_true, effective]
      exact reserve.trans (Nat.le_max_left _ _)
    · simp only [cohort, Bool.false_eq_true, ↓reduceIte, chosen, Nat.add_zero]
      exact Nat.zero_le _

/-- Before Electra, the new recent keys weigh at most a cap per scheduled or churned validator. -/
private theorem newRecent_stake_le_countChurn {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a later run goes from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- An epoch holds at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The run ends before Electra.
    (early : y.fork < .pectra)
    -- An epoch bound `high`.
    (high : Nat)
    -- The current epoch of `y` is at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1) :
    -- The keys recent at `y` but not at `x` weigh at most a sum of two terms at `y`.
    Models.stake (effectiveWeight y.state) (recentKeys y.state \ recentKeys x.state) ≤
      -- The first term is the Phase0 cap per validator set to activate after the current epoch.
      preset.MAX_EFFECTIVE_BALANCE.toNat * Apriori.scheduledActivationCount x +
        -- The second term is that cap per validator of the count churn, per epoch of the window.
        driftHorizon x high * countChurn (config := config) x high *
          preset.MAX_EFFECTIVE_BALANCE.toNat := by
  have start := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  have within : (getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat ≤
      driftHorizon x high - 1 := by unfold driftHorizon; omega
  have horizon : (getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat ≤
      driftHorizon x high := by unfold driftHorizon; omega
  unfold countChurn countWindow
  rcases le_total (Apriori.activeCountPath config
      (Apriori.referenceCount x + Apriori.scheduledActivationCount x) (driftHorizon x high - 1))
    (registryWindow x high) with path | registry
  · -- The new recent keys join the keys active at `x` on the count path.
    rw [min_eq_left path]
    have growth := Apriori.Internal.countPath_growth_window config
      (Apriori.referenceCount x + Apriori.scheduledActivationCount x) _ _ within
    have scaled := Nat.mul_le_mul_left preset.MAX_EFFECTIVE_BALANCE.toNat
      (show Apriori.activeCountPath config
          (Apriori.referenceCount x + Apriori.scheduledActivationCount x)
          ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) -
            Apriori.referenceCount x ≤
          Apriori.scheduledActivationCount x + driftHorizon x high *
            cohortCap config (Apriori.activeCountPath config
              (Apriori.referenceCount x + Apriori.scheduledActivationCount x)
                (driftHorizon x high - 1)) by
        have := Nat.mul_le_mul_right (cohortCap config (Apriori.activeCountPath config
          (Apriori.referenceCount x + Apriori.scheduledActivationCount x)
            (driftHorizon x high - 1))) (Nat.sub_le (driftHorizon x high) 1)
        omega)
    rw [Nat.mul_add, Nat.mul_comm preset.MAX_EFFECTIVE_BALANCE.toNat (_ * _)] at scaled
    exact (Apriori.Internal.newRecent_stake_le shared tail genesis twoSlots caps early).trans
      scaled
  · -- Each epoch activates at most the count churn of the registry.
    rw [min_eq_right registry]
    have size := registry_le_window tail high endEpoch
      (by omega)
    have count : cohortCap config y.state.validators.data.size ≤
        cohortCap config (registryWindow x high) :=
      max_le_max_left _ (Nat.div_le_div_right size)
    have bound := Nat.mul_le_mul_right preset.MAX_EFFECTIVE_BALANCE.toNat
      (Nat.mul_le_mul horizon count)
    exact ((joining_before_electra_split shared tail genesis twoSlots caps early).1.trans
      bound).trans (Nat.le_add_left _ _)

/-- Before Electra, the reference gain fits the activation window, the credits and the headroom. -/
private theorem intervalGain_pre_electra_of_split {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a later run goes from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- An epoch holds at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The run ends before Electra.
    (early : y.fork < .pectra)
    -- An epoch bound `high`.
    (high : Nat)
    -- The current epoch of `y` is at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- A list of balance events.
    (events : List (BalanceEvent preset))
    -- The gain of the keys active at `x` and recent at `y` fits the credits and the headroom.
    (gainBound : gaining x y ≤ (events.map (residualCredit (config := config) high)).sum +
      depositHeadroom (config := config) x high events) :
    -- The first term is the activation window.
    referenceGain x y ≤ activationWindow (config := config) x high events +
      -- The second term is the residual credits of the events.
      (events.map (residualCredit (config := config) high)).sum +
      -- The third term is the deposit headroom.
      depositHeadroom (config := config) x high events := by
  -- The scheduled validators among the new recent keys are paid by the activation carry.
  have before : x.fork < .pectra :=
    Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early
  have joined := intervalGain_joining_split tail _ _
    (newRecent_stake_le_countChurn shared tail genesis twoSlots caps early high endEpoch)
    (joining_before_electra_split shared tail genesis twoSlots caps early).2
    (.inl (Nat.lt_trans early (by decide)))
  have carry := intervalGain_boundary_scheduled_carry shared genesis caps aligned before
  refine (intervalGain_reference_partition tail (.inl (Nat.lt_trans early (by decide)))).trans ?_
  unfold activationWindow
  simp only [before, ↓reduceIte]
  split <;> omega

/-- The reference gain over an interval fits the activation window and the charges of the run. -/
private theorem gains_and_activations_over_interval {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a later run goes from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch holds at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- Whether the windows use the Gloas churns.
    (gloas : Bool)
    -- The flag is set when `y` is at Gloas or later.
    (flag : gloas = false → y.fork < .glamsterdam) (beforePq : y.fork < .pq)
    -- An epoch bound `high`.
    (high : Nat)
    -- The current epoch of `y` is at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The `events` are the balance events of the later run's steps that start by epoch `high + 1`.
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events) :
    -- The reference gain from `x` to `y` is at most a sum of five terms.
    referenceGain x y ≤
      -- The first term is the activation window.
      activationWindowWith (config := config) gloas x high events +
        -- Next is the active excess balance at `x` if the Electra fork epoch is at most `high + 1`.
        (if high + 1 < config.ELECTRA_FORK_EPOCH.toNat then 0 else initialExcess x) +
        -- Then come the residual credits of the events and the consolidation charge.
        (events.map (residualCredit (config := config) high)).sum + consolidationCharge x events +
        -- The last term is the deposit headroom.
        depositHeadroom (config := config) x high events := by
  -- Funding churn bounds Electra deposits that can contribute to recent voting stake.
  --
  -- Withdrawn-key exceptions do not reactivate an exited validator and contribute no such stake.
  by_cases crossing : config.ELECTRA_FORK_EPOCH.toNat ≤ high + 1
  · have notBefore : ¬ high + 1 < config.ELECTRA_FORK_EPOCH.toNat := by omega
    simp only [depositHeadroom, notBefore, ↓reduceIte, Nat.add_zero]
    exact intervalGain_crossing_of_interfaces shared tail genesis delay twoSlots caps gloas flag
      beforePq high endEpoch events replayed crossing
  · have before : y.fork < .pectra := by
      apply Nat.lt_of_not_le
      intro electra
      have scheduled := reachable_electra_epoch (shared.append tail) genesis electra
      omega
    have preFork : high + 1 < config.ELECTRA_FORK_EPOCH.toNat := Nat.lt_of_not_le crossing
    -- Before the fork epoch, the window charges no deposit churn, so the flag changes nothing.
    have same : activationWindowWith (config := config) gloas x high events =
        activationWindow (config := config) x high events := by
      simp only [activationWindowWith, activationWindow, crossing, ↓reduceIte]
    simp only [preFork, ↓reduceIte, Nat.add_zero, same]
    -- The consolidation charge is only slack before Electra.
    have bound := intervalGain_pre_electra_of_split shared tail genesis twoSlots caps aligned
      before high endEpoch events (intervalGain_active_residual shared tail genesis caps before
        high endEpoch preFork events replayed)
    omega

/-- A conservative source envelope, separate from the exact observed-state drift.

The boundary term is the largest boundary stake along the run, not part of the exit envelope.

The queue, registry and rounding terms are coarse upper bounds.

Consolidations are charged as transfers, at most the pool of their sources.

A window that ends before the fork charges the initial excess in the deposit headroom. -/
def sourceDrift (x : ForkedBeaconState preset) (high boundary : Nat)
    (events : List (BalanceEvent preset)) : Nat :=
  2 * (exitWindow (config := config) x high events + lossCorrection x events) +
    activationWindow (config := config) x high events +
    (if high + 1 < config.ELECTRA_FORK_EPOCH.toNat then 0 else initialExcess x) +
    (events.map (residualCredit (config := config) high)).sum + consolidationCharge x events +
    depositHeadroom (config := config) x high events + 2 * boundary

/-- The source envelope, whose churns hold from Gloas on when the flag is set.

Without the flag it is the source envelope of Electra. -/
def sourceDriftWith (gloas : Bool) (x : ForkedBeaconState preset) (high boundary : Nat)
    (events : List (BalanceEvent preset)) : Nat :=
  2 * (exitWindowWith (config := config) gloas x high events + lossCorrection x events) +
    activationWindowWith (config := config) gloas x high events +
    (if high + 1 < config.ELECTRA_FORK_EPOCH.toNat then 0 else initialExcess x) +
    (events.map (residualCredit (config := config) high)).sum + consolidationCharge x events +
    depositHeadroom (config := config) x high events + 2 * boundary

/-- Without Gloas, the source envelope is that of Electra. -/
theorem sourceDriftWith_false (x : ForkedBeaconState preset) (high boundary : Nat)
    (events : List (BalanceEvent preset)) :
    sourceDriftWith (config := config) false x high boundary events =
      sourceDrift (config := config) x high boundary events :=
  rfl

/-- Extending a replay prefix and its boundary budget cannot shrink the source envelope. -/
private theorem sourceDrift_le_of_prefix (gloas : Bool) (x : ForkedBeaconState preset)
    (high : Nat) {before after : List (BalanceEvent preset)} (initial : before <+: after)
    {first last : Nat} (boundary : first ≤ last) :
    sourceDriftWith (config := config) gloas x high first before ≤
      sourceDriftWith (config := config) gloas x high last after := by
  have sums (f : BalanceEvent preset → Nat) : (before.map f).sum ≤ (after.map f).sum := by
    obtain ⟨rest, rfl⟩ := initial
    simp only [List.map_append, List.sum_append]
    omega
  have loss : lossCorrection x before ≤ lossCorrection x after := by
    apply List.sum_le_sum
    intro i _
    cases found : x.state.validators.data[i.toNat]? with
    | none => simp
    | some v =>
      cases slashed : v.slashed with
      | true => simp [slashed]
      | false =>
        simp only [slashed, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨rest, rfl⟩ := initial
        exact keyLoss_le_append x i.toNat before rest
  have active : activeStakeWindowWith (config := config) gloas x high before ≤
      activeStakeWindowWith (config := config) gloas x high after := by
    obtain ⟨rest, rfl⟩ := initial
    exact activeStakeWindowWith_le_append gloas x high before rest
  have rates : consolidationRateWith (preset := preset) (config := config) gloas
      (activeStakeWindowWith (config := config) gloas x high before) ≤
      consolidationRateWith (preset := preset) (config := config) gloas
        (activeStakeWindowWith (config := config) gloas x high after) :=
    consolidationRateWith_mono gloas active
  have churn : exitChurnRateWith (config := config) gloas x high before ≤
      exitChurnRateWith (config := config) gloas x high after :=
    Apriori.exitChurnFor_mono gloas (max_le_max_left _ active)
  have deposits : activationRateWith (config := config) gloas x high before ≤
      activationRateWith (config := config) gloas x high after :=
    Apriori.activationChurnFor_mono gloas (max_le_max_left _ active)
  have exitRates : exitRateWith (config := config) gloas x high before ≤
      exitRateWith (config := config) gloas x high after := by
    unfold exitRateWith
    split
    · exact churn
    · exact Apriori.exitCapFor_mono gloas (max_le_max_left _ active)
  have exits : exitWindowWith (config := config) gloas x high before ≤
      exitWindowWith (config := config) gloas x high after := by
    have scaled := Nat.mul_le_mul_left (consolidationHorizon (config := config) x high) rates
    have exitScaled := Nat.mul_le_mul_left (exitHorizon (config := config) x high) exitRates
    unfold exitWindowWith
    omega
  have activations : activationWindowWith (config := config) gloas x high before ≤
      activationWindowWith (config := config) gloas x high after := by
    have scaled := Nat.mul_le_mul_left (driftHorizon x high) deposits
    unfold activationWindowWith depositChurnWindowWith
    split <;> omega
  have credits := sums (residualCredit (config := config) high)
  have headroom : depositHeadroom (config := config) x high before ≤
      depositHeadroom (config := config) x high after := by
    unfold depositHeadroom
    split
    · apply List.sum_le_sum
      intro i _
      exact min_le_min (Nat.add_le_add_left (sums _) _) (Nat.le_refl _)
    · exact Nat.le_refl _
  have transfers : consolidationCharge x before ≤ consolidationCharge x after := by
    obtain ⟨rest, rfl⟩ := initial
    exact consolidationCharge_le_append x before rest
  unfold sourceDriftWith
  omega

/-- The balance replay of a run succeeds, and the observed drift is at most the source envelope. -/
theorem derivedDrift_le_sourcesWith {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a later run goes from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The preset meets the parameters.
    (parameters : Parameters preset)
    -- An epoch holds at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The preset orders its caps.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- Whether the envelope uses the Gloas churns.
    (gloas : Bool)
    -- The flag must be set from Gloas on: without it, the run ends before Gloas.
    (flag : gloas = false → y.fork < .glamsterdam)
    -- The run ends before PQ.
    (beforePq : y.fork < .pq)
    -- If the run crosses from before Electra into Gloas, the churn constants are assumed ordered.
    (order : x.fork < .pectra → .glamsterdam ≤ y.fork → GloasChurnOrder config)
    -- The reference state is at most one epoch past the horizon `high`.
    (high : Nat) (startEpoch : (getCurrentEpoch x.state).toNat ≤ high + 1) :
    -- The balance replay of the later run gives some events `events`.
    ∃ events, tail.balanceEvents high = .ok events ∧
      -- The observed drift of the run is at most the source envelope with its boundary window.
      derivedDrift high tail ≤
        sourceDriftWith (config := config) gloas x high (boundaryWindow high tail) events := by
  obtain ⟨events, replayed, -⟩ := shared.balanceEvents_bounded_any_fork tail genesis high
  refine ⟨events, replayed, ?_⟩
  have atState {y : ForkedBeaconState preset} (run : Run config checks x y)
      (flag : gloas = false → y.fork < .glamsterdam) (beforePq : y.fork < .pq)
      (order : x.fork < .pectra → .glamsterdam ≤ y.fork → GloasChurnOrder config)
      (within : (getCurrentEpoch y.state).toNat ≤ high + 1)
      (events : List (BalanceEvent preset)) (replayed : run.balanceEvents high = .ok events) :
      stateDrift x y ≤
        sourceDriftWith (config := config) gloas x high (boundaryStake y) events := by
    have losses := nonaccountable_losses_over_interval shared run genesis parameters caps
      aligned gloas flag beforePq order high within events replayed
    have gains := gains_and_activations_over_interval shared run genesis delay twoSlots caps
      aligned gloas flag beforePq high within events replayed
    unfold stateDrift sourceDriftWith
    omega
  -- Every prefix has a replay.
  have total {u : ForkedBeaconState preset} (pre : Run config checks x u) :
      ∃ found, pre.balanceEvents high = .ok found := by
    obtain ⟨found, ok, -⟩ := shared.balanceEvents_bounded_any_fork pre genesis high
    exact ⟨found, ok⟩
  have read {u : ForkedBeaconState preset} (pre : Run config checks x u)
      {found : List (BalanceEvent preset)} (ok : pre.balanceEvents high = .ok found) :
      ((pre.balanceEvents high).toOption.getD []) = found := by
    simp [ok, Except.toOption]
  have bounded := derivedDrift_le_of_prefixes high startEpoch
    (fun pre => sourceDriftWith (config := config) gloas x high (boundaryWindow high pre)
      ((pre.balanceEvents high).toOption.getD []))
    (fun pre step post => by
      obtain ⟨after, afterOk⟩ := total (pre.snoc step)
      obtain ⟨prior, priorOk, initial⟩ := pre.balanceEvents_prefix
        (Run.nil.snoc step) high after afterOk
      simp only [read pre priorOk, read (pre.snoc step) afterOk]
      exact sourceDrift_le_of_prefix (config := config) gloas x high initial
        (by simp only [boundaryWindow]; split <;> omega))
    (fun {u} pre post within => by
      obtain ⟨found, ok⟩ := total pre
      simp only [read pre ok]
      -- The fork of a prefix end is at most that of `y`.
      have forks := fork_le_of_chainSteps post.chainSteps
      have current := atState pre (fun off => Nat.lt_of_le_of_lt forks (flag off))
        (Nat.lt_of_le_of_lt forks beforePq)
        (fun before late => order before (Nat.le_trans late forks)) within found ok
      -- The window at an in-horizon endpoint includes its own boundary stake.
      have window : boundaryStake u ≤ boundaryWindow high pre := by
        cases pre with
        | nil => exact Nat.le_refl _
        | snoc => simp only [boundaryWindow, within, ↓reduceIte]; exact Nat.le_max_right _ _
      exact current.trans
        (sourceDrift_le_of_prefix (config := config) gloas x high (List.prefix_refl found)
          window))
    tail
  simpa only [read tail replayed] using bounded

/-- The balance replay of a run succeeds, and the observed drift is at most the source envelope. -/
theorem derivedDrift_le_sources {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from `g`, and a later run goes from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The preset meets the parameters.
    (parameters : Parameters preset)
    -- An epoch holds at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The preset orders its caps.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The run ends before Gloas.
    (early : y.fork < .glamsterdam) (high : Nat)
    -- The reference state is at most one epoch past the horizon `high`.
    (startEpoch : (getCurrentEpoch x.state).toNat ≤ high + 1) :
    -- The balance replay of the later run gives some events `events`.
    ∃ events, tail.balanceEvents high = .ok events ∧
      -- The observed drift of the run is at most the source envelope with its boundary window.
      derivedDrift high tail ≤
        sourceDrift (config := config) x high (boundaryWindow high tail) events :=
  derivedDrift_le_sourcesWith shared tail genesis delay parameters twoSlots caps aligned false
    (fun _ => early) (Nat.lt_trans early (by decide))
    (fun _ late => absurd late (Nat.not_le_of_lt early)) high startEpoch

end

end EthLib.Consensus.DirectSafety
