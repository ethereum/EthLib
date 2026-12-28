module

public import EthLib.Consensus.Proofs.Transition.FfgSlackActive
public import EthLib.Consensus.Proofs.Transition.FfgJustification
public import EthLib.Consensus.Proofs.Transition.DepartureQueue.Window
public import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.Committees

/-!
# Proofs: the departures of a run bound the churn and the slack of Casper FFG links

A run from Electra bounds both by the exits and the consolidations that it queues.

The slack bound holds at every later fork, given an exit churn cap and 64-bit registry positions.

The churn bound holds before Gloas.

The churn term of a link is the stake of the validators of its epoch outside the current active set.

The slack of a checkpoint is the stake of the set `E(V t, U t)` of Gasper §8.6, Definition 8.1.

The paper is [arXiv 2003.03052v3](https://arxiv.org/abs/2003.03052v3).
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A run from Electra bounds the slack of a recent checkpoint at its end, Gloas included. -/
theorem stake_sdiff_activeSetAt_le_of_rates {x forked last : ForkedBeaconState preset}
    -- Steps of the chain take the end of the run to `last`, where the sets are read.
    (toLast : Relation.ReflTransGen (ChainStep config checks) forked last)
    -- The run goes from `x` to `forked`.
    (tail : Run config checks x forked)
    -- The run starts at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- An epoch has at least two slots, so the epoch after the current one is not the far future.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The seed lookahead is at least one epoch, so both epochs keep their activity.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) (exitCap cap big : Nat)
    -- Assume the end of the run has 64-bit registry positions.
    (indexable : forked.state.RegistryIndexable)
    -- Assume the exit churn at the start of each step is at most `exitCap`.
    (exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap)
    -- The consolidation churn where each site of the run reads it is at most `cap`.
    (rates : ∀ site ∈ tail.consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap)
    -- Assume each charge of the run is at most `big`.
    (bounded : ∀ charge ∈ tail.departureCharges, charge.amount ≤ big)
    {epoch : Epoch}
    -- The checkpoint is of the current or the previous epoch at the end of the run.
    (recent : epoch = getCurrentEpoch forked.state ∨ epoch = getPreviousEpoch forked.state) :
    -- The slack is weighed by the effective balances at the end of the run.
    Models.stake (fun i => balanceAt forked.state i.toNat)
        -- It counts those active in the epoch and not in the next one, read in `last`.
        (activeSetAt last.state epoch.toNat \ activeSetAt last.state (epoch.toNat + 1)) ≤
      -- It is at most the stake of those that the end of the run sees leave after the epoch.
      Models.stake (fun i => balanceAt forked.state i.toNat)
        (((getActiveValidatorIndices forked.state epoch).toFinset \
          (getActiveValidatorIndices forked.state (epoch + 1)).toFinset).filter
            fun i => ∃ old, x.state.validators.data[i.toNat]? = some old ∧
              -- Those counted exit at the next epoch at `x`, as all do when `x` is the end.
              old.exitEpoch.toNat = (epoch + 1).toNat) +
      -- The run adds its allowance for departures at the next epoch.
      tail.departureAllowance electra exitCap cap big (epoch + 1).toNat := by
  -- The epoch is at most the current one, which is at least two epochs before the far future.
  have below := getCurrentEpoch_succ_lt_farFuture twoSlots forked.state
  have previous := getPreviousEpoch_toNat forked.state
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have epochLe : epoch.toNat ≤ (getCurrentEpoch forked.state).toNat := by
    rcases recent with rfl | rfl <;> omega
  have next : (epoch + 1).toNat = epoch.toNat + 1 := by
    rw [Uint64.toNat_add_of_lt (by simp; omega)]
    rfl
  -- The chain from the end of the run keeps the activity of both epochs.
  have same (e : Epoch) (near : e.toNat ≤ (getCurrentEpoch forked.state).toNat + 1) :
      activeSetAt last.state e.toNat = activeSetAt forked.state e.toNat :=
    (activeSetAt_eq_of_chainSteps .refl toLast (le_activityFixedEpoch maxLookahead near)).symm
  rw [← next, same epoch (by omega), same (epoch + 1) (by omega), activeSetAt_toNat,
    activeSetAt_toNat]
  exact DirectSafety.stake_sdiff_getActiveValidatorIndices_le_of_rates tail electra exitCap cap big
    indexable exitRates rates bounded next (fun far => by rw [far] at next; omega)

/-- Before Gloas, a run from Electra bounds the slack of a recent checkpoint at its end. -/
theorem stake_sdiff_activeSetAt_le_of_run {x forked last : ForkedBeaconState preset}
    -- Steps of the chain take the end of the run to `last`, where the sets are read.
    (toLast : Relation.ReflTransGen (ChainStep config checks) forked last)
    -- The run goes from `x` to `forked`.
    (tail : Run config checks x forked)
    -- The run starts at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- The run ends before Gloas.
    (early : forked.fork < .glamsterdam)
    -- An epoch has at least two slots, so the epoch after the current one is not the far future.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The seed lookahead is at least one epoch, so both epochs keep their activity.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) (cap big : Nat)
    -- The consolidation churn where each site of the run reads it is at most `cap`.
    (rates : ∀ site ∈ tail.consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap)
    -- Assume each charge of the run is at most `big`.
    (bounded : ∀ charge ∈ tail.departureCharges, charge.amount ≤ big)
    {epoch : Epoch}
    -- The checkpoint is of the current or the previous epoch at the end of the run.
    (recent : epoch = getCurrentEpoch forked.state ∨ epoch = getPreviousEpoch forked.state) :
    -- The slack is weighed by the effective balances at the end of the run.
    Models.stake (fun i => balanceAt forked.state i.toNat)
        -- It counts those active in the epoch and not in the next one, read in `last`.
        (activeSetAt last.state epoch.toNat \ activeSetAt last.state (epoch.toNat + 1)) ≤
      -- It is at most the stake of those that the end of the run sees leave after the epoch.
      Models.stake (fun i => balanceAt forked.state i.toNat)
        (((getActiveValidatorIndices forked.state epoch).toFinset \
          (getActiveValidatorIndices forked.state (epoch + 1)).toFinset).filter
            fun i => ∃ old, x.state.validators.data[i.toNat]? = some old ∧
              -- Those counted exit at the next epoch at `x`, as all do when `x` is the end.
              old.exitEpoch.toNat = (epoch + 1).toNat) +
      -- The run adds an allowance that uses `MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT`.
      tail.departureAllowance electra config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat cap
        -- The allowance is that of departures at the next epoch.
        big (epoch + 1).toNat :=
  stake_sdiff_activeSetAt_le_of_rates toLast tail electra twoSlots maxLookahead
    config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat cap big
    (BeaconState.RegistryWithinLimit.indexable (forked.state.validators.size_le early))
    (tail.exitChurn_le_of_lt_glamsterdam early) rates bounded recent

/-- A run from Electra bounds the slack at each of its states, Gloas included. -/
theorem stake_sdiff_activeSetAt_le_of_rates_mem_states {x w forked last : ForkedBeaconState preset}
    -- The whole run starts at `x` and reaches `w`.
    (whole : Run config checks x w)
    -- The state of the weight is one of the states of that run.
    (member : forked ∈ whole.states)
    -- Steps of the chain take the state of the weight to `last`, where the sets are read.
    (toLast : Relation.ReflTransGen (ChainStep config checks) forked last)
    -- The run starts at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- An epoch has at least two slots, so the epoch after the current one is not the far future.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The seed lookahead is at least one epoch, so both epochs keep their activity.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) (exitCap cap big : Nat)
    -- Assume the state of the weight has 64-bit registry positions.
    (indexable : forked.state.RegistryIndexable)
    -- Assume the exit churn at the start of each step of the whole run is at most `exitCap`.
    (exitRates : ∀ {u v : ForkedBeaconState preset} (step : Step config checks u v),
      whole.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap)
    -- The consolidation churn where each site of the whole run reads it is at most `cap`.
    (rates : ∀ site ∈ whole.consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap)
    -- Assume each charge of the whole run is at most `big`.
    (bounded : ∀ charge ∈ whole.departureCharges, charge.amount ≤ big)
    {epoch : Epoch}
    -- The checkpoint is of the current or the previous epoch at the state of the weight.
    (recent : epoch = getCurrentEpoch forked.state ∨ epoch = getPreviousEpoch forked.state) :
    -- Some prefix of the run ends at the state of the weight and bounds its slack.
    ∃ tail : Run config checks x forked,
      -- The slack is weighed by the effective balances at the state of the weight.
      Models.stake (fun i => balanceAt forked.state i.toNat)
          -- It counts those active in the epoch and not in the next one, read in `last`.
          (activeSetAt last.state epoch.toNat \ activeSetAt last.state (epoch.toNat + 1)) ≤
        -- It is at most the stake of those that the state sees leave after the epoch.
        Models.stake (fun i => balanceAt forked.state i.toNat)
          (((getActiveValidatorIndices forked.state epoch).toFinset \
            (getActiveValidatorIndices forked.state (epoch + 1)).toFinset).filter
              fun i => ∃ old, x.state.validators.data[i.toNat]? = some old ∧
                -- Those counted exit at the next epoch at `x`, as all do when `x` is the state.
                old.exitEpoch.toNat = (epoch + 1).toNat) +
        -- The prefix adds its allowance for departures at the next epoch.
        tail.departureAllowance electra exitCap cap big (epoch + 1).toNat := by
  obtain ⟨pre, post, split⟩ := whole.exists_append_of_mem_states member
  refine ⟨pre, stake_sdiff_activeSetAt_le_of_rates toLast pre electra twoSlots maxLookahead
    exitCap cap big indexable ?_ ?_ ?_ recent⟩
  · intro u v step contains
    exact exitRates step (split ▸ (Run.contains_append pre post step).mpr (.inl contains))
  · intro site inPre
    refine rates site ?_
    rw [split, Run.consolidationSites_append, List.mem_append]
    exact .inl inPre
  · intro charge inPre
    refine bounded charge ?_
    rw [split, Run.departureCharges_append, List.mem_append]
    exact .inl inPre

/-- Before Gloas, a run from Electra bounds the slack at each of its states. -/
theorem stake_sdiff_activeSetAt_le_of_mem_states {x w forked last : ForkedBeaconState preset}
    -- The whole run starts at `x` and reaches `w`.
    (whole : Run config checks x w)
    -- The state of the weight is one of the states of that run.
    (member : forked ∈ whole.states)
    -- Steps of the chain take the state of the weight to `last`, where the sets are read.
    (toLast : Relation.ReflTransGen (ChainStep config checks) forked last)
    -- The run starts at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- The state of the weight is before Gloas.
    (early : forked.fork < .glamsterdam)
    -- An epoch has at least two slots, so the epoch after the current one is not the far future.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The seed lookahead is at least one epoch, so both epochs keep their activity.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) (cap big : Nat)
    -- The consolidation churn where each site of the whole run reads it is at most `cap`.
    (rates : ∀ site ∈ whole.consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap)
    -- Assume each charge of the whole run is at most `big`.
    (bounded : ∀ charge ∈ whole.departureCharges, charge.amount ≤ big)
    {epoch : Epoch}
    -- The checkpoint is of the current or the previous epoch at the state of the weight.
    (recent : epoch = getCurrentEpoch forked.state ∨ epoch = getPreviousEpoch forked.state) :
    -- Some prefix of the run ends at the state of the weight and bounds its slack.
    ∃ tail : Run config checks x forked,
      -- The slack is weighed by the effective balances at the state of the weight.
      Models.stake (fun i => balanceAt forked.state i.toNat)
          -- It counts those active in the epoch and not in the next one, read in `last`.
          (activeSetAt last.state epoch.toNat \ activeSetAt last.state (epoch.toNat + 1)) ≤
        -- It is at most the stake of those that the state sees leave after the epoch.
        Models.stake (fun i => balanceAt forked.state i.toNat)
          (((getActiveValidatorIndices forked.state epoch).toFinset \
            (getActiveValidatorIndices forked.state (epoch + 1)).toFinset).filter
              fun i => ∃ old, x.state.validators.data[i.toNat]? = some old ∧
                -- Those counted exit at the next epoch at `x`, as all do when `x` is the state.
                old.exitEpoch.toNat = (epoch + 1).toNat) +
        -- The prefix adds an allowance that uses `MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT`.
        tail.departureAllowance electra config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat cap
          -- The allowance is that of departures at the next epoch.
          big (epoch + 1).toNat := by
  obtain ⟨pre, post, split⟩ := whole.exists_append_of_mem_states member
  refine ⟨pre, stake_sdiff_activeSetAt_le_of_run toLast pre electra early twoSlots maxLookahead
    cap big ?_ ?_ recent⟩
  · intro site inPre
    refine rates site ?_
    rw [split, Run.consolidationSites_append, List.mem_append]
    exact .inl inPre
  · intro charge inPre
    refine bounded charge ?_
    rw [split, Run.departureCharges_append, List.mem_append]
    exact .inl inPre

/-- Departures bound the slack of a checkpoint along a chain under each weight, Gloas included. -/
theorem slack_le_of_mem_justifyingBalances_of_rates {β : Type*} {block : Root → β}
    {first last : ForkedBeaconState preset} {c : Models.Ffg.Checkpoint β}
    {weights : ValidatorIndex → ℕ}
    -- The weights are those of a state of the chain whose epoch step may justify `c`.
    (member : weights ∈ justifyingBalances config checks block first last c)
    -- An epoch has at least two slots, so the epoch after the current one is not the far future.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The seed lookahead is at least one epoch, so both epochs keep their activity.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) :
    -- Steps of the chain take `first` to a state `forked`.
    ∃ forked, Relation.ReflTransGen (ChainStep config checks) first forked ∧
      -- The weights are the effective balances of `forked`.
      weights = (fun i => balanceAt forked.state i.toNat) ∧
      -- There is an epoch `epoch` such that the facts below hold.
      ∃ epoch : Epoch,
        -- That epoch is the current or the previous epoch of `forked`.
        (epoch = getCurrentEpoch forked.state ∨ epoch = getPreviousEpoch forked.state) ∧
        -- The checkpoint is of that epoch.
        c.epoch = epoch.toNat ∧
        -- The run ends at the state that membership picks; the caller cannot choose it.
        ∀ {x : ForkedBeaconState preset} (tail : Run config checks x forked)
          -- Assume the run starts at Electra or later.
          (electra : .pectra ≤ x.fork) (exitCap cap big : Nat)
          -- Assume the state of the weight has 64-bit registry positions.
          (_indexable : forked.state.RegistryIndexable)
          -- Assume the exit churn at the start of each step is at most `exitCap`.
          (_exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
            tail.Contains step → ∀ rate : Gwei,
              exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap)
          -- Assume the consolidation churn at each site of the run is at most `cap`.
          (_rates : ∀ site ∈ tail.consolidationSites,
            ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
              getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap)
          -- Assume each charge of the run is at most `big`.
          (_bounded : ∀ charge ∈ tail.departureCharges, charge.amount ≤ big),
          -- The slack under the weights counts those active in the epoch and not the next one.
          Models.stake weights
              -- The two active sets are read in `last`.
              (activeSetAt last.state c.epoch \ activeSetAt last.state (c.epoch + 1)) ≤
            -- It is at most the stake of those that `forked` sees leave after the epoch.
            Models.stake weights
              (((getActiveValidatorIndices forked.state epoch).toFinset \
                (getActiveValidatorIndices forked.state (epoch + 1)).toFinset).filter
                  fun i => ∃ old, x.state.validators.data[i.toNat]? = some old ∧
                    -- Those counted exit at the next epoch at `x`, as all do when `x` is `forked`.
                    old.exitEpoch.toNat = (epoch + 1).toNat) +
            -- The run adds its allowance for departures at the next epoch.
            tail.departureAllowance electra exitCap cap big (epoch + 1).toNat := by
  obtain ⟨forked, after, toForked, step, -, toLast, -, rfl, epoch, recent, epochEq⟩ :=
    exists_state_of_mem_justifyingBalances member
  refine ⟨forked, toForked, rfl, epoch, recent, epochEq, ?_⟩
  intro x tail electra exitCap cap big indexable exitRates rates bounded
  rw [epochEq]
  exact stake_sdiff_activeSetAt_le_of_rates (.head step toLast) tail electra twoSlots
    maxLookahead exitCap cap big indexable exitRates rates bounded recent

/-- Before Gloas, departures bound the slack of a checkpoint along a chain under each weight. -/
theorem slack_le_of_mem_justifyingBalances {β : Type*} {block : Root → β}
    {first last : ForkedBeaconState preset} {c : Models.Ffg.Checkpoint β}
    {weights : ValidatorIndex → ℕ}
    -- The weights are those of a state of the chain whose epoch step may justify `c`.
    (member : weights ∈ justifyingBalances config checks block first last c)
    -- An epoch has at least two slots, so the epoch after the current one is not the far future.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The seed lookahead is at least one epoch, so both epochs keep their activity.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) :
    -- Steps of the chain take `first` to a state `forked`.
    ∃ forked, Relation.ReflTransGen (ChainStep config checks) first forked ∧
      -- The weights are the effective balances of `forked`.
      weights = (fun i => balanceAt forked.state i.toNat) ∧
      -- There is an epoch `epoch` such that the facts below hold.
      ∃ epoch : Epoch,
        -- That epoch is the current or the previous epoch of `forked`.
        (epoch = getCurrentEpoch forked.state ∨ epoch = getPreviousEpoch forked.state) ∧
        -- The checkpoint is of that epoch.
        c.epoch = epoch.toNat ∧
        -- The run ends at the state that membership picks; the caller cannot choose it.
        ∀ {x : ForkedBeaconState preset} (tail : Run config checks x forked)
          -- Assume the run starts at Electra or later.
          (electra : .pectra ≤ x.fork)
          -- Assume the run ends before Gloas.
          (_early : forked.fork < .glamsterdam) (cap big : Nat)
          -- Assume the consolidation churn at each site of the run is at most `cap`.
          (_rates : ∀ site ∈ tail.consolidationSites,
            ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
              getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap)
          -- Assume each charge of the run is at most `big`.
          (_bounded : ∀ charge ∈ tail.departureCharges, charge.amount ≤ big),
          -- The slack under the weights counts those active in the epoch and not the next one.
          Models.stake weights
              -- The two active sets are read in `last`.
              (activeSetAt last.state c.epoch \ activeSetAt last.state (c.epoch + 1)) ≤
            -- It is at most the stake of those that `forked` sees leave after the epoch.
            Models.stake weights
              (((getActiveValidatorIndices forked.state epoch).toFinset \
                (getActiveValidatorIndices forked.state (epoch + 1)).toFinset).filter
                  fun i => ∃ old, x.state.validators.data[i.toNat]? = some old ∧
                    -- Those counted exit at the next epoch at `x`, as all do when `x` is `forked`.
                    old.exitEpoch.toNat = (epoch + 1).toNat) +
            -- The run adds an allowance that uses `MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT`.
            tail.departureAllowance electra config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat
              -- The allowance is that of departures at the next epoch.
              cap big (epoch + 1).toNat := by
  obtain ⟨forked, reach, rfl, epoch, recent, epochEq, bound⟩ :=
    slack_le_of_mem_justifyingBalances_of_rates member twoSlots maxLookahead
  refine ⟨forked, reach, rfl, epoch, recent, epochEq, ?_⟩
  intro x tail electra early cap big rates bounded
  exact bound tail electra config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat cap big
    (BeaconState.RegistryWithinLimit.indexable (forked.state.validators.size_le early))
    (tail.exitChurn_le_of_lt_glamsterdam early) rates bounded

/-- Caching the roots of a slot keeps the stake of the validators active in one epoch, not another.
-/
theorem stake_sdiff_getActiveValidatorIndices_processSlot {fork : Fork}
    {state cached : BeaconState preset fork}
    -- Caching the roots of the slot takes `state` to `cached`.
    (cachedOk : processSlot state = .ok cached)
    -- The epoch of the validators counted, and the epoch of the validators left out.
    (first second : Epoch) :
    -- Take the stake in `cached` of the validators active at `first` but not at `second`.
    Models.stake (fun i => balanceAt cached i.toNat)
        ((getActiveValidatorIndices cached first).toFinset \
          (getActiveValidatorIndices cached second).toFinset) =
      -- That stake equals the stake of the same validators in `state`.
      Models.stake (fun i => balanceAt state i.toNat)
        ((getActiveValidatorIndices state first).toFinset \
          (getActiveValidatorIndices state second).toFinset) := by
  -- The cache writes roots, the latest header and payload bits, not the registry or the balances.
  obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
  rfl

/-- Before Gloas, a run from Electra bounds the churn term of a recent epoch after its last slot. -/
theorem stake_sdiff_processSlot_le_of_run {x y : ForkedBeaconState preset}
    -- The run goes from `x` to `y`.
    (tail : Run config checks x y)
    -- The run starts at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- The run ends before Gloas.
    (early : y.fork < .glamsterdam)
    -- An epoch has at least two slots, so the current epoch is not the far future.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (cap big : Nat)
    -- The consolidation churn where each site of the run reads it is at most `cap`.
    (rates : ∀ site ∈ tail.consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap)
    -- Assume each charge of the run is at most `big`.
    (bounded : ∀ charge ∈ tail.departureCharges, charge.amount ≤ big)
    -- Caching the roots of the last slot of the run takes `y` to `cached`.
    {cached : BeaconState preset y.fork} (cachedOk : processSlot y.state = .ok cached)
    -- The epoch is the current or the previous one.
    {epoch : Epoch} (recent : epoch = getCurrentEpoch cached ∨ epoch = getPreviousEpoch cached) :
    -- The churn term weighs the effective balances of `cached`.
    Models.stake (fun i => balanceAt cached i.toNat)
        -- It counts those active in the epoch and not in the current epoch of `cached`.
        ((getActiveValidatorIndices cached epoch).toFinset \
          (getActiveValidatorIndices cached (getCurrentEpoch cached)).toFinset) ≤
      -- It is at most the stake of those that `y` sees leave after its previous epoch.
      Models.stake (fun i => balanceAt y.state i.toNat)
          (((getActiveValidatorIndices y.state (getPreviousEpoch y.state)).toFinset \
            (getActiveValidatorIndices y.state (getCurrentEpoch y.state)).toFinset).filter
              fun i => ∃ old, x.state.validators.data[i.toNat]? = some old ∧
                -- At `x`, the exit epoch of each one counted is the current epoch of `y`.
                old.exitEpoch.toNat = (getCurrentEpoch y.state).toNat) +
        -- The run adds an allowance that uses `MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT`.
        tail.departureAllowance electra config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat cap
          -- The allowance is that of departures at the current epoch of `y`.
          big (getCurrentEpoch y.state).toNat := by
  rcases recent with rfl | rfl
  · -- For the current epoch the term is the stake of the empty set.
    rw [Finset.sdiff_self, Models.stake_empty]
    exact Nat.zero_le _
  · -- For the previous epoch it is the stake that the run bounds at its end.
    obtain ⟨current, previous⟩ := (frame_processSlot cachedOk).epochs
    rw [stake_sdiff_getActiveValidatorIndices_processSlot cachedOk, previous, current]
    exact DirectSafety.churnTerm_le tail electra early twoSlots cap big rates bounded

/-- Before Gloas, a run from Electra bounds the churn term of a link read after its last slot. -/
theorem LinkWithChurn.le_of_run {x y : ForkedBeaconState preset}
    -- The run goes from `x` to `y`.
    (tail : Run config checks x y)
    -- The run starts at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- The run ends before Gloas.
    (early : y.fork < .glamsterdam)
    -- An epoch has at least two slots, so the current epoch is not the far future.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (cap big : Nat)
    -- The consolidation churn where each site of the run reads it is at most `cap`.
    (rates : ∀ site ∈ tail.consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap)
    -- Assume each charge of the run is at most `big`.
    (bounded : ∀ charge ∈ tail.departureCharges, charge.amount ≤ big)
    -- Caching the roots of the last slot of the run takes `y` to `cached`.
    {cached : BeaconState preset y.fork} (cachedOk : processSlot y.state = .ok cached)
    {β : Type*} {votes : Set (Models.Ffg.Vote ValidatorIndex β)} {epoch : Epoch}
    {source target : Models.Ffg.Checkpoint β}
    -- The link is of the current or the previous epoch.
    (recent : epoch = getCurrentEpoch cached ∨ epoch = getPreviousEpoch cached)
    -- In `cached`, the link from `source` to `target` meets the stake bound up to churn.
    (link : LinkWithChurn cached votes epoch source target) :
    -- Twice the stake in `cached` of those active in the epoch is at most the sum below.
    2 * Models.stake (fun i => balanceAt cached i.toNat)
        (getActiveValidatorIndices cached epoch).toFinset ≤
      -- The sum holds three times the stake in `cached` of the active voters for the link.
      3 * Models.stake (fun i => balanceAt cached i.toNat)
          (Models.Ffg.signers (getActiveValidatorIndices cached epoch).toFinset votes source
            target) +
        -- It adds twice a sum: the stake of those that `y` sees leave after its previous epoch.
        2 * (Models.stake (fun i => balanceAt y.state i.toNat)
            (((getActiveValidatorIndices y.state (getPreviousEpoch y.state)).toFinset \
              (getActiveValidatorIndices y.state (getCurrentEpoch y.state)).toFinset).filter
                fun i => ∃ old, x.state.validators.data[i.toNat]? = some old ∧
                  -- At `x`, the exit epoch of each one counted is the current epoch of `y`.
                  old.exitEpoch.toNat = (getCurrentEpoch y.state).toNat) +
          -- The run adds an allowance that uses `MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT`.
          tail.departureAllowance electra config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat cap
        -- The allowance is that of departures at the current epoch of `y`.
        big (getCurrentEpoch y.state).toNat) := by
  have churn := stake_sdiff_processSlot_le_of_run tail electra early twoSlots cap big rates
    bounded cachedOk recent
  unfold LinkWithChurn at link
  omega

end EthLib.Consensus
