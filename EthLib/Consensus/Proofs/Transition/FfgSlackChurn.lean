module

public import EthLib.Consensus.Proofs.Transition.FfgSlackActive
public import EthLib.Consensus.Proofs.Transition.DepartureQueue.Window
import EthLib.Consensus.Proofs.Transition.Committees

/-!
# Proofs: the departures of a run bound the slack of a checkpoint along a chain

`stake_sdiff_activeSetAt_le_of_run` bounds the slack of a checkpoint by the departure queues.

`slack_le_of_mem_justifyingBalances` applies it to each weight of a checkpoint along a chain.

Along a chain, a checkpoint has the active set of its epoch as its validator set.

Its second set is the active set of the next epoch, and its weights are effective balances.

Each weight comes from a state whose epoch step may justify the checkpoint.

The slack under that weight is the stake of the validators that leave at the next epoch.

Before Gloas, a run from Electra to that state bounds it by its exits and consolidations.

The slack is the stake of the set `E(V t, U t)` of Gasper §8.6, Definition 8.1.

The paper is [arXiv 2003.03052v3](https://arxiv.org/abs/2003.03052v3).
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- At every fork, a run from Electra bounds the slack of a recent checkpoint at its end.

The slack is the stake of the validators active in the epoch and not in the next one.

The sets are read at a state that a chain reaches from the end of the run.

Each charge of the run is at most `big`, and each exit churn it reads at most `exitCap`.

Each consolidation churn it reads is at most `cap`, and its end has 64-bit registry positions. -/
theorem stake_sdiff_activeSetAt_le_of_rates {x forked last : ForkedBeaconState preset}
    (toLast : Relation.ReflTransGen (ChainStep config checks) forked last)
    (tail : Run config checks x forked)
    (electra : .pectra ≤ x.fork)
    -- An epoch has at least two slots, so the epoch after the current one is not the far future.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The seed lookahead is at least one epoch, so both epochs keep their activity.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) (cap exitCap big : Nat)
    -- The end of the run has 64-bit registry positions.
    (indexable : forked.state.RegistryIndexable)
    -- The exit churn at the start of each step is at most `exitCap`.
    (exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap)
    (rates : ∀ site ∈ tail.consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap)
    (bounded : ∀ charge ∈ tail.departureCharges, charge.amount ≤ big)
    -- The checkpoint is of the current or the previous epoch at the end of the run.
    {epoch : Epoch}
    (recent : epoch = getCurrentEpoch forked.state ∨ epoch = getPreviousEpoch forked.state) :
    Models.stake (fun i => balanceAt forked.state i.toNat)
        (activeSetAt last.state epoch.toNat \ activeSetAt last.state (epoch.toNat + 1)) ≤
      Models.stake (fun i => balanceAt forked.state i.toNat)
        (((getActiveValidatorIndices forked.state epoch).toFinset \
          (getActiveValidatorIndices forked.state (epoch + 1)).toFinset).filter
            fun i => ∃ old, x.state.validators.data[i.toNat]? = some old ∧
              old.exitEpoch.toNat = (epoch + 1).toNat) +
      (if (x.state.earliestExitEpoch electra).toNat < (epoch + 1).toNat then exitCap + big
        else if (x.state.earliestExitEpoch electra).toNat = (epoch + 1).toNat then
          (x.state.exitBalanceToConsume electra).toNat else 0) +
      (if (x.state.earliestConsolidationEpoch electra).toNat < (epoch + 1).toNat then cap + big
        else if (x.state.earliestConsolidationEpoch electra).toNat = (epoch + 1).toNat then
          (x.state.consolidationBalanceToConsume electra).toNat else 0) +
      tail.departureRise (· = (epoch + 1).toNat) := by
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
  exact DirectSafety.exitTerm_le_of_rates tail electra cap exitCap big indexable exitRates rates
    bounded next
    (fun far => by rw [far] at next; omega)

/-- Before Gloas, a run from Electra bounds the slack of a recent checkpoint at its end.

The slack is the stake of the validators active in the epoch and not in the next one.

The sets are read at a state that a chain reaches from the end of the run.

Each charge of the run must be at most `big`. -/
theorem stake_sdiff_activeSetAt_le_of_run {x forked last : ForkedBeaconState preset}
    (toLast : Relation.ReflTransGen (ChainStep config checks) forked last)
    (tail : Run config checks x forked)
    (electra : .pectra ≤ x.fork) (early : forked.fork < .glamsterdam)
    -- An epoch has at least two slots, so the epoch after the current one is not the far future.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The seed lookahead is at least one epoch, so both epochs keep their activity.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) (cap big : Nat)
    (rates : ∀ site ∈ tail.consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap)
    (bounded : ∀ charge ∈ tail.departureCharges, charge.amount ≤ big)
    -- The checkpoint is of the current or the previous epoch at the end of the run.
    {epoch : Epoch}
    (recent : epoch = getCurrentEpoch forked.state ∨ epoch = getPreviousEpoch forked.state) :
    Models.stake (fun i => balanceAt forked.state i.toNat)
        (activeSetAt last.state epoch.toNat \ activeSetAt last.state (epoch.toNat + 1)) ≤
      Models.stake (fun i => balanceAt forked.state i.toNat)
        (((getActiveValidatorIndices forked.state epoch).toFinset \
          (getActiveValidatorIndices forked.state (epoch + 1)).toFinset).filter
            fun i => ∃ old, x.state.validators.data[i.toNat]? = some old ∧
              old.exitEpoch.toNat = (epoch + 1).toNat) +
      (if (x.state.earliestExitEpoch electra).toNat < (epoch + 1).toNat then
          config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat + big
        else if (x.state.earliestExitEpoch electra).toNat = (epoch + 1).toNat then
          (x.state.exitBalanceToConsume electra).toNat else 0) +
      (if (x.state.earliestConsolidationEpoch electra).toNat < (epoch + 1).toNat then cap + big
        else if (x.state.earliestConsolidationEpoch electra).toNat = (epoch + 1).toNat then
          (x.state.consolidationBalanceToConsume electra).toNat else 0) +
      tail.departureRise (· = (epoch + 1).toNat) :=
  stake_sdiff_activeSetAt_le_of_rates toLast tail electra twoSlots maxLookahead cap
    config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat big
    (BeaconState.RegistryWithinLimit.indexable (forked.state.validators.size_le early))
    (tail.exitChurn_le_of_lt_glamsterdam early) rates bounded recent

/-- At every fork, each weight of a checkpoint along a chain bounds its slack by departures.

The weight is the effective balances of a state whose epoch step may justify the checkpoint.

The checkpoint is of the current or the previous epoch of that state.

A run from Electra to that state bounds the slack under the weight by its departures.

Each charge of that run is at most `big`, and each exit churn it reads at most `exitCap`.

Each consolidation churn it reads is at most `cap`, and its end has 64-bit registry positions. -/
theorem slack_le_of_mem_justifyingBalances_of_rates {β : Type*} {block : Root → β}
    {first last : ForkedBeaconState preset} {c : Models.Ffg.Checkpoint β}
    {weights : ValidatorIndex → ℕ}
    (member : weights ∈ justifyingBalances config checks block first last c)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) :
    ∃ forked, Relation.ReflTransGen (ChainStep config checks) first forked ∧
      weights = (fun i => balanceAt forked.state i.toNat) ∧ ∃ epoch : Epoch,
        (epoch = getCurrentEpoch forked.state ∨ epoch = getPreviousEpoch forked.state) ∧
        c.epoch = epoch.toNat ∧
        ∀ {x : ForkedBeaconState preset} (tail : Run config checks x forked)
          (electra : .pectra ≤ x.fork) (cap exitCap big : Nat)
          (_indexable : forked.state.RegistryIndexable)
          (_exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
            tail.Contains step → ∀ rate : Gwei,
              exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap)
          (_rates : ∀ site ∈ tail.consolidationSites,
            ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
              getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap)
          (_bounded : ∀ charge ∈ tail.departureCharges, charge.amount ≤ big),
          Models.stake weights
              (activeSetAt last.state c.epoch \ activeSetAt last.state (c.epoch + 1)) ≤
            Models.stake weights
              (((getActiveValidatorIndices forked.state epoch).toFinset \
                (getActiveValidatorIndices forked.state (epoch + 1)).toFinset).filter
                  fun i => ∃ old, x.state.validators.data[i.toNat]? = some old ∧
                    old.exitEpoch.toNat = (epoch + 1).toNat) +
            (if (x.state.earliestExitEpoch electra).toNat < (epoch + 1).toNat then
                exitCap + big
              else if (x.state.earliestExitEpoch electra).toNat = (epoch + 1).toNat then
                (x.state.exitBalanceToConsume electra).toNat else 0) +
            (if (x.state.earliestConsolidationEpoch electra).toNat < (epoch + 1).toNat then
                cap + big
              else if (x.state.earliestConsolidationEpoch electra).toNat = (epoch + 1).toNat then
                (x.state.consolidationBalanceToConsume electra).toNat else 0) +
            tail.departureRise (· = (epoch + 1).toNat) := by
  -- The weight is that of a state on a run, whose next step ends an epoch.
  obtain ⟨forked, after, toForked, step, -, -, toLast, current, root, -, rfl, rfl⟩ := member
  refine ⟨forked, toForked, rfl,
    if current then getCurrentEpoch forked.state else getPreviousEpoch forked.state,
    by cases current <;> simp, rfl, ?_⟩
  intro x tail electra cap exitCap big indexable exitRates rates bounded
  exact stake_sdiff_activeSetAt_le_of_rates (.head step toLast) tail electra twoSlots
    maxLookahead cap exitCap big indexable exitRates rates bounded (by cases current <;> simp)

/-- Before Gloas, each weight of a checkpoint along a chain bounds its slack by departures.

The weight is the effective balances of a state whose epoch step may justify the checkpoint.

The checkpoint is of the current or the previous epoch of that state.

A run from Electra to that state bounds the slack under the weight by its departures.

Each charge of that run must be at most `big`. -/
theorem slack_le_of_mem_justifyingBalances {β : Type*} {block : Root → β}
    {first last : ForkedBeaconState preset} {c : Models.Ffg.Checkpoint β}
    {weights : ValidatorIndex → ℕ}
    (member : weights ∈ justifyingBalances config checks block first last c)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) :
    ∃ forked, Relation.ReflTransGen (ChainStep config checks) first forked ∧
      weights = (fun i => balanceAt forked.state i.toNat) ∧ ∃ epoch : Epoch,
        (epoch = getCurrentEpoch forked.state ∨ epoch = getPreviousEpoch forked.state) ∧
        c.epoch = epoch.toNat ∧
        ∀ {x : ForkedBeaconState preset} (tail : Run config checks x forked)
          (electra : .pectra ≤ x.fork) (_early : forked.fork < .glamsterdam) (cap big : Nat)
          (_rates : ∀ site ∈ tail.consolidationSites,
            ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
              getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap)
          (_bounded : ∀ charge ∈ tail.departureCharges, charge.amount ≤ big),
          Models.stake weights
              (activeSetAt last.state c.epoch \ activeSetAt last.state (c.epoch + 1)) ≤
            Models.stake weights
              (((getActiveValidatorIndices forked.state epoch).toFinset \
                (getActiveValidatorIndices forked.state (epoch + 1)).toFinset).filter
                  fun i => ∃ old, x.state.validators.data[i.toNat]? = some old ∧
                    old.exitEpoch.toNat = (epoch + 1).toNat) +
            (if (x.state.earliestExitEpoch electra).toNat < (epoch + 1).toNat then
                config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat + big
              else if (x.state.earliestExitEpoch electra).toNat = (epoch + 1).toNat then
                (x.state.exitBalanceToConsume electra).toNat else 0) +
            (if (x.state.earliestConsolidationEpoch electra).toNat < (epoch + 1).toNat then
                cap + big
              else if (x.state.earliestConsolidationEpoch electra).toNat = (epoch + 1).toNat then
                (x.state.consolidationBalanceToConsume electra).toNat else 0) +
            tail.departureRise (· = (epoch + 1).toNat) := by
  obtain ⟨forked, reach, rfl, epoch, recent, epochEq, bound⟩ :=
    slack_le_of_mem_justifyingBalances_of_rates member twoSlots maxLookahead
  refine ⟨forked, reach, rfl, epoch, recent, epochEq, ?_⟩
  intro x tail electra early cap big rates bounded
  exact bound tail electra cap config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat big
    (BeaconState.RegistryWithinLimit.indexable (forked.state.validators.size_le early))
    (tail.exitChurn_le_of_lt_glamsterdam early) rates bounded

end EthLib.Consensus
