module

public import EthLib.Consensus.Proofs.Transition.FfgSlackActive
public import EthLib.Consensus.Proofs.Transition.FfgJustification
public import EthLib.Consensus.Proofs.Transition.DepartureQueue.Window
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

/-- A run from Electra bounds the slack of a recent checkpoint at its end, Gloas included.

The slack is the stake of the validators active in the epoch and not in the next one.

The sets are read at a state that a chain reaches from the end of the run.

It assumes each charge is at most `big`, and the exit churn at each step start at most `exitCap`.

It assumes each consolidation churn it reads is at most `cap`, and 64-bit positions at the end. -/
theorem stake_sdiff_activeSetAt_le_of_rates {x forked last : ForkedBeaconState preset}
    (toLast : Relation.ReflTransGen (ChainStep config checks) forked last)
    -- The chain must end before PQ, whose upgrade changes the activity.
    (before : last.fork < .pq)
    (tail : Run config checks x forked)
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
    (bounded : ∀ charge ∈ tail.departureCharges, charge.amount ≤ big)
    -- The checkpoint is of the current or the previous epoch at the end of the run.
    {epoch : Epoch}
    (recent : epoch = getCurrentEpoch forked.state ∨ epoch = getPreviousEpoch forked.state) :
    Models.stake (fun i => balanceAt forked.state i.toNat)
        (activeSetAt last.state epoch.toNat \ activeSetAt last.state (epoch.toNat + 1)) ≤
      -- Those that already exit at the next epoch at `x`, all of them when `x` is the end.
      Models.stake (fun i => balanceAt forked.state i.toNat)
        (((getActiveValidatorIndices forked.state epoch).toFinset \
          (getActiveValidatorIndices forked.state (epoch + 1)).toFinset).filter
            fun i => ∃ old, x.state.validators.data[i.toNat]? = some old ∧
              old.exitEpoch.toNat = (epoch + 1).toNat) +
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
    (activeSetAt_eq_of_chainSteps .refl toLast (le_activityFixedEpoch maxLookahead near)
      (.refl _) (.of_lt_pq before)).symm
  rw [← next, same epoch (by omega), same (epoch + 1) (by omega), activeSetAt_toNat,
    activeSetAt_toNat]
  exact DirectSafety.stake_sdiff_getActiveValidatorIndices_le_of_rates tail electra exitCap cap big
    indexable exitRates rates bounded next (fun far => by rw [far] at next; omega)
    (Nat.lt_of_le_of_lt (fork_le_of_chainSteps toLast) before)

/-- Before Gloas, a run from Electra bounds the slack of a recent checkpoint at its end.

The slack is the stake of the validators active in the epoch and not in the next one.

The sets are read at a state that a chain reaches from the end of the run.

Each charge of the run must be at most `big`. -/
theorem stake_sdiff_activeSetAt_le_of_run {x forked last : ForkedBeaconState preset}
    (toLast : Relation.ReflTransGen (ChainStep config checks) forked last)
    -- The chain must end before PQ, whose upgrade changes the activity.
    (before : last.fork < .pq)
    (tail : Run config checks x forked)
    (electra : .pectra ≤ x.fork) (early : forked.fork < .glamsterdam)
    -- An epoch has at least two slots, so the epoch after the current one is not the far future.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The seed lookahead is at least one epoch, so both epochs keep their activity.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) (cap big : Nat)
    -- The consolidation churn where each site of the run reads it is at most `cap`.
    (rates : ∀ site ∈ tail.consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap)
    (bounded : ∀ charge ∈ tail.departureCharges, charge.amount ≤ big)
    -- The checkpoint is of the current or the previous epoch at the end of the run.
    {epoch : Epoch}
    (recent : epoch = getCurrentEpoch forked.state ∨ epoch = getPreviousEpoch forked.state) :
    Models.stake (fun i => balanceAt forked.state i.toNat)
        (activeSetAt last.state epoch.toNat \ activeSetAt last.state (epoch.toNat + 1)) ≤
      -- Those that already exit at the next epoch at `x`, all of them when `x` is the end.
      Models.stake (fun i => balanceAt forked.state i.toNat)
        (((getActiveValidatorIndices forked.state epoch).toFinset \
          (getActiveValidatorIndices forked.state (epoch + 1)).toFinset).filter
            fun i => ∃ old, x.state.validators.data[i.toNat]? = some old ∧
              old.exitEpoch.toNat = (epoch + 1).toNat) +
      tail.departureAllowance electra config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat cap
        big (epoch + 1).toNat :=
  stake_sdiff_activeSetAt_le_of_rates toLast before tail electra twoSlots maxLookahead
    config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat cap big
    (BeaconState.RegistryWithinLimit.indexable (forked.state.validators.size_le early))
    (tail.exitChurn_le_of_lt_glamsterdam early) rates bounded recent

/-- Departures bound the slack of a checkpoint along a chain under each weight, Gloas included.

Each weight is the effective balances of a state whose epoch step may justify the checkpoint.

Any run from Electra to that state, with each exit churn at most `exitCap`, bounds the slack.

It also assumes 64-bit registry positions at that state.

It also assumes each consolidation churn at most `cap` and each charge at most `big`. -/
theorem slack_le_of_mem_justifyingBalances_of_rates {β : Type*} {block : Root → β}
    {first last : ForkedBeaconState preset} {c : Models.Ffg.Checkpoint β}
    {weights : ValidatorIndex → ℕ}
    (member : weights ∈ justifyingBalances config checks block first last c)
    -- The chain must end before PQ, whose upgrade changes the activity.
    (before : last.fork < .pq)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) :
    ∃ forked, Relation.ReflTransGen (ChainStep config checks) first forked ∧
      weights = (fun i => balanceAt forked.state i.toNat) ∧ ∃ epoch : Epoch,
        (epoch = getCurrentEpoch forked.state ∨ epoch = getPreviousEpoch forked.state) ∧
        c.epoch = epoch.toNat ∧
        -- The run ends at the state that membership picks; the caller cannot choose it.
        ∀ {x : ForkedBeaconState preset} (tail : Run config checks x forked)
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
          Models.stake weights
              (activeSetAt last.state c.epoch \ activeSetAt last.state (c.epoch + 1)) ≤
            -- Those that already exit at the next epoch at `x`, all of them when `x` is that state.
            Models.stake weights
              (((getActiveValidatorIndices forked.state epoch).toFinset \
                (getActiveValidatorIndices forked.state (epoch + 1)).toFinset).filter
                  fun i => ∃ old, x.state.validators.data[i.toNat]? = some old ∧
                    old.exitEpoch.toNat = (epoch + 1).toNat) +
            tail.departureAllowance electra exitCap cap big (epoch + 1).toNat := by
  obtain ⟨forked, after, toForked, step, -, toLast, -, rfl, epoch, recent, epochEq⟩ :=
    exists_state_of_mem_justifyingBalances member
  refine ⟨forked, toForked, rfl, epoch, recent, epochEq, ?_⟩
  intro x tail electra exitCap cap big indexable exitRates rates bounded
  rw [epochEq]
  exact stake_sdiff_activeSetAt_le_of_rates (.head step toLast)
    before tail electra twoSlots
    maxLookahead exitCap cap big indexable exitRates rates bounded recent

/-- Before Gloas, departures bound the slack of a checkpoint along a chain under each weight.

Each weight is the effective balances of a state whose epoch step may justify the checkpoint.

Any run from Electra to that state bounds the slack under it by its departures. -/
theorem slack_le_of_mem_justifyingBalances {β : Type*} {block : Root → β}
    {first last : ForkedBeaconState preset} {c : Models.Ffg.Checkpoint β}
    {weights : ValidatorIndex → ℕ}
    (member : weights ∈ justifyingBalances config checks block first last c)
    -- The chain must end before PQ, whose upgrade changes the activity.
    (before : last.fork < .pq)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) :
    ∃ forked, Relation.ReflTransGen (ChainStep config checks) first forked ∧
      weights = (fun i => balanceAt forked.state i.toNat) ∧ ∃ epoch : Epoch,
        (epoch = getCurrentEpoch forked.state ∨ epoch = getPreviousEpoch forked.state) ∧
        c.epoch = epoch.toNat ∧
        -- The run ends at the state that membership picks; the caller cannot choose it.
        ∀ {x : ForkedBeaconState preset} (tail : Run config checks x forked)
          (electra : .pectra ≤ x.fork) (_early : forked.fork < .glamsterdam) (cap big : Nat)
          (_rates : ∀ site ∈ tail.consolidationSites,
            ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
              getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap)
          (_bounded : ∀ charge ∈ tail.departureCharges, charge.amount ≤ big),
          Models.stake weights
              (activeSetAt last.state c.epoch \ activeSetAt last.state (c.epoch + 1)) ≤
            -- Those that already exit at the next epoch at `x`, all of them when `x` is that state.
            Models.stake weights
              (((getActiveValidatorIndices forked.state epoch).toFinset \
                (getActiveValidatorIndices forked.state (epoch + 1)).toFinset).filter
                  fun i => ∃ old, x.state.validators.data[i.toNat]? = some old ∧
                    old.exitEpoch.toNat = (epoch + 1).toNat) +
            tail.departureAllowance electra config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat
              cap big (epoch + 1).toNat := by
  obtain ⟨forked, reach, rfl, epoch, recent, epochEq, bound⟩ :=
    slack_le_of_mem_justifyingBalances_of_rates member before twoSlots maxLookahead
  refine ⟨forked, reach, rfl, epoch, recent, epochEq, ?_⟩
  intro x tail electra early cap big rates bounded
  exact bound tail electra config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat cap big
    (BeaconState.RegistryWithinLimit.indexable (forked.state.validators.size_le early))
    (tail.exitChurn_le_of_lt_glamsterdam early) rates bounded

/-- Caching the roots of a slot keeps the stake of the validators active in one epoch, not another.
-/
theorem stake_sdiff_getActiveValidatorIndices_processSlot {fork : Fork}
    {state cached : BeaconState preset fork} (cachedOk : processSlot state = .ok cached)
    (first second : Epoch) :
    Models.stake (fun i => balanceAt cached i.toNat)
        ((getActiveValidatorIndices cached first).toFinset \
          (getActiveValidatorIndices cached second).toFinset) =
      Models.stake (fun i => balanceAt state i.toNat)
        ((getActiveValidatorIndices state first).toFinset \
          (getActiveValidatorIndices state second).toFinset) := by
  -- The cache writes roots, the latest header and payload bits, not the registry or the balances.
  obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
  rfl

/-- Before Gloas, a run from Electra bounds the churn term of a recent epoch after its last slot.

The term is read at the state that caches the roots of the last slot of the run.

An epoch has at least two slots, and each charge of the run is at most `big`. -/
theorem stake_sdiff_processSlot_le_of_run {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (electra : .pectra ≤ x.fork) (early : y.fork < .glamsterdam)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (cap big : Nat)
    -- The consolidation churn where each site of the run reads it is at most `cap`.
    (rates : ∀ site ∈ tail.consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap)
    (bounded : ∀ charge ∈ tail.departureCharges, charge.amount ≤ big)
    {cached : BeaconState preset y.fork} (cachedOk : processSlot y.state = .ok cached)
    -- The epoch is the current or the previous one.
    {epoch : Epoch} (recent : epoch = getCurrentEpoch cached ∨ epoch = getPreviousEpoch cached) :
    Models.stake (fun i => balanceAt cached i.toNat)
        ((getActiveValidatorIndices cached epoch).toFinset \
          (getActiveValidatorIndices cached (getCurrentEpoch cached)).toFinset) ≤
      Models.stake (fun i => balanceAt y.state i.toNat)
          (((getActiveValidatorIndices y.state (getPreviousEpoch y.state)).toFinset \
            (getActiveValidatorIndices y.state (getCurrentEpoch y.state)).toFinset).filter
              fun i => ∃ old, x.state.validators.data[i.toNat]? = some old ∧
                old.exitEpoch.toNat = (getCurrentEpoch y.state).toNat) +
        tail.departureAllowance electra config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat cap
          big (getCurrentEpoch y.state).toNat := by
  rcases recent with rfl | rfl
  · -- For the current epoch the term is the stake of the empty set.
    rw [Finset.sdiff_self, Models.stake_empty]
    exact Nat.zero_le _
  · -- For the previous epoch it is the stake that the run bounds at its end.
    have current : getCurrentEpoch cached = getCurrentEpoch y.state := by
      simp only [getCurrentEpoch, processSlot_slot cachedOk]
    have previous : getPreviousEpoch cached = getPreviousEpoch y.state := by
      simp only [getPreviousEpoch, current]
    rw [stake_sdiff_getActiveValidatorIndices_processSlot cachedOk, previous, current]
    exact DirectSafety.churnTerm_le tail electra early twoSlots cap big rates bounded

/-- Before Gloas, a run from Electra bounds the churn term of a link read after its last slot.

The link is read at the state that caches the roots of the last slot of the run.

Its churn term is at most twice the bound that the run gives at its end.

An epoch has at least two slots, and each charge of the run is at most `big`. -/
theorem LinkWithChurn.le_of_run {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (electra : .pectra ≤ x.fork) (early : y.fork < .glamsterdam)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (cap big : Nat)
    -- The consolidation churn where each site of the run reads it is at most `cap`.
    (rates : ∀ site ∈ tail.consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap)
    (bounded : ∀ charge ∈ tail.departureCharges, charge.amount ≤ big)
    {cached : BeaconState preset y.fork} (cachedOk : processSlot y.state = .ok cached)
    {β : Type*} {votes : Set (Models.Ffg.Vote ValidatorIndex β)} {epoch : Epoch}
    {source target : Models.Ffg.Checkpoint β}
    -- The link is of the current or the previous epoch.
    (recent : epoch = getCurrentEpoch cached ∨ epoch = getPreviousEpoch cached)
    (link : LinkWithChurn cached votes epoch source target) :
    2 * Models.stake (fun i => balanceAt cached i.toNat)
        (getActiveValidatorIndices cached epoch).toFinset ≤
      3 * Models.stake (fun i => balanceAt cached i.toNat)
          (Models.Ffg.signers (getActiveValidatorIndices cached epoch).toFinset votes source
            target) +
        2 * (Models.stake (fun i => balanceAt y.state i.toNat)
            (((getActiveValidatorIndices y.state (getPreviousEpoch y.state)).toFinset \
              (getActiveValidatorIndices y.state (getCurrentEpoch y.state)).toFinset).filter
                fun i => ∃ old, x.state.validators.data[i.toNat]? = some old ∧
                  old.exitEpoch.toNat = (getCurrentEpoch y.state).toNat) +
          tail.departureAllowance electra config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat cap
        big (getCurrentEpoch y.state).toNat) := by
  have churn := stake_sdiff_processSlot_le_of_run tail electra early twoSlots cap big rates
    bounded cachedOk recent
  unfold LinkWithChurn at link
  omega

end EthLib.Consensus
