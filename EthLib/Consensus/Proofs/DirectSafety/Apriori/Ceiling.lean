module

public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Credits
import EthLib.Consensus.Proofs.Transition.EpochReads
import EthLib.Consensus.Proofs.Transition.ActiveKept
import Batteries.Data.UInt

/-!
# The active-stake ceiling

From Electra, the active stake at each state of a branch is at most a ceiling of its epoch.

The ceiling reads only the reference state and the epochs before the state.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety.Apriori.Internal

open Base Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

noncomputable section

/-! ## The active-stake ceiling

From a start `v` from Electra, the effective stake active at each state of a branch has a ceiling.

It is the ceiling of the epoch of the state.

The ceiling grows each epoch by twice the issuance envelope and one epoch of deposit churn.
-/

/-- The funding credit of an event, unless it is a reward or a sync credit. -/
def otherCredit (event : BalanceEvent preset) : Nat :=
  if event.source = .rewards ∨ event.source = .sync then 0 else fundingCredit event

/-- The funding credits of some events are their rewards, their sync credits and the others. -/
theorem fundingCredit_sum (events : List (BalanceEvent preset)) :
    (events.map fundingCredit).sum = sourceCredits .rewards events +
      sourceCredits .sync events + (events.map otherCredit).sum := by
  induction events with
  | nil => simp [sourceCredits]
  | cons event rest ih =>
    simp only [List.map_cons, List.sum_cons, sourceCredits] at ih ⊢
    have single : fundingCredit event =
        (if event.source = .rewards then event.creditLimit else 0) +
          (if event.source = .sync then event.creditLimit else 0) + otherCredit event := by
      obtain ⟨source, _, _, _, _⟩ := event
      cases source <;> simp [fundingCredit, otherCredit]
    omega

/-- Other credits are slashing credits and the immediate deposits before Electra.

The run does not cross into PQ; from PQ the delays are in order and the backlogs fit. -/
private theorem otherCredit_sum {g x y : ForkedBeaconState preset}
    -- The run `shared` leads from `g` to `x`.
    (shared : Run config checks g x)
    -- The run `tail` leads from `x` to `y`.
    (tail : Run config checks x y)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    (within : PqUncrossed x.fork y.fork)
    (delays : .pq ≤ y.fork → config.WithdrawalDelaysOrdered)
    (backlog : .pq ≤ y.fork → shared.ConsolidationBacklogsBounded)
    -- The withdrawability delay of the config is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    -- The steps of `tail` that start at an epoch of at most `high + 1` record `events`.
    (replayed : tail.balanceEvents high = .ok events) :
    -- Each event adds its slashing credit, and its deposit credit if it starts before Electra.
    (events.map otherCredit).sum = (events.map fun e =>
      (if e.source = .slashings then e.creditLimit else 0) +
        (if e.source = .deposits ∧ e.before.fork < .pectra then e.creditLimit else 0)).sum := by
  have sites := shared.withdrawnConsolidationCredit_eq_zero tail genesis within delays backlog
    delay replayed
  apply congrArg List.sum
  apply List.map_congr_left
  intro e member
  obtain ⟨withdrawn, sources, _⟩ := sites e member
  have zero : ¬ (e.source = .rewards ∨ e.source = .sync ∨ e.source = .slashings ∨
      e.source = .deposits ∨ e.source = .consolidations) → e.creditLimit = 0 := by
    intro outside
    by_contra nonzero
    exact outside (sources (Nat.pos_of_ne_zero nonzero))
  cases source : e.source <;>
    simp_all [otherCredit, fundingCredit]
  by_cases electra : .pectra ≤ e.before.fork
  · have before : ¬ e.before.fork < .pectra := Nat.not_lt_of_ge electra
    simp [electra, before]
  · have before : e.before.fork < .pectra := Nat.lt_of_not_ge electra
    simp [electra, before]

/-- From Electra, only slashing events contribute other funding credits.

The run does not cross into PQ; from PQ the delays are in order and the backlogs fit. -/
theorem otherCredit_sum_electra {g x y : ForkedBeaconState preset}
    -- The run `shared` leads from `g` to `x`.
    (shared : Run config checks g x)
    -- The run `tail` leads from `x` to `y`.
    (tail : Run config checks x y)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    (within : PqUncrossed x.fork y.fork)
    (delays : .pq ≤ y.fork → config.WithdrawalDelaysOrdered)
    (backlog : .pq ≤ y.fork → shared.ConsolidationBacklogsBounded)
    -- The state `x` is at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- The withdrawability delay of the config is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    -- The steps of `tail` that start at an epoch of at most `high + 1` record `events`.
    (replayed : tail.balanceEvents high = .ok events) :
    -- The other credits of the events are their slashing credits.
    (events.map otherCredit).sum =
      (events.map fun e => if e.source = .slashings then e.creditLimit else 0).sum := by
  rw [otherCredit_sum shared tail genesis within delays backlog delay replayed]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e member
  have fork := (shared.withdrawnConsolidationCredit_eq_zero tail genesis within delays backlog
    delay replayed e member).2.2
  have before : ¬ e.before.fork < .pectra := Nat.not_lt_of_ge (Nat.le_trans electra fork)
  simp [before]

/-- The credit limits of one source are at most all the credit limits. -/
private theorem sourceCredits_le (source : BalanceSource) (events : List (BalanceEvent preset)) :
    sourceCredits source events ≤ (events.map (·.creditLimit)).sum :=
  List.sum_le_sum fun event _ => by split <;> omega

/-- The events of two runs in a row are those of the first and then those of the second. -/
theorem balanceEvents_append {x m y : ForkedBeaconState preset}
    (pre : Run config checks x m) (tail : Run config checks m y) (high : Nat)
    {first second : List (BalanceEvent preset)} (one : pre.balanceEvents high = .ok first)
    (two : tail.balanceEvents high = .ok second) :
    (pre.append tail).balanceEvents high = .ok (first ++ second) := by
  induction tail generalizing second with
  | nil =>
    cases two
    simpa [Run.append] using one
  | snoc tail step ih =>
    simp only [Run.balanceEvents, bind_ok_iff] at two
    obtain ⟨prior, priorOk, rest⟩ := two
    simp only [Run.append, Run.balanceEvents, ih priorOk, bind, Except.bind]
    split at rest
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
      obtain ⟨added, addedOk, rfl⟩ := rest
      rename_i within
      simp [within, addedOk, pure, Except.pure]
    · cases rest
      rename_i outside
      simp [outside, pure, Except.pure]

/-- The upgrades of a slot record no reward and no sync credit. -/
private theorem upgradeBalanceReplay_credits {s t : ForkedBeaconState preset}
    (ok : processUpgrades config checks s = .ok t) {events : List (BalanceEvent preset)}
    (replayed : upgradeBalanceReplay (config := config) (checks := checks) s = .ok events) :
    sourceCredits .rewards events = 0 ∧ sourceCredits .sync events = 0 := by
  fun_induction processUpgrades config checks s generalizing t events with
  | case1 s due ih =>
    obtain ⟨next, nextOk, restOk⟩ := bind_ok_iff.mp ok
    rw [upgradeBalanceReplay] at replayed
    simp only [due, ↓reduceIte, nextOk, bind, Except.bind] at replayed
    cases rest : upgradeBalanceReplay (config := config) (checks := checks) next.val with
    | error => simp [rest] at replayed
    | ok later =>
      have kept := ih next restOk rest
      simp only [rest] at replayed
      split at replayed
      · split at replayed
        · simp only [pure, Except.pure, Except.ok.injEq] at replayed
          subst replayed
          simpa [sourceCredits] using kept
        · simp only [pure, Except.pure, Except.ok.injEq] at replayed
          subst replayed
          exact kept
      · simp only [pure, Except.pure, Except.ok.injEq] at replayed
        subst replayed
        exact kept
  | case2 s due =>
    rw [upgradeBalanceReplay] at replayed
    simp only [due, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
      Except.ok.injEq] at replayed
    subst replayed
    simp [sourceCredits]

/-- A list with no event of a source records no credit of that source. -/
private theorem sourceCredits_eq_zero {source : BalanceSource} {events : List (BalanceEvent preset)}
    (absent : ∀ e ∈ events, e.source ≠ source) : sourceCredits source events = 0 :=
  List.sum_eq_zero fun _ member => by
    obtain ⟨e, inside, rfl⟩ := List.mem_map.mp member
    simp [absent e inside]

/-- The replay of an epoch, from Altair, runs justification and inactivity, then the rewards. -/
private theorem epochReplay_rewards {f : Fork}
    -- The fork is Altair or later.
    (altair : .altair ≤ f)
    {cached : BeaconState preset f} {post : BalanceReplay preset f}
    -- The replay of the stages before the builder payments leads from `cached` to `post`.
    (trace : EpochTrace (epochReplayAction (config := config) (checks := checks))
      EpochStage.prefixStages (cached, []) post) :
    -- Justification and finalization lead from `cached` to a state `just`.
    ∃ just pass rewarded, EpochStage.Edge config checks .justification cached just ∧
      -- The inactivity updates lead from `just` to a state `pass`.
      EpochStage.Edge config checks .inactivity just pass ∧
      -- The replay of the rewards from `pass`, with no event, gives `rewarded`.
      replayRewards (config := config) (pass, []) = .ok rewarded ∧
      -- The reward credits of the epoch replay are those of the rewards.
      sourceCredits .rewards post.2 = sourceCredits .rewards rewarded.2 ∧
      -- The epoch replay records no sync credit.
      sourceCredits .sync post.2 = 0 := by
  obtain ⟨just, pass, rewarded, later, justOk, passOk, replayed, split, laterSources,
    rewardSources⟩ := epochReplay_events altair trace
  have quiet (source : BalanceSource) (other : source ≠ .slashings ∧ source ≠ .deposits ∧
      source ≠ .consolidations) : sourceCredits source later = 0 :=
    sourceCredits_eq_zero fun e member same => by
      rcases laterSources e member with s | s | s <;> rw [s] at same <;> simp_all
  have silent : sourceCredits .sync rewarded.2 = 0 :=
    sourceCredits_eq_zero fun e member same => by
      rcases rewardSources e member with s | s | s <;> rw [s] at same <;> cases same
  refine ⟨just, pass, rewarded, justOk, passOk, replayed, ?_, ?_⟩
  · rw [split, sourceCredits_append, quiet .rewards (by decide), Nat.add_zero]
  · rw [split, sourceCredits_append, quiet .sync (by decide), silent]

/-- With effective stake below `2^64`, the total active balance exists. -/
theorem totalActive_exists {f : Fork} {s : BeaconState preset f}
    -- Each position of the registry fits a validator index.
    (indexable : s.RegistryIndexable)
    -- The keys active at the current epoch have an effective stake below `2 ^ 64`.
    (fits : ∑ i ∈ (getActiveValidatorIndices s (getCurrentEpoch s)).toFinset,
      effectiveAt ⟨f, s⟩ i.toNat < 2 ^ 64) :
    -- The total active balance is some `total`.
    ∃ total, getTotalActiveBalance s = .ok total ∧
      -- It is that stake, or one increment if the stake is smaller.
      total.toNat = max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
        (∑ i ∈ (getActiveValidatorIndices s (getCurrentEpoch s)).toFinset,
          effectiveAt ⟨f, s⟩ i.toNat) := by
  have inside : ∀ i ∈ getActiveValidatorIndices s (getCurrentEpoch s),
      i.toNat < s.validators.data.size := fun _ member =>
    lt_size_of_mem_getActiveValidatorIndices member
  have stakeEq := sumMarked_markIndices_eq_stake s (getActiveValidatorIndices s (getCurrentEpoch s))
  have totalOk := getTotalBalance_ok_iff.mpr ⟨inside, by rw [stakeEq]; exact fits, rfl⟩
  refine ⟨_, ?_, (getTotalBalance_ok_iff_stake.mp totalOk).2.2⟩
  unfold getTotalActiveBalance
  rw [getActiveValidatorIndicesChecked_of_size_le indexable]
  exact totalOk

/-- With aligned effective balances, the total active balance is a whole number of increments. -/
private theorem increment_dvd_total {f : Fork} {s : BeaconState preset f}
    (aligned : EffectiveBalancesAligned s) {total : Gwei}
    (ok : getTotalActiveBalance s = .ok total) :
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat ∣ total.toNat := by
  obtain ⟨-, -, value⟩ := getTotalBalance_ok_iff_stake.mp (getTotalActiveBalance_ok ok)
  rw [value]
  have parts := Finset.dvd_sum fun i (_ : i ∈ (getActiveValidatorIndices s
    (getCurrentEpoch s)).toFinset) => dvd_balanceAt_of_aligned aligned (dvd_refl _) i.toNat
  rcases Nat.le_total preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    (Models.stake (fun i => balanceAt s i.toNat)
      (getActiveValidatorIndices s (getCurrentEpoch s)).toFinset) with low | high
  · rw [Nat.max_eq_right low]
    exact parts
  · rw [Nat.max_eq_left high]

/-- The base reward per increment exists at a positive total, if the scaled factor fits. -/
theorem perIncrement_exists {total : Gwei} (positive : 0 < total.toNat)
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat <
      2 ^ 64) :
    ∃ perIncrement, getBaseRewardPerIncrement preset total = .ok perIncrement := by
  refine ⟨preset.EFFECTIVE_BALANCE_INCREMENT * preset.BASE_REWARD_FACTOR /
    integerSquareroot total, ?_⟩
  simp only [getBaseRewardPerIncrement, liftArith, mapError_ok_iff, bind_ok_iff]
  refine ⟨_, mulChecked_ok_iff.mpr ⟨scaled, by rw [UInt64.toNat_mul, Nat.mod_eq_of_lt scaled]⟩,
    divChecked_ok_iff.mpr ⟨fun zero => ?_, by rw [UInt64.toNat_div]⟩⟩
  have root := congrArg UInt64.toNat zero
  rw [toNat_integerSquareroot, UInt64.toNat_zero, Nat.sqrt_eq_zero] at root
  omega

/-- The flag and block credit bounds imply twice the ceiling's issuance envelope. -/
private theorem epoch_issuance_certificate {r : ForkedBeaconState preset}
    -- Every effective balance of `r` is a whole number of increments.
    (aligned : EffectiveBalancesAligned r.state)
    -- The effective balance increment is positive.
    (inc : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The total active balance of `r` is `total`.
    {total perIncrement : Gwei} (totalOk : getTotalActiveBalance r.state = .ok total)
    -- The base reward per increment at that total is `perIncrement`.
    (per : getBaseRewardPerIncrement preset total = .ok perIncrement)
    -- The ceiling is at least one increment.
    {ceiling : Nat} (unit : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ ceiling)
    -- The keys active at the previous epoch of `r` weigh at most the ceiling.
    (previousLe : ∑ i ∈ (getActiveValidatorIndices r.state (getPreviousEpoch r.state)).toFinset,
      effectiveAt r i.toNat ≤ ceiling)
    -- The keys active at the current epoch of `r` weigh at most the ceiling.
    (currentLe : ∑ i ∈ (getActiveValidatorIndices r.state (getCurrentEpoch r.state)).toFinset,
      effectiveAt r i.toNat ≤ ceiling)
    -- Twice the ceiling is at most three times the total active balance.
    (ratio : 2 * ceiling ≤ 3 * total.toNat) {F G Y : Nat}
    -- The flag rewards `F` are bounded by the square of the ceiling in whole increments.
    (flags : F * (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * 64) ≤
      54 * perIncrement.toNat * (ceiling / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ^ 2)
    -- The proposer credits `G` are bounded by the stakes active at both epochs, in increments.
    (proposers : G * 448 ≤ 54 * perIncrement.toNat *
      ((∑ i ∈ (getActiveValidatorIndices r.state (getPreviousEpoch r.state)).toFinset,
          effectiveAt r i.toNat) / preset.EFFECTIVE_BALANCE_INCREMENT.toNat +
        (∑ i ∈ (getActiveValidatorIndices r.state (getCurrentEpoch r.state)).toFinset,
          effectiveAt r i.toNat) / preset.EFFECTIVE_BALANCE_INCREMENT.toNat))
    -- The sync credits `Y`, times 28, are at most the issuance envelope of the total.
    (sync : Y * 28 ≤ preset.epochIssuanceBeforeAltair total.toNat) :
    -- Together they are at most twice the issuance envelope of the ceiling.
    F + G + Y ≤ 2 * preset.epochIssuanceBeforeAltair ceiling := by
  have value := (getTotalBalance_ok_iff_stake.mp (getTotalActiveBalance_ok totalOk)).2.2
  have divides := increment_dvd_total aligned totalOk
  have positive : 0 < total.toNat := by
    rw [value]
    exact inc.trans_le (Nat.le_max_left _ _)
  have rate : perIncrement.toNat * total.toNat.sqrt ≤
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat := by
    rw [toNat_getBaseRewardPerIncrement per]
    exact Nat.div_mul_le_self _ _
  have attesters := Nat.add_le_add
    (Nat.div_mul_le_self (∑ i ∈ (getActiveValidatorIndices r.state
      (getPreviousEpoch r.state)).toFinset, effectiveAt r i.toNat)
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (Nat.div_mul_le_self (∑ i ∈ (getActiveValidatorIndices r.state
      (getCurrentEpoch r.state)).toFinset, effectiveAt r i.toNat)
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
  rw [← Nat.add_mul] at attesters
  exact issuance_certificate inc (Nat.div_mul_cancel divides) positive ratio
    (by rw [value]; exact max_le unit currentLe) rate
    (Nat.div_mul_le_self ceiling _) (by omega) flags proposers sync

/-- An overflowing reward factor leaves every flag reward zero in a successful replay. -/
private theorem replayRewards_unscaled_credits_zero
    {fork : Fork} {state after : BeaconState preset fork} {events : List (BalanceEvent preset)}
    (altair : .altair ≤ fork) (indexable : state.RegistryIndexable)
    (replayed : replayRewards (config := config) (state, []) = .ok (after, events))
    (unscaled : ¬ preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
      preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64) :
    (events.map (·.creditLimit)).sum = 0 := by
  rcases replayRewards_credit_sum altair replayed with ⟨_, zero⟩ |
    ⟨source, target, head, sourceOk, targetOk, headOk, creditSum⟩
  · exact zero
  have zero {index : Fin PARTICIPATION_FLAG_WEIGHTS.length} {deltas : RewardsAndPenalties}
      (computed : getFlagIndexDeltas state altair index = .ok deltas) :
      ((List.range state.validators.data.size).map fun i =>
        (deltas.rewards.getD i 0).toNat).sum = 0 := by
    obtain ⟨_, _, _, _, _, _, each⟩ := getFlagIndexDeltas_getD indexable computed
    apply List.sum_eq_zero
    intro value member
    obtain ⟨j, rangeMember, rfl⟩ := List.mem_map.mp member
    obtain ⟨eligible, _, absent, paid⟩ := each j (List.mem_range.mp rangeMember)
    cases eligible with
    | false => rw [(absent rfl).1]; rfl
    | true =>
      obtain ⟨base, baseOk, _⟩ := paid rfl
      simp only [getBaseReward, altair, ↓reduceIte, bind_ok_iff] at baseOk
      obtain ⟨_, _, perIncrement, per, _⟩ := baseOk
      simp only [getBaseRewardPerIncrement, liftArith, mapError_ok_iff, bind_ok_iff] at per
      obtain ⟨_, scaled, _⟩ := per
      exact (unscaled (mulChecked_ok_iff.mp scaled).1).elim
  rw [creditSum, zero sourceOk, zero targetOk, zero headOk]

/-- The issuance of one epoch from Electra is at most twice the issuance envelope of the ceiling. -/
private theorem epoch_issuance_actual {r s w : ForkedBeaconState preset}
    -- The epoch runs from `r` to `s`, and the slot from `s` to `w` ends it.
    (inner : Run config checks r s) (same : getCurrentEpoch s.state = getCurrentEpoch r.state)
    -- The state `r` is at Electra or later.
    (electra : .pectra ≤ r.fork)
    -- The slot from `s`, with the upgrades it reaches, gives `w`.
    (boundary : advanceSlotAcross config checks s = .ok w)
    -- The epoch of `s` is less than the epoch of `w`.
    (crossing : getCurrentEpoch s.state < getCurrentEpoch w.state)
    (high : Nat) {inside after : List (BalanceEvent preset)}
    -- The steps of `inner` that start at an epoch of at most `high + 1` record `inside`.
    (insideOk : inner.balanceEvents high = .ok inside)
    -- The slot step from `s` to `w` records `after`.
    (afterOk : (Step.slot boundary).balanceEvents = .ok after)
    -- Each position of the registry before the boundary fits a validator index.
    (indexable : s.state.RegistryIndexable)
    -- Every effective balance at `r` is a whole number of increments.
    (aligned : EffectiveBalancesAligned r.state)
    -- The effective balance increment is positive.
    (inc : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The ceiling is at least one effective balance increment.
    {ceiling : Nat} (unit : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ ceiling)
    -- The keys active at the previous epoch of `r` weigh at most the ceiling.
    (previousLe : ∑ i ∈ (getActiveValidatorIndices r.state (getPreviousEpoch r.state)).toFinset,
      effectiveAt r i.toNat ≤ ceiling)
    -- The keys active at the current epoch of `r` weigh at most the ceiling.
    (currentLe : ∑ i ∈ (getActiveValidatorIndices r.state (getCurrentEpoch r.state)).toFinset,
      effectiveAt r i.toNat ≤ ceiling)
    -- Twice the ceiling is at most three times the total active balance.
    (ratio : ∀ total, getTotalActiveBalance r.state = .ok total →
      2 * ceiling ≤ 3 * total.toNat) :
    -- The reward and sync credits of the epoch and of its last slot are at most twice the envelope.
    sourceCredits .rewards inside + sourceCredits .sync inside +
        (sourceCredits .rewards after + sourceCredits .sync after) ≤
      2 * preset.epochIssuanceBeforeAltair ceiling ∧
      -- The slot moves the epoch on by one.
      (getCurrentEpoch w.state).toNat = (getCurrentEpoch s.state).toNat + 1 := by
  have sElectra : .pectra ≤ s.fork := Nat.le_trans electra (fork_le_of_chainSteps inner.chainSteps)
  have altair : .altair ≤ s.fork := Nat.le_trans (by decide) sElectra
  obtain ⟨reads, creditBound⟩ := epoch_credits_data inner electra same high insideOk
  -- The slot from `s` runs the epoch transition, whose replay holds the rewards pass.
  obtain ⟨advanced, advanceOk, upgrades⟩ := bind_ok_iff.mp boundary
  obtain ⟨run, advancedEq⟩ := advanceSlot_steps advanceOk
  have sum := run.next_toNat
  have nextOk := run.liftedNextOk
  have epochOk := run.epochedOk
  have wSlot : w.state.slot = run.next := by rw [processUpgrades_slot upgrades, advancedEq]
  have last : run.next % preset.SLOTS_PER_EPOCH = 0 := by
    have later := UInt64.lt_iff_toNat_lt.mp crossing
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, wSlot] at later
    exact nextSlot_boundary_of_crossing sum later
  have epochs := nextSlot_epoch_of_boundary sum last
  rw [processEpochIfLastSlot_of_boundary last] at epochOk
  obtain ⟨middle, -, epochEvents, epochReplay, -⟩ :=
    epochBalanceReplay_result run.cached run.epoched epochOk
  obtain ⟨crossings, crossingOk, _⟩ := upgradeBalanceReplay_bounded upgrades
  have split := Step.balanceEvents_epoch_slot boundary run.cachedOk nextOk last epochReplay
    advanceOk crossingOk
  obtain rfl := Except.ok.inj (afterOk.symm.trans split)
  have crossed := upgradeBalanceReplay_credits upgrades crossingOk
  obtain ⟨just, pass, ⟨rewardState, rewardEvents⟩, justified, scored, rewarded, rewardsSame,
    syncNone⟩ := epochReplay_rewards altair (epochBalanceReplay_trace epochReplay)
  -- The pass reads the total of `r`, and its participants weigh at most the ceiling.
  obtain ⟨activeKept, effectiveKept, passEpoch⟩ := pass_kept inner electra same run.cachedOk
    justified scored
  have totalSame := total_active_congr
    (activeKept.mono (getCurrentEpoch_le_activityFixedEpoch _)) passEpoch effectiveKept
  -- The stages before the rewards keep the registry of `s`.
  have registry := (pass_kept_of_effective inner (run_same_epoch_effective inner same) same
    run.cachedOk justified scored).2.2.2.1
  have passIndexable : pass.RegistryIndexable := by
    unfold BeaconState.RegistryIndexable
    rw [registry]
    exact indexable
  have cases : (∃ total perIncrement, getTotalActiveBalance r.state = .ok total ∧
      getBaseRewardPerIncrement preset total = .ok perIncrement) ∨
      (sourceCredits .rewards inside = 0 ∧ sourceCredits .sync inside = 0 ∧
        (rewardEvents.map (·.creditLimit)).sum = 0) := by
    rcases reads with reads | quiet
    · exact .inl reads
    rcases replayRewards_credit_sum altair rewarded with ⟨_, zero⟩ |
      ⟨source, _, _, sourceOk, _⟩
    · exact .inr ⟨quiet.1, quiet.2.1, zero⟩
    by_cases scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64
    · simp only [getFlagIndexDeltas, bind_ok_iff, liftAccessor_ok] at sourceOk
      obtain ⟨_, _, _, _, total, passTotal, _⟩ := sourceOk
      have totalOk : getTotalActiveBalance r.state = .ok total := totalSame.symm.trans passTotal
      have value := (getTotalBalance_ok_iff_stake.mp (getTotalActiveBalance_ok totalOk)).2.2
      have positive : 0 < total.toNat := by
        rw [value]
        exact inc.trans_le (Nat.le_max_left _ _)
      obtain ⟨perIncrement, per⟩ := perIncrement_exists positive scaled
      exact .inl ⟨total, perIncrement, totalOk, per⟩
    exact .inr ⟨quiet.1, quiet.2.1, replayRewards_unscaled_credits_zero altair
      passIndexable rewarded scaled⟩
  rcases cases with ⟨total, perIncrement, totalOk, per⟩ | ⟨quietRewards, quietSync, quietPass⟩
  swap
  · have zero : sourceCredits .rewards rewardEvents = 0 := by
      have := sourceCredits_le .rewards rewardEvents
      omega
    refine ⟨?_, ?_⟩
    · simp only [sourceCredits_append, crossed.1, crossed.2, rewardsSame, syncNone,
        quietRewards, quietSync, zero, Nat.zero_add]
      exact Nat.zero_le _
    · rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, wSlot]
      exact epochs
  obtain ⟨proposers, sync, _⟩ := creditBound total perIncrement totalOk per
  have passTotal : getTotalActiveBalance pass = .ok total := totalSame.trans totalOk
  have flags := replayRewards_credits_le altair passIndexable rewarded passTotal
    per ceiling fun _ _ _ flagged weighed =>
      (participating_le_previous inner same electra run.cachedOk justified scored altair
        flagged weighed).trans (max_le unit previousLe)
  have bound := epoch_issuance_certificate aligned inc totalOk per unit previousLe currentLe
    (ratio total totalOk) flags proposers sync
  have rewardsLe := sourceCredits_le .rewards rewardEvents
  simp only [sourceCredits_append, crossed.1, crossed.2, rewardsSame, syncNone, Nat.add_zero]
  refine ⟨by omega, ?_⟩
  rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, wSlot]
  exact epochs

/-- Actual block reads bound a same-epoch prefix; a quiet prefix has zero issuance. -/
theorem epoch_prefix_issuance_le {r s : ForkedBeaconState preset}
    -- The run `inner` leads from `r` to `s`.
    (inner : Run config checks r s)
    -- The state `r` is at Electra or later.
    (electra : .pectra ≤ r.fork)
    -- The run stays inside the epoch of `r`.
    (same : getCurrentEpoch s.state = getCurrentEpoch r.state)
    -- Every effective balance of `r` is a whole number of increments.
    (aligned : EffectiveBalancesAligned r.state)
    -- The effective balance increment is positive.
    (inc : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The ceiling is at least one increment.
    {ceiling : Nat} (unit : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ ceiling)
    -- The keys active at the previous epoch of `r` weigh at most the ceiling.
    (previousLe : ∑ i ∈ (getActiveValidatorIndices r.state (getPreviousEpoch r.state)).toFinset,
      effectiveAt r i.toNat ≤ ceiling)
    -- The keys active at the current epoch of `r` weigh at most the ceiling.
    (currentLe : ∑ i ∈ (getActiveValidatorIndices r.state (getCurrentEpoch r.state)).toFinset,
      effectiveAt r i.toNat ≤ ceiling)
    -- Twice the ceiling is at most three times the total active balance of `r`.
    (ratio : ∀ total, getTotalActiveBalance r.state = .ok total →
      2 * ceiling ≤ 3 * total.toNat)
    (high : Nat) {events : List (BalanceEvent preset)}
    -- The steps of `inner` that start at an epoch of at most `high + 1` record `events`.
    (replayed : inner.balanceEvents high = .ok events) :
    -- Their reward and sync credits are at most twice the issuance envelope of the ceiling.
    sourceCredits .rewards events + sourceCredits .sync events ≤
      2 * preset.epochIssuanceBeforeAltair ceiling := by
  obtain ⟨reads, credits⟩ := epoch_credits_data inner electra same high replayed
  rcases reads with ⟨total, perIncrement, totalOk, per⟩ | ⟨quietRewards, quietSync, _⟩
  swap
  · rw [quietRewards, quietSync]
    exact Nat.zero_le _
  obtain ⟨proposers, sync, _⟩ := credits total perIncrement totalOk per
  have bound := epoch_issuance_certificate (F := 0) aligned inc totalOk per unit previousLe
    currentLe (ratio total totalOk) (by simp) proposers sync
  simpa only [Nat.zero_add] using bound

/-- A ceiling covers its start, `t` times `rate` and the issuance envelopes so far.

It starts at `start` plus `allowance`, and each epoch adds twice the issuance envelope and `rate`.
-/
theorem ceiling_ge (ceiling : Nat → Nat) {start allowance rate : Nat}
    (base : start + allowance ≤ ceiling 0)
    (grows : ∀ t, ceiling t + 2 * preset.epochIssuanceBeforeAltair (ceiling t) + rate ≤
      ceiling (t + 1)) (t : Nat) :
    start + allowance + t * rate +
      ∑ s ∈ Finset.range t, 2 * preset.epochIssuanceBeforeAltair (ceiling s) ≤ ceiling t := by
  induction t with
  | zero => simpa using base
  | succ t ih =>
    rw [Finset.sum_range_succ, Nat.add_mul, Nat.one_mul]
    have := grows t
    omega

/-- The active-stake ceiling over the prefixes of a branch from `v`, one epoch at a time. -/
private theorem apriori_prefix_witness {g v y : ForkedBeaconState preset}
    -- The run `shared` leads from `g` to the start `v`.
    (shared : Run config checks g v)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The branch `tail` leads from `v` to `y`.
    (tail : Run config checks v y)
    -- The start `v` is at Electra or later.
    (electra : .pectra ≤ v.fork)
    -- The flag `gloas` makes the deposit cap cover the Gloas churn cap; unset, `y` is before Gloas.
    (gloas : Bool) (flag : gloas = false → y.fork < .glamsterdam)
    (within : PqUncrossed v.fork y.fork) (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    (delays : .pq ≤ y.fork → config.WithdrawalDelaysOrdered)
    -- The withdrawability delay is at least two epochs.
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- Each largest effective balance of the preset is a whole number of increments.
    (maxAligned : MaxEffectiveBalancesAligned preset)
    -- The effective balance increment is positive.
    (inc : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The epoch of `y` is at most `high + 1`.
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (ceiling : Nat → Nat) {start allowance : Nat}
    -- At `v`, the funded stake, previous-only stake and funding carry sum to at most `start`.
    (startLe : fundedStake v + previousOnlyStake v + fundingCarry v ≤ start)
    -- The ceiling of the first epoch is at least `start` plus `allowance`.
    (base : start + allowance ≤ ceiling 0)
    -- Each epoch, the ceiling grows by at least twice its issuance envelope and the deposit cap.
    (grows : ∀ t, ceiling t + 2 * preset.epochIssuanceBeforeAltair (ceiling t) +
      depositCapFor config gloas ≤ ceiling (t + 1))
    -- The ceiling of the first epoch is at least one effective balance increment.
    (unit : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ ceiling 0)
    -- Each run `head` from `v` to a state `u` meets the bound on its other credits below.
    (others : ∀ {u : ForkedBeaconState preset} (head : Run config checks v u),
      (gloas = false → u.fork < .glamsterdam) → PqUncrossed v.fork u.fork →
        (getCurrentEpoch u.state).toNat ≤ high + 1 →
        -- The funding credits of `head` other than rewards and sync sum to at most `allowance`.
        ∀ found, head.balanceEvents high = .ok found → (found.map otherCredit).sum ≤ allowance)
    -- Each state `u` of the branch from `v` to `y` meets the next condition.
    (ratio : ∀ {u : ForkedBeaconState preset}, Run config checks v u → Run config checks u y →
      -- The state `u` is before Gloas unless the flag is set.
      (gloas = false → u.fork < .glamsterdam) →
      -- The epoch of `u` is less than the epoch of `y`.
      (getCurrentEpoch u.state).toNat < (getCurrentEpoch y.state).toNat → ∀ total,
        -- Then twice the ceiling of its epoch is at most three times its total active balance.
        getTotalActiveBalance u.state = .ok total →
        2 * ceiling ((getCurrentEpoch u.state).toNat - (getCurrentEpoch v.state).toNat) ≤
          3 * total.toNat) :
    -- Some state `r` splits the branch into a run `pre` to `r` and a run `inner` from `r`.
    ∃ (r : ForkedBeaconState preset) (pre : Run config checks v r)
      (inner : Run config checks r y) (before during : List (BalanceEvent preset)),
      tail = pre.append inner ∧
      -- Up to the epoch `high + 1`, the run `pre` records `before` and `inner` records `during`.
      pre.balanceEvents high = .ok before ∧ inner.balanceEvents high = .ok during ∧
      -- `y` lies in the epoch that started at `r`, so the bounds at `r` below hold for its epoch.
      getCurrentEpoch y.state = getCurrentEpoch r.state ∧
      -- At `r` the keys active at the previous and at the current epoch weigh at most its ceiling.
      (∑ i ∈ (getActiveValidatorIndices r.state (getCurrentEpoch r.state)).toFinset,
        effectiveAt r i.toNat) ≤
        ceiling ((getCurrentEpoch r.state).toNat - (getCurrentEpoch v.state).toNat) ∧
      (∑ i ∈ (getActiveValidatorIndices r.state (getPreviousEpoch r.state)).toFinset,
        effectiveAt r i.toNat) ≤
        ceiling ((getCurrentEpoch r.state).toNat - (getCurrentEpoch v.state).toNat) ∧
      -- The run to `r` issues at most twice the envelope of each earlier ceiling.
      sourceCredits .rewards before + sourceCredits .sync before ≤
        ∑ s ∈ Finset.range ((getCurrentEpoch r.state).toNat - (getCurrentEpoch v.state).toNat),
          2 * preset.epochIssuanceBeforeAltair (ceiling s) := by
  -- The proof runs over the prefixes of the branch, one epoch at a time.
  -- At the start of epoch `t`, the keys active at `t - 1` and `t` weigh at most the ceiling of `t`.
  -- Then the blocks and the rewards pass of `t` issue at most twice the envelope of that ceiling.
  -- So the funding at the start of `t + 1` is at most the ceiling of `t + 1`.
  have mono : Monotone ceiling := monotone_nat_of_le_succ fun t =>
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (grows t))
  have total := ceiling_ge ceiling base grows
  let issued (t : Nat) := ∑ s ∈ Finset.range t, 2 * preset.epochIssuanceBeforeAltair (ceiling s)
  let index (u : ForkedBeaconState preset) :=
    (getCurrentEpoch u.state).toNat - (getCurrentEpoch v.state).toNat
  let previousStake (r : ForkedBeaconState preset) :=
    ∑ i ∈ (getActiveValidatorIndices r.state (getPreviousEpoch r.state)).toFinset,
      effectiveAt r i.toNat
  let currentStake (r : ForkedBeaconState preset) :=
    ∑ i ∈ (getActiveValidatorIndices r.state (getCurrentEpoch r.state)).toFinset,
      effectiveAt r i.toNat
  have vIndexable := (run_justified_separated shared genesis).1.registryIndexable
  have vUnique := shared.pubkeysDistinct_of_keys genesis keys
  -- Each head ends inside an epoch that started at `r`, with the facts above at `r`.
  have key : ∀ {u : ForkedBeaconState preset} (head : Run config checks v u),
      Run config checks u y →
      -- It applies when `u` is before Gloas unless `gloas` is set, at an epoch at most `high + 1`.
      (gloas = false → u.fork < .glamsterdam) → (getCurrentEpoch u.state).toNat ≤ high + 1 →
      (getCurrentEpoch u.state).toNat ≤ (getCurrentEpoch y.state).toNat →
      ∃ (r : ForkedBeaconState preset) (pre : Run config checks v r)
        (inner : Run config checks r u) (before during : List (BalanceEvent preset)),
        head = pre.append inner ∧
        pre.balanceEvents high = .ok before ∧ inner.balanceEvents high = .ok during ∧
        getCurrentEpoch u.state = getCurrentEpoch r.state ∧
        currentStake r ≤ ceiling (index r) ∧ previousStake r ≤ ceiling (index r) ∧
        sourceCredits .rewards before + sourceCredits .sync before ≤ issued (index r) := by
    intro u head
    induction head with
    | nil =>
      intro _ _ _ _
      refine ⟨v, .nil, .nil, [], [], rfl, rfl, rfl, rfl, ?_, ?_, by simp [sourceCredits]⟩
      · have funded : currentStake v ≤ fundedStake v :=
          activeEffective_le_funded v vIndexable vUnique
        have zero : ceiling 0 ≤ ceiling (index v) := mono (Nat.zero_le _)
        omega
      · have previous : previousStake v ≤ fundedStake v + previousOnlyStake v :=
          previousStake_le_start v vIndexable vUnique
        have zero : ceiling 0 ≤ ceiling (index v) := mono (Nat.zero_le _)
        omega
    | @snoc u u' pre step ih =>
      intro lReach lFlag lEpoch lEnd
      have uReach : Run config checks u y := (Run.nil.snoc step).append lReach
      have uFlag : gloas = false → u.fork < .glamsterdam := fun unset =>
        Nat.lt_of_le_of_lt step.chainStep.fork_le (lFlag unset)
      have uEpoch := (UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le).trans lEpoch
      have lWithin : PqUncrossed v.fork u'.fork := lReach.pqUncrossed_prefix within
      have uWithin : PqUncrossed v.fork u.fork := lWithin.prefix step.chainStep.fork_le
      have lDelays : .pq ≤ u'.fork → config.WithdrawalDelaysOrdered := fun pq =>
        delays (Nat.le_trans pq (fork_le_of_chainSteps lReach.chainSteps))
      have uDelays : .pq ≤ u.fork → config.WithdrawalDelaysOrdered := fun pq =>
        lDelays (Nat.le_trans pq step.chainStep.fork_le)
      obtain ⟨r, toR, inner, before, during, split, beforeOk, duringOk, same, current, previous,
        issuance⟩ := ih uReach uFlag uEpoch
        ((UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le).trans lEnd)
      obtain ⟨added, addedOk⟩ := step.balanceEvents_ok_any_fork
      have stepEvents : (inner.snoc step).balanceEvents high = .ok (during ++ added) := by
        simp [Run.balanceEvents, duringOk, addedOk, uEpoch, pure, Except.pure, bind,
          Except.bind]
      by_cases kept : getCurrentEpoch u'.state = getCurrentEpoch u.state
      · -- The step stays inside the epoch, which still started at `r`.
        exact ⟨r, toR, inner.snoc step, before, during ++ added,
          congrArg (fun p => p.snoc step) split, beforeOk, stepEvents,
          kept.trans same, current, previous, issuance⟩
      -- A step that leaves the epoch is a slot at its boundary.
      have crossing : getCurrentEpoch u.state < getCurrentEpoch u'.state :=
        UInt64.lt_of_le_of_ne step.chainStep.currentEpoch_le (Ne.symm kept)
      obtain ⟨boundary, rfl⟩ := step.eq_slot_of_crossing crossing
      have rElectra : .pectra ≤ r.fork :=
        Nat.le_trans electra (fork_le_of_chainSteps toR.chainSteps)
      have uElectra : .pectra ≤ u.fork :=
        Nat.le_trans rElectra (fork_le_of_chainSteps inner.chainSteps)
      have rEpoch := congrArg UInt64.toNat same
      have aligned := (run_justified_separated (shared.append toR) genesis).1.aligned maxAligned
      obtain ⟨issue, next⟩ :=
          epoch_issuance_actual inner same rElectra boundary crossing high duringOk addedOk
        (run_justified_separated (shared.append (toR.append inner)) genesis).1.registryIndexable
        aligned inc ((unit.trans (mono (Nat.zero_le _)))) previous current
        (ratio toR (inner.append uReach) (fun unset =>
          Nat.lt_of_le_of_lt (fork_le_of_chainSteps inner.chainSteps) (uFlag unset)) (by
          have := UInt64.lt_iff_toNat_lt.mp crossing
          omega))
      -- The new epoch starts at `u'`, after the run to `u` and the slot.
      let toNext := (toR.append inner).snoc (.slot boundary)
      have middleOk := balanceEvents_append toR inner high beforeOk duringOk
      have nextOk : toNext.balanceEvents high = .ok (before ++ during ++ added) := by
        simp [toNext, Run.balanceEvents, middleOk, addedOk, uEpoch, pure, Except.pure, bind,
          Except.bind]
      have nextIndex : index u' = index r + 1 := by
        simp only [index]
        have := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps toR.chainSteps)
        omega
      have nextIssued : sourceCredits .rewards (before ++ during ++ added) +
          sourceCredits .sync (before ++ during ++ added) ≤
            ∑ s ∈ Finset.range (index r + 1), 2 * preset.epochIssuanceBeforeAltair (ceiling s) := by
        simp only [sourceCredits_append, Finset.sum_range_succ]
        simp only [issued] at issuance
        omega
      have nextOthers := others toNext lFlag lWithin lEpoch _ nextOk
      have nextFunding := fundingCredit_sum (before ++ during ++ added)
      have fundingSplit : ((before ++ during ++ added).map fundingCredit).sum =
          ((before ++ during).map fundingCredit).sum + (added.map fundingCredit).sum := by
        rw [List.map_append, List.sum_append]
      have bound := total (index r + 1)
      have funded := funding_le_ceiling shared toNext genesis gloas lFlag lWithin lDelays delay
        high lEpoch _ nextOk (start := start) (by omega)
      have uFunded := funding_le_ceiling shared (toR.append inner) genesis gloas uFlag uWithin
        uDelays delay high uEpoch _ middleOk
        (start := start) (by omega)
      have previousNext := previousStake_le_ceiling (shared.append (toR.append inner)) genesis
        boundary crossing uElectra gloas lFlag
        ((toR.append inner).pqUncrossed_suffix lWithin)
        (shared.not_legacyKeyCollision_append (toR.append inner) keys uWithin)
        uDelays delay addedOk
      have currentNext := activeEffective_le_funded u'
        (run_justified_separated (shared.append toNext) genesis).1.registryIndexable
        ((shared.append toNext).pubkeysDistinct_of_keys genesis
          (shared.not_legacyKeyCollision_append toNext keys lWithin))
      have epochNext : (getCurrentEpoch u'.state).toNat - (getCurrentEpoch v.state).toNat =
          index r + 1 := nextIndex
      have epochHere : (getCurrentEpoch u.state).toNat - (getCurrentEpoch v.state).toNat =
          index r := by
        simp only [index]
        omega
      rw [epochNext] at funded
      rw [epochHere] at uFunded
      have churnNext : (index r + 1) * depositCapFor config gloas =
          index r * depositCapFor config gloas + depositCapFor config gloas := Nat.succ_mul _ _
      refine ⟨u', toNext, .nil, before ++ during ++ added, [],
        congrArg (fun p => p.snoc (.slot boundary)) split, nextOk, rfl, rfl, ?_, ?_, ?_⟩
      · simp only [currentStake, nextIndex]
        omega
      · simp only [previousStake, nextIndex]
        omega
      · simpa only [issued, nextIndex] using nextIssued
  exact key tail .nil flag endEpoch (Nat.le_refl _)

/-- The effective balances active in an epoch sum the same at two states of one epoch of a run.

The epoch is at most the epoch of the first state. -/
theorem activeStake_eq_of_same_epoch {r y : ForkedBeaconState preset}
    (inner : Run config checks r y)
    (same : getCurrentEpoch y.state = getCurrentEpoch r.state) (epoch : Epoch)
    (low : epoch ≤ getCurrentEpoch r.state) :
    ∑ i ∈ (getActiveValidatorIndices y.state epoch).toFinset, effectiveAt y i.toNat =
      ∑ i ∈ (getActiveValidatorIndices r.state epoch).toFinset, effectiveAt r i.toNat := by
  have weights := run_same_epoch_effective inner same
  rw [(activeKept_of_chainSteps inner.chainSteps
      (inner.within_of_same_epoch same)).getActiveValidatorIndices_eq
    (UInt64.le_trans low (getCurrentEpoch_le_activityFixedEpoch _))]
  exact Finset.sum_congr rfl fun i member => weights i.toNat
    (lt_size_of_mem_getActiveValidatorIndices (List.mem_toFinset.mp member))

/-- Inside one epoch, a bound on the stakes active at the current and previous epochs stays. -/
theorem activeStake_same_epoch {r y : ForkedBeaconState preset}
    -- The run `inner` leads from `r` to `y`.
    (inner : Run config checks r y)
    -- The state `r` is at Electra or later, though the bound does not need it.
    (_electra : .pectra ≤ r.fork)
    -- The run stays inside the epoch of `r`.
    (same : getCurrentEpoch y.state = getCurrentEpoch r.state) {bound : Nat}
    -- The keys active at the current epoch of `r` weigh at most `bound`.
    (current : (∑ i ∈ (getActiveValidatorIndices r.state (getCurrentEpoch r.state)).toFinset,
      effectiveAt r i.toNat) ≤ bound)
    -- The keys active at the previous epoch of `r` weigh at most `bound`.
    (previous : (∑ i ∈ (getActiveValidatorIndices r.state (getPreviousEpoch r.state)).toFinset,
      effectiveAt r i.toNat) ≤ bound) :
    -- The keys active at the current epoch of `y` weigh at most `bound`.
    (∑ i ∈ (getActiveValidatorIndices y.state (getCurrentEpoch y.state)).toFinset,
      effectiveAt y i.toNat) ≤ bound ∧
    -- So do the keys active at the previous epoch of `y`.
    (∑ i ∈ (getActiveValidatorIndices y.state (getPreviousEpoch y.state)).toFinset,
      effectiveAt y i.toNat) ≤ bound := by
  have previousSame : getPreviousEpoch y.state = getPreviousEpoch r.state := by
    simp only [getPreviousEpoch, same]
  rw [same, activeStake_eq_of_same_epoch inner same _ (UInt64.le_refl _), previousSame,
    activeStake_eq_of_same_epoch inner same _ (getPreviousEpoch_le _)]
  exact ⟨current, previous⟩

/-- From Electra, the ceiling `T_plus` does not decrease from one epoch to the next.

This holds with or without the Gloas flag. -/
theorem ceilingAtWith_mono {x : ForkedBeaconState preset} (electra : .pectra ≤ x.fork)
    (gloas : Bool) (high : Nat) : Monotone (stakeCeilingAtWith config gloas x high) := by
  have notBefore : ¬ x.fork < .pectra := Nat.not_lt_of_ge electra
  have zero : preElectraEpochs config x high = 0 := by simp [preElectraEpochs, notBefore]
  refine monotone_nat_of_le_succ fun t => ?_
  simp only [stakeCeilingAtWith, stakeCeilingWith, zero, Nat.lt_irrefl, false_and, ↓reduceIte]
  omega

/-- From Electra, the ceiling `T_plus` does not decrease from one epoch to the next. -/
theorem ceilingAt_mono {x : ForkedBeaconState preset} (electra : .pectra ≤ x.fork)
    (high : Nat) : Monotone (stakeCeilingAt config x high) :=
  ceilingAtWith_mono electra false high

/-- From an Electra start `x`, the stake active at each state of a branch is at most `T_plus`. -/
theorem activeStake_prefix_witnessOn {g x y : ForkedBeaconState preset}
    -- The run `shared` leads from `g` to the start `x`.
    (shared : Run config checks g x)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The branch `tail` leads from `x` to `y`.
    (tail : Run config checks x y)
    -- The start `x` is at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- The flag `gloas` makes the deposit cap cover the Gloas churn cap; unset, `y` is before Gloas.
    (gloas : Bool) (flag : gloas = false → y.fork < .glamsterdam)
    (within : PqUncrossed x.fork y.fork) (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    (delays : .pq ≤ y.fork → config.WithdrawalDelaysOrdered)
    -- The epoch of `y` is at most `high + 1`.
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The guard of the branch, read at `x` with the flag `gloas`, holds through `high + 1`.
    (guard : aprioriGuardAtWith config gloas x high)
    -- Each largest effective balance of the preset is a whole number of increments.
    (maxAligned : MaxEffectiveBalancesAligned preset)
    -- The ceiling `T_plus` of the first epoch is at least one effective balance increment.
    (unit : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ stakeCeilingAtWith config gloas x high 0)
    -- The credits other than rewards and sync credits fit the whistleblower allowance `Omega`.
    (others : ∀ {u : ForkedBeaconState preset} (head : Run config checks x u),
      -- It applies when `u` is before Gloas unless `gloas` is set, on the same side of PQ as `x`.
      (gloas = false → u.fork < .glamsterdam) → PqUncrossed x.fork u.fork →
        -- It applies at an epoch at most `high + 1`.
        (getCurrentEpoch u.state).toNat ≤ high + 1 →
        -- The funding credits of `head` other than rewards and sync credits sum to at most `Omega`.
        ∀ found, head.balanceEvents high = .ok found → (found.map otherCredit).sum ≤
          whistleblowerAllowanceWith preset config gloas (referenceCount x)
            (scheduledActivationCount x) (unassignedPreStake x) (fundingCarry x)
            (exitedSlashableCount x)
            (driftHorizon x high) (preElectraEpochs config x high))
    -- The floor is read only at earlier states of the branch, so a strong induction can supply it.
    --
    -- Each earlier state from `x` to `y` has a total active balance at least the floor `T_minus`.
    (floor : ∀ {u : ForkedBeaconState preset}, Run config checks x u → Run config checks u y →
      -- The state `u` is before Gloas unless `gloas` is set.
      (gloas = false → u.fork < .glamsterdam) →
      -- The epoch of `u` is less than the epoch of `y`.
      (getCurrentEpoch u.state).toNat < (getCurrentEpoch y.state).toNat → ∀ total,
        -- Then `T_minus` at the epoch of `u` is at most its total active balance.
        getTotalActiveBalance u.state = .ok total →
        stakeFloorAtWith config gloas x high
          ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat) ≤ total.toNat) :
    -- Some state `r` splits the branch into a run `pre` to `r` and a run `inner` from `r`.
    ∃ (r : ForkedBeaconState preset) (pre : Run config checks x r)
      (inner : Run config checks r y) (before during : List (BalanceEvent preset)),
      tail = pre.append inner ∧
      -- Up to the epoch `high + 1`, the run `pre` records `before` and `inner` records `during`.
      pre.balanceEvents high = .ok before ∧ inner.balanceEvents high = .ok during ∧
      -- The state `y` is in the epoch of `r`.
      getCurrentEpoch y.state = getCurrentEpoch r.state ∧
      -- The keys active at the epoch of `r` weigh at most `T_plus` at that epoch.
      (∑ i ∈ (getActiveValidatorIndices r.state (getCurrentEpoch r.state)).toFinset,
        effectiveAt r i.toNat) ≤ stakeCeilingAtWith config gloas x high
          ((getCurrentEpoch r.state).toNat - (getCurrentEpoch x.state).toNat) ∧
      -- The keys active at the previous epoch of `r` weigh at most the same `T_plus`.
      (∑ i ∈ (getActiveValidatorIndices r.state (getPreviousEpoch r.state)).toFinset,
        effectiveAt r i.toNat) ≤ stakeCeilingAtWith config gloas x high
          ((getCurrentEpoch r.state).toNat - (getCurrentEpoch x.state).toNat) ∧
      -- The reward and sync credits of `pre` are at most twice the envelopes of earlier `T_plus`.
      sourceCredits .rewards before + sourceCredits .sync before ≤
        ∑ s ∈ Finset.range ((getCurrentEpoch r.state).toNat - (getCurrentEpoch x.state).toNat),
          2 * preset.epochIssuanceBeforeAltair (stakeCeilingAtWith config gloas x high s) := by
  have notBefore : ¬ x.fork < .pectra := Nat.not_lt_of_ge electra
  have zero : preElectraEpochs config x high = 0 := by simp [preElectraEpochs, notBefore]
  obtain ⟨inc, -, -, -, -, -, -, -, -, delay, -, -, ratioGuard, -⟩ := guard
  rw [zero] at ratioGuard
  have grows (t : Nat) : stakeCeilingAtWith config gloas x high t +
      2 * preset.epochIssuanceBeforeAltair (stakeCeilingAtWith config gloas x high t) +
      depositCapFor config gloas ≤ stakeCeilingAtWith config gloas x high (t + 1) := by
    simp [stakeCeilingAtWith, stakeCeilingWith, zero]
  have base : fundedStake x + previousOnlyStake x + fundingCarry x +
      whistleblowerAllowanceWith preset config gloas (referenceCount x)
          (scheduledActivationCount x) (unassignedPreStake x)
        (fundingCarry x) (exitedSlashableCount x) (driftHorizon x high) 0 ≤
      stakeCeilingAtWith config gloas x high 0 := by
    simp only [stakeCeilingAtWith, stakeCeilingWith, zero, Nat.lt_irrefl, ↓reduceIte,
      Nat.le_refl]
  refine apriori_prefix_witness shared genesis tail electra gloas flag within keys delays delay
    maxAligned inc
    high endEpoch (stakeCeilingAtWith config gloas x high) (Nat.le_refl _) base grows unit
    (fun head early headPq within found ok => by
      simpa only [zero] using others head early headPq within found ok)
    fun {u} head reach uEarly within total ok => by
      have ratio := ratioGuard ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat)
        (Nat.zero_le _) (by unfold driftHorizon; omega)
      have lower := floor head reach uEarly within total ok
      simp only [stakeCeilingAtWith, stakeFloorAtWith, zero] at lower ⊢
      omega

/-- From an Electra start `x`, the stake active at each state of a branch is at most `T_plus`. -/
theorem activeStake_prefix_witness {g x y : ForkedBeaconState preset}
    -- The run `shared` leads from `g` to the start `x`.
    (shared : Run config checks g x)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The branch `tail` leads from `x` to `y`.
    (tail : Run config checks x y)
    -- The start `x` is at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- The flag `gloas` makes the deposit cap cover the Gloas churn cap; unset, `y` is before Gloas.
    (gloas : Bool) (flag : gloas = false → y.fork < .glamsterdam)
    (within : PqUncrossed x.fork y.fork) (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    (delays : .pq ≤ y.fork → config.WithdrawalDelaysOrdered)
    -- The epoch of `y` is at most `high + 1`.
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The guard of the branch, read at `x` with the flag `gloas`, holds through `high + 1`.
    (guard : aprioriGuardAtWith config gloas x high)
    -- Each largest effective balance of the preset is a whole number of increments.
    (maxAligned : MaxEffectiveBalancesAligned preset)
    -- The ceiling `T_plus` of the first epoch is at least one effective balance increment.
    (unit : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ stakeCeilingAtWith config gloas x high 0)
    -- The credits other than rewards and sync credits fit the whistleblower allowance `Omega`.
    (others : ∀ {u : ForkedBeaconState preset} (head : Run config checks x u),
      -- It applies when `u` is before Gloas unless `gloas` is set, on the same side of PQ as `x`.
      (gloas = false → u.fork < .glamsterdam) → PqUncrossed x.fork u.fork →
        -- It applies at an epoch at most `high + 1`.
        (getCurrentEpoch u.state).toNat ≤ high + 1 →
        -- The funding credits of `head` other than rewards and sync credits sum to at most `Omega`.
        ∀ found, head.balanceEvents high = .ok found → (found.map otherCredit).sum ≤
          whistleblowerAllowanceWith preset config gloas (referenceCount x)
            (scheduledActivationCount x) (unassignedPreStake x) (fundingCarry x)
            (exitedSlashableCount x)
            (driftHorizon x high) (preElectraEpochs config x high))
    -- The floor `T_minus` is at most the total active balance at each earlier state from `x`.
    (floor : ∀ {u : ForkedBeaconState preset}, Run config checks x u →
      -- The state `u` is before Gloas unless `gloas` is set.
      (gloas = false → u.fork < .glamsterdam) →
      -- The epoch of `u` is less than the epoch of `y`.
      (getCurrentEpoch u.state).toNat < (getCurrentEpoch y.state).toNat → ∀ total,
        -- Then `T_minus` at the epoch of `u` is at most its total active balance.
        getTotalActiveBalance u.state = .ok total →
        stakeFloorAtWith config gloas x high
          ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat) ≤ total.toNat) :
    -- Some state `r` splits the branch into a run `pre` to `r` and a run `inner` from `r`.
    ∃ (r : ForkedBeaconState preset) (pre : Run config checks x r)
      (inner : Run config checks r y) (before during : List (BalanceEvent preset)),
      tail = pre.append inner ∧
      -- Up to the epoch `high + 1`, the run `pre` records `before` and `inner` records `during`.
      pre.balanceEvents high = .ok before ∧ inner.balanceEvents high = .ok during ∧
      -- The state `y` is in the epoch of `r`.
      getCurrentEpoch y.state = getCurrentEpoch r.state ∧
      -- The keys active at the epoch of `r` weigh at most `T_plus` at that epoch.
      (∑ i ∈ (getActiveValidatorIndices r.state (getCurrentEpoch r.state)).toFinset,
        effectiveAt r i.toNat) ≤ stakeCeilingAtWith config gloas x high
          ((getCurrentEpoch r.state).toNat - (getCurrentEpoch x.state).toNat) ∧
      -- The keys active at the previous epoch of `r` weigh at most the same `T_plus`.
      (∑ i ∈ (getActiveValidatorIndices r.state (getPreviousEpoch r.state)).toFinset,
        effectiveAt r i.toNat) ≤ stakeCeilingAtWith config gloas x high
          ((getCurrentEpoch r.state).toNat - (getCurrentEpoch x.state).toNat) ∧
      -- The reward and sync credits of `pre` are at most twice the envelopes of earlier `T_plus`.
      sourceCredits .rewards before + sourceCredits .sync before ≤
        ∑ s ∈ Finset.range ((getCurrentEpoch r.state).toNat - (getCurrentEpoch x.state).toNat),
          2 * preset.epochIssuanceBeforeAltair (stakeCeilingAtWith config gloas x high s) :=
  activeStake_prefix_witnessOn shared genesis tail electra gloas flag within keys delays high
    endEpoch guard maxAligned unit others (fun head _ => floor head)

/-- From an Electra start `x`, the stake active at the end of a branch is at most `T_plus`. -/
theorem activeStake_le_ceilingOn {g x y : ForkedBeaconState preset}
    -- The run `shared` leads from `g` to `x`.
    (shared : Run config checks g x)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The branch `tail` leads from `x` to `y`.
    (tail : Run config checks x y)
    -- The start `x` is at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- Without the Gloas flag, the branch ends before Gloas.
    (gloas : Bool) (flag : gloas = false → y.fork < .glamsterdam)
    (within : PqUncrossed x.fork y.fork) (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    (delays : .pq ≤ y.fork → config.WithdrawalDelaysOrdered)
    -- The branch ends at an epoch of at most `high + 1`.
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The guard of the branch holds, read at `x`.
    (guard : aprioriGuardAtWith config gloas x high)
    -- Each largest effective balance of the preset is a whole number of increments.
    (maxAligned : MaxEffectiveBalancesAligned preset)
    -- The first ceiling is at least one increment.
    (unit : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ stakeCeilingAtWith config gloas x high 0)
    -- The credits other than rewards and sync credits fit the whistleblower allowance `Omega`.
    (others : ∀ {u : ForkedBeaconState preset} (head : Run config checks x u),
      (gloas = false → u.fork < .glamsterdam) → PqUncrossed x.fork u.fork →
        (getCurrentEpoch u.state).toNat ≤ high + 1 →
        ∀ found, head.balanceEvents high = .ok found → (found.map otherCredit).sum ≤
          whistleblowerAllowanceWith preset config gloas (referenceCount x)
            (scheduledActivationCount x) (unassignedPreStake x) (fundingCarry x)
            (exitedSlashableCount x)
            (driftHorizon x high) (preElectraEpochs config x high))
    -- The floor `T_minus` bounds the total active balance below, read at earlier branch states.
    (floor : ∀ {u : ForkedBeaconState preset}, Run config checks x u → Run config checks u y →
      (gloas = false → u.fork < .glamsterdam) →
      (getCurrentEpoch u.state).toNat < (getCurrentEpoch y.state).toNat → ∀ total,
        getTotalActiveBalance u.state = .ok total →
        stakeFloorAtWith config gloas x high
          ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat) ≤ total.toNat) :
    -- The keys active at the current epoch of `y` weigh at most `T_plus` of that epoch.
    ∑ i ∈ (getActiveValidatorIndices y.state (getCurrentEpoch y.state)).toFinset,
        effectiveAt y i.toNat ≤
      stakeCeilingAtWith config gloas x high
        ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) ∧
    -- So do the keys active at the previous epoch of `y`.
    ∑ i ∈ (getActiveValidatorIndices y.state (getPreviousEpoch y.state)).toFinset,
        effectiveAt y i.toNat ≤
      stakeCeilingAtWith config gloas x high
        ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) := by
  obtain ⟨r, pre, inner, _, _, _, _, _, same, current, previous, _⟩ :=
    activeStake_prefix_witnessOn shared genesis tail electra gloas flag within keys delays high
      endEpoch guard maxAligned unit others floor
  have rElectra : .pectra ≤ r.fork := Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps)
  simpa only [same] using activeStake_same_epoch inner rElectra same current previous

/-- From an Electra start `x`, the stake active at the end of a branch is at most `T_plus`. -/
theorem activeStake_le_ceiling {g x y : ForkedBeaconState preset}
    -- The run `shared` leads from `g` to `x`.
    (shared : Run config checks g x)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The branch `tail` leads from `x` to `y`.
    (tail : Run config checks x y)
    -- The start `x` is at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- Without the Gloas flag, the branch ends before Gloas.
    (gloas : Bool) (flag : gloas = false → y.fork < .glamsterdam)
    (within : PqUncrossed x.fork y.fork) (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    (delays : .pq ≤ y.fork → config.WithdrawalDelaysOrdered)
    -- The branch ends at an epoch of at most `high + 1`.
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The guard of the branch holds, read at `x`.
    (guard : aprioriGuardAtWith config gloas x high)
    -- Each largest effective balance of the preset is a whole number of increments.
    (maxAligned : MaxEffectiveBalancesAligned preset)
    -- The first ceiling is at least one increment.
    (unit : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ stakeCeilingAtWith config gloas x high 0)
    -- The credits other than rewards and sync credits fit the whistleblower allowance `Omega`.
    (others : ∀ {u : ForkedBeaconState preset} (head : Run config checks x u),
      (gloas = false → u.fork < .glamsterdam) → PqUncrossed x.fork u.fork →
        (getCurrentEpoch u.state).toNat ≤ high + 1 →
        ∀ found, head.balanceEvents high = .ok found → (found.map otherCredit).sum ≤
          whistleblowerAllowanceWith preset config gloas (referenceCount x)
            (scheduledActivationCount x) (unassignedPreStake x) (fundingCarry x)
            (exitedSlashableCount x)
            (driftHorizon x high) (preElectraEpochs config x high))
    -- The floor `T_minus` bounds the total active balance below, at each earlier epoch.
    (floor : ∀ {u : ForkedBeaconState preset}, Run config checks x u →
      (gloas = false → u.fork < .glamsterdam) →
      (getCurrentEpoch u.state).toNat < (getCurrentEpoch y.state).toNat → ∀ total,
        getTotalActiveBalance u.state = .ok total →
        stakeFloorAtWith config gloas x high
          ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat) ≤ total.toNat) :
    -- The keys active at the current epoch of `y` weigh at most `T_plus` of that epoch.
    ∑ i ∈ (getActiveValidatorIndices y.state (getCurrentEpoch y.state)).toFinset,
        effectiveAt y i.toNat ≤
      stakeCeilingAtWith config gloas x high
        ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) ∧
    -- So do the keys active at the previous epoch of `y`.
    ∑ i ∈ (getActiveValidatorIndices y.state (getPreviousEpoch y.state)).toFinset,
        effectiveAt y i.toNat ≤
      stakeCeilingAtWith config gloas x high
        ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) :=
  activeStake_le_ceilingOn shared genesis tail electra gloas flag within keys delays high endEpoch
    guard maxAligned unit others (fun head _ => floor head)

/-- The unassigned resource pot is exactly the stake `PreU`. -/
private theorem unassigned_resources_eq_pre (x : ForkedBeaconState preset) :
    -- Each validator with no activation epoch adds its effective or capped balance, the larger.
    (∑ i ∈ Finset.range x.state.validators.data.size,
      if (x.state.validators.data[i]?.map (·.activationEpoch)).getD FAR_FUTURE_EPOCH =
          FAR_FUTURE_EPOCH then
        ((x.state.validators.data[i]?).map fun v => max v.effectiveBalance.toNat
          (min (actualBalanceAt x i)
            (maxEffectiveBalanceAtFork preset x.fork v).toNat)).getD 0
      -- The sum is `PreU`, the pre-active stake of the validators with no assigned activation.
      else 0) = unassignedPreStake x := by
  unfold unassignedPreStake
  rw [funding_sum_zipIdx x.state.validators.data.toList (fun v i =>
    if v.activationEpoch == FAR_FUTURE_EPOCH then
      max (effectiveAt x i)
        (min (actualBalanceAt x i) (maxEffectiveBalanceAtFork preset x.fork v).toNat)
    else 0)]
  simp only [Array.length_toList, Array.getElem?_toList]
  apply Finset.sum_congr rfl
  intro i _
  cases found : x.state.validators.data[i]? with
  | none => simp
  | some v =>
    by_cases pending : v.activationEpoch = FAR_FUTURE_EPOCH <;>
      simp [found, pending, effectiveAt]

/-- At every state, `PreU` covers the validators of `Pre` with no assigned activation epoch. -/
theorem le_unassignedPreStake (x : ForkedBeaconState preset) :
    unassignedPreActiveStake x ≤ unassignedPreStake x := by
  unfold unassignedPreActiveStake unassignedPreStake
  apply List.sum_le_sum
  intro p _
  by_cases pending : p.1.activationEpoch = FAR_FUTURE_EPOCH
  · simp only [pending, beq_self_eq_true, Bool.and_true, ↓reduceIte]
    split
    · exact le_rfl
    · exact Nat.zero_le _
  · simp [pending]

/-- Along a run from genesis before PQ, `PreU` is `Pre` without assigned activation epochs.

The current epoch must be before the epoch sentinel. -/
theorem unassignedPreStake_eq_of_lt_pq {g x : ForkedBeaconState preset}
    (shared : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (early : x.fork < .pq) (finite : getCurrentEpoch x.state < FAR_FUTURE_EPOCH) :
    unassignedPreStake x = unassignedPreActiveStake x := by
  have order := shared.activationExitOrder genesis early
  unfold unassignedPreStake unassignedPreActiveStake
  congr 1
  apply List.map_congr_left
  intro p member
  obtain ⟨v, i⟩ := p
  have held : v ∈ x.state.validators.data :=
    Array.mem_toList_iff.mp
      (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp member))
  by_cases pending : v.activationEpoch = FAR_FUTURE_EPOCH
  · have exit : v.exitEpoch = FAR_FUTURE_EPOCH := by
      have ordered := UInt64.le_iff_toNat_le.mp (order v held)
      have limit := v.exitEpoch.toNat_lt
      apply UInt64.toNat_inj.mp
      rw [pending] at ordered
      change v.exitEpoch.toNat = 18446744073709551615
      change 18446744073709551615 ≤ v.exitEpoch.toNat at ordered
      omega
    have inactive : isActiveValidator v (getCurrentEpoch x.state) = false := by
      have lower := UInt64.lt_iff_toNat_lt.mp finite
      simp only [isActiveValidator, pending, exit, UInt64.le_iff_toNat_le,
        UInt64.lt_iff_toNat_lt, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      left
      omega
    simp [pending, exit, inactive, finite]
  · simp [pending]

/-- Newly assigned candidates are paid from three sources. -/
private theorem unassigned_assignment_budget {g x u : ForkedBeaconState preset}
    -- The run `shared` leads from `g` to `x`.
    (shared : Run config checks g x)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The run `head` leads from `x` to `u`.
    (head : Run config checks x u)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The state `x` is at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- Without the Gloas flag, `u` is before Gloas.
    (gloas : Bool) (flag : gloas = false → u.fork < .glamsterdam)
    (delay : .pq ≤ u.fork → config.WithdrawalDelayPositive) :
    -- Take the largest effective balance times the keys assigned at `u` but not at `x`.
    preset.MAX_EFFECTIVE_BALANCE.toNat *
      ((Finset.range u.state.validators.data.size).filter fun i =>
        (x.state.validators.data[i]?.map (·.activationEpoch)).getD FAR_FUTURE_EPOCH =
            FAR_FUTURE_EPOCH ∧
          (u.state.validators.data[i]?.map (·.activationEpoch)).getD FAR_FUTURE_EPOCH ≠
            FAR_FUTURE_EPOCH ∧
          ((u.state.validators.data[i]?).all fun v =>
            decide (v.activationEpoch ≤ v.exitEpoch) || v.slashed) = true).card ≤
      -- It is at most `PreU`, the deposit carry and one deposit cap per epoch from `x` to `u`.
      unassignedPreStake x + fundingCarry x +
        depositCapFor config gloas *
          ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat + 1) := by
  have bound := shared.unassigned_assignment_resources genesis head caps aligned electra gloas flag
    delay
  dsimp only at bound
  change _ ≤ _ at bound
  have initial := unassigned_resources_eq_pre x
  dsimp only [actualBalanceAt] at initial
  rw [initial] at bound
  simp only [fundingCarry, electra, ↓reduceDIte, not_not] at bound ⊢
  omega

/-- Dividing the shared assignment budget by MEB bounds newly assigned keys. -/
theorem unassigned_assignment_count {g x u : ForkedBeaconState preset}
    -- The run `shared` leads from `g` to `x`.
    (shared : Run config checks g x)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The run `head` leads from `x` to `u`.
    (head : Run config checks x u)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The state `x` is at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- Without the Gloas flag, `u` is before Gloas.
    (gloas : Bool) (flag : gloas = false → u.fork < .glamsterdam)
    -- The current epoch of `x` is before the sentinel `FAR_FUTURE_EPOCH`.
    (delay : .pq ≤ u.fork → config.WithdrawalDelayPositive)
    -- The largest effective balance before Electra is positive.
    (positive : 0 < preset.MAX_EFFECTIVE_BALANCE.toNat) :
    -- Count the keys that have an activation epoch at `u` but not at `x`.
    ((Finset.range u.state.validators.data.size).filter fun i =>
      (x.state.validators.data[i]?.map (·.activationEpoch)).getD FAR_FUTURE_EPOCH =
          FAR_FUTURE_EPOCH ∧
        (u.state.validators.data[i]?.map (·.activationEpoch)).getD FAR_FUTURE_EPOCH ≠
          FAR_FUTURE_EPOCH ∧
        ((u.state.validators.data[i]?).all fun v =>
          decide (v.activationEpoch ≤ v.exitEpoch) || v.slashed) = true).card ≤
      -- They are at most the shared budget divided by the largest effective balance.
      (unassignedPreStake x + fundingCarry x +
        depositCapFor config gloas *
          ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat + 1)) /
        preset.MAX_EFFECTIVE_BALANCE.toNat := by
  apply (Nat.le_div_iff_mul_le positive).mpr
  rw [Nat.mul_comm]
  exact unassigned_assignment_budget shared genesis head caps aligned electra gloas flag delay

/-- Initial active and scheduled keys plus the assignment budget cover window assignments.

It counts only the keys at `u` that do not exit before they activate, or are slashed.

The flag must be set when the window reaches Gloas.

The deposit cap then also covers the activation cap of Gloas.

The keys active at `x` are bounded by the reference count, since their BLS keys are distinct.

It assumes that no two keys of the run to `x` derive one legacy key at the upgrade to PQ.

At PQ the withdrawal delay must be positive. -/
theorem windowAssignments_le_budget {g x u : ForkedBeaconState preset}
    -- The run `shared` leads from `g` to `x`.
    (shared : Run config checks g x)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The run `head` leads from `x` to `u`.
    (head : Run config checks x u)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The state `x` is at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- Set when the window reaches Gloas, the flag makes the deposit cap cover its activation cap.
    (gloas : Bool) (flag : gloas = false → u.fork < .glamsterdam)
    -- The current epoch of `x` is before the sentinel `FAR_FUTURE_EPOCH`.
    (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    (delay : .pq ≤ u.fork → config.WithdrawalDelayPositive)
    -- The largest effective balance before Electra is positive.
    (positive : 0 < preset.MAX_EFFECTIVE_BALANCE.toNat) :
    -- Count the keys assigned at `u` that are unassigned, not exited or absent at `x`.
    ((Finset.range u.state.validators.data.size).filter fun i =>
      (u.state.validators.data[i]?).any (fun v => v.activationEpoch != FAR_FUTURE_EPOCH &&
          (decide (v.activationEpoch ≤ v.exitEpoch) || v.slashed)) &&
        (x.state.validators.data[i]?).all fun w => w.activationEpoch == FAR_FUTURE_EPOCH ||
          decide (getCurrentEpoch x.state < w.exitEpoch)).card ≤
      -- They are at most the active and the scheduled keys of `x`, plus the assignment budget.
      referenceCount x + scheduledActivationCount x +
        (unassignedPreStake x + fundingCarry x +
          depositCapFor config gloas *
            ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat + 1)) /
          preset.MAX_EFFECTIVE_BALANCE.toNat := by
  exact (head.windowAssignments_le_initial_add_new
      fun v => decide (v.activationEpoch ≤ v.exitEpoch) || v.slashed).trans
    (Nat.add_le_add (Nat.add_le_add_right (activeCount_le_refCount shared genesis keys) _)
      (unassigned_assignment_count shared genesis head caps aligned electra gloas flag delay
        positive))

/-- Before PQ, the window assignments that activate no later than they exit, or slashed, are all. -/
theorem _root_.EthLib.Consensus.Run.windowAssignments_ordered_eq
    {g x y : ForkedBeaconState preset} (run : Run config checks g y)
    (genesis : Genesis (config := config) (checks := checks) g) (beforePq : y.fork < .pq) :
    ((Finset.range y.state.validators.data.size).filter fun i =>
      (y.state.validators.data[i]?).any (fun v => v.activationEpoch != FAR_FUTURE_EPOCH &&
          (decide (v.activationEpoch ≤ v.exitEpoch) || v.slashed)) &&
        (x.state.validators.data[i]?).all fun v => v.activationEpoch == FAR_FUTURE_EPOCH ||
          decide (getCurrentEpoch x.state < v.exitEpoch)) =
      (Finset.range y.state.validators.data.size).filter fun i =>
        (y.state.validators.data[i]?).any (·.activationEpoch != FAR_FUTURE_EPOCH) &&
          (x.state.validators.data[i]?).all fun v => v.activationEpoch == FAR_FUTURE_EPOCH ||
            decide (getCurrentEpoch x.state < v.exitEpoch) := by
  have ordered := run.activationExitOrder genesis beforePq
  apply Finset.filter_congr
  intro i _
  cases found : y.state.validators.data[i]? with
  | none => simp
  | some v => simp [ordered v (Array.mem_of_getElem? found)]

/-- A newly slashed assigned key is a window assignment or an initially slashable exited key. -/
private theorem newly_slashed_initial_classification {g x y : ForkedBeaconState preset}
    -- The run `shared` leads from `g` to `x`.
    (shared : Run config checks g x)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The run `tail` leads from `x` to `y`.
    (tail : Run config checks x y)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Position `i` of `y` holds the validator `w`.
    (i : Nat) (w : Validator) (after : y.state.validators.data[i]? = some w)
    -- The key is not slashed at `x`, or absent there.
    (initialFlag : (x.state.validators.data[i]?.map (·.slashed)).getD false = false)
    -- The key is slashed at `y`.
    (slashed : w.slashed = true) :
    -- It is a window assignment: assigned at `y`, and unassigned, not exited or absent at `x`.
    ((y.state.validators.data[i]?).any (·.activationEpoch != FAR_FUTURE_EPOCH) &&
      (x.state.validators.data[i]?).all fun v => v.activationEpoch == FAR_FUTURE_EPOCH ||
        decide (getCurrentEpoch x.state < v.exitEpoch)) = true ∨
    -- Or it is a validator `v` at `x` that is not slashed there.
    ∃ v, x.state.validators.data[i]? = some v ∧ v.slashed = false ∧
      -- That validator has exited at `x` and is not yet withdrawable.
      v.exitEpoch ≤ getCurrentEpoch x.state ∧ getCurrentEpoch x.state < v.withdrawableEpoch := by
  have assigned := (shared.append tail).slashed_activation_assigned genesis i w after slashed
  cases before : x.state.validators.data[i]? with
  | none => exact .inl (by simp [after, assigned])
  | some v =>
    have unslashed : v.slashed = false := by simpa [before] using initialFlag
    by_cases exited : v.exitEpoch ≤ getCurrentEpoch x.state
    · exact .inr ⟨v, rfl, unslashed, exited,
        tail.newly_slashed_initial_exited_unwithdrawable caps
          i v w before after unslashed slashed exited⟩
    · have live := UInt64.not_le.mp exited
      exact .inl (by simp [after, assigned, live])

/-- The initially exited slashable keys are counted over their registry positions. -/
private theorem slashableInactiveCount_eq_card (x : ForkedBeaconState preset) :
    exitedSlashableCount x = ((Finset.range x.state.validators.data.size).filter fun i =>
      (x.state.validators.data[i]?).any fun v => !v.slashed &&
        decide (v.exitEpoch ≤ getCurrentEpoch x.state) &&
        decide (getCurrentEpoch x.state < v.withdrawableEpoch)).card := by
  let p := fun v : Validator => !v.slashed &&
    decide (v.exitEpoch ≤ getCurrentEpoch x.state) &&
    decide (getCurrentEpoch x.state < v.withdrawableEpoch)
  have count (l : List Validator) : l.countP p =
      (l.map fun v => if p v then 1 else 0).sum := by
    induction l with
    | nil => simp
    | cons v l ih => cases chosen : p v <;> simp [chosen, ih, Nat.add_comm]
  have mapped : (x.state.validators.data.toList.zipIdx.map fun (v, _i) =>
      if p v then 1 else 0) =
      x.state.validators.data.toList.map (fun v => if p v then 1 else 0) := by
    simpa only [List.map_map, Function.comp_def] using
      congrArg (List.map fun v => if p v then 1 else 0)
        (List.zipIdx_map_fst 0 x.state.validators.data.toList)
  rw [exitedSlashableCount, count, ← mapped,
    funding_sum_zipIdx x.state.validators.data.toList (fun v _ => if p v then 1 else 0),
    Array.length_toList, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases found : x.state.validators.data[i]? with
  | none => simp [Array.getElem?_toList, found]
  | some v => simp [Array.getElem?_toList, found, p]

/-- Newly slashed keys belong to the window assignments or to the initial exited cohort.

They are slashed at `y`, so the assignments may be counted with any test that a slashed key passes.
-/
theorem newly_slashed_count_le {g x y : ForkedBeaconState preset}
    -- The run `shared` leads from `g` to `x`.
    (shared : Run config checks g x)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The run `tail` leads from `x` to `y`.
    (tail : Run config checks x y)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset) :
    -- Count the keys slashed at `y` that are not slashed at `x`, or absent there.
    ((Finset.range y.state.validators.data.size).filter fun i =>
      !(x.state.validators.data[i]?.map (·.slashed)).getD false &&
        (y.state.validators.data[i]?.map (·.slashed)).getD false).card ≤
      -- They are at most the window assignments plus the unslashed exited keys of `x`.
      ((Finset.range y.state.validators.data.size).filter fun i =>
        (y.state.validators.data[i]?).any (fun v => v.activationEpoch != FAR_FUTURE_EPOCH &&
            (decide (v.activationEpoch ≤ v.exitEpoch) || v.slashed)) &&
          (x.state.validators.data[i]?).all fun v => v.activationEpoch == FAR_FUTURE_EPOCH ||
            decide (getCurrentEpoch x.state < v.exitEpoch)).card + exitedSlashableCount x := by
  rw [slashableInactiveCount_eq_card]
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro i member
  obtain ⟨inside, marked⟩ := Finset.mem_filter.mp member
  have flags : (x.state.validators.data[i]?.map (·.slashed)).getD false = false ∧
      (y.state.validators.data[i]?.map (·.slashed)).getD false = true := by
    simpa only [Bool.and_eq_true, Bool.not_eq_true'] using marked
  cases found : y.state.validators.data[i]? with
  | none => simp [found] at flags
  | some w =>
    have slashed : w.slashed = true := by simpa [found] using flags.2
    rcases newly_slashed_initial_classification shared genesis tail caps i w found flags.1
      slashed
        with assigned | ⟨v, before, unslashed, exited, withdrawn⟩
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨inside, ?_⟩)
      simpa [found, slashed] using assigned
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Array.getElem?_eq_some_iff.mp before).1,
          by simp [before, unslashed, exited, withdrawn]⟩)

/-- A delayed-slashing site keeps the withdrawal bound of a newly slashed run prefix. -/
private theorem newly_slashed_epoch_prefix {x m : ForkedBeaconState preset}
    -- The run `pre` leads from `x` to `m`.
    (pre : Run config checks x m)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The withdrawability delay of the config is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {s t : BeaconState preset m.fork}
    -- The epoch prefix starts after slot processing, which keeps the validator registry.
    (same : s.validators = m.state.validators)
    -- Justification, inactivity, rewards and registry updates lead from `s` to `t`.
    (trace : EpochTrace (EpochStage.action config checks)
      [.justification, .inactivity, .rewards, .registry] s t)
    -- The key sits at position `i`.
    (i : Nat) (v u w : Validator)
    -- At `x` it is `v`.
    (initial : x.state.validators.data[i]? = some v)
    -- At `m` it is `u`.
    (middle : m.state.validators.data[i]? = some u)
    -- At `t` it is `w`.
    (site : t.validators.data[i]? = some w)
    -- The key is not slashed at `x`.
    (unslashed : v.slashed = false)
    -- The key is slashed at `m`.
    (slashed : u.slashed = true) :
    -- At `t` the key is still slashed, with its exit epoch at `m`.
    w.slashed = true ∧
      w.exitEpoch = u.exitEpoch ∧
      -- Its withdrawable epoch is at least a slashings vector after the epoch of `x`.
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
        w.withdrawableEpoch.toNat := by
  have lower := pre.newly_slashed_withdrawableEpoch caps
    delay i v u initial middle unslashed slashed
  have located : s.validators.data[i]? = some u := by rwa [same]
  have kept := trace.slashed_withdrawableEpoch_mono i u w located site slashed lower.1
  exact ⟨kept.1, kept.2.1, lower.2.trans (UInt64.le_iff_toNat_le.mp kept.2.2)⟩

/-- A withdrawal bound excludes the delayed penalty throughout the short window. -/
private theorem newly_slashed_epoch_not_due (start epoch : Epoch) (w : Validator)
    (lower : start.toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
      w.withdrawableEpoch.toNat)
    (short : epoch.toNat < start.toNat +
      preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat -
        (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat) :
    ¬ SlashingPenaltyDue preset epoch w := by
  intro due
  have equal := congrArg UInt64.toNat due.2
  rw [UInt64.toNat_add] at equal
  have bounded := Nat.mod_le (epoch.toNat +
    (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat) (2 ^ 64)
  omega

/-- Per-key accounting retains gross routed debits and the high-water mark at its first slashing.

The high-water mark starts at the initial effective balance, independently of the allowance base. -/
structure FloorAccount where
  balance : Nat
  debt : Nat
  high : Nat
  slashedHigh : Option Nat

/-- An accounting trace classifies only the effects relevant to the per-key floor.

The event bridge supplies these cases from the actual replay and effective updates. -/
inductive FloorTrace (low base quotient : Nat) : FloorAccount → FloorAccount → Prop where
  | nil : FloorTrace low base quotient a a
  | credit : FloorTrace low base quotient a b → b.balance ≤ balance →
      FloorTrace low base quotient a { b with balance := balance }
  | debit : FloorTrace low base quotient a b → b.balance ≤ balance + debit →
      FloorTrace low base quotient a { b with balance := balance, debt := b.debt + debit }
  | sweep : FloorTrace low base quotient a b → max low b.high ≤ balance →
      FloorTrace low base quotient a { b with balance := balance }
  | update : FloorTrace low base quotient a b → effective ≤ b.balance →
      FloorTrace low base quotient a { b with high := max b.high effective }
  | slash : FloorTrace low base quotient a b → b.slashedHigh = none →
      b.balance ≤ balance + penalty → penalty ≤ base / quotient + (b.high - base) →
      FloorTrace low base quotient a { b with balance := balance, slashedHigh := some b.high }

/-- The delayed-slashing operation recorded by an epoch replay cannot debit a newly slashed key. -/
private theorem epoch_delayed_slashing_nondebit {x m n : ForkedBeaconState preset}
    -- The run `pre` from `x` to `m` gives the withdrawal bound, kept by the registry stage.
    (pre : Run config checks x m)
    -- The step `step` leads from `m` to `n`.
    (step : Step config checks m n)
    -- The step does not cross into PQ.
    (within : PqUncrossed m.fork n.fork)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The invariant holds at `m`.
    (holds : Invariant m.state)
    -- The withdrawability delay of the config is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {cached middle : BeaconState preset m.fork}
    -- The epoch steps before the payments lead from `cached` to `middle`.
    (processed : epochBeforePayments config checks cached = .ok middle)
    {recorded events : List (BalanceEvent preset)}
    -- Their balance replay ends at `middle` and records `recorded`.
    (epochReplay : epochBalanceReplay (config := config) (checks := checks) cached =
      .ok (middle, recorded))
    -- The step records `events`.
    (replayed : step.balanceEvents = .ok events)
    -- The events of the epoch replay are among them.
    (included : recorded ⊆ events)
    -- The key has the index `i`.
    (i : ValidatorIndex) (v u : Validator)
    -- At `x` it is `v`.
    (initial : x.state.validators.data[i.toNat]? = some v)
    -- At `m` it is `u`.
    (located : m.state.validators.data[i.toNat]? = some u)
    -- Slot processing leads from the state of `m` to `cached`.
    (cachedOk : processSlot m.state = .ok cached)
    -- If the key is slashed at `x`, its exit epoch is assigned.
    (assigned : v.slashed = true → v.exitEpoch ≠ FAR_FUTURE_EPOCH)
    -- The key is not slashed at `x`, and the epoch of `m` lies in the short window after `x`.
    (start : (v.slashed = false ∧
      (getCurrentEpoch m.state).toNat < (getCurrentEpoch x.state).toNat +
      preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat -
        (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat) ∨
      -- Or it is slashed at `x`, and its delayed penalty falls due after the epoch of `m`.
      (v.slashed = true ∧ (getCurrentEpoch m.state).toNat +
        (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat < v.withdrawableEpoch.toNat)) :
    -- Take a slashing event that the epoch replay records.
    ∀ event ∈ recorded, event.source = .slashings →
      -- It does not lower the balance of the key.
      actualBalanceAt event.before i.toNat ≤ actualBalanceAt event.after i.toNat ∧
        -- It keeps the registry.
        event.after.state.validators.data = event.before.state.validators.data := by
  have same : cached.validators = m.state.validators := by
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    rfl
  have sameEpoch : getCurrentEpoch cached = getCurrentEpoch m.state := by
    simp only [getCurrentEpoch, (frame_processSlot cachedOk).slot]
  obtain ⟨reset, deposited, ⟨⟨justified, scored, rewarded, registered, after, justifiedOk,
    scoredOk, rewardedOk, registeredOk, slashOk, _⟩, rewards, limit, rewardReplay, _⟩, _, _,
    shape⟩ := funding_epoch_site processed epochReplay
  have quiet := replayRewards_induction
    (fun pre => ∀ e ∈ pre.2, e.source ≠ .slashings)
    (fun held ok => by
      simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
      obtain ⟨_, _, _, _, rfl⟩ := ok
      intro e member
      rcases List.mem_append.mp member with old | added
      · exact held e old
      · simp only [List.mem_singleton] at added
        subst e
        simp)
    (fun penalty held ok => by
      simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
      obtain ⟨_, _, _, _, rfl⟩ := ok
      intro e member
      rcases List.mem_append.mp member with old | added
      · exact held e old
      · simp only [List.mem_singleton] at added
        subst e
        rcases penalty with rfl | rfl <;> simp)
    (by simp) rewardReplay
  -- The recorded operation starts at the endpoint of these four actual stages.
  have fixed : EpochTrace (EpochStage.action config checks)
      [.justification, .inactivity, .rewards, .registry] cached registered :=
    .cons (EpochStage.action_cases.mpr justifiedOk) <|
      .cons (EpochStage.action_cases.mpr scoredOk) <|
      .cons (EpochStage.action_cases.mpr rewardedOk) <|
      .cons (EpochStage.action_cases.mpr registeredOk) .nil
  have one := justifiedOk.validators_eq ⟨nofun, nofun, nofun⟩
  have two := scoredOk.validators_eq ⟨nofun, nofun, nofun⟩
  have three := (EpochStage.action_cases.mp
    (show EpochStage.action config checks .rewards scored = .ok rewarded from rewardedOk)
      ).validators_eq ⟨nofun, nofun, nofun⟩
  have atRegistry : rewarded.validators.data[i.toNat]? = some u := by
    rw [three, two, one, same]; exact located
  obtain ⟨w, found, sameValidator⟩ :=
    (processRegistryUpdates_kept registeredOk).1 i.toNat u atRegistry
  have slot : registered.slot = cached.slot := by
    refine fixed.transport (fun a b => b.slot = a.slot) (fun _ => rfl)
      (fun {a b c} (one : b.slot = a.slot) (two : c.slot = b.slot) => two.trans one) ?_
    intro k member a b computed
    have edge := EpochStage.action_cases.mp computed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact (edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩).2.2.2.2
    · exact (edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩).2.2.2.2
    · exact (frame_processRewardsAndPenalties edge).slot
    · exact (frame_processRegistryUpdates edge).slot
  have epoch : getCurrentEpoch registered = getCurrentEpoch m.state := by
    simpa only [getCurrentEpoch, slot] using sameEpoch
  let recordedSlash : BalanceEvent preset :=
    ⟨.slashings, ⟨m.fork, registered⟩, ⟨m.fork, after⟩, 0, limit⟩
  intro event member source
  have equal : event = recordedSlash := by
    rw [shape] at member
    simp only [List.mem_append, List.mem_singleton] at member
    rcases member with (reward | slash) | pending
    · exact False.elim (quiet event reward source)
    · exact slash
    · split at pending
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at pending
        rcases pending with rfl | rfl <;> cases source
      · simp at pending
  subst event
  refine ⟨?_, congrArg (·.data) (EpochStage.Edge.validators_eq
    (config := config) (checks := checks) (stage := .slashings) slashOk ⟨nofun, nofun, nofun⟩)⟩
  have sites :=
    step.balanceEvents_sites_any_fork
      within holds caps.compounding replayed recordedSlash
      (included member)
  cases slashed : u.slashed with
  | true =>
    rcases start with ⟨unslashed, short⟩ | ⟨vslashed, wait⟩
    · have kept := newly_slashed_epoch_prefix pre caps delay same fixed
        i.toNat v u w initial located found unslashed slashed
      exact sites.2.2.2.2.2.1 rfl i w found kept.1
        (newly_slashed_epoch_not_due (getCurrentEpoch x.state)
          (getCurrentEpoch registered) w kept.2.2 (by rwa [epoch]))
    · -- A key slashed at the start keeps its slash and its withdrawable epoch.
      obtain ⟨flag, -, lower⟩ := Run.slashed_withdrawableEpoch_mono_epoch pre caps cachedOk
        fixed i.toNat v w initial found vslashed (assigned vslashed)
      refine sites.2.2.2.2.2.1 rfl i w found flag ?_
      intro due
      have equal := congrArg UInt64.toNat due.2
      rw [UInt64.toNat_add] at equal
      have bounded := Nat.mod_le (((getCurrentEpoch registered).toNat +
        (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat)) (2 ^ 64)
      have lowered := UInt64.le_iff_toNat_le.mp lower
      rw [epoch] at equal bounded
      omega
  | false =>
    have atStart : slashedFlag registered i = .ok false := by
      simp [slashedFlag, getValidator, found, Except.map, sameValidator.2.2.2, slashed]
    have atEnd : slashedFlag after i = .ok false := by
      have same := EpochStage.Edge.validators_eq (config := config) (checks := checks)
        (stage := .slashings) slashOk ⟨nofun, nofun, nofun⟩
      simpa only [slashedFlag, getValidator, same] using atStart
    simpa [recordedSlash, atEnd] using sites.1 rfl i
      (Array.getElem?_eq_some_iff.mp located).1 atStart

/-- Slot dispatch reads the actual epoch prefix exposed by the slot replay. -/
private theorem slot_delayed_slashing_nondebit_general {x m n : ForkedBeaconState preset}
    -- The run `pre` leads from `x` to `m`.
    (pre : Run config checks x m)
    -- The slot, with its upgrades, leads from `m` to `n`.
    (ok : advanceSlotAcross config checks m = .ok n)
    -- The step does not cross into PQ.
    (within : PqUncrossed m.fork n.fork)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The invariant holds at `m`.
    (holds : Invariant m.state)
    -- The withdrawability delay of the config is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {events : List (BalanceEvent preset)}
    -- The slot records `events`.
    (replayed : (Step.slot ok).balanceEvents = .ok events)
    -- The key has the index `i`.
    (i : ValidatorIndex) (v u : Validator)
    -- At `x` it is `v`.
    (initial : x.state.validators.data[i.toNat]? = some v)
    -- At `m` it is `u`.
    (located : m.state.validators.data[i.toNat]? = some u)
    -- If the key is slashed at the start, its exit is assigned.
    (assigned : v.slashed = true → v.exitEpoch ≠ FAR_FUTURE_EPOCH)
    -- The key is unslashed at the start, and the slot is within the short window of its slash.
    (start : (v.slashed = false ∧
      (getCurrentEpoch m.state).toNat < (getCurrentEpoch x.state).toNat +
      preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat -
        (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat) ∨
      -- Or it is slashed at the start, and its penalty is not due in this epoch.
      (v.slashed = true ∧ (getCurrentEpoch m.state).toNat +
        (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat < v.withdrawableEpoch.toNat)) :
    -- Take a slashing event of the slot.
    ∀ event ∈ events, event.source = .slashings →
      -- It does not lower the balance of the key.
      actualBalanceAt event.before i.toNat ≤ actualBalanceAt event.after i.toNat ∧
        -- It keeps the registry.
        event.after.state.validators.data = event.before.state.validators.data := by
  intro event member source
  obtain ⟨advanced, cached, crossings, _, _, cachedOk, crossingOk, split⟩ :=
    Step.balanceEvents_slot_any_fork ok replayed
  rcases split with ⟨_, rfl⟩ |
    ⟨middle, _, _, recorded, recordedOk, _, _, _, _, _, _, _, shape, _, _, _, _, prefixOk⟩
  · have crossing := upgradeBalanceReplay_crossing crossingOk event member
    rw [crossing] at source
    cases source
  have included : event ∈ recorded := by
    rw [shape] at member
    rcases List.mem_append.mp member with recorded | crossing
    · exact recorded
    · have crossed := upgradeBalanceReplay_crossing crossingOk event crossing
      rw [crossed] at source
      cases source
  exact epoch_delayed_slashing_nondebit pre (.slot ok) within
    caps holds delay prefixOk recordedOk replayed
      (shape ▸ List.subset_append_left recorded crossings)
        i v u initial located cachedOk assigned start event included source

/-- Slot dispatch reads the actual epoch prefix exposed by the slot replay. -/
theorem slot_delayed_slashing_nondebit {x m n : ForkedBeaconState preset}
    -- The run `pre` leads from `x` to `m`.
    (pre : Run config checks x m)
    -- The slot, with its upgrades, leads from `m` to `n`.
    (ok : advanceSlotAcross config checks m = .ok n)
    -- The step does not cross into PQ.
    (within : PqUncrossed m.fork n.fork)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The invariant holds at `m`.
    (holds : Invariant m.state)
    -- The withdrawability delay of the config is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {events : List (BalanceEvent preset)}
    -- The slot records `events`.
    (replayed : (Step.slot ok).balanceEvents = .ok events)
    -- The key has the index `i`.
    (i : ValidatorIndex) (v u : Validator)
    -- At `x` it is `v`.
    (initial : x.state.validators.data[i.toNat]? = some v)
    -- At `m` it is `u`.
    (located : m.state.validators.data[i.toNat]? = some u)
    -- The key is not slashed at `x`.
    (unslashed : v.slashed = false)
    -- The epoch of `m` lies in the short window after the epoch of `x`.
    (short : (getCurrentEpoch m.state).toNat < (getCurrentEpoch x.state).toNat +
      preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat -
        (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat) :
    -- Take a slashing event of the slot.
    ∀ event ∈ events, event.source = .slashings →
      -- It does not lower the balance of the key.
      actualBalanceAt event.before i.toNat ≤ actualBalanceAt event.after i.toNat ∧
        -- It keeps the registry.
        event.after.state.validators.data = event.before.state.validators.data :=
  slot_delayed_slashing_nondebit_general pre ok within caps holds delay replayed i v u initial
    located (fun slashed => absurd slashed (by simp [unslashed])) (.inl ⟨unslashed, short⟩)

/-- Gross penalty accounting also retains the net debit of each sync event. -/
def floorPenaltyDebit (i : Nat) (event : BalanceEvent preset) : Nat :=
  penaltyDebit i event + if event.source = .sync then
    actualBalanceAt event.before i - actualBalanceAt event.after i else 0

/-- Count recorded false-to-true changes, not a flag equivalence across unrecorded gaps. -/
def floorSlash (i : Nat) (event : BalanceEvent preset) : Bool :=
  decide (event.source = .slashings) &&
    !(event.before.state.validators.data[i]?.map (·.slashed)).getD true &&
    (event.after.state.validators.data[i]?.map (·.slashed)).getD false

/-- A step with no new slashing at an index has no replay event newly slashing that index. -/
theorem slashing_step_count_le {config : Config} {checks : SignatureChecks}
    -- The step `step` leads from `x` to `y`.
    {x y : ForkedBeaconState preset} (step : Step config checks x y)
    -- The step does not cross into PQ.
    (within : PqUncrossed x.fork y.fork)
    -- The invariant holds at `x`.
    (holds : Invariant x.state)
    -- The least balance to activate is at most the cap of a compounding validator.
    (compounding : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- The step records `events`, and `i` is a position of the registry.
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events) (i : Nat) :
    -- Count the events that turn the key at `i` from unslashed to slashed.
    (events.countP fun e =>
      !(e.before.state.validators.data[i]?.map (·.slashed)).getD true &&
        (e.after.state.validators.data[i]?.map (·.slashed)).getD false) ≤
      -- They are at most one if the step turns it from unslashed to slashed, and none otherwise.
      if !(x.state.validators.data[i]?.map (·.slashed)).getD false &&
          (y.state.validators.data[i]?.map (·.slashed)).getD false then 1 else 0 := by
  have sites := step.balanceEvents_sites_any_fork
      within holds compounding replayed
  by_cases active : (!(x.state.validators.data[i]?.map (·.slashed)).getD false &&
      (y.state.validators.data[i]?.map (·.slashed)).getD false) = true
  · rw [ite_eq_left active]
    cases events with
    | nil => simp
    | cons e rest => exact (sites e (by simp)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i
  · rw [ite_eq_right active]
    apply Nat.le_zero.mpr
    apply List.countP_eq_zero.mpr
    intro e member marked
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, first, _, last, _⟩ := sites e member
    have flags : (!(e.before.state.validators.data[i]?.map (·.slashed)).getD true) = true ∧
        (e.after.state.validators.data[i]?.map (·.slashed)).getD false = true := by
      simpa only [Bool.and_eq_true] using marked
    cases after : e.after.state.validators.data[i]? with
    | none => simp [after] at flags
    | some v =>
      have slashed : v.slashed = true := by simpa [after] using flags.2
      obtain ⟨w, final, flag⟩ := last i v after slashed
      have start : (x.state.validators.data[i]?.map (·.slashed)).getD false = false := by
        cases before : x.state.validators.data[i]? with
        | none => simp
        | some u =>
          cases was : u.slashed with
          | false => simp [was]
          | true =>
            obtain ⟨z, atEvent, was'⟩ := first i u before was
            simp [atEvent, was'] at flags
      exact active (by simp [start, final, flag])

/-- M1's occurrence count and persistence bound the charge by the endpoint slashed flag. -/
theorem floorSlash_step_bound {x y : ForkedBeaconState preset}
    -- The step `step` leads from `x` to `y`.
    (step : Step config checks x y)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The step does not cross into PQ.
    (within : PqUncrossed x.fork y.fork)
    -- The invariant holds at `x`.
    (holds : Invariant x.state)
    -- The step records `events`.
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events)
    -- At `x` position `i` holds `v`.
    (i : Nat) (v w : Validator) (initial : x.state.validators.data[i]? = some v)
    -- At `y` it holds `w`.
    (final : y.state.validators.data[i]? = some w) :
    -- Count one if `v` is slashed, and one for each slash at `i` that the events record.
    (if v.slashed then 1 else 0) + events.countP (floorSlash i) ≤
      -- That is at most one if `w` is slashed, and zero otherwise.
      if w.slashed then 1 else 0 := by
  have filtered := List.countP_mono_left (l := events) (p := floorSlash i)
    (q := fun e => !(e.before.state.validators.data[i]?.map (·.slashed)).getD true &&
      (e.after.state.validators.data[i]?.map (·.slashed)).getD false)
    (by
      intro event _ marked
      simp only [floorSlash, Bool.and_eq_true] at marked
      simp only [Bool.and_eq_true]
      exact ⟨marked.1.2, marked.2⟩)
  have counted := filtered.trans (slashing_step_count_le step within holds
    caps.compounding replayed i)
  simp only [initial, final, Option.map_some, Option.getD_some] at counted
  cases first : v.slashed with
  | true =>
    obtain ⟨last, read, flag⟩ := step.slashedPersistence i v initial first
    have same := Option.some.inj (read.symm.trans final)
    subst last
    simpa [first, flag] using counted
  | false =>
    simpa [first] using counted

/-- The occurrence budget supplies the first-slash side condition at each recorded event. -/
private theorem FloorTrace.events_general {low base quotient : Nat} {a b : FloorAccount}
    -- The trace leads from the account `a` to the account `b` of the key with index `i`.
    (trace : FloorTrace low base quotient a b) (i : ValidatorIndex)
    (events : List (BalanceEvent preset))
    -- Each event starts at the balance of the key that the event before it ends with.
    (linked : events.IsChain (fun e e' =>
      actualBalanceAt e.after i.toNat = actualBalanceAt e'.before i.toNat))
    -- The balance of `b` is that of the key before the first event.
    (start : ∀ e ∈ events.head?, b.balance = actualBalanceAt e.before i.toNat)
    -- A slash recorded in `b` and the slashes of the events count at most one.
    (budget : (if b.slashedHigh.isSome then 1 else 0) + events.countP (floorSlash i.toNat) ≤ 1)
    -- Each event extends a matching trace to its end balance, charging debits and marking a slash.
    (classify : ∀ e ∈ events, ∀ c, FloorTrace low base quotient a c →
      c.balance = actualBalanceAt e.before i.toNat →
      c.high = b.high →
      (floorSlash i.toNat e = true → c.slashedHigh = none) →
      ∃ d, FloorTrace low base quotient a d ∧
        d.balance = actualBalanceAt e.after i.toNat ∧
        d.debt = c.debt + floorPenaltyDebit i.toNat e + floorPartialDebit i e ∧
        d.high = c.high ∧ d.slashedHigh =
          if floorSlash i.toNat e then some c.high else c.slashedHigh) :
    -- The trace reaches an account `last`.
    ∃ last, FloorTrace low base quotient a last ∧
      -- With no event, it is `b`.
      (events = [] → last = b) ∧
      -- Its balance is that of the key after the last event.
      (∀ e ∈ events.getLast?, last.balance = actualBalanceAt e.after i.toNat) ∧
      -- Its debt adds the penalty debits and the partial payments of the events to that of `b`.
      last.debt = b.debt + (events.map (floorPenaltyDebit i.toNat)).sum +
        (events.map (floorPartialDebit i)).sum ∧
      -- It keeps the high-water mark of `b`.
      last.high = b.high ∧
      -- Its slash count is that of `b` plus the slashes of the events.
      (if last.slashedHigh.isSome then 1 else 0) =
        (if b.slashedHigh.isSome then 1 else 0) + events.countP (floorSlash i.toNat) ∧
      -- A slash recorded along the events marks the high-water mark of the account before them.
      ∀ h, last.slashedHigh = some h → b.slashedHigh = some h ∨ h = b.high := by
  induction events generalizing b with
  | nil => exact ⟨b, trace, fun _ => rfl, by simp, by simp, rfl, by simp, fun h hh => .inl hh⟩
  | cons e rest ih =>
    have first (marked : floorSlash i.toNat e = true) : b.slashedHigh = none := by
      cases flag : b.slashedHigh with
      | none => rfl
      | some h => simp [marked, flag] at budget
    obtain ⟨c, next, balance, debt, high, flag⟩ :=
      classify e (by simp) b trace (start e (by simp)) rfl first
    have count : (if c.slashedHigh.isSome then 1 else 0) =
        (if b.slashedHigh.isSome then 1 else 0) +
          (if floorSlash i.toNat e then 1 else 0) := by
      by_cases marked : floorSlash i.toNat e = true
      · simp [flag, marked, first marked]
      · simp [flag, marked]
    have remaining : (if c.slashedHigh.isSome then 1 else 0) +
        rest.countP (floorSlash i.toNat) ≤ 1 := by
      rw [count]; simp only [List.countP_cons] at budget; omega
    obtain ⟨last, done, empty, finish, total, kept, used, marks⟩ := ih next linked.tail
      (fun e' member => balance.trans (linked.rel_head? member)) remaining
      (fun e' member d prior balance kept =>
        classify e' (by simp [member]) d prior balance (kept.trans high))
    refine ⟨last, done, nofun, ?_, ?_, kept.trans high, ?_, ?_⟩
    · cases rest with
      | nil => simpa [empty rfl] using balance
      | cons e' rest => simpa using finish
    · simp only [List.map_cons, List.sum_cons]; omega
    · rw [used, count, List.countP_cons]; omega
    · intro h hh
      rcases marks h hh with seen | top
      · rw [flag] at seen
        by_cases marked : floorSlash i.toNat e = true
        · rw [ite_eq_left marked] at seen
          exact .inr (Option.some.inj seen).symm
        · rw [ite_eq_right marked] at seen
          exact .inl seen
      · exact .inr (top.trans high)

/-- The occurrence budget supplies the first-slash side condition at each recorded event. -/
theorem FloorTrace.events {low base quotient : Nat} {a b : FloorAccount}
    -- The trace leads from the account `a` to the account `b` of the key with index `i`.
    (trace : FloorTrace low base quotient a b) (i : ValidatorIndex)
    (events : List (BalanceEvent preset))
    -- Each event starts at the balance of the key that the event before it ends with.
    (linked : events.IsChain (fun e e' =>
      actualBalanceAt e.after i.toNat = actualBalanceAt e'.before i.toNat))
    -- The balance of `b` is that of the key before the first event.
    (start : ∀ e ∈ events.head?, b.balance = actualBalanceAt e.before i.toNat)
    -- A slash recorded in `b` and the slashes of the events count at most one.
    (budget : (if b.slashedHigh.isSome then 1 else 0) + events.countP (floorSlash i.toNat) ≤ 1)
    -- Each event extends a matching trace to its end balance, charging debits and marking a slash.
    (classify : ∀ e ∈ events, ∀ c, FloorTrace low base quotient a c →
      c.balance = actualBalanceAt e.before i.toNat →
      c.high = b.high →
      (floorSlash i.toNat e = true → c.slashedHigh = none) →
      ∃ d, FloorTrace low base quotient a d ∧
        d.balance = actualBalanceAt e.after i.toNat ∧
        d.debt = c.debt + floorPenaltyDebit i.toNat e + floorPartialDebit i e ∧
        d.high = c.high ∧ d.slashedHigh =
          if floorSlash i.toNat e then some c.high else c.slashedHigh) :
    -- The trace reaches an account `last`.
    ∃ last, FloorTrace low base quotient a last ∧
      -- With no event, it is `b`.
      (events = [] → last = b) ∧
      -- Its balance is that of the key after the last event.
      (∀ e ∈ events.getLast?, last.balance = actualBalanceAt e.after i.toNat) ∧
      -- Its debt adds the penalty debits and the partial payments of the events to that of `b`.
      last.debt = b.debt + (events.map (floorPenaltyDebit i.toNat)).sum +
        (events.map (floorPartialDebit i)).sum ∧
      -- It keeps the high-water mark of `b`.
      last.high = b.high ∧
      -- Its slash count is that of `b` plus the slashes of the events.
      (if last.slashedHigh.isSome then 1 else 0) =
        (if b.slashedHigh.isSome then 1 else 0) + events.countP (floorSlash i.toNat) := by
  obtain ⟨last, done, nil, finish, debt, kept, used, -⟩ :=
    trace.events_general i events linked start budget classify
  exact ⟨last, done, nil, finish, debt, kept, used⟩

/-- Every routed penalty debit pays for the actual loss at its event. -/
private theorem floorPenaltyDebit_covers (i : Nat) (event : BalanceEvent preset)
    (source : event.source = .penalties ∨ event.source = .inactivity ∨ event.source = .sync) :
    actualBalanceAt event.before i ≤ actualBalanceAt event.after i +
      floorPenaltyDebit i event := by
  unfold floorPenaltyDebit penaltyDebit
  rcases source with source | source | source <;> simp [source] <;> omega

/-- The mixed withdrawal event retains a capped floor after charging only pending payments. -/
private theorem floorPartialDebit_sweep {fork : Fork} {s : BeaconState preset fork}
    -- The fork is before Gloas.
    (early : fork < .glamsterdam)
    -- The fork is Capella or later.
    (capella : .shapella ≤ fork)
    -- The withdrawals that `s` expects are `expected`.
    (expected : ExpectedWithdrawals) (computed : getExpectedWithdrawals s capella = .ok expected)
    -- The event is a withdrawal event.
    (event : BalanceEvent preset) (source : event.source = .withdrawals)
    -- It starts at `s`.
    (before : event.before = ⟨fork, s⟩)
    -- Each index loses what the expected withdrawals take from it.
    (paid : ∀ i : ValidatorIndex, actualBalanceAt event.after i.toNat =
      actualBalanceAt event.before i.toNat - withdrawnFrom expected.withdrawals i)
    -- Index `i` of `s` holds the validator `v`.
    (i : ValidatorIndex) (v : Validator) (found : s.validators.data[i.toNat]? = some v)
    -- The validator is not yet withdrawable.
    (alive : getCurrentEpoch s < v.withdrawableEpoch)
    -- The registry and the balances of `s` have one entry for each validator.
    (matched : BalancesMatch s) :
    -- The balance after is at least the balance before less partial payments, up to the cap of `v`.
    min (actualBalanceAt event.before i.toNat - floorPartialDebit i event)
        (maxEffectiveBalanceAtFork preset fork v).toNat ≤
      actualBalanceAt event.after i.toNat := by
  rcases event with ⟨tag, start, finish, debit, credit⟩
  dsimp only at before
  subst start
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have insideBalance : i.toNat < s.balances.data.size := by rw [matched]; exact inside
  let balance := s.balances.data[i.toNat]
  have held : s.balances.data[i.toNat]? = some balance :=
    Array.getElem?_eq_some_iff.mpr ⟨insideBalance, rfl⟩
  obtain ⟨partials, next, partialOk, floor⟩ :=
    getExpectedWithdrawals_sweep_floor early computed found alive held
  have actual : actualBalanceAt ⟨fork, s⟩ i.toNat = balance.toNat := by
    simp [actualBalanceAt, held]
  have partialPaid : floorPartialDebit i ⟨tag, ⟨fork, s⟩, finish, debit, credit⟩ =
      withdrawnFrom partials i := by
    unfold floorPartialDebit
    dsimp only at source ⊢
    have noGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt early
    simp only [source, noGloas, ↓reduceIte, ↓reduceDIte]
    by_cases electra : .pectra ≤ fork
    · simp only [electra, ↓reduceDIte] at partialOk ⊢
      rw [partialOk]
    · simp only [electra, ↓reduceDIte, Except.ok.injEq, WithdrawalsPart.mk.injEq] at partialOk
      simp [electra, ← partialOk.1, withdrawnFrom]
  rw [paid, actual, partialPaid]
  exact floor

/-- From Gloas, after a full parent, the mixed withdrawal event retains the same capped floor. -/
private theorem floorPartialDebit_sweep_gloas {fork : Fork} {s : BeaconState preset fork}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The fork is Capella or later.
    (capella : .shapella ≤ fork)
    -- The parent block has its payload.
    (full : isParentBlockFull s gloas = true)
    -- The withdrawals that `s` expects are `expected`.
    (expected : ExpectedWithdrawals) (computed : getExpectedWithdrawals s capella = .ok expected)
    -- The event is a withdrawal event.
    (event : BalanceEvent preset) (source : event.source = .withdrawals)
    -- It starts at `s`.
    (before : event.before = ⟨fork, s⟩)
    -- Each index that names no builder loses what the expected withdrawals take from it.
    (paid : ∀ i : ValidatorIndex, isBuilderIndex i = false →
      actualBalanceAt event.after i.toNat =
        actualBalanceAt event.before i.toNat - withdrawnFrom expected.withdrawals i)
    -- Index `i` of `s` holds the validator `v`.
    (i : ValidatorIndex) (v : Validator) (found : s.validators.data[i.toNat]? = some v)
    -- The validator is not yet withdrawable.
    (alive : getCurrentEpoch s < v.withdrawableEpoch)
    -- The invariant holds at `s`.
    (holds : Invariant s)
    -- The validator lies in a registry of at most `2 ^ 40` entries.
    (small : s.validators.data.size ≤ 2 ^ 40) :
    -- The balance after is at least the balance before less partial payments, up to the cap of `v`.
    min (actualBalanceAt event.before i.toNat - floorPartialDebit i event)
        (maxEffectiveBalanceAtFork preset fork v).toNat ≤
      actualBalanceAt event.after i.toNat := by
  rcases event with ⟨tag, start, finish, debit, credit⟩
  dsimp only at before
  subst start
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have matched := holds.balancesMatch
  have insideBalance : i.toNat < s.balances.data.size := by rw [matched]; exact inside
  let balance := s.balances.data[i.toNat]
  have held : s.balances.data[i.toNat]? = some balance :=
    Array.getElem?_eq_some_iff.mpr ⟨insideBalance, rfl⟩
  obtain ⟨builders, index, _, partials, _, _, buildersOk, partialOk, floor⟩ :=
    getExpectedWithdrawals_sweep_floor_builders gloas computed small found alive held
  have actual : actualBalanceAt ⟨fork, s⟩ i.toNat = balance.toNat := by
    simp [actualBalanceAt, held]
  have partialPaid : floorPartialDebit i ⟨tag, ⟨fork, s⟩, finish, debit, credit⟩ =
      withdrawnFrom partials i := by
    have electra : .pectra ≤ fork := Nat.le_trans (by decide) gloas
    unfold floorPartialDebit
    dsimp only at source ⊢
    simp only [source, electra, gloas, full, ↓reduceIte, ↓reduceDIte]
    rw [buildersOk]
    dsimp only
    rw [partialOk]
  have notBuilder := isBuilderIndex_eq_false_of_lt (Nat.lt_of_lt_of_le inside small)
  rw [paid i notBuilder, actual, partialPaid]
  exact floor

/-- Pending payments are charged first; the ordinary sweep uses no debit allowance. -/
private theorem FloorTrace.withdrawal {low base quotient : Nat} {a b : FloorAccount}
    (trace : FloorTrace low base quotient a b) (balance pending cap : Nat)
    (retained : min (b.balance - pending) cap ≤ balance)
    (capped : max low b.high ≤ cap) :
    FloorTrace low base quotient a { b with balance := balance, debt := b.debt + pending } := by
  have paid : b.balance ≤ (b.balance - pending) + pending := by omega
  have charged := trace.debit paid
  by_cases enough : b.balance - pending ≤ balance
  · exact charged.credit enough
  · have floor : max low b.high ≤ balance := by omega
    exact charged.sweep floor

/-- A compounding switch spends no debit allowance when the high-water mark fits its old cap. -/
theorem FloorTrace.excess {x y : ForkedBeaconState preset}
    -- The step `step` leads from `x` to `y`.
    (step : Step config checks x y)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The step does not cross into PQ.
    (within : PqUncrossed x.fork y.fork)
    -- The invariant holds at `x`.
    (holds : Invariant x.state)
    -- The step records `events`.
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events)
    -- The event is one of them.
    (event : BalanceEvent preset) (member : event ∈ events)
    -- It is the excess event of a consolidation request.
    (source : event.source = .excess)
    -- At `x` position `i` holds `v`.
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    -- The trace leads from the account `a` to the account `b`.
    {low base quotient : Nat} {a b : FloorAccount} (trace : FloorTrace low base quotient a b)
    -- The balance of `b` is that of the key before the event.
    (balance : b.balance = actualBalanceAt event.before i)
    -- The floor and the high-water mark of `b` fit the cap of `v` at `x`.
    (capped : max low b.high ≤ (maxEffectiveBalanceAtFork preset x.fork v).toNat) :
    -- The trace extends to the balance after the event, with no new debt.
    FloorTrace low base quotient a { b with balance := actualBalanceAt event.after i } := by
  obtain ⟨_, _, excess, _⟩ :=
    step.balanceEvents_sites_any_fork
      within holds caps.compounding replayed event member
  rcases excess source i with unchanged | ⟨paid, cap⟩
  · exact trace.credit (by omega)
  · have upper := UInt64.le_iff_toNat_le.mp (cap v found)
    by_cases enough : b.balance ≤ preset.MIN_ACTIVATION_BALANCE.toNat
    · exact trace.credit (by omega)
    · exact trace.sweep (by omega)

/-- An assigned exit is fixed; an unassigned exit is at least every later exit. -/
theorem floor_exit_le {v w : Validator} (kept : ValidatorLifecycle v w) :
    w.exitEpoch.toNat ≤ v.exitEpoch.toNat := by
  by_cases assigned : v.exitEpoch = FAR_FUTURE_EPOCH
  · rw [assigned]; exact Nat.le_of_lt_succ w.exitEpoch.toNat_lt
  · rw [kept.exitEpoch assigned]

/-- A recorded withdrawal event uses the actual header state and the final validator's exit. -/
theorem withdrawal_site_floor {x y : ForkedBeaconState preset}
    -- The step `step` leads from `x` to `y`.
    (step : Step config checks x y)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- From Gloas the registry holds at most `2 ^ 40` validators, so that none names a builder.
    (small : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    -- The step does not cross into PQ.
    (within : PqUncrossed x.fork y.fork)
    -- The invariant holds at `x`.
    (holds : Invariant x.state)
    -- The step records `events`.
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events)
    -- The event is one of them.
    (event : BalanceEvent preset) (member : event ∈ events)
    -- It is a withdrawal event, and the key has the index `i`.
    (source : event.source = .withdrawals) (i : ValidatorIndex) (v w : Validator)
    -- At `x` the key is `v`.
    (initial : x.state.validators.data[i.toNat]? = some v)
    -- At `y` it is `w`.
    (final : y.state.validators.data[i.toNat]? = some w)
    -- The event starts at an epoch of at most `high + 1`.
    (high : Nat) (epoch : (getCurrentEpoch event.before.state).toNat ≤ high + 1)
    -- Either `w` exits after `high + 1`, or `v` is withdrawable after it and the delay is positive.
    (retained : high + 1 < w.exitEpoch.toNat ∨
      (high + 1 < v.withdrawableEpoch.toNat ∧
        0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)) :
    -- At the start of the event, index `i` holds a validator `u`.
    ∃ u, event.before.state.validators.data[i.toNat]? = some u ∧
      -- Its cap is at least that of `v`: from Gloas a parent payload may raise it, never lower it.
      maxEffectiveBalanceAtFork preset x.fork v ≤
        maxEffectiveBalanceAtFork preset event.before.fork u ∧
      -- The balance after is at least the balance before less partial payments, up to that cap.
      min (actualBalanceAt event.before i.toNat - floorPartialDebit i event)
        (maxEffectiveBalanceAtFork preset event.before.fork u).toNat ≤
          actualBalanceAt event.after i.toNat := by
  obtain ⟨_, withdrawals, _, _, _, _, _, ordered, beforeLife, during, suffix, _⟩ :=
    step.balanceEvents_sites_any_fork
      within holds caps.compounding replayed event member
  obtain ⟨u, found, _⟩ := beforeLife.validators i.toNat v initial
  obtain ⟨block, s, before, header, payment⟩ := withdrawals source
  -- The header keeps the registry and the slot.
  have headerKeep {a : BeaconState preset x.fork} (computed : processBlockHeader a block = .ok s) :
      s.validators = a.validators ∧ s.slot = a.slot := by
    obtain ⟨_, _, same⟩ := processBlockHeader_eq computed
    rw [same]
    exact ⟨rfl, rfl⟩
  -- From Gloas the payload of the parent runs first; it raises no cap.
  have parentCap {a b : BeaconState preset x.fork} {gloas : .glamsterdam ≤ x.fork}
      (computed : processParentExecutionPayload config checks a gloas block.body = .ok b) :
      ∀ (j : Nat) (old : Validator), a.validators.data[j]? = some old →
        ∃ new, b.validators.data[j]? = some new ∧
          maxEffectiveBalanceAtFork preset x.fork old ≤
            maxEffectiveBalanceAtFork preset x.fork new :=
    processParentExecutionPayload_step_of (fun a b => ∀ (j : Nat) (old : Validator),
        a.validators.data[j]? = some old → ∃ new, b.validators.data[j]? = some new ∧
          maxEffectiveBalanceAtFork preset x.fork old ≤
            maxEffectiveBalanceAtFork preset x.fork new)
      (fun _ _ old read => ⟨old, read, UInt64.le_refl _⟩)
      (fun one two j old read => by
        obtain ⟨middle, read', first⟩ := one j old read
        obtain ⟨new, read'', second⟩ := two j middle read'
        exact ⟨new, read'', UInt64.le_trans first second⟩)
      (fun _ same _ old read => ⟨old, by rw [same]; exact read, UInt64.le_refl _⟩)
      (fun ok => processWithdrawalRequest_validatorCap_mono ok)
      (fun ok => processConsolidationRequest_validatorCap_mono caps.compounding ok)
      (fun ok => processVoluntaryExitRequest_validatorCap_mono ok) computed
  obtain ⟨holdsAt, epochAt, capAt, lateAt⟩ : Invariant s ∧
      getCurrentEpoch s = getCurrentEpoch x.state ∧
      (∀ (j : Nat) (old : Validator), x.state.validators.data[j]? = some old →
        ∃ new, s.validators.data[j]? = some new ∧
          maxEffectiveBalanceAtFork preset x.fork old ≤
            maxEffectiveBalanceAtFork preset x.fork new) ∧
      (∀ (j : Nat) (old : Validator), x.state.validators.data[j]? = some old →
        ∃ new, s.validators.data[j]? = some new ∧
          (new.withdrawableEpoch = old.withdrawableEpoch ∨
            getCurrentEpoch x.state < new.withdrawableEpoch)) := by
    rcases header with ⟨_, header⟩ | ⟨gloas, parented, parent, header⟩
    · obtain ⟨validators, slot⟩ := headerKeep header
      refine ⟨(frame_processBlockHeader header).toFrame.invariant holds,
        by unfold getCurrentEpoch; rw [slot], fun j old read => ⟨old, ?_, UInt64.le_refl _⟩,
        fun j old read => ⟨old, ?_, .inl rfl⟩⟩ <;> rw [validators] <;> exact read
    · obtain ⟨validators, slot⟩ := headerKeep header
      have frame := frame_processParentExecutionPayload parent
      refine ⟨(frame_processBlockHeader header).toFrame.invariant (frame.toFrame.invariant holds),
        by unfold getCurrentEpoch; rw [slot, frame.slot], fun j old read => ?_,
        fun j old read => ?_⟩
      · obtain ⟨new, located, le⟩ := parentCap parent j old read
        exact ⟨new, by rw [validators]; exact located, le⟩
      · obtain ⟨new, located, late⟩ :=
          processParentExecutionPayload_withdrawableLate parent j old read
        exact ⟨new, by rw [validators]; exact located, late⟩
  have foundAt : s.validators.data[i.toNat]? = some u := by
    have copy := found
    rw [before] at copy
    exact copy
  obtain ⟨capped, cappedAt, capLe⟩ := capAt i.toNat v initial
  obtain rfl : capped = u := Option.some.inj (cappedAt.symm.trans foundAt)
  obtain ⟨later, laterAt, late⟩ := lateAt i.toNat v initial
  obtain rfl : later = capped := Option.some.inj (laterAt.symm.trans foundAt)
  have waiting : getCurrentEpoch event.before.state < later.withdrawableEpoch := by
    rcases retained with old | ⟨start, _⟩
    · apply UInt64.lt_iff_toNat_lt.mpr
      obtain ⟨last, lastFound, kept⟩ := (during.trans suffix).validators i.toNat later found
      have same : last = w := Option.some.inj (lastFound.symm.trans final)
      subst last
      have exitBound := floor_exit_le kept
      have order := UInt64.le_iff_toNat_le.mp (ordered later (Array.mem_of_getElem? found))
      omega
    · have epochEq : getCurrentEpoch event.before.state = getCurrentEpoch x.state := by
        rw [before]
        exact epochAt
      rcases late with same | late
      · apply UInt64.lt_iff_toNat_lt.mpr
        rw [same]
        omega
      · rw [epochEq]
        exact late
  have cap : maxEffectiveBalanceAtFork preset x.fork v ≤
      maxEffectiveBalanceAtFork preset event.before.fork later := by
    rw [before]
    exact capLe
  refine ⟨later, found, cap, ?_⟩
  rcases payment with unchanged | ⟨capella, expected, computed, paid⟩
  · have kept := unchanged.2 i.toNat
    have below := Nat.min_le_left
      (actualBalanceAt event.before i.toNat - floorPartialDebit i event)
      (maxEffectiveBalanceAtFork preset event.before.fork later).toNat
    omega
  · have sizeAt : s.validators.data.size ≤ y.state.validators.data.size := by
      have grows := (during.trans suffix).size_le
      rw [before] at grows
      exact grows
    rcases event with ⟨tag, start, finish, debit, credit⟩
    dsimp only at before
    subst start
    by_cases gloas : .glamsterdam ≤ x.fork
    · cases full : isParentBlockFull s gloas
      · -- After a parent without its payload, the event keeps every balance and debits nothing.
        have kept := step.balanceEvents_withdrawals_parentEmpty
          within holds replayed _ member source
          gloas full i.toNat
        have below := Nat.min_le_left
          (actualBalanceAt ⟨x.fork, s⟩ i.toNat -
            floorPartialDebit i ⟨tag, ⟨x.fork, s⟩, finish, debit, credit⟩)
          (maxEffectiveBalanceAtFork preset x.fork later).toNat
        dsimp only at kept ⊢
        omega
      · exact floorPartialDebit_sweep_gloas gloas capella full expected computed
          ⟨tag, ⟨x.fork, s⟩, finish, debit, credit⟩ source rfl
          (fun i named => paid i (.inr named)) i later foundAt waiting holdsAt
          (Nat.le_trans sizeAt (small (Nat.le_trans gloas step.chainStep.fork_le)))
    · exact floorPartialDebit_sweep (Nat.lt_of_not_le gloas) capella expected computed
        ⟨tag, ⟨x.fork, s⟩, finish, debit, credit⟩ source rfl
        (fun i => paid i (.inl (Nat.lt_of_not_le gloas))) i later foundAt waiting
        holdsAt.balancesMatch

/-- The sweep reader pays only pending partials and keeps the trace's high-water mark. -/
private theorem FloorTrace.withdrawal_site {x y : ForkedBeaconState preset}
    -- The step `step` leads from `x` to `y`.
    (step : Step config checks x y)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- From Gloas the registry of `y` holds at most `2 ^ 40` validators.
    (small : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    -- The step does not cross into PQ.
    (within : PqUncrossed x.fork y.fork)
    -- The invariant holds at `x`.
    (holds : Invariant x.state)
    -- The step records `events`.
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events)
    -- The event is one of them.
    (event : BalanceEvent preset) (member : event ∈ events)
    -- It is a withdrawal event, and the key has the index `i`.
    (source : event.source = .withdrawals) (i : ValidatorIndex) (v w : Validator)
    -- At `x` the key is `v`.
    (initial : x.state.validators.data[i.toNat]? = some v)
    -- At `y` it is `w`.
    (final : y.state.validators.data[i.toNat]? = some w)
    -- The event starts at an epoch of at most `high + 1`.
    (high : Nat) (epoch : (getCurrentEpoch event.before.state).toNat ≤ high + 1)
    -- Either `w` exits after `high + 1`, or `v` is withdrawable after it and the delay is positive.
    (retained : high + 1 < w.exitEpoch.toNat ∨
      (high + 1 < v.withdrawableEpoch.toNat ∧ 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat))
    -- The trace leads from the account `a` to the account `b`.
    {low base quotient : Nat} {a b : FloorAccount} (trace : FloorTrace low base quotient a b)
    -- The balance of `b` is that of the key before the event.
    (balance : b.balance = actualBalanceAt event.before i.toNat)
    -- The floor and the high-water mark of `b` fit the cap of `v` at `x`.
    (capped : max low b.high ≤ (maxEffectiveBalanceAtFork preset x.fork v).toNat) :
    -- The trace extends to the balance after, with the partial payments added to the debt.
    FloorTrace low base quotient a
      { balance := actualBalanceAt event.after i.toNat
        debt := b.debt + floorPartialDebit i event
        high := b.high
        slashedHigh := b.slashedHigh } := by
  obtain ⟨u, _, cap, floor⟩ := withdrawal_site_floor step caps small within holds
    replayed event member source i v w initial final high epoch retained
  apply trace.withdrawal _ (floorPartialDebit i event)
    (maxEffectiveBalanceAtFork preset event.before.fork u).toNat
  · simpa only [balance] using floor
  · exact Nat.le_trans capped (UInt64.le_iff_toNat_le.mp cap)

/-- Non-slashing sites charge only routed penalties and pending partial payments. -/
theorem FloorTrace.event_any_fork {x y : ForkedBeaconState preset}
    -- The step `step` leads from `x` to `y`.
    (step : Step config checks x y)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- From Gloas `y` holds at most `2 ^ 40` validators, as EIP-6110 deposits number below `2 ^ 32`.
    (small : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    -- The step does not cross into PQ.
    (within : PqUncrossed x.fork y.fork)
    -- The invariant holds at `x`.
    (holds : Invariant x.state)
    -- The step records `events`.
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events)
    -- The event `e` is one of them.
    (e : BalanceEvent preset) (member : e ∈ events)
    -- The event is not a slashing event.
    (ordinary : e.source ≠ .slashings)
    -- The event is not a fork crossing.
    (noCrossing : e.source ≠ .crossing)
    (i : ValidatorIndex) (v w : Validator)
    -- At `x` the key is `v`.
    (initial : x.state.validators.data[i.toNat]? = some v)
    -- At `y` it is `w`.
    (final : y.state.validators.data[i.toNat]? = some w)
    -- The event starts at an epoch of at most `high + 1`.
    (high : Nat) (epoch : (getCurrentEpoch e.before.state).toNat ≤ high + 1)
    -- A consolidation event starts at an epoch of at most `high`.
    (pendingEpoch : e.source = .consolidations →
      (getCurrentEpoch e.before.state).toNat ≤ high)
    -- Either `w` exits after `high + 1`, or `v` is withdrawable after it and the delay is positive.
    (retained : high + 1 < w.exitEpoch.toNat ∨
      (high + 1 < v.withdrawableEpoch.toNat ∧ 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat))
    -- The trace leads from the account `a` to the account `b`.
    {low base quotient : Nat} {a b : FloorAccount} (trace : FloorTrace low base quotient a b)
    -- The balance of `b` is that of the key before the event.
    (balance : b.balance = actualBalanceAt e.before i.toNat)
    -- The floor and the high-water mark of `b` are at most the cap of `v` at `x`.
    (capped : max low b.high ≤ (maxEffectiveBalanceAtFork preset x.fork v).toNat) :
    -- The trace extends to the balance after, adding both debits to the debt and keeping the marks.
    FloorTrace low base quotient a
      { balance := actualBalanceAt e.after i.toNat
        debt := b.debt + floorPenaltyDebit i.toNat e + floorPartialDebit i e
        high := b.high
        slashedHigh := b.slashedHigh } := by
  have sites := step.balanceEvents_sites_any_fork
      within holds caps.compounding replayed e member
  have inside := (Array.getElem?_eq_some_iff.mp initial).1
  have rise (paid : actualBalanceAt e.before i.toNat ≤ actualBalanceAt e.after i.toNat) :
      FloorTrace low base quotient a { b with balance := actualBalanceAt e.after i.toNat } :=
    trace.credit (by omega)
  have penalty (source : e.source = .penalties ∨ e.source = .inactivity ∨ e.source = .sync) :
      FloorTrace low base quotient a
        { b with balance := actualBalanceAt e.after i.toNat,
                 debt := b.debt + floorPenaltyDebit i.toNat e } :=
    trace.debit (by have paid := floorPenaltyDebit_covers i.toNat e source; omega)
  cases source : e.source with
  | slashings => exact False.elim (ordinary source)
  | crossing => exact False.elim (noCrossing source)
  | withdrawals =>
    simpa [floorPenaltyDebit, penaltyDebit, source] using
      trace.withdrawal_site step caps small within holds replayed e member source i v w initial
        final high epoch retained balance capped
  | excess =>
    simpa [floorPenaltyDebit, penaltyDebit, floorPartialDebit, source] using
      trace.excess step caps within holds replayed e member source i.toNat v initial balance
        capped
  | penalties | inactivity | sync =>
    simpa [floorPartialDebit, source] using penalty (by simp [source])
  | rewards | deposits =>
    simpa [floorPenaltyDebit, penaltyDebit, floorPartialDebit, source] using
      rise (sites.2.2.2.1 (by simp [source]) i.toNat inside)
  | consolidations =>
    obtain ⟨_, _, _, _, consolidation, _, _, ordered, beforeLife, during, suffix, _⟩ := sites
    obtain ⟨u, found, _⟩ := beforeLife.validators i.toNat v initial
    have waiting : getCurrentEpoch e.before.state + 1 < u.withdrawableEpoch := by
      have atEpoch := pendingEpoch source
      apply UInt64.lt_iff_toNat_lt.mpr
      rw [UInt64.toNat_add]
      simp only [UInt64.reduceToNat]
      refine (Nat.mod_le _ _).trans_lt ?_
      rcases retained with old | ⟨start, delay⟩
      · obtain ⟨z, located, kept⟩ := (during.trans suffix).validators i.toNat u found
        have same : z = w := Option.some.inj (located.symm.trans final)
        subst z
        have exitBound := floor_exit_le kept
        have order := UInt64.le_iff_toNat_le.mp (ordered u (Array.mem_of_getElem? found))
        omega
      · obtain ⟨z, read, arm⟩ := step.consolidation_withdrawable
          within holds delay replayed member
          source i.toNat v initial
        obtain rfl : z = u := Option.some.inj (read.symm.trans found)
        rcases arm with same | late
        · rw [same]
          omega
        · omega
    simpa [floorPenaltyDebit, penaltyDebit, floorPartialDebit, source] using
      rise (consolidation source i.toNat u found (.inr waiting))

/-- Before Gloas, non-slashing sites charge only routed penalties and pending partial payments.
-/
theorem FloorTrace.event {x y : ForkedBeaconState preset}
    -- The step `step` leads from `x` to `y`.
    (step : Step config checks x y)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The step ends before Gloas.
    (early : y.fork < .glamsterdam)
    -- The invariant holds at `x`.
    (holds : Invariant x.state)
    -- The step records `events`.
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events)
    -- The event `e` is one of them.
    (e : BalanceEvent preset) (member : e ∈ events)
    -- It is no slashing event.
    (ordinary : e.source ≠ .slashings)
    -- It is no fork crossing.
    (noCrossing : e.source ≠ .crossing)
    -- The key has the index `i`.
    (i : ValidatorIndex) (v w : Validator)
    -- At `x` the key is `v`.
    (initial : x.state.validators.data[i.toNat]? = some v)
    -- At `y` it is `w`.
    (final : y.state.validators.data[i.toNat]? = some w)
    -- The event starts at an epoch of at most `high + 1`.
    (high : Nat) (epoch : (getCurrentEpoch e.before.state).toNat ≤ high + 1)
    -- A consolidation event starts at an epoch of at most `high`.
    (pendingEpoch : e.source = .consolidations →
      (getCurrentEpoch e.before.state).toNat ≤ high)
    -- Either `w` exits after `high + 1`, or `v` is withdrawable after it and the delay is positive.
    (retained : high + 1 < w.exitEpoch.toNat ∨
      (high + 1 < v.withdrawableEpoch.toNat ∧ 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat))
    -- The trace leads from the account `a` to the account `b`.
    {low base quotient : Nat} {a b : FloorAccount} (trace : FloorTrace low base quotient a b)
    -- The balance of `b` is that of the key before the event.
    (balance : b.balance = actualBalanceAt e.before i.toNat)
    -- The floor and the high-water mark of `b` fit the cap of `v` at `x`.
    (capped : max low b.high ≤ (maxEffectiveBalanceAtFork preset x.fork v).toNat) :
    -- The trace extends to the balance after, with the debits of the event added to the debt.
    FloorTrace low base quotient a
      { balance := actualBalanceAt e.after i.toNat
        debt := b.debt + floorPenaltyDebit i.toNat e + floorPartialDebit i e
        high := b.high
        slashedHigh := b.slashedHigh } :=
  trace.event_any_fork step caps (fun gloas => absurd early (Nat.not_lt_of_le gloas))
    (.inl (Nat.lt_trans early (by decide))) holds
    replayed e member ordinary noCrossing i v w initial final high epoch pendingEpoch retained
    balance capped

/-- A step's existing occurrence bound and balance chain compose its classified sites. -/
private theorem FloorTrace.step_events_general {x y : ForkedBeaconState preset}
    -- The step `step` leads from `x` to `y`.
    (step : Step config checks x y)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- From Gloas the registry of `y` holds at most `2 ^ 40` validators.
    (small : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    -- The step does not cross into PQ.
    (within : PqUncrossed x.fork y.fork)
    -- The invariant holds at `x`.
    (holds : Invariant x.state)
    -- The step records `events`.
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events)
    -- The key has the index `i`.
    (i : ValidatorIndex) (v w : Validator)
    -- At `x` the key is `v`.
    (initial : x.state.validators.data[i.toNat]? = some v)
    -- At `y` it is `w`.
    (final : y.state.validators.data[i.toNat]? = some w)
    -- Every event starts at an epoch of at most `high + 1`.
    (high : Nat) (epochs : ∀ e ∈ events, (getCurrentEpoch e.before.state).toNat ≤ high + 1)
    -- Every consolidation event starts at an epoch of at most `high`.
    (pendingEpochs : ∀ e ∈ events, e.source = .consolidations →
      (getCurrentEpoch e.before.state).toNat ≤ high)
    -- Either `w` exits after `high + 1`, or `v` is withdrawable after it and the delay is positive.
    (retained : high + 1 < w.exitEpoch.toNat ∨
      (high + 1 < v.withdrawableEpoch.toNat ∧ 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat))
    -- No event is a fork crossing.
    (noCrossing : ∀ e ∈ events, e.source ≠ .crossing)
    -- The events `part` are a sublist of the events of the step.
    {part : List (BalanceEvent preset)} (sublist : part.Sublist events)
    -- Each event of `part` starts at the balance of the key that the one before it ends with.
    (linked : part.IsChain (fun e e' =>
      actualBalanceAt e.after i.toNat = actualBalanceAt e'.before i.toNat))
    -- The trace leads from the account `a` to the account `b`.
    {low base quotient : Nat} {a b : FloorAccount} (trace : FloorTrace low base quotient a b)
    -- The balance of `b` is that of the key before the first event of `part`.
    (start : ∀ e ∈ part.head?, b.balance = actualBalanceAt e.before i.toNat)
    -- A slash recorded in `b` and the slashes of `part` count at most one.
    (budget : (if b.slashedHigh.isSome then 1 else 0) +
      part.countP (floorSlash i.toNat) ≤ 1)
    -- The floor and the high-water mark of `b` fit the cap of `v` at `x`.
    (capped : max low b.high ≤ (maxEffectiveBalanceAtFork preset x.fork v).toNat)
    -- Each slashing event of `part` extends a matching trace, charging debits and marking a slash.
    (slash : ∀ e ∈ part, e.source = .slashings → ∀ c,
      FloorTrace low base quotient a c → c.balance = actualBalanceAt e.before i.toNat →
      c.high = b.high → (floorSlash i.toNat e = true → c.slashedHigh = none) →
      ∃ d, FloorTrace low base quotient a d ∧ d.balance = actualBalanceAt e.after i.toNat ∧
        d.debt = c.debt + floorPenaltyDebit i.toNat e + floorPartialDebit i e ∧
        d.high = c.high ∧ d.slashedHigh =
          if floorSlash i.toNat e then some c.high else c.slashedHigh) :
    -- The trace reaches an account `last`.
    ∃ last, FloorTrace low base quotient a last ∧
      -- With no event, its balance is that of `b`.
      (part = [] → last.balance = b.balance) ∧
      -- Its balance is that of the key after the last event.
      (∀ e ∈ part.getLast?, last.balance = actualBalanceAt e.after i.toNat) ∧
      -- Its debt adds the penalty debits and the partial payments of `part` to that of `b`.
      last.debt = b.debt + (part.map (floorPenaltyDebit i.toNat)).sum +
        (part.map (floorPartialDebit i)).sum ∧ last.high = b.high ∧
      -- Its slash count is that of `b` plus the slashes of `part`.
      (if last.slashedHigh.isSome then 1 else 0) =
        (if b.slashedHigh.isSome then 1 else 0) + part.countP (floorSlash i.toNat) ∧
      -- A slash recorded along them marks the high-water mark of the account before them.
      ∀ h, last.slashedHigh = some h → b.slashedHigh = some h ∨ h = b.high := by
  have included := sublist.subset
  obtain ⟨last, done, nil, finish, debt, kept, used, marks⟩ :=
    (show FloorTrace low base quotient a b from trace).events_general i part linked start
      budget (fun e member c prior balance kept first => by
        by_cases source : e.source = .slashings
        · exact slash e member source c prior balance kept first
        · refine ⟨_, prior.event_any_fork step caps small within holds replayed e
            (included member) source (noCrossing e (included member)) i v w initial final high
            (epochs e (included member)) (pendingEpochs e (included member)) retained balance ?_,
            rfl, rfl, rfl, ?_⟩
          · simpa only [kept] using capped
          · simp [floorSlash, source])
  exact ⟨last, done, fun h => congrArg FloorAccount.balance (nil h), finish, debt, kept, used,
    marks⟩

/-- A step's existing occurrence bound and balance chain compose its classified sites. -/
theorem FloorTrace.step_events {x y : ForkedBeaconState preset}
    -- The step `step` leads from `x` to `y`.
    (step : Step config checks x y)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- From Gloas `y` holds at most `2 ^ 40` validators, as EIP-6110 deposits number below `2 ^ 32`.
    (small : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    -- The step does not cross into PQ.
    (within : PqUncrossed x.fork y.fork)
    -- The invariant holds at `x`.
    (holds : Invariant x.state)
    -- The step records `events`.
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events)
    -- The key has the index `i`.
    (i : ValidatorIndex) (v w : Validator)
    -- At `x` the key is `v`.
    (initial : x.state.validators.data[i.toNat]? = some v)
    -- At `y` it is `w`.
    (final : y.state.validators.data[i.toNat]? = some w)
    -- Every event starts at an epoch of at most `high + 1`.
    (high : Nat) (epochs : ∀ e ∈ events, (getCurrentEpoch e.before.state).toNat ≤ high + 1)
    -- Every consolidation event starts at an epoch of at most `high`.
    (pendingEpochs : ∀ e ∈ events, e.source = .consolidations →
      (getCurrentEpoch e.before.state).toNat ≤ high)
    -- The key `w` exits after `high + 1`.
    (retained : high + 1 < w.exitEpoch.toNat)
    -- No event is a fork crossing.
    (noCrossing : ∀ e ∈ events, e.source ≠ .crossing)
    -- The events `part` are a sublist of the events of the step.
    {part : List (BalanceEvent preset)} (sublist : part.Sublist events)
    -- Each event of `part` starts at the balance of the key that the one before it ends with.
    (linked : part.IsChain (fun e e' =>
      actualBalanceAt e.after i.toNat = actualBalanceAt e'.before i.toNat))
    -- The trace leads from the account `a` to the account `b`.
    {low base quotient : Nat} {a b : FloorAccount} (trace : FloorTrace low base quotient a b)
    -- The balance of `b` is that of the key before the first event of `part`.
    (start : ∀ e ∈ part.head?, b.balance = actualBalanceAt e.before i.toNat)
    -- A slash recorded in `b` and the slashes of `part` count at most one.
    (budget : (if b.slashedHigh.isSome then 1 else 0) +
      part.countP (floorSlash i.toNat) ≤ 1)
    -- The floor and the high-water mark of `b` are at most the cap of `v` at `x`.
    (capped : max low b.high ≤ (maxEffectiveBalanceAtFork preset x.fork v).toNat)
    -- Each slashing event of `part` extends a matching trace, charging debits and marking a slash.
    (slash : ∀ e ∈ part, e.source = .slashings → ∀ c,
      FloorTrace low base quotient a c → c.balance = actualBalanceAt e.before i.toNat →
      c.high = b.high → (floorSlash i.toNat e = true → c.slashedHigh = none) →
      ∃ d, FloorTrace low base quotient a d ∧ d.balance = actualBalanceAt e.after i.toNat ∧
        d.debt = c.debt + floorPenaltyDebit i.toNat e + floorPartialDebit i e ∧
        d.high = c.high ∧ d.slashedHigh =
          if floorSlash i.toNat e then some c.high else c.slashedHigh) :
    -- The trace reaches an account `last`.
    ∃ last, FloorTrace low base quotient a last ∧
      -- With no event, its balance is that of `b`.
      (part = [] → last.balance = b.balance) ∧
      -- Its balance is that of the key after the last event.
      (∀ e ∈ part.getLast?, last.balance = actualBalanceAt e.after i.toNat) ∧
      -- Its debt adds the penalty debits and the partial payments of `part` to that of `b`.
      last.debt = b.debt + (part.map (floorPenaltyDebit i.toNat)).sum +
        (part.map (floorPartialDebit i)).sum ∧ last.high = b.high ∧
      -- Its slash count is that of `b` plus the slashes of `part`.
      (if last.slashedHigh.isSome then 1 else 0) =
        (if b.slashedHigh.isSome then 1 else 0) + part.countP (floorSlash i.toNat) := by
  obtain ⟨last, done, nil, finish, debt, kept, used, -⟩ :=
    trace.step_events_general step caps small within holds replayed i v w initial final high
      epochs pendingEpochs (Or.inl retained) noCrossing sublist linked start budget capped slash
  exact ⟨last, done, nil, finish, debt, kept, used⟩

/-- Block slashings spend the allowance once, at the recorded change of the slashed flag. -/
private theorem FloorTrace.block_slashing {fork : Fork} {s t : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    -- No upgrade is due at the slot of `s`.
    {due : upgradeDue config ⟨fork, s⟩ = false}
    -- The signed block applies to `s` and gives `t`.
    {ok : applySignedBlock config checks engine s signed true = .ok t}
    -- The invariant holds at `s`.
    (holds : Invariant s)
    {events : List (BalanceEvent preset)}
    -- The block step records `events`.
    (replayed : (Step.block engine signed due ok).balanceEvents = .ok events)
    -- The event is one of them.
    (event : BalanceEvent preset) (member : event ∈ events)
    -- It is a slashing event.
    (source : event.source = .slashings)
    -- The least balance to activate is at most the cap of a compounding validator.
    (compounding : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    (i : ValidatorIndex) (v : Validator)
    -- At the start of the event, index `i` holds `v`.
    (found : event.before.state.validators.data[i.toNat]? =
      some v) (inside : i.toNat < s.validators.data.size)
    -- The trace leads from the account `a` to the account `b`.
    {low base quotient : Nat} {a b : FloorAccount} (trace : FloorTrace low base quotient a b)
    -- The balance of `b` is that of the key before the event.
    (balance : b.balance = actualBalanceAt event.before i.toNat)
    -- If the event newly slashes `v`, then `b` records no slash yet.
    (first : v.slashed = false → slashedFlag event.after.state i = .ok true →
      b.slashedHigh = none)
    -- The effective balance of the key at `s` is at most the high-water mark of `b`.
    (high : effectiveAt ⟨fork, s⟩ i.toNat ≤ b.high)
    -- The quotient is positive.
    (positive : 0 < quotient)
    -- It is at most the quotient of the minimum slashing penalty at the fork.
    (quotient_le : quotient ≤
      (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat) :
    -- The trace reaches an account `last`.
    ∃ last, FloorTrace low base quotient a last ∧
      -- Its balance is that of the key after the event, and its debt is that of `b`.
      last.balance = actualBalanceAt event.after i.toNat ∧ last.debt = b.debt ∧
      -- It keeps the high-water mark of `b`.
      last.high = b.high ∧
      -- It records a slash at the high-water mark of `b` exactly when the event newly slashes `v`.
      last.slashedHigh = if v.slashed = false ∧ slashedFlag event.after.state i = .ok true
        then some b.high else b.slashedHigh := by
  have beforeFlag : slashedFlag event.before.state i = .ok v.slashed := by
    simp [slashedFlag, getValidator, found, Except.map]
  have sites := (Step.block engine signed due ok).balanceEvents_sites_any_fork
      (.refl fork) holds compounding replayed
      event member
  have facts := sites
  obtain ⟨_, _, _, _, _, _, _, _, _, during, _, _, markedAfter, _⟩ :=
    facts
  obtain ⟨w, afterFound, _⟩ := during.validators i.toNat v found
  have afterFlag : slashedFlag event.after.state i = .ok w.slashed := by
    simp [slashedFlag, getValidator, afterFound, Except.map]
  by_cases marked : v.slashed = true
  · have paid := Step.block_balanceEvents_slashed_nondebit
      replayed event member source i v found marked
    exact ⟨{ b with balance := actualBalanceAt event.after i.toNat },
      trace.credit (by omega), rfl, rfl, rfl, by simp [marked]⟩
  · have unmarked : v.slashed = false := Bool.eq_false_iff.mpr marked
    have paid := sites.1 source i inside
        (by simpa [unmarked] using beforeFlag)
    cases finalFlag : w.slashed with
    | false =>
      simp [afterFlag, finalFlag] at paid
      exact ⟨{ b with balance := actualBalanceAt event.after i.toNat },
        trace.credit (by omega), rfl, rfl, rfl, by simp [afterFlag, finalFlag]⟩
    | true =>
      simp only [afterFlag, finalFlag, ↓reduceIte] at paid
      let penalty := effectiveAt ⟨fork, s⟩ i.toNat /
        (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat
      have bounded : penalty ≤ base / quotient + (b.high - base) := by
        have one := Nat.div_le_div_left quotient_le positive
          (a := effectiveAt ⟨fork, s⟩ i.toNat)
        have two := Nat.div_le_div_right high (c := quotient)
        have three : b.high / quotient ≤ base / quotient + (b.high - base) := by
          have scaled : b.high - base ≤ quotient * (b.high - base) := by
            simpa using Nat.mul_le_mul_right (b.high - base) positive
          have upper : b.high ≤ base + quotient * (b.high - base) := by omega
          have bound := Nat.div_le_div_right upper (c := quotient)
          rwa [Nat.add_mul_div_left _ _ positive] at bound
        exact one.trans (two.trans three)
      exact ⟨⟨actualBalanceAt event.after i.toNat, b.debt, b.high, some b.high⟩,
        trace.slash (first unmarked (by simp [afterFlag, finalFlag]))
          (by simpa only [balance] using paid) bounded,
        rfl, rfl, rfl, by simp [unmarked, afterFlag, finalFlag]⟩

/-- The block handler reads the recorded operation and the fold's first-occurrence budget. -/
theorem FloorTrace.block_event {fork : Fork} {s t : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    -- No upgrade is due at the slot of `s`.
    {due : upgradeDue config ⟨fork, s⟩ = false}
    -- The signed block applies to `s` and gives `t`.
    {ok : applySignedBlock config checks engine s signed true = .ok t}
    -- The invariant holds at `s`.
    (holds : Invariant s)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    {events : List (BalanceEvent preset)}
    -- The block step records `events`.
    (replayed : (Step.block engine signed due ok).balanceEvents = .ok events)
    -- The event is one of them.
    (event : BalanceEvent preset) (member : event ∈ events)
    -- It is a slashing event.
    (source : event.source = .slashings)
    -- At `s` index `i` holds `v`.
    (i : ValidatorIndex) (v : Validator) (initial : s.validators.data[i.toNat]? = some v)
    -- The trace leads from the account `a` to the account `b`.
    {low base quotient : Nat} {a b : FloorAccount} (trace : FloorTrace low base quotient a b)
    -- The balance of `b` is that of the key before the event.
    (balance : b.balance = actualBalanceAt event.before i.toNat)
    -- If the event records a slash of the key, then `b` records no slash yet.
    (first : floorSlash i.toNat event = true → b.slashedHigh = none)
    -- The effective balance of the key at `s` is at most the high-water mark of `b`.
    (high : effectiveAt ⟨fork, s⟩ i.toNat ≤ b.high)
    -- The quotient is positive.
    (positive : 0 < quotient)
    -- It is at most the quotient of the minimum slashing penalty at the fork.
    (quotient_le : quotient ≤
      (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat) :
    -- The trace reaches an account `last`.
    ∃ last, FloorTrace low base quotient a last ∧
      -- Its balance is that of the key after the event.
      last.balance = actualBalanceAt event.after i.toNat ∧
      -- Its debt adds the penalty debit and the partial payments of the event to that of `b`.
      last.debt = b.debt + floorPenaltyDebit i.toNat event + floorPartialDebit i event ∧
      -- It keeps the high-water mark of `b`.
      last.high = b.high ∧ last.slashedHigh =
        if floorSlash i.toNat event then some b.high else b.slashedHigh := by
  have sites := (Step.block engine signed due ok).balanceEvents_sites_any_fork
      (.refl fork) holds
      caps.compounding replayed event member
  obtain ⟨u, found, _⟩ := sites.2.2.2.2.2.2.2.2.1.validators i.toNat v initial
  obtain ⟨w, located, _⟩ := sites.2.2.2.2.2.2.2.2.2.1.validators i.toNat u found
  have flag : floorSlash i.toNat event =
      decide (u.slashed = false ∧ slashedFlag event.after.state i = .ok true) := by
    simp [floorSlash, source, found, slashedFlag, getValidator, located, Except.map]
  obtain ⟨last, done, balance, debt, high, marked⟩ := trace.block_slashing holds
    replayed event member source caps.compounding i u found
    (Array.getElem?_eq_some_iff.mp initial).1
    balance (fun unmarked marked => first (by simp [flag, unmarked, marked])) high positive
    quotient_le
  refine ⟨last, done, balance, ?_, high, ?_⟩
  · simpa [floorPenaltyDebit, penaltyDebit, floorPartialDebit, source] using debt
  · simpa only [flag, decide_eq_true_eq] using marked

/-- A concrete block composes its operation sites with the carried occurrence account. -/
private theorem FloorTrace.block_step {fork : Fork} {s t : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    -- No upgrade is due at the slot of `s`.
    {due : upgradeDue config ⟨fork, s⟩ = false}
    -- The signed block applies to `s` and gives `t`.
    {ok : applySignedBlock config checks engine s signed true = .ok t}
    -- From Gloas the registry of `t` holds at most `2 ^ 40` validators.
    (small : .glamsterdam ≤ fork → t.validators.data.size ≤ 2 ^ 40)
    -- The invariant holds at `s`.
    (holds : Invariant s)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    {events : List (BalanceEvent preset)}
    -- The block step records `events`.
    (replayed : (Step.block engine signed due ok).balanceEvents = .ok events)
    -- At `s` index `i` holds `v`.
    (i : ValidatorIndex) (v w : Validator) (initial : s.validators.data[i.toNat]? = some v)
    -- At `t` it holds `w`.
    (final : t.validators.data[i.toNat]? = some w) (high : Nat)
    -- The block ends at an epoch of at most `high + 1`.
    (endEpoch : (getCurrentEpoch t).toNat ≤ high + 1)
    -- Either `w` exits after `high + 1`, or `v` is withdrawable after it and the delay is positive.
    (retained : high + 1 < w.exitEpoch.toNat ∨
      (high + 1 < v.withdrawableEpoch.toNat ∧ 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat))
    -- The trace leads from the account `a` to the account `b`.
    {low base quotient : Nat} {a b : FloorAccount} (trace : FloorTrace low base quotient a b)
    -- The balance of `b` is that of the key at `s`.
    (balance : b.balance = actualBalanceAt ⟨fork, s⟩ i.toNat)
    -- A slash recorded in `b` and the slashes of the events count at most one.
    (budget : (if b.slashedHigh.isSome then 1 else 0) +
      events.countP (floorSlash i.toNat) ≤ 1)
    -- The floor and the high-water mark of `b` fit the cap of `v`.
    (capped : max low b.high ≤ (maxEffectiveBalanceAtFork preset fork v).toNat)
    -- The effective balance of the key at `s` is at most the high-water mark of `b`.
    (effective : effectiveAt ⟨fork, s⟩ i.toNat ≤ b.high)
    -- The quotient is positive.
    (positive : 0 < quotient)
    -- It is at most the quotient of the minimum slashing penalty at the fork.
    (quotient_le : quotient ≤
      (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat) :
    -- The trace reaches an account `last`.
    ∃ last, FloorTrace low base quotient a last ∧
      -- Its balance is that of the key at `t`.
      last.balance = actualBalanceAt ⟨fork, t⟩ i.toNat ∧
      -- Its debt adds the penalty debits and the partial payments of the events to that of `b`.
      last.debt = b.debt + (events.map (floorPenaltyDebit i.toNat)).sum +
        (events.map (floorPartialDebit i)).sum ∧ last.high = b.high ∧
      -- Its slash count is that of `b` plus the slashes of the events.
      (if last.slashedHigh.isSome then 1 else 0) =
        (if b.slashedHigh.isSome then 1 else 0) + events.countP (floorSlash i.toNat) ∧
      -- Its recorded slash is that of `b`, or one at the high-water mark of `b`.
      ∀ h, last.slashedHigh = some h → b.slashedHigh = some h ∨ h = b.high := by
  let step := Step.block engine signed due ok
  obtain ⟨p, first, second, path, split, empty, start, finish, linked,
    empty', start', finish', linked', _⟩ := step.balanceChain replayed
  have point : p = ⟨fork, s⟩ := by
    simp only [step, Step.balancePath] at path
    rcases path with ⟨_, rfl⟩ | impossible
    · rfl
    · simp at impossible
  subst p
  have chain : events.IsChain (fun e e' =>
      actualBalanceAt e.after i.toNat = actualBalanceAt e'.before i.toNat) := by
    rw [split]
    exact (linked.imp (fun _ _ h => h i.toNat)).append
      (linked'.imp (fun _ _ h => h i.toNat))
      (fun e member e' member' => (finish e member i.toNat).trans
        (start' e' member' i.toNat).symm)
  have begins : ∀ e ∈ events.head?, b.balance = actualBalanceAt e.before i.toNat := by
    rw [split]
    cases first with
    | nil => simpa using fun e member => balance.trans (start' e member i.toNat).symm
    | cons e rest => simpa using balance.trans (start e (by simp) i.toNat).symm
  have ends : ∀ e ∈ events.getLast?,
      actualBalanceAt e.after i.toNat = actualBalanceAt ⟨fork, t⟩ i.toNat := by
    rw [split]
    cases second with
    | nil => simpa using fun e member => (finish e member i.toNat).trans (empty' rfl i.toNat).symm
    | cons e rest => simpa using fun e member => finish' e member i.toNat
  have emptyAll (nil : events = []) :
      actualBalanceAt ⟨fork, t⟩ i.toNat = actualBalanceAt ⟨fork, s⟩ i.toNat := by
    rw [nil, List.nil_eq_append_iff] at split
    exact (empty' split.2 i.toNat).trans (empty split.1 i.toNat)
  have facts := step.balanceEvents_sites_any_fork
      (.refl fork) holds caps.compounding replayed
  obtain ⟨last, done, nil, finish, debt, kept, used, marks⟩ :=
    trace.step_events_general step caps small (.refl fork) holds
    replayed i v w initial final high
    (fun e member => (facts e member).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans endEpoch)
    (fun e member pending => by
      have bound := (facts e member).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pending
      dsimp only at bound
      omega) retained
    (fun e member crossing => by
      have bound := (facts e member).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 crossing
      obtain ⟨before, after⟩ := bound
      dsimp only at before after
      exact Nat.not_le_of_lt before after)
    (List.Sublist.refl events) chain begins budget capped
    (fun e member source c prior balance kept first =>
      prior.block_event holds caps replayed e member source i v initial balance first
        (by simpa only [kept] using effective) positive quotient_le)
  refine ⟨last, done, ?_, debt, kept, used, marks⟩
  cases events with
  | nil => exact (nil rfl).trans (balance.trans (emptyAll rfl).symm)
  | cons e rest =>
    have found : (e :: rest).getLast? = some ((e :: rest).getLast (by simp)) :=
      List.getLast?_eq_some_getLast (by simp)
    exact (finish _ found).trans (ends _ found)

/-- The existing slot upper bound raises the account only at its actual backing-balance point. -/
private theorem FloorTrace.slot_update {fork : Fork} {s t : BeaconState preset fork}
    -- Advancing the slot leads from `s` to `t`.
    (computed : advanceSlot config checks s = .ok t) (i : Nat)
    -- Position `i` lies in the registry of `s`.
    (inside : i < s.validators.data.size)
    -- The trace leads from the account `a` to the account `b`.
    {low base quotient : Nat} {a b : FloorAccount} (trace : FloorTrace low base quotient a b)
    -- The balance of `b` is that of the key at `t`.
    (balance : b.balance = actualBalanceAt ⟨fork, t⟩ i)
    -- The effective balance of the key at `s` is at most the high-water mark of `b`.
    (high : effectiveAt ⟨fork, s⟩ i ≤ b.high) :
    -- The trace reaches an account `last` with the balance of `b`.
    ∃ last, FloorTrace low base quotient a last ∧
      last.balance = b.balance ∧
      -- It keeps the debt and the recorded slash of `b`.
      last.debt = b.debt ∧
        last.slashedHigh = b.slashedHigh ∧
      -- Its high-water mark is the larger of that of `b` and the effective balance at `t`.
      last.high = max b.high (effectiveAt ⟨fork, t⟩ i) := by
  have bound := balanceDrift_slot_upper computed i inside
  by_cases unchanged : effectiveAt ⟨fork, t⟩ i ≤ b.high
  · exact ⟨b, trace, rfl, rfl, rfl, (Nat.max_eq_left unchanged).symm⟩
  · refine ⟨{ b with high := max b.high (effectiveAt ⟨fork, t⟩ i) },
      trace.update ?_, rfl, rfl, rfl, rfl⟩
    rw [balance]
    omega

/-- A slot extends the trace through the effective-balance update and preserves its debt. -/
private theorem FloorTrace.slot_transport {g x y : ForkedBeaconState preset}
    -- The run `shared` leads from `g` to `x`.
    (shared : Run config checks g x)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The slot, with its upgrades, leads from `x` to `y`.
    (ok : advanceSlotAcross config checks x = .ok y)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    {advanced : BeaconState preset x.fork}
    -- Advancing the slot leads from the state of `x` to `advanced`.
    (advanceOk : advanceSlot config checks x.state = .ok advanced)
    -- The upgrades then lead to `y`.
    (upgrades : processUpgrades config checks ⟨x.fork, advanced⟩ = .ok y)
    -- The step does not cross into PQ.
    (within : PqUncrossed x.fork y.fork)
    -- At `x` position `i` holds `v`.
    (i : Nat) (v w : Validator) (initial : x.state.validators.data[i]? = some v)
    -- At `y` it holds `w`.
    (final : y.state.validators.data[i]? = some w)
    -- The key has an assigned activation epoch, the step starts from Electra, or its fork is fixed.
    (route : (v.activationEpoch ≠ FAR_FUTURE_EPOCH ∨ .pectra ≤ x.fork) ∨
      y.fork ≤ x.fork)
    -- The trace leads from the account `a` to the account `b`.
    {low base quotient : Nat} {a b : FloorAccount} (trace : FloorTrace low base quotient a b)
    -- The balance of `b` is that of the key at `advanced`.
    (balance : b.balance = actualBalanceAt ⟨x.fork, advanced⟩ i)
    -- The effective balance of the key at `x` is at most the high-water mark of `b`.
    (high : effectiveAt x i ≤ b.high)
    -- The floor and the high-water mark of `b` fit the cap of `v` at `x`.
    (capped : max low b.high ≤ (maxEffectiveBalanceAtFork preset x.fork v).toNat) :
    -- The trace reaches an account `last` with the balance of `b`.
    ∃ last, FloorTrace low base quotient a last ∧ last.balance = b.balance ∧
      last.debt = b.debt ∧ last.slashedHigh = b.slashedHigh ∧
      -- Its high-water mark covers the effective balance of the key at `y`.
      effectiveAt y i ≤ last.high ∧
      -- The floor and that mark fit the cap of `w` at `y`.
      max low last.high ≤ (maxEffectiveBalanceAtFork preset y.fork w).toNat ∧
      -- That mark is the larger of that of `b` and the effective balance at `y`.
      last.high = max b.high (effectiveAt y i) := by
  obtain ⟨u, found, life⟩ := (registryLifecycle_advanceSlot advanceOk).validators i v initial
  have kept : effectiveAt y i = effectiveAt ⟨x.fork, advanced⟩ i := by
    rcases route with (activated | electra) | fixed
    · exact balanceDrift_upgrades_active upgrades i u found
        (by rwa [life.activationEpoch activated])
    · simp only [effectiveAt, processUpgrades_validators_of_electra (s := ⟨x.fork, advanced⟩)
        electra within upgrades]
    · rw [processUpgrades_eq_of_fork_le upgrades fixed]
  obtain ⟨last, done, balance, debt, slashed, raised⟩ := trace.slot_update advanceOk i
    (Array.getElem?_eq_some_iff.mp initial).1 balance high
  have tail : Run config checks x y := Run.nil.snoc (.slot ok)
  obtain ⟨z, located, mono⟩ := tail.validatorCap_mono caps
    i v initial
  have equal := Option.some.inj (located.symm.trans final)
  subst z
  have endpoint := (shared.append tail).effectiveBalance_capped genesis caps w
      (Array.mem_of_getElem? final)
  have old := capped.trans (UInt64.le_iff_toNat_le.mp mono)
  have current : effectiveAt y i ≤ (maxEffectiveBalanceAtFork preset y.fork w).toNat := by
    simpa [effectiveAt, final] using UInt64.le_iff_toNat_le.mp endpoint
  refine ⟨last, done, balance, debt, slashed, ?_, ?_, ?_⟩
  · rw [raised, ← kept]
    exact Nat.le_max_right _ _
  · rw [raised, ← kept]
    omega
  · rw [raised, ← kept]

/-- A slot extends the trace across its events and bounds the final effective balance. -/
private theorem FloorTrace.slot_step {g x m y : ForkedBeaconState preset}
    -- The run `shared` leads from `g` to `x`.
    (shared : Run config checks g x)
    -- The run `pre` leads from `x` to `m`.
    (pre : Run config checks x m)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The slot, with its upgrades, leads from `m` to `y`.
    (ok : advanceSlotAcross config checks m = .ok y)
    -- From Gloas the registry of `y` holds at most `2 ^ 40` validators.
    (small : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    -- The step does not cross into PQ.
    (within : PqUncrossed m.fork y.fork)
    -- The withdrawability delay of the config is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The slot records `events`.
    {events : List (BalanceEvent preset)} (replayed : (Step.slot ok).balanceEvents = .ok events)
    -- The key has the index `i`.
    (i : ValidatorIndex) (v u w : Validator)
    -- At `x` it is `v`.
    (initial : x.state.validators.data[i.toNat]? = some v)
    -- At `m` it is `u`.
    (middle : m.state.validators.data[i.toNat]? = some u)
    -- At `y` it is `w`.
    (final : y.state.validators.data[i.toNat]? = some w)
    -- If the key is slashed at `x`, its exit epoch is assigned.
    (assigned : v.slashed = true → v.exitEpoch ≠ FAR_FUTURE_EPOCH)
    -- The key has an assigned activation epoch, the step starts from Electra, or its fork is fixed.
    (route : (u.activationEpoch ≠ FAR_FUTURE_EPOCH ∨ .pectra ≤ m.fork) ∨
      y.fork ≤ m.fork)
    -- The key is not slashed at `x`, and the epoch of `m` lies in the short window after `x`.
    (window : (v.slashed = false ∧
      (getCurrentEpoch m.state).toNat < (getCurrentEpoch x.state).toNat +
      preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat -
        (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat) ∨
      -- Or it is slashed at `x`, and its delayed penalty falls due after the epoch of `m`.
      (v.slashed = true ∧ (getCurrentEpoch m.state).toNat +
        (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat < v.withdrawableEpoch.toNat))
    -- The slot ends at an epoch of at most `high + 1`.
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- Either `w` exits after `high + 1`, or `u` is withdrawable after it and the delay is positive.
    (retained : high + 1 < w.exitEpoch.toNat ∨
      (high + 1 < u.withdrawableEpoch.toNat ∧ 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat))
    -- No event is a fork crossing.
    (noCrossing : ∀ e ∈ events, e.source ≠ .crossing)
    -- The trace leads from the account `a` to the account `b`.
    {low base quotient : Nat} {a b : FloorAccount} (trace : FloorTrace low base quotient a b)
    -- The balance of `b` is that of the key at `m`.
    (balance : b.balance = actualBalanceAt m i.toNat)
    -- A slash recorded in `b` and the slashes of the events count at most one.
    (budget : (if b.slashedHigh.isSome then 1 else 0) +
      events.countP (floorSlash i.toNat) ≤ 1)
    -- The floor and the high-water mark of `b` fit the cap of `u` at `m`.
    (capped : max low b.high ≤ (maxEffectiveBalanceAtFork preset m.fork u).toNat)
    -- The effective balance of the key at `m` is at most the high-water mark of `b`.
    (effective : effectiveAt m i.toNat ≤ b.high) :
    -- The trace reaches two accounts, `before` and `last`.
    ∃ before last, FloorTrace low base quotient a before ∧
      FloorTrace low base quotient a last ∧
      -- The balance of `before` is that of the key once the slot of `m` is advanced.
      (∃ advanced, advanceSlot config checks m.state = .ok advanced ∧
        before.balance = actualBalanceAt ⟨m.fork, advanced⟩ i.toNat) ∧
      -- The balance of `last` is that of the key at `y`.
      last.balance = actualBalanceAt y i.toNat ∧ before.debt = last.debt ∧
      before.slashedHigh = last.slashedHigh ∧
      -- The debt of `last` adds the penalty debits and the partial payments to that of `b`.
      last.debt = b.debt + (events.map (floorPenaltyDebit i.toNat)).sum +
        (events.map (floorPartialDebit i)).sum ∧
      -- The high-water mark of `last` covers the effective balance of the key at `y`.
      effectiveAt y i.toNat ≤ last.high ∧
      -- The floor and that mark fit the cap of `w` at `y`.
      max low last.high ≤ (maxEffectiveBalanceAtFork preset y.fork w).toNat ∧
      -- The slash count of `last` is that of `b` plus the slashes of the events.
      (if last.slashedHigh.isSome then 1 else 0) =
        (if b.slashedHigh.isSome then 1 else 0) + events.countP (floorSlash i.toNat) ∧
      -- The mark of `last` is the larger of that of `b` and the effective balance at `y`.
      last.high = max b.high (effectiveAt y i.toNat) ∧
      -- The recorded slash of `last` is that of `b`, or one at the high-water mark of `b`.
      ∀ h, last.slashedHigh = some h → b.slashedHigh = some h ∨ h = b.high := by
  let step := Step.slot ok
  have holds := (run_justified_separated (shared.append pre) genesis).1
  obtain ⟨advanced, advanceOk, upgrades⟩ := bind_ok_iff.mp ok
  obtain ⟨p, first, second, path, split, empty, start, ends, linked,
    empty', _, _, _, crossed⟩ := step.balanceChain replayed
  have pathEq : step.balancePath = [m, ⟨m.fork, advanced⟩, y] := by
    simp [step, Step.balancePath, advanceOk, Except.toOption]
  have point : p = ⟨m.fork, advanced⟩ := by
    rw [pathEq] at path
    rcases path with ⟨impossible, _⟩ | same
    · simp at impossible
    · simpa using same.symm
  subst p
  have none : second = [] := List.eq_nil_iff_forall_not_mem.mpr (fun e member =>
    noCrossing e (split ▸ List.mem_append_right first member) (crossed pathEq e member))
  subst second
  simp only [List.append_nil] at split
  subst first
  have sites := step.balanceEvents_sites_any_fork
      within holds caps.compounding replayed
  have slash := slot_delayed_slashing_nondebit_general pre ok within caps holds delay replayed
    i v u initial middle assigned window
  obtain ⟨before, folded, nil, finish, debt, kept, used, marks⟩ :=
    trace.step_events_general step caps small within
    holds replayed i u w middle final high
    (fun e member => (sites e member).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans endEpoch)
    (fun e member pending => by
      have bound := (sites e member).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pending
      omega) retained noCrossing (List.Sublist.refl events)
    (linked.imp (fun _ _ h => h i.toNat))
    (fun e member => balance.trans (start e member i.toNat).symm) budget capped
    (fun e member source c prior balance _ _ => by
      obtain ⟨paid, validators⟩ := slash e member source
      have zero : floorSlash i.toNat e = false := by
        simp only [floorSlash, validators]
        cases found : e.before.state.validators.data[i.toNat]? with
        | none => simp
        | some z => cases z.slashed <;> simp
      exact ⟨{ c with balance := actualBalanceAt e.after i.toNat },
        prior.credit (by omega), rfl, by simp [floorPenaltyDebit, penaltyDebit,
          floorPartialDebit, source], rfl, by simp [zero]⟩)
  have atBefore : before.balance = actualBalanceAt ⟨m.fork, advanced⟩ i.toNat := by
    cases events with
    | nil => exact (nil rfl).trans (balance.trans (empty rfl i.toNat).symm)
    | cons e rest =>
      have found := List.getLast?_eq_some_getLast (l := e :: rest) (by simp)
      exact (finish _ found).trans (ends _ found i.toNat)
  obtain ⟨last, done, atLast, lastDebt, flag, effective, cap, lastHigh⟩ := folded.slot_transport
    (shared.append pre) genesis ok caps advanceOk upgrades within
      i.toNat u w middle final
      route atBefore (by simpa only [kept] using effective)
      (by simpa only [kept] using capped)
  have endBalance : actualBalanceAt y i.toNat = actualBalanceAt ⟨m.fork, advanced⟩ i.toNat := by
    by_cases electra : .pectra ≤ m.fork
    · have target : .pectra ≤ y.fork := Nat.le_trans electra (processUpgrades_fork_le (forked :=
        ⟨m.fork, advanced⟩) upgrades)
      have data := (processUpgrades_retained_data (s := ⟨m.fork, advanced⟩) electra
        within upgrades
          target).2.1
      simp only [actualBalanceAt, data]
    · exact empty' rfl i.toNat
  exact ⟨before, last, folded, done, ⟨advanced, advanceOk, atBefore⟩,
    atLast.trans (atBefore.trans endBalance.symm), lastDebt.symm,
    flag.symm, lastDebt.trans debt, effective, cap, by simpa only [flag] using used,
    by rw [lastHigh, kept], fun h hh => marks h (flag.symm.trans hh)⟩

/-- A step extends the floor trace and covers every state on its balance path. -/
theorem FloorTrace.step_general_of_route {g x m y : ForkedBeaconState preset}
    -- The run `shared` leads from `g` to `x`.
    (shared : Run config checks g x)
    -- The run `pre` leads from `x` to `m`.
    (pre : Run config checks x m)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The step `step` leads from `m` to `y`.
    (step : Step config checks m y)
    -- From Gloas `y` holds at most `2 ^ 40` validators, as EIP-6110 deposits number below `2 ^ 32`.
    (small : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    -- The step does not cross into PQ.
    (within : PqUncrossed m.fork y.fork)
    -- The withdrawability delay of the config is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The step records `events`.
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events)
    -- The key has the index `i`.
    (i : ValidatorIndex) (v u w : Validator)
    -- At `x` the key is `v`.
    (initial : x.state.validators.data[i.toNat]? = some v)
    -- At `m` it is `u`.
    (middle : m.state.validators.data[i.toNat]? = some u)
    -- At `y` it is `w`.
    (final : y.state.validators.data[i.toNat]? = some w)
    -- If the key is slashed at `x`, its exit epoch is assigned.
    (assigned : v.slashed = true → v.exitEpoch ≠ FAR_FUTURE_EPOCH)
    -- At `m` the key has an assigned activation epoch, or `m` is from Electra, or the fork is kept.
    (route : (u.activationEpoch ≠ FAR_FUTURE_EPOCH ∨ .pectra ≤ m.fork) ∨
      y.fork ≤ m.fork)
    -- In the first of two cases, the key is unslashed at `x`.
    (window : (v.slashed = false ∧
      -- The key is in the short slash window: `m` is before `x` plus the vector less half of it.
      (getCurrentEpoch m.state).toNat < (getCurrentEpoch x.state).toNat +
      preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat -
        (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat) ∨
      -- Its delayed penalty falls due after `m`: `m` plus half a vector is before its withdrawal.
      (v.slashed = true ∧ (getCurrentEpoch m.state).toNat +
        (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat < v.withdrawableEpoch.toNat))
    -- The epoch of `y` is at most `high + 1`.
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The key `w` exits after `high + 1`, or `u` is withdrawable only after it.
    (retained : high + 1 < w.exitEpoch.toNat ∨ high + 1 < u.withdrawableEpoch.toNat)
    -- No event is a fork crossing.
    (noCrossing : ∀ e ∈ events, e.source ≠ .crossing)
    -- The trace leads from the account `a` to the account `b`.
    {low base quotient : Nat} {a b : FloorAccount} (trace : FloorTrace low base quotient a b)
    -- The balance of `b` is that of the key at `m`.
    (balance : b.balance = actualBalanceAt m i.toNat)
    -- The account `b` records a slash only if the key is slashed at `m`.
    (consumed : (if b.slashedHigh.isSome then 1 else 0) ≤ if u.slashed then 1 else 0)
    -- The floor and the high-water mark of `b` are at most the cap of `u` at `m`.
    (capped : max low b.high ≤ (maxEffectiveBalanceAtFork preset m.fork u).toNat)
    -- The effective balance of the key at `m` is at most the high-water mark of `b`.
    (effective : effectiveAt m i.toNat ≤ b.high)
    -- The quotient is positive.
    (positive : 0 < quotient)
    -- It is at most the quotient of the minimum slashing penalty at the fork of `m`.
    (quotient_le : quotient ≤
      (EthLib.Consensus.parameters preset m.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat) :
    -- The trace reaches an account `last`.
    ∃ last, FloorTrace low base quotient a last ∧
      -- Its balance is that of the key at `y`.
      last.balance = actualBalanceAt y i.toNat ∧
      -- Its debt adds the penalty debits and the partial payments of the events to that of `b`.
      last.debt = b.debt + (events.map (floorPenaltyDebit i.toNat)).sum +
        (events.map (floorPartialDebit i)).sum ∧
      -- The effective balance of the key at `y` is at most the high-water mark of `last`.
      effectiveAt y i.toNat ≤ last.high ∧
      -- The floor and that mark are at most the cap of `w` at `y`.
      max low last.high ≤ (maxEffectiveBalanceAtFork preset y.fork w).toNat ∧
      -- The trace is marked slashed only if the key is slashed at `y`.
      (if last.slashedHigh.isSome then 1 else 0) ≤ (if w.slashed then 1 else 0) ∧
      -- Each state `p` on the balance path of the step has an account `c` on the trace.
      (∀ p ∈ step.balancePath, ∃ c, FloorTrace low base quotient a c ∧
        -- Its balance is that of the key at `p`, and its debt is at most that of `last`.
        c.balance = actualBalanceAt p i.toNat ∧ c.debt ≤ last.debt ∧
        -- It is marked slashed only if `last` is.
        (if c.slashedHigh.isSome then 1 else 0) ≤ (if last.slashedHigh.isSome then 1 else 0)) ∧
      -- The carried high-water mark rises at most to the effective balance after the step.
      last.high ≤ max b.high (effectiveAt y i.toNat) ∧
      -- A slash recorded in `last` is the one of `b`, or it marks the high-water mark of `b`.
      (∀ h, last.slashedHigh = some h → b.slashedHigh = some h ∨ h = b.high) ∧
      -- If the key is slashed at `m` and `b` records no slash, then `last` records none.
      (u.slashed = true → b.slashedHigh = none → last.slashedHigh = none) := by
  have holds := (run_justified_separated (shared.append pre) genesis).1
  have count := floorSlash_step_bound step caps within holds replayed i.toNat u w middle final
  have noNew : u.slashed = true → events.countP (floorSlash i.toNat) = 0 := fun slashed =>
    List.countP_eq_zero.mpr fun e member => by
      have sites := step.balanceEvents_sites_any_fork
        within holds caps.compounding replayed e member
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, first, _⟩ := sites
      obtain ⟨z, atEvent, was⟩ := first i.toNat u middle slashed
      simp [floorSlash, atEvent, was]
  have budget : (if b.slashedHigh.isSome then 1 else 0) +
      events.countP (floorSlash i.toNat) ≤ 1 := by
    have bound : (if w.slashed then 1 else 0) ≤ (1 : Nat) := by split <;> omega
    omega
  cases step with
  | @block fork s t engine signed due ok =>
    obtain ⟨last, done, balance', debt, kept, used, marks⟩ := trace.block_step small
      holds caps replayed i u w middle final high endEpoch
        (retained.imp_right (fun r => ⟨r, delay⟩)) balance budget capped effective
        positive quotient_le
    have tail : Run config checks ⟨fork, s⟩ ⟨fork, t⟩ := .snoc .nil (.block engine signed due ok)
    obtain ⟨z, located, mono⟩ := tail.validatorCap_mono caps
      i.toNat u middle
    have same := Option.some.inj (located.symm.trans final)
    subst z
    refine ⟨last, done, balance', debt, ?_, ?_, by omega, ?_, ?_, marks, ?_⟩
    · obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
      rw [kept, effectiveKept_processBlock run.processedOk i.toNat
        (Array.getElem?_eq_some_iff.mp middle).1]
      exact effective
    · rw [kept]; exact capped.trans (UInt64.le_iff_toNat_le.mp mono)
    · intro p member
      simp only [Step.balancePath, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact ⟨b, trace, balance, by omega, by omega⟩
      · exact ⟨last, done, balance', le_rfl, le_rfl⟩
    · rw [kept]
      exact Nat.le_max_left _ _
    · intro slashed noFlag
      cases flagLast : last.slashedHigh with
      | none => rfl
      | some _ => simp [flagLast, noFlag, noNew slashed] at used
  | slot ok =>
    obtain ⟨before, last, folded, done, ⟨advanced, advanceOk, atBefore⟩,
      balance', sameDebt, sameFlag, debt, effective, cap, used, raised, marks⟩ :=
      trace.slot_step shared pre genesis caps ok small within delay replayed i v u w initial
        middle final assigned route window high endEpoch
        (retained.imp_right (fun r => ⟨r, delay⟩)) noCrossing balance budget capped
        effective
    refine ⟨last, done, balance', debt, effective, cap, by omega, ?_, raised.le, marks, ?_⟩
    swap
    · intro slashed noFlag
      cases flagLast : last.slashedHigh with
      | none => rfl
      | some _ => simp [flagLast, noFlag, noNew slashed] at used
    intro p member
    simp only [Step.balancePath, advanceOk, Except.toOption, List.mem_cons,
      List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact ⟨b, trace, balance, by omega, by omega⟩
    · exact ⟨before, folded, atBefore, by omega, by rw [sameFlag]⟩
    · exact ⟨last, done, balance', le_rfl, le_rfl⟩

/-- Concrete Steps preserve the carried account and cover each balance-path point. -/
private theorem FloorTrace.step_general {g x m y : ForkedBeaconState preset}
    -- The run `shared` leads from `g` to `x`.
    (shared : Run config checks g x)
    -- The run `pre` leads from `x` to `m`.
    (pre : Run config checks x m)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The step `step` leads from `m` to `y`.
    (step : Step config checks m y)
    -- From Gloas the registry of `y` holds at most `2 ^ 40` validators.
    (small : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    -- The step does not cross into PQ.
    (within : PqUncrossed m.fork y.fork)
    -- The withdrawability delay of the config is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The step records `events`.
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events)
    -- The key has the index `i`.
    (i : ValidatorIndex) (v u w : Validator)
    -- At `x` the key is `v`.
    (initial : x.state.validators.data[i.toNat]? = some v)
    -- At `m` it is `u`.
    (middle : m.state.validators.data[i.toNat]? = some u)
    -- At `y` it is `w`.
    (final : y.state.validators.data[i.toNat]? = some w)
    -- If the key is slashed at `x`, its exit epoch is assigned.
    (assigned : v.slashed = true → v.exitEpoch ≠ FAR_FUTURE_EPOCH)
    -- The key has an assigned activation epoch at `m`.
    (activated : u.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- In the first of two cases, the key is unslashed at `x`.
    (window : (v.slashed = false ∧
      -- The key is in the short slash window: `m` is before `x` plus the vector less half of it.
      (getCurrentEpoch m.state).toNat < (getCurrentEpoch x.state).toNat +
      preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat -
        (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat) ∨
      -- Its delayed penalty falls due after `m`: `m` plus half a vector is before its withdrawal.
      (v.slashed = true ∧ (getCurrentEpoch m.state).toNat +
        (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat < v.withdrawableEpoch.toNat))
    -- The epoch of `y` is at most `high + 1`.
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The key `w` exits after `high + 1`.
    (retained : high + 1 < w.exitEpoch.toNat)
    -- No event is a fork crossing.
    (noCrossing : ∀ e ∈ events, e.source ≠ .crossing)
    -- The trace leads from the account `a` to the account `b`.
    {low base quotient : Nat} {a b : FloorAccount} (trace : FloorTrace low base quotient a b)
    -- The balance of `b` is that of the key at `m`.
    (balance : b.balance = actualBalanceAt m i.toNat)
    -- The account `b` records a slash only if the key is slashed at `m`.
    (consumed : (if b.slashedHigh.isSome then 1 else 0) ≤ if u.slashed then 1 else 0)
    -- The floor and the high-water mark of `b` are at most the cap of `u` at `m`.
    (capped : max low b.high ≤ (maxEffectiveBalanceAtFork preset m.fork u).toNat)
    -- The effective balance of the key at `m` is at most the high-water mark of `b`.
    (effective : effectiveAt m i.toNat ≤ b.high)
    -- The quotient is positive.
    (positive : 0 < quotient)
    -- It is at most the quotient of the minimum slashing penalty at the fork of `m`.
    (quotient_le : quotient ≤
      (EthLib.Consensus.parameters preset m.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat) :
    -- The trace reaches an account `last`.
    ∃ last, FloorTrace low base quotient a last ∧
      -- Its balance is that of the key at `y`.
      last.balance = actualBalanceAt y i.toNat ∧
      -- Its debt adds the penalty debits and the partial payments of the events to that of `b`.
      last.debt = b.debt + (events.map (floorPenaltyDebit i.toNat)).sum +
        (events.map (floorPartialDebit i)).sum ∧
      -- The effective balance of the key at `y` is at most the high-water mark of `last`.
      effectiveAt y i.toNat ≤ last.high ∧
      -- The floor and that mark are at most the cap of `w` at `y`.
      max low last.high ≤ (maxEffectiveBalanceAtFork preset y.fork w).toNat ∧
      -- The trace is marked slashed only if the key is slashed at `y`.
      (if last.slashedHigh.isSome then 1 else 0) ≤ (if w.slashed then 1 else 0) ∧
      -- Each state `p` on the balance path of the step has an account `c` on the trace.
      (∀ p ∈ step.balancePath, ∃ c, FloorTrace low base quotient a c ∧
        -- Its balance is that of the key at `p`, and its debt is at most that of `last`.
        c.balance = actualBalanceAt p i.toNat ∧ c.debt ≤ last.debt ∧
        -- It is marked slashed only if `last` is.
        (if c.slashedHigh.isSome then 1 else 0) ≤ (if last.slashedHigh.isSome then 1 else 0)) ∧
      -- The carried high-water mark rises at most to the effective balance after the step.
      last.high ≤ max b.high (effectiveAt y i.toNat) ∧
      -- A slash recorded in `last` is the one of `b`, or it marks the high-water mark of `b`.
      (∀ h, last.slashedHigh = some h → b.slashedHigh = some h ∨ h = b.high) ∧
      -- If the key is slashed at `m` and `b` records no slash, then `last` records none.
      (u.slashed = true → b.slashedHigh = none → last.slashedHigh = none) :=
  FloorTrace.step_general_of_route shared pre genesis caps step small within delay replayed i v
    u w initial middle final assigned (Or.inl (Or.inl activated)) window high endEpoch
    (Or.inl retained)
        noCrossing trace
    balance
    consumed capped effective positive quotient_le

/-- Concrete Steps preserve the carried account and cover each balance-path point. -/
theorem FloorTrace.step {g x m y : ForkedBeaconState preset}
    -- The run `shared` leads from `g` to `x`.
    (shared : Run config checks g x)
    -- The run `pre` leads from `x` to `m`.
    (pre : Run config checks x m)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The step `step` leads from `m` to `y`.
    (step : Step config checks m y)
    -- From Gloas `y` holds at most `2 ^ 40` validators, as EIP-6110 deposits number below `2 ^ 32`.
    (small : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    -- The step does not cross into PQ.
    (within : PqUncrossed m.fork y.fork)
    -- The withdrawability delay of the config is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The step records `events`.
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events)
    -- The key has the index `i`.
    (i : ValidatorIndex) (v u w : Validator)
    -- At `x` the key is `v`.
    (initial : x.state.validators.data[i.toNat]? = some v)
    -- At `m` it is `u`.
    (middle : m.state.validators.data[i.toNat]? = some u)
    -- At `y` it is `w`.
    (final : y.state.validators.data[i.toNat]? = some w)
    -- The key is unslashed at `x`.
    (unslashed : v.slashed = false)
    -- The key has an assigned activation epoch at `m`.
    (activated : u.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- The key is in the short slash window: `m` is before `x` plus the vector less half of it.
    (short : (getCurrentEpoch m.state).toNat < (getCurrentEpoch x.state).toNat +
      preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat -
        (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat)
    -- The epoch of `y` is at most `high + 1`.
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The key `w` exits after `high + 1`.
    (retained : high + 1 < w.exitEpoch.toNat)
    -- No event is a fork crossing.
    (noCrossing : ∀ e ∈ events, e.source ≠ .crossing)
    -- The trace leads from the account `a` to the account `b`.
    {low base quotient : Nat} {a b : FloorAccount} (trace : FloorTrace low base quotient a b)
    -- The balance of `b` is that of the key at `m`.
    (balance : b.balance = actualBalanceAt m i.toNat)
    -- The account `b` records a slash only if the key is slashed at `m`.
    (consumed : (if b.slashedHigh.isSome then 1 else 0) ≤ if u.slashed then 1 else 0)
    -- The floor and the high-water mark of `b` are at most the cap of `u` at `m`.
    (capped : max low b.high ≤ (maxEffectiveBalanceAtFork preset m.fork u).toNat)
    -- The effective balance of the key at `m` is at most the high-water mark of `b`.
    (effective : effectiveAt m i.toNat ≤ b.high)
    -- The quotient is positive.
    (positive : 0 < quotient)
    -- It is at most the quotient of the minimum slashing penalty at the fork of `m`.
    (quotient_le : quotient ≤
      (EthLib.Consensus.parameters preset m.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat) :
    -- The trace reaches an account `last`.
    ∃ last, FloorTrace low base quotient a last ∧
      -- Its balance is that of the key at `y`.
      last.balance = actualBalanceAt y i.toNat ∧
      -- Its debt adds the penalty debits and the partial payments of the events to that of `b`.
      last.debt = b.debt + (events.map (floorPenaltyDebit i.toNat)).sum +
        (events.map (floorPartialDebit i)).sum ∧
      -- The effective balance of the key at `y` is at most the high-water mark of `last`.
      effectiveAt y i.toNat ≤ last.high ∧
      -- The floor and that mark are at most the cap of `w` at `y`.
      max low last.high ≤ (maxEffectiveBalanceAtFork preset y.fork w).toNat ∧
      -- The trace is marked slashed only if the key is slashed at `y`.
      (if last.slashedHigh.isSome then 1 else 0) ≤ (if w.slashed then 1 else 0) ∧
      -- Each state `p` on the balance path of the step has an account `c` on the trace.
      ∀ p ∈ step.balancePath, ∃ c, FloorTrace low base quotient a c ∧
        -- Its balance is that of the key at `p`, and its debt is at most that of `last`.
        c.balance = actualBalanceAt p i.toNat ∧ c.debt ≤ last.debt ∧
        -- It is marked slashed only if `last` is.
        (if c.slashedHigh.isSome then 1 else 0) ≤ (if last.slashedHigh.isSome then 1 else 0) := by
  obtain ⟨last, done, balance', debt, effective', cap, used, path, -, -, -⟩ :=
    trace.step_general shared pre genesis caps step small within delay replayed i v u w initial
      middle final (fun slashed => absurd slashed (by simp [unslashed])) activated
      (.inl ⟨unslashed, short⟩) high endEpoch retained noCrossing balance consumed capped effective
      positive quotient_le
  exact ⟨last, done, balance', debt, effective', cap, used, path⟩

/-- The numeric guard keeps every bounded reachable endpoint in the starting fork regime.

It holds for either value of the Gloas flag of the guard. -/
theorem guarded_fork_regime {g x y : ForkedBeaconState preset} {gloas : Bool}
    (reached : Run config checks g y)
    (genesis : Genesis (config := config) (checks := checks) g)
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (guard : aprioriGuardAtWith config gloas x high) :
    ((0 < preElectraEpochs config x high) ↔ x.fork < .pectra) ∧
      (.pectra ≤ x.fork ∨ y.fork < .pectra) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, crossing⟩ := guard
  have forks : (0 < preElectraEpochs config x high) ↔ x.fork < .pectra := by
    by_cases before : x.fork < .pectra
    · simp only [before, iff_true]
      unfold preElectraEpochs
      simp only [before, ↓reduceIte]
      split_ifs <;> omega
    · simp [preElectraEpochs, before]
  refine ⟨forks, ?_⟩
  by_cases electra : .pectra ≤ x.fork
  · exact .inl electra
  · right
    have before := Nat.lt_of_not_ge electra
    have ends := crossing.resolve_left (Nat.ne_of_gt (forks.mpr before))
    have late : high + 1 < config.ELECTRA_FORK_EPOCH.toNat := by
      simp only [preElectraEpochs, driftHorizon] at ends
      split_ifs at ends <;> omega
    apply Nat.lt_of_not_ge
    intro electraY
    have epoch := reachable_electra_epoch reached genesis electraY
    omega

end

end EthLib.Consensus.DirectSafety.Apriori.Internal
