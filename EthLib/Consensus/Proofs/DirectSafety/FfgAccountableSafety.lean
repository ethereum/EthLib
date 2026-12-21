module

public import EthLib.Consensus.Proofs.DirectSafety.FfgSlashedNames
public import EthLib.Consensus.Proofs.DirectSafety.FfgWeightChange
public import EthLib.Consensus.Proofs.Transition.FfgSlackChurn
public import EthLib.Consensus.Proofs.Models.Ffg.AccountableSafety
public import EthLib.Consensus.Proofs.Transition.FfgRun
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Models.Ffg.Monotonicity
import EthLib.Consensus.Proofs.Transition.RootLinks
import EthLib.Consensus.Proofs.Transition.Slot

/-!
# Proofs: Casper FFG accountable safety on the beacon chain, from Electra

Conflicting finalized checkpoints give slashable validators, whose stake at `x` is bounded below.

Along one chain, the weights come from every chain between two states, the sets from one chain.

Along two validated runs that fork at `x`, each branch gives the weights and sets it records.

The model is Gasper §8.6 and its Theorem 8.3, with slack links.

The paper is [arXiv 2003.03052v3](https://arxiv.org/abs/2003.03052v3).
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Models

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A state of the chain from `first` to `last` at the last slot of an epoch in `[lo, hi + 1]`.

A slot step of the chain follows it toward `last`.

Each weight of a checkpoint of an epoch in `[lo, hi]` is the effective balances of such a state. -/
def WindowState (config : Config) (checks : SignatureChecks) (first last : ForkedBeaconState preset)
    (lo hi : Nat) (forked : ForkedBeaconState preset) : Prop :=
  Relation.ReflTransGen (ChainStep config checks) first forked ∧
    (∃ after, ChainStep config checks forked after ∧ after.state.slot ≠ forked.state.slot ∧
      Relation.ReflTransGen (ChainStep config checks) after last) ∧
    (forked.state.slot + 1) % preset.SLOTS_PER_EPOCH = 0 ∧
    lo ≤ (getCurrentEpoch forked.state).toNat ∧ (getCurrentEpoch forked.state).toNat ≤ hi + 1

/-- One step of a chain advances the slot by one, or keeps it. -/
theorem chainStep_slot {forked after : ForkedBeaconState preset}
    (step : ChainStep config checks forked after) :
    after.state.slot.toNat = forked.state.slot.toNat + 1 ∨
      after.state.slot = forked.state.slot := by
  cases step with
  | slot computed => exact .inl (advanceSlotAcross_cases computed).1
  | block _ _ _ applied =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps applied
    exact .inr (processBlock_slot blockRun.processedOk)

/-- A run of steps of a chain never moves the slot back. -/
theorem slot_le_of_chainSteps {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last) :
    first.state.slot.toNat ≤ last.state.slot.toNat := by
  induction steps with
  | refl => exact Nat.le_refl _
  | tail _ step more =>
    rcases chainStep_slot step with moved | same
    · omega
    · rw [same]
      exact more

/-- No run from `x` reaches a state that a slot-moving chain step leads from toward `x`. -/
theorem not_run_of_chainSteps_of_slot_ne {y z x : ForkedBeaconState preset}
    -- One chain step leads from `y` to `z`, moving the slot.
    (step : ChainStep config checks y z) (moved : z.state.slot ≠ y.state.slot)
    -- Chain steps lead from `z` to `x`.
    (toX : Relation.ReflTransGen (ChainStep config checks) z x)
    -- A run leads from `x` back to `y`.
    (run : Run config checks x y) :
    -- No such run exists.
    False := by
  have up : z.state.slot.toNat = y.state.slot.toNat + 1 :=
    (chainStep_slot step).resolve_right moved
  have mid := slot_le_of_chainSteps toX
  have back := run.slot_le
  omega

/-- A state reached from `x` by a run that also leads to `x` on a chain sits at the slot of `x`. -/
theorem slot_eq_of_run_of_chainSteps {x y : ForkedBeaconState preset}
    -- A run leads from `x` to `y`.
    (run : Run config checks x y)
    -- Chain steps lead from `y` back to `x`.
    (steps : Relation.ReflTransGen (ChainStep config checks) y x) :
    -- Both states sit at the same slot.
    y.state.slot = x.state.slot := by
  have back := run.slot_le
  have fwd := slot_le_of_chainSteps steps
  exact UInt64.toNat_inj.mp (by omega)

/-- Every chain step from a state reached by a run from `x` back to `x` keeps the slot. -/
theorem chainSteps_slot_eq_of_run {x y : ForkedBeaconState preset}
    -- A run leads from `x` to `y`.
    (run : Run config checks x y)
    -- Chain steps lead from `y` back to `x`.
    (steps : Relation.ReflTransGen (ChainStep config checks) y x) :
    -- Every step of the chain keeps the slot.
    Relation.ReflTransGen
      (fun forked after => ChainStep config checks forked after ∧
        after.state.slot = forked.state.slot) y x := by
  have back := run.slot_le
  refine chainSteps_and steps fun forked after toForked step toX => ?_
  have before := slot_le_of_chainSteps toForked
  have rest := slot_le_of_chainSteps toX
  rcases chainStep_slot step with moved | same
  · omega
  · exact same

/-- No window state at or after the epoch of `x` precedes `x` through a slot-moving chain step. -/
theorem WindowState.not_chainSteps_of_slot_ne {first last x forked after : ForkedBeaconState preset}
    {lo hi : Nat}
    -- `forked` is a window state of the chain from `first` to `last`.
    (window : WindowState config checks first last lo hi forked)
    -- The lower epoch of the window is at least the current epoch of `x`.
    (fromX : (getCurrentEpoch x.state).toNat ≤ lo)
    -- One chain step leads from `forked` to `after`, moving the slot.
    (step : ChainStep config checks forked after) (moved : after.state.slot ≠ forked.state.slot)
    -- Chain steps lead from `after` to `x`.
    (toX : Relation.ReflTransGen (ChainStep config checks) after x) :
    -- No such chain to `x` exists.
    False := by
  obtain ⟨-, -, boundary, lower, -⟩ := window
  have up : after.state.slot.toNat = forked.state.slot.toNat + 1 :=
    (chainStep_slot step).resolve_right moved
  have reach := slot_le_of_chainSteps toX
  have bound := after.state.slot.toNat_lt
  -- The window state is at the last slot of its epoch, so the slot step enters the next epoch.
  have nat : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 := by
    have := congrArg UInt64.toNat boundary
    rw [UInt64.toNat_mod, UInt64.toNat_add, UInt64.toNat_one] at this
    have lt : forked.state.slot.toNat + 1 < 18446744073709551616 := by omega
    simpa [Nat.mod_eq_of_lt lt] using this
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | pos
    · rw [zero, Nat.mod_zero] at nat
      omega
    · exact pos
  have next : (forked.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat =
      forked.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat + 1 :=
    Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero nat)
  have mono : (forked.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤
      x.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat :=
    Nat.div_le_div_right (by omega)
  rw [getCurrentEpoch_toNat] at fromX lower
  omega

open scoped Classical in
/-- The change of a weight from the reference of `x`, plus twice its slack, is at most the error. -/
private theorem change_add_slack_le {g x u v last : ForkedBeaconState preset}
    -- A chain step leads from `u` to `v`.
    (step : ChainStep config checks u v)
    -- Chain steps lead from `v` to `last`.
    (toLast : Relation.ReflTransGen (ChainStep config checks) v last)
    -- A run from genesis reaches `x`, and a run from `x` reaches `u`.
    (shared : Run config checks g x) (pre : Run config checks x u)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The fork of `x` is Electra or later.
    (electra : .pectra ≤ x.fork)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The seed lookahead is at least one epoch.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The guard of the window through `high + 1` holds at `x`.
    {high : Nat} (guard : Apriori.forkGuardAt config x high) {epoch : Epoch}
    -- The epoch is the current or previous one of `u`.
    (recent : epoch = getCurrentEpoch u.state ∨ epoch = getPreviousEpoch u.state)
    -- The epoch is at or after the current epoch of `x`.
    (later : (getCurrentEpoch x.state).toNat ≤ epoch.toNat)
    -- The current epoch of `u` is at most `high + 1`.
    (window : (getCurrentEpoch u.state).toNat ≤ high + 1)
    -- From Gloas the registry of `u` has at most `2^40` keys.
    (room : .glamsterdam ≤ u.fork → u.state.validators.data.size ≤ 2 ^ 40)
    (exitCap cap big : Nat)
    -- The run from `x` reads exit churns of at most `exitCap`.
    (exitRates : ∀ {a b : ForkedBeaconState preset} (inner : Step config checks a b),
      pre.Contains inner → ∀ rate : Gwei,
        exitChurnLimitAtFork config a.state = .ok rate → rate.toNat ≤ exitCap)
    -- It reads consolidation churns of at most `cap`.
    (rates : ∀ site ∈ pre.consolidationSites, ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
      getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap)
    -- Each of its charges is at most `big`.
    (bounded : ∀ charge ∈ pre.departureCharges, charge.amount ≤ big)
    {inherited rise slashed : Nat}
    -- The exits set at `x` for the next epoch are at most `inherited`.
    (exits : stake (fun i => balanceAt u.state i.toNat)
          (((getActiveValidatorIndices u.state epoch).toFinset \
            (getActiveValidatorIndices u.state (epoch + 1)).toFinset).filter
              fun i => ∃ old, x.state.validators.data[i.toNat]? = some old ∧
                old.exitEpoch.toNat = (epoch + 1).toNat) ≤ inherited)
    -- The rise that the run from `x` charges is at most `rise`.
    (rose : pre.departureRise (· = (epoch + 1).toNat) ≤ rise)
    -- The two slashed terms add at most `slashed`.
    (charged : 2 * stake (fun i => balanceAt x.state i.toNat)
          (slashedIn u.state (unslashedSetAt x.state)) +
        stake (fun i => balanceAt u.state i.toNat)
          (slashedIn u.state (activeSetAt last.state epoch.toNat)) ≤ slashed) :
    -- The change since `x`, plus twice the slack, is at most the drift, `slashed` and the queues.
    stake (supported (unslashedSetAt x.state) (fun i => balanceAt x.state i.toNat))
        (activeSetAt last.state epoch.toNat \ unslashedSetAt x.state) +
      2 * stake (supported (unslashedSetAt x.state) (fun i => balanceAt x.state i.toNat))
        (unslashedSetAt x.state \ activeSetAt last.state epoch.toNat) +
      weightChange (supported (unslashedSetAt x.state) (fun i => balanceAt x.state i.toNat))
        (fun i => balanceAt u.state i.toNat) (activeSetAt last.state epoch.toNat) +
      2 * stake (fun i => balanceAt u.state i.toNat)
        (activeSetAt last.state epoch.toNat \ activeSetAt last.state (epoch.toNat + 1)) ≤
    Apriori.forkDrift (config := config) x high + slashed +
      2 * (max (exitCap + big) (x.state.exitBalanceToConsume electra).toNat +
        max (cap + big) (x.state.consolidationBalanceToConsume electra).toNat +
        inherited + rise) := by
  have indexable :=
    (Run.invariant (Genesis.invariant genesis) (shared.append pre)).registryIndexable
  -- The change bound and the slack bound read the same state and epoch.
  have change := change_le_forkDrift_of_chainSteps step toLast recent shared pre genesis
    parameters caps aligned twoSlots room window guard later
  have slack := stake_sdiff_activeSetAt_le_of_rates (.head step toLast) pre electra twoSlots
    maxLookahead exitCap cap big indexable exitRates rates bounded recent
  -- The queues at `x` and the rise bound the allowance of the slack.
  have queues := pre.departureAllowance_le electra exitCap cap big (epoch + 1).toNat
  omega

open scoped Classical in
/-- Conflicting finalized checkpoints along one chain have slashable validators, from Electra. -/
theorem accountable_safety_slack_of_runs {β : Type*} [Preorder β] {block : Root → β}
    {first last : ForkedBeaconState preset} {genesisBlock : β}
    {votes : Set (Models.Ffg.Vote ValidatorIndex β)} {c₁ c₂ : Models.Ffg.Checkpoint β}
    -- The checkpoint `c₁` is finalized by slack links of the refinement along a chain.
    (h₁ : Models.Ffg.SlackFinalized (fun c => activeSetAt last.state c.epoch)
      (fun c => activeSetAt last.state (c.epoch + 1))
      (justifyingBalances config checks block first last) genesisBlock votes c₁)
    -- The checkpoint `c₂` is finalized by slack links of the same refinement.
    (h₂ : Models.Ffg.SlackFinalized (fun c => activeSetAt last.state c.epoch)
      (fun c => activeSetAt last.state (c.epoch + 1))
      (justifyingBalances config checks block first last) genesisBlock votes c₂)
    -- The blocks of the two checkpoints conflict.
    (hc : Models.Ffg.Conflicting c₁.block c₂.block)
    -- A run from genesis reaches a state `x`.
    {g x : ForkedBeaconState preset} (shared : Run config checks g x)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The fork of `x` is Electra or later.
    (electra : .pectra ≤ x.fork)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The seed lookahead is at least one epoch.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- Assume the guard of the window through `high + 1` holds at `x`.
    {high : Nat} (guard : Apriori.forkGuardAt config x high)
    -- Assume both checkpoints lie at or after the current epoch of `x`.
    (from_x : (getCurrentEpoch x.state).toNat ≤ min c₁.epoch c₂.epoch)
    -- Assume both checkpoints lie at or before `high`.
    (to_high : max c₁.epoch c₂.epoch ≤ high)
    -- Assume a run from `x` reaches each state of the window, which follows `x` on the chain.
    (runTo : ∀ forked, WindowState config checks first last (min c₁.epoch c₂.epoch)
      (max c₁.epoch c₂.epoch) forked → Run config checks x forked)
    -- Assume that from Gloas the registry of each such state has at most `2^40` keys.
    (room : ∀ forked, WindowState config checks first last (min c₁.epoch c₂.epoch)
      (max c₁.epoch c₂.epoch) forked →
      .glamsterdam ≤ forked.fork → forked.state.validators.data.size ≤ 2 ^ 40)
    (exitCap cap big : Nat)
    -- Assume each run reads an exit churn of at most `exitCap` at the start of each step.
    (exitRates : ∀ forked window {u w : ForkedBeaconState preset}
      (step : Step config checks u w), (runTo forked window).Contains step →
      ∀ rate : Gwei, exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap)
    -- Assume it reads a consolidation churn of at most `cap` at each site.
    (rates : ∀ forked window, ∀ site ∈ (runTo forked window).consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap)
    -- Assume each of its charges is at most `big`.
    (bounded : ∀ forked window, ∀ charge ∈ (runTo forked window).departureCharges,
      charge.amount ≤ big)
    (inherited : Nat)
    -- Assume the exits already set at `x` for the next epoch are at most `inherited`.
    (inheritedExits : ∀ forked, WindowState config checks first last (min c₁.epoch c₂.epoch)
      (max c₁.epoch c₂.epoch) forked → ∀ epoch : Epoch,
      (epoch = getCurrentEpoch forked.state ∨ epoch = getPreviousEpoch forked.state) →
      stake (fun i => balanceAt forked.state i.toNat)
          (((getActiveValidatorIndices forked.state epoch).toFinset \
            (getActiveValidatorIndices forked.state (epoch + 1)).toFinset).filter
              fun i => ∃ old, x.state.validators.data[i.toNat]? = some old ∧
                old.exitEpoch.toNat = (epoch + 1).toNat) ≤ inherited)
    (rise : Nat)
    -- Assume the rise of the balances that each run charges for that epoch is at most `rise`.
    (rises : ∀ forked window, ∀ epoch : Epoch,
      (epoch = getCurrentEpoch forked.state ∨ epoch = getPreviousEpoch forked.state) →
      (runTo forked window).departureRise (· = (epoch + 1).toNat) ≤ rise)
    (slashed : Nat)
    -- Assume the two terms of the validators slashed at each such state add at most `slashed`.
    (slashedTerms : ∀ forked, WindowState config checks first last (min c₁.epoch c₂.epoch)
      (max c₁.epoch c₂.epoch) forked → ∀ epoch : Epoch,
      (epoch = getCurrentEpoch forked.state ∨ epoch = getPreviousEpoch forked.state) →
      2 * stake (fun i => balanceAt x.state i.toNat)
          (slashedIn forked.state (unslashedSetAt x.state)) +
        stake (fun i => balanceAt forked.state i.toNat)
          (slashedIn forked.state (activeSetAt last.state epoch.toNat)) ≤ slashed) :
    -- Two checkpoints `l` and `r` exist.
    ∃ l r : Models.Ffg.Checkpoint β,
      -- The epoch of `l` lies between the epochs of `c₁` and `c₂`.
      min c₁.epoch c₂.epoch ≤ l.epoch ∧ l.epoch ≤ max c₁.epoch c₂.epoch ∧
      -- The epoch of `r` lies between the epochs of `c₁` and `c₂`.
      min c₁.epoch c₂.epoch ≤ r.epoch ∧ r.epoch ≤ max c₁.epoch c₂.epoch ∧
      -- The checkpoint `l` is justified by slack links of the refinement.
      Models.Ffg.SlackJustified (fun c => activeSetAt last.state c.epoch)
        (fun c => activeSetAt last.state (c.epoch + 1))
        (justifyingBalances config checks block first last) genesisBlock votes l ∧
      -- The checkpoint `r` is justified by slack links of the refinement.
      Models.Ffg.SlackJustified (fun c => activeSetAt last.state c.epoch)
        (fun c => activeSetAt last.state (c.epoch + 1))
        (justifyingBalances config checks block first last) genesisBlock votes r ∧
      -- The unslashed active stake of `x` is at most three times a slashable stake, plus an error.
      stake (fun i => balanceAt x.state i.toNat) (unslashedSetAt x.state) ≤
        -- It counts the slashable validators active at `l` and `r` at `last`, unslashed at `x`.
        3 * stake (fun i => balanceAt x.state i.toNat)
          ({v ∈ activeSetAt last.state l.epoch ∩ activeSetAt last.state r.epoch |
            Models.Ffg.Slashable votes v} ∩ unslashedSetAt x.state) +
        -- The error is `2 * (drift + slashed + 2 * (queues + inherited + rise))`.
        2 * (Apriori.forkDrift (config := config) x high + slashed +
          -- Each queue term is the larger of its cap plus `big` and its balance to consume at `x`.
          2 * (max (exitCap + big) (x.state.exitBalanceToConsume electra).toNat +
            max (cap + big) (x.state.consolidationBalanceToConsume electra).toNat +
            -- The error ends with `inherited` and `rise`; the bound says little when it is large.
            inherited + rise)) := by
  let V₀ := unslashedSetAt x.state
  let w₀ := supported V₀ (fun i => balanceAt x.state i.toNat)
  obtain ⟨l, r, lo₁, hi₁, lo₂, hi₂, hl, hr, bound⟩ :=
    Models.Ffg.accountable_safety_of_change_slack h₁ h₂ hc V₀ w₀
      (Apriori.forkDrift (config := config) x high + slashed +
        2 * (max (exitCap + big) (x.state.exitBalanceToConsume electra).toNat +
          max (cap + big) (x.state.consolidationBalanceToConsume electra).toNat +
            inherited + rise))
      fun c low high' _ w member => by
      -- Open the weight as a state at the last slot of an epoch, and the epoch it reads.
      obtain ⟨forked, after, reach, step, moves, toLast, ends, rfl, epoch, recent, epochEq⟩ :=
        exists_state_of_mem_justifyingBalances member
      have previous := getPreviousEpoch_toNat forked.state
      have current : epoch.toNat ≤ (getCurrentEpoch forked.state).toNat ∧
          (getCurrentEpoch forked.state).toNat ≤ epoch.toNat + 1 := by
        rcases recent with h | h <;> rw [h] <;> omega
      -- That state lies in the window, so the caller gives a run from `x` to it.
      have window : WindowState config checks first last (min c₁.epoch c₂.epoch)
          (max c₁.epoch c₂.epoch) forked :=
        ⟨reach, ⟨after, step, moves, toLast⟩, ends, by omega, by omega⟩
      rw [epochEq]
      -- Slots never fall on a run and a window state's next step moves its slot, so it follows `x`.
      exact change_add_slack_le step toLast shared (runTo forked window) genesis electra
        parameters caps aligned twoSlots maxLookahead guard recent (by omega) (by omega)
        (room forked window) exitCap cap big (exitRates forked window) (rates forked window)
        (bounded forked window) (inheritedExits forked window epoch recent)
        (rises forked window epoch recent) (slashedTerms forked window epoch recent)
  refine ⟨l, r, lo₁, hi₁, lo₂, hi₂, hl, hr, ?_⟩
  -- The reference weights are the effective balances of `x` on its unslashed set, zero outside.
  rwa [stake_supported, stake_supported, Finset.inter_self] at bound

/-- The caller bounds after `x` other than the slashed one.

The inherited exits and the rises are read at epochs `lo` to `hi`. -/
structure RunWindowQueueBounds (config : Config) (checks : SignatureChecks)
    {x last : ForkedBeaconState preset} (tail : Run config checks x last) (lo hi : Nat)
    (exitCap cap big inherited rise : Nat) : Prop where
  /-- From Gloas the registry of `last` has at most `2^40` keys. -/
  room : .glamsterdam ≤ last.fork → last.state.validators.data.size ≤ 2 ^ 40
  /-- Each step reads an exit churn of at most `exitCap`. -/
  exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
    tail.Contains step → ∀ rate : Gwei,
      exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap
  /-- Each site reads a consolidation churn of at most `cap`. -/
  rates : ∀ site ∈ tail.consolidationSites, ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
    getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap
  /-- Each charge is at most `big`. -/
  bounded : ∀ charge ∈ tail.departureCharges, charge.amount ≤ big
  /-- Where a step leaves its epoch, exits set at `x` weigh at most `inherited`. -/
  inheritedExits : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
    tail.Contains step → getCurrentEpoch u.state < getCurrentEpoch w.state →
    ∀ epoch : Epoch, (epoch = getCurrentEpoch u.state ∨ epoch = getPreviousEpoch u.state) →
    lo ≤ epoch.toNat → epoch.toNat ≤ hi →
    stake (fun i => balanceAt u.state i.toNat)
        (((getActiveValidatorIndices u.state epoch).toFinset \
          (getActiveValidatorIndices u.state (epoch + 1)).toFinset).filter
            fun i => ∃ old, x.state.validators.data[i.toNat]? = some old ∧
              old.exitEpoch.toNat = (epoch + 1).toNat) ≤ inherited
  /-- There, the rise that the run from `x` to that step charges is at most `rise`. -/
  rises : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w)
    (pre : Run config checks x u) (post : Run config checks w last),
    tail = (pre.snoc step).append post → getCurrentEpoch u.state < getCurrentEpoch w.state →
    ∀ epoch : Epoch, (epoch = getCurrentEpoch u.state ∨ epoch = getPreviousEpoch u.state) →
    lo ≤ epoch.toNat → epoch.toNat ≤ hi →
    pre.departureRise (· = (epoch + 1).toNat) ≤ rise

/-- The caller bounds after `x`; the exit, rise and slashed bounds are at epochs `lo` to `hi`. -/
structure RunWindowBounds (config : Config) (checks : SignatureChecks)
    {x last : ForkedBeaconState preset} (tail : Run config checks x last) (lo hi : Nat)
    (exitCap cap big inherited rise slashed : Nat) : Prop
    extends RunWindowQueueBounds config checks tail lo hi exitCap cap big inherited rise where
  /-- Where a step leaves its epoch, the terms of the keys slashed there add at most `slashed`. -/
  slashedTerms : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
    tail.Contains step → getCurrentEpoch u.state < getCurrentEpoch w.state →
    ∀ epoch : Epoch, (epoch = getCurrentEpoch u.state ∨ epoch = getPreviousEpoch u.state) →
    lo ≤ epoch.toNat → epoch.toNat ≤ hi →
    2 * stake (fun i => balanceAt x.state i.toNat)
        (slashedIn u.state (unslashedSetAt x.state)) +
      stake (fun i => balanceAt u.state i.toNat)
        (slashedIn u.state (activeSetAt last.state epoch.toNat)) ≤ slashed

open scoped Classical in
/-- The change bound of a weight of a run through `x`, with the active sets of its last state. -/
private theorem change_add_slack_le_of_run {β : Type*} {block : Root → β}
    {g x last : ForkedBeaconState preset}
    -- A run from genesis reaches `x`, and goes on to `last`.
    (shared : Run config checks g x) (tail : Run config checks x last)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The fork of `x` is Electra or later.
    (electra : .pectra ≤ x.fork)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The seed lookahead is at least one epoch.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The guard of the window through `high + 1` holds at `x`.
    {high : Nat} (guard : Apriori.forkGuardAt config x high) {lo hi : Nat}
    -- The window from `lo` to `hi` starts at or after the current epoch of `x`.
    (from_x : (getCurrentEpoch x.state).toNat ≤ lo)
    -- The window ends at or before `high`.
    (to_high : hi ≤ high)
    {exitCap cap big inherited rise slashed : Nat}
    -- The run after `x` meets the caller bounds of that window.
    (bounds : RunWindowBounds config checks tail lo hi exitCap cap big inherited rise slashed)
    -- The epoch of the checkpoint `c` is at least `lo`.
    {c : Models.Ffg.Checkpoint β} (low : lo ≤ c.epoch)
    -- The epoch of `c` is at most `hi`.
    (up : c.epoch ≤ hi)
    -- The run through `x` records `w` as a weight of `c`.
    {w : ValidatorIndex → ℕ} (member : w ∈ (shared.append tail).checkpointWeights block c) :
    -- The change since `x`, plus twice the slack, is at most the drift, `slashed` and the queues.
    stake (supported (unslashedSetAt x.state) (fun i => balanceAt x.state i.toNat))
        (activeSetAt last.state c.epoch \ unslashedSetAt x.state) +
      2 * stake (supported (unslashedSetAt x.state) (fun i => balanceAt x.state i.toNat))
        (unslashedSetAt x.state \ activeSetAt last.state c.epoch) +
      weightChange (supported (unslashedSetAt x.state) (fun i => balanceAt x.state i.toNat)) w
        (activeSetAt last.state c.epoch) +
      2 * stake w (activeSetAt last.state c.epoch \ activeSetAt last.state (c.epoch + 1)) ≤
    Apriori.forkDrift (config := config) x high + slashed +
      2 * (max (exitCap + big) (x.state.exitBalanceToConsume electra).toNat +
        max (cap + big) (x.state.consolidationBalanceToConsume electra).toNat +
        inherited + rise) := by
  -- Open the weight as the state before a step of the run that leaves its epoch.
  obtain ⟨u, v, step, contained, moves, epoch, root, recent, -, rfl, rfl⟩ := member
  have previous := getPreviousEpoch_toNat u.state
  have current : epoch.toNat ≤ (getCurrentEpoch u.state).toNat ∧
      (getCurrentEpoch u.state).toNat ≤ epoch.toNat + 1 := by
    rcases recent with h | h <;> rw [h] <;> omega
  dsimp only at low up ⊢
  -- That step leaves an epoch at or after that of `x`, so it lies after `x`.
  have inTail := Run.contains_append_right_of_le_epoch shared tail contained moves
    (UInt64.le_iff_toNat_le.mpr (by omega))
  obtain ⟨pre, post, split⟩ := tail.contains_split step inTail
  -- The part of the tail after that step is a chain to `last`.
  have toLast : Relation.ReflTransGen (ChainStep config checks) v last := post.chainSteps
  -- The steps, sites and charges of the run from `x` to that state are those of the tail.
  have prefixSteps : ∀ {a b : ForkedBeaconState preset} (inner : Step config checks a b),
      pre.Contains inner → tail.Contains inner := fun inner member => by
    rw [split]
    exact (Run.contains_append _ post inner).mpr (.inl (.earlier member step))
  have prefixSites : ∀ site ∈ pre.consolidationSites, site ∈ tail.consolidationSites :=
    fun site member => by
      rw [split, Run.consolidationSites_append]
      exact List.mem_append_left _ (List.mem_append_left _ member)
  have prefixCharges : ∀ charge ∈ pre.departureCharges, charge ∈ tail.departureCharges :=
    fun charge member => by
      rw [split, Run.departureCharges_append]
      exact List.mem_append_left _ (List.mem_append_left _ member)
  -- From Gloas the registry of that state is at most that of `last`.
  have uToLast : Relation.ReflTransGen (ChainStep config checks) u last :=
    .head step.chainStep toLast
  have roomU : .glamsterdam ≤ u.fork → u.state.validators.data.size ≤ 2 ^ 40 :=
    fun gloas => Nat.le_trans (registryGrows_of_chainSteps uToLast)
      (bounds.room (Nat.le_trans gloas (fork_le_of_chainSteps uToLast)))
  exact change_add_slack_le step.chainStep toLast shared pre genesis electra parameters caps
    aligned twoSlots maxLookahead guard recent (by omega) (by omega) roomU exitCap cap big
    (fun inner member => bounds.exitRates inner (prefixSteps inner member))
    (fun site member => bounds.rates site (prefixSites site member))
    (fun charge member => bounds.bounded charge (prefixCharges charge member))
    (bounds.inheritedExits step inTail moves epoch recent low up)
    (bounds.rises step pre post split moves epoch recent low up)
    (bounds.slashedTerms step inTail moves epoch recent low up)

open scoped Classical in
/-- Branches with conflicting finalized checkpoints bound the stake of `x` by slashable stake. -/
theorem accountable_safety_slack_of_forked_runs {β : Type*} [Preorder β] {block : Root → β}
    {g x left right : ForkedBeaconState preset}
    -- A run from genesis reaches a state `x`, and two runs go on from `x`.
    (shared : Run config checks g x) (toLeft : Run config checks x left)
    (toRight : Run config checks x right)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The fork of `x` is Electra or later.
    (electra : .pectra ≤ x.fork)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The seed lookahead is at least one epoch.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The buffer of roots covers three epochs.
    (window : 3 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The seed lookahead leaves room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- Assume each step of the left branch meets the stake bound and keeps the root links in order.
    (meetsLeft : ∀ {u v} (step : Step config checks u v), (shared.append toLeft).Contains step →
      SlackStepBounds block u v)
    -- Assume the same of each step of the right branch.
    (meetsRight : ∀ {u v} (step : Step config checks u v),
      (shared.append toRight).Contains step → SlackStepBounds block u v)
    -- Assume the finalized blocks of the two last states conflict, under the caller's order.
    (hc : Models.Ffg.Conflicting (left.state.finalizedCheckpoint.toFfg block).block
      (right.state.finalizedCheckpoint.toFfg block).block)
    {V U : Models.Ffg.Checkpoint β → Finset ValidatorIndex}
    -- Assume each checkpoint the left branch weighs takes the active sets of `left`.
    (leftSets : ∀ c, ((shared.append toLeft).checkpointWeights block c).Nonempty →
      V c = activeSetAt left.state c.epoch ∧ U c = activeSetAt left.state (c.epoch + 1))
    -- Assume each checkpoint the right branch weighs takes the active sets of `right`.
    (rightSets : ∀ c, ((shared.append toRight).checkpointWeights block c).Nonempty →
      V c = activeSetAt right.state c.epoch ∧ U c = activeSetAt right.state (c.epoch + 1))
    -- Assume the guard of the window through `high + 1` holds at `x`.
    {high : Nat} (guard : Apriori.forkGuardAt config x high)
    -- Assume both finalized epochs lie at or after the current epoch of `x`.
    (from_x : (getCurrentEpoch x.state).toNat ≤
      min left.state.finalizedCheckpoint.epoch.toNat right.state.finalizedCheckpoint.epoch.toNat)
    -- Assume both finalized epochs lie at or before `high`.
    (to_high : max left.state.finalizedCheckpoint.epoch.toNat
      right.state.finalizedCheckpoint.epoch.toNat ≤ high)
    {exitCap cap big inherited rise slashed : Nat}
    -- Assume the left branch meets the caller bounds of the window between the finalized epochs.
    (leftBounds : RunWindowBounds config checks toLeft
      (min left.state.finalizedCheckpoint.epoch.toNat right.state.finalizedCheckpoint.epoch.toNat)
      (max left.state.finalizedCheckpoint.epoch.toNat right.state.finalizedCheckpoint.epoch.toNat)
      exitCap cap big inherited rise slashed)
    -- Assume the right branch meets the same caller bounds, with the same constants.
    (rightBounds : RunWindowBounds config checks toRight
      (min left.state.finalizedCheckpoint.epoch.toNat right.state.finalizedCheckpoint.epoch.toNat)
      (max left.state.finalizedCheckpoint.epoch.toNat right.state.finalizedCheckpoint.epoch.toNat)
      exitCap cap big inherited rise slashed) :
    -- Two checkpoints `l` and `r` exist; the epoch of `l` lies between the finalized epochs.
    ∃ l r : Models.Ffg.Checkpoint β,
      min left.state.finalizedCheckpoint.epoch.toNat right.state.finalizedCheckpoint.epoch.toNat ≤
        l.epoch ∧
      l.epoch ≤ max left.state.finalizedCheckpoint.epoch.toNat
        right.state.finalizedCheckpoint.epoch.toNat ∧
      -- The epoch of `r` lies between the finalized epochs.
      min left.state.finalizedCheckpoint.epoch.toNat right.state.finalizedCheckpoint.epoch.toNat ≤
        r.epoch ∧
      r.epoch ≤ max left.state.finalizedCheckpoint.epoch.toNat
        right.state.finalizedCheckpoint.epoch.toNat ∧
      -- `l` is slack-justified with the weights and votes of both branches together.
      Models.Ffg.SlackJustified V U
        (fun c => (shared.append toLeft).checkpointWeights block c ∪
          (shared.append toRight).checkpointWeights block c)
        (block (Vector.replicate 32 0))
        (ffgVotes block (shared.append toLeft).stepVotes ∪
          ffgVotes block (shared.append toRight).stepVotes) l ∧
      -- So is `r`.
      Models.Ffg.SlackJustified V U
        (fun c => (shared.append toLeft).checkpointWeights block c ∪
          (shared.append toRight).checkpointWeights block c)
        (block (Vector.replicate 32 0))
        (ffgVotes block (shared.append toLeft).stepVotes ∪
          ffgVotes block (shared.append toRight).stepVotes) r ∧
      -- Each of `l` and `r` is the genesis checkpoint or has a weight, which fixes its sets.
      (l = { block := block (Vector.replicate 32 0), epoch := 0 } ∨
        ((shared.append toLeft).checkpointWeights block l ∪
          (shared.append toRight).checkpointWeights block l).Nonempty) ∧
      (r = { block := block (Vector.replicate 32 0), epoch := 0 } ∨
        ((shared.append toLeft).checkpointWeights block r ∪
          (shared.append toRight).checkpointWeights block r).Nonempty) ∧
      -- The unslashed stake of `x` is at most 3 times their slashable stake, plus twice the error.
      stake (fun i => balanceAt x.state i.toNat) (unslashedSetAt x.state) ≤
        3 * stake (fun i => balanceAt x.state i.toNat)
          ({v ∈ V l ∩ V r | Models.Ffg.Slashable
            (ffgVotes block (shared.append toLeft).stepVotes ∪
              ffgVotes block (shared.append toRight).stepVotes) v} ∩ unslashedSetAt x.state) +
        -- The error is the drift, `slashed`, and twice the queue terms with `inherited` and `rise`.
        2 * (Apriori.forkDrift (config := config) x high + slashed +
          2 * (max (exitCap + big) (x.state.exitBalanceToConsume electra).toNat +
            max (cap + big) (x.state.consolidationBalanceToConsume electra).toNat +
            inherited + rise)) := by
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by omega
  -- Each branch finalizes its checkpoint with its own active sets, hence with `V` and `U`.
  have finalLeft := Models.Ffg.SlackFinalized.congr_sets leftSets
    ((shared.append toLeft).slackFinalized genesis positive window apart meetsLeft)
  have finalRight := Models.Ffg.SlackFinalized.congr_sets rightSets
    ((shared.append toRight).slackFinalized genesis positive window apart meetsRight)
  -- Join the two derivations under the unions of their weights and votes.
  obtain ⟨h₁, h₂⟩ := Models.Ffg.SlackFinalized.union finalLeft finalRight
  let V₀ := unslashedSetAt x.state
  let w₀ := supported V₀ (fun i => balanceAt x.state i.toNat)
  obtain ⟨l, r, lo₁, hi₁, lo₂, hi₂, hl, hr, bound⟩ :=
    Models.Ffg.accountable_safety_of_change_slack h₁ h₂ hc V₀ w₀
      (Apriori.forkDrift (config := config) x high + slashed +
        2 * (max (exitCap + big) (x.state.exitBalanceToConsume electra).toNat +
          max (cap + big) (x.state.consolidationBalanceToConsume electra).toNat +
            inherited + rise))
      fun c low up _ w member => by
      -- A weight of either branch reads the active sets of that branch's last state.
      rcases member with member | member
      · obtain ⟨sameV, sameU⟩ := leftSets c ⟨w, member⟩
        rw [sameV, sameU]
        exact change_add_slack_le_of_run shared toLeft genesis electra parameters caps aligned
          twoSlots maxLookahead guard (by simpa using from_x) (by simpa using to_high) leftBounds
          low up member
      · obtain ⟨sameV, sameU⟩ := rightSets c ⟨w, member⟩
        rw [sameV, sameU]
        exact change_add_slack_le_of_run shared toRight genesis electra parameters caps aligned
          twoSlots maxLookahead guard (by simpa using from_x) (by simpa using to_high) rightBounds
          low up member
  -- A justified checkpoint is the genesis checkpoint or has a weight of one branch.
  refine ⟨l, r, lo₁, hi₁, lo₂, hi₂, hl, hr, hl.genesis_or_weighed, hr.genesis_or_weighed, ?_⟩
  -- The reference weights are the effective balances of `x` on its unslashed set, zero outside.
  rwa [stake_supported, stake_supported, Finset.inter_self] at bound

/-- **The slashed bound of a run after `x` follows from the run, so a caller need not give it.**

It counts the slashings of the run three times and the slashed keys active at `x`.

Each of them weighs at most the largest effective balance. -/
theorem RunWindowQueueBounds.toRunWindowBounds {g x last : ForkedBeaconState preset}
    -- A run from genesis reaches `x`, and goes on to `last`.
    (shared : Run config checks g x) {tail : Run config checks x last}
    {lo hi exitCap cap big inherited rise : Nat}
    -- The run after `x` meets the caller bounds other than the slashed one.
    (bounds : RunWindowQueueBounds config checks tail lo hi exitCap cap big inherited rise)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The withdrawal delay is positive, so a slashing assigns an exit.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The window starts at or after the current epoch of `x`.
    (from_x : (getCurrentEpoch x.state).toNat ≤ lo)
    -- The bound `slashed` is at least the slashed charge of the run.
    {slashed : Nat} (enough : (3 * tail.slashingCount +
      (slashedIn x.state (activeSetAt x.state (getCurrentEpoch x.state).toNat)).card) *
        preset.largestEffectiveBalance ≤ slashed) :
    -- The run meets all the caller bounds, with `slashed` as the slashed bound.
    RunWindowBounds config checks tail lo hi exitCap cap big inherited rise slashed :=
  { bounds with
    slashedTerms := fun step inTail _ _ _ low _ =>
      (shared.slashedTerms_le_of_contains tail genesis caps delay step inTail
        (UInt64.le_iff_toNat_le.mpr (by omega))).trans enough }

open scoped Classical in
/-- **Conflicting branches bound the stake of `x` with no slashed bound from the caller.**

It is the form over two runs above, with the slashed bound derived from the branches.

One large attester slashing on either branch can push the error past the whole stake. -/
theorem accountable_safety_slack_of_forked_runs_slashingCount {β : Type*} [Preorder β]
    {block : Root → β}
    {g x left right : ForkedBeaconState preset}
    -- A run from genesis reaches a state `x`, and two runs go on from `x`.
    (shared : Run config checks g x) (toLeft : Run config checks x left)
    (toRight : Run config checks x right)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The fork of `x` is Electra or later.
    (electra : .pectra ≤ x.fork)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The seed lookahead is at least one epoch.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- Assume each step of the left branch meets the stake bound and keeps the root links in order.
    (meetsLeft : ∀ {u v} (step : Step config checks u v), (shared.append toLeft).Contains step →
      SlackStepBounds block u v)
    -- Assume the same of each step of the right branch.
    (meetsRight : ∀ {u v} (step : Step config checks u v),
      (shared.append toRight).Contains step → SlackStepBounds block u v)
    -- Assume the finalized blocks of the two last states conflict, under the caller's order.
    (hc : Models.Ffg.Conflicting (left.state.finalizedCheckpoint.toFfg block).block
      (right.state.finalizedCheckpoint.toFfg block).block)
    {V U : Models.Ffg.Checkpoint β → Finset ValidatorIndex}
    -- Assume each checkpoint the left branch weighs takes the active sets of `left`.
    (leftSets : ∀ c, ((shared.append toLeft).checkpointWeights block c).Nonempty →
      V c = activeSetAt left.state c.epoch ∧ U c = activeSetAt left.state (c.epoch + 1))
    -- Assume each checkpoint the right branch weighs takes the active sets of `right`.
    (rightSets : ∀ c, ((shared.append toRight).checkpointWeights block c).Nonempty →
      V c = activeSetAt right.state c.epoch ∧ U c = activeSetAt right.state (c.epoch + 1))
    -- Assume the guard of the window through `high + 1` holds at `x`.
    {high : Nat} (guard : Apriori.forkGuardAt config x high)
    -- Assume both finalized epochs lie at or after the current epoch of `x`.
    (from_x : (getCurrentEpoch x.state).toNat ≤
      min left.state.finalizedCheckpoint.epoch.toNat right.state.finalizedCheckpoint.epoch.toNat)
    -- Assume both finalized epochs lie at or before `high`.
    (to_high : max left.state.finalizedCheckpoint.epoch.toNat
      right.state.finalizedCheckpoint.epoch.toNat ≤ high)
    -- The withdrawal delay is positive, so a slashing assigns an exit.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {exitCap cap big inherited rise : Nat}
    -- Assume the left branch meets the caller bounds of the window other than the slashed one.
    (leftBounds : RunWindowQueueBounds config checks toLeft
      (min left.state.finalizedCheckpoint.epoch.toNat right.state.finalizedCheckpoint.epoch.toNat)
      (max left.state.finalizedCheckpoint.epoch.toNat right.state.finalizedCheckpoint.epoch.toNat)
      exitCap cap big inherited rise)
    -- Assume the right branch meets the same caller bounds, with the same constants.
    (rightBounds : RunWindowQueueBounds config checks toRight
      (min left.state.finalizedCheckpoint.epoch.toNat right.state.finalizedCheckpoint.epoch.toNat)
      (max left.state.finalizedCheckpoint.epoch.toNat right.state.finalizedCheckpoint.epoch.toNat)
      exitCap cap big inherited rise) :
    -- Two checkpoints `l` and `r` exist; the epoch of `l` lies between the finalized epochs.
    ∃ l r : Models.Ffg.Checkpoint β,
      min left.state.finalizedCheckpoint.epoch.toNat right.state.finalizedCheckpoint.epoch.toNat ≤
        l.epoch ∧
      l.epoch ≤ max left.state.finalizedCheckpoint.epoch.toNat
        right.state.finalizedCheckpoint.epoch.toNat ∧
      -- The epoch of `r` lies between the finalized epochs.
      min left.state.finalizedCheckpoint.epoch.toNat right.state.finalizedCheckpoint.epoch.toNat ≤
        r.epoch ∧
      r.epoch ≤ max left.state.finalizedCheckpoint.epoch.toNat
        right.state.finalizedCheckpoint.epoch.toNat ∧
      -- `l` is slack-justified with the weights and votes of both branches together.
      Models.Ffg.SlackJustified V U
        (fun c => (shared.append toLeft).checkpointWeights block c ∪
          (shared.append toRight).checkpointWeights block c)
        (block (Vector.replicate 32 0))
        (ffgVotes block (shared.append toLeft).stepVotes ∪
          ffgVotes block (shared.append toRight).stepVotes) l ∧
      -- So is `r`.
      Models.Ffg.SlackJustified V U
        (fun c => (shared.append toLeft).checkpointWeights block c ∪
          (shared.append toRight).checkpointWeights block c)
        (block (Vector.replicate 32 0))
        (ffgVotes block (shared.append toLeft).stepVotes ∪
          ffgVotes block (shared.append toRight).stepVotes) r ∧
      -- Each of `l` and `r` is the genesis checkpoint or has a weight, which fixes its sets.
      (l = { block := block (Vector.replicate 32 0), epoch := 0 } ∨
        ((shared.append toLeft).checkpointWeights block l ∪
          (shared.append toRight).checkpointWeights block l).Nonempty) ∧
      (r = { block := block (Vector.replicate 32 0), epoch := 0 } ∨
        ((shared.append toLeft).checkpointWeights block r ∪
          (shared.append toRight).checkpointWeights block r).Nonempty) ∧
      -- The unslashed stake of `x` is at most 3 times their slashable stake, plus twice the error.
      stake (fun i => balanceAt x.state i.toNat) (unslashedSetAt x.state) ≤
        3 * stake (fun i => balanceAt x.state i.toNat)
          ({v ∈ V l ∩ V r | Models.Ffg.Slashable
            (ffgVotes block (shared.append toLeft).stepVotes ∪
              ffgVotes block (shared.append toRight).stepVotes) v} ∩ unslashedSetAt x.state) +
        -- The error is the drift, the slashed charge, and twice the queue terms.
        2 * (Apriori.forkDrift (config := config) x high +
          -- The slashed charge counts three times the slashings of the branch with more of them.
          (3 * max toLeft.slashingCount toRight.slashingCount +
            -- It adds the keys slashed and active at `x`, each at the largest effective balance.
            (slashedIn x.state (activeSetAt x.state (getCurrentEpoch x.state).toNat)).card) *
              preset.largestEffectiveBalance +
          2 * (max (exitCap + big) (x.state.exitBalanceToConsume electra).toNat +
            max (cap + big) (x.state.consolidationBalanceToConsume electra).toNat +
            inherited + rise))
    := by
  -- The charge of each branch is at most the charge of the branch with more slashings.
  have charge : ∀ count, count ≤ max toLeft.slashingCount toRight.slashingCount →
      (3 * count + (slashedIn x.state (activeSetAt x.state (getCurrentEpoch x.state).toNat)).card) *
        preset.largestEffectiveBalance ≤
      (3 * max toLeft.slashingCount toRight.slashingCount +
        (slashedIn x.state (activeSetAt x.state (getCurrentEpoch x.state).toNat)).card) *
          preset.largestEffectiveBalance := fun _ le =>
    Nat.mul_le_mul_right _ (by omega)
  -- The buffers that the base form asks follow from the conditions on the preset.
  exact accountable_safety_slack_of_forked_runs shared toLeft toRight genesis electra twoSlots
    maxLookahead (by have := parameters.roots; omega) parameters.lookahead parameters caps aligned
    meetsLeft meetsRight hc leftSets rightSets guard from_x to_high
    (leftBounds.toRunWindowBounds shared genesis caps delay from_x (charge _ (le_max_left _ _)))
    (rightBounds.toRunWindowBounds shared genesis caps delay from_x (charge _ (le_max_right _ _)))

open scoped Classical in
/-- Two branches from `x` share one map of active sets when they agree on what both weigh late. -/
theorem exists_forkedSets {β : Type*} {block : Root → β}
    {g x left right : ForkedBeaconState preset}
    -- A run reaches `x`, and two runs go on from `x`.
    (shared : Run config checks g x) (toLeft : Run config checks x left)
    (toRight : Run config checks x right)
    -- Assume a checkpoint both branches weigh, past the fixed epoch of `x`, has one active set.
    (agreeNow : ∀ c : Models.Ffg.Checkpoint β,
      ((shared.append toLeft).checkpointWeights block c).Nonempty →
      ((shared.append toRight).checkpointWeights block c).Nonempty →
      (activityFixedEpoch x.state).toNat < c.epoch →
      activeSetAt left.state c.epoch = activeSetAt right.state c.epoch)
    -- Assume it has one next active set, when its next epoch is past the fixed epoch of `x`.
    (agreeNext : ∀ c : Models.Ffg.Checkpoint β,
      ((shared.append toLeft).checkpointWeights block c).Nonempty →
      ((shared.append toRight).checkpointWeights block c).Nonempty →
      (activityFixedEpoch x.state).toNat < c.epoch + 1 →
      activeSetAt left.state (c.epoch + 1) = activeSetAt right.state (c.epoch + 1)) :
    -- Maps `V` and `U` give each checkpoint that the left branch weighs the sets of that branch.
    ∃ V U : Models.Ffg.Checkpoint β → Finset ValidatorIndex,
      (∀ c, ((shared.append toLeft).checkpointWeights block c).Nonempty →
        V c = activeSetAt left.state c.epoch ∧ U c = activeSetAt left.state (c.epoch + 1)) ∧
      -- They give each checkpoint that the right branch weighs the sets of the right branch.
      (∀ c, ((shared.append toRight).checkpointWeights block c).Nonempty →
        V c = activeSetAt right.state c.epoch ∧ U c = activeSetAt right.state (c.epoch + 1)) := by
  -- At or before the fixed epoch of `x`, the active sets of both branches are those of `x`.
  have early : ∀ n, n ≤ (activityFixedEpoch x.state).toNat →
      activeSetAt left.state n = activeSetAt right.state n := by
    intro n le
    -- The epoch `n` fits in 64 bits, so it survives the round trip through `Epoch`.
    have back : (UInt64.ofNat n).toNat = n :=
      UInt64.toNat_ofNat_of_lt' (lt_of_le_of_lt le (UInt64.toNat_lt _))
    have same := activeSetAt_eq_of_chainSteps toLeft.chainSteps toRight.chainSteps
      (epoch := UInt64.ofNat n) (UInt64.le_iff_toNat_le.mpr (by rw [back]; exact le))
    rwa [back] at same
  -- Each map reads the left branch where it weighs the checkpoint, the right branch elsewhere.
  refine ⟨fun c => if ((shared.append toLeft).checkpointWeights block c).Nonempty then
      activeSetAt left.state c.epoch else activeSetAt right.state c.epoch,
    fun c => if ((shared.append toLeft).checkpointWeights block c).Nonempty then
      activeSetAt left.state (c.epoch + 1) else activeSetAt right.state (c.epoch + 1),
    fun c weighs => ⟨ite_eq_left weighs, ite_eq_left weighs⟩, fun c weighs => ?_⟩
  by_cases onLeft : ((shared.append toLeft).checkpointWeights block c).Nonempty
  · -- Both branches weigh `c`: their sets agree past the fixed epoch and up to it.
    simp only [ite_eq_left onLeft]
    constructor
    · -- The active sets agree past the fixed epoch by assumption, and up to it as those of `x`.
      by_cases late : (activityFixedEpoch x.state).toNat < c.epoch
      · exact agreeNow c onLeft weighs late
      · exact early _ (by omega)
    · -- So do the next active sets.
      by_cases late : (activityFixedEpoch x.state).toNat < c.epoch + 1
      · exact agreeNext c onLeft weighs late
      · exact early _ (by omega)
  · -- Only the right branch weighs `c`, so the maps read its sets.
    exact ⟨ite_eq_right onLeft, ite_eq_right onLeft⟩

end EthLib.Consensus.DirectSafety
