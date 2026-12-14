module

public import EthLib.Consensus.Proofs.DirectSafety.FfgWeightChange
public import EthLib.Consensus.Proofs.Transition.FfgRun
public import EthLib.Consensus.Proofs.Transition.FfgSlackChurn
public import EthLib.Consensus.Proofs.Models.Ffg.AccountableSafety
import EthLib.Consensus.Proofs.Transition.ChainRoots

/-!
# Proofs: Casper FFG accountable safety along one chain, from Electra

Two conflicting finalized checkpoints of the slack refinement of a chain give slashable validators.

Their stake under the effective balances of a state `x` from Electra is bounded from below.

The sets and weights of every checkpoint come from one chain, so a fork of two chains is outside.

Under the ancestry of roots, checkpoints of one chain conflict only when roots collide.

No theorem states that yet.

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

/-- The bounds for one state that supplies a checkpoint weight and the run to that state.

The limits on churn and charges apply from `x` to this state.

The exit and rise bounds concern the epoch after the checkpoint. -/
structure WeightBounds {x forked : ForkedBeaconState preset}
    (tail : Run config checks x forked) (last : ForkedBeaconState preset) (epoch : Epoch)
    (exitCap cap big inherited rise slashed : Nat) : Prop where
  /-- From Gloas the registry must still fit the limit used in the drift bound. -/
  room : .glamsterdam ≤ forked.fork → forked.state.validators.data.size ≤ 2 ^ 40
  /-- The exit churn at the start of each step is at most `exitCap`. -/
  exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
    tail.Contains step → ∀ rate : Gwei,
      exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap
  /-- The consolidation churn at each site is at most `cap`. -/
  rates : ∀ site ∈ tail.consolidationSites, ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
    getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap
  /-- Each charge is at most `big`. -/
  bounded : ∀ charge ∈ tail.departureCharges, charge.amount ≤ big
  /-- The stake of the exits already set at `x` is at most `inherited`. -/
  inheritedExits : stake (fun i => balanceAt forked.state i.toNat)
      (((getActiveValidatorIndices forked.state epoch).toFinset \
        (getActiveValidatorIndices forked.state (epoch + 1)).toFinset).filter
          fun i => ∃ old, x.state.validators.data[i.toNat]? = some old ∧
            old.exitEpoch.toNat = (epoch + 1).toNat) ≤ inherited
  /-- The rise of the balances charged to that epoch is at most `rise`. -/
  rises : tail.departureRise (· = (epoch + 1).toNat) ≤ rise
  /-- The two terms for validators slashed at the state add at most `slashed`. -/
  slashedTerms : 2 * stake (fun i => balanceAt x.state i.toNat)
      (slashedIn forked.state (unslashedSetAt x.state)) +
    stake (fun i => balanceAt forked.state i.toNat)
      (slashedIn forked.state (activeSetAt last.state epoch.toNat)) ≤ slashed

open scoped Classical in
-- Both refinements use the same state and prefix for the change bound and the slack bound.
private theorem accountable_safety_of_weight_runs {β : Type*} [Preorder β]
    {W : Models.Ffg.Checkpoint β → Set (ValidatorIndex → ℕ)}
    {last : ForkedBeaconState preset} {genesisBlock : β}
    {votes : Set (Models.Ffg.Vote ValidatorIndex β)} {c1 c2 : Models.Ffg.Checkpoint β}
    -- Take two finalized checkpoints of the refinement along a chain, whose blocks conflict.
    (h1 : Models.Ffg.SlackFinalized (fun c => activeSetAt last.state c.epoch)
      (fun c => activeSetAt last.state (c.epoch + 1))
      W genesisBlock votes c1)
    (h2 : Models.Ffg.SlackFinalized (fun c => activeSetAt last.state c.epoch)
      (fun c => activeSetAt last.state (c.epoch + 1))
      W genesisBlock votes c2)
    (hc : Models.Ffg.Conflicting c1.block c2.block)
    -- A run from genesis reaches a state `x` from Electra.
    {g x : ForkedBeaconState preset} (shared : Run config checks g x)
    (genesis : Genesis config checks g) (electra : .pectra ≤ x.fork)
    -- The preset meets the parameters of the drift, its cap order and aligned largest balances.
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has at least two slots, and the seed lookahead is at least one epoch.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- Assume the guard of the window through `high + 1` holds at `x`.
    {high : Nat} (guard : Apriori.forkGuardAt config x high)
    -- Assume both checkpoints lie from the current epoch of `x` to `high`.
    (from_x : (getCurrentEpoch x.state).toNat ≤ min c1.epoch c2.epoch)
    (to_high : max c1.epoch c2.epoch ≤ high)
    (exitCap cap big inherited rise slashed : Nat)
    (witness : ∀ c : Models.Ffg.Checkpoint β, min c1.epoch c2.epoch ≤ c.epoch →
      c.epoch ≤ max c1.epoch c2.epoch → ∀ w ∈ W c,
      ∃ (forked after : ForkedBeaconState preset) (tail : Run config checks x forked)
        (epoch : Epoch), ChainStep config checks forked after ∧
        Relation.ReflTransGen (ChainStep config checks) after last ∧
        (epoch = getCurrentEpoch forked.state ∨ epoch = getPreviousEpoch forked.state) ∧
        c.epoch = epoch.toNat ∧ w = (fun i => balanceAt forked.state i.toNat) ∧
        WeightBounds tail last epoch exitCap cap big inherited rise slashed) :
    ∃ l r : Models.Ffg.Checkpoint β,
      min c1.epoch c2.epoch ≤ l.epoch ∧ l.epoch ≤ max c1.epoch c2.epoch ∧
      min c1.epoch c2.epoch ≤ r.epoch ∧ r.epoch ≤ max c1.epoch c2.epoch ∧
      Models.Ffg.SlackJustified (fun c => activeSetAt last.state c.epoch)
        (fun c => activeSetAt last.state (c.epoch + 1))
        W genesisBlock votes l ∧
      Models.Ffg.SlackJustified (fun c => activeSetAt last.state c.epoch)
        (fun c => activeSetAt last.state (c.epoch + 1))
        W genesisBlock votes r ∧
      stake (fun i => balanceAt x.state i.toNat) (unslashedSetAt x.state) ≤
        3 * stake (fun i => balanceAt x.state i.toNat)
          ({v ∈ activeSetAt last.state l.epoch ∩ activeSetAt last.state r.epoch |
            Models.Ffg.Slashable votes v} ∩ unslashedSetAt x.state) +
        2 * (Apriori.forkDrift (config := config) x high + slashed +
          2 * (max (exitCap + big) (x.state.exitBalanceToConsume electra).toNat +
            max (cap + big) (x.state.consolidationBalanceToConsume electra).toNat +
            inherited + rise)) := by
  let V0 := unslashedSetAt x.state
  let w0 := supported V0 (fun i => balanceAt x.state i.toNat)
  obtain ⟨l, r, lo1, hi1, lo2, hi2, hl, hr, bound⟩ :=
    Models.Ffg.accountable_safety_of_change_slack h1 h2 hc V0 w0
      (Apriori.forkDrift (config := config) x high + slashed +
        2 * (max (exitCap + big) (x.state.exitBalanceToConsume electra).toNat +
          max (cap + big) (x.state.consolidationBalanceToConsume electra).toNat +
            inherited + rise))
      fun c low high' _ w member => by
      obtain ⟨forked, after, tail, epoch, step, toLast, recent, epochEq, rfl, bounds⟩ :=
        witness c low high' w member
      have previous := getPreviousEpoch_toNat forked.state
      have current : epoch.toNat ≤ (getCurrentEpoch forked.state).toNat ∧
          (getCurrentEpoch forked.state).toNat ≤ epoch.toNat + 1 := by
        rcases recent with h | h <;> rw [h] <;> omega
      have forkedToLast : Relation.ReflTransGen (ChainStep config checks) forked last :=
        .head step toLast
      have indexable :=
        (Run.invariant (Genesis.invariant genesis) (shared.append tail)).registryIndexable
      -- The change bound and the slack bound read the same state and epoch.
      have change := change_le_forkDrift_of_chainSteps step toLast recent shared tail genesis
        parameters caps aligned twoSlots bounds.room
        (high := high) (by omega) guard (by omega)
      have slack := stake_sdiff_activeSetAt_le_of_rates forkedToLast tail electra twoSlots
        maxLookahead exitCap cap big indexable bounds.exitRates
        bounds.rates bounds.bounded recent
      -- The queues at `x` and the rise bound the allowance of the slack.
      have queues := tail.departureAllowance_le electra exitCap cap big (epoch + 1).toNat
      have exits := bounds.inheritedExits
      have rose := bounds.rises
      have charged := bounds.slashedTerms
      dsimp only [w0, V0] at change slack queues ⊢
      rw [epochEq]
      omega
  refine ⟨l, r, lo1, hi1, lo2, hi2, hl, hr, ?_⟩
  -- The reference weights are the effective balances of `x` on its unslashed set, zero outside.
  rwa [stake_supported, stake_supported, Finset.inter_self] at bound

open scoped Classical in
/-- Two conflicting finalized checkpoints along one chain have slashable validators, from Electra.

Let `s` be the stake of those in the sets of two checkpoints between them, unslashed at `x`.

The unslashed active stake of `x` is then at most `3 s + 2 b`.

The bound sums the drift, the queues at `x` and three caller bounds; it says little when large. -/
theorem accountable_safety_slack_of_runs {β : Type*} [Preorder β] {block : Root → β}
    {first last : ForkedBeaconState preset} {genesisBlock : β}
    {votes : Set (Models.Ffg.Vote ValidatorIndex β)} {c₁ c₂ : Models.Ffg.Checkpoint β}
    -- Take two finalized checkpoints of the refinement along a chain, whose blocks conflict.
    (h₁ : Models.Ffg.SlackFinalized (fun c => activeSetAt last.state c.epoch)
      (fun c => activeSetAt last.state (c.epoch + 1))
      (justifyingBalances config checks block first last) genesisBlock votes c₁)
    (h₂ : Models.Ffg.SlackFinalized (fun c => activeSetAt last.state c.epoch)
      (fun c => activeSetAt last.state (c.epoch + 1))
      (justifyingBalances config checks block first last) genesisBlock votes c₂)
    (hc : Models.Ffg.Conflicting c₁.block c₂.block)
    -- A run from genesis reaches a state `x` from Electra.
    {g x : ForkedBeaconState preset} (shared : Run config checks g x)
    (genesis : Genesis config checks g) (electra : .pectra ≤ x.fork)
    -- The preset meets the parameters of the drift, its cap order and aligned largest balances.
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has at least two slots, and the seed lookahead is at least one epoch.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- Assume the guard of the window through `high + 1` holds at `x`.
    {high : Nat} (guard : Apriori.forkGuardAt config x high)
    -- Assume both checkpoints lie from the current epoch of `x` to `high`.
    (from_x : (getCurrentEpoch x.state).toNat ≤ min c₁.epoch c₂.epoch)
    (to_high : max c₁.epoch c₂.epoch ≤ high)
    -- Assume a run from `x` reaches each state of the window.
    --
    -- Slots never fall along a run, and the step after such a state moves the slot.
    --
    -- So no run from `x` reaches such a state before `x` on the chain.
    (runTo : ∀ forked, WindowState config checks first last (min c₁.epoch c₂.epoch)
      (max c₁.epoch c₂.epoch) forked → Run config checks x forked)
    -- Assume that from Gloas the registry of each such state has at most `2^40` keys.
    (room : ∀ forked, WindowState config checks first last (min c₁.epoch c₂.epoch)
      (max c₁.epoch c₂.epoch) forked →
      .glamsterdam ≤ forked.fork → forked.state.validators.data.size ≤ 2 ^ 40)
    -- Assume each run reads an exit churn of at most `exitCap` at the start of each step.
    (exitCap cap big : Nat)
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
    -- Assume the exits already set at `x` for the next epoch are at most `inherited`.
    (inherited : Nat)
    (inheritedExits : ∀ forked, WindowState config checks first last (min c₁.epoch c₂.epoch)
      (max c₁.epoch c₂.epoch) forked → ∀ epoch : Epoch,
      (epoch = getCurrentEpoch forked.state ∨ epoch = getPreviousEpoch forked.state) →
      stake (fun i => balanceAt forked.state i.toNat)
          (((getActiveValidatorIndices forked.state epoch).toFinset \
            (getActiveValidatorIndices forked.state (epoch + 1)).toFinset).filter
              fun i => ∃ old, x.state.validators.data[i.toNat]? = some old ∧
                old.exitEpoch.toNat = (epoch + 1).toNat) ≤ inherited)
    -- Assume the rise of the balances that each run charges for that epoch is at most `rise`.
    (rise : Nat)
    (rises : ∀ forked window, ∀ epoch : Epoch,
      (epoch = getCurrentEpoch forked.state ∨ epoch = getPreviousEpoch forked.state) →
      (runTo forked window).departureRise (· = (epoch + 1).toNat) ≤ rise)
    -- Assume the two terms of the validators slashed at each such state add at most `slashed`.
    (slashed : Nat)
    (slashedTerms : ∀ forked, WindowState config checks first last (min c₁.epoch c₂.epoch)
      (max c₁.epoch c₂.epoch) forked → ∀ epoch : Epoch,
      (epoch = getCurrentEpoch forked.state ∨ epoch = getPreviousEpoch forked.state) →
      2 * stake (fun i => balanceAt x.state i.toNat)
          (slashedIn forked.state (unslashedSetAt x.state)) +
        stake (fun i => balanceAt forked.state i.toNat)
          (slashedIn forked.state (activeSetAt last.state epoch.toNat)) ≤ slashed) :
    ∃ l r : Models.Ffg.Checkpoint β,
      min c₁.epoch c₂.epoch ≤ l.epoch ∧ l.epoch ≤ max c₁.epoch c₂.epoch ∧
      min c₁.epoch c₂.epoch ≤ r.epoch ∧ r.epoch ≤ max c₁.epoch c₂.epoch ∧
      Models.Ffg.SlackJustified (fun c => activeSetAt last.state c.epoch)
        (fun c => activeSetAt last.state (c.epoch + 1))
        (justifyingBalances config checks block first last) genesisBlock votes l ∧
      Models.Ffg.SlackJustified (fun c => activeSetAt last.state c.epoch)
        (fun c => activeSetAt last.state (c.epoch + 1))
        (justifyingBalances config checks block first last) genesisBlock votes r ∧
      stake (fun i => balanceAt x.state i.toNat) (unslashedSetAt x.state) ≤
        3 * stake (fun i => balanceAt x.state i.toNat)
          ({v ∈ activeSetAt last.state l.epoch ∩ activeSetAt last.state r.epoch |
            Models.Ffg.Slashable votes v} ∩ unslashedSetAt x.state) +
        2 * (Apriori.forkDrift (config := config) x high + slashed +
          2 * (max (exitCap + big) (x.state.exitBalanceToConsume electra).toNat +
            max (cap + big) (x.state.consolidationBalanceToConsume electra).toNat +
            inherited + rise)) := by
  apply accountable_safety_of_weight_runs h₁ h₂ hc shared genesis electra parameters caps
    aligned twoSlots maxLookahead guard from_x to_high exitCap cap big inherited rise slashed
  intro c low high' w member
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
  exact ⟨forked, after, runTo forked window, epoch, step, toLast, recent, epochEq, rfl,
    room forked window, exitRates forked window, rates forked window, bounded forked window,
    inheritedExits forked window epoch recent, rises forked window epoch recent,
    slashedTerms forked window epoch recent⟩

open scoped Classical in
/-- Accountable safety for two conflicting model finalizations with the weights of one run.

Each weight in the window has a prefix from `x`, so the caller supplies only its bounds.

The result is conditional on both finalizations, the conflict and the drift hypotheses. -/
theorem accountable_safety_slack_of_run {β : Type*} [Preorder β] {block : Root → β}
    {g x last : ForkedBeaconState preset} (shared : Run config checks g x)
    (run : Run config checks x last) {genesisBlock : β}
    {votes : Set (Models.Ffg.Vote ValidatorIndex β)} {c1 c2 : Models.Ffg.Checkpoint β}
    -- Take two finalized checkpoints of the refinement along a chain, whose blocks conflict.
    (h1 : Models.Ffg.SlackFinalized (fun c => activeSetAt last.state c.epoch)
      (fun c => activeSetAt last.state (c.epoch + 1))
      ((shared.append run).checkpointWeights block) genesisBlock votes c1)
    (h2 : Models.Ffg.SlackFinalized (fun c => activeSetAt last.state c.epoch)
      (fun c => activeSetAt last.state (c.epoch + 1))
      ((shared.append run).checkpointWeights block) genesisBlock votes c2)
    (hc : Models.Ffg.Conflicting c1.block c2.block)
    (genesis : Genesis config checks g) (electra : .pectra ≤ x.fork)
    -- The preset meets the parameters of the drift, its cap order and aligned largest balances.
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has at least two slots, and the seed lookahead is at least one epoch.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- Assume the guard of the window through `high + 1` holds at `x`.
    {high : Nat} (guard : Apriori.forkGuardAt config x high)
    -- Assume both checkpoints lie from the current epoch of `x` to `high`.
    (from_x : (getCurrentEpoch x.state).toNat ≤ min c1.epoch c2.epoch)
    (to_high : max c1.epoch c2.epoch ≤ high)
    (exitCap cap big inherited rise slashed : Nat)
    -- Only prefixes ending just before an epoch change in the window need these bounds.
    (bounds : ∀ {forked after} (pre : Run config checks x forked)
      (step : Step config checks forked after) (post : Run config checks after last),
      run = (pre.snoc step).append post →
      getCurrentEpoch forked.state < getCurrentEpoch after.state → ∀ epoch : Epoch,
      (epoch = getCurrentEpoch forked.state ∨ epoch = getPreviousEpoch forked.state) →
      min c1.epoch c2.epoch ≤ epoch.toNat → epoch.toNat ≤ max c1.epoch c2.epoch →
      WeightBounds pre last epoch exitCap cap big inherited rise slashed) :
    ∃ l r : Models.Ffg.Checkpoint β,
      min c1.epoch c2.epoch ≤ l.epoch ∧ l.epoch ≤ max c1.epoch c2.epoch ∧
      min c1.epoch c2.epoch ≤ r.epoch ∧ r.epoch ≤ max c1.epoch c2.epoch ∧
      Models.Ffg.SlackJustified (fun c => activeSetAt last.state c.epoch)
        (fun c => activeSetAt last.state (c.epoch + 1))
        ((shared.append run).checkpointWeights block) genesisBlock votes l ∧
      Models.Ffg.SlackJustified (fun c => activeSetAt last.state c.epoch)
        (fun c => activeSetAt last.state (c.epoch + 1))
        ((shared.append run).checkpointWeights block) genesisBlock votes r ∧
      stake (fun i => balanceAt x.state i.toNat) (unslashedSetAt x.state) ≤
        3 * stake (fun i => balanceAt x.state i.toNat)
          ({v ∈ activeSetAt last.state l.epoch ∩ activeSetAt last.state r.epoch |
            Models.Ffg.Slashable votes v} ∩ unslashedSetAt x.state) +
        2 * (Apriori.forkDrift (config := config) x high + slashed +
          2 * (max (exitCap + big) (x.state.exitBalanceToConsume electra).toNat +
            max (cap + big) (x.state.consolidationBalanceToConsume electra).toNat +
            inherited + rise)) := by
  apply accountable_safety_of_weight_runs h1 h2 hc shared genesis electra parameters caps
    aligned twoSlots maxLookahead guard from_x to_high exitCap cap big inherited rise slashed
  intro c low high' w member
  obtain ⟨forked, after, pre, step, post, split, crosses, eq, epoch, recent, epochEq, _⟩ :=
    shared.prefix_of_mem_checkpointWeights run member (from_x.trans low)
  rw [epochEq] at low high'
  exact ⟨forked, after, pre, epoch, step.chainStep, post.chainSteps, recent, epochEq, eq,
    bounds pre step post split crosses epoch recent low high'⟩

end EthLib.Consensus.DirectSafety
