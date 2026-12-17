module

public import EthLib.Consensus.Proofs.DirectSafety.FfgWeightChange
public import EthLib.Consensus.Proofs.Transition.FfgSlackChurn
public import EthLib.Consensus.Proofs.Models.Ffg.AccountableSafety
public import EthLib.Consensus.Proofs.Transition.FfgRun
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Models.Ffg.Monotonicity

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

open scoped Classical in
/-- The change of a weight from the reference of `x`, plus twice its slack, is at most the error. -/
private theorem change_add_slack_le {g x u v last : ForkedBeaconState preset}
    -- A run from genesis reaches `x`, from Electra, then `u`; a step from `u` leads to `last`.
    (step : ChainStep config checks u v)
    (toLast : Relation.ReflTransGen (ChainStep config checks) v last)
    (shared : Run config checks g x) (pre : Run config checks x u)
    (genesis : Genesis config checks g) (electra : .pectra ≤ x.fork)
    -- The preset meets the parameters of the drift, its cap order and aligned largest balances.
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has at least two slots, and the seed lookahead is at least one epoch.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The guard of the window through `high + 1` holds at `x`.
    {high : Nat} (guard : Apriori.forkGuardAt config x high) {epoch : Epoch}
    -- The epoch is the current or previous one of `u`, from that of `x`, and `u` is in the window.
    (recent : epoch = getCurrentEpoch u.state ∨ epoch = getPreviousEpoch u.state)
    (later : (getCurrentEpoch x.state).toNat ≤ epoch.toNat)
    (window : (getCurrentEpoch u.state).toNat ≤ high + 1)
    -- From Gloas the registry of `u` has at most `2^40` keys.
    (room : .glamsterdam ≤ u.fork → u.state.validators.data.size ≤ 2 ^ 40)
    -- The run from `x` reads exit churns of at most `exitCap`.
    (exitCap cap big : Nat)
    (exitRates : ∀ {a b : ForkedBeaconState preset} (inner : Step config checks a b),
      pre.Contains inner → ∀ rate : Gwei,
        exitChurnLimitAtFork config a.state = .ok rate → rate.toNat ≤ exitCap)
    -- It reads consolidation churns of at most `cap`.
    (rates : ∀ site ∈ pre.consolidationSites, ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
      getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ cap)
    -- Each of its charges is at most `big`.
    (bounded : ∀ charge ∈ pre.departureCharges, charge.amount ≤ big)
    -- The exits set at `x` for the next epoch are at most `inherited`.
    {inherited rise slashed : Nat}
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
      exact change_add_slack_le step toLast shared (runTo forked window) genesis electra
        parameters caps aligned twoSlots maxLookahead guard recent (by omega) (by omega)
        (room forked window) exitCap cap big (exitRates forked window) (rates forked window)
        (bounded forked window) (inheritedExits forked window epoch recent)
        (rises forked window epoch recent) (slashedTerms forked window epoch recent)
  refine ⟨l, r, lo₁, hi₁, lo₂, hi₂, hl, hr, ?_⟩
  -- The reference weights are the effective balances of `x` on its unslashed set, zero outside.
  rwa [stake_supported, stake_supported, Finset.inter_self] at bound

/-- The caller bounds after `x`; the exit, rise and slashed bounds are at epochs `lo` to `hi`. -/
structure RunWindowBounds (config : Config) (checks : SignatureChecks)
    {x last : ForkedBeaconState preset} (tail : Run config checks x last) (lo hi : Nat)
    (exitCap cap big inherited rise slashed : Nat) : Prop where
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
  /-- There, the two terms of the validators slashed at that state add at most `slashed`. -/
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
    -- A run from genesis reaches `x` from Electra, and goes on to `last`.
    (shared : Run config checks g x) (tail : Run config checks x last)
    (genesis : Genesis config checks g) (electra : .pectra ≤ x.fork)
    -- The preset meets the parameters of the drift, its cap order and aligned largest balances.
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has at least two slots, and the seed lookahead is at least one epoch.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The guard of the window through `high + 1` holds at `x`.
    {high : Nat} (guard : Apriori.forkGuardAt config x high) {lo hi : Nat}
    -- The window from `lo` to `hi` starts at or after the epoch of `x` and ends by `high`.
    (from_x : (getCurrentEpoch x.state).toNat ≤ lo) (to_high : hi ≤ high)
    -- The run after `x` meets the caller bounds of that window.
    {exitCap cap big inherited rise slashed : Nat}
    (bounds : RunWindowBounds config checks tail lo hi exitCap cap big inherited rise slashed)
    -- A checkpoint of the window has a weight `w` from the run.
    {c : Models.Ffg.Checkpoint β} (low : lo ≤ c.epoch) (up : c.epoch ≤ hi)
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
    -- A run from genesis reaches a state `x` from Electra, and two runs go on from `x`.
    (shared : Run config checks g x) (toLeft : Run config checks x left)
    (toRight : Run config checks x right)
    (genesis : Genesis config checks g) (electra : .pectra ≤ x.fork)
    -- An epoch has at least two slots, and the seed lookahead is at least one epoch.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The buffer of roots covers three epochs.
    (window : 3 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The seed lookahead leaves room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The preset meets the parameters of the drift, its cap order and aligned largest balances.
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset)
    -- Assume each step of both branches meets the stake bound and keeps the root links in order.
    (meetsLeft : ∀ {u v} (step : Step config checks u v), (shared.append toLeft).Contains step →
      SlackStepBounds block u v)
    (meetsRight : ∀ {u v} (step : Step config checks u v),
      (shared.append toRight).Contains step → SlackStepBounds block u v)
    -- Assume the finalized blocks of the two last states conflict, under the caller's order.
    (hc : Models.Ffg.Conflicting (left.state.finalizedCheckpoint.toFfg block).block
      (right.state.finalizedCheckpoint.toFfg block).block)
    -- Assume each checkpoint a branch weighs takes the active sets of that branch's last state.
    {V U : Models.Ffg.Checkpoint β → Finset ValidatorIndex}
    (leftSets : ∀ c, ((shared.append toLeft).checkpointWeights block c).Nonempty →
      V c = activeSetAt left.state c.epoch ∧ U c = activeSetAt left.state (c.epoch + 1))
    (rightSets : ∀ c, ((shared.append toRight).checkpointWeights block c).Nonempty →
      V c = activeSetAt right.state c.epoch ∧ U c = activeSetAt right.state (c.epoch + 1))
    -- Assume the guard of the window through `high + 1` holds at `x`.
    {high : Nat} (guard : Apriori.forkGuardAt config x high)
    -- Assume both finalized epochs lie from the current epoch of `x` to `high`.
    (from_x : (getCurrentEpoch x.state).toNat ≤
      min left.state.finalizedCheckpoint.epoch.toNat right.state.finalizedCheckpoint.epoch.toNat)
    (to_high : max left.state.finalizedCheckpoint.epoch.toNat
      right.state.finalizedCheckpoint.epoch.toNat ≤ high)
    -- Assume each branch meets the caller bounds of that window, with one set of constants.
    {exitCap cap big inherited rise slashed : Nat}
    (leftBounds : RunWindowBounds config checks toLeft
      (min left.state.finalizedCheckpoint.epoch.toNat right.state.finalizedCheckpoint.epoch.toNat)
      (max left.state.finalizedCheckpoint.epoch.toNat right.state.finalizedCheckpoint.epoch.toNat)
      exitCap cap big inherited rise slashed)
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
      (l = ⟨block (Vector.replicate 32 0), 0⟩ ∨
        ((shared.append toLeft).checkpointWeights block l ∪
          (shared.append toRight).checkpointWeights block l).Nonempty) ∧
      (r = ⟨block (Vector.replicate 32 0), 0⟩ ∨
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
