module

public import EthLib.Consensus.Proofs.Transition.ActiveKept
public import EthLib.Consensus.Proofs.Transition.FfgSlackChain

/-!
# Proofs: along a chain, the justified checkpoints are slack-justified for the active sets

The theorem on chains takes the sets, weights and votes of the model as parameters.

Here they come from the chain itself:

- The validator set of a checkpoint is the active set of its epoch, in the last state of the run.
- Its second set is the active set of the next epoch, in the last state.
- Its weights are the effective balances of each state at the end of its epoch or the next one.
- The votes are those that the block steps between the first and the last state cast.

From the step that justifies a checkpoint of an epoch on, the active set of that epoch stays fixed.

The blocks of the model can also be the roots themselves, ordered by the links of reached states.

The slack is the stake of the set `E(V t, U t)` of Gasper §8.6, Definition 8.1.

The paper is [arXiv 2003.03052v3](https://arxiv.org/abs/2003.03052v3).
-/

@[expose] public section

namespace EthLib.Consensus

open Base Models Models.Ffg

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {β : Type*} [Preorder β]
  {block : Root → β}

/-- The active set of an epoch of the model in a state.

An epoch of 2^64 or more wraps to a smaller one, so the next set of the last epoch is that of 0. -/
def activeSetAt {fork : Fork} (state : BeaconState preset fork) (epoch : ℕ) :
    Finset ValidatorIndex :=
  (getActiveValidatorIndices state epoch.toUInt64).toFinset

/-- The active set of an epoch of the model, read at the number of an epoch of the state. -/
@[simp] theorem activeSetAt_toNat {fork : Fork} (state : BeaconState preset fork) (epoch : Epoch) :
    activeSetAt state epoch.toNat = (getActiveValidatorIndices state epoch).toFinset := by
  simp only [activeSetAt, UInt64.ofNat_toNat]

/-- Two branches of a chain from one shared state read one active set in each epoch up to a bound.

The bound is the current epoch of the shared state plus `MAX_SEED_LOOKAHEAD`, capped at `2^64 - 1`.

Each branch is a run of steps of a chain from the shared state, at any fork.

Neither branch may cross into PQ, whose upgrade changes the registry. -/
theorem activeSetAt_eq_of_chainSteps {shared left right : ForkedBeaconState preset}
    (toLeft : Relation.ReflTransGen (ChainStep config checks) shared left)
    (toRight : Relation.ReflTransGen (ChainStep config checks) shared right) {epoch : Epoch}
    (fixed : epoch ≤ activityFixedEpoch shared.state)
    (leftWithin : PqUncrossed shared.fork left.fork)
    (rightWithin : PqUncrossed shared.fork right.fork) :
    activeSetAt left.state epoch.toNat = activeSetAt right.state epoch.toNat := by
  rw [activeSetAt_toNat, activeSetAt_toNat,
    getActiveValidatorIndices_eq_of_chainSteps toLeft toRight fixed leftWithin rightWithin]

/-- The effective balances of each state whose next step may justify a checkpoint.

The state lies on any run of steps from the first state to the last one.

A map from roots to blocks that tells roots apart keeps the set small. -/
def justifyingBalances (config : Config) (checks : SignatureChecks) (block : Root → β)
    (first last : ForkedBeaconState preset) (c : Models.Ffg.Checkpoint β) :
    Set (ValidatorIndex → ℕ) :=
  {weights | ∃ forked after, Relation.ReflTransGen (ChainStep config checks) first forked ∧
    -- Its next step on that run is a slot that ends an epoch.
    --
    -- The epoch step of that slot may justify the checkpoint.
    --
    -- The finalization rules may read it.
    --
    -- That step need not justify the checkpoint.
    ChainStep config checks forked after ∧ after.state.slot ≠ forked.state.slot ∧
    (forked.state.slot + 1) % preset.SLOTS_PER_EPOCH = 0 ∧
    Relation.ReflTransGen (ChainStep config checks) after last ∧
    -- The epoch of the checkpoint is the previous or the current epoch of the state.
    ∃ (current : Bool) (root : Root),
      getBlockRoot forked.state
          (if current then getCurrentEpoch forked.state else getPreviousEpoch forked.state) =
        .ok root ∧
      -- Its block is that of the root that the state records for the start of that epoch.
      c =
        { block := block root
          epoch := (if current then getCurrentEpoch forked.state
            else getPreviousEpoch forked.state).toNat } ∧
      weights = fun index => balanceAt forked.state index.toNat}

omit [Preorder β] in
/-- Each weight of a checkpoint is the effective balances of a state on the chain. -/
theorem exists_state_of_mem_justifyingBalances {block : Root → β}
    {first last : ForkedBeaconState preset} {c : Models.Ffg.Checkpoint β}
    {weights : ValidatorIndex → ℕ}
    -- The map `weights` is a justifying balance of `c` on runs from `first` to `last`.
    (member : weights ∈ justifyingBalances config checks block first last c) :
    -- Steps of the chain take `first` to some state `forked`.
    ∃ forked after, Relation.ReflTransGen (ChainStep config checks) first forked ∧
      -- One step of the chain takes `forked` to `after`.
      ChainStep config checks forked after ∧
      -- That step changes the slot.
      after.state.slot ≠ forked.state.slot ∧
      -- Steps of the chain take `after` to `last`.
      Relation.ReflTransGen (ChainStep config checks) after last ∧
      -- The slot of `forked` is the last of an epoch.
      (forked.state.slot + 1) % preset.SLOTS_PER_EPOCH = 0 ∧
      -- The weights are the effective balances of `forked`.
      weights = (fun i => balanceAt forked.state i.toNat) ∧
      -- Some epoch `epoch` witnesses the epoch of the checkpoint.
      ∃ epoch : Epoch,
        -- That epoch is the current epoch of `forked`.
        (epoch = getCurrentEpoch forked.state ∨
          -- Or that epoch is the previous epoch of `forked`.
          epoch = getPreviousEpoch forked.state) ∧
        -- The checkpoint has that epoch.
        c.epoch = epoch.toNat := by
  obtain ⟨forked, after, toForked, step, moves, ends, toLast, current, root, -, rfl, rfl⟩ :=
    member
  exact ⟨forked, after, toForked, step, moves, toLast, ends, rfl,
    if current then getCurrentEpoch forked.state else getPreviousEpoch forked.state,
    by cases current <;> simp, rfl⟩

/-- The votes that the block steps between the first and the last state cast.

The step lies on any run of steps from the first state to the last one.

So the set may hold votes of several runs, which only widens the voters that the theorem allows. -/
def runVotes (config : Config) (checks : SignatureChecks)
    (first last : ForkedBeaconState preset) : Set (ValidatorIndex × AttestationData) :=
  {vote | ∃ forked after, Relation.ReflTransGen (ChainStep config checks) first forked ∧
    Relation.ReflTransGen (ChainStep config checks) after last ∧
    -- A block casts a vote for each validator that the bits of one of its attestations show.
    --
    -- The committees are those of the state before the block.
    --
    -- The block accepts each of its attestations only when the signature checks accept it.
    --
    -- Reading such a vote as signed by its validator assumes the BLS checks.
    --
    -- It also assumes unforgeable aggregates.
    --
    -- So the voters of a link are validators whose attestations a block of some run applied.
    vote ∈ blockStepVotes config checks forked after}

/-- The active sets, balances and votes of a run meet the hypotheses of one of its steps. -/
theorem SlackStepHypotheses.of_activeSetAt
    {first forked after last : ForkedBeaconState preset}
    -- Steps of the chain take `first` to `forked`.
    (reach : Relation.ReflTransGen (ChainStep config checks) first forked)
    -- One step of the chain takes `forked` to `after`.
    (step : ChainStep config checks forked after)
    -- Steps of the chain take `after` to `last`.
    (rest : Relation.ReflTransGen (ChainStep config checks) after last)
    -- The step meets the bounds on the stake and the blocks.
    (bounds : SlackStepBounds block forked after)
    (within : PqUncrossed forked.fork last.fork) :
    -- The step meets the hypotheses with the active sets that `last` reads.
    SlackStepHypotheses config checks (fun c => activeSetAt last.state c.epoch)
      (fun c => activeSetAt last.state (c.epoch + 1))
      -- The weights are the justifying balances, and the votes are those of the run.
      (justifyingBalances config checks block first last) (runVotes config checks first last)
      block forked after := by
  -- The active set of an epoch is fixed from the step that justifies a checkpoint of it on.
  --
  -- So the last state gives the validator set that this step reads.
  obtain ⟨stepWithin, restWithin⟩ :=
    within_pq_split step.fork_le (fork_le_of_chainSteps rest) within
  have kept : ActiveKept (getCurrentEpoch forked.state) forked.state last.state :=
    ((step.activeKept stepWithin).trans ((activeKept_of_chainSteps rest restWithin).mono
      (activityFixedEpoch_mono step.currentEpoch_le))).mono
        (getCurrentEpoch_le_activityFixedEpoch _)
  refine ⟨bounds, fun vote member => ⟨forked, after, reach, rest, member⟩,
    fun moved boundary current root rootOk => ?_⟩
  have previous := getPreviousEpoch_toNat forked.state
  set epoch := if current then getCurrentEpoch forked.state else getPreviousEpoch forked.state
    with epochEq
  have recent : epoch = getPreviousEpoch forked.state ∨ epoch = getCurrentEpoch forked.state := by
    cases current
    · exact .inl rfl
    · exact .inr rfl
  have below : epoch ≤ getCurrentEpoch forked.state := by
    rcases recent with same | same
    · rw [same, UInt64.le_iff_toNat_le, previous]
      omega
    · rw [same]
      exact UInt64.le_refl _
  have activeEq : activeSetAt last.state epoch.toNat =
      (getActiveValidatorIndices forked.state epoch).toFinset := by
    rw [activeSetAt_toNat, kept.getActiveValidatorIndices_eq below]
  refine ⟨activeEq, ⟨forked, after, reach, step, moved, boundary, rest, current, root, rootOk,
    rfl, rfl⟩, ?_⟩
  dsimp only
  -- For a checkpoint of the current epoch, the step reads no second set.
  --
  -- Its validators that exit at the next epoch then count as slack, which that step does not need.
  by_cases same : epoch = getCurrentEpoch forked.state
  · rw [activeEq, same]
    exact Finset.inter_subset_left
  -- The previous epoch is then below the current one, so its next epoch is the current one.
  --
  -- So the last state also gives the second set that the step reads.
  have previousEq : epoch = getPreviousEpoch forked.state := recent.resolve_right same
  have next : epoch.toNat + 1 = (getCurrentEpoch forked.state).toNat := by
    have ne := mt UInt64.toNat_inj.mp same
    rw [previousEq, previous] at ne ⊢
    omega
  rw [next, activeSetAt_toNat _ (getCurrentEpoch forked.state),
    kept.getActiveValidatorIndices_eq (UInt64.le_refl _)]
  exact Finset.inter_subset_right

/-- The active sets, balances and votes of a run meet the hypotheses of each of its steps. -/
theorem SlackStepHypotheses.of_activeSetAt_of_chainSteps {first last : ForkedBeaconState preset}
    (within : PqUncrossed first.fork last.fork)
    -- Each step on a run from `first` to `last` meets the bounds of a step.
    (meets : ∀ forked after,
      Relation.ReflTransGen (ChainStep config checks) first forked →
      ChainStep config checks forked after →
      Relation.ReflTransGen (ChainStep config checks) after last →
      SlackStepBounds block forked after)
    -- Two states `forked` and `after`.
    (forked after : ForkedBeaconState preset)
    -- Steps of the chain take `first` to `forked`.
    (reach : Relation.ReflTransGen (ChainStep config checks) first forked)
    -- One step of the chain takes `forked` to `after`.
    (step : ChainStep config checks forked after)
    -- Steps of the chain take `after` to `last`.
    (rest : Relation.ReflTransGen (ChainStep config checks) after last) :
    -- The step meets the hypotheses with the active sets that `last` reads.
    SlackStepHypotheses config checks (fun c => activeSetAt last.state c.epoch)
      (fun c => activeSetAt last.state (c.epoch + 1))
      -- The weights are the justifying balances, and the votes are those of the run.
      (justifyingBalances config checks block first last) (runVotes config checks first last)
      block forked after :=
  .of_activeSetAt reach step rest (meets forked after reach step rest)
    (within_pq_split (fork_le_of_chainSteps reach) (Nat.le_trans step.fork_le
      (fork_le_of_chainSteps rest)) within).2

/-- The roots ordered by the links of reached states meet the bounds of each step of a run. -/
theorem SlackStepBounds.of_toChainRoot {first last : ForkedBeaconState preset}
    -- Take a step from `forked` to `after` on a run from `first` to `last`.
    (large : ∀ forked after,
      Relation.ReflTransGen (ChainStep config checks) first forked →
      ChainStep config checks forked after →
      Relation.ReflTransGen (ChainStep config checks) after last →
      -- Suppose the step changes the slot.
      after.state.slot ≠ forked.state.slot →
      -- Suppose the slot of `forked` is the last of an epoch.
      (forked.state.slot + 1) % preset.SLOTS_PER_EPOCH = 0 →
      -- Then three increments are less than twice the current active stake of `forked`.
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * stake (fun index => balanceAt forked.state index.toNat)
          (getActiveValidatorIndices forked.state (getCurrentEpoch forked.state)).toFinset)
    -- Two states `forked` and `after`.
    (forked after : ForkedBeaconState preset)
    -- Steps of the chain take `first` to `forked`.
    (reach : Relation.ReflTransGen (ChainStep config checks) first forked)
    -- One step of the chain takes `forked` to `after`.
    (step : ChainStep config checks forked after)
    -- Steps of the chain take `after` to `last`.
    (rest : Relation.ReflTransGen (ChainStep config checks) after last) :
    -- The step meets the bounds, with the roots of the chains from `first` as blocks.
    SlackStepBounds (toChainRoot config checks first) forked after :=
  ⟨large forked after reach step rest,
    fun _ member => Relation.ReflTransGen.single ⟨after, reach.tail step, member⟩⟩

/-- Along a run of steps of a chain from genesis, both justified checkpoints are slack-justified. -/
theorem slackJustifiedCheckpoints_activeSetAt_of_chainSteps
    -- An epoch must have at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of roots must cover two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The seed lookahead must leave room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {fork : Fork} {state : BeaconState preset fork} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The genesis fork is Phase 0.
    {phase0 : fork = .phase0}
    -- Genesis from the Eth1 block hash, its timestamp and the deposits gives `state`.
    (computed :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok state)
    {last : ForkedBeaconState preset}
    -- Steps of the chain take the genesis state to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, state⟩ last)
    (early : last.fork < .pq)
    -- Each step on any run from genesis to the last state must meet the bounds on stake and blocks.
    (meets : ∀ forked after,
      Relation.ReflTransGen (ChainStep config checks) ⟨fork, state⟩ forked →
      ChainStep config checks forked after →
      Relation.ReflTransGen (ChainStep config checks) after last →
      -- The step meets the bounds on the stake and the order of the blocks of the model.
      SlackStepBounds block forked after) :
    -- Both justified checkpoints are slack-justified, with the active set of an epoch in `last`.
    SlackJustifiedCheckpoints (fun c => activeSetAt last.state c.epoch)
      -- The second set of a checkpoint is the active set of the next epoch, in the last state.
      (fun c => activeSetAt last.state (c.epoch + 1))
      -- The weights of a checkpoint are effective balances at the end of its epoch or the next.
      (justifyingBalances config checks block ⟨fork, state⟩ last) (block (Vector.replicate 32 0))
      (ffgVotes block (runVotes config checks ⟨fork, state⟩ last)) block last.state :=
  -- The validator set of a checkpoint is the active set of its epoch in the last state.
  --
  -- Its second set is the active set of the next epoch in the last state.
  --
  -- Its weights are the effective balances of each state at the end of its epoch or the next one.
  --
  -- That state must record its root for its epoch.
  --
  -- The votes are those that the block steps between genesis and the last state cast.
  --
  -- Each vote comes from an attestation that a block of some run between them applied.
  --
  -- Each step then asks only the stake, the order of the blocks and the preset.
  slackJustifiedCheckpoints_of_chainSteps positive window apart computed steps
    (SlackStepHypotheses.of_activeSetAt_of_chainSteps (.inl early) meets)

/-- Along a run of steps of a chain from genesis, both justified checkpoints are slack-justified. -/
theorem slackJustifiedCheckpoints_chainRoot_of_chainSteps
    -- An epoch must have at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of roots must cover two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The seed lookahead must leave room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {fork : Fork} {state : BeaconState preset fork} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The genesis fork is Phase 0.
    {phase0 : fork = .phase0}
    -- Genesis from the Eth1 block hash, its timestamp and the deposits gives `state`.
    (computed :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok state)
    {last : ForkedBeaconState preset}
    -- Steps of the chain take the genesis state to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, state⟩ last)
    (early : last.fork < .pq)
    -- Each step on any run between genesis and the last state must meet the bound on the stake.
    (large : ∀ forked after,
      Relation.ReflTransGen (ChainStep config checks) ⟨fork, state⟩ forked →
      ChainStep config checks forked after →
      Relation.ReflTransGen (ChainStep config checks) after last →
      after.state.slot ≠ forked.state.slot →
      (forked.state.slot + 1) % preset.SLOTS_PER_EPOCH = 0 →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * stake (fun index => balanceAt forked.state index.toNat)
          (getActiveValidatorIndices forked.state (getCurrentEpoch forked.state)).toFinset) :
    -- Both justified checkpoints are slack-justified, with the active set of an epoch in `last`.
    SlackJustifiedCheckpoints (fun c => activeSetAt last.state c.epoch)
      -- The second set of a checkpoint is the active set of the next epoch, in the last state.
      (fun c => activeSetAt last.state (c.epoch + 1))
      -- The weights of a checkpoint are effective balances at the end of its epoch or the next.
      (justifyingBalances config checks (toChainRoot config checks ⟨fork, state⟩)
        ⟨fork, state⟩ last)
      -- The genesis block of the model is the zero root.
      (toChainRoot config checks ⟨fork, state⟩ (Vector.replicate 32 0))
      -- The votes are those that the block steps between genesis and the last state cast.
      (ffgVotes (toChainRoot config checks ⟨fork, state⟩)
        (runVotes config checks ⟨fork, state⟩ last))
      -- The blocks are the roots, ordered by the links of the states that genesis reaches.
      (toChainRoot config checks ⟨fork, state⟩) last.state :=
  slackJustifiedCheckpoints_activeSetAt_of_chainSteps positive window apart computed steps early
    -- Two roots are linked when a state that genesis reaches records them at consecutive slots.
    --
    -- The zero root is also linked to the root recorded at slot zero.
    --
    -- Then the order of the blocks holds by construction, and the step asks only the stake.
    (SlackStepBounds.of_toChainRoot large)

end EthLib.Consensus
