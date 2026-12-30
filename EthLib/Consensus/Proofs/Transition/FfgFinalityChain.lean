module

public import EthLib.Consensus.Proofs.Transition.FfgFinality
public import EthLib.Consensus.Proofs.Transition.FfgSlackActive

/-!
# Proofs: along a chain, the finalized checkpoint is slack-finalized in Casper FFG

Each step of a chain keeps the finalized checkpoint slack-finalized, with two facts of the bits:

- A set bit 0 gives a slack link from the previous to the current justified checkpoint.
- A set bit 1 makes the checkpoint two epochs back slack-justified.

So along a chain from the genesis state built from deposits, it is slack-finalized in the model.

Gasper Definition 4.9 defines `k`-finalization.

The paper is [arXiv 2003.03052v3](https://arxiv.org/abs/2003.03052v3).
-/

@[expose] public section

namespace EthLib.Consensus

open Base Models Models.Ffg

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {β : Type*} [Preorder β]
  {V U : Models.Ffg.Checkpoint β → Finset ValidatorIndex}
  {W : Models.Ffg.Checkpoint β → Set (ValidatorIndex → ℕ)} {genesis : β}
  {attested : Set (ValidatorIndex × AttestationData)} {block : Root → β}

/-- The properties of a state that the steps of a chain keep, with finality.

They are those for the justified checkpoints, and three more:

- The map from roots to blocks keeps in order the roots the state records at consecutive slots.
- The two newest bits carry their facts for the current epoch.
- The finalized checkpoint is slack-finalized in the model. -/
structure SlackFinalityInvariant (V U : Models.Ffg.Checkpoint β → Finset ValidatorIndex)
    (W : Models.Ffg.Checkpoint β → Set (ValidatorIndex → ℕ)) (genesis : β)
    (attested : Set (ValidatorIndex × AttestationData)) (block : Root → β)
    (forked : ForkedBeaconState preset) : Prop
    extends SlackChainInvariant V U W genesis attested block forked where
  /-- The map from roots to blocks keeps the roots of consecutive slots in order. -/
  links : ∀ link ∈ rootLinks forked.state, block link.1 ≤ block link.2
  /-- The two newest bits carry their facts for the current epoch.

  The rules of finalization read epochs as justified that no field of the state holds.

  A set bit 0 gives a slack link from the previous to the current justified checkpoint.

  A set bit 1 makes the checkpoint two epochs back slack-justified. -/
  bits : SlackBits V U W genesis (ffgVotes block attested) block
    (getCurrentEpoch forked.state).toNat forked.state
  /-- The finalized checkpoint is slack-finalized. -/
  finalized : SlackFinalized V U W genesis (ffgVotes block attested)
    (forked.state.finalizedCheckpoint.toFfg block)

/-- A step keeps finality when the votes back participation in the next state. -/
theorem SlackFinalityInvariant.of_participation
    -- An epoch must have at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of roots must cover three epochs, as both presets do.
    (window : 3 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    {forked after : ForkedBeaconState preset}
    -- The state `forked` has the properties of the states of a chain, with finality.
    (holds : SlackFinalityInvariant V U W genesis attested block forked)
    -- The step meets the stake bound and orders the recorded roots.
    (bounds : SlackStepBounds block forked after)
    -- At an epoch boundary the weights and sets match both recent epochs.
    (sets : after.state.slot ≠ forked.state.slot →
      (forked.state.slot + 1) % preset.SLOTS_PER_EPOCH = 0 → ∀ current : Bool,
        TargetSetsMatch V U W block forked.state
          (if current then getCurrentEpoch forked.state else getPreviousEpoch forked.state))
    -- The pending attestations and target flags after this step come from the chosen votes.
    (backed : PendingVoted attested after.state ∧ TargetFlagsVoted attested after.state)
    -- One step of the chain goes from `forked` to `after`.
    (step : ChainStep config checks forked after) :
    -- The state `after` has those properties too.
    SlackFinalityInvariant V U W genesis attested block after := by
  have base := holds.toSlackChainInvariant.of_participation positive (by omega) bounds sets
    backed step
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    -- The upgrades keep the slot, the roots, the bits and the three checkpoints.
    have slot := processUpgrades_slot upgraded
    have roots := processUpgrades_blockRoots upgraded
    have bitsEq := processUpgrades_justificationBits upgraded
    obtain ⟨previous, current⟩ := processUpgrades_justified upgraded
    have finalizedEq := (processUpgrades_invariant
      (advanceSlot_invariant holds.invariant advancedOk).1 upgraded).2
    have moved := advanceSlotAcross_slot_ne computed
    obtain ⟨bits, finalized⟩ := advanceSlot_slackBits window holds.flagsVoted
      holds.pendingVoted (bounds.large moved) block subset_rfl holds.invariant.settled
      holds.separated (sets moved) holds.roots holds.links holds.slack holds.bits
      holds.finalized advancedOk
    have currentEq : getCurrentEpoch after.state = getCurrentEpoch advanced := by
      simp only [getCurrentEpoch, slot]
    refine ⟨base, bounds.links, ?_, ?_⟩
    · rw [currentEq]
      exact bits.congr slot roots bitsEq previous current
    · rw [finalizedEq]
      exact finalized
  | @block _ pre post engine signed validateResult applied =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps applied
    have blockOk := run.processedOk
    have frame := frame_processBlock blockOk
    have currentEq : getCurrentEpoch run.result = getCurrentEpoch pre := frame.epochs.1
    refine ⟨base, bounds.links, ?_, ?_⟩
    · rw [currentEq]
      exact holds.bits.congr frame.slot (processBlock_blockRoots blockOk) frame.justificationBits
        frame.previousJustified frame.currentJustified
    · rw [frame.finalized]
      exact holds.finalized

/-- One step of a chain keeps the properties of its states, with finality. -/
theorem SlackFinalityInvariant.of_chainStep
    -- An epoch must have at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of roots must cover three epochs, as both presets do.
    (window : 3 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The seed lookahead must leave room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {forked after : ForkedBeaconState preset}
    -- The state `forked` has the properties of the states of a chain, with finality.
    (holds : SlackFinalityInvariant V U W genesis attested block forked)
    -- The step from `forked` to `after` meets its hypotheses.
    (hypotheses : SlackStepHypotheses config checks V U W attested block forked after)
    -- One step of the chain goes from `forked` to `after`.
    (step : ChainStep config checks forked after) :
    -- The state `after` has those properties too.
    SlackFinalityInvariant V U W genesis attested block after :=
  holds.of_participation positive window hypotheses.toSlackStepBounds hypotheses.sets
    (votedParticipation_chainStep positive (by omega) apart holds.early
      ⟨holds.pendingVoted, holds.flagsVoted⟩ hypotheses.applied step) step

/-- The genesis state has the properties of the states of a chain, with finality. -/
theorem initializeBeaconStateFromEth1_slackFinalityInvariant {fork : Fork}
    -- A state `state`, the eth1 block hash and its timestamp.
    {state : BeaconState preset fork} {eth1BlockHash : Hash32} {eth1Timestamp : UInt64}
    -- The deposits of genesis.
    {deposits : Array Deposit}
    -- The fork is Phase 0.
    {phase0 : fork = .phase0}
    -- Genesis from those inputs gives `state`.
    (computed :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok state) :
    -- The invariant holds with the block of the zero root as the genesis block.
    SlackFinalityInvariant V U W (block (Vector.replicate 32 0)) attested block
      -- It holds for the state `state`.
      ⟨fork, state⟩ := by
  obtain ⟨bitsEq, finalizedEq⟩ := initializeBeaconStateFromEth1_finality computed
  refine ⟨initializeBeaconStateFromEth1_slackChainInvariant computed, fun link member => ?_,
    ⟨fun _ => ?_, fun set => ?_, fun set => ?_⟩, ?_⟩
  · rcases member with ⟨_, read, -⟩ | ⟨-, read⟩ <;>
      exact absurd read (getBlockRootAtSlot_initializeBeaconStateFromEth1 computed _ _)
  · simp [bitsEq]
  · simp [bitsEq] at set
  · simp [bitsEq] at set
  -- The genesis checkpoint is finalized in the model, as the genesis state finalizes it.
  · rw [finalizedEq]
    exact .inl rfl

/-- Along a run of steps of a chain from genesis, the finalized checkpoint is slack-finalized. -/
theorem slackFinalized_of_chainSteps
    -- An epoch must have at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of roots must cover three epochs.
    (window : 3 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The seed lookahead must leave room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {fork : Fork} {state : BeaconState preset fork} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The genesis state built from deposits exists only at Phase 0.
    {phase0 : fork = .phase0}
    -- Genesis from those inputs gives `state`.
    (computed :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok state)
    {last : ForkedBeaconState preset}
    -- A run of steps of the chain goes from the genesis state to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, state⟩ last)
    -- Each step must meet its hypotheses when a run from genesis reaches it and it reaches `last`.
    (meets : ∀ forked after,
      -- A run of steps goes from the genesis state to `forked`.
      Relation.ReflTransGen (ChainStep config checks) ⟨fork, state⟩ forked →
      -- One step goes from `forked` to `after`.
      ChainStep config checks forked after →
      -- A run of steps goes from `after` to `last`.
      Relation.ReflTransGen (ChainStep config checks) after last →
      -- The step meets its bounds and casts votes in `attested`; `V`, `U`, `W` match at epoch ends.
      SlackStepHypotheses config checks V U W attested block forked after) :
    -- The finalized checkpoint of `last` is slack-finalized for the sets and weights `V`, `U`, `W`.
    SlackFinalized V U W
      -- The genesis block of the model is the block of the zero root.
      (block (Vector.replicate 32 0))
      -- The votes are those that `attested` casts.
      (ffgVotes block attested)
      (last.state.finalizedCheckpoint.toFfg block) := by
  have chain := chainSteps_and steps meets
  clear steps meets
  suffices holds : SlackFinalityInvariant V U W (block (Vector.replicate 32 0)) attested block
      last from holds.finalized
  induction chain with
  | refl => exact initializeBeaconStateFromEth1_slackFinalityInvariant computed
  | tail _ step ih => exact ih.of_chainStep positive window apart step.2 step.1

/-- Along a run of steps of a chain from genesis, the finalized checkpoint is slack-finalized. -/
theorem slackFinalized_activeSetAt_of_chainSteps
    -- An epoch must have at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of roots must cover three epochs.
    (window : 3 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The seed lookahead must leave room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {fork : Fork} {state : BeaconState preset fork} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The genesis state built from deposits exists only at Phase 0.
    {phase0 : fork = .phase0}
    -- Genesis from those inputs gives `state`.
    (computed :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok state)
    {last : ForkedBeaconState preset}
    -- A run of steps of the chain goes from the genesis state to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, state⟩ last)
    -- Each step on any run between them must meet the bounds on the stake and the blocks.
    (meets : ∀ forked after,
      -- A run of steps goes from the genesis state to `forked`.
      Relation.ReflTransGen (ChainStep config checks) ⟨fork, state⟩ forked →
      -- One step goes from `forked` to `after`.
      ChainStep config checks forked after →
      -- A run of steps goes from `after` to `last`.
      Relation.ReflTransGen (ChainStep config checks) after last →
      -- The step meets the bound on the stake, and `block` orders the root links of `after`.
      SlackStepBounds block forked after) :
    -- The sets, weights and votes are those of the theorem on justified checkpoints.
    SlackFinalized
      -- The validator set of a checkpoint is the active set of its epoch in the last state.
      (fun c => activeSetAt last.state c.epoch)
      -- The later set of a checkpoint is the active set of its next epoch in the last state.
      (fun c => activeSetAt last.state (c.epoch + 1))
      -- Its weights are effective balances of run states ending its epoch or the next at its root.
      (justifyingBalances config checks block ⟨fork, state⟩ last)
      -- The genesis block of the model is the block of the zero root.
      (block (Vector.replicate 32 0))
      -- The votes are those that the block steps between genesis and the last state cast.
      (ffgVotes block (runVotes config checks ⟨fork, state⟩ last))
      -- The finalized checkpoint of the last state is slack-finalized.
      (last.state.finalizedCheckpoint.toFfg block) :=
  slackFinalized_of_chainSteps positive window apart computed steps
    (SlackStepHypotheses.of_activeSetAt_of_chainSteps meets)

/-- Along a run of steps of a chain from genesis, the finalized checkpoint is slack-finalized. -/
theorem slackFinalized_chainRoot_of_chainSteps
    -- An epoch must have at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of roots must cover three epochs.
    (window : 3 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The seed lookahead must leave room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {fork : Fork} {state : BeaconState preset fork} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The genesis state built from deposits exists only at Phase 0.
    {phase0 : fork = .phase0}
    -- Genesis from those inputs gives `state`.
    (computed :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok state)
    {last : ForkedBeaconState preset}
    -- A run of steps of the chain goes from the genesis state to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, state⟩ last)
    -- Each step on a run between them that ends an epoch must meet the bound on the stake.
    (large : ∀ forked after,
      -- A run of steps goes from the genesis state to `forked`.
      Relation.ReflTransGen (ChainStep config checks) ⟨fork, state⟩ forked →
      -- One step goes from `forked` to `after`.
      ChainStep config checks forked after →
      -- A run of steps goes from `after` to `last`.
      Relation.ReflTransGen (ChainStep config checks) after last →
      -- The step moves the slot.
      after.state.slot ≠ forked.state.slot →
      -- The slot of `forked` is the last of its epoch.
      (forked.state.slot + 1) % preset.SLOTS_PER_EPOCH = 0 →
      -- The current active stake of `forked` is more than one and a half increments.
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * stake (fun index => balanceAt forked.state index.toNat)
          (getActiveValidatorIndices forked.state (getCurrentEpoch forked.state)).toFinset) :
    -- The finalized checkpoint of the last state is slack-finalized.
    SlackFinalized
      -- The validator set of a checkpoint is the active set of its epoch in the last state.
      (fun c => activeSetAt last.state c.epoch)
      -- The later set of a checkpoint is the active set of its next epoch in the last state.
      (fun c => activeSetAt last.state (c.epoch + 1))
      -- Its weights are effective balances of run states ending its epoch or the next at its root.
      (justifyingBalances config checks (toChainRoot config checks ⟨fork, state⟩)
        ⟨fork, state⟩ last)
      -- The genesis block of the model is the zero root.
      (toChainRoot config checks ⟨fork, state⟩ (Vector.replicate 32 0))
      -- The votes are those that the block steps between genesis and the last state cast.
      (ffgVotes (toChainRoot config checks ⟨fork, state⟩)
        (runVotes config checks ⟨fork, state⟩ last))
      -- The finalized checkpoint of `last` is read with roots as blocks, in the order of the run.
      (last.state.finalizedCheckpoint.toFfg (toChainRoot config checks ⟨fork, state⟩)) :=
  slackFinalized_activeSetAt_of_chainSteps positive window apart computed steps
    (SlackStepBounds.of_toChainRoot large)

end EthLib.Consensus
