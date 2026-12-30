module

public import EthLib.Consensus.Proofs.Transition.FfgFinalityChain
public import EthLib.Consensus.Proofs.Transition.Trace

/-!
# Proofs: the votes and weights of Casper FFG checkpoints on one validated run

Each weight comes from a state just before a step of this run changes the epoch.

A set of votes suffices if it backs participation after each step.

The validator sets follow the slack refinement of Gasper §8.6.

The paper is [arXiv 2003.03052v3](https://arxiv.org/abs/2003.03052v3).
-/

@[expose] public section

namespace EthLib.Consensus

open Base Models Models.Ffg

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {g last : ForkedBeaconState preset} {β : Type*} {block : Root → β}

/-- The effective balances at the end of the checkpoint epoch or the next one on this run.

The step after that state belongs to the run and moves the epoch.

That state must record the root of the checkpoint. -/
def Run.checkpointWeights (run : Run config checks g last) (block : Root → β)
    (c : Models.Ffg.Checkpoint β) : Set (ValidatorIndex → ℕ) :=
  {weights | ∃ before after, ∃ step : Step config checks before after,
    run.Contains step ∧
    -- Only a slot step that ends an epoch moves the epoch, as in the weights of any chain.
    getCurrentEpoch before.state < getCurrentEpoch after.state ∧
    ∃ epoch root, (epoch = getCurrentEpoch before.state ∨ epoch = getPreviousEpoch before.state) ∧
      getBlockRoot before.state epoch = .ok root ∧
      c = { block := block root, epoch := epoch.toNat } ∧
      weights = fun index => balanceAt before.state index.toNat}

/-- The votes of any block that leads from one state of this run to the next. -/
def Run.stepVotes (run : Run config checks g last) :
    Set (ValidatorIndex × AttestationData) :=
  -- A vote reads as signed by its validator only under the BLS checks and unforgeable aggregates.
  {vote | ∃ before after, ∃ step : Step config checks before after,
    run.Contains step ∧ vote ∈ blockStepVotes config checks before after}

/-- A slot step at the end of an epoch moves to a later epoch, even across upgrades. -/
private theorem epoch_lt_of_boundary {before after : ForkedBeaconState preset}
    (step : ChainStep config checks before after) (moves : after.state.slot ≠ before.state.slot)
    (ends : (before.state.slot + 1) % preset.SLOTS_PER_EPOCH = 0) :
    getCurrentEpoch before.state < getCurrentEpoch after.state := by
  cases step with
  | block engine signed validate ok =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    exact (moves (frame_processBlock run.processedOk).slot).elim
  | slot ok =>
    obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
    have next := advanceSlot_slot slotOk
    have eq : advanced.slot = before.state.slot + 1 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, UInt64.toNat_one, ← next, Nat.mod_eq_of_lt advanced.slot.toNat_lt]
    rw [UInt64.lt_iff_toNat_lt, getCurrentEpoch_toNat, getCurrentEpoch_toNat,
      processUpgrades_slot upgrades, nextSlot_epoch_of_boundary next (eq.symm ▸ ends)]
    exact Nat.lt_succ_self _

/-- Votes that back participation along a run suffice for its finality. -/
theorem Run.slackFinalized_of_participation [Preorder β] (run : Run config checks g last)
    -- The state `g` is a genesis state, built from deposits at Phase 0.
    (genesis : Genesis config checks g)
    -- An epoch must have at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of roots must cover three epochs.
    (window : 3 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- Only the steps of the run must meet the bound on the stake and keep the root links in order.
    (meets : ∀ {u v} (step : Step config checks u v), run.Contains step →
      SlackStepBounds block u v)
    {attested : Set (ValidatorIndex × AttestationData)}
    -- Each step keeps the pending attestations and target flags backed by the chosen votes.
    (backed : ∀ {u v} (step : Step config checks u v), run.Contains step →
      JustifiedEarly u.state → PendingVoted attested u.state ∧ TargetFlagsVoted attested u.state →
      PendingVoted attested v.state ∧ TargetFlagsVoted attested v.state) :
    -- The finalized checkpoint of the last state is slack-finalized.
    SlackFinalized
      -- The validator set of a checkpoint is the active set of its epoch in the last state.
      (fun c => activeSetAt last.state c.epoch)
      -- The later set of a checkpoint is the active set of its next epoch in the last state.
      (fun c => activeSetAt last.state (c.epoch + 1))
      -- Its weights are the effective balances on the run at the end of its epoch or the next.
      (run.checkpointWeights block)
      -- The genesis block of the model is the block of the zero root.
      (block (Vector.replicate 32 0))
      -- The same votes back participation throughout the run.
      (ffgVotes block attested)
      (last.state.finalizedCheckpoint.toFfg block) := by
  -- Keep the sets and weights of the whole run fixed as the prefix grows.
  suffices holds : ∀ {middle} (pre : Run config checks g middle),
      (∀ {u v} (step : Step config checks u v), pre.Contains step → run.Contains step) →
      SlackFinalityInvariant (fun c => activeSetAt last.state c.epoch)
        (fun c => activeSetAt last.state (c.epoch + 1)) (run.checkpointWeights block)
        (block (Vector.replicate 32 0)) attested block middle from
    (holds run (fun _ h => h)).finalized
  intro middle pre
  induction pre with
  | nil =>
    intro _
    obtain ⟨hash, time, deposits, phase0, computed⟩ := genesis
    exact initializeBeaconStateFromEth1_slackFinalityInvariant computed
  | @snoc middle next pre step ih =>
    intro subset
    have here := subset step (.last pre step)
    obtain ⟨_, post, _⟩ := run.contains_split step here
    have original := SlackStepHypotheses.of_activeSetAt pre.chainSteps step.chainStep
      post.chainSteps (meets step here)
    -- The state after this step has only participation backed by the same vote set.
    have prior := ih fun _ h => subset _ (.earlier h step)
    apply prior.of_participation positive window (meets step here) _
      (backed step here prior.early ⟨prior.pendingVoted, prior.flagsVoted⟩) step.chainStep
    intro moved ends current root read
    -- Keep the active sets and use this very step as the witness for its weight.
    obtain ⟨active, _, second⟩ := original.sets moved ends current root read
    refine ⟨active, ⟨middle, next, step, here, epoch_lt_of_boundary step.chainStep moved ends,
      _, root, ?_, read, rfl, rfl⟩, second⟩
    cases current <;> simp

/-- The finalized checkpoint of a run from genesis is slack-finalized with that run's weights. -/
theorem Run.slackFinalized [Preorder β] (run : Run config checks g last)
    -- The state `g` is a genesis state, built from deposits at Phase 0.
    (genesis : Genesis config checks g)
    -- An epoch must have at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of roots must cover three epochs.
    (window : 3 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The seed lookahead must leave room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Only the steps of the run must meet the bound on the stake and keep the root links in order.
    (meets : ∀ {u v} (step : Step config checks u v), run.Contains step →
      SlackStepBounds block u v) :
    -- The finalized checkpoint of the last state is slack-finalized.
    SlackFinalized
      -- The validator set of a checkpoint is the active set of its epoch in the last state.
      (fun c => activeSetAt last.state c.epoch)
      -- The later set of a checkpoint is the active set of its next epoch in the last state.
      (fun c => activeSetAt last.state (c.epoch + 1))
      -- Its weights are the effective balances on the run at the end of its epoch or the next.
      (run.checkpointWeights block)
      -- The genesis block of the model is the block of the zero root.
      (block (Vector.replicate 32 0))
      -- Any block between the endpoints of a step may supply votes.
      (ffgVotes block run.stepVotes)
      (last.state.finalizedCheckpoint.toFfg block) := by
  apply run.slackFinalized_of_participation genesis positive window meets
  intro u v step member early backed
  exact votedParticipation_chainStep positive (by omega) apart early backed
    (fun _ cast => ⟨u, v, step, member, cast⟩) step.chainStep

end EthLib.Consensus
