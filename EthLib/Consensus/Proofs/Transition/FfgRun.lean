module

public import EthLib.Consensus.Proofs.Transition.FfgFinalityChain
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.Operations

/-!
# Proofs: the weights of Casper FFG checkpoints on one validated run

Each weight comes from a state just before a step of this run changes the epoch.

The validator sets follow the slack refinement of Gasper §8.6.

The paper is [arXiv 2003.03052v3](https://arxiv.org/abs/2003.03052v3).
-/

@[expose] public section

namespace EthLib.Consensus

open Base Models Models.Ffg

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {g x last : ForkedBeaconState preset} {β : Type*} {block : Root → β}

/-- The effective balances at the end of the checkpoint epoch or the next one on this run.

The state must record the root of the checkpoint, and its slot step must belong to the run. -/
def Run.checkpointWeights (run : Run config checks g last) (block : Root → β)
    (c : Models.Ffg.Checkpoint β) : Set (ValidatorIndex → ℕ) :=
  {weights | ∃ before after, ∃ step : Step config checks before after,
    run.Contains step ∧
    getCurrentEpoch before.state < getCurrentEpoch after.state ∧
    ∃ epoch root, (epoch = getCurrentEpoch before.state ∨ epoch = getPreviousEpoch before.state) ∧
      getBlockRoot before.state epoch = .ok root ∧ c = ⟨block root, epoch.toNat⟩ ∧
      weights = fun index => balanceAt before.state index.toNat}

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

/-- Each checkpoint weight from the epoch of `x` on comes from the run after `x`.

The prefix from `x` ends at the state that records the root, just before its epoch changes. -/
theorem Run.prefix_of_mem_checkpointWeights (shared : Run config checks g x)
    (run : Run config checks x last) {c : Models.Ffg.Checkpoint β} {w : ValidatorIndex → ℕ}
    (member : w ∈ (shared.append run).checkpointWeights block c)
    (later : (getCurrentEpoch x.state).toNat ≤ c.epoch) :
    ∃ (before after : ForkedBeaconState preset) (pre : Run config checks x before)
      (step : Step config checks before after) (post : Run config checks after last),
      run = (pre.snoc step).append post ∧
      getCurrentEpoch before.state < getCurrentEpoch after.state ∧
      w = (fun i => balanceAt before.state i.toNat) ∧ ∃ epoch : Epoch,
        (epoch = getCurrentEpoch before.state ∨ epoch = getPreviousEpoch before.state) ∧
        c.epoch = epoch.toNat ∧ ∃ root, getBlockRoot before.state epoch = .ok root ∧
          c.block = block root := by
  obtain ⟨before, after, step, contains, crosses, epoch, root, recent, read, rfl, rfl⟩ := member
  rcases (shared.contains_append run step).mp contains with earlier | here
  · -- If the step preceded `x`, the epoch of `x` would already exceed the checkpoint epoch.
    obtain ⟨_, post, _⟩ := shared.contains_split step earlier
    have le := currentEpoch_le_of_chainSteps post.chainSteps
    rw [UInt64.le_iff_toNat_le] at le
    rw [UInt64.lt_iff_toNat_lt] at crosses
    have previous := getPreviousEpoch_toNat before.state
    change (getCurrentEpoch x.state).toNat ≤ epoch.toNat at later
    rcases recent with rfl | rfl <;> omega
  · obtain ⟨pre, post, split⟩ := run.contains_split step here
    exact ⟨before, after, pre, step, post, split, crosses, rfl, epoch, recent, rfl, root, read, rfl⟩

/-- The finalized checkpoint of a run from genesis is slack-finalized with that run's weights.

Only steps of the run need the stake and root order bounds.

The votes still range over all paths between the endpoints. -/
theorem Run.slackFinalized [Preorder β] (run : Run config checks g last)
    (genesis : Genesis config checks g) (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (window : 3 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (meets : ∀ {u v} (step : Step config checks u v), run.Contains step →
      SlackStepBounds block u v) :
    SlackFinalized (fun c => activeSetAt last.state c.epoch)
      (fun c => activeSetAt last.state (c.epoch + 1)) (run.checkpointWeights block)
      (block (Vector.replicate 32 0)) (ffgVotes block (runVotes config checks g last))
      (last.state.finalizedCheckpoint.toFfg block) := by
  -- Keep the sets and weights of the whole run fixed as the prefix grows.
  suffices holds : ∀ {middle} (pre : Run config checks g middle),
      (∀ {u v} (step : Step config checks u v), pre.Contains step → run.Contains step) →
      SlackFinalityInvariant (fun c => activeSetAt last.state c.epoch)
        (fun c => activeSetAt last.state (c.epoch + 1)) (run.checkpointWeights block)
        (block (Vector.replicate 32 0)) (runVotes config checks g last) block middle from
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
    apply (ih fun _ h => subset _ (.earlier h step)).of_chainStep positive window apart
      _ step.chainStep
    refine ⟨meets step here, original.applied, fun moved ends current root read => ?_⟩
    -- Keep the active sets and use this very step as the witness for its weight.
    obtain ⟨active, _, second⟩ := original.sets moved ends current root read
    refine ⟨active, ⟨middle, next, step, here, epoch_lt_of_boundary step.chainStep moved ends,
      _, root, ?_, read, rfl, rfl⟩, second⟩
    cases current <;> simp

end EthLib.Consensus
