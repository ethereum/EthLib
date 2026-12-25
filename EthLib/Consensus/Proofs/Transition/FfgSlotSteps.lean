module

public import EthLib.Consensus.Proofs.Transition.FfgTwoEpochs
public import EthLib.Consensus.Proofs.Transition.ForkBoundary
public import EthLib.Consensus.Proofs.Transition.Invariants
import EthLib.Consensus.Proofs.Preset
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.TargetUpgrades

/-!
# Proofs: the slot steps of a run that end two epochs of honest target votes finalize the first

Two slot steps that each end an epoch finalize.

In each of those epochs, honest validators hold two thirds of the stake.

They finalize the checkpoint of the first epoch, as two epoch steps do.

This holds from Altair, where the target votes are flags, also when a fork starts in between.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Models

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The last slot caches roots, runs justification, and keeps its checkpoints and bits. -/
theorem advanceSlotAcross_justification_steps {forked after : ForkedBeaconState preset}
    -- The slot step succeeds.
    (advanced : advanceSlotAcross config checks forked = .ok after)
    -- It starts at the last slot of the epoch.
    (lastSlot : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0) :
    -- The step caches the roots and runs justification on that state.
    ∃ cached justified : BeaconState preset forked.fork,
      processSlot forked.state = .ok cached ∧
      processJustificationAndFinalization config cached = .ok justified ∧
      -- The buffer holds at least one epoch of roots.
      preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat ∧
      -- The remaining operations keep both justified checkpoints, the bits and the finality result.
      after.state.previousJustifiedCheckpoint = justified.previousJustifiedCheckpoint ∧
      after.state.currentJustifiedCheckpoint = justified.currentJustifiedCheckpoint ∧
      after.state.justificationBits = justified.justificationBits ∧
      after.state.finalizedCheckpoint = justified.finalizedCheckpoint := by
  obtain ⟨fork, state⟩ := forked
  -- That step caches the roots of the slot, runs the epoch transition, then the upgrades now due.
  obtain ⟨advancedState, advancedOk, upgraded⟩ := bind_ok_iff.mp advanced
  obtain ⟨run, rfl⟩ := advanceSlot_steps advancedOk
  have boundary : run.next % preset.SLOTS_PER_EPOCH = 0 := by
    apply UInt64.toNat_inj.mp
    simpa [UInt64.toNat_mod, run.next_toNat] using lastSlot
  have epochedOk := run.epochedOk
  rw [processEpochIfLastSlot_of_boundary boundary] at epochedOk
  obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame epochedOk
  obtain ⟨previous, current⟩ := processUpgrades_justified upgraded
  exact ⟨_, justified, run.cachedOk, justifiedOk, processEpoch_slotsPerEpoch_le epochedOk,
    previous.trans frame.previousJustified, current.trans frame.currentJustified,
    (processUpgrades_justificationBits upgraded).trans frame.justificationBits,
    (processUpgrades_finalized upgraded).trans frame.finalized⟩

/-- The slot step of the last slot of an epoch runs justification inside it. -/
theorem advanceSlotAcross_justification {forked after : ForkedBeaconState preset}
    -- The slot step takes `forked` to `after`.
    (advanced : advanceSlotAcross config checks forked = .ok after)
    -- The slot of `forked` is the last slot of an epoch.
    (lastSlot : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0) :
    -- There are two states inside the step, at the fork of the state before it.
    ∃ cached justified : BeaconState preset forked.fork,
      -- Justification runs on the state with the roots of the slot cached, and gives `justified`.
      processJustificationAndFinalization config cached = .ok justified ∧
      -- That state has the current epoch of the state before the step.
      getCurrentEpoch cached = getCurrentEpoch forked.state ∧
      -- It has the same active validators at each epoch.
      getActiveValidatorIndices cached = getActiveValidatorIndices forked.state ∧
      -- It has the same effective balances.
      balanceAt cached = balanceAt forked.state ∧
      -- From Altair, it has the same target votes at each epoch.
      (.altair ≤ forked.fork → targetIndices config cached = targetIndices config forked.state) ∧
      -- It reads the root of the epoch that the state before the step reads.
      getBlockRoot cached (getCurrentEpoch forked.state) =
        getBlockRoot forked.state (getCurrentEpoch forked.state) ∧
      -- It also has its current justified checkpoint, its bits and its finalized checkpoint.
      cached.currentJustifiedCheckpoint = forked.state.currentJustifiedCheckpoint ∧
      cached.justificationBits = forked.state.justificationBits ∧
      cached.finalizedCheckpoint = forked.state.finalizedCheckpoint ∧
      -- The state after the step keeps the checkpoints and the bits that justification left.
      after.state.currentJustifiedCheckpoint = justified.currentJustifiedCheckpoint ∧
      after.state.justificationBits = justified.justificationBits ∧
      after.state.finalizedCheckpoint = justified.finalizedCheckpoint := by
  obtain ⟨fork, state⟩ := forked
  obtain ⟨cached, justified, cachedOk, justifiedOk, window, -, current, bits, finalized⟩ :=
    advanceSlotAcross_justification_steps advanced lastSlot
  obtain ⟨writes, rfl⟩ := processSlot_ok cachedOk
  -- The last slot of the epoch stays in the buffer, so caching keeps the root of the epoch.
  have kept := getBlockRoot_processSlot (epoch := getCurrentEpoch state) cachedOk
    (slot_lt_epoch_add_historical_of_le preset.slotsPerEpoch_toNat_pos 0 (by omega)
      (Nat.le_add_right _ _))
  -- From Altair the target votes are flags, which caching the roots keeps.
  have targets (altair : .altair ≤ fork) :
      targetIndices config (writes.apply state) = targetIndices config state := by
    funext epoch
    unfold targetIndices
    simp only [altair, ↓reduceDIte]
    rfl
  -- Caching the roots changes neither the registry, nor the flags, nor the slot.
  --
  -- So the stake and the target votes that justification reads are those of the state of the run.
  exact ⟨_, justified, justifiedOk, rfl, rfl, rfl, targets, kept, rfl, rfl, rfl,
    current, bits, finalized⟩

/-- From Altair, honest votes justify an epoch at the slot step of a run at its last slot. -/
theorem advanceSlotAcross_justifiesCurrent {forked after : ForkedBeaconState preset}
    -- The state before the step is at Altair or later.
    (altair : .altair ≤ forked.fork)
    -- The slot step takes `forked` to `after`.
    (advanced : advanceSlotAcross config checks forked = .ok after)
    -- The slot of `forked` is the last slot of an epoch.
    (lastSlot : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- The epoch must be past the first two, so that justification runs.
    (late : GENESIS_EPOCH + 1 < getCurrentEpoch forked.state)
    {honest : Finset ValidatorIndex}
    -- The target indices of the epoch, once computed, must include all of the honest set.
    (counted : ∀ indices,
      targetIndices config forked.state (getCurrentEpoch forked.state) = .ok indices →
        honest ⊆ indices.toFinset)
    -- The honest set holds at least two thirds of the active stake of the epoch before the step.
    (quorum : 2 * stake (fun index => balanceAt forked.state index.toNat)
        (getActiveValidatorIndices forked.state (getCurrentEpoch forked.state)).toFinset ≤
      3 * stake (fun index => balanceAt forked.state index.toNat) honest) :
    -- After the upgrades now due, the newest bit is set and the epoch is the current justified one.
    after.state.justificationBits.bits[0] = true ∧
      after.state.currentJustifiedCheckpoint.epoch = getCurrentEpoch forked.state ∧
      -- The root of the new checkpoint is the root that the state before the step reads.
      getBlockRoot forked.state (getCurrentEpoch forked.state) =
        .ok after.state.currentJustifiedCheckpoint.root := by
  obtain ⟨cached, justified, justifiedOk, epoch, active, balances, targets, cachedRoot, -, -, -,
    current, bits, -⟩ := advanceSlotAcross_justification advanced lastSlot
  -- Justification reads the epoch, the stake and the votes of the state before the step.
  have passed := processJustificationAndFinalization_justifiesCurrent justifiedOk
    (by rw [epoch]; exact late) (by rw [epoch, targets altair]; exact counted)
    (by rw [epoch, active, balances]; exact quorum)
  rw [current, bits, ← cachedRoot, ← epoch]
  exact passed

/-- From Altair, the slot steps of a run that end two epochs of honest votes finalize the first. -/
theorem advanceSlotAcross_finalizesTwoEpochs
    {first firstAfter second secondAfter : ForkedBeaconState preset}
    {firstHonest secondHonest : Finset ValidatorIndex}
    -- The state before the first step is at Altair or later.
    (firstAltair : .altair ≤ first.fork)
    -- So is the state before the second step, and a fork may start between the two steps.
    (secondAltair : .altair ≤ second.fork)
    -- The first slot step takes `first` to `firstAfter`.
    (firstAdvanced : advanceSlotAcross config checks first = .ok firstAfter)
    -- The slot of `first` is the last slot of the first epoch.
    (firstLast : (first.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- The first epoch must be past the first two, so that justification runs.
    (late : GENESIS_EPOCH + 1 < getCurrentEpoch first.state)
    -- The target indices of the first epoch, once computed, include all of `firstHonest`.
    (firstCounted : ∀ indices,
      targetIndices config first.state (getCurrentEpoch first.state) = .ok indices →
        firstHonest ⊆ indices.toFinset)
    -- The set `firstHonest` holds at least two thirds of the active stake of the first epoch.
    (firstQuorum : 2 * stake (fun index => balanceAt first.state index.toNat)
        (getActiveValidatorIndices first.state (getCurrentEpoch first.state)).toFinset ≤
      3 * stake (fun index => balanceAt first.state index.toNat) firstHonest)
    -- Between the two steps the current justified checkpoint stays.
    (justifiedKept :
      second.state.currentJustifiedCheckpoint = firstAfter.state.currentJustifiedCheckpoint)
    -- Between the two steps the bits of justification stay.
    (bitsKept : second.state.justificationBits = firstAfter.state.justificationBits)
    -- The current epoch of `second`, the second epoch, follows the first epoch.
    (next : (getCurrentEpoch second.state).toNat = (getCurrentEpoch first.state).toNat + 1)
    -- The second slot step takes `second` to `secondAfter`.
    (secondAdvanced : advanceSlotAcross config checks second = .ok secondAfter)
    -- The slot of `second` is the last slot of the second epoch.
    (secondLast : (second.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- The target indices of the second epoch, once computed, include all of `secondHonest`.
    (secondCounted : ∀ indices,
      targetIndices config second.state (getCurrentEpoch second.state) = .ok indices →
        secondHonest ⊆ indices.toFinset)
    -- The set `secondHonest` holds at least two thirds of the active stake of the second epoch.
    (secondQuorum : 2 * stake (fun index => balanceAt second.state index.toNat)
        (getActiveValidatorIndices second.state (getCurrentEpoch second.state)).toFinset ≤
      3 * stake (fun index => balanceAt second.state index.toNat) secondHonest) :
    -- The finalized checkpoint after the second step is the current justified one after the first.
    secondAfter.state.finalizedCheckpoint = firstAfter.state.currentJustifiedCheckpoint ∧
      -- The epoch of that finalized checkpoint is the first epoch.
      secondAfter.state.finalizedCheckpoint.epoch = getCurrentEpoch first.state ∧
      -- The current justified checkpoint after the second step is that of the second epoch.
      secondAfter.state.currentJustifiedCheckpoint.epoch = getCurrentEpoch second.state := by
  obtain ⟨firstCached, firstJustified, firstOk, firstEpoch, firstActive, firstBalances,
    firstTargets, -, -, -, -, firstCurrent, firstBits, -⟩ :=
    advanceSlotAcross_justification firstAdvanced firstLast
  obtain ⟨secondCached, secondJustified, secondOk, secondEpoch, secondActive, secondBalances,
    secondTargets, -, secondKeptCurrent, secondKeptBits, -, secondCurrent, -, secondFinalized⟩ :=
    advanceSlotAcross_justification secondAdvanced secondLast
  -- The state inside the second step keeps the checkpoint and the bits that the first step left.
  have finalized := processJustificationAndFinalization_finalizesTwoEpochs firstOk
    (by rw [firstEpoch]; exact late)
    (by rw [firstEpoch, firstTargets firstAltair]; exact firstCounted)
    (by rw [firstEpoch, firstActive, firstBalances]; exact firstQuorum)
    (by rw [secondKeptCurrent, justifiedKept, firstCurrent])
    (by rw [secondKeptBits, bitsKept, firstBits]) (by rw [firstEpoch, secondEpoch]; exact next)
    secondOk (by rw [secondEpoch, secondTargets secondAltair]; exact secondCounted)
    (by rw [secondEpoch, secondActive, secondBalances]; exact secondQuorum)
  rw [secondFinalized, secondCurrent, firstCurrent, ← firstEpoch, ← secondEpoch]
  exact finalized

end EthLib.Consensus
