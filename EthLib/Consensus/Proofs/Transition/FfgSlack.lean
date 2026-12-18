module

public import EthLib.Consensus.Proofs.Transition.FfgJustification

/-!
# Proofs: justification keeps the justified checkpoints slack-justified in Casper FFG

The bound that the epoch step gives for a link, up to churn, is a slack link of the model.

So the step keeps the two justified checkpoints of a state slack-justified in the model.

One slot keeps them slack-justified too, under hypotheses on the state before it.

Gasper §4.4, Definitions 4.5 and 4.6, justify a checkpoint by a supermajority link.

The slack is the stake of the set `E(V t, U t)` of Gasper §8.6, Definition 8.1.

The paper is [arXiv 2003.03052v3](https://arxiv.org/abs/2003.03052v3).
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models Models.Ffg

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork} {β : Type*} [Preorder β]
  {attested : Set (ValidatorIndex × AttestationData)}
  {V U : Models.Ffg.Checkpoint β → Finset ValidatorIndex}
  {W : Models.Ffg.Checkpoint β → Set (ValidatorIndex → ℕ)} {genesis : β}
  {votes : Set (Vote ValidatorIndex β)}

/-- The two justified checkpoints of the state are slack-justified in the model.

Each root maps to a block of the model. -/
def SlackJustifiedCheckpoints (V U : Models.Ffg.Checkpoint β → Finset ValidatorIndex)
    (W : Models.Ffg.Checkpoint β → Set (ValidatorIndex → ℕ)) (genesis : β)
    (votes : Set (Vote ValidatorIndex β)) (block : Root → β)
    (state : BeaconState preset fork) : Prop :=
  SlackJustified V U W genesis votes (state.previousJustifiedCheckpoint.toFfg block) ∧
    SlackJustified V U W genesis votes (state.currentJustifiedCheckpoint.toFfg block)

/-- The sets of the model match the state for the checkpoint of an epoch.

That checkpoint has the block of the root that the state records for the start of the epoch.

- Its validator set is the active set of the epoch.
- Its set of weights holds the effective balances of the state.
- Each of its validators in its second set is active in the current epoch.

For the current epoch the last part always holds.

As the second set, the active set of the next epoch meets it for both recent epochs. -/
def TargetSetsMatch (V U : Models.Ffg.Checkpoint β → Finset ValidatorIndex)
    (W : Models.Ffg.Checkpoint β → Set (ValidatorIndex → ℕ)) (block : Root → β)
    (state : BeaconState preset fork) (epoch : Epoch) : Prop :=
  -- Each checkpoint of the model has its own set of weights.
  --
  -- Here they hold the effective balances of each state whose step justifies it.
  --
  -- A target is read at the step of its epoch and again at the next step.
  --
  -- The balances can change between the two steps.
  --
  -- So the sets and weights of a checkpoint need to match only the step that first justifies it.
  --
  -- Along one chain that step is unique.
  --
  -- Two branches can justify one checkpoint from two different states.
  --
  -- The set of weights of that checkpoint then holds the balances of both states.
  --
  -- Its validator set must still be one set in both states, which no theorem shows yet.
  ∀ root, getBlockRoot state epoch = .ok root →
    -- Its validator set is the active set of the epoch.
    V { block := block root, epoch := epoch.toNat } =
        (getActiveValidatorIndices state epoch).toFinset ∧
      -- Its set of weights holds the effective balances of the state.
      (fun index => balanceAt state index.toNat) ∈
        W { block := block root, epoch := epoch.toNat } ∧
      -- Each of its validators in its second set is active in the current epoch.
      --
      -- For the current epoch that always holds.
      --
      -- As the second set, the active set of the next epoch meets it for both recent epochs.
      V { block := block root, epoch := epoch.toNat } ∩
          U { block := block root, epoch := epoch.toNat } ⊆
        (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset

/-- The bound of a link up to churn gives a slack link of the model.

The sets of the model must match the state for the checkpoint of the epoch.

The source must come before the target, in epoch and in the chain of the target. -/
theorem LinkWithChurn.slackLink {block : Root → β} {epoch : Epoch} {root : Root}
    {s : Models.Ffg.Checkpoint β}
    (link : LinkWithChurn state votes epoch s { block := block root, epoch := epoch.toNat })
    (sets : TargetSetsMatch V U W block state epoch) (rootOk : getBlockRoot state epoch = .ok root)
    (epochs : s.epoch < epoch.toNat) (chain : s.block ≤ block root) :
    SlackLink V U W votes s { block := block root, epoch := epoch.toNat } := by
  classical
  obtain ⟨set, weights, later⟩ := sets root rootOk
  set t : Models.Ffg.Checkpoint β := ⟨block root, epoch.toNat⟩
  refine ⟨epochs, chain, _, weights, ?_⟩
  -- The validators that left the active set lie outside the second set.
  have exited : V t \ (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ⊆
      V t \ U t := by
    intro index member
    simp only [Finset.mem_sdiff] at member ⊢
    exact ⟨member.1, fun inU => member.2 (later (Finset.mem_inter.mpr ⟨member.1, inU⟩))⟩
  have slack := stake_mono (w := fun index => balanceAt state index.toNat) exited
  unfold LinkWithChurn at link
  rw [← set] at link
  convert link.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 slack) _)

/-- Justification keeps the two justified checkpoints slack-justified in the model. -/
theorem processJustificationAndFinalization_slackJustifiedCheckpoints
    -- From Altair each target flag must come from a vote of `attested` for the link of its epoch.
    (flagsVoted : TargetFlagsVoted attested state)
    -- Before Altair each recent pending attestation must be a vote of `attested` for its link.
    (pendingVoted : PendingVoted attested state)
    -- For links with churn, the current active stake must be more than one and a half increments.
    (large : 3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
      2 * stake (fun index => balanceAt state index.toNat)
        (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset)
    -- The map `block` sends each root to a block of the model.
    (block : Root → β)
    -- As for a link up to churn, the votes of the model must hold those that `attested` casts.
    (contains : ffgVotes block attested ⊆ votes)
    -- The current justified epoch must be at most the previous epoch.
    (settled : JustifiedSettled state)
    -- Once justification runs, the previous justified epoch must be below the previous epoch.
    (separated : JustifiedSeparated state)
    -- Only if the step changes the current justified checkpoint must the sets and weights match.
    (sets : after.currentJustifiedCheckpoint ≠ state.currentJustifiedCheckpoint →
      -- They must match the state for the epoch of the new checkpoint, the previous or current one.
      TargetSetsMatch V U W block state after.currentJustifiedCheckpoint.epoch)
    -- Each recent link source lies in its epoch block's chain, with the zero-root block as genesis.
    (chain : ∀ (current : Bool) (root : Root),
      -- The state records `root` at the start of the current epoch if `current`, else the previous.
      getBlockRoot state (if current then getCurrentEpoch state else getPreviousEpoch state) =
          .ok root →
        -- The block of the justified checkpoint of that epoch is below that of `root`, or equal.
        block (if current then state.currentJustifiedCheckpoint
          else state.previousJustifiedCheckpoint).root ≤ block root)
    -- The two justified checkpoints must be slack-justified.
    (holds : SlackJustifiedCheckpoints V U W genesis votes block state)
    -- Justification and finalization succeed on `state` with the state `after`.
    (computed : processJustificationAndFinalization state = .ok after) :
    -- The two justified checkpoints after the step are slack-justified.
    SlackJustifiedCheckpoints V U W genesis votes block after := by
  -- This is the step of an induction over the epochs of a chain, from the genesis checkpoint.
  by_cases early : getCurrentEpoch state ≤ GENESIS_EPOCH + 1
  · exact processJustificationAndFinalization_early_eq early computed ▸ holds
  have one := toNat_genesisEpoch_add_one
  have late : 1 < (getCurrentEpoch state).toNat := by
    have := mt UInt64.le_iff_toNat_le.mpr early
    omega
  rcases processJustificationAndFinalization_ok computed with same | ⟨_, _, _, weighed⟩
  · exact same ▸ holds
  refine ⟨?_, ?_⟩
  · -- The old current justified checkpoint becomes the previous one.
    rw [(weighJustificationAndFinalization_checkpoints weighed).1]
    exact holds.2
  rcases processJustificationAndFinalization_linkWithChurn flagsVoted pendingVoted large block
    contains computed with same | ⟨current, epoch, rootOk, link⟩
  · rw [same]
    exact holds.2
  by_cases kept : after.currentJustifiedCheckpoint = state.currentJustifiedCheckpoint
  · rw [kept]
    exact holds.2
  have targetSets := sets kept
  rw [epoch] at rootOk targetSets
  have before := chain current _ rootOk
  -- In both cases the source epoch of the link is below its target epoch.
  --
  -- For the link of the previous epoch, that needs the previous justified epoch below it.
  have below := UInt64.lt_iff_toNat_lt.mp (separated.source_lt settled
    (UInt64.lt_iff_toNat_lt.mpr (by rw [one]; exact late)) current)
  -- The new checkpoint is the checkpoint of its epoch, with the root of its first slot.
  have target : after.currentJustifiedCheckpoint.toFfg block =
      ⟨block after.currentJustifiedCheckpoint.root,
        (if current then getCurrentEpoch state else getPreviousEpoch state).toNat⟩ := by
    simp only [Checkpoint.toFfg, epoch]
  rw [target] at link ⊢
  cases current
  · -- The previous epoch: its source is the previous justified checkpoint.
    simp only [Bool.false_eq_true, ↓reduceIte] at link before rootOk targetSets below ⊢
    exact .link holds.1 (link.slackLink targetSets rootOk below before)
  · -- The current epoch: its source is the current justified checkpoint.
    simp only [↓reduceIte] at link before rootOk targetSets below ⊢
    exact .link holds.2 (link.slackLink targetSets rootOk below before)

/-- An epoch has at least one slot when the slot after another one starts an epoch. -/
theorem slotsPerEpoch_pos_of_mod {slot next : Slot} (sum : next.toNat = slot.toNat + 1)
    (boundary : next % preset.SLOTS_PER_EPOCH = 0) : 0 < preset.SLOTS_PER_EPOCH.toNat := by
  apply Nat.pos_of_ne_zero
  intro zero
  have mod := congrArg UInt64.toNat boundary
  rw [UInt64.toNat_mod, zero, Nat.mod_zero] at mod
  simp only [UInt64.toNat_zero] at mod
  omega

/-- One slot that changes the current justified checkpoint makes it that of a recent epoch. -/
theorem advanceSlot_getBlockRoot_currentJustified_of_ne
    -- The buffer of block roots covers two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- One slot takes `state` to `after`.
    (computed : advanceSlot config checks state = .ok after)
    -- The slot changes the current justified checkpoint.
    (changed : after.currentJustifiedCheckpoint ≠ state.currentJustifiedCheckpoint) :
    -- The new checkpoint has the previous epoch of `state`.
    (after.currentJustifiedCheckpoint.epoch = getPreviousEpoch state ∨
        -- Or it has the current epoch of `state`.
        after.currentJustifiedCheckpoint.epoch = getCurrentEpoch state) ∧
      -- Its root is the block root that `state` records for its epoch.
      getBlockRoot state after.currentJustifiedCheckpoint.epoch =
        .ok after.currentJustifiedCheckpoint.root ∧
      -- The slot of `state` is the last of an epoch.
      (state.slot + 1) % preset.SLOTS_PER_EPOCH = 0 := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have cachedFrame := frame_processSlot run.cachedOk
  dsimp only at changed ⊢
  clear computed
  have currentEq : getCurrentEpoch run.cached = getCurrentEpoch state := by
    simp only [getCurrentEpoch, cachedFrame.slot]
  have previousEq : getPreviousEpoch run.cached = getPreviousEpoch state := by
    unfold getPreviousEpoch
    rw [currentEq]
  -- The slot ends an epoch, as only the epoch step changes the checkpoint.
  obtain ⟨boundary, epochedOk⟩ | ⟨_, unchanged⟩ := processEpochIfLastSlot_cases run.epochedOk
  · obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame epochedOk
    rw [frame.currentJustified] at changed ⊢
    rcases processJustificationAndFinalization_currentJustified justifiedOk with same |
      ⟨recent, rootOk⟩
    · rw [same, cachedFrame.currentJustified] at changed
      exact absurd rfl changed
    rw [currentEq, previousEq] at recent
    -- The caching keeps the root of the recent epoch.
    rw [getBlockRoot_processSlot run.cachedOk (slot_lt_epoch_add_historical
      (slotsPerEpoch_pos_of_mod run.next_toNat boundary) window recent.symm)] at rootOk
    have nextEq : run.next = state.slot + 1 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, UInt64.toNat_one, ← run.next_toNat, Nat.mod_eq_of_lt run.next.toNat_lt]
    rw [← nextEq]
    exact ⟨recent, rootOk, boundary⟩
  · rw [unchanged] at changed
    exact absurd cachedFrame.currentJustified changed

/-- One slot keeps the two justified checkpoints slack-justified in the model. -/
theorem advanceSlot_slackJustifiedCheckpoints
    -- The buffer of roots must cover two epochs, as both presets do.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- From Altair each target flag must come from a vote of `attested` for the link of its epoch.
    (flagsVoted : TargetFlagsVoted attested state)
    -- Before Altair each recent pending attestation must be a vote of `attested` for its link.
    (pendingVoted : PendingVoted attested state)
    -- The stake bound is asked of the state before the slot, and only if the slot ends an epoch.
    (large : (state.slot + 1) % preset.SLOTS_PER_EPOCH = 0 →
      -- The current active stake must then be more than one and a half increments.
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * stake (fun index => balanceAt state index.toNat)
          (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset)
    -- The map `block` sends each root to a block of the model.
    (block : Root → β)
    -- The votes of the model must hold those that `attested` casts.
    (contains : ffgVotes block attested ⊆ votes)
    -- The current justified epoch must be at most the previous epoch.
    (settled : JustifiedSettled state)
    -- The previous justified epoch must be below the previous epoch once justification runs.
    (separated : JustifiedSeparated state)
    -- If the slot changes the current justified checkpoint, the sets and weights must match.
    (sets : after.currentJustifiedCheckpoint ≠ state.currentJustifiedCheckpoint →
      -- They must match the state before the slot for the epoch of the new checkpoint.
      TargetSetsMatch V U W block state after.currentJustifiedCheckpoint.epoch)
    -- The chain hypothesis is asked of the state before the slot, only if the slot ends an epoch.
    (chain : (state.slot + 1) % preset.SLOTS_PER_EPOCH = 0 → ∀ (current : Bool) (root : Root),
      -- The state records `root` at the start of the current epoch if `current`, else the previous.
      getBlockRoot state (if current then getCurrentEpoch state else getPreviousEpoch state) =
          .ok root →
        -- The block of the justified checkpoint of that epoch is below that of `root`, or equal.
        block (if current then state.currentJustifiedCheckpoint
          else state.previousJustifiedCheckpoint).root ≤ block root)
    -- The two justified checkpoints must be slack-justified.
    (holds : SlackJustifiedCheckpoints V U W genesis votes block state)
    -- The slot step succeeds on `state` with the state `after`.
    (computed : advanceSlot config checks state = .ok after) :
    -- The two justified checkpoints after the slot are slack-justified.
    SlackJustifiedCheckpoints V U W genesis votes block after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have cachedFrame := frame_processSlot run.cachedOk
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have validators : run.cached.validators = state.validators := by rw [cachedEq]
  have currentEq : getCurrentEpoch run.cached = getCurrentEpoch state := by
    simp only [getCurrentEpoch, cachedFrame.slot]
  have previousEq : getPreviousEpoch run.cached = getPreviousEpoch state := by
    unfold getPreviousEpoch
    rw [currentEq]
  obtain ⟨boundary, epochedOk⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · have positive := slotsPerEpoch_pos_of_mod run.next_toNat boundary
    -- When the slot ends an epoch, justification runs at the state after the caching of the slot.
    --
    -- That caching keeps the roots of the recent epochs, the flags, the checkpoints and the stakes.
    --
    -- So the hypotheses of justification are asked of the state before the slot.
    --
    -- The caching writes the root of that slot only.
    --
    -- So the roots of both recent epochs stay when the buffer of roots covers two epochs.
    have roots : ∀ current : Bool,
        getBlockRoot run.cached
            (if current then getCurrentEpoch state else getPreviousEpoch state) =
          getBlockRoot state
            (if current then getCurrentEpoch state else getPreviousEpoch state) := by
      intro current
      refine getBlockRoot_processSlot run.cachedOk
        (slot_lt_epoch_add_historical positive window ?_)
      cases current
      · exact .inr rfl
      · exact .inl rfl
    have last : (state.slot + 1) % preset.SLOTS_PER_EPOCH = 0 := by
      have nextEq : run.next = state.slot + 1 := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, UInt64.toNat_one, ← run.next_toNat,
          Nat.mod_eq_of_lt run.next.toNat_lt]
      rw [← nextEq]
      exact boundary
    have active : ∀ epoch, getActiveValidatorIndices run.cached epoch =
        getActiveValidatorIndices state epoch := by
      intro epoch
      unfold getActiveValidatorIndices
      rw [validators]
    have balances : ∀ index, balanceAt run.cached index = balanceAt state index := by
      intro index
      unfold balanceAt
      rw [validators]
    have flagsCached : TargetFlagsVoted attested run.cached :=
      flagsVoted.of_processSlot positive window run.cachedOk
    have pendingCached : PendingVoted attested run.cached :=
      pendingVoted.of_processSlot run.cachedOk
    have largeCached : 3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * stake (fun index => balanceAt run.cached index.toNat)
          (getActiveValidatorIndices run.cached (getCurrentEpoch run.cached)).toFinset := by
      simp only [balances, active, currentEq]
      exact large last
    obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame epochedOk
    suffices key : SlackJustifiedCheckpoints V U W genesis votes block justified by
      unfold SlackJustifiedCheckpoints at key ⊢
      rw [frame.previousJustified, frame.currentJustified]
      exact key
    refine processJustificationAndFinalization_slackJustifiedCheckpoints flagsCached pendingCached
      largeCached block contains ?_ ?_ ?_ ?_ ?_ justifiedOk
    · unfold JustifiedSettled
      rw [cachedFrame.currentJustified, previousEq]
      exact settled
    -- One slot keeps the separation, given the two invariants on the justified checkpoints.
    --
    -- The blocks and the upgrades keep it too.
    · exact separated.of_frame cachedFrame
    · intro changed
      dsimp only at sets
      rw [frame.currentJustified] at sets
      rw [cachedFrame.currentJustified] at changed
      rcases processJustificationAndFinalization_currentJustified justifiedOk with same |
        ⟨recent, -⟩
      · exact absurd (same.trans cachedFrame.currentJustified) changed
      rw [currentEq, previousEq] at recent
      have targetSets := sets changed
      intro root rootOk
      rw [getBlockRoot_processSlot run.cachedOk
        (slot_lt_epoch_add_historical positive window recent.symm)] at rootOk
      simp only [active, balances, currentEq]
      exact targetSets root rootOk
    · intro current root rootOk
      rw [currentEq, previousEq, roots] at rootOk
      rw [cachedFrame.currentJustified, cachedFrame.previousJustified]
      exact chain last current root rootOk
    · unfold SlackJustifiedCheckpoints
      rw [cachedFrame.previousJustified, cachedFrame.currentJustified]
      exact holds
  · rw [AdvanceSlotRun.result, same]
    unfold SlackJustifiedCheckpoints
    rw [cachedFrame.previousJustified, cachedFrame.currentJustified]
    exact holds

end EthLib.Consensus
