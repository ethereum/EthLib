module

public import EthLib.Consensus.Proofs.Transition.FfgRoots

/-!
# Proofs: justification keeps the finalized checkpoint slack-finalized in Casper FFG

The epoch step finalizes by four rules on the bits of justification.

The rules: Phase 0 beacon chain specification, §Epoch processing, Justification and finalization.

Between two slots, bit `i` of a state stands for the epoch `i + 1` before the current one.

In the model, each rule is `k`-finalization with `k = 1` or `k = 2`, as in Gasper Definition 4.9.

- The rule on bits 0 and 1 finalizes the old current justified checkpoint with `k = 1`.
- The rule on bits 0 to 2 finalizes it with `k = 2`.
- The rule on bits 1 and 2 finalizes the old previous justified checkpoint with `k = 1`.
- The rule on bits 1 to 3 finalizes it with `k = 2`.

So the bits carry facts of the model from one step to the next.

- A set bit 0 means a slack link from the previous to the current justified checkpoint.
- A set bit 1 means that the checkpoint of its epoch is slack-justified.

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

/-- The two newest bits of justification carry facts of the model from one step to the next.

Bit `i` stands for the epoch `i + 1` before a given epoch.

Between two slots, the given epoch is the current epoch of the state.

Right after the epoch step, it is the epoch after the one of the step. -/
structure SlackBits (V U : Models.Ffg.Checkpoint β → Finset ValidatorIndex)
    (W : Models.Ffg.Checkpoint β → Set (ValidatorIndex → ℕ)) (genesis : β)
    -- Each root maps to a block of the model.
    (votes : Set (Vote ValidatorIndex β)) (block : Root → β) (epoch : ℕ)
    (state : BeaconState preset fork) : Prop where
  /-- Up to epoch 2, justification has changed nothing, and the two newest bits are clear. -/
  early : epoch ≤ 2 →
    state.justificationBits.bits[0] = false ∧ state.justificationBits.bits[1] = false
  /-- A set bit 0 gives a slack link from the previous to the current justified checkpoint.

  The current justified checkpoint is then that of the epoch before the given one.

  Its root is the root that the state records for the start of its epoch. -/
  current : state.justificationBits.bits[0] = true →
    state.currentJustifiedCheckpoint.epoch.toNat + 1 = epoch ∧
      getBlockRoot state state.currentJustifiedCheckpoint.epoch =
        .ok state.currentJustifiedCheckpoint.root ∧
      SlackLink V U W votes (state.previousJustifiedCheckpoint.toFfg block)
        (state.currentJustifiedCheckpoint.toFfg block)
  /-- A set bit 1 makes the checkpoint two epochs before the given one slack-justified.

  Its root is the root that the state records for the start of its epoch.

  Bits 2 and 3 need no fact: the rule on bits 1 to 3 finalizes a checkpoint already justified. -/
  previous : state.justificationBits.bits[1] = true → ∀ (older : Epoch) (root : Root),
    older.toNat + 2 = epoch → getBlockRoot state older = .ok root →
      SlackJustified V U W genesis votes ⟨block root, older.toNat⟩

/-- A state with the same slot, roots, bits and justified checkpoints as another has its bits. -/
theorem SlackBits.congr {block : Root → β} {epoch : ℕ} {fork post : Fork}
    {state : BeaconState preset fork} {other : BeaconState preset post}
    -- The state `other` has the slot of `state`.
    (slot : other.slot = state.slot)
    -- It has the block roots of `state`.
    (roots : other.blockRoots = state.blockRoots)
    -- It has the justification bits of `state`.
    (bitsEq : other.justificationBits = state.justificationBits)
    -- It has the previous justified checkpoint of `state`.
    (previous : other.previousJustifiedCheckpoint = state.previousJustifiedCheckpoint)
    -- It has the current justified checkpoint of `state`.
    (current : other.currentJustifiedCheckpoint = state.currentJustifiedCheckpoint)
    -- The two newest bits of `state` carry their facts for `epoch`.
    (holds : SlackBits V U W genesis votes block epoch state) :
    -- The two newest bits of `other` carry them too.
    SlackBits V U W genesis votes block epoch other := by
  have rootEq : ∀ epoch, getBlockRoot other epoch = getBlockRoot state epoch := fun epoch => by
    simp only [getBlockRoot, getBlockRootAtSlot_congr slot roots]
  refine ⟨fun early => ?_, fun set => ?_, fun set older root sum read => ?_⟩
  · rw [bitsEq]
    exact holds.early early
  · rw [bitsEq] at set
    rw [rootEq, previous, current]
    exact holds.current set
  · rw [bitsEq] at set
    rw [rootEq] at read
    exact holds.previous set older root sum read

/-- Two epochs before an epoch past the first two is two less as a number. -/
private theorem toNat_sub_two {epoch : Epoch} (late : GENESIS_EPOCH + 1 < epoch) :
    (epoch - 2).toNat = epoch.toNat - 2 := by
  have late' := UInt64.lt_iff_toNat_lt.mp late
  rw [toNat_genesisEpoch_add_one] at late'
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
  simp

/-- Justification keeps the facts of the bits and the finalized checkpoint slack-finalized. -/
theorem processJustificationAndFinalization_slackBits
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
    -- The sets and weights of the model must match the state for both recent epochs.
    (sets : ∀ current : Bool, TargetSetsMatch V U W block state
      (if current then getCurrentEpoch state else getPreviousEpoch state))
    -- For each epoch, the justified checkpoint that `current` selects satisfies the rule below.
    (chain : ∀ (current : Bool) (epoch : Epoch) (root : Root),
      -- The epoch is at or after the epoch of the checkpoint.
      (recentJustified state current).epoch ≤ epoch →
      -- The epoch is at most two before the current epoch.
      (getCurrentEpoch state).toNat ≤ epoch.toNat + 2 →
      -- The state records the root `root` for that epoch.
      getBlockRoot state epoch = .ok root →
        -- The block of the checkpoint must be below that of `root`, or equal to it.
        block (recentJustified state current).root ≤ block root)
    -- The blocks of the roots that the state records for epochs at most two back must be in order.
    (ordered : ∀ (older newer : Epoch) (olderRoot newerRoot : Root), older ≤ newer →
      (getCurrentEpoch state).toNat ≤ older.toNat + 2 →
      getBlockRoot state older = .ok olderRoot → getBlockRoot state newer = .ok newerRoot →
        block olderRoot ≤ block newerRoot)
    -- Once justification runs, a root recorded for the previous epoch needs one two epochs back.
    (recorded : GENESIS_EPOCH + 1 < getCurrentEpoch state →
      (∃ root, getBlockRoot state (getPreviousEpoch state) = .ok root) →
      ∃ root, getBlockRoot state (getCurrentEpoch state - 2) = .ok root)
    -- The two justified checkpoints must be slack-justified.
    (holds : SlackJustifiedCheckpoints V U W genesis votes block state)
    -- The bits must carry their facts for the current epoch.
    (bits : SlackBits V U W genesis votes block (getCurrentEpoch state).toNat state)
    -- The finalized checkpoint must be slack-finalized.
    (finalized : SlackFinalized V U W genesis votes (state.finalizedCheckpoint.toFfg block))
    -- Justification and finalization succeed on `state` with the state `after`.
    (computed : processJustificationAndFinalization state = .ok after) :
    -- Then the bits carry their facts for the next epoch after the step.
    SlackBits V U W genesis votes block ((getCurrentEpoch state).toNat + 1) after ∧
      -- The finalized checkpoint after the step is slack-finalized.
      SlackFinalized V U W genesis votes (after.finalizedCheckpoint.toFfg block) := by
  rcases processJustificationAndFinalization_weighed (votes := votes) flagsVoted pendingVoted
    large block contains computed with ⟨early, rfl⟩ | ⟨late, total, previousBalance,
      currentBalance, -, weighed, link⟩
  · -- The first two epochs change nothing, and the bits stay clear.
    have small := UInt64.le_iff_toNat_le.mp early
    rw [toNat_genesisEpoch_add_one] at small
    obtain ⟨clear0, clear1⟩ := bits.early (by omega)
    refine ⟨⟨fun _ => ⟨clear0, clear1⟩, fun set => ?_, fun set => ?_⟩, finalized⟩
    · rw [clear0] at set
      cases set
    · rw [clear1] at set
      cases set
  have two := toNat_sub_two late
  have late' := UInt64.lt_iff_toNat_lt.mp late
  rw [toNat_genesisEpoch_add_one] at late'
  -- Within the step, after the shift, bit `i` stands for the epoch `i` before the current one.
  obtain ⟨threshold, previousWeight, currentWeight, thresholdOk, previousOk, currentOk, newCurrent,
    newPrevious, newOlder, -, finalizedCases⟩ := weighJustificationAndFinalization_bits weighed
  obtain ⟨previousJustified, -, -, -⟩ := weighJustificationAndFinalization_checkpoints weighed
  have rest := weighJustificationAndFinalization_frame weighed
  -- The step keeps the slot and the buffer of roots.
  have rootsEq : ∀ epoch, getBlockRoot after epoch = getBlockRoot state epoch := by
    obtain ⟨-, roots, -⟩ := processJustificationAndFinalization_keeps computed
    have slot : after.slot = state.slot := by rw [← rest]
    intro epoch
    simp only [getBlockRoot, getBlockRootAtSlot_congr slot roots]
  have previousNat := getPreviousEpoch_toNat state
  -- Once justification runs, each justified epoch is below the epoch of a link from it.
  have currentBelow := UInt64.lt_iff_toNat_lt.mp (separated.source_lt settled late true)
  have below := UInt64.lt_iff_toNat_lt.mp (separated late)
  simp only [↓reduceIte] at currentBelow
  -- A passing test of the current epoch gives a slack link from the old current justified one.
  have currentLink : ∀ root, threshold ≤ currentWeight →
      getBlockRoot state (getCurrentEpoch state) = .ok root →
        SlackLink V U W votes (state.currentJustifiedCheckpoint.toFfg block)
          ⟨block root, (getCurrentEpoch state).toNat⟩ := by
    intro root passed rootOk
    have bound := link true threshold currentWeight root thresholdOk currentOk passed rootOk
    simp only [↓reduceIte] at bound
    exact bound.slackLink (sets true) rootOk (by simp only [Checkpoint.toFfg]; omega)
      (chain true (getCurrentEpoch state) root
        (UInt64.le_iff_toNat_le.mpr (by simp only [recentJustified, ↓reduceIte]; omega))
        (by omega) rootOk)
  -- A passing test of the previous epoch gives a slack link from the old previous justified one.
  have previousLink : ∀ root, threshold ≤ previousWeight →
      getBlockRoot state (getPreviousEpoch state) = .ok root →
        SlackLink V U W votes (state.previousJustifiedCheckpoint.toFfg block)
          ⟨block root, (getPreviousEpoch state).toNat⟩ := by
    intro root passed rootOk
    have bound := link false threshold previousWeight root thresholdOk previousOk passed rootOk
    simp only [Bool.false_eq_true, ↓reduceIte] at bound
    exact bound.slackLink (sets false) rootOk (by simp only [Checkpoint.toFfg]; omega)
      (chain false (getPreviousEpoch state) root (UInt64.le_iff_toNat_le.mpr
        (by simp only [recentJustified, Bool.false_eq_true, ↓reduceIte]; omega))
        (by omega) rootOk)
  -- A set new bit 1 gives a slack link from the old previous justified checkpoint.
  have newPreviousLink : after.justificationBits.bits[1] = true → ∃ root,
      getBlockRoot state (getPreviousEpoch state) = .ok root ∧
        SlackLink V U W votes (state.previousJustifiedCheckpoint.toFfg block)
          ⟨block root, (getPreviousEpoch state).toNat⟩ := by
    intro set
    rcases newPrevious set with ⟨passed, root, rootOk⟩ | old
    · exact ⟨root, rootOk, previousLink root passed rootOk⟩
    obtain ⟨epoch, rootOk, slack⟩ := bits.current old
    have same : state.currentJustifiedCheckpoint.epoch = getPreviousEpoch state :=
      UInt64.toNat_inj.mp (by omega)
    refine ⟨_, by rw [← same]; exact rootOk, ?_⟩
    have target : state.currentJustifiedCheckpoint.toFfg block =
        ⟨block state.currentJustifiedCheckpoint.root, (getPreviousEpoch state).toNat⟩ := by
      simp only [Checkpoint.toFfg, same]
    rw [← target]
    exact slack
  refine ⟨⟨fun small => absurd small (by omega), fun set => ?_,
    fun set older root epoch rootOk => ?_⟩, ?_⟩
  · -- The new bit 0 comes from the link of the current epoch.
    obtain ⟨passed, root, rootOk, checkpoint⟩ := newCurrent set
    rw [checkpoint, previousJustified]
    exact ⟨rfl, by rw [rootsEq]; exact rootOk, currentLink root passed rootOk⟩
  · -- The new bit 1 justifies the checkpoint of the previous epoch.
    have same : older = getPreviousEpoch state := UInt64.toNat_inj.mp (by omega)
    rw [same, rootsEq] at rootOk
    obtain ⟨found, foundOk, slack⟩ := newPreviousLink set
    rw [rootOk, Except.ok.injEq] at foundOk
    subst foundOk
    rw [same]
    exact .link holds.1 slack
  have previousLe := UInt64.le_iff_toNat_le.mp (getPreviousEpoch_le state)
  -- Each rule finalizes an old justified checkpoint one, two or three epochs back.
  --
  -- The links come from the votes that justify the newer epochs.
  rcases finalizedCases with same | ⟨same, set0, rule⟩ | ⟨same, set1, rule⟩
  · rw [same]
    exact finalized
  · -- The old current justified checkpoint, with a link to the current epoch.
    rw [same]
    obtain ⟨passed, rootE, rootEOk, -⟩ := newCurrent set0
    have linkE := currentLink rootE passed rootEOk
    rcases rule with sum | ⟨set1, sum⟩
    -- The rule on bits 0 and 1 finalizes it with `k = 1`.
    · exact FinalizedBy.of_one holds.2 linkE.2.1 (by simp only [Checkpoint.toFfg]; omega) linkE
    -- The rule on bits 0 to 2 finalizes it with `k = 2`, and reads the previous epoch as justified.
    --
    -- If the step justifies the current epoch too, no field holds the previous epoch's checkpoint.
    --
    -- So the step needs the sets and weights of the model to match for both recent epochs.
    obtain ⟨rootP, rootPOk, linkP⟩ := newPreviousLink set1
    exact FinalizedBy.of_two holds.2 (.link holds.1 linkP)
      (chain true (getPreviousEpoch state) rootP settled (by omega) rootPOk)
      (ordered _ _ rootP rootE (getPreviousEpoch_le state) (by omega) rootPOk rootEOk)
      (by simp only [Checkpoint.toFfg]; omega) (by simp only [Checkpoint.toFfg]; omega) linkE
  · -- The old previous justified checkpoint, with a link to the previous epoch.
    rw [same]
    obtain ⟨rootP, rootPOk, linkP⟩ := newPreviousLink set1
    rcases rule with sum | ⟨set2, sum⟩
    -- The rule on bits 1 and 2 finalizes it with `k = 1`.
    · exact FinalizedBy.of_one holds.1 linkP.2.1 (by simp only [Checkpoint.toFfg]; omega) linkP
    -- The rule on bits 1 to 3 finalizes it with `k = 2`, and reads the epoch two back as justified.
    --
    -- The checkpoint two epochs back is justified by the old bit 1.
    --
    -- Its root, that of the epoch two back, names the middle checkpoint of the rule.
    obtain ⟨rootO, rootOOk⟩ := recorded late ⟨rootP, rootPOk⟩
    have justifiedO := bits.previous (newOlder ▸ set2) _ rootO (by omega) rootOOk
    exact FinalizedBy.of_two holds.1 justifiedO
      (chain false _ rootO (UInt64.le_iff_toNat_le.mpr (by
        simp only [recentJustified, Bool.false_eq_true, ↓reduceIte]; omega)) (by omega) rootOOk)
      (ordered _ _ rootO rootP (UInt64.le_iff_toNat_le.mpr (by omega)) (by omega) rootOOk rootPOk)
      (by simp only [Checkpoint.toFfg]; omega) (by simp only [Checkpoint.toFfg]; omega) linkP


/-- One slot keeps the facts of the bits and the finalized checkpoint slack-finalized. -/
theorem advanceSlot_slackBits
    -- The buffer of roots must cover three epochs, as both presets do.
    (window : 3 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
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
    -- If the slot ends an epoch, the sets and weights of the model must match the state.
    (sets : (state.slot + 1) % preset.SLOTS_PER_EPOCH = 0 → ∀ current : Bool,
      -- They must match for both recent epochs.
      TargetSetsMatch V U W block state
        (if current then getCurrentEpoch state else getPreviousEpoch state))
    -- Each justified checkpoint must be below the roots that the state records from its epoch on.
    (roots : RootsAbove block state)
    -- The map from roots to blocks must keep in order the roots recorded at consecutive slots.
    (links : ∀ link ∈ rootLinks state, block link.1 ≤ block link.2)
    -- The two justified checkpoints must be slack-justified.
    (holds : SlackJustifiedCheckpoints V U W genesis votes block state)
    -- The bits must carry their facts for the current epoch.
    (bits : SlackBits V U W genesis votes block (getCurrentEpoch state).toNat state)
    -- The finalized checkpoint must be slack-finalized.
    (finalized : SlackFinalized V U W genesis votes (state.finalizedCheckpoint.toFfg block))
    -- The slot step succeeds on `state` with the state `after`.
    (computed : advanceSlot config checks state = .ok after) :
    -- Then the bits carry their facts for the current epoch after the slot.
    SlackBits V U W genesis votes block (getCurrentEpoch after).toNat after ∧
      -- The finalized checkpoint after the slot is slack-finalized.
      SlackFinalized V U W genesis votes (after.finalizedCheckpoint.toFfg block) := by
  obtain ⟨run, afterEq⟩ := advanceSlot_steps computed
  have sum := run.next_toNat
  have cachedFrame := frame_processSlot run.cachedOk
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  obtain ⟨cached', cachedOk', -, afterRoots, -, -, -, afterSlot⟩ :=
    advanceSlot_cachedRoots computed
  rw [run.cachedOk, Except.ok.injEq] at cachedOk'
  subst cachedOk'
  have validators : run.cached.validators = state.validators := by rw [cachedEq]
  have currentEq : getCurrentEpoch run.cached = getCurrentEpoch state := by
    simp only [getCurrentEpoch, cachedFrame.slot]
  have previousEq : getPreviousEpoch run.cached = getPreviousEpoch state := by
    unfold getPreviousEpoch
    rw [currentEq]
  have startLe : (getCurrentEpoch state).toNat * preset.SLOTS_PER_EPOCH.toNat ≤
      state.slot.toNat := by
    rw [getCurrentEpoch_toNat]
    exact Nat.div_mul_le_self _ _
  -- Three epochs of roots stay, so the root two back names the middle checkpoint of bits 1 to 3.
  have cachedRoots : ∀ epoch : Epoch, 0 < preset.SLOTS_PER_EPOCH.toNat →
      (getCurrentEpoch state).toNat ≤ epoch.toNat + 2 →
        getBlockRoot run.cached epoch = getBlockRoot state epoch := fun epoch positive near =>
    getBlockRoot_processSlot run.cachedOk
      (slot_lt_epoch_add_historical_of_le positive 2 window near)
  -- The state after the slot reads the roots of the cached state, before its slot.
  have afterIff : ∀ (epoch : Epoch) (root : Root), 0 < preset.SLOTS_PER_EPOCH.toNat →
      epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < state.slot.toNat →
      (getCurrentEpoch state).toNat ≤ epoch.toNat + 2 →
        (getBlockRoot after epoch = .ok root ↔ getBlockRoot run.cached epoch = .ok root) := by
    intro epoch root positive before near
    refine getBlockRoot_succ_iff afterRoots (by rw [afterSlot, cachedFrame.slot]) ?_ ?_
    · rw [cachedFrame.slot]
      exact before
    · rw [cachedFrame.slot]
      exact slot_lt_epoch_add_historical_of_le positive 2 window near
  -- When the slot ends an epoch, justification runs at the state after the caching of the slot.
  --
  -- That caching keeps the roots of the three latest epochs, the flags and the checkpoints.
  --
  -- It also keeps the stakes.
  obtain ⟨boundary, epochedOk⟩ | ⟨inside, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · have positive := slotsPerEpoch_pos_of_mod sum boundary
    -- The step itself needs a buffer of only two epochs.
    have window' : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
      omega
    have last : (state.slot + 1) % preset.SLOTS_PER_EPOCH = 0 := by
      have nextEq : run.next = state.slot + 1 := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, UInt64.toNat_one, ← sum,
          Nat.mod_eq_of_lt run.next.toNat_lt]
      rw [← nextEq]
      exact boundary
    have epochs := nextSlot_epoch_of_boundary sum boundary
    have afterEpoch : (getCurrentEpoch after).toNat = (getCurrentEpoch state).toNat + 1 := by
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, afterEq]
      exact epochs
    -- The slot is the last one of its epoch.
    have lastSlot : state.slot.toNat + 1 =
        ((getCurrentEpoch state).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat := by
      have split := Nat.div_add_mod run.next.toNat preset.SLOTS_PER_EPOCH.toNat
      have zero : run.next.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 := by
        have mod := congrArg UInt64.toNat boundary
        rwa [UInt64.toNat_mod] at mod
      rw [zero, epochs, ← getCurrentEpoch_toNat, Nat.mul_comm] at split
      omega
    rw [Nat.add_mul, Nat.one_mul] at lastSlot
    have active : ∀ epoch, getActiveValidatorIndices run.cached epoch =
        getActiveValidatorIndices state epoch := by
      intro epoch
      unfold getActiveValidatorIndices
      rw [validators]
    have balances : ∀ index, balanceAt run.cached index = balanceAt state index := by
      intro index
      unfold balanceAt
      rw [validators]
    have recentEq :
        ∀ current, recentJustified run.cached current = recentJustified state current := by
      intro current
      simp only [recentJustified, cachedFrame.currentJustified, cachedFrame.previousJustified]
    obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame epochedOk
    have justifiedSlot : justified.slot = run.cached.slot := by
      rcases processJustificationAndFinalization_ok justifiedOk with same | ⟨_, _, _, weighed⟩
      · rw [same]
      · have rest := weighJustificationAndFinalization_frame weighed
        rw [← rest]
    obtain ⟨-, justifiedRoots, -⟩ := processJustificationAndFinalization_keeps justifiedOk
    have justifiedReads :
        ∀ epoch, getBlockRoot justified epoch = getBlockRoot run.cached epoch := by
      intro epoch
      simp only [getBlockRoot, getBlockRootAtSlot_congr justifiedSlot justifiedRoots]
    have step := processJustificationAndFinalization_slackBits
      (flagsVoted.of_processSlot positive window' run.cachedOk)
      (pendingVoted.of_processSlot run.cachedOk) (by
        simp only [balances, active, currentEq]
        exact large last) block contains (by
        unfold JustifiedSettled
        rw [cachedFrame.currentJustified, previousEq]
        exact settled) (separated.of_frame cachedFrame) (fun current root read => ?_)
      (fun current epoch root le near read => ?_)
      (fun older newer olderRoot newerRoot le near olderRead newerRead => ?_)
      (fun late previous => ?_) (by
        unfold SlackJustifiedCheckpoints
        rw [cachedFrame.previousJustified, cachedFrame.currentJustified]
        exact holds) ?_ (by rw [cachedFrame.finalized]; exact finalized) justifiedOk
    · -- The epoch step carries over to the state after the slot.
      obtain ⟨newBits, newFinalized⟩ := step
      rw [currentEq] at newBits
      have bitsEq : after.justificationBits = justified.justificationBits := by
        rw [afterEq]
        exact frame.justificationBits
      have currentJustifiedEq : after.currentJustifiedCheckpoint =
          justified.currentJustifiedCheckpoint := by
        rw [afterEq]
        exact frame.currentJustified
      have previousJustifiedEq : after.previousJustifiedCheckpoint =
          justified.previousJustifiedCheckpoint := by
        rw [afterEq]
        exact frame.previousJustified
      have finalizedEq : after.finalizedCheckpoint = justified.finalizedCheckpoint := by
        rw [afterEq]
        exact frame.finalized
      rw [afterEpoch, finalizedEq]
      refine ⟨⟨fun small => ?_, fun set => ?_, fun set older root epoch read => ?_⟩,
        newFinalized⟩
      · rw [bitsEq]
        exact newBits.early small
      · rw [bitsEq] at set
        rw [currentJustifiedEq, previousJustifiedEq]
        obtain ⟨epoch, read, slack⟩ := newBits.current set
        refine ⟨epoch, ?_, slack⟩
        rw [justifiedReads] at read
        rw [afterIff _ _ positive
          (by rw [← cachedFrame.slot]; exact getBlockRoot_start_lt read) (by omega)]
        exact read
      · rw [bitsEq] at set
        have scaled : (older.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat =
            (getCurrentEpoch state).toNat * preset.SLOTS_PER_EPOCH.toNat := by
          rw [show older.toNat + 1 = (getCurrentEpoch state).toNat by omega]
        rw [Nat.add_mul, Nat.one_mul] at scaled
        rw [afterIff _ _ positive (by omega) (by omega), ← justifiedReads] at read
        exact newBits.previous set older root epoch read
    · -- The sets of the model match the cached state.
      have previousNat := getPreviousEpoch_toNat state
      have near : (getCurrentEpoch state).toNat ≤
          (if current then getCurrentEpoch state else getPreviousEpoch state).toNat + 2 := by
        cases current
        · simp only [Bool.false_eq_true, ↓reduceIte]
          omega
        · simp only [↓reduceIte]
          omega
      rw [currentEq, previousEq] at read ⊢
      rw [cachedRoots _ positive near] at read
      simp only [active, balances]
      exact sets last current root read
    · -- Each justified checkpoint is below the roots that the cached state records.
      rw [currentEq] at near
      rw [cachedRoots _ positive near] at read
      rw [recentEq] at le ⊢
      exact roots.le_of_epoch_le current le read
    · -- The cached state records roots in order.
      rw [currentEq] at near
      have newerNear : (getCurrentEpoch state).toNat ≤ newer.toNat + 2 := by
        have := UInt64.le_iff_toNat_le.mp le
        omega
      rw [cachedRoots _ positive near] at olderRead
      rw [cachedRoots _ positive newerNear] at newerRead
      exact le_of_rootLinks_getBlockRoot links le olderRead newerRead
    · -- A read of the previous epoch shows that the epoch two back fits in the buffer too.
      obtain ⟨rootP, readP⟩ := previous
      rw [currentEq] at late ⊢
      rw [previousEq] at readP
      have two := toNat_sub_two late
      have late' := UInt64.lt_iff_toNat_lt.mp late
      rw [toNat_genesisEpoch_add_one] at late'
      have previousNat := getPreviousEpoch_toNat state
      have beforeP := getBlockRoot_start_lt readP
      obtain ⟨startP, startPOk, readP⟩ := getBlockRoot_ok_iff.mp readP
      have startPEq := (mulChecked_ok_iff.mp startPOk).2
      obtain ⟨-, fitsP, -, -⟩ := getBlockRootAtSlot_ok_iff.mp readP
      rw [cachedFrame.slot, previousNat] at beforeP
      rw [previousNat] at startPEq
      -- The epoch two back starts one epoch before the previous one, and two before the current.
      have oneBack : ((getCurrentEpoch state).toNat - 1) * preset.SLOTS_PER_EPOCH.toNat =
          ((getCurrentEpoch state).toNat - 2) * preset.SLOTS_PER_EPOCH.toNat +
            preset.SLOTS_PER_EPOCH.toNat := by
        rw [← Nat.succ_mul]
        congr 1
        omega
      have twoBack : (getCurrentEpoch state).toNat * preset.SLOTS_PER_EPOCH.toNat =
          ((getCurrentEpoch state).toNat - 2) * preset.SLOTS_PER_EPOCH.toNat +
            2 * preset.SLOTS_PER_EPOCH.toNat := by
        rw [← Nat.add_mul]
        congr 1
        omega
      rw [← two] at oneBack twoBack
      exact getBlockRoot_exists (by rw [cachedFrame.slot]; omega) (by omega)
        (by rw [cachedFrame.slot]; omega)
    · -- The bits carry their facts at the cached state.
      rw [currentEq]
      refine ⟨fun small => ?_, fun set => ?_, fun set older root epoch read => ?_⟩
      · rw [cachedFrame.justificationBits]
        exact bits.early small
      · rw [cachedFrame.justificationBits] at set
        rw [cachedFrame.currentJustified, cachedFrame.previousJustified]
        obtain ⟨epoch, read, slack⟩ := bits.current set
        refine ⟨epoch, ?_, slack⟩
        rw [cachedRoots _ positive (by omega)]
        exact read
      · rw [cachedFrame.justificationBits] at set
        rw [cachedRoots _ positive (by omega)] at read
        exact bits.previous set older root epoch read
  · rw [AdvanceSlotRun.result, same] at afterEq
    have afterEpoch : (getCurrentEpoch after).toNat = (getCurrentEpoch state).toNat := by
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, afterEq]
      exact nextSlot_epoch_of_inside sum inside
    have positive : 1 ≤ (getCurrentEpoch state).toNat → 0 < preset.SLOTS_PER_EPOCH.toNat := by
      intro one
      refine Nat.pos_of_ne_zero fun zero => ?_
      rw [getCurrentEpoch_toNat, zero, Nat.div_zero] at one
      omega
    have bitsEq : after.justificationBits = state.justificationBits := by
      rw [afterEq]
      exact cachedFrame.justificationBits
    have currentJustifiedEq : after.currentJustifiedCheckpoint =
        state.currentJustifiedCheckpoint := by
      rw [afterEq]
      exact cachedFrame.currentJustified
    have previousJustifiedEq : after.previousJustifiedCheckpoint =
        state.previousJustifiedCheckpoint := by
      rw [afterEq]
      exact cachedFrame.previousJustified
    have finalizedEq : after.finalizedCheckpoint = state.finalizedCheckpoint := by
      rw [afterEq]
      exact cachedFrame.finalized
    rw [afterEpoch, finalizedEq]
    refine ⟨⟨fun small => ?_, fun set => ?_, fun set older root epoch read => ?_⟩, finalized⟩
    · rw [bitsEq]
      exact bits.early small
    · -- The current justified checkpoint keeps its root.
      rw [bitsEq] at set
      rw [currentJustifiedEq, previousJustifiedEq]
      obtain ⟨epoch, read, slack⟩ := bits.current set
      refine ⟨epoch, ?_, slack⟩
      have positive' := positive (by omega)
      rw [afterIff _ _ positive' (getBlockRoot_start_lt read) (by omega),
        cachedRoots _ positive' (by omega)]
      exact read
    · -- The root of the epoch two back stays.
      rw [bitsEq] at set
      have positive' := positive (by omega)
      have scaled : (older.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat ≤ state.slot.toNat := by
        rw [epoch]
        exact startLe
      rw [Nat.add_mul] at scaled
      rw [afterIff _ _ positive' (by omega) (by omega),
        cachedRoots _ positive' (by omega)] at read
      exact bits.previous set older root epoch read

end EthLib.Consensus
