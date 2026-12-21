module

public import EthLib.Consensus.Proofs.Transition.Block
public import EthLib.Consensus.Transition.EpochJustification

/-!
# Proofs: justification and finalization

The step finalizes only a checkpoint that was justified before it, or keeps the finalized one.

The old current justified checkpoint becomes the previous one.

The new current justified checkpoint is the old one, or that of the previous or the current epoch.

It is that of an epoch only when the test of that epoch passes.

Its root is then the block root that the state records for the first slot of that epoch.

The checkpoints of a state are in order when their epochs do not decrease.

That order is the finalized, then the previous justified, then the current justified checkpoint.

The step keeps them in order when the current justified epoch is at most the previous epoch.

The finalized epoch then never decreases.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork} {state after : BeaconState preset fork}
  {config : Config}

/-- The finalized, previous justified and current justified epochs are in increasing order. -/
def CheckpointsOrdered (state : BeaconState preset fork) : Prop :=
  state.finalizedCheckpoint.epoch ≤ state.previousJustifiedCheckpoint.epoch ∧
    state.previousJustifiedCheckpoint.epoch ≤ state.currentJustifiedCheckpoint.epoch

/-- The epochs whose pending attestations match a source are the current and the previous one. -/
theorem getMatchingSourceAttestations_epoch {before : fork < .altair} {epoch : Epoch}
    {attestations : Array (PendingAttestation preset)}
    (computed : getMatchingSourceAttestations state before epoch = .ok attestations) :
    epoch = getPreviousEpoch state ∨ epoch = getCurrentEpoch state := by
  simp only [getMatchingSourceAttestations, bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨_, recent, _⟩ := computed
  exact recent

/-- The source match fails exactly when the epoch is neither the previous nor the current one.

The error then names the epoch, the previous epoch and the current epoch. -/
theorem getMatchingSourceAttestations_eq_error_iff {before : fork < .altair} {epoch : Epoch}
    {error : TransitionError} :
    getMatchingSourceAttestations state before epoch = .error error ↔
      epoch ≠ getPreviousEpoch state ∧ epoch ≠ getCurrentEpoch state ∧
        error =
          .accessor (.epochNotRecent epoch (getPreviousEpoch state) (getCurrentEpoch state)) := by
  rw [getMatchingSourceAttestations, bind_eq_error_iff, ensure_eq_error_iff, not_or]
  constructor
  · -- The check fails with its own error; the return after a passed check cannot fail.
    rintro (⟨⟨previous, current⟩, failed⟩ | ⟨_, _, failed⟩)
    · exact ⟨previous, current, failed⟩
    · cases failed
  · rintro ⟨previous, current, failed⟩
    exact .inl ⟨⟨previous, current⟩, failed⟩

/-- Each attester of a pending attestation is in the registry.

It is a member of a committee, so an active validator. -/
theorem getPendingAttestingIndices_lt {attestation : PendingAttestation preset}
    {attesters : List ValidatorIndex}
    (ok : getPendingAttestingIndices config state attestation = .ok attesters) :
    ∀ index ∈ attesters, index.toNat < state.validators.data.size := by
  intro index member
  simp only [getPendingAttestingIndices, bind_ok_iff] at ok
  obtain ⟨committee, committeeOk, attestersOk⟩ := ok
  -- The attester sits in the committee, whose members are active, so in range.
  have active := mem_getActiveValidatorIndices_of_getBeaconCommittee committeeOk
    (mem_of_committeeAttesters attestersOk member)
  exact lt_size_of_mem_getActiveValidatorIndices active

/-- A justified checkpoint is that of its epoch.

Its root is the block root that the state records for the first slot of the epoch.

Otherwise the checkpoint stays. -/
theorem justifyCheckpoint_ok {justified : Bool} {epoch : Epoch} {checkpoint result : Checkpoint}
    (computed : justifyCheckpoint state justified epoch checkpoint = .ok result) :
    (justified = true ∧ result.epoch = epoch ∧ getBlockRoot state epoch = .ok result.root) ∨
      (justified = false ∧ result = checkpoint) := by
  cases justified
  · simp only [justifyCheckpoint, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
      Except.ok.injEq] at computed
    exact .inr ⟨rfl, computed.symm⟩
  · simp only [justifyCheckpoint, ↓reduceIte, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
      Except.ok.injEq] at computed
    obtain ⟨_, rootOk, rfl⟩ := computed
    exact .inl ⟨rfl, rfl, rootOk⟩

/-- Weighing the votes justifies a new checkpoint only for an epoch whose test passes. -/
theorem weighJustificationAndFinalization_currentJustified
    {total previousBalance currentBalance : Gwei}
    -- Weighing the votes with the total and the two target balances takes `state` to `after`.
    (computed : weighJustificationAndFinalization state total previousBalance currentBalance =
      .ok after) :
    -- When neither test passes, the current justified checkpoint stays.
    (after.currentJustifiedCheckpoint = state.currentJustifiedCheckpoint ∧
        ∀ (current : Bool) (threshold weight : Gwei), mulChecked total 2 = .ok threshold →
          mulChecked (if current then currentBalance else previousBalance) 3 = .ok weight →
          weight < threshold) ∨
      -- Otherwise some epoch has a test whose threshold is twice the total balance.
      ∃ (current : Bool) (threshold weight : Gwei), mulChecked total 2 = .ok threshold ∧
        -- The weight is three times the target balance of the current or the previous epoch.
        mulChecked (if current then currentBalance else previousBalance) 3 = .ok weight ∧
        -- The test of that epoch passes: the threshold is at most the weight.
        threshold ≤ weight ∧
        -- The new current justified checkpoint is that of that epoch.
        after.currentJustifiedCheckpoint.epoch =
          (if current then getCurrentEpoch state else getPreviousEpoch state) ∧
        -- Its root is the block root that the state records for the first slot of the epoch.
        getBlockRoot state after.currentJustifiedCheckpoint.epoch =
          .ok after.currentJustifiedCheckpoint.root := by
  simp only [weighJustificationAndFinalization, bind_ok_iff, liftAccessor_ok, liftArith,
    mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨previousWeight, previousOk, threshold, thresholdOk, first, firstOk, currentWeight,
    currentOk, second, secondOk, _, _, _, _, _, _, _, _, rfl⟩ := computed
  dsimp only
  rcases justifyCheckpoint_ok secondOk with ⟨passed, epoch, rootOk⟩ | ⟨failedCurrent, rfl⟩
  · rw [epoch]
    exact .inr ⟨true, threshold, currentWeight, thresholdOk, currentOk,
      of_decide_eq_true passed, rfl, rootOk⟩
  rcases justifyCheckpoint_ok firstOk with ⟨passed, epoch, rootOk⟩ | ⟨failedPrevious, rfl⟩
  · rw [epoch]
    exact .inr ⟨false, threshold, previousWeight, thresholdOk, previousOk,
      of_decide_eq_true passed, rfl, rootOk⟩
  refine .inl ⟨rfl, fun current threshold' weight thresholdOk' weightOk => ?_⟩
  rw [thresholdOk, Except.ok.injEq] at thresholdOk'
  subst thresholdOk'
  cases current
  · simp only [Bool.false_eq_true, ↓reduceIte] at weightOk
    rw [previousOk, Except.ok.injEq] at weightOk
    subst weightOk
    exact UInt64.not_le.mp (of_decide_eq_false failedPrevious)
  · simp only [↓reduceIte] at weightOk
    rw [currentOk, Except.ok.injEq] at weightOk
    subst weightOk
    exact UInt64.not_le.mp (of_decide_eq_false failedCurrent)

/-- The checkpoints that weighing the votes sets. -/
theorem weighJustificationAndFinalization_checkpoints {total previous current : Gwei}
    -- Weighing the votes with the total and the two target balances takes `state` to `after`.
    (computed : weighJustificationAndFinalization state total previous current = .ok after) :
    -- The old current justified checkpoint becomes the previous one.
    after.previousJustifiedCheckpoint = state.currentJustifiedCheckpoint ∧
      -- The new current justified one is the old one, or that of the previous or current epoch.
      (after.currentJustifiedCheckpoint = state.currentJustifiedCheckpoint ∨
        after.currentJustifiedCheckpoint.epoch = getPreviousEpoch state ∨
        after.currentJustifiedCheckpoint.epoch = getCurrentEpoch state) ∧
      -- The new finalized checkpoint is the old one, or one of the two old justified ones.
      (after.finalizedCheckpoint = state.finalizedCheckpoint ∨
        after.finalizedCheckpoint = state.previousJustifiedCheckpoint ∨
        after.finalizedCheckpoint = state.currentJustifiedCheckpoint) ∧
      -- Nothing else changes but the bits of justification.
      { after with
        previousJustifiedCheckpoint := state.previousJustifiedCheckpoint,
        currentJustifiedCheckpoint := state.currentJustifiedCheckpoint,
        justificationBits := state.justificationBits,
        finalizedCheckpoint := state.finalizedCheckpoint } = state := by
  have justified := weighJustificationAndFinalization_currentJustified computed
  simp only [weighJustificationAndFinalization, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := computed
  refine ⟨rfl, ?_, ?_, rfl⟩
  · rcases justified with ⟨same, -⟩ | ⟨current, -, -, -, -, -, epoch, -⟩
    · exact .inl same
    · cases current
      · exact .inr (.inl epoch)
      · exact .inr (.inr epoch)
  · dsimp only
    split
    · exact .inr (.inr rfl)
    · split
      · exact .inr (.inl rfl)
      · exact .inl rfl

/-- Weighing the votes changes nothing but the bits of justification and the three checkpoints.

They are the previous justified, the current justified and the finalized checkpoint. -/
theorem weighJustificationAndFinalization_frame {total previous current : Gwei}
    (computed : weighJustificationAndFinalization state total previous current = .ok after) :
    { after with
      previousJustifiedCheckpoint := state.previousJustifiedCheckpoint,
      currentJustifiedCheckpoint := state.currentJustifiedCheckpoint,
      justificationBits := state.justificationBits,
      finalizedCheckpoint := state.finalizedCheckpoint } = state :=
  -- The frame is the last fact of the contract of the weighing.
  (weighJustificationAndFinalization_checkpoints computed).2.2.2

/-- A rule of finalization applies only when its epochs are justified and its gap matches. -/
theorem finalizes_eq_true {justified : Bool} {source gap currentEpoch : Epoch}
    (computed : finalizes justified source gap currentEpoch = .ok true) :
    justified = true ∧ source.toNat + gap.toNat = currentEpoch.toNat := by
  cases justified
  · simp [finalizes, pure, Except.pure] at computed
  · simp only [finalizes, ↓reduceIte, bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff,
      pure, Except.pure, Except.ok.injEq, beq_iff_eq] at computed
    obtain ⟨sum, sumOk, rfl⟩ := computed
    exact ⟨rfl, ((addChecked_ok_iff.mp sumOk).2).symm⟩

/-- The four rules by which one justification step finalizes a checkpoint, read from its bits.

The bits are those of the state after the step.

The epoch and the justified checkpoints are those of the state before the step.

The rules: Phase 0 beacon chain specification, §Epoch processing, Justification and finalization. -/
def FinalizationStepRule (state after : BeaconState preset fork) (checkpoint : Checkpoint) :
    Prop :=
  let bits := after.justificationBits.bits
  let e := (getCurrentEpoch state).toNat
  -- The old previous justified checkpoint needs bits 1 and 2, and bit 3 when three epochs back.
  (checkpoint = state.previousJustifiedCheckpoint ∧
    ((bits[1] = true ∧ bits[2] = true ∧ bits[3] = true ∧ checkpoint.epoch.toNat + 3 = e) ∨
      (bits[1] = true ∧ bits[2] = true ∧ checkpoint.epoch.toNat + 2 = e))) ∨
  -- The old current justified checkpoint needs bits 0 and 1, and bit 2 when two epochs back.
  (checkpoint = state.currentJustifiedCheckpoint ∧
    ((bits[0] = true ∧ bits[1] = true ∧ bits[2] = true ∧ checkpoint.epoch.toNat + 2 = e) ∨
      (bits[0] = true ∧ bits[1] = true ∧ checkpoint.epoch.toNat + 1 = e)))

/-- Weighing the votes keeps the finalized checkpoint.

Or it finalizes an old justified checkpoint by a rule. -/
theorem weighJustificationAndFinalization_finalized {total previousBalance currentBalance : Gwei}
    (computed : weighJustificationAndFinalization state total previousBalance currentBalance =
      .ok after) :
    after.finalizedCheckpoint = state.finalizedCheckpoint ∨
      FinalizationStepRule state after after.finalizedCheckpoint := by
  unfold FinalizationStepRule
  simp only [weighJustificationAndFinalization, bind_ok_iff, liftAccessor_ok, pure,
    Except.pure, Except.ok.injEq] at computed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, b₃, h₃, b₂, h₂, c₂, hc₂, c₁, hc₁, eq⟩ := computed
  subst eq
  dsimp only
  split
  · rename_i yes
    refine .inr (.inr ⟨rfl, ?_⟩)
    rcases Bool.or_eq_true_iff.mp yes with yes | yes
    · rw [yes] at hc₂
      have rule := finalizes_eq_true hc₂
      simp only [Bool.and_eq_true, UInt64.reduceToNat] at rule
      exact .inl ⟨rule.1.1.1, rule.1.1.2, rule.1.2, rule.2⟩
    · rw [yes] at hc₁
      have rule := finalizes_eq_true hc₁
      simp only [Bool.and_eq_true, UInt64.reduceToNat] at rule
      exact .inr ⟨rule.1.1, rule.1.2, rule.2⟩
  · split
    · rename_i yes
      refine .inr (.inl ⟨rfl, ?_⟩)
      rcases Bool.or_eq_true_iff.mp yes with yes | yes
      · rw [yes] at h₃
        have rule := finalizes_eq_true h₃
        simp only [Bool.and_eq_true, UInt64.reduceToNat] at rule
        exact .inl ⟨rule.1.1.1, rule.1.1.2, rule.1.2, rule.2⟩
      · rw [yes] at h₂
        have rule := finalizes_eq_true h₂
        simp only [Bool.and_eq_true, UInt64.reduceToNat] at rule
        exact .inr ⟨rule.1.1, rule.1.2, rule.2⟩
    · exact .inl rfl

/-- What weighing the votes does to the four bits and to the finalized checkpoint. -/
theorem weighJustificationAndFinalization_bits {total previousBalance currentBalance : Gwei}
    -- Weighing the votes with the total and the two target balances takes `state` to `after`.
    (computed : weighJustificationAndFinalization state total previousBalance currentBalance =
      .ok after) :
    -- The threshold of the tests is twice the total balance.
    ∃ threshold previousWeight currentWeight : Gwei, mulChecked total 2 = .ok threshold ∧
      -- The weight of the previous epoch is three times its target balance.
      mulChecked previousBalance 3 = .ok previousWeight ∧
      -- The weight of the current epoch is three times its target balance.
      mulChecked currentBalance 3 = .ok currentWeight ∧
      -- A set bit 0 means that the test of the current epoch passed.
      (after.justificationBits.bits[0] = true → threshold ≤ currentWeight ∧
        -- The current epoch, with the root recorded for it, is then the new current justified one.
        ∃ root, getBlockRoot state (getCurrentEpoch state) = .ok root ∧
          after.currentJustifiedCheckpoint = { epoch := getCurrentEpoch state, root }) ∧
      -- A set bit 1 means that the test of the previous epoch passed, or that old bit 0 was set.
      (after.justificationBits.bits[1] = true →
        -- Either the test of the previous epoch passed.
        (threshold ≤ previousWeight ∧
            -- In that case the state records a root for the previous epoch.
            ∃ root, getBlockRoot state (getPreviousEpoch state) = .ok root) ∨
          -- Or the old bit 0 was set.
          state.justificationBits.bits[0] = true) ∧
      -- Bits 2 and 3 are the old bits 1 and 2.
      after.justificationBits.bits[2] = state.justificationBits.bits[1] ∧
      after.justificationBits.bits[3] = state.justificationBits.bits[2] ∧
      -- The new finalized checkpoint is the old one, or an old justified one by one of four rules.
      (after.finalizedCheckpoint = state.finalizedCheckpoint ∨
        -- The old current justified checkpoint needs at least bit 0, and also bit 1 when two back.
        (after.finalizedCheckpoint = state.currentJustifiedCheckpoint ∧
          after.justificationBits.bits[0] = true ∧
          (state.currentJustifiedCheckpoint.epoch.toNat + 1 = (getCurrentEpoch state).toNat ∨
            (after.justificationBits.bits[1] = true ∧
              state.currentJustifiedCheckpoint.epoch.toNat + 2 = (getCurrentEpoch state).toNat))) ∨
        -- The old previous justified checkpoint needs at least bit 1, and bit 2 when three back.
        (after.finalizedCheckpoint = state.previousJustifiedCheckpoint ∧
          after.justificationBits.bits[1] = true ∧
          (state.previousJustifiedCheckpoint.epoch.toNat + 2 = (getCurrentEpoch state).toNat ∨
            (after.justificationBits.bits[2] = true ∧
              state.previousJustifiedCheckpoint.epoch.toNat + 3 =
                (getCurrentEpoch state).toNat)))) := by
  have finalized := weighJustificationAndFinalization_finalized computed
  simp only [weighJustificationAndFinalization, bind_ok_iff, liftAccessor_ok, liftArith,
    mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨previousWeight, previousOk, threshold, thresholdOk, first, firstOk, currentWeight,
    currentOk, second, secondOk, a, aOk, b, bOk, c, cOk, d, dOk, afterEq⟩ := computed
  obtain ⟨bits, bitsEq⟩ : ∃ bits, bits = ((shiftJustificationBits state.justificationBits).set 1
      (decide (threshold ≤ previousWeight) || (shiftJustificationBits state.justificationBits)[1])
      (by decide)).set 0 (decide (threshold ≤ currentWeight)) (by decide) := ⟨_, rfl⟩
  have bitsAfter : after.justificationBits.bits = bits := by rw [bitsEq, ← afterEq]
  rw [← bitsEq] at aOk bOk cOk dOk
  have bit0 : bits[0] = decide (threshold ≤ currentWeight) := by
    simp [bitsEq]
  have bit1 : bits[1] = (decide (threshold ≤ previousWeight) ||
      state.justificationBits.bits[0]) := by
    simp [bitsEq, shiftJustificationBits]
  have bit2 : bits[2] = state.justificationBits.bits[1] := by
    simp [bitsEq, shiftJustificationBits]
  refine ⟨threshold, previousWeight, currentWeight, thresholdOk, previousOk, currentOk, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [bitsAfter, bit0]
    intro passed
    refine ⟨of_decide_eq_true passed, ?_⟩
    rcases justifyCheckpoint_ok secondOk with ⟨-, epoch, rootOk⟩ | ⟨failed, -⟩
    · refine ⟨second.root, epoch ▸ rootOk, ?_⟩
      rw [← afterEq, ← epoch]
    · rw [passed] at failed
      cases failed
  · rw [bitsAfter, bit1]
    intro set
    rcases Bool.or_eq_true_iff.mp set with passed | old
    · refine .inl ⟨of_decide_eq_true passed, ?_⟩
      rcases justifyCheckpoint_ok firstOk with ⟨-, -, rootOk⟩ | ⟨failed, -⟩
      · exact ⟨first.root, rootOk⟩
      · rw [passed] at failed
        cases failed
    · exact .inr old
  · rw [bitsAfter, bit2]
  · rw [bitsAfter]
    simp [bitsEq, shiftJustificationBits]
  rcases finalized with same | ⟨same, rule⟩ | ⟨same, rule⟩
  · exact .inl same
  · refine .inr (.inr ⟨same, ?_⟩)
    rw [same] at rule
    rcases rule with ⟨one, two, -, sum⟩ | ⟨one, -, sum⟩
    · exact ⟨one, .inr ⟨two, sum⟩⟩
    · exact ⟨one, .inl sum⟩
  · refine .inr (.inl ⟨same, ?_⟩)
    rw [same] at rule
    rcases rule with ⟨zero, one, -, sum⟩ | ⟨zero, -, sum⟩
    · exact ⟨zero, .inr ⟨one, sum⟩⟩
    · exact ⟨zero, .inl sum⟩

/-- Weighing the votes keeps the checkpoints in order.

The current justified epoch must be at most the previous epoch.

The finalized epoch then does not decrease. -/
theorem weighJustificationAndFinalization_ordered {total previous current : Gwei}
    (ordered : CheckpointsOrdered state)
    (settled : state.currentJustifiedCheckpoint.epoch ≤ getPreviousEpoch state)
    (computed : weighJustificationAndFinalization state total previous current = .ok after) :
    CheckpointsOrdered after ∧
      state.finalizedCheckpoint.epoch ≤ after.finalizedCheckpoint.epoch := by
  obtain ⟨previousJustified, currentJustified, finalized, _⟩ :=
    weighJustificationAndFinalization_checkpoints computed
  obtain ⟨finalizedLe, previousLe⟩ := ordered
  have epochs := getPreviousEpoch_le state
  simp only [CheckpointsOrdered, UInt64.le_iff_toNat_le] at *
  rw [previousJustified]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rcases finalized with same | same | same <;> rw [same] <;> omega
  · rcases currentJustified with same | same | same <;> rw [same] <;> omega
  · rcases finalized with same | same | same <;> rw [same] <;> omega

/-- In the first two epochs, justification and finalization change nothing before Altair. -/
theorem processJustificationAndFinalization_early (before : fork < .altair)
    (early : getCurrentEpoch state ≤ GENESIS_EPOCH + 1) :
    processJustificationAndFinalization config state = .ok state := by
  have notAltair : ¬Fork.altair ≤ fork := fun le => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le before le)
  simp [processJustificationAndFinalization, notAltair, early, pure, Except.pure]

/-- The indices that the justification test of an epoch counts for its target.

From Altair they are the unslashed validators with the timely target flag.

Before Altair they are the unslashed attesters of the matching target attestations. -/
def targetIndices (config : Config) (state : BeaconState preset fork) (epoch : Epoch) :
    Except TransitionError (List ValidatorIndex) := do
  if altair : .altair ≤ fork then
    liftAccessor (getUnslashedParticipatingIndices state altair TIMELY_TARGET_FLAG_INDEX epoch)
  else
    let pending ← getMatchingTargetAttestations state (Nat.lt_of_not_le altair) epoch
    liftAccessor (getUnslashedAttestingIndices config state pending)

/-- The target indices come from the target flags from Altair.

Before Altair they come from the unslashed attesters of the matching target attestations. -/
theorem targetIndices_ok {epoch : Epoch} {indices : List ValidatorIndex}
    (computed : targetIndices config state epoch = .ok indices) :
    (∃ altair : .altair ≤ fork,
      getUnslashedParticipatingIndices state altair TIMELY_TARGET_FLAG_INDEX epoch = .ok indices) ∨
      ∃ (before : fork < .altair) (pending : _),
        getMatchingTargetAttestations state before epoch = .ok pending ∧
        getUnslashedAttestingIndices config state pending = .ok indices := by
  unfold targetIndices at computed
  split at computed
  · exact .inl ⟨‹_›, liftAccessor_ok.mp computed⟩
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨pending, matching, indicesOk⟩ := computed
    exact .inr ⟨_, pending, matching, indicesOk⟩

/-- What a successful justification and finalization read, and what it did. -/
theorem processJustificationAndFinalization_reads
    -- Justification and finalization take `state` to `after`.
    (computed : processJustificationAndFinalization config state = .ok after) :
    -- The epoch of `state` is one of the first two epochs.
    (getCurrentEpoch state ≤ GENESIS_EPOCH + 1 ∧ after = state) ∨
      -- Or the epoch of `state` is later than the first two.
      GENESIS_EPOCH + 1 < getCurrentEpoch state ∧
      -- In that case some target indices and balances were read.
      ∃ (previous current : List ValidatorIndex) (total previousBalance currentBalance : Gwei),
        -- The target indices of the previous epoch are `previous`.
        targetIndices config state (getPreviousEpoch state) = .ok previous ∧
        -- The target indices of the current epoch are `current`.
        targetIndices config state (getCurrentEpoch state) = .ok current ∧
        -- The total active balance is `total`.
        getTotalActiveBalance state = .ok total ∧
        -- The total balance of `previous` is `previousBalance`.
        getTotalBalance state previous = .ok previousBalance ∧
        -- The total balance of `current` is `currentBalance`.
        getTotalBalance state current = .ok currentBalance ∧
        -- Weighing the three balances takes `state` to `after`.
        weighJustificationAndFinalization state total previousBalance currentBalance =
          .ok after := by
  unfold processJustificationAndFinalization at computed
  split at computed
  · rename_i altair
    unfold processJustificationAndFinalizationAltair at computed
    split at computed
    · rename_i early
      simp only [pure, Except.pure, Except.ok.injEq] at computed
      exact .inl ⟨early, computed.symm⟩
    · rename_i late
      simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨previous, previousOk, current, currentOk, total, totalOk, previousBalance,
        previousBalanceOk, currentBalance, currentBalanceOk, weighed⟩ := computed
      refine .inr ⟨UInt64.not_le.mp late, previous, current, total, previousBalance,
        currentBalance, ?_, ?_, totalOk, previousBalanceOk, currentBalanceOk, weighed⟩
      · simpa [targetIndices, altair, liftAccessor_ok] using previousOk
      · simpa [targetIndices, altair, liftAccessor_ok] using currentOk
  · rename_i notAltair
    split at computed
    · rename_i early
      simp only [pure, Except.pure, Except.ok.injEq] at computed
      exact .inl ⟨early, computed.symm⟩
    · rename_i late
      -- Before Altair the attesting balance reads the unslashed attesters, then their balance.
      simp only [bind_ok_iff, liftAccessor_ok, getAttestingBalance] at computed
      obtain ⟨previous, previousOk, current, currentOk, total, totalOk, previousBalance,
        ⟨previousIndices, previousIndicesOk, previousBalanceOk⟩, currentBalance,
        ⟨currentIndices, currentIndicesOk, currentBalanceOk⟩, weighed⟩ := computed
      refine .inr ⟨UInt64.not_le.mp late, previousIndices, currentIndices, total,
        previousBalance, currentBalance, ?_, ?_, totalOk, previousBalanceOk, currentBalanceOk,
        weighed⟩
      · simp only [targetIndices, notAltair, ↓reduceDIte, bind_ok_iff, liftAccessor_ok]
        exact ⟨_, previousOk, previousIndicesOk⟩
      · simp only [targetIndices, notAltair, ↓reduceDIte, bind_ok_iff, liftAccessor_ok]
        exact ⟨_, currentOk, currentIndicesOk⟩

/-- What a successful justification and finalization did.

It changed nothing in the first two epochs, and else weighed some target balances. -/
theorem processJustificationAndFinalization_ok
    (computed : processJustificationAndFinalization config state = .ok after) :
    after = state ∨ ∃ total previous current,
      weighJustificationAndFinalization state total previous current = .ok after := by
  rcases processJustificationAndFinalization_reads computed with ⟨-, same⟩ |
    ⟨-, -, -, total, previous, current, -, -, -, -, -, weighed⟩
  · exact .inl same
  · exact .inr ⟨total, previous, current, weighed⟩

/-- Justification and finalization keep the finalized checkpoint, or finalize one by a rule. -/
theorem processJustificationAndFinalization_finalized
    (computed : processJustificationAndFinalization config state = .ok after) :
    after.finalizedCheckpoint = state.finalizedCheckpoint ∨
      FinalizationStepRule state after after.finalizedCheckpoint := by
  rcases processJustificationAndFinalization_ok computed with same | ⟨_, _, _, weighed⟩
  · exact .inl (congrArg BeaconState.finalizedCheckpoint same)
  · exact weighJustificationAndFinalization_finalized weighed

/-- Justification and finalization change only the checkpoints and their bits. -/
theorem processJustificationAndFinalization_eq
    (computed : processJustificationAndFinalization config state = .ok after) :
    after = { state with
      previousJustifiedCheckpoint := after.previousJustifiedCheckpoint
      currentJustifiedCheckpoint := after.currentJustifiedCheckpoint
      justificationBits := after.justificationBits
      finalizedCheckpoint := after.finalizedCheckpoint } := by
  obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok computed
  · rfl
  · have rest := weighJustificationAndFinalization_frame weighed
    rw [← rest]

/-- Justification and finalization keep the slot. -/
theorem processJustificationAndFinalization_slot
    (computed : processJustificationAndFinalization config state = .ok after) :
    after.slot = state.slot := by
  rcases processJustificationAndFinalization_ok computed with rfl | ⟨_, _, _, weighed⟩
  · rfl
  · have rest := weighJustificationAndFinalization_frame weighed
    rw [← rest]

/-- Justification and finalization keep the current justified checkpoint, or justify a recent one.

A recent epoch is the previous or the current epoch of the state before.

The root of the new checkpoint is the block root that this state records for the epoch. -/
theorem processJustificationAndFinalization_currentJustified
    (computed : processJustificationAndFinalization config state = .ok after) :
    after.currentJustifiedCheckpoint = state.currentJustifiedCheckpoint ∨
      (after.currentJustifiedCheckpoint.epoch = getPreviousEpoch state ∨
          after.currentJustifiedCheckpoint.epoch = getCurrentEpoch state) ∧
        getBlockRoot state after.currentJustifiedCheckpoint.epoch =
          .ok after.currentJustifiedCheckpoint.root := by
  rcases processJustificationAndFinalization_ok computed with rfl | ⟨_, _, _, weighed⟩
  · exact .inl rfl
  rcases weighJustificationAndFinalization_currentJustified weighed with ⟨same, -⟩ |
    ⟨current, -, -, -, -, -, epoch, rootOk⟩
  · exact .inl same
  refine .inr ⟨?_, rootOk⟩
  cases current
  · exact .inl epoch
  · exact .inr epoch

/-- From Altair, in the first two epochs, justification and finalization change nothing. -/
theorem processJustificationAndFinalization_early_altair (altair : .altair ≤ fork)
    (early : getCurrentEpoch state ≤ GENESIS_EPOCH + 1) :
    processJustificationAndFinalization config state = .ok state := by
  simp [processJustificationAndFinalization, processJustificationAndFinalizationAltair, altair,
    early, pure, Except.pure]

/-- In the first two epochs, justification and finalization change nothing, at every fork. -/
theorem processJustificationAndFinalization_early_eq
    (early : getCurrentEpoch state ≤ GENESIS_EPOCH + 1)
    (computed : processJustificationAndFinalization config state = .ok after) : after = state := by
  by_cases altair : Fork.altair ≤ fork
  · rw [processJustificationAndFinalization_early_altair altair early] at computed
    exact (Except.ok.inj computed).symm
  · rw [processJustificationAndFinalization_early (Nat.lt_of_not_le altair) early] at computed
    exact (Except.ok.inj computed).symm

/-- Justification and finalization keep the checkpoints in order.

The current justified epoch must be at most the previous epoch.

The finalized epoch then does not decrease. -/
theorem processJustificationAndFinalization_ordered (ordered : CheckpointsOrdered state)
    (settled : state.currentJustifiedCheckpoint.epoch ≤ getPreviousEpoch state)
    (computed : processJustificationAndFinalization config state = .ok after) :
    CheckpointsOrdered after ∧
      state.finalizedCheckpoint.epoch ≤ after.finalizedCheckpoint.epoch := by
  obtain same | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok computed
  · subst same
    exact ⟨ordered, UInt64.le_refl _⟩
  · exact weighJustificationAndFinalization_ordered ordered settled weighed

theorem sameSizes_processJustificationAndFinalization
    (computed : processJustificationAndFinalization config state = .ok after) :
    SameSizes state after := by
  obtain same | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok computed
  · subst same
    exact SameSizes.refl _
  · have rest := weighJustificationAndFinalization_frame weighed
    rw [← rest]
    exact SameSizes.refl _

/-- A weighing whose test passes for the current or previous epoch justifies at least that epoch. -/
theorem weighJustificationAndFinalization_justifies {state after : BeaconState preset fork}
    {total previous current : Gwei}
    (weighed : weighJustificationAndFinalization state total previous current = .ok after)
    (recent : Bool)
    (quorum : 2 * total.toNat ≤ 3 * (if recent then current else previous).toNat) :
    (if recent then getCurrentEpoch state else getPreviousEpoch state) ≤
      after.currentJustifiedCheckpoint.epoch := by
  simp only [weighJustificationAndFinalization, bind_ok_iff, liftAccessor_ok, liftArith,
    mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at weighed
  obtain ⟨previousWeight, previousOk, threshold, thresholdOk, first, firstOk, currentWeight,
    currentOk, second, secondOk, _, _, _, _, _, _, _, _, rfl⟩ := weighed
  have thresholdEq := (mulChecked_ok_iff.mp thresholdOk).2
  have previousEq := (mulChecked_ok_iff.mp previousOk).2
  have currentEq := (mulChecked_ok_iff.mp currentOk).2
  have epochs := getPreviousEpoch_le state
  cases recent
  · have passed : threshold ≤ previousWeight := by
      simp only [UInt64.le_iff_toNat_le]
      simp only [Bool.false_eq_true, ↓reduceIte] at quorum
      simp only [UInt64.toNat_ofNat] at thresholdEq previousEq
      omega
    have firstEpoch := (justifyCheckpoint_ok firstOk).resolve_right
      (by simp [decide_eq_true passed])
    rcases justifyCheckpoint_ok secondOk with ⟨-, epoch, -⟩ | ⟨-, same⟩
    · simpa [epoch] using epochs
    · simp [same, firstEpoch.2.1]
  · have passed : threshold ≤ currentWeight := by
      simp only [UInt64.le_iff_toNat_le]
      simp only [↓reduceIte] at quorum
      simp only [UInt64.toNat_ofNat] at thresholdEq currentEq
      omega
    have secondEpoch := (justifyCheckpoint_ok secondOk).resolve_right
      (by simp [decide_eq_true passed])
    simp [secondEpoch.2.1]

/-- A weighing past the first two epochs reads the total active balance. -/
theorem processJustificationAndFinalization_totalActiveBalance {state after : BeaconState preset
    fork}
    (computed : processJustificationAndFinalization config state = .ok after)
    (counted : GENESIS_EPOCH + 1 < getCurrentEpoch state) :
    ∃ total, getTotalActiveBalance state = .ok total := by
  rcases processJustificationAndFinalization_reads computed with ⟨early, -⟩ |
    ⟨-, _, _, total, _, _, _, _, totalOk, -⟩
  · exact absurd early (UInt64.not_le.mpr counted)
  · exact ⟨total, totalOk⟩

end EthLib.Consensus
