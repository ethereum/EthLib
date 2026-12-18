module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalStatements
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Sets
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.TargetVotes
public import EthLib.Consensus.Proofs.ForkChoice.VoteOrigins
public import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
import EthLib.Consensus.Proofs.ForkChoice.CommitteeAgreement
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.TargetScore
import EthLib.Consensus.Proofs.ForkChoice.CheckpointBlocks
import EthLib.Consensus.Proofs.ForkChoice.HonestEquivocators
import EthLib.Consensus.Proofs.ForkChoice.HonestVotes

/-!
# Proofs: the target count of the rule from the votes of the store

The rule counts the honest votes that the target of the current epoch will get, at the least.

It takes the votes so far for the target, less the adversary.

It adds the honest share of the slots still to come.

This file derives that honest count from a bound on the Byzantine stake.

It also derives the second bound from one on the committees still to come.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models Models.ForkChoice

variable {preset : Preset} {fork : Fork}

namespace Store

variable {config : Config} {store : Store preset}

/-- The target score is a sum of balances over the successful latest-target tests. -/
private theorem getCurrentTargetScore_eq_sum
    -- The head, its state, the target and the score.
    {head : Root} {stateFork : Fork} {state : BeaconState preset stateFork} {target : Checkpoint}
    {score : Gwei}
    -- The pulled-up state of the head is `state`.
    (stateOk : store.getPulledUpHeadState config head = .ok ⟨stateFork, state⟩)
    -- The target of the current epoch for the head is `target`.
    (targetOk : store.getCurrentTarget config fork head = .ok target)
    -- The target score of the head is `score`.
    (scoreOk : store.getCurrentTargetScore config fork head = .ok score) :
    -- Some list `counted` of validator indices is the result of the filter.
    ∃ counted : List ValidatorIndex,
      -- The filter keeps the unslashed validators active in the current epoch of `state`.
      (getActiveValidatorIndices state (getCurrentEpoch state)).filterM
        (fun index => return !(← validatorAt state index).slashed) =
          (Except.ok counted : Except ForkChoiceError (List ValidatorIndex)) ∧
      -- The score sums the balances of the non-equivocators whose latest vote is for the target.
      score.toNat = (counted.map fun index =>
        match store.latestMessages[index]? with
        | none => 0
        | some message =>
          if index ∈ store.equivocatingIndices then 0
          else if (store.getCheckpointForBlock fork message.root
            (message.epoch preset)).toOption = some target
          then balanceAt state index.toNat else 0).sum := by
  simp only [getCurrentTargetScore, targetOk, stateOk, bind_ok_iff] at scoreOk
  obtain ⟨t, tOk, s, sOk, counted, countedOk, summed⟩ := scoreOk
  cases Except.ok.inj tOk
  cases Except.ok.inj sOk
  refine ⟨counted, countedOk, toNat_eq_of_sumGwei summed ?_⟩
  intro index member computed valueOk
  cases latest : store.latestMessages[index]? with
  | none =>
    have zero : computed = 0 := by simpa [latest, pure, Except.pure] using valueOk.symm
    simp [zero]
  | some message =>
    by_cases equivocating : index ∈ store.equivocatingIndices
    · have zero : computed = 0 := by
        simpa [latest, equivocating, pure, Except.pure] using valueOk.symm
      simp [equivocating, zero]
    · simp only [latest, equivocating, ite_false, bind_ok_iff] at valueOk
      obtain ⟨checkpoint, checkpointOk, valueOk⟩ := valueOk
      by_cases same : target = checkpoint
      · subst checkpoint
        simp only [ite_true] at valueOk
        simpa [latest, equivocating, checkpointOk, Except.toOption] using
          toNat_eq_balanceAt_of_effectiveBalance valueOk
      · have zero : computed = 0 := by simpa [same, pure, Except.pure] using valueOk.symm
        simp [equivocating, checkpointOk, Ne.symm same, zero, Except.toOption]

/-- A successful total-balance read makes the target score a finite stake, without duplicates. -/
private theorem getCurrentTargetScore_eq_stake
    -- The head, its state, the target, the score and the total balance.
    {head : Root} {stateFork : Fork} {state : BeaconState preset stateFork} {target : Checkpoint}
    {score total : Gwei}
    -- The pulled-up state of the head is `state`.
    (stateOk : store.getPulledUpHeadState config head = .ok ⟨stateFork, state⟩)
    -- The target of the current epoch for the head is `target`.
    (targetOk : store.getCurrentTarget config fork head = .ok target)
    -- The total active balance of `state` reads as `total`.
    (totalOk : getTotalActiveBalance state = .ok total)
    -- The target score of the head is `score`.
    (scoreOk : store.getCurrentTargetScore config fork head = .ok score) :
    -- Some list `counted` of validator indices is the result of the filter.
    ∃ counted : List ValidatorIndex,
      -- The filter keeps the unslashed validators active in the current epoch of `state`.
      (getActiveValidatorIndices state (getCurrentEpoch state)).filterM
        (fun index => return !(← validatorAt state index).slashed) =
          (Except.ok counted : Except ForkChoiceError (List ValidatorIndex)) ∧
      -- The list `counted` has no duplicates.
      counted.Nodup ∧
      -- The score is the stake of the non-equivocators in `counted` that last voted for the target.
      score.toNat = stake (fun v => balanceAt state v.toNat)
        (counted.toFinset.filter fun index => (match store.latestMessages[index]? with
          | none => false
          | some message => decide (index ∉ store.equivocatingIndices ∧
            (store.getCheckpointForBlock fork message.root
              (message.epoch preset)).toOption = some target)) = true) := by
  obtain ⟨counted, countedOk, summed⟩ := getCurrentTargetScore_eq_sum stateOk targetOk scoreOk
  simp only [getTotalActiveBalance, bind_ok_iff] at totalOk
  obtain ⟨active, activeOk, _⟩ := totalOk
  -- The active indices are sorted, so without duplicates, and a filter keeps that.
  have distinct : (getActiveValidatorIndices state (getCurrentEpoch state)).Nodup := by
    have sorted := sorted_of_getActiveValidatorIndicesChecked_ok activeOk
    rw [getActiveValidatorIndicesChecked_ok activeOk] at sorted
    exact sorted.imp UInt64.ne_of_lt
  have keptDistinct := (sublist_of_filterM_ok countedOk).nodup distinct
  refine ⟨counted, countedOk, keptDistinct, ?_⟩
  rw [stake, Finset.sum_filter, List.sum_toFinset _ keptDistinct, summed]
  congr 1
  apply List.map_congr_left
  intro index _
  cases store.latestMessages[index]? with
  | none => simp
  | some message =>
    by_cases equiv : index ∈ store.equivocatingIndices <;> simp [equiv]

/-- A successful target-support count is the discounted score plus the remaining honest share. -/
private theorem computeHonestFfgSupportForCurrentTarget_eq
    -- The head, its state, the current slot and the support.
    {head : Root} {stateFork : Fork} {state : BeaconState preset stateFork} {slot : Slot}
    {support : Gwei}
    -- The pulled-up state of the head is `state`.
    (stateOk : store.getPulledUpHeadState config head = .ok ⟨stateFork, state⟩)
    -- The current slot of the store is `slot`.
    (slotOk : store.getCurrentSlot config = .ok slot)
    -- The honest support for the target of the current epoch is `support`.
    (supportOk : store.computeHonestFfgSupportForCurrentTarget config fork head = .ok support) :
    -- The count reads six values on the way.
    ∃ total soFar epochStart lastSlot score adversary,
      -- The total active balance of `state` is `total`.
      getTotalActiveBalance state = .ok total ∧
      -- The current epoch starts at slot `epochStart`.
      computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok epochStart ∧
      -- The slot before `slot` is `lastSlot`.
      subChecked slot 1 = .ok lastSlot ∧
      -- The committees from `epochStart` to `lastSlot` weigh `soFar` in `state`.
      store.computeCommitteeWeightBetweenSlots config fork head state epochStart
          lastSlot = .ok soFar ∧
      -- The target score of the head is `score`.
      store.getCurrentTargetScore config fork head = .ok score ∧
      -- The adversarial weight of the same slots is `adversary`.
      store.computeAdversarialWeight config fork head state epochStart lastSlot = .ok adversary ∧
      -- The support is the score less `adversary`, plus the honest share of the rest of `total`.
      support.toNat = score.toNat - adversary.toNat +
        (total.toNat - soFar.toNat) / 100 *
          (100 - config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat) := by
  simp only [computeHonestFfgSupportForCurrentTarget, slotOk, stateOk,
    mapError_ok_iff, bind_ok_iff] at supportOk
  obtain ⟨s, sOk, st, stOk, t, tOk, score, scoreOk, first, firstOk, last, lastOk',
    weight, weightOk, remaining, remainingOk, share, shareOk, future, futureOk,
    adversary, adversaryOk, sumOk⟩ := supportOk
  cases Except.ok.inj sOk
  cases Except.ok.inj stOk
  have remainingNat := (subChecked_ok_iff.mp remainingOk).2
  have shareNat := (subChecked_ok_iff.mp shareOk).2
  have futureNat := (mulChecked_ok_iff.mp futureOk).2
  have sumNat := (addChecked_ok_iff.mp sumOk).2
  refine ⟨t, weight, first, last, score, adversary, tOk, firstOk, lastOk', weightOk, scoreOk,
    adversaryOk, ?_⟩
  simpa only [toNat_saturatingSub, futureNat, UInt64.toNat_div, remainingNat, shareNat,
    UInt64.toNat_ofNat] using sumNat

/-- A validator active in the pulled-up state of a head is active in the head state too. -/
theorem mem_getActiveValidatorIndices_of_getPulledUpHeadState {head : Root}
    {headState state : BeaconState preset fork} {epoch : Epoch}
    -- The pulled-up state of the head is `state`.
    (stateOk : store.getPulledUpHeadState config head = .ok ⟨fork, state⟩)
    -- The store holds `headState` as the state of the head block.
    (headStateOk : store.blockState fork head = .ok headState)
    -- The store's current epoch is `epoch`.
    (epochOk : store.getCurrentStoreEpoch config = .ok epoch)
    -- The store's epoch is at most `MAX_SEED_LOOKAHEAD` epochs after the head state's.
    (near : epoch.toNat ≤ (getCurrentEpoch headState).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)
    {validator : ValidatorIndex}
    -- The validator is active in `state` at the current epoch of `state`.
    (active : validator ∈ getActiveValidatorIndices state (getCurrentEpoch state)) :
    -- The validator is active in the head state at that same epoch.
    validator ∈ getActiveValidatorIndices headState (getCurrentEpoch state) := by
  have headForked : store.forkedBlockState head = .ok ⟨fork, headState⟩ :=
    forkedBlockState_ok_iff.mpr (blockState_ok_iff.mp headStateOk)
  simp only [getPulledUpHeadState, headForked, epochOk, bind, Except.bind] at stateOk
  split at stateOk
  · -- The head state is behind: its slots are processed to the start of the store's epoch.
    obtain ⟨first, firstOk, processed⟩ := bind_ok_iff.mp stateOk
    have firstOk := mapError_ok_iff.mp firstOk
    -- No upgrade ends the slots at the fork they start from, so they run within it.
    have processed := processSlotsAcross_same (mapError_ok_iff.mp processed)
    -- Those slots keep the activity of each epoch up to the fixed epoch of the head state.
    have kept := (runKept_processSlots processed).active
    have within : getCurrentEpoch state ≤ activityFixedEpoch headState := by
      rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with empty | positive
      · -- With no slot in an epoch, every epoch reads as zero.
        have zero : preset.SLOTS_PER_EPOCH = 0 := UInt64.toNat_inj.mp (by simpa using empty)
        have epochZero : getCurrentEpoch state = 0 := by
          simp [getCurrentEpoch, computeEpochAtSlot, zero]
        rw [epochZero]
        exact UInt64.zero_le
      have stateEpoch : getCurrentEpoch state = epoch := by
        rw [getCurrentEpoch, (processSlots_slot processed).2]
        exact computeEpochAtSlot_computeStartSlotAtEpoch (UInt64.lt_iff_toNat_lt.mpr positive)
          firstOk
      rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat, stateEpoch]
      have := epoch.toNat_lt
      omega
    rw [← kept.getActiveValidatorIndices_eq within]
    exact active
  · -- Otherwise the pulled-up state is the head state.
    cases stateOk
    exact active

section

variable {head : Root} {headState : BeaconState preset fork}
  {slot epochStart lastSlot epochEnd : Slot} {earlier later : Std.TreeSet ValidatorIndex}
  (valid : config.CommitteeCountsValid preset)
  (headStateOk : store.blockState fork head = .ok headState)
  (within : headState.RegistryWithinLimit)
  (committeeRoom : (headState.validators.data.size + 1) *
    ((maxCommitteesPerSlot preset fork).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
  -- The second read may start at the first slot of its epoch, leaving the first read empty.
  (startOk : computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok epochStart)
  (lastOk : subChecked slot 1 = .ok lastSlot)
  (endNat : epochEnd.toNat + 1 = epochStart.toNat + preset.SLOTS_PER_EPOCH.toNat)
  (earlierOk : store.getCommitteesBetweenSlots config fork head epochStart lastSlot = .ok earlier)
  (laterOk : store.getCommitteesBetweenSlots config fork head slot epochEnd = .ok later)
include valid headStateOk within committeeRoom startOk lastOk endNat earlierOk laterOk

/-- Each active validator belongs to exactly one of two adjacent reads of an entire epoch.

Both reads and the activity test use the head state.

The registry must stay within its limit and the committee products must fit in 64 bits. -/
theorem not_mem_iff_mem_getCommitteesBetweenSlots_of_active {v : ValidatorIndex}
    (active : v ∈ getActiveValidatorIndices headState (computeEpochAtSlot preset slot)) :
    v ∉ earlier ↔ v ∈ later := by
  have lastNat := subChecked_ok_iff.mp lastOk
  simp only [UInt64.toNat_one] at lastNat
  have startNat := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
  have positive := slotsPerEpoch_pos_of_add_one_eq startOk endNat
  constructor
  · -- Together the reads cover every slot of the epoch.
    exact mem_getCommitteesBetweenSlots_of_not_mem valid positive headStateOk earlierOk (by omega)
      laterOk startNat.le (by rw [Nat.succ_mul]; omega) active
  · -- Distinct slots of one epoch have disjoint committees.
    intro inLater inEarlier
    have endEpoch := computeEpochAtSlot_of_add_one_eq startOk endNat
    have firstEpoch := computeEpochAtSlot_computeStartSlotAtEpoch
      (UInt64.lt_iff_toNat_lt.mpr positive) startOk
    exact not_mem_getCommitteesBetweenSlots_of_mem valid headStateOk within committeeRoom earlierOk
      laterOk (UInt64.lt_iff_toNat_lt.mpr (by omega)) (endEpoch.trans firstEpoch.symm)
      inEarlier inLater

variable {state : BeaconState preset fork}
  (stateOk : store.getPulledUpHeadState config head = .ok ⟨fork, state⟩)
  (slotOk : store.getCurrentSlot config = .ok slot)
  (stateEpoch : getCurrentEpoch state = computeEpochAtSlot preset slot)
  (near : (computeEpochAtSlot preset slot).toNat ≤
    (getCurrentEpoch headState).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)
include stateOk slotOk stateEpoch near

/-- Each validator active in the pulled-up state belongs to exactly one of the two reads.

The pulled-up state must be at the store's epoch.

That epoch must be at most `MAX_SEED_LOOKAHEAD` epochs after the head state's. -/
theorem not_mem_iff_mem_getCommitteesBetweenSlots_of_pulledUp {v : ValidatorIndex}
    (active : v ∈ getActiveValidatorIndices state (getCurrentEpoch state)) :
    v ∉ earlier ↔ v ∈ later := by
  have epochOk : store.getCurrentStoreEpoch config = .ok (computeEpochAtSlot preset slot) := by
    simp [getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure]
  -- Within the lookahead, the head state has the same active validators at that epoch.
  have headActive :=
    mem_getActiveValidatorIndices_of_getPulledUpHeadState stateOk headStateOk epochOk near active
  rw [stateEpoch] at headActive
  exact not_mem_iff_mem_getCommitteesBetweenSlots_of_active valid headStateOk within
    committeeRoom startOk lastOk endNat earlierOk laterOk headActive

variable {J : Set ValidatorIndex} [DecidablePred (· ∈ J)]

/-- The stake bound outside the earlier committees holds exactly when that on the later ones does.

Neither bound is proved: both adapt Assumption 2 of [arXiv 2405.00549v4, §3.2][fcr] to the run.

Limitation: silent when the head state is more than `MAX_SEED_LOOKAHEAD` epochs behind the store.

[fcr]: https://arxiv.org/pdf/2405.00549v4#page=8
-/
theorem remaining_stake_bound_iff_committees_to_come
    -- The total balance that the bounds read, and their margin.
    (total : Gwei) (margin : ℕ) :
    -- The set `active` holds the validators active in the current epoch of the pulled-up state.
    let active := (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset
    -- The set `unslashed` holds the validators of that state that are active and not slashed.
    let unslashed := ((unslashedActiveBalances state).map (·.1)).toFinset
    -- Each validator weighs its effective balance in that state.
    let weight := fun v : ValidatorIndex => balanceAt state v.toNat
    -- The excess is the part of `total` beyond the stake of the active validators.
    let excess := total.toNat - stake weight active
    -- The honest share is 100 less the Byzantine threshold.
    let share := 100 - config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat
    -- Outside the earlier committees, honest stake covers the share of the rest plus `margin / 3`.
    3 * share * (stake weight {v ∈ active | v ∉ earlier} + excess) + 100 * margin ≤
        300 * stake weight {v ∈ unslashed | v ∉ earlier ∧ v ∈ J} ↔
      -- That holds exactly when the same bound holds over the later committees.
      3 * share * (stake weight {v ∈ active | v ∈ later} + excess) + 100 * margin ≤
        300 * stake weight {v ∈ unslashed | v ∈ later ∧ v ∈ J} := by
  have same : ∀ v ∈ (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset,
      v ∉ earlier ↔ v ∈ later := fun v member =>
    not_mem_iff_mem_getCommitteesBetweenSlots_of_pulledUp valid headStateOk within committeeRoom
      startOk lastOk endNat earlierOk laterOk stateOk slotOk stateEpoch near
      (List.mem_toFinset.mp member)
  -- Each unslashed active index is active, so the honest filters agree too.
  have honest : ∀ v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset,
      (v ∉ earlier ∧ v ∈ J ↔ v ∈ later ∧ v ∈ J) := fun v listed =>
    and_congr (same v (List.mem_toFinset.mpr
      (mem_getActiveValidatorIndices_of_mem_unslashedActiveBalances
        (List.mem_toFinset.mp listed)))) Iff.rfl
  dsimp only
  rw [Finset.filter_congr same, Finset.filter_congr honest]

end

end Store

namespace Models.Network

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- A voter for the target of the current epoch is in the committees that the rule reads.

This is the premise for a head with an old block.

It buys the honest target count for such a head; for any other head the fact is proved.

Limitation: runs where those committees miss a voter for the head's target are not covered.

A rule that read these committees from the pulled-up state of the head would not need it.
-/
def StaleHeadVotersInWindow (last : ℕ) : Prop :=
  ∀ w ∈ J, ∀ k, (e.world k).time ≤ last →
    ∀ (head : ForkChoiceNode) (headBlock : ForkedBeaconBlock preset)
      (slot first lastSlot : Slot) (participants : Std.TreeSet ValidatorIndex)
      (v : ValidatorIndex) (attestation : Attestation preset fork),
    ((e.world k).state w).getHead config fork = .ok head →
    ((e.world k).state w).blocks[head.root]? = some headBlock →
    ((e.world k).state w).getCurrentSlot config = .ok slot →
    computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok first →
    -- The block of such a head is before the start of the current epoch.
    headBlock.slot < first →
    -- It is also at least two epochs before the current epoch.
    (computeEpochAtSlot preset headBlock.slot).toNat + 1 <
      (computeEpochAtSlot preset slot).toNat →
    subChecked slot 1 = .ok lastSlot →
    -- The rule reads the committees of the current epoch from the state of the head.
    --
    -- That state has not processed the epochs in between.
    ((e.world k).state w).getCommitteesBetweenSlots config fork head.root first lastSlot =
      .ok participants →
    ((e.world k).state w).getCurrentTarget config fork head.root = .ok attestation.data.target →
    ((e.world k).state w).VoteOrigin config v attestation →
    -- An assumption on the run: the committees that this state gives still hold the voter.
    v ∈ participants

/-- The Byzantine stake that the count of a call assumes, for the reads of one head at one event.

An assumption on the run: the rule checks neither bound.

It buys the honest target count of a call.
-/
def TargetCountBounds [DecidablePred (· ∈ J)] (margin : ℕ) (u : ValidatorIndex) (n : ℕ)
    (head : Root) : Prop :=
  ∀ (stateFork : Fork) (state : BeaconState preset stateFork) (total soFar : Gwei)
    (slot epochStart lastSlot : Slot) (participants : Std.TreeSet ValidatorIndex),
    -- The state is the pulled-up state of the head, at its own fork.
    ((e.world n).state u).getPulledUpHeadState config head = .ok ⟨stateFork, state⟩ →
    getTotalActiveBalance state = .ok total →
    ((e.world n).state u).getCurrentSlot config = .ok slot →
    computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok epochStart →
    subChecked slot 1 = .ok lastSlot →
    ((e.world n).state u).computeCommitteeWeightBetweenSlots config fork head state
        epochStart lastSlot =
      .ok soFar →
    ((e.world n).state u).getCommitteesBetweenSlots config fork head epochStart lastSlot =
      .ok participants →
    -- The Byzantine validators hold at most the threshold share of the stake of the active members.
    --
    -- Those members are in the committees of the epoch so far.
    --
    -- This is Assumption 2 of the paper.
    --
    -- Limitation: runs whose adversary holds more than the threshold share so far are not covered.
    ByzantineStakeAtMost (fun v => balanceAt state v.toNat)
      (Store.activeMembers state participants) J
      config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat 100 ∧
    -- The honest validators of the slots still to come hold what the rule counts for them.
    --
    -- They hold a third of the margin on top of it.
    --
    -- Limitation: runs where they hold less than the rule counts are not covered.
    3 * ((total.toNat - soFar.toNat) / 100 *
        (100 - config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat)) + margin ≤
      3 * stake (fun v => balanceAt state v.toNat)
        {v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset | v ∉ participants ∧ v ∈ J}

/-- The honest count of the rule from a bound on the weight still to vote.

The rule rounds that weight down to a whole percent before it takes the honest share.

That only lowers its count. -/
private theorem honestCount_le_of_sub_le {total weight : Gwei} {bound held margin : ℕ}
    (share : ℕ) (toVote : total.toNat - weight.toNat ≤ bound)
    (honest : 3 * share * bound + 100 * margin ≤ 300 * held) :
    3 * ((total.toNat - weight.toNat) / 100 * share) + margin ≤ 3 * held := by
  have rounded := (Nat.div_mul_le_self (total.toNat - weight.toNat) 100).trans toVote
  have hundred : 100 * (3 * ((total.toNat - weight.toNat) / 100 * share) + margin) ≤
      100 * (3 * held) := by
    calc 100 * (3 * ((total.toNat - weight.toNat) / 100 * share) + margin)
        = 3 * share * ((total.toNat - weight.toNat) / 100 * 100) + 100 * margin := by ring
      _ ≤ 3 * share * bound + 100 * margin := by gcongr
      _ ≤ 300 * held := honest
      _ = 100 * (3 * held) := by ring
  exact Nat.le_of_mul_le_mul_left hundred (by decide)

/-- A count's bounds follow from the honest share of the stake outside the committees so far. -/
theorem TargetCountBounds.of_remaining [DecidablePred (· ∈ J)] {margin : ℕ} {u : ValidatorIndex}
    {n : ℕ} {head : Root}
    -- Each read gives both bounds; the second stands in for Assumption 2 on the slots to come.
    (bounds : ∀ (stateFork : Fork) (state : BeaconState preset stateFork) (total soFar : Gwei)
      (slot epochStart lastSlot : Slot) (participants : Std.TreeSet ValidatorIndex),
      -- The state is the pulled-up state of the head, which gives the balances and the actives.
      ((e.world n).state u).getPulledUpHeadState config head = .ok ⟨stateFork, state⟩ →
      -- The total active balance of the state is `total`.
      getTotalActiveBalance state = .ok total →
      -- The store's current slot is `slot`.
      ((e.world n).state u).getCurrentSlot config = .ok slot →
      -- The epoch of that slot starts at `epochStart`.
      computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok epochStart →
      -- The slot before the current one is `lastSlot`.
      subChecked slot 1 = .ok lastSlot →
      -- The members of those committees are `participants`.
      ((e.world n).state u).computeCommitteeWeightBetweenSlots config fork head state
          epochStart lastSlot =
        .ok soFar →
      -- The committees of the epoch so far, read from the head, weigh `soFar`.
      ((e.world n).state u).getCommitteesBetweenSlots config fork head epochStart lastSlot =
        .ok participants →
      -- The Byzantine validators hold at most the threshold share of the active members so far.
      ByzantineStakeAtMost (fun v => balanceAt state v.toNat)
        (Store.activeMembers state participants) J
        config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat 100 ∧
      -- The honest unslashed validators outside the committees so far hold the honest share.
      -- They hold a third of the margin on top of it.
      3 * (100 - config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat) *
          -- That share is of the active stake outside the committees so far.
          (stake (fun v => balanceAt state v.toNat)
              {v ∈ (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset |
                v ∉ participants} +
            -- It adds the total's excess over active stake, zero once it is at least an increment.
            (total.toNat - stake (fun v => balanceAt state v.toNat)
              (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset)) +
          100 * margin ≤
        -- Only honest unslashed stake counts, so the Byzantine, the slashed and the excess do not.
        300 * stake (fun v => balanceAt state v.toNat)
          {v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset | v ∉ participants ∧ v ∈ J}) :
    -- The bounds of the count hold for the caller's reads of the head at event `n`.
    TargetCountBounds (e := e) margin u n head := by
  intro stateFork state total soFar slot epochStart lastSlot participants stateOk totalOk slotOk
    startOk lastOk weightOk participantsOk
  obtain ⟨byzantine, honest⟩ := bounds stateFork state total soFar slot epochStart lastSlot
    participants stateOk totalOk slotOk startOk lastOk weightOk participantsOk
  refine ⟨byzantine, ?_⟩
  -- The total reads the active validators with the checked read first.
  obtain ⟨indices, checked, -⟩ := bind_ok_iff.mp totalOk
  -- What the rule counts as still to vote is at most the stake outside, plus the excess.
  exact honestCount_le_of_sub_le _ (Store.sub_computeCommitteeWeightBetweenSlots_le total.toNat
    checked participantsOk weightOk) honest

/-- A count's second bound follows from a bound on the honest stake in the committees to come. -/
theorem TargetCountBounds.of_committees_to_come [DecidablePred (· ∈ J)]
    {anchor : Store preset} {margin : ℕ} {u : ValidatorIndex} {n : ℕ} {head : Root}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The honest stores start from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The caller `u` is honest.
    (caller : u ∈ J)
    -- The parameter bounds of the configuration let every committee window read.
    (fit : config.CommitteeWindowsFit preset)
    -- From Gloas, the registries of the held states stay within the limit.
    (registries : .glamsterdam ≤ fork → HeldRegistriesWithinLimit ((e.world n).state u) fork)
    -- The next fork, if any, starts after the store's epoch, so the pulled-up state stays at it.
    (forkWindow : ∀ epoch, ((e.world n).state u).getCurrentStoreEpoch config = .ok epoch →
      ∀ next ∈ config.nextConsensusFork fork, epoch.toNat < next.2.toNat)
    -- An assumption on the run: the head state is not far behind the store.
    (near : ∀ headState epoch, ((e.world n).state u).blockState fork head = .ok headState →
      ((e.world n).state u).getCurrentStoreEpoch config = .ok epoch →
      -- The store's epoch is at most `MAX_SEED_LOOKAHEAD` epochs after the head state's.
      epoch.toNat ≤ (getCurrentEpoch headState).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The latest slot of a 64-bit time, plus an epoch, fits in 64 bits.
    (slots : (2 ^ 64 - 1) / config.SLOT_DURATION_MS.toNat + preset.SLOTS_PER_EPOCH.toNat <
      2 ^ 64)
    -- The first bound of the count, on the committees so far, is a premise.
    (soFar : ∀ (state : BeaconState preset fork) (total weight : Gwei)
      (slot epochStart lastSlot : Slot) (participants : Std.TreeSet ValidatorIndex),
      -- The state is the pulled-up state of the head, which gives the balances and the actives.
      ((e.world n).state u).getPulledUpHeadState config head = .ok ⟨fork, state⟩ →
      -- The total active balance of the state is `total`.
      getTotalActiveBalance state = .ok total →
      -- The store's current slot is `slot`.
      ((e.world n).state u).getCurrentSlot config = .ok slot →
      -- The epoch of that slot starts at `epochStart`.
      computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok epochStart →
      -- The slot before the current one is `lastSlot`.
      subChecked slot 1 = .ok lastSlot →
      -- The committees of the epoch so far, read from the head, weigh `weight`.
      ((e.world n).state u).computeCommitteeWeightBetweenSlots config fork head state
          epochStart lastSlot =
        .ok weight →
      -- The members of those committees are `participants`.
      ((e.world n).state u).getCommitteesBetweenSlots config fork head epochStart lastSlot =
        .ok participants →
      -- The Byzantine validators hold at most the threshold share of the active members so far.
      ByzantineStakeAtMost (fun v => balanceAt state v.toNat)
        (Store.activeMembers state participants) J
        config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat 100)
    -- Assume a bound on the head's committees to come; past the least lookahead others may attest.
    (toCome : ∀ (state : BeaconState preset fork) (total : Gwei)
      (slot epochStart epochEnd : Slot) (later : Std.TreeSet ValidatorIndex),
      -- The state is the pulled-up state of the head, which gives the balances and the actives.
      ((e.world n).state u).getPulledUpHeadState config head = .ok ⟨fork, state⟩ →
      -- The total active balance of the state is `total`.
      getTotalActiveBalance state = .ok total →
      -- The store's current slot is `slot`.
      ((e.world n).state u).getCurrentSlot config = .ok slot →
      -- The epoch of that slot starts at `epochStart`.
      computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok epochStart →
      -- The current epoch ends at slot `epochEnd`.
      epochEnd.toNat + 1 = epochStart.toNat + preset.SLOTS_PER_EPOCH.toNat →
      -- The members of the head's committees from the current slot to `epochEnd` are `later`.
      ((e.world n).state u).getCommitteesBetweenSlots config fork head slot epochEnd =
        .ok later →
      -- The honest unslashed members of the committees still to come hold the honest share.
      3 * (100 - config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat) *
          -- That share is of the active stake in those committees.
          (stake (fun v => balanceAt state v.toNat)
              {v ∈ (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset |
                v ∈ later} +
            -- It adds the total's excess over the active stake.
            (total.toNat - stake (fun v => balanceAt state v.toNat)
              (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset)) +
          -- They hold a third of the margin on top of it.
          100 * margin ≤
        -- Only honest unslashed stake in those committees counts.
        300 * stake (fun v => balanceAt state v.toNat)
          {v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset | v ∈ later ∧ v ∈ J}) :
    -- The bounds of the count hold for the caller's reads of the head at event `n`.
    TargetCountBounds (e := e) margin u n head := by
  have forward := e.forwardReachable
    (fun w member => (start w member) ▸ Store.ForwardReachable.anchor anchored) n u caller
  have positive := fit.positive
  apply TargetCountBounds.of_remaining
  intro stateFork state total weight slot epochStart lastSlot participants stateOk totalOk slotOk
    startOk lastOk weightOk participantsOk
  have epochOk : ((e.world n).state u).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset slot) := by
    simp [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure]
  -- No upgrade comes before the store's epoch, so the pulled-up state is at the fork.
  have sameFork : fork = stateFork :=
    (forward.pulledUpHeadState_fork_of_epoch positive (forkWindow _ epochOk) epochOk
      stateOk).symm
  subst stateFork
  refine ⟨soFar state total weight slot epochStart lastSlot participants stateOk totalOk slotOk
    startOk lastOk weightOk participantsOk, ?_⟩
  have parsed := stateOk
  simp only [Store.getPulledUpHeadState, bind_ok_iff] at parsed
  obtain ⟨⟨headFork, headState⟩, headForkedOk, -⟩ := parsed
  have held := Store.forkedBlockState_ok_iff.mp headForkedOk
  -- The store holds every state at its fork.
  have headSame : fork = headFork := (forward.reachable.fork_of_blockState held).symm
  subst headFork
  have headStateOk := Store.blockState_ok_iff.mpr held
  have stateEpoch : getCurrentEpoch state = computeEpochAtSlot preset slot :=
    forward.pulledUpHeadState_epoch positive epochOk stateOk
  have slotNat := computeStartSlotAtEpoch_le_lt (UInt64.lt_iff_toNat_lt.mpr positive) startOk
  -- The epoch starts no later than the current slot, so the next epoch starts below `2^64`.
  have roomNat := slot_add_window_lt_of_le_slotAtTime (mapError_ok_iff.mp slotOk) slotNat.1 slots
  -- The last slot of the epoch.
  let epochEnd : Slot := UInt64.ofNat (epochStart.toNat + preset.SLOTS_PER_EPOCH.toNat - 1)
  have endNat : epochEnd.toNat + 1 = epochStart.toNat + preset.SLOTS_PER_EPOCH.toNat := by
    simp only [epochEnd, UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have endEpoch := computeEpochAtSlot_of_add_one_eq startOk endNat
  -- The head state's registry is within the limit: by its type before Gloas, held from Gloas.
  have within : headState.RegistryWithinLimit := by
    by_cases gloas : .glamsterdam ≤ fork
    · exact registries gloas _ _ (Store.blockState_ok_iff.mp headStateOk)
    · exact BeaconState.registryWithinLimit_of_lt (Nat.lt_of_not_le gloas) headState
  have committeeRoom : (headState.validators.data.size + 1) *
      ((maxCommitteesPerSlot preset fork).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 :=
    fit.committeeRoom within
  -- The committees still to come read, up to the end of the epoch.
  obtain ⟨later, laterOk⟩ := Store.getCommitteesBetweenSlots_exists_of_epoch_le (fork := fork)
    (first := slot) (last := epochEnd) fit held within slotOk (by omega) (by rw [endEpoch])
  -- The bound on the later committees is the bound outside the earlier ones for these reads.
  exact (Store.remaining_stake_bound_iff_committees_to_come (J := J) fit.valid headStateOk
    within committeeRoom startOk lastOk endNat participantsOk laterOk stateOk slotOk stateEpoch
    (near headState _ headStateOk epochOk) total margin).mpr
      (toCome state total slot epochStart epochEnd later stateOk totalOk slotOk startOk endNat
        laterOk)

/-- A latest vote's checkpoint target has been signed by the event that holds the vote. -/
private theorem Execution.exists_attestation_of_latestMessages
    -- The anchor store.
    {anchor : Store preset}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The honest stores start from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The validator `u` is honest.
    {u : ValidatorIndex} (caller : u ∈ J)
    -- An event, a validator and a vote.
    {n : ℕ} {v : ValidatorIndex} {message : ForkedLatestMessage}
    -- At event `n`, the store of `u` holds `message` as the latest vote of `v`.
    (found : ((e.world n).state u).latestMessages[v]? = some message)
    -- A checkpoint.
    {target : Checkpoint}
    -- The checkpoint of the vote's block at the vote's epoch is `target`, in the store of `u`.
    (targetOk : ((e.world n).state u).getCheckpointForBlock fork message.root
      (message.epoch preset) = .ok target) :
    -- Some attestation has the target `target`.
    ∃ attestation : Attestation preset fork, attestation.data.target = target ∧
      -- It is the origin of the vote of `v` in the store of `u`.
      ((e.world n).state u).VoteOrigin config v attestation ∧
      -- The validator `v` signed a vote with that target by the time of event `n`.
      SignsTarget e v target (e.world n).time := by
  obtain ⟨attestation, m, seen, same, signed, origin⟩ :=
    e.exists_signed_origin_of_latestMessages anchored start caller found
  have epoch : message.epoch preset = attestation.data.target.epoch := by
    rw [same, ForkedLatestMessage.epoch_mk]
    unfold getLatestMessageEpoch LatestMessage.ofAttestation
    split
    · exact origin.targetEpoch.symm
    · rfl
  have root : message.root = attestation.data.beaconBlockRoot := by
    rw [same, ForkedLatestMessage.root_mk]; rfl
  rw [epoch, root] at targetOk
  have targetEq : attestation.data.target = target := by
    simpa [Store.getCheckpointForBlock, origin.targetRoot] using targetOk
  exact ⟨attestation, targetEq, origin,
    n, le_rfl, m, e.view_subset_sent n u seen, attestation.data, signed, targetEq⟩

/-- A voter for the target of the head is in the committees that the rule reads. -/
private theorem Execution.mem_window_of_target {anchor : Store preset}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The honest stores start from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The slot of the anchor block is at most the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The minimum seed lookahead is at least one epoch.
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The maximum seed lookahead is at least one epoch.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The head state must be before the mix that the seed of the epoch reads is written again.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 1 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {w : ValidatorIndex}
    -- The validator `w` is honest.
    (honest : w ∈ J) {k : ℕ} {head : ForkChoiceNode}
    {slot first lastSlot : Slot} {participants : Std.TreeSet ValidatorIndex}
    {v : ValidatorIndex} {attestation : Attestation preset fork}
    -- At event `k`, the current slot of the store of `w` is `slot`.
    (slotOk : ((e.world k).state w).getCurrentSlot config = .ok slot)
    -- The current epoch starts at slot `first`.
    (firstOk : computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok first)
    -- The slot before `slot` is `lastSlot`.
    (lastOk : subChecked slot 1 = .ok lastSlot)
    -- The rule reads the committees of the current epoch so far, in the state of the head.
    (windowOk : ((e.world k).state w).getCommitteesBetweenSlots config fork head.root
      first lastSlot =
      .ok participants)
    -- The target is the one of the current epoch, in the chain of the head.
    (targetOk : ((e.world k).state w).getCurrentTarget config fork head.root =
      .ok attestation.data.target)
    -- The attestation is the origin of a vote of `v` in the store of `w`.
    (origin : ((e.world k).state w).VoteOrigin config v attestation)
    -- The next fork, if any, starts after the current epoch.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork,
      (computeEpochAtSlot preset slot).toNat < next.2.toNat)
    -- One of two cases holds, in each of which the target and head states agree on the committees.
    (inReach : (∀ rootBlock : ForkedBeaconBlock preset,
      -- In the first case, the store holds `rootBlock` at the target root.
      ((e.world k).state w).blocks[attestation.data.target.root]? = some rootBlock →
      -- Its epoch is at most one before the current one, so the vote and the head descend from it.
      (computeEpochAtSlot preset slot).toNat ≤
        (computeEpochAtSlot preset rootBlock.slot).toNat + 1) ∨
      -- Or the block of the head is in the current epoch.
      ∀ headBlock : ForkedBeaconBlock preset,
        -- The held head block's slot is at or after `first`, so the target state runs on to it.
        ((e.world k).state w).blocks[head.root]? = some headBlock → first ≤ headBlock.slot) :
    -- The voter is in those committees.
    v ∈ participants := by
  have reached := e.forwardReachableWith
    (fun u member => (start u member) ▸ Store.ForwardReachableWith.anchor anchored) k w honest
  -- The target is the current one, so its epoch is the epoch of the slot.
  obtain ⟨epoch, targetRoot, -, headTarget, targetEq⟩ :=
    Store.getCurrentTarget_eq_ok_iff.mp targetOk
  have epochRead : ((e.world k).state w).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset slot) := by
    simp [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure]
  have targetEpoch := Store.epoch_eq_of_getCurrentTarget epochRead targetOk
  have rootEq : attestation.data.target.root = targetRoot := congrArg Checkpoint.root targetEq
  obtain ⟨_, rootBlock, _, rootFound, _, headDescends⟩ :=
    Store.isAncestor_of_getCheckpointBlock headTarget
  have voteTarget := origin.targetRoot
  rw [rootEq] at voteTarget
  obtain ⟨_, _, _, _, _, voteDescends⟩ := Store.isAncestor_of_getCheckpointBlock voteTarget
  rw [← rootEq] at rootFound headDescends voteDescends
  -- The head has a state, at or before the current slot.
  obtain ⟨headBlock, headBlockFound, -⟩ := Store.slot_le_of_isAncestor rootFound headDescends
  obtain ⟨value, atFork⟩ := reached.reachable.block_of_fork headBlockFound
  obtain ⟨headState, headFound, -, -⟩ :=
    reached.reachable.blockStatesFromParents (atFork ▸ headBlockFound)
  have headLe := reached.forwardReachable.slot_le_of_blockState_of_getCurrentSlot headFound slotOk
  have headCurrent :
      (getCurrentEpoch headState).toNat ≤ (computeEpochAtSlot preset slot).toNat := by
    rw [getCurrentEpoch_toNat]
    exact epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp headLe)
  have voteEpoch :
      computeEpochAtSlot preset attestation.data.slot = computeEpochAtSlot preset slot :=
    origin.targetEpoch.symm.trans targetEpoch
  -- The target state and the state of the head agree on the committees of the vote.
  obtain ⟨targetForked, index, committee, targetFound, below, committeeOk, member⟩ :=
    origin.exists_mem_committee
  -- The target epoch is the current one, so no upgrade comes before it.
  obtain ⟨targetState, rfl⟩ := reached.reachable.checkpointState_of_fork
    (fun next scheduled => targetEpoch ▸ forkWindow next scheduled) targetFound
  have agree : CommitteesKept config (computeEpochAtSlot preset attestation.data.slot) targetState
        headState ∧
      getCommitteeCountPerSlot config headState (computeEpochAtSlot preset attestation.data.slot) =
        getCommitteeCountPerSlot config targetState
          (computeEpochAtSlot preset attestation.data.slot) := by
    rcases inReach with near | atOrAfter
    · exact reached.committeesKept_of_voteOrigin anchorSlot minLookahead maxLookahead (by omega)
        rootFound headDescends origin rfl voteDescends
        (by rw [voteEpoch]; exact near rootBlock rootFound) targetFound headFound
        (by rw [voteEpoch]; omega)
    · -- The state of the target checkpoint runs on to the state of the head.
      have startOk : computeStartSlotAtEpoch preset attestation.data.target.epoch = .ok first := by
        rw [targetEpoch]
        exact firstOk
      have checkpoint : ((e.world k).state w).getCheckpointBlock fork head.root
          attestation.data.target.epoch = .ok attestation.data.target.root := by
        rw [targetEq]
        exact headTarget
      have run := reached.runKept_of_checkpointState anchorSlot checkpoint headBlockFound startOk
        (atOrAfter headBlock headBlockFound) targetFound headFound
      -- The target state is in the epoch of the vote or a later one.
      have targetEpochLe := reached.epoch_le_of_checkpointState targetFound origin.targetEpoch
      exact run.committees_count (by omega) (le_activityFixedEpoch maxLookahead (by omega))
        (by rw [voteEpoch]; omega)
  obtain ⟨kept, count⟩ := agree
  -- The slot of the vote is in the range that the rule reads.
  have low : first ≤ attestation.data.slot := by
    have firstNat := (computeStartSlotAtEpoch_ok_iff.mp firstOk).2
    have divLe := Nat.div_mul_le_self attestation.data.slot.toNat preset.SLOTS_PER_EPOCH.toNat
    change (computeEpochAtSlot preset attestation.data.slot).toNat *
      preset.SLOTS_PER_EPOCH.toNat ≤ attestation.data.slot.toNat at divLe
    rw [voteEpoch] at divLe
    exact UInt64.le_iff_toNat_le.mpr (by omega)
  have high : attestation.data.slot ≤ lastSlot := by
    obtain ⟨current, currentOk, past⟩ := origin.past
    have currentEq := Except.ok.inj (currentOk.symm.trans slotOk)
    subst current
    have lastNat := (subChecked_ok_iff.mp lastOk).2
    have pastNat := UInt64.lt_iff_toNat_lt.mp past
    rw [UInt64.le_iff_toNat_le]
    simp only [UInt64.toNat_one] at lastNat
    omega
  exact Store.mem_getCommitteesBetweenSlots windowOk low high
    headFound (count ▸ below)
    ((kept _ _ rfl).trans committeeOk) member

/-- A voter for the target of the head is in the committees that the rule reads. -/
private theorem Execution.mem_window_of_target_or_stale
    -- The anchor store.
    {anchor : Store preset}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The honest stores start from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The slot of the anchor block is at most the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The minimum seed lookahead is at least one epoch.
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The maximum seed lookahead is at least one epoch.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The ring of mixes is longer than the minimum lookahead plus one epoch.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 1 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Up to `limit`, a head two or more epochs old has each voter for its target in its committees.
    {limit : ℕ} (stale : StaleHeadVotersInWindow (e := e) limit)
    {w : ValidatorIndex}
    -- The validator `w` is honest.
    (honest : w ∈ J) {k : ℕ}
    -- Event `k` is at time `limit` or before.
    (bounded : (e.world k).time ≤ limit)
    -- A head, slots, the members of committees, a voter and its attestation.
    {head : ForkChoiceNode} {slot first lastSlot : Slot}
    {participants : Std.TreeSet ValidatorIndex} {v : ValidatorIndex}
    {attestation : Attestation preset fork}
    -- At event `k`, the store of `w` has the head `head`.
    (headOk : ((e.world k).state w).getHead config fork = .ok head)
    -- Its current slot is `slot`.
    (slotOk : ((e.world k).state w).getCurrentSlot config = .ok slot)
    -- The current epoch starts at slot `first`.
    (firstOk : computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok first)
    -- The slot before `slot` is `lastSlot`.
    (lastOk : subChecked slot 1 = .ok lastSlot)
    -- The rule reads the committees of the current epoch so far, in the state of the head.
    (windowOk : ((e.world k).state w).getCommitteesBetweenSlots config fork head.root
      first lastSlot =
      .ok participants)
    -- The target of the attestation is the one of the current epoch, in the chain of the head.
    (targetOk : ((e.world k).state w).getCurrentTarget config fork head.root =
      .ok attestation.data.target)
    -- The attestation is the origin of a vote of `v` in the store of `w`.
    (origin : ((e.world k).state w).VoteOrigin config v attestation)
    -- The next fork, if any, starts after the current epoch.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork,
      (computeEpochAtSlot preset slot).toNat < next.2.toNat) :
    -- The voter is in those committees.
    v ∈ participants := by
  -- For a head with a block in the current epoch, the membership is proved.
  by_cases atOrAfter : ∀ headBlock : ForkedBeaconBlock preset,
      ((e.world k).state w).blocks[head.root]? = some headBlock → first ≤ headBlock.slot
  · exact Execution.mem_window_of_target anchored start anchorSlot minLookahead
      maxLookahead ring honest slotOk firstOk lastOk windowOk targetOk origin forkWindow
      (.inr atOrAfter)
  -- The block of the head is before the start of the epoch, so it is the block of the target.
  obtain ⟨headBlock, headFound, below⟩ : ∃ headBlock : ForkedBeaconBlock preset,
      ((e.world k).state w).blocks[head.root]? = some headBlock ∧ headBlock.slot < first := by
    simp only [not_forall] at atOrAfter
    obtain ⟨headBlock, found, not_le⟩ := atOrAfter
    exact ⟨headBlock, found, UInt64.not_le.mp not_le⟩
  obtain ⟨epoch, targetRoot, epochOk, headTarget, targetEq⟩ :=
    Store.getCurrentTarget_eq_ok_iff.mp targetOk
  have epochEq : epoch = computeEpochAtSlot preset slot :=
    Store.getCurrentStoreEpoch_eq slotOk epochOk
  have rootIsHead : attestation.data.target.root = head.root := by
    rw [targetEq]
    simp only [Store.getCheckpointBlock, bind_ok_iff, mapError_ok_iff, pure, Except.pure,
      Except.ok.injEq] at headTarget
    obtain ⟨boundary, boundaryOk, ancestor, walk, rooted⟩ := headTarget
    rw [epochEq, firstOk, Except.ok.injEq] at boundaryOk
    subst boundaryOk
    rw [Store.getAncestor_of_le (node := ⟨head.root, .pending⟩) headFound (UInt64.le_of_lt below),
      Except.ok.injEq] at walk
    subst walk
    exact rooted.symm
  -- For a head with a block at most one epoch back, the membership is proved too.
  by_cases near : (computeEpochAtSlot preset slot).toNat ≤
      (computeEpochAtSlot preset headBlock.slot).toNat + 1
  · refine Execution.mem_window_of_target anchored start anchorSlot minLookahead
      maxLookahead ring honest slotOk firstOk lastOk windowOk targetOk origin forkWindow
      (.inl ?_)
    intro rootBlock found
    rw [rootIsHead, headFound, Option.some.injEq] at found
    subst found
    exact near
  -- A head two or more epochs back is stale, and the premise on stale heads gives the membership.
  · exact stale w honest k bounded head headBlock slot first lastSlot participants v attestation
      headOk headFound slotOk firstOk below (by omega) lastOk windowOk targetOk origin

/-- Honest validators hold the count that the rule makes for the target, with a margin. -/
theorem Execution.honestTargetVotes_of_byzantineStakeAtMost [DecidablePred (· ∈ J)]
    {anchor : Store preset}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The honest stores start from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The slot of the anchor block is at most the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor state keeps the invariant, which with aligned maxima aligns the head's balances.
    (sound : Invariant anchorState)
    -- The preset's maximum balances are aligned, a preset fact proved for mainnet and minimal.
    (maxAligned : MaxEffectiveBalancesAligned preset)
    -- A slot lasts at least one millisecond.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The minimum seed lookahead is at least one epoch.
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The maximum seed lookahead is at least one epoch.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The ring of mixes is longer than the minimum lookahead plus one epoch.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 1 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Heads whose block is at least two epochs before the current epoch get this premise.
    {limit : ℕ} (stale : StaleHeadVotersInWindow (e := e) limit)
    -- The effective balance increment is a multiple of 100.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    {margin : ℕ} {u : ValidatorIndex}
    -- The caller `u` is honest.
    (caller : u ∈ J) {n : ℕ}
    -- Event `n` is at time `limit` or before.
    (bounded : (e.world n).time ≤ limit)
    {head : Root}
    -- At event `n`, the store of `u` has a head whose root is `head`.
    (headOk : ∃ node, ((e.world n).state u).getHead config fork = .ok node ∧ node.root = head)
    -- The count's bounds hold: Byzantine stake so far, and the honest share to come plus margin.
    (bounds : TargetCountBounds (e := e) margin u n head)
    -- The epochs of the honest stores stay within a horizon.
    {horizon : Epoch} (epochs : HonestStoreEpochsBounded (e := e) horizon limit)
    -- The next fork, if any, starts after the horizon.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat) :
    -- Three times the honest voters' stake covers three times the rule's count, plus the margin.
    HonestTargetVotes e margin u n head := by
  classical
  intro stateFork state support target slot epochStart lastSlot participants stateOk supportOk
    targetOk slotOk startOk lastOk participantsOk
  -- The current epoch is within the horizon, which is before the next fork.
  have slotWindow : ∀ next ∈ config.nextConsensusFork fork,
      (computeEpochAtSlot preset slot).toNat < next.2.toNat := by
    intro next scheduled
    have epochOk : ((e.world n).state u).getCurrentStoreEpoch config =
        .ok (computeEpochAtSlot preset slot) := by
      simp [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure]
    have := UInt64.le_iff_toNat_le.mp (epochs u caller n _ bounded epochOk)
    have := forkWindow next scheduled
    omega
  obtain ⟨node, headRead, rfl⟩ := headOk
  obtain ⟨total, soFar, epochStart', lastSlot', score, adversary, totalOk, startOk', lastOk',
    soFarOk, scoreOk, adversaryOk, supportEq⟩ :=
    Store.computeHonestFfgSupportForCurrentTarget_eq stateOk slotOk supportOk
  obtain rfl := Except.ok.inj (startOk'.symm.trans startOk)
  obtain rfl := Except.ok.inj (lastOk'.symm.trans lastOk)
  obtain ⟨byzantine, remaining⟩ := bounds stateFork state total soFar slot epochStart' lastSlot'
    participants stateOk totalOk slotOk startOk lastOk soFarOk participantsOk
  have aligned :=
      (e.reachable (fun w honest => (start w honest) ▸ Store.ReachableAt.anchor anchored)
    n u caller).getPulledUpHeadState_aligned sound maxAligned stateOk
  have dishonest : ∀ v ∈ ((e.world n).state u).equivocatingIndices, v ∉ J :=
    e.equivocatingIndices_honest slots (fun w honest v member => by
      rw [start w honest, Store.getForkchoiceStore_equivocatingIndices anchored] at member
      simp at member) n caller
  obtain ⟨counted, countedOk, _, scoreEq⟩ :=
    Store.getCurrentTargetScore_eq_stake stateOk targetOk totalOk scoreOk
  let scored := counted.toFinset.filter fun index => (match
      ((e.world n).state u).latestMessages[index]? with
    | none => false
    | some message => decide (index ∉ ((e.world n).state u).equivocatingIndices ∧
        (((e.world n).state u).getCheckpointForBlock fork message.root
          (message.epoch preset)).toOption = some target)) = true
  let outside := {v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset |
    v ∉ participants ∧ v ∈ J}
  let honest := scored.filter (· ∈ J)
  have totalRead := totalOk
  simp only [getTotalActiveBalance, bind_ok_iff] at totalRead
  obtain ⟨active, activeOk, _⟩ := totalRead
  have activeEq := getActiveValidatorIndicesChecked_ok activeOk
  have countedActive : ∀ v ∈ counted,
      v ∈ (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset := by
    intro v member
    exact List.mem_toFinset.mpr (mem_of_filterM_ok countedOk member)
  have countedFound : ∀ v ∈ counted, ∃ validator,
      state.validators.data[v.toNat]? = some validator ∧
      isActiveValidator validator (getCurrentEpoch state) = true := by
    intro v member
    apply (mem_iff_of_getActiveValidatorIndicesChecked_ok activeOk).mp
    rw [activeEq]
    exact mem_of_filterM_ok countedOk member
  have scoredMessage : ∀ v ∈ scored, ∃ message,
      ((e.world n).state u).latestMessages[v]? = some message ∧
      v ∉ ((e.world n).state u).equivocatingIndices ∧
      ((e.world n).state u).getCheckpointForBlock fork message.root
        (message.epoch preset) = .ok target := by
    intro v member
    have test := (Finset.mem_filter.mp member).2
    cases found : ((e.world n).state u).latestMessages[v]? with
    | none => simp [found] at test
    | some message =>
      simp only [found, decide_eq_true_eq] at test
      refine ⟨message, rfl, test.1, ?_⟩
      cases read : ((e.world n).state u).getCheckpointForBlock fork message.root
          (message.epoch preset) with
      | error error => simp [read, Except.toOption] at test
      | ok checkpoint =>
        have eq : checkpoint = target := by simpa [read, Except.toOption] using test.2
        exact congrArg Except.ok eq
  -- Each scored voter is in the committees that the rule reads, since it voted for the target.
  have scoredIn : scored ⊆ Store.activeMembers state participants := by
    intro v member
    obtain ⟨message, latest, _, checkpointOk⟩ := scoredMessage v member
    obtain ⟨attestation, targetEq, origin, _⟩ :=
      Execution.exists_attestation_of_latestMessages anchored start caller latest checkpointOk
    have currentTarget : ((e.world n).state u).getCurrentTarget config fork node.root =
        .ok attestation.data.target := by
      rw [targetEq]
      exact targetOk
    exact Store.mem_activeMembers.mpr
      ⟨Execution.mem_window_of_target_or_stale anchored start anchorSlot minLookahead
        maxLookahead ring stale caller bounded headRead slotOk startOk lastOk participantsOk
        currentTarget origin slotWindow,
        countedFound v (List.mem_toFinset.mp (Finset.mem_filter.mp member).1)⟩
  -- The Byzantine cap covers counted Byzantine voters and the disjoint known equivocators.
  obtain ⟨weight, equivocation, weightOk, equivocationOk⟩ :=
    Store.computeAdversarialWeight_eq_ok adversaryOk
  obtain ⟨readMembers, readMembersOk, equivocationEq⟩ :=
    Store.exists_stake_equivocatorsOf_of_getEquivocationScore equivocationOk
  have readMembersEq := Except.ok.inj
    (readMembersOk.symm.trans participantsOk)
  subst readMembers
  have cap := Store.threshold_mul_stake_le_of_computeAdversarialWeight weightOk equivocationOk
    adversaryOk (Store.stake_le_computeCommitteeWeightBetweenSlots participantsOk weightOk
      fun _ member => Store.mem_activeMembers.mp member)
      (fun _ _ => Nat.mod_eq_zero_of_dvd
        (dvd_balanceAt_of_aligned aligned (Nat.dvd_of_mod_eq_zero increment) _))
  have badIn : scored.filter (· ∉ J) ∪ ((e.world n).state u).equivocatorsOf state participants ⊆
      (Store.activeMembers state participants).filter (· ∉ J) := by
    intro v member
    rcases Finset.mem_union.mp member with member | member
    · exact Finset.mem_filter.mpr ⟨scoredIn (Finset.mem_filter.mp member).1,
        (Finset.mem_filter.mp member).2⟩
    · have parts := Finset.mem_filter.mp member
      exact Finset.mem_filter.mpr ⟨parts.1, dishonest v parts.2⟩
  have apart : Disjoint (scored.filter (· ∉ J))
      (((e.world n).state u).equivocatorsOf state participants) := by
    apply Finset.disjoint_left.mpr
    intro v member equiv
    exact (scoredMessage v (Finset.mem_filter.mp member).1).choose_spec.2.1
      (Finset.mem_filter.mp equiv).2
  have badBound := stake_mono (w := fun v => balanceAt state v.toNat) badIn
  rw [stake, Finset.sum_union apart, ← stake, ← stake, equivocationEq] at badBound
  have badLe : stake (fun v => balanceAt state v.toNat) (scored.filter (· ∉ J)) ≤
      adversary.toNat := by
    have byzantineBound := byzantine.2
    nlinarith
  have splitStake : stake (fun v => balanceAt state v.toNat) honest +
      stake (fun v => balanceAt state v.toNat) (scored.filter (· ∉ J)) =
      stake (fun v => balanceAt state v.toNat) scored :=
    Finset.sum_filter_add_sum_filter_not scored (· ∈ J) _
  -- A scored voter is in the committees, so no honest scored voter is outside them.
  have disjoint : Disjoint honest outside := by
    apply Finset.disjoint_left.mpr
    intro v member other
    exact (Finset.mem_filter.mp other).2.1
      (Store.mem_activeMembers.mp (scoredIn (Finset.mem_filter.mp member).1)).1
  refine ⟨honest ∪ outside, ?_, ?_⟩
  · intro v member
    rcases Finset.mem_union.mp member with member | member
    · obtain ⟨scoredMem, honestMem⟩ := Finset.mem_filter.mp member
      obtain ⟨message, latest, _, checkpointOk⟩ := scoredMessage v scoredMem
      obtain ⟨_, _, _, signs⟩ :=
        Execution.exists_attestation_of_latestMessages anchored start caller latest checkpointOk
      exact ⟨honestMem, countedActive v
        (List.mem_toFinset.mp (Finset.mem_filter.mp scoredMem).1), Or.inl signs⟩
    · obtain ⟨listed, absent, honest⟩ := Finset.mem_filter.mp member
      exact ⟨honest, List.mem_toFinset.mpr
        (mem_getActiveValidatorIndices_of_mem_unslashedActiveBalances
          (List.mem_toFinset.mp listed)), Or.inr absent⟩
  · have unionStake : stake (fun v => balanceAt state v.toNat) (honest ∪ outside) =
        stake (fun v => balanceAt state v.toNat) honest +
        stake (fun v => balanceAt state v.toNat) outside := Finset.sum_union disjoint
    change score.toNat = stake (fun v => balanceAt state v.toNat) scored at scoreEq
    rw [unionStake, supportEq]
    change 3 * _ + margin ≤ 3 * stake _ outside at remaining
    omega

end Models.Network

end EthLib.Consensus
