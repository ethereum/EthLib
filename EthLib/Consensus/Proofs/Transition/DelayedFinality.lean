module

public import EthLib.Consensus.Proofs.Transition.IncludedJustification
import EthLib.Consensus.Proofs.Preset
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.EpochReads
import EthLib.Consensus.Proofs.Transition.HistoryRun

/-!
# Proofs: finality when votes for the second epoch arrive in the third

A vote from the last slot of an epoch can only be included in the following epoch.

From Deneb, [EIP-7045] allows any vote to be included through the end of the following epoch.

By [Gasper, §8.5], the third epoch finalizes the first unless both later epochs reach quorum.

[EIP-7045]: https://eips.ethereum.org/EIPS/eip-7045#extended-max-inclusion-slot
[Gasper, §8.5]: https://arxiv.org/pdf/2003.03052v3#page=28
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {fork : Fork}

/-- The current target balance reaches two thirds of the active one, each at least one increment. -/
def CurrentTargetQuorum (state : BeaconState preset fork) : Prop :=
  ∃ (indices : List ValidatorIndex) (total balance : Gwei),
    targetIndices state (getCurrentEpoch state) = .ok indices ∧
    getTotalActiveBalance state = .ok total ∧
    getTotalBalance state indices = .ok balance ∧
    2 * total.toNat ≤ 3 * balance.toNat

/-- The slot step weighs the target votes and balances of the state before caching roots. -/
private theorem weighing_step {x y : ForkedBeaconState preset}
    -- The step succeeds.
    (step : advanceSlotAcross config checks x = .ok y)
    -- The slot is the last of its epoch.
    (lastSlot : (x.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- The epoch is past the genesis exceptions.
    (late : GENESIS_EPOCH + 1 < getCurrentEpoch x.state)
    -- The fork is Altair or later, so caching roots keeps the participation flags.
    (altair : .altair ≤ x.fork) :
    -- The step caches roots, then weighs three balances.
    ∃ (writes : SlotWrites preset x.fork) (justified : BeaconState preset x.fork)
        (indices : List ValidatorIndex) (total previous current : Gwei),
      processSlot x.state = .ok (writes.apply x.state) ∧
      weighJustificationAndFinalization (writes.apply x.state) total previous current =
        .ok justified ∧
      -- It compares the previous target balance with the current active balance.
      targetIndices x.state (getPreviousEpoch x.state) = .ok indices ∧
      getTotalActiveBalance x.state = .ok total ∧
      getTotalBalance x.state indices = .ok previous ∧
      -- The current test uses the entire set of current target voters.
      (CurrentTargetQuorum x.state ↔ 2 * total.toNat ≤ 3 * current.toNat) ∧
      -- The rest of the step keeps the three checkpoints and the bits.
      y.state.previousJustifiedCheckpoint = justified.previousJustifiedCheckpoint ∧
      y.state.currentJustifiedCheckpoint = justified.currentJustifiedCheckpoint ∧
      y.state.justificationBits = justified.justificationBits ∧
      y.state.finalizedCheckpoint = justified.finalizedCheckpoint := by
  obtain ⟨cached, justified, cachedOk, computed, -, kept⟩ :=
    advanceSlotAcross_justification_steps step lastSlot
  obtain ⟨writes, rfl⟩ := processSlot_ok cachedOk
  rcases processJustificationAndFinalization_reads computed with ⟨early, -⟩ | ⟨-, indices,
    voters, total, previous, current, prevOk, currOk, totalOk, previousOk, currentOk, weighed⟩
  · exact absurd early (UInt64.not_le.mpr late)
  have targets : targetIndices (writes.apply x.state) = targetIndices x.state := by
    funext epoch
    unfold targetIndices
    simp only [altair, ↓reduceDIte]
    rfl
  rw [targets] at prevOk currOk
  refine ⟨writes, justified, indices, total, previous, current, cachedOk, weighed, prevOk,
    totalOk, previousOk, ?_, kept⟩
  change targetIndices x.state (getCurrentEpoch x.state) = .ok voters at currOk
  change getTotalActiveBalance x.state = .ok total at totalOk
  change getTotalBalance x.state voters = .ok current at currentOk
  simp [CurrentTargetQuorum, currOk, totalOk, currentOk]

/-- The checked products give the inclusive two-thirds test on natural numbers. -/
private theorem threshold_le_iff {total target threshold weight : Gwei}
    (thresholdOk : mulChecked total 2 = .ok threshold)
    (weightOk : mulChecked target 3 = .ok weight) :
    threshold ≤ weight ↔ 2 * total.toNat ≤ 3 * target.toNat := by
  rw [UInt64.le_iff_toNat_le, (mulChecked_ok_iff.mp thresholdOk).2,
    (mulChecked_ok_iff.mp weightOk).2]
  simp [Nat.mul_comm]

variable {state after : BeaconState preset fork}

/-- Only a current quorum can replace the checkpoint justified one epoch ago. -/
private theorem middle_weighing {total previous current : Gwei}
    -- The second epoch ends with a successful weighing.
    (weighed : weighJustificationAndFinalization state total previous current = .ok after)
    -- The first epoch passed its own test.
    (bit : state.justificationBits.bits[0] = true)
    -- The state still reads the root of that checkpoint.
    (root : getBlockRoot state (getPreviousEpoch state) = .ok state.currentJustifiedCheckpoint.root)
    -- The checkpoint belongs to the previous epoch.
    (epoch : state.currentJustifiedCheckpoint.epoch = getPreviousEpoch state)
    {nextRoot : Root}
    -- The state reads the root of the second epoch.
    (read : getBlockRoot state (getCurrentEpoch state) = .ok nextRoot) :
    -- The first epoch keeps its bit even if it fails the new test.
    after.justificationBits.bits[1] = true ∧
      -- A quorum for the second epoch replaces the checkpoint with its own.
      after.currentJustifiedCheckpoint = if 2 * total.toNat ≤ 3 * current.toNat then
        { epoch := getCurrentEpoch state, root := nextRoot }
      else state.currentJustifiedCheckpoint := by
  simp only [weighJustificationAndFinalization, bind_ok_iff, liftAccessor_ok, liftArith,
    mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at weighed
  obtain ⟨_, _, threshold, thresholdOk, first, firstOk, currentWeight,
    currentOk, second, secondOk, _, _, _, _, _, _, _, _, rfl⟩ := weighed
  refine ⟨by simp [shiftJustificationBits, bit], ?_⟩
  -- Justifying the previous epoch again writes back the same root.
  have same : first = state.currentJustifiedCheckpoint := by
    rcases justifyCheckpoint_ok firstOk with ⟨-, firstEpoch, firstRoot⟩ | ⟨-, same⟩
    · rw [root, Except.ok.injEq] at firstRoot
      cases first
      simp only at firstEpoch firstRoot
      rw [firstEpoch, ← epoch, ← firstRoot]
    · exact same
  have test := threshold_le_iff thresholdOk currentOk
  simp only [← test]
  by_cases passed : threshold ≤ currentWeight
  · simp [justifyCheckpoint, passed, read, liftAccessor, Except.mapError, bind, Except.bind,
      pure, Except.pure] at secondOk
    simp [passed, ← secondOk]
  · simp [justifyCheckpoint, passed, pure, Except.pure] at secondOk
    simp [passed, ← secondOk, same]

/-- When case 2 applies, only case 4 can finalize a newer checkpoint. -/
private theorem last_weighing {total previous current : Gwei}
    -- The third epoch ends with a successful weighing.
    (weighed : weighJustificationAndFinalization state total previous current = .ok after)
    -- The first epoch still has its bit.
    (bit : state.justificationBits.bits[1] = true)
    -- The old previous justified checkpoint is two epochs back.
    (gap : state.previousJustifiedCheckpoint.epoch.toNat + 2 = (getCurrentEpoch state).toNat)
    -- The old current justified checkpoint is either the same or one epoch newer.
    (recent : state.currentJustifiedCheckpoint = state.previousJustifiedCheckpoint ∨
      state.currentJustifiedCheckpoint.epoch.toNat + 1 = (getCurrentEpoch state).toNat)
    -- The votes for the second epoch now reach quorum.
    (quorum : 2 * total.toNat ≤ 3 * previous.toNat) :
    -- Case 3 or 4 selects the old current checkpoint with a current quorum, case 2 otherwise.
    after.finalizedCheckpoint = if 2 * total.toNat ≤ 3 * current.toNat then
      state.currentJustifiedCheckpoint else state.previousJustifiedCheckpoint := by
  simp only [weighJustificationAndFinalization, bind_ok_iff, liftAccessor_ok, liftArith,
    mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at weighed
  obtain ⟨previousWeight, previousOk, threshold, thresholdOk, _, _, currentWeight, currentOk,
    _, _, _, _, b, bOk, c, cOk, d, dOk, rfl⟩ := weighed
  have passed := (threshold_le_iff thresholdOk previousOk).mpr quorum
  have test := threshold_le_iff thresholdOk currentOk
  -- A sum equal to the current epoch fits in 64 bits.
  have fires {source offset : Epoch} {result : Bool}
      (computed : finalizes true source offset (getCurrentEpoch state) = .ok result)
      (distance : source.toNat + offset.toNat = (getCurrentEpoch state).toNat) :
      result = true := by
    have sumOk : addChecked source offset = .ok (getCurrentEpoch state) :=
      addChecked_ok_iff.mpr ⟨by rw [distance]; exact (getCurrentEpoch state).toNat_lt,
        distance.symm⟩
    simpa [finalizes, liftArith, sumOk, pure, Except.pure, Except.mapError, liftAccessor,
      bind, Except.bind] using computed.symm
  -- Bits 1 and 2 now record the second and first epochs, so case 2 applies.
  simp [passed, shiftJustificationBits, bit] at bOk cOk dOk
  have caseTwo := fires bOk (by simpa using gap)
  simp only [← test]
  by_cases now : threshold ≤ currentWeight
  · rcases recent with same | newer
    · -- Case 3 can only select the checkpoint that case 2 already selected.
      simp [now] at cOk
      have caseThree := fires cOk (by simpa [same] using gap)
      simp [now, caseThree]
    · -- Case 4 selects the newer checkpoint.
      simp [now] at dOk
      have caseFour := fires dOk (by simpa using newer)
      simp [now, caseFour]
  · -- Without bit 0 neither of the last two rules applies.
    simp [now, finalizes, pure, Except.pure] at cOk dOk
    simp [now, caseTwo, cOk, dOk]

/-- A run keeps a readable epoch root until the end of the following epoch. -/
private theorem Run.keeps_recent_root {x y : ForkedBeaconState preset}
    -- The two states belong to one run.
    (run : Run config checks x y)
    -- The history stores at least two epochs of roots.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    {epoch : Epoch}
    -- The last state is at most one epoch past the target.
    (recent : (getCurrentEpoch y.state).toNat ≤ epoch.toNat + 1) {root : Root}
    -- The first state can read the target root.
    (read : getBlockRoot x.state epoch = .ok root) :
    -- The last state reads that same root.
    getBlockRoot y.state epoch = .ok root := by
  obtain ⟨start, startOk, recorded⟩ := getBlockRoot_ok_iff.mp read
  obtain ⟨before, fits, -, entry⟩ := getBlockRootAtSlot_ok_iff.mp recorded
  -- The final slot precedes the start of the second epoch after the target.
  have within : y.state.slot.toNat ≤ start.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
    rw [(mulChecked_ok_iff.mp startOk).2]
    exact (slot_lt_epoch_add_historical_of_le preset.slotsPerEpoch_toNat_pos 1 window recent).le
  -- The first read gives the overflow bound and the run keeps the entry for this slot.
  have kept := run.blockRoots_of_lt (UInt64.lt_iff_toNat_lt.mpr before) within
  exact getBlockRoot_ok_iff.mpr ⟨start, startOk, getBlockRootAtSlot_ok_iff.mpr
    ⟨before.trans_le (slot_le_of_chainSteps run.chainSteps), fits, within, kept.trans entry⟩⟩

/-- Voters whose target votes the run includes are among the previous target voters. -/
private theorem Run.counted_previous {first last : ForkedBeaconState preset}
    -- The seed lookahead leaves room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The run starts at Altair or later.
    (run : Run config checks first last) (altair : .altair ≤ first.fork)
    -- The target is one epoch back.
    {epoch : Epoch} (next : (getCurrentEpoch last.state).toNat = epoch.toNat + 1)
    -- The last state reads its root.
    {root : Root} (read : getBlockRoot last.state epoch = .ok root)
    {voters : Finset ValidatorIndex}
    -- Each voter has a vote for this root in the run.
    (included : ∀ v ∈ voters, run.IncludesTargetVote { epoch, root } v)
    -- No voter is slashed at the end of the run.
    (unslashed : ∀ v ∈ voters,
      (last.state.validators.data[v.toNat]?).map (·.slashed) = some false)
    {indices : List ValidatorIndex}
    -- The previous target indices are those that justification reads.
    (computed : targetIndices last.state (getPreviousEpoch last.state) = .ok indices) :
    -- Those indices include all the voters.
    voters ⊆ indices.toFinset := by
  have prev : epoch = getPreviousEpoch last.state := by
    apply UInt64.toNat_inj.mp
    rw [getPreviousEpoch_toNat, next]
    omega
  subst epoch
  have differ : getPreviousEpoch last.state ≠ getCurrentEpoch last.state := by
    intro eq
    rw [eq] at next
    omega
  have late : .altair ≤ last.fork := Nat.le_trans altair (fork_le_of_chainSteps run.chainSteps)
  have readFlags : getUnslashedParticipatingIndices last.state late TIMELY_TARGET_FLAG_INDEX
      (getPreviousEpoch last.state) = .ok indices := by
    unfold targetIndices at computed
    rw [dite_eq_left late] at computed
    exact liftAccessor_ok.mp computed
  intro voter member
  obtain ⟨active, flagged⟩ := run.targetFlag_of_included_across_forks apart altair
    next.le read (included voter member)
  rw [beq_eq_false_iff_ne.mpr differ] at flagged
  obtain ⟨flags, found, set⟩ := flagged
  obtain ⟨validator, ok, clean⟩ := Option.map_eq_some_iff.mp (unslashed voter member)
  exact List.mem_toFinset.mpr (mem_getUnslashedParticipatingIndices_of_recent_flag false
    readFlags differ active (getValidator_eq_ok_iff.mpr ok) clean found set)

open scoped Classical in
/-- The second step keeps the first checkpoint and records whether the second replaces it. -/
private theorem middle_step {x y : ForkedBeaconState preset}
    -- The step advances to the third epoch.
    (step : advanceSlotAcross config checks x = .ok y)
    -- The step starts at the last slot.
    (lastSlot : (x.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- Justification runs and uses participation flags.
    (late : GENESIS_EPOCH + 1 < getCurrentEpoch x.state) (altair : .altair ≤ x.fork)
    -- Both roots are still in the history.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The previous root agrees with the current justified checkpoint.
    (read : getBlockRoot x.state (getPreviousEpoch x.state) =
      .ok x.state.currentJustifiedCheckpoint.root)
    -- The current root belongs to the second epoch.
    {nextRoot : Root} (nextRead : getBlockRoot x.state (getCurrentEpoch x.state) = .ok nextRoot)
    -- The first epoch was justified at its own end.
    (bit : x.state.justificationBits.bits[0] = true)
    -- That checkpoint is now one epoch back.
    (epoch : x.state.currentJustifiedCheckpoint.epoch = getPreviousEpoch x.state) :
    -- The previous checkpoint is now the first one and bit 1 is set.
    y.state.previousJustifiedCheckpoint = x.state.currentJustifiedCheckpoint ∧
      y.state.justificationBits.bits[1] = true ∧
      -- The second epoch takes the current checkpoint exactly when it reaches quorum.
      y.state.currentJustifiedCheckpoint = if CurrentTargetQuorum x.state then
        { epoch := getCurrentEpoch x.state, root := nextRoot }
      else x.state.currentJustifiedCheckpoint := by
  obtain ⟨writes, justified, _, _, _, _, cached, weighed, -, -, -, test, prev, curr, bits, -⟩ :=
    weighing_step step lastSlot late altair
  have keep {e : Epoch} (near : (getCurrentEpoch x.state).toNat ≤ e.toNat + 1) :=
    getBlockRoot_processSlot cached
      (slot_lt_epoch_add_historical_of_le preset.slotsPerEpoch_toNat_pos 1 window near)
  have near : (getCurrentEpoch x.state).toNat ≤ (getPreviousEpoch x.state).toNat + 1 := by
    rw [getPreviousEpoch_toNat]
    omega
  have prevRead := (keep near).trans read
  have currRead := (keep (Nat.le_succ _)).trans nextRead
  obtain ⟨shifted, checkpoint⟩ := middle_weighing weighed bit prevRead epoch currRead
  rw [prev, (weighJustificationAndFinalization_checkpoints weighed).1, bits, curr]
  refine ⟨rfl, shifted, ?_⟩
  simp only [test]
  exact checkpoint

section DelayedFinality
open scoped Classical

variable
    {first last midFirst mid thirdFirst third after : ForkedBeaconState preset}
    -- The history holds the roots of two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The seed lookahead leaves room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The first run goes from `first` to `last`, and `last` is in Altair or a later fork.
    (run : Run config checks first last) (altair : .altair ≤ last.fork)
    -- It stays in one epoch.
    (sameEpoch : getCurrentEpoch first.state = getCurrentEpoch last.state)
    -- It ends at the last slot of that epoch.
    (lastSlot : (last.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- That epoch is past the first two.
    (late : GENESIS_EPOCH + 1 < getCurrentEpoch last.state)
    -- Its last state reads `root` as the block root of its epoch.
    {root : Root} (rootOk : getBlockRoot last.state (getCurrentEpoch last.state) = .ok root)
    {voters : Finset ValidatorIndex}
    -- Its blocks include a vote of each voter for that epoch at `root`.
    (included :
      ∀ v ∈ voters, run.IncludesTargetVote { epoch := getCurrentEpoch last.state, root } v)
    -- No voter is slashed at its last state.
    (unslashed : ∀ v ∈ voters,
      (last.state.validators.data[v.toNat]?).map (·.slashed) = some false)
    -- The voters hold two thirds of the active stake of the epoch, with effective balances.
    (quorum : 2 * stake (fun index => balanceAt last.state index.toNat)
        (getActiveValidatorIndices last.state (getCurrentEpoch last.state)).toFinset ≤
      3 * stake (fun index => balanceAt last.state index.toNat) voters)
    -- The slot step at its last slot starts the next epoch.
    (advanced : advanceSlotAcross config checks last = .ok midFirst)
    -- The second run starts immediately after that step.
    (middle : Run config checks midFirst mid)
    -- It stays in one epoch.
    (midSame : getCurrentEpoch midFirst.state = getCurrentEpoch mid.state)
    -- It ends at the last slot of the second epoch.
    (midSlot : (mid.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- Its last state reads the root of the second epoch.
    {nextRoot : Root} (nextRootOk : getBlockRoot mid.state (getCurrentEpoch mid.state) =
      .ok nextRoot)
    -- The next step starts the third epoch.
    (midStep : advanceSlotAcross config checks mid = .ok thirdFirst)
    -- The third run starts immediately after that step.
    (tail : Run config checks thirdFirst third)
    -- It stays in the third epoch.
    (thirdSame : getCurrentEpoch thirdFirst.state = getCurrentEpoch third.state)
    -- It ends at the last slot of that epoch.
    (thirdSlot : (third.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- Only the specialization below requires both runs to stay on one fork.
    (sameFork : third.fork = midFirst.fork)
    {nextVoters : Finset ValidatorIndex}
    -- For each voter, a block in either epoch includes a vote for the second checkpoint.
    (delayed : ∀ v ∈ nextVoters, ((middle.snoc (.slot midStep)).append tail).IncludesTargetVote
      { epoch := getCurrentEpoch mid.state, root := nextRoot } v)
    -- The voters are unslashed at the end of the third epoch.
    (clean : ∀ v ∈ nextVoters,
      (third.state.validators.data[v.toNat]?).map (·.slashed) = some false)
    -- Their effective balances then cover at least two thirds of the third epoch's active balance.
    (enough : 2 * stake (fun index => balanceAt third.state index.toNat)
        (getActiveValidatorIndices third.state (getCurrentEpoch third.state)).toFinset ≤
      3 * stake (fun index => balanceAt third.state index.toNat) nextVoters)
    -- The third epoch ends successfully.
    (thirdStep : advanceSlotAcross config checks third = .ok after)

include window apart run altair sameEpoch lastSlot late rootOk included unslashed quorum
  advanced middle midSame midSlot nextRootOk midStep tail thirdSame thirdSlot delayed clean enough
  thirdStep

/-- Across upgrades, the first checkpoint is final unless both later epochs reach quorum. -/
theorem Run.finalized_of_delayed_included_across_forks :
    -- Only two current quorums in the last two epochs can advance finality to the second root.
    after.state.finalizedCheckpoint =
      if CurrentTargetQuorum mid.state ∧ CurrentTargetQuorum third.state then
        { epoch := getCurrentEpoch mid.state, root := nextRoot }
      else { epoch := getCurrentEpoch last.state, root } := by
  have second : (getCurrentEpoch mid.state).toNat = (getCurrentEpoch last.state).toNat + 1 := by
    rw [← midSame]
    exact advanceSlotAcross_epoch_of_lastSlot advanced lastSlot
  have finalEpoch :
      (getCurrentEpoch third.state).toNat = (getCurrentEpoch mid.state).toNat + 1 := by
    rw [← thirdSame]
    exact advanceSlotAcross_epoch_of_lastSlot midStep midSlot
  have toMid := (Run.nil.snoc (Step.slot advanced)).append middle
  have toThird := (Run.nil.snoc (Step.slot midStep)).append tail
  have midAltair := Nat.le_trans altair (fork_le_of_chainSteps toMid.chainSteps)
  have thirdAltair := Nat.le_trans midAltair (fork_le_of_chainSteps toThird.chainSteps)
  have past : 1 < (getCurrentEpoch last.state).toNat := late
  have midLate : 1 < (getCurrentEpoch mid.state).toNat := by omega
  have thirdLate : 1 < (getCurrentEpoch third.state).toNat := by omega
  -- The first step justifies the first checkpoint and the second run keeps it.
  obtain ⟨bit, epoch, read⟩ := advanceSlotAcross_justifiesCurrent altair advanced lastSlot late
    (run.counted_of_included apart altair sameEpoch rootOk included unslashed) quorum
  rw [rootOk, Except.ok.injEq] at read
  obtain ⟨midKept, midBits⟩ := middle.justification_of_same_epoch midSame.symm
  have firstCheckpoint : mid.state.currentJustifiedCheckpoint =
      { epoch := getCurrentEpoch last.state, root } := by rw [midKept, read, ← epoch]
  have prev : getPreviousEpoch mid.state = getCurrentEpoch last.state := by
    apply UInt64.toNat_inj.mp
    rw [getPreviousEpoch_toNat, second]
    omega
  -- Even a fresh justification of the first epoch must use its original root.
  have firstRoot := toMid.keeps_recent_root window second.le rootOk
  obtain ⟨old, shifted, newest⟩ := middle_step midStep midSlot midLate midAltair window
    (by rw [prev, firstCheckpoint]; exact firstRoot) nextRootOk (by rw [midBits]; exact bit)
    (by rw [firstCheckpoint, prev])
  rw [firstCheckpoint] at old newest
  -- At the third step the second votes are previous votes, with the same target root.
  obtain ⟨writes, justified, indices, total, previous, current, -, weighed, targetOk, totalOk,
    balanceOk, test, -, -, -, finalized⟩ := weighing_step thirdStep thirdSlot thirdLate thirdAltair
  have startAltair := Nat.le_trans altair (ChainStep.slot advanced).fork_le
  have counted := ((middle.snoc (.slot midStep)).append tail).counted_previous apart
    startAltair finalEpoch (toThird.keeps_recent_root window finalEpoch.le nextRootOk)
    delayed clean targetOk
  have passed : 2 * total.toNat ≤ 3 * previous.toNat := by
    have more := stake_mono (w := fun index => balanceAt third.state index.toNat) counted
    obtain ⟨-, -, totalEq⟩ := getTotalBalance_ok_iff_stake.mp (getTotalActiveBalance_ok totalOk)
    obtain ⟨-, -, balanceEq⟩ := getTotalBalance_ok_iff_stake.mp balanceOk
    rw [totalEq, balanceEq]
    omega
  -- The third run keeps both checkpoints, so the last matching rule determines the result.
  obtain ⟨currentKept, bitsKept⟩ := tail.justification_of_same_epoch thirdSame.symm
  have previousKept := (tail.previousJustified_of_same_epoch thirdSame.symm).trans old
  have currentEq := currentKept.trans newest
  have gap : third.state.previousJustifiedCheckpoint.epoch.toNat + 2 =
      (getCurrentEpoch third.state).toNat := by rw [previousKept, finalEpoch, second]
  have recent :
      third.state.currentJustifiedCheckpoint = third.state.previousJustifiedCheckpoint ∨
      third.state.currentJustifiedCheckpoint.epoch.toNat + 1 =
        (getCurrentEpoch third.state).toNat := by
    rw [currentEq, previousKept]
    split
    · exact .inr finalEpoch.symm
    · exact .inl rfl
  have kept : third.state.justificationBits.bits[1] = true := by rw [bitsKept]; exact shifted
  have result := finalized.trans (last_weighing weighed kept gap recent passed)
  change after.state.finalizedCheckpoint = if 2 * total.toNat ≤ 3 * current.toNat then
    third.state.currentJustifiedCheckpoint else third.state.previousJustifiedCheckpoint at result
  rw [result, currentEq, previousKept]
  by_cases onTime : CurrentTargetQuorum mid.state <;> simp [onTime, test]

include sameFork in
/-- If the last two runs share a fork, the same quorum tests select the checkpoint. -/
theorem Run.finalized_of_delayed_included :
    -- Only two current quorums in the last two epochs can advance finality to the second root.
    after.state.finalizedCheckpoint =
      if CurrentTargetQuorum mid.state ∧ CurrentTargetQuorum third.state then
        { epoch := getCurrentEpoch mid.state, root := nextRoot }
      else { epoch := getCurrentEpoch last.state, root } := by
  -- Keep the same-fork argument for callers of this specialization.
  have _ := sameFork
  exact run.finalized_of_delayed_included_across_forks window apart altair sameEpoch lastSlot late
    rootOk included unslashed quorum advanced middle midSame midSlot nextRootOk midStep tail
    thirdSame thirdSlot delayed clean enough thirdStep

end DelayedFinality

end EthLib.Consensus
