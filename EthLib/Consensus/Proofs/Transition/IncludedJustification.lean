module

public import EthLib.Consensus.Proofs.Transition.FfgSlotSteps
public import EthLib.Consensus.Proofs.Transition.IncludedTargetVotes
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Preset
import EthLib.Consensus.Proofs.Transition.BlockCredits
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.EpochReads
import EthLib.Consensus.Proofs.Transition.RootLinks
import EthLib.Consensus.Proofs.Transition.Totality.SupplyBlock

/-!
# Proofs: included target votes set flags and can justify a checkpoint

From Altair, an included vote for the epoch root sets a target flag kept until the next epoch ends.

From Deneb, [EIP-7045] allows inclusion through that following epoch.

With two thirds of the active stake, votes included in their own epoch justify it when it ends.

Two such epochs in a row finalize the first.

Conversely, finalizing the previous epoch at epoch end needs it as the current justified checkpoint.

So votes for it that blocks of the epoch include cannot by themselves finalize it at epoch end.

[EIP-7045]: https://eips.ethereum.org/EIPS/eip-7045#specification
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## One attestation sets the target flag of its attesters -/

/-- From Altair, a vote for the target root flags its attesters in the target epoch. -/
private theorem processBlock_targetFlag {fork : Fork}
    -- The seed lookahead leaves room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}
    {block : BeaconBlock preset fork}
    -- A block from Altair succeeds.
    (computed : processBlock config checks engine state block = .ok after)
    -- The fork is Altair or later.
    (altair : .altair ≤ fork) {attestation : Attestation preset fork}
    -- The block includes the vote `attestation`.
    (listed : attestation ∈ block.body.attestations.data)
    {attesters : List ValidatorIndex}
    -- The attesters of the vote, read at the state before the block, are `attesters`.
    (attestersOk : getAttestingIndices state attestation = .ok attesters)
    -- The voter is among its attesters at the state before the block.
    {voter : ValidatorIndex} (member : voter ∈ attesters) :
    -- The voter is active in the target epoch.
    voter ∈ getActiveValidatorIndices state attestation.data.target.epoch ∧
      -- The state reads a root of the epoch.
      ∃ root, getBlockRoot state attestation.data.target.epoch = .ok root ∧
        -- A vote that names it sets the voter's target flag.
        (attestation.data.target.root = root →
          TargetFlagAt (recentParticipation after altair
            (attestation.data.target.epoch == getCurrentEpoch state)) voter.toNat) := by
  -- The operations after the attestations preserve each flag at an existing index.
  obtain ⟨blockRun, rfl⟩ := processBlock_ok computed
  have started := OperationsInput.of_run blockRun.input
  have laws := BlockCredits.flagKeepsLaws (preset := preset) (fork := fork)
  obtain ⟨_, _, _, proposers, slashings, attested, tail⟩ :=
    processOperations_folds_of BlockCredits.FlagKeeps laws.refl laws.trans
      (fun ok => BlockCredits.FlagKeeps.of_below (frame_processDeposit ok).registryGrows
        (flagsBelow_deposit ok))
      laws.processVoluntaryExit laws.processBlsToExecutionChange
      (fun ok => BlockCredits.FlagKeeps.of_below (frame_processExecutionRequests ok).registryGrows
        (flags_processExecutionRequests ok).below) blockRun.operatedOk
  -- The states before the attestations agree on the slot and the block roots.
  have headFrame := (frame_operationsInput started).trans <|
    (BlockFrame.foldlM (fun _ _ _ ok => frame_processProposerSlashing ok) proposers).trans
      (BlockFrame.foldlM (fun _ _ _ ok => frame_processAttesterSlashing ok) slashings)
  have attestingEq := getAttestingIndices_attestationsStart apart started proposers slashings
    attested (Array.mem_toList_iff.mpr listed)
  have attestedFrame := Frame.foldlM (fun _ _ _ ok => frame_processAttestation ok) attested
  -- Split the list at the vote to find its input state.
  obtain ⟨earlier, later, split⟩ := List.append_of_mem (Array.mem_toList_iff.mpr listed)
  rw [split, List.foldlM_append] at attested
  obtain ⟨mid, earlierOk, rest⟩ := bind_ok_iff.mp attested
  rw [List.foldlM_cons] at rest
  obtain ⟨next, stepOk, laterOk⟩ := bind_ok_iff.mp rest
  -- Earlier attestations keep the slot, registry, mixes and roots.
  have midSteps := foldlM_ok_rel (fun s t : BeaconState preset fork =>
      t.validators = s.validators ∧ PayloadInputs s t) (fun s => ⟨rfl, PayloadInputs.refl s⟩)
    (fun one two => ⟨two.1.trans one.1, one.2.trans two.2⟩)
    (fun _ _ _ ok => ⟨(processAttestation_registry ok).1, payloadInputs_processAttestation ok⟩)
    earlierOk
  have midSlot : mid.slot = state.slot := midSteps.2.slot.trans headFrame.slot
  have midEpoch : getCurrentEpoch mid = getCurrentEpoch state := by
    simp only [getCurrentEpoch, midSlot]
  rw [processAttestation_of_altair altair] at stepOk
  obtain ⟨run, rfl⟩ := processAttestationAltair_steps stepOk
  -- The attestation reads the attesters of the state before the block.
  have attestersEq :=
    (getAttestingIndices_eq_of_eq (congrArg (·.data) midSteps.1)
      (congrArg (·.elements) midSteps.2.randaoMixes) attestation).trans attestingEq
  have sameAttesters : run.attesters = attesters :=
    Except.ok.inj ((attestersEq ▸ run.attestersOk).symm.trans attestersOk)
  -- Each attester is active in the epoch of the slot of the vote, which is the target epoch.
  have active : voter ∈ getActiveValidatorIndices state attestation.data.target.epoch := by
    rw [run.slotEpochOk]
    exact mem_getActiveValidatorIndices_of_getAttestingIndices attestersOk member
  have inside := lt_size_of_mem_getActiveValidatorIndices active
  -- Before Deneb the vote comes within one epoch of its slot.
  have timely : fork < .dencun → mid.slot - attestation.data.slot ≤ preset.SLOTS_PER_EPOCH :=
    fun early => by
      obtain ⟨-, within⟩ := (checkInclusionDeadline_ok_iff early).mp run.deadlineOk
      have delay := run.delayOk
      rw [UInt64.le_iff_toNat_le,
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
      omega
  obtain ⟨blockRoot, blockRootOk⟩ := getAttestationParticipationFlagIndices_rootOk run.earnedOk
  refine ⟨active, blockRoot, ?_, fun same => ?_⟩
  · -- The state before the block has the slot and the roots of the state of the attestation.
    unfold getBlockRoot at blockRootOk ⊢
    simpa only [getBlockRootAtSlot_congr midSlot (midSteps.2.blockRoots.trans
      headFrame.blockRoots)] using blockRootOk
  -- A vote that names the root earns the target flag, which the attestation sets for the voter.
  have earned := (getAttestationParticipationFlagIndices_target_iff run.earnedOk timely).mpr
    (by rw [same]; exact blockRootOk)
  have written := run.recentParticipation_result
  rw [midEpoch] at written
  have nextFlag := run.targetFlag_of_earned earned (sameAttesters ▸ member)
  rw [← written] at nextFlag
  -- The later attestations, the rest of the operations and the sync aggregate keep that flag.
  have held := foldlM_processAttestation_targetFlag altair _ voter.toNat laterOk nextFlag
  have kept := laws.trans tail (laws.processSyncAggregate (blockRun.syncedOk altair))
  have bound := Nat.lt_of_lt_of_le inside (Nat.le_trans headFrame.registryGrows
    attestedFrame.registryGrows)
  exact targetFlagAt_iff.mpr (kept.2 altair _ _ _ bound (targetFlagAt_iff.mp held))

/-! ## Target flags through the following epoch -/

/-- From Altair, the epoch transition carries a validator's target flag to the previous epoch. -/
private theorem TargetFlagAt.of_processEpoch {fork : Fork}
    {state after : BeaconState preset fork}
    -- The epoch transition succeeds.
    (computed : processEpoch config checks state = .ok after)
    -- The fork is Altair or later.
    (altair : .altair ≤ fork) {position : Nat}
    -- The validator is in the registry before the transition.
    (inside : position < state.validators.data.size)
    -- It has the target flag of the current epoch.
    (flagged : TargetFlagAt (state.currentEpochParticipation altair) position) :
    -- After the transition, its flag is in the list for the previous epoch.
    TargetFlagAt (after.previousEpochParticipation altair) position := by
  rw [processEpoch_of_altair altair] at computed
  -- The steps on either side of the rotation keep the flags of existing validators.
  obtain ⟨justified, rooted, justifiedOk, head, tail⟩ :=
    BlockCredits.flagKeepsLaws.processEpochAltair_rotationSplit (fun _ ok => by
      rw [processBuilderPendingPayments_eq ok]
      exact BlockCredits.flagKeepsLaws.refl _) computed
  obtain ⟨-, -, -, -, -, registry, -, -, -, current⟩ :=
    processJustificationAndFinalization_keeps justifiedOk
  rw [← registry] at inside
  rw [← current] at flagged
  -- The rotation copies the current list to the previous one.
  have kept := head.2 altair true position _ inside (targetFlagAt_iff.mp flagged)
  exact targetFlagAt_iff.mpr (tail.2 altair false position _
    (Nat.lt_of_lt_of_le inside head.1) kept)

/-- A slot step keeps a target flag while its epoch is current or previous. -/
private theorem TargetFlagAt.of_advanceSlot {fork : Fork} {state after : BeaconState preset fork}
    -- The slot step succeeds from Altair on.
    (computed : advanceSlot config checks state = .ok after) (altair : .altair ≤ fork)
    -- The target epoch has started.
    {epoch : Epoch} (started : epoch ≤ getCurrentEpoch state)
    -- It is still current or previous after the step.
    (recent : (getCurrentEpoch after).toNat ≤ epoch.toNat + 1)
    -- The validator already has a position in the registry.
    {position : Nat} (inside : position < state.validators.data.size)
    -- It has the target flag of that epoch.
    (flagged : TargetFlagAt (recentParticipation state altair
      (epoch == getCurrentEpoch state)) position) :
    -- It keeps that flag in the list for the same epoch.
    TargetFlagAt (recentParticipation after altair (epoch == getCurrentEpoch after)) position := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cached⟩ := processSlot_ok run.cachedOk
  rcases processEpochIfLastSlot_cases run.epochedOk with ⟨boundary, ok⟩ | ⟨insideEpoch, same⟩
  · -- Only a flag of the ending epoch can still be in the window after rotation.
    have moved : (getCurrentEpoch run.result).toNat = (getCurrentEpoch state).toNat + 1 := by
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
      exact nextSlot_epoch_of_boundary run.next_toNat boundary
    have lower := UInt64.le_iff_toNat_le.mp started
    have now : epoch = getCurrentEpoch state := UInt64.toNat_inj.mp (by omega)
    have later : epoch ≠ getCurrentEpoch run.result := UInt64.ne_of_lt
      (UInt64.lt_iff_toNat_lt.mpr (by omega))
    rw [beq_eq_false_iff_ne.mpr later]
    rw [beq_iff_eq.mpr now] at flagged
    apply TargetFlagAt.of_processEpoch ok altair
    · rw [cached]
      exact inside
    · rw [cached]
      exact flagged
  · -- Inside an epoch, caching the roots leaves both lists unchanged.
    have kept : getCurrentEpoch run.result = getCurrentEpoch state := by
      apply UInt64.toNat_inj.mp
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
      exact nextSlot_epoch_of_inside run.next_toNat insideEpoch
    rw [kept]
    change TargetFlagAt (recentParticipation run.epoched altair _) position
    rw [same, cached]
    exact flagged

/-- The upgrades at one slot keep a target flag in the same list. -/
private theorem TargetFlagAt.of_processUpgrades {x y : ForkedBeaconState preset}
    -- All upgrades due at the slot succeed.
    (computed : processUpgrades config checks x = .ok y)
    -- The state has participation flags before the upgrades.
    {altair : .altair ≤ x.fork} (last : .altair ≤ y.fork)
    -- One of the two participation lists holds the flag.
    {current : Bool} {position : Nat}
    (flagged : TargetFlagAt (recentParticipation x.state altair current) position) :
    -- The same list still holds it.
    TargetFlagAt (recentParticipation y.state last current) position := by
  -- Several upgrades can share a fork epoch.
  obtain ⟨_, kept⟩ := processUpgrades_induction
    (property := fun z => ∃ late : .altair ≤ z.fork,
      (recentParticipation z.state late current).data =
        (recentParticipation x.state altair current).data)
    (fun ⟨late, eq⟩ ok => ⟨_, (recentParticipation_upgradeNext ok late current).trans eq⟩)
    ⟨altair, rfl⟩ computed
  unfold TargetFlagAt
  rw [kept]
  exact flagged

/-- From Altair, a run keeps a target flag while its epoch is current or previous. -/
private theorem TargetFlagAt.of_run {x y : ForkedBeaconState preset}
    -- The run can cross fork boundaries.
    (run : Run config checks x y)
    -- Both states are at Altair or later.
    {altair : .altair ≤ x.fork} (last : .altair ≤ y.fork)
    -- The target epoch has started.
    {epoch : Epoch} (started : epoch ≤ getCurrentEpoch x.state)
    -- It is still current or previous at the end of the run.
    (recent : (getCurrentEpoch y.state).toNat ≤ epoch.toNat + 1)
    -- The voter is already in the registry.
    {position : Nat} (inside : position < x.state.validators.data.size)
    -- The voter has the target flag for the epoch.
    (flagged : TargetFlagAt (recentParticipation x.state altair
      (epoch == getCurrentEpoch x.state)) position) :
    -- It keeps that flag for the same epoch.
    TargetFlagAt (recentParticipation y.state last (epoch == getCurrentEpoch y.state))
      position := by
  induction run with
  | nil => exact flagged
  | @snoc middle final pre step ih =>
    have mid := Nat.le_trans altair (fork_le_of_chainSteps pre.chainSteps)
    have held := ih mid (Nat.le_trans
      (UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le) recent)
    have bound := Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps pre.chainSteps)
    cases step with
    | slot ok =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
      -- At an epoch boundary the old fork rotates the lists before any upgrade.
      have epochEq : getCurrentEpoch final.state = getCurrentEpoch advanced := by
        simp only [getCurrentEpoch, processUpgrades_slot upgraded]
      rw [epochEq] at recent ⊢
      exact TargetFlagAt.of_processUpgrades upgraded last (altair := mid)
        (TargetFlagAt.of_advanceSlot advancedOk mid
          (UInt64.le_trans started (currentEpoch_le_of_chainSteps pre.chainSteps)) recent
          bound held)
    | block engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      simp only [getCurrentEpoch, processBlock_slot blockRun.processedOk]
      exact TargetFlagAt.of_processBlock blockRun.processedOk mid _ bound held

/-- A block of the run includes a vote for the target, with the voter among its attesters. -/
def Run.IncludesTargetVote {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (target : Checkpoint) (voter : ValidatorIndex) : Prop :=
  ∃ (fork : Fork) (before blockAfter : BeaconState preset fork)
    (engine : ExecutionEngine preset fork) (signed : SignedBeaconBlock preset fork)
    (due : upgradeDue config ⟨fork, before⟩ = false)
    (ok : applySignedBlock config checks engine before signed true = .ok blockAfter),
    -- The run applies the block.
    run.Contains (Step.block engine signed due ok) ∧
    -- The block holds a vote for the target whose attesters, read before it, include the voter.
    ∃ attestation ∈ signed.message.body.attestations.data,
      attestation.data.target = target ∧
      ∃ attesters, getAttestingIndices before attestation = .ok attesters ∧ voter ∈ attesters

/-- From Altair, a voter that a block of an epoch includes for the epoch is active in it. -/
theorem Run.active_of_included {first last : ForkedBeaconState preset}
    -- The seed lookahead leaves room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The run goes from `first` to `last`, and `last` is in Altair or a later fork.
    (run : Run config checks first last) (altair : .altair ≤ last.fork)
    -- It stays in one epoch.
    (sameEpoch : getCurrentEpoch first.state = getCurrentEpoch last.state)
    {root : Root} {voter : ValidatorIndex}
    -- A block of the run includes a vote of the voter for the epoch at `root`.
    (included : run.IncludesTargetVote { epoch := getCurrentEpoch last.state, root } voter) :
    -- The voter is active in the epoch at the last state.
    voter ∈ getActiveValidatorIndices last.state (getCurrentEpoch last.state) := by
  obtain ⟨fork, before, blockAfter, engine, signed, due, ok, contained, attestation, listed,
    target, attesters, attestersOk, attests⟩ := included
  obtain ⟨pre, post, -⟩ := run.contains_split _ contained
  have tail := (Run.nil.snoc (Step.block engine signed due ok)).append post
  -- The block runs in the epoch of the run, since the run stays in one epoch.
  have low := currentEpoch_le_of_chainSteps pre.chainSteps
  have high := currentEpoch_le_of_chainSteps tail.chainSteps
  have beforeEpoch : getCurrentEpoch before = getCurrentEpoch last.state :=
    UInt64.le_antisymm high (sameEpoch ▸ low)
  have processed : processBlock config checks engine before signed.message = .ok blockAfter := by
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact blockRun.processedOk
  have afterEpoch : getCurrentEpoch blockAfter = getCurrentEpoch before := by
    simp only [getCurrentEpoch, processBlock_slot processed]
  have sameFork : last.fork = fork :=
    Run.fork_eq_of_same_epoch post (by rw [afterEpoch, beforeEpoch])
  -- The block reads the voter as active in the target epoch.
  obtain ⟨activeBefore, -⟩ := processBlock_targetFlag apart processed (sameFork ▸ altair) listed
    attestersOk attests
  rw [target] at activeBefore
  -- The voter stays active in the epoch until the last state.
  rw [(activeKept_of_chainSteps tail.chainSteps).getActiveValidatorIndices_eq
    (beforeEpoch ▸ getCurrentEpoch_le_activityFixedEpoch before)]
  exact activeBefore

/-- An included vote for a recent root gives activity and a target flag across upgrades. -/
theorem Run.targetFlag_of_included_across_forks {first last : ForkedBeaconState preset}
    -- The seed lookahead leaves room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The run starts at Altair or later.
    (run : Run config checks first last) (altair : .altair ≤ first.fork)
    -- The target epoch is still current or previous at the end of the run.
    {epoch : Epoch} (recent : (getCurrentEpoch last.state).toNat ≤ epoch.toNat + 1)
    -- The last state reads the target root at the first slot of the epoch.
    {root : Root} (rootOk : getBlockRoot last.state epoch = .ok root)
    -- A block of this run includes the voter's attestation for the target.
    {voter : ValidatorIndex} (included : run.IncludesTargetVote { epoch, root } voter) :
    -- The voter is active in the target epoch.
    voter ∈ getActiveValidatorIndices last.state epoch ∧
      -- Its target flag is set in the list for that epoch.
      TargetFlagAt (recentParticipation last.state
        (Nat.le_trans altair (fork_le_of_chainSteps run.chainSteps))
        (epoch == getCurrentEpoch last.state)) voter.toNat := by
  obtain ⟨fork, before, blockAfter, engine, signed, due, ok, contained, attestation, listed,
    target, attesters, attestersOk, attests⟩ := included
  obtain ⟨pre, post, -⟩ := run.contains_split _ contained
  have atBlock : .altair ≤ fork := Nat.le_trans altair (fork_le_of_chainSteps pre.chainSteps)
  have processed : processBlock config checks engine before signed.message = .ok blockAfter := by
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact blockRun.processedOk
  -- The block sets the flag if the target root agrees with its own history.
  obtain ⟨active, blockRoot, read, flagIf⟩ := processBlock_targetFlag apart processed
    atBlock listed attestersOk attests
  rw [target] at active read flagIf
  dsimp only at active read flagIf
  have started : epoch ≤ getCurrentEpoch before := by
    rw [UInt64.le_iff_toNat_le, getCurrentEpoch_toNat]
    exact (Nat.le_div_iff_mul_le preset.slotsPerEpoch_toNat_pos).mpr
      (getBlockRoot_start_lt read).le
  -- The block's state and the last state are on this run, so they record the same root.
  obtain ⟨start, firstSlot, recorded⟩ := getBlockRoot_ok_iff.mp read
  obtain ⟨other, endSlot, finalRead⟩ := getBlockRoot_ok_iff.mp rootOk
  rw [firstSlot, Except.ok.injEq] at endSlot
  subst other
  have eq := run.records_unique ⟨_, run.last_mem, finalRead⟩
    ⟨_, Run.mem_states_of_contains contained, recorded⟩
  -- Activity in the target epoch and the flag persist through the rest of the run.
  have step := (Step.block engine signed due ok).chainStep
  constructor
  · rw [(activeKept_of_chainSteps (.head step post.chainSteps)).getActiveValidatorIndices_eq
      (UInt64.le_trans started (getCurrentEpoch_le_activityFixedEpoch before))]
    exact active
  · have afterEpoch : getCurrentEpoch blockAfter = getCurrentEpoch before := by
      simp only [getCurrentEpoch, processBlock_slot processed]
    apply TargetFlagAt.of_run post (altair := atBlock) _ (afterEpoch.symm ▸ started) recent
      (Nat.lt_of_lt_of_le (lt_size_of_mem_getActiveValidatorIndices active) step.registryGrows)
    simpa only [afterEpoch] using flagIf eq

/-- On one fork, an included vote for a recent epoch root gives an active voter and its flag. -/
theorem Run.targetFlag_of_included {first last : ForkedBeaconState preset}
    -- The seed lookahead leaves room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The run stays on one fork.
    (run : Run config checks first last) (same : last.fork = first.fork)
    -- That fork is Altair or later.
    (altair : .altair ≤ last.fork)
    -- The target epoch is still current or previous at the end of the run.
    {epoch : Epoch} (recent : (getCurrentEpoch last.state).toNat ≤ epoch.toNat + 1)
    -- The last state reads the target root at the first slot of the epoch.
    {root : Root} (rootOk : getBlockRoot last.state epoch = .ok root)
    -- A block of this run includes the voter's attestation for the target.
    {voter : ValidatorIndex} (included : run.IncludesTargetVote { epoch, root } voter) :
    -- The voter is active in the target epoch.
    voter ∈ getActiveValidatorIndices last.state epoch ∧
      -- Its target flag is set in the list for that epoch.
      TargetFlagAt (recentParticipation last.state altair
        (epoch == getCurrentEpoch last.state)) voter.toNat :=
  run.targetFlag_of_included_across_forks apart (same ▸ altair) recent rootOk included

/-- From Altair, the voters that the blocks of an epoch include are counted for its target. -/
theorem Run.counted_of_included {first last : ForkedBeaconState preset}
    -- The seed lookahead leaves room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The run goes from `first` to `last`, and `last` is in Altair or a later fork.
    (run : Run config checks first last) (altair : .altair ≤ last.fork)
    -- It stays in one epoch.
    (sameEpoch : getCurrentEpoch first.state = getCurrentEpoch last.state)
    -- The last state reads `root` as the block root of its epoch.
    {root : Root} (rootOk : getBlockRoot last.state (getCurrentEpoch last.state) = .ok root)
    {voters : Finset ValidatorIndex}
    -- A block of the run includes a vote of each voter for the epoch at `root`.
    (included :
      ∀ v ∈ voters, run.IncludesTargetVote { epoch := getCurrentEpoch last.state, root } v)
    -- No voter is slashed at the last state.
    (unslashed : ∀ v ∈ voters,
      (last.state.validators.data[v.toNat]?).map (·.slashed) = some false) :
    -- Each voter is among the target indices that justification counts for the epoch.
    ∀ indices, targetIndices last.state (getCurrentEpoch last.state) = .ok indices →
      voters ⊆ indices.toFinset := by
  intro indices computed voter member
  obtain ⟨active, flagged⟩ := run.targetFlag_of_included apart
    (run.fork_eq_of_same_epoch sameEpoch.symm) altair (Nat.le_succ _) rootOk (included voter member)
  rw [beq_self_eq_true] at flagged
  -- An active voter with the flag and not slashed is counted.
  have participating : getUnslashedParticipatingIndices last.state altair TIMELY_TARGET_FLAG_INDEX
      (getCurrentEpoch last.state) = .ok indices := by
    unfold targetIndices at computed
    rw [dite_eq_left altair] at computed
    exact liftAccessor_ok.mp computed
  exact List.mem_toFinset.mpr (mem_getUnslashedParticipatingIndices_of_currentTargetFlag altair
    participating active (unslashed voter member) flagged)

/-- From Altair, included voters of an epoch with two thirds of the stake justify the epoch. -/
theorem Run.currentJustified_of_included {first last after : ForkedBeaconState preset}
    -- The seed lookahead leaves room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The run goes from `first` to `last`, and `last` is in Altair or a later fork.
    (run : Run config checks first last) (altair : .altair ≤ last.fork)
    -- It stays in one epoch.
    (sameEpoch : getCurrentEpoch first.state = getCurrentEpoch last.state)
    -- It ends at the last slot of that epoch.
    (lastSlot : (last.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- That epoch is past the first two.
    (late : GENESIS_EPOCH + 1 < getCurrentEpoch last.state)
    -- The last state reads `root` as the block root of its epoch.
    {root : Root} (rootOk : getBlockRoot last.state (getCurrentEpoch last.state) = .ok root)
    {voters : Finset ValidatorIndex}
    -- A block of the run includes a vote of each voter for the epoch at `root`.
    (included :
      ∀ v ∈ voters, run.IncludesTargetVote { epoch := getCurrentEpoch last.state, root } v)
    -- No voter is slashed at the last state.
    (unslashed : ∀ v ∈ voters,
      (last.state.validators.data[v.toNat]?).map (·.slashed) = some false)
    -- The voters hold two thirds of the active stake of the epoch, with effective balances.
    (quorum : 2 * stake (fun index => balanceAt last.state index.toNat)
        (getActiveValidatorIndices last.state (getCurrentEpoch last.state)).toFinset ≤
      3 * stake (fun index => balanceAt last.state index.toNat) voters)
    -- The slot step at the last slot ends the epoch.
    (advanced : advanceSlotAcross config checks last = .ok after) :
    -- The checkpoint of the epoch at `root` is the current justified checkpoint after it.
    after.state.currentJustifiedCheckpoint = { epoch := getCurrentEpoch last.state, root } := by
  -- The voters are counted for the target, so the slot step justifies the epoch at its root.
  obtain ⟨-, epoch, rootEq⟩ := advanceSlotAcross_justifiesCurrent altair advanced lastSlot late
    (Run.counted_of_included apart run altair sameEpoch rootOk included unslashed) quorum
  rw [rootOk, Except.ok.injEq] at rootEq
  rw [rootEq, ← epoch]

/-! ## Two epochs of included votes finalize the first -/

/-- From Altair, two epochs of included votes with two thirds finalize the first at its root. -/
theorem Run.finalized_of_included
    {first last nextFirst nextLast after : ForkedBeaconState preset}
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
    (advanced : advanceSlotAcross config checks last = .ok nextFirst)
    -- The second run starts from the state after that step.
    (nextRun : Run config checks nextFirst nextLast)
    -- It stays in that next epoch.
    (nextSame : getCurrentEpoch nextFirst.state = getCurrentEpoch nextLast.state)
    -- It ends at the last slot of the next epoch.
    (nextLastSlot : (nextLast.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    {nextRoot : Root}
    -- Its last state reads `nextRoot` as the block root of its epoch.
    (nextRootOk : getBlockRoot nextLast.state (getCurrentEpoch nextLast.state) = .ok nextRoot)
    {nextVoters : Finset ValidatorIndex}
    -- Its blocks include a vote of each next voter for that epoch at `nextRoot`.
    (nextIncluded : ∀ v ∈ nextVoters,
      nextRun.IncludesTargetVote { epoch := getCurrentEpoch nextLast.state, root := nextRoot } v)
    -- No next voter is slashed at its last state.
    (nextUnslashed : ∀ v ∈ nextVoters,
      (nextLast.state.validators.data[v.toNat]?).map (·.slashed) = some false)
    -- The next voters hold two thirds of the active stake of that epoch, with effective balances.
    (nextQuorum : 2 * stake (fun index => balanceAt nextLast.state index.toNat)
        (getActiveValidatorIndices nextLast.state (getCurrentEpoch nextLast.state)).toFinset ≤
      3 * stake (fun index => balanceAt nextLast.state index.toNat) nextVoters)
    -- The slot step at its last slot ends the next epoch.
    (nextAdvanced : advanceSlotAcross config checks nextLast = .ok after) :
    -- The first epoch at `root` is finalized after it.
    after.state.finalizedCheckpoint = { epoch := getCurrentEpoch last.state, root } := by
  -- The slot step at the last slot of the first epoch starts the next epoch.
  have next :
      (getCurrentEpoch nextLast.state).toNat = (getCurrentEpoch last.state).toNat + 1 := by
    rw [← nextSame]
    exact advanceSlotAcross_epoch_of_lastSlot advanced lastSlot
  -- The fork never moves back, so the second run is from Altair too.
  have nextAltair : .altair ≤ nextLast.fork :=
    Nat.le_trans altair (fork_le_of_chainSteps ((Run.nil.snoc (Step.slot advanced)).append
      nextRun).chainSteps)
  -- The second run keeps the checkpoint and the bits that the first slot step left.
  obtain ⟨justifiedKept, bitsKept⟩ := Run.justification_of_same_epoch nextRun nextSame.symm
  have firstJustified := Run.currentJustified_of_included apart run altair sameEpoch lastSlot late
    rootOk included unslashed quorum advanced
  obtain ⟨finalized, -, -⟩ := advanceSlotAcross_finalizesTwoEpochs altair nextAltair advanced
    lastSlot late (Run.counted_of_included apart run altair sameEpoch rootOk included unslashed)
    quorum justifiedKept bitsKept next nextAdvanced nextLastSlot
    (Run.counted_of_included apart nextRun nextAltair nextSame nextRootOk nextIncluded
      nextUnslashed) nextQuorum
  exact finalized.trans firstJustified

/-! ## Finalizing the previous epoch needs a prior justified checkpoint -/

/-- A step that finalizes the previous epoch at epoch end finalizes the current justified one. -/
theorem Run.finalized_previous_eq_currentJustified
    -- The first state of the run, its last state, and the state after the slot step.
    {first last after : ForkedBeaconState preset}
    -- A run of slots and blocks takes the first state to the last state.
    (run : Run config checks first last)
    -- The run stays inside one epoch.
    (sameEpoch : getCurrentEpoch last.state = getCurrentEpoch first.state)
    -- The slot step takes the last state of the run to the next state.
    (advanced : advanceSlotAcross config checks last = .ok after)
    -- The last state of the run is at the last slot of its epoch.
    (lastSlot : (last.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- The step moves the finalized checkpoint.
    (moved : after.state.finalizedCheckpoint ≠ last.state.finalizedCheckpoint)
    -- The epoch of the new finalized checkpoint is one before the epoch of the run.
    (previous : after.state.finalizedCheckpoint.epoch.toNat + 1 =
      (getCurrentEpoch first.state).toNat) :
    -- That checkpoint is the current justified checkpoint of the first state of the run.
    after.state.finalizedCheckpoint = first.state.currentJustifiedCheckpoint := by
  obtain ⟨cached, justified, justifiedOk, epoch, -, -, -, -, current, -, finalized, -, -,
    afterFinalized⟩ := advanceSlotAcross_justification advanced lastSlot
  -- The run keeps the current justified checkpoint of its first state.
  obtain ⟨justifiedKept, -⟩ := run.justification_of_same_epoch sameEpoch
  have epochs := congrArg UInt64.toNat (epoch.trans sameEpoch)
  rw [afterFinalized] at moved previous ⊢
  rcases processJustificationAndFinalization_finalized justifiedOk with kept | rule
  · exact absurd (kept.trans finalized) moved
  · simp only [FinalizationStepRule] at rule
    -- The three rules that reach further back need a gap of two or three epochs.
    rcases rule with ⟨-, ⟨-, -, -, gap⟩ | ⟨-, -, gap⟩⟩ | ⟨same, ⟨-, -, -, gap⟩ | ⟨-, -, gap⟩⟩
    · omega
    · omega
    · omega
    · rw [same, current, justifiedKept]

end EthLib.Consensus
