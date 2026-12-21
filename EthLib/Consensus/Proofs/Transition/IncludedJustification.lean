module

public import EthLib.Consensus.Proofs.Transition.FfgSlotSteps
public import EthLib.Consensus.Proofs.Transition.IncludedTargetVotes
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.EpochReads
import EthLib.Consensus.Proofs.Transition.RootLinks
import EthLib.Consensus.Proofs.Transition.Totality.SupplyBlock

/-!
# Proofs: target votes that the blocks of an epoch include justify it

From Altair, a block of the epoch with a vote that names the root of the epoch flags its attesters.

With two thirds of the active stake, the slot step that ends the epoch justifies its checkpoint.

Other blocks of the epoch, honest or not, keep those flags.

Two such epochs in a row finalize the first.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## One attestation sets the target flag of its attesters -/

/-- From Altair, an attestation keeps the size of the flags of the current epoch. -/
private theorem processAttestation_currentSize {fork : Fork}
    {state after : BeaconState preset fork} {attestation : Attestation preset fork}
    {parentSlot : Slot} (altair : .altair ≤ fork)
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    (after.currentEpochParticipation altair).data.size =
      (state.currentEpochParticipation altair).data.size := by
  rw [processAttestation_of_altair altair] at computed
  obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
  -- After the new flags, the step only sets a balance and weighs a payment.
  have kept : run.result.currentEpochParticipation altair =
      run.raised.currentEpochParticipation altair := by
    rw [run.result_writes]
  obtain ⟨_, set⟩ := increaseBalance_ok run.raisedOk
  obtain ⟨_, raised⟩ := setBalance_ok set
  rw [raised] at kept
  simp only [BeaconState.putBalance] at kept
  -- The new flags of the target epoch have the size of the old ones.
  have sized := (foldlM_addAttesterFlags_target run.foldedOk).1
  rw [kept]
  generalize (attestation.data.target.epoch == getCurrentEpoch state) = same at sized
  cases same
  · simp only [setEpochParticipation, Bool.false_eq_true, ↓reduceIte]
  · simpa only [setEpochParticipation, ↓reduceIte] using sized

/-- From Altair, attestations in turn keep the size of the flags of the current epoch. -/
private theorem foldlM_processAttestation_currentSize {fork : Fork} {parentSlot : Slot}
    {attestations : List (Attestation preset fork)} {first last : BeaconState preset fork}
    (altair : .altair ≤ fork)
    (computed :
      attestations.foldlM (processAttestation config checks · parentSlot ·) first = .ok last) :
    (last.currentEpochParticipation altair).data.size =
      (first.currentEpochParticipation altair).data.size :=
  foldlM_ok_rel (fun s t : BeaconState preset fork =>
      (t.currentEpochParticipation altair).data.size =
        (s.currentEpochParticipation altair).data.size) (fun _ => rfl)
    (fun one two => two.trans one) (fun _ _ _ ok => processAttestation_currentSize altair ok)
    computed

/-- Attestations in turn never shrink the registry. -/
private theorem foldlM_processAttestation_registryGrows {fork : Fork} {parentSlot : Slot}
    {attestations : List (Attestation preset fork)} {first last : BeaconState preset fork}
    (computed :
      attestations.foldlM (processAttestation config checks · parentSlot ·) first = .ok last) :
    first.validators.data.size ≤ last.validators.data.size :=
  foldlM_ok_rel (fun s t : BeaconState preset fork =>
      s.validators.data.size ≤ t.validators.data.size) (fun _ => Nat.le_refl _)
    (fun one two => Nat.le_trans one two)
    (fun _ _ _ ok => (frame_processAttestation ok).registryGrows) computed

/-- From Altair, a block sets the target flag of each attester of a vote for its epoch root. -/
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
    -- The vote is for the current epoch.
    (current : attestation.data.target.epoch = getCurrentEpoch state)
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
          TargetFlagAt (after.currentEpochParticipation altair) voter.toNat) := by
  -- The block runs its attestations in order, between two block frames.
  obtain ⟨firstA, lastA, headFrame, attestingEq, attestedA, tailFrame⟩ :=
    processBlock_attestationSplit apart computed
  have attestedSize := foldlM_processAttestation_currentSize altair attestedA
  have attestedGrows := foldlM_processAttestation_registryGrows attestedA
  obtain ⟨earlier, later, split⟩ := List.append_of_mem (Array.mem_toList_iff.mpr listed)
  rw [split, List.foldlM_append] at attestedA
  obtain ⟨mid, earlierOk, rest⟩ := bind_ok_iff.mp attestedA
  rw [List.foldlM_cons] at rest
  obtain ⟨next, stepOk, laterOk⟩ := bind_ok_iff.mp rest
  -- The earlier attestations keep the slot, the activity, the mixes and the roots.
  have midSteps := foldlM_ok_rel (fun s t : BeaconState preset fork => StepKeeps s t ∧
      PayloadInputs s t) (fun s => ⟨StepKeeps.refl s, PayloadInputs.refl s⟩)
    (fun one two => ⟨one.1.trans two.1, one.2.trans two.2⟩)
    (fun _ _ _ ok => ⟨stepKeeps_processAttestation ok, payloadInputs_processAttestation ok⟩)
    earlierOk
  have midSlot : mid.slot = state.slot := midSteps.2.slot.trans headFrame.slot
  have midEpoch : getCurrentEpoch mid = getCurrentEpoch state := by
    simp only [getCurrentEpoch, midSlot]
  have currentMid : attestation.data.target.epoch = getCurrentEpoch mid :=
    current.trans midEpoch.symm
  rw [processAttestation_of_altair altair] at stepOk
  obtain ⟨run, rfl⟩ := processAttestationAltair_steps stepOk
  -- The attestation reads the attesters of the state before the block.
  have slotEpoch : computeEpochAtSlot preset attestation.data.slot = getCurrentEpoch firstA := by
    rw [← run.slotEpochOk, current]
    simp only [getCurrentEpoch, headFrame.slot]
  have attestersEq :
      getAttestingIndices mid attestation = getAttestingIndices state attestation := by
    rw [← attestingEq attestation listed]
    exact getAttestingIndices_eq_of_activeKept apart
      (midSteps.1.2.2.mono (slotEpoch ▸ getCurrentEpoch_le_activityFixedEpoch firstA))
      (written := getCurrentEpoch firstA) (fun _ _ => by rw [midSteps.2.randaoMixes])
      (UInt64.le_of_eq slotEpoch) (by rw [slotEpoch]; omega)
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
  rw [currentMid, beq_self_eq_true] at written
  have nextFlag : TargetFlagAt (recentParticipation run.result altair true) voter.toNat := by
    rw [written]
    exact run.targetFlag_of_earned earned (sameAttesters ▸ member)
  -- The later attestations of the block keep it.
  obtain ⟨flags, lastRead, set⟩ :=
    foldlM_processAttestation_targetFlag altair true voter.toNat laterOk nextFlag
  change (lastA.currentEpochParticipation altair).data[voter.toNat]? = some flags at lastRead
  -- The voter has flags before the block, since the list of flags keeps its size.
  obtain ⟨lastInside, -⟩ := Array.getElem?_eq_some_iff.mp lastRead
  have stateFound := ((headFrame.flags altair voter.toNat _).2
    (Array.getElem?_eq_getElem (attestedSize ▸ lastInside))).resolve_right
    fun ⟨_, big⟩ => absurd inside (Nat.not_lt.mpr big)
  -- The whole block keeps the flags of each validator before it.
  obtain ⟨firstP, attestedP, sizeP, keptP, foldP, -, belowP⟩ :=
    processBlock_participationKept computed
  rw [← keptP.2] at stateFound
  obtain ⟨firstInside, -⟩ := Array.getElem?_eq_some_iff.mp stateFound
  obtain ⟨flagsAfter, attestedFound⟩ : ∃ flags,
      (attestedP.currentEpochParticipation altair).data[voter.toNat]? = some flags :=
    ⟨_, Array.getElem?_eq_getElem
      (foldlM_processAttestation_currentSize altair foldP ▸ firstInside)⟩
  have afterFound :
      (after.currentEpochParticipation altair).data[voter.toNat]? = some flagsAfter := by
    rw [(belowP altair voter.toNat (Nat.lt_of_lt_of_le (sizeP ▸ inside)
      (foldlM_processAttestation_registryGrows foldP))).2]
    exact attestedFound
  -- The flags after the block are those after the attestations, which hold the target flag.
  have lastFound := ((tailFrame.flags altair voter.toNat _).2 afterFound).resolve_right
    fun ⟨_, big⟩ => absurd (Nat.lt_of_lt_of_le inside (Nat.le_trans headFrame.registryGrows
      attestedGrows)) (Nat.not_lt.mpr big)
  rw [lastFound, Option.some.injEq] at lastRead
  exact ⟨_, afterFound, lastRead ▸ set⟩

/-! ## Votes kept inside one epoch -/

/-- From Altair, a target flag at a position of the flags of the current epoch. -/
private def CurrentTargetFlagAt (forked : ForkedBeaconState preset) (position : Nat) : Prop :=
  ∃ altair : .altair ≤ forked.fork,
    TargetFlagAt (forked.state.currentEpochParticipation altair) position

/-- A run inside one epoch keeps the roots still in the buffer and the target flags. -/
private theorem Run.keeps_of_same_epoch {x y : ForkedBeaconState preset}
    -- A run stays in one epoch.
    (tail : Run config checks x y) (same : getCurrentEpoch y.state = getCurrentEpoch x.state)
    -- The epoch of a root is the epoch of the run or the one before.
    {epoch : Epoch} {root : Root} (near : (getCurrentEpoch x.state).toNat ≤ epoch.toNat + 1) :
    -- It keeps the root while the first slot of its epoch stays in the buffer.
    (getBlockRoot x.state epoch = .ok root → y.state.slot.toNat ≤
        epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat →
      getBlockRoot y.state epoch = .ok root) ∧
      -- It keeps each target flag in the registry of its first state.
      ∀ position, position < x.state.validators.data.size → CurrentTargetFlagAt x position →
        CurrentTargetFlagAt y position := by
  -- Each state of the run so far keeps the epoch, the registry, the root and the flags.
  refine (Run.induction_of_same_epoch (fun z _ =>
      getCurrentEpoch z.state = getCurrentEpoch x.state ∧
      x.state.validators.data.size ≤ z.state.validators.data.size ∧
      (getBlockRoot x.state epoch = .ok root → z.state.slot.toNat ≤
          epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat →
        getBlockRoot z.state epoch = .ok root) ∧
      ∀ position, position < x.state.validators.data.size → CurrentTargetFlagAt x position →
        CurrentTargetFlagAt z position)
    ⟨rfl, Nat.le_refl _, fun read _ => read, fun _ _ flagged => flagged⟩ ?_ ?_ tail
    same).2.2
  · -- A block keeps the slot, the registry, the roots and the flags.
    intro f s t engine signed due ok pre ⟨epochEq, grows, roots, flags⟩
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    obtain ⟨kept, blockEpoch, blockRoots, blockFlags, -⟩ :=
      processBlock_keepsVotes blockRun.processedOk (epoch := epoch) (root := root)
    refine ⟨blockEpoch.trans epochEq, Nat.le_trans grows kept.grows,
      fun read bound => ?_, fun position inside flagged => ?_⟩
    · have slotEq := processBlock_slot blockRun.processedOk
      have epochNear : (getCurrentEpoch s).toNat ≤ epoch.toNat + 1 := by
        have sameEpoch : getCurrentEpoch s = getCurrentEpoch x.state := epochEq
        rw [sameEpoch]
        exact near
      exact blockRoots epochNear (roots read (by rw [← slotEq]; exact bound))
    · obtain ⟨altair, flag⟩ := flags position inside flagged
      exact ⟨altair, blockFlags altair true position (Nat.lt_of_lt_of_le inside grows) flag⟩
  · -- A slot inside the epoch caches the roots and moves on to the next slot.
    intro middle last cached next pre ok lastEq cachedOk kept ⟨epochEq, grows, roots, flags⟩
    have nextSlot := (advanceSlotAcross_cases ok).1
    subst lastEq
    obtain ⟨writes, rfl⟩ := processSlot_ok cachedOk
    refine ⟨kept.trans epochEq, grows, fun read bound => ?_,
      fun position inside flagged => flags position inside flagged⟩
    dsimp only at nextSlot bound ⊢
    have earlier := roots read (by omega)
    have before := getBlockRoot_start_lt earlier
    have cachedRead := getBlockRoot_processSlot (epoch := epoch) cachedOk (by omega)
    rw [earlier] at cachedRead
    exact (getBlockRoot_succ_iff (state := writes.apply middle.state)
      (other := { writes.apply middle.state with slot := next }) rfl nextSlot before
      (show middle.state.slot.toNat < _ by omega)).mpr cachedRead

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
    (by rw [target, beforeEpoch]) attestersOk attests
  rw [target] at activeBefore
  -- The voter stays active in the epoch until the last state.
  rw [(activeKept_of_chainSteps tail.chainSteps).getActiveValidatorIndices_eq
    (beforeEpoch ▸ getCurrentEpoch_le_activityFixedEpoch before)]
  exact activeBefore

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
  obtain ⟨fork, before, blockAfter, engine, signed, due, ok, contained, attestation, listed,
    target, attesters, attestersOk, attests⟩ := included voter member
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
  have postEpoch : getCurrentEpoch last.state = getCurrentEpoch blockAfter := by
    rw [afterEpoch, beforeEpoch]
  have sameFork : last.fork = fork := Run.fork_eq_of_same_epoch post postEpoch
  have altairFork : .altair ≤ fork := sameFork ▸ altair
  -- The block sets the target flag of the voter, at the root that the state before it reads.
  obtain ⟨activeBefore, blockRoot, blockRootOk, flagIf⟩ := processBlock_targetFlag apart processed
    altairFork listed (by rw [target, beforeEpoch]) attestersOk attests
  rw [target] at activeBefore blockRootOk flagIf
  dsimp only at activeBefore blockRootOk flagIf
  have inside := lt_size_of_mem_getActiveValidatorIndices activeBefore
  -- The voter stays active in the epoch until the last state.
  have active : voter ∈ getActiveValidatorIndices last.state (getCurrentEpoch last.state) := by
    rw [(activeKept_of_chainSteps tail.chainSteps).getActiveValidatorIndices_eq
      (beforeEpoch ▸ getCurrentEpoch_le_activityFixedEpoch before)]
    exact activeBefore
  obtain ⟨kept, -, blockRoots, -, -⟩ :=
    processBlock_keepsVotes processed (epoch := getCurrentEpoch last.state) (root := blockRoot)
  -- The rest of the run keeps that root and the target flags.
  obtain ⟨keepRoot, keepFlags⟩ := Run.keeps_of_same_epoch post postEpoch
    (epoch := getCurrentEpoch last.state) (root := blockRoot)
    (show (getCurrentEpoch blockAfter).toNat ≤ _ by rw [afterEpoch, beforeEpoch]; omega)
  -- At the last state the root of the epoch is `root`, so the vote names it.
  have lastRead := keepRoot (blockRoots (by rw [beforeEpoch]; omega) blockRootOk)
    (getBlockRoot_le_window rootOk)
  rw [rootOk, Except.ok.injEq] at lastRead
  obtain ⟨_, flagged⟩ := keepFlags voter.toNat (Nat.lt_of_lt_of_le inside kept.grows)
    ⟨altairFork, flagIf lastRead⟩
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
    rw [← nextSame, getCurrentEpoch_toNat, getCurrentEpoch_toNat,
      (advanceSlotAcross_cases advanced).1]
    exact Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero lastSlot)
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

/-- Weighing votes finalizes a checkpoint of the previous epoch only if it was justified.

The checkpoint is then the current justified checkpoint of the state before the step. -/
private theorem weighJustificationAndFinalization_previous_finalized
    {fork : Base.Fork} {state after : BeaconState preset fork}
    {total previousBalance currentBalance : Gwei}
    -- The weighing of justification and finalization succeeds.
    (computed : weighJustificationAndFinalization state total previousBalance currentBalance =
      .ok after)
    -- The finalized checkpoint changes.
    (moved : after.finalizedCheckpoint ≠ state.finalizedCheckpoint)
    -- The new finalized checkpoint belongs to the previous epoch.
    (previous : after.finalizedCheckpoint.epoch.toNat + 1 = (getCurrentEpoch state).toNat) :
    -- That checkpoint is the current justified checkpoint of the state before the step.
    after.finalizedCheckpoint = state.currentJustifiedCheckpoint := by
  rcases weighJustificationAndFinalization_finalized computed with kept | rule
  · exact absurd kept moved
  · simp only [FinalizationStepRule] at rule
    -- The three rules that reach further back need a larger gap than one epoch.
    rcases rule with ⟨-, ⟨-, -, -, gap⟩ | ⟨-, -, gap⟩⟩ | ⟨same, ⟨-, -, -, gap⟩ | ⟨-, -, gap⟩⟩
    · omega
    · omega
    · omega
    · exact same

/-- Justification finalizes a checkpoint of the previous epoch only if it was justified. -/
private theorem processJustificationAndFinalization_previous_finalized
    {fork : Base.Fork} {state after : BeaconState preset fork}
    (computed : processJustificationAndFinalization state = .ok after)
    (moved : after.finalizedCheckpoint ≠ state.finalizedCheckpoint)
    (previous : after.finalizedCheckpoint.epoch.toNat + 1 = (getCurrentEpoch state).toNat) :
    after.finalizedCheckpoint = state.currentJustifiedCheckpoint := by
  -- In the first two epochs nothing changes, so the finalized checkpoint stays.
  rcases processJustificationAndFinalization_ok computed with kept | ⟨total, p, c, weighed⟩
  · exact absurd (by rw [kept]) moved
  · exact weighJustificationAndFinalization_previous_finalized weighed moved previous

/-- A slot step at the last slot of an epoch runs justification on the state before the step. -/
private theorem advanceSlotAcross_lastSlot_justification {before after : ForkedBeaconState preset}
    -- The slot step takes the state before to the state after.
    (advanced : advanceSlotAcross config checks before = .ok after)
    -- The state before the step is at the last slot of its epoch.
    (lastSlot : (before.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0) :
    -- Justification runs on a cached state with the same epoch and checkpoints.
    ∃ cached justified : BeaconState preset before.fork,
      processJustificationAndFinalization cached = .ok justified ∧
      getCurrentEpoch cached = getCurrentEpoch before.state ∧
      cached.currentJustifiedCheckpoint = before.state.currentJustifiedCheckpoint ∧
      cached.finalizedCheckpoint = before.state.finalizedCheckpoint ∧
      after.state.finalizedCheckpoint = justified.finalizedCheckpoint := by
  obtain ⟨fork', state⟩ := before
  obtain ⟨advancedState, advancedOk, upgraded⟩ := bind_ok_iff.mp advanced
  obtain ⟨run, rfl⟩ := advanceSlot_steps advancedOk
  have boundary : run.next % preset.SLOTS_PER_EPOCH = 0 := by
    apply UInt64.toNat_inj.mp
    simpa [UInt64.toNat_mod, run.next_toNat] using lastSlot
  obtain ⟨writes, cachedEq⟩ := processSlot_ok run.cachedOk
  have epochedOk := run.epochedOk
  rw [processEpochIfLastSlot_of_boundary boundary, cachedEq] at epochedOk
  obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame epochedOk
  have finalized := processUpgrades_finalized upgraded
  exact ⟨_, justified, justifiedOk, rfl, rfl, rfl, finalized.trans frame.finalized⟩

/-- Finalizing the previous epoch at epoch end needs it to be justified when the epoch began.

Votes included during the epoch cannot replace the quorum that justified the epoch before. -/
theorem Run.finalized_previous_eq_currentJustified
    -- The starting state, the state at the last slot of the epoch, and the state after the step.
    {first before after : ForkedBeaconState preset}
    -- A run of slots and blocks takes the first state to the last slot of the epoch.
    (run : Run config checks first before)
    -- The run stays inside one epoch.
    (sameEpoch : getCurrentEpoch before.state = getCurrentEpoch first.state)
    -- The slot step takes the state at the last slot to the next state.
    (advanced : advanceSlotAcross config checks before = .ok after)
    -- The state before the step is at the last slot of its epoch.
    (lastSlot : (before.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- The step moves the finalized checkpoint.
    (moved : after.state.finalizedCheckpoint ≠ before.state.finalizedCheckpoint)
    -- The epoch of the new finalized checkpoint is one before the epoch of the run.
    (previous : after.state.finalizedCheckpoint.epoch.toNat + 1 =
      (getCurrentEpoch first.state).toNat) :
    -- That checkpoint was already the current justified checkpoint when the run began.
    after.state.finalizedCheckpoint = first.state.currentJustifiedCheckpoint := by
  obtain ⟨cached, justified, justifiedOk, epoch, current, finalized, afterFinalized⟩ :=
    advanceSlotAcross_lastSlot_justification advanced lastSlot
  -- The run keeps the current justified checkpoint of its first state.
  obtain ⟨justifiedKept, -⟩ := run.justification_of_same_epoch sameEpoch
  -- Justification reads the epoch and the checkpoints of the state before the step.
  have step : justified.finalizedCheckpoint = cached.currentJustifiedCheckpoint := by
    refine processJustificationAndFinalization_previous_finalized justifiedOk ?_ ?_
    · rw [finalized, ← afterFinalized]; exact moved
    · rw [epoch, sameEpoch, ← afterFinalized]; exact previous
  rw [afterFinalized, step, current, justifiedKept]

end EthLib.Consensus
