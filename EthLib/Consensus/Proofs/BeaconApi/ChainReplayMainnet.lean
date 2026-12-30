-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
module

public import EthLib.Consensus.Proofs.BeaconApi.OnBlockMainnet
import EthLib.Consensus.Proofs.ForkChoice.CheckpointAncestry

/-!
# Proofs: block-by-block chain replay on mainnet before Gloas

On mainnet at Electra or Fulu, a node built from an anchor replays a valid chain block by block.

Every block is accepted by the block handler while refused votes are skipped.

At the end the store holds every block, the final state, its justified state, and a head.
-/

namespace EthLib.Consensus

section TargetRuns

open EthLib EthLib.Consensus Base Uint64 Serialization.Ssz Cryptography Cryptography.Bls
  Cryptography.Xmss

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset}

/-- The second state follows the first and keeps its committees and its signing context. -/
private structure Kept (first second : BeaconState preset fork) : Prop where
  run : RunKept first second
  signing : SigningContextKept first second

private theorem Kept.refl (state : BeaconState preset fork) : Kept state state :=
    -- Premises for the internal replay step.
  ⟨RunKept.refl _, SigningContextKept.refl _⟩

private theorem Kept.trans {a b c : BeaconState preset fork} (one : Kept a b) (two : Kept b c) :
    -- Postcondition of the internal replay step.
    Kept a c := ⟨one.run.trans two.run, one.signing.trans two.signing⟩

private theorem kept_processSlots {state after : BeaconState preset fork} {slot : Slot}
    (ok : processSlots config checks state slot = .ok after) : Kept state after :=
  ⟨runKept_processSlots ok, signingContextKept_processSlots ok⟩

/-- Slots run from a slot on follow the slots that led there. -/
private theorem lookahead_split {base first second : BeaconState preset fork} {low high : Slot}
    (le : low ≤ high) (one : lookaheadState config checks base low = .ok first)
    (two : lookaheadState config checks base high = .ok second) : Kept first second := by
  rcases lookaheadState_eq_ok_iff.mp one with ⟨below, ran⟩ | ⟨-, rfl⟩
  · rcases lookaheadState_eq_ok_iff.mp two with ⟨-, all⟩ | ⟨back, -⟩
    · by_cases same : low = high
      · subst same
        rw [ran, Except.ok.injEq] at all
        exact all ▸ Kept.refl _
      · obtain ⟨mid, midOk, rest⟩ := processSlots_split below (UInt64.lt_of_le_of_ne le same) all
        rw [ran, Except.ok.injEq] at midOk
        exact midOk ▸ kept_processSlots rest
    · exact absurd below (UInt64.not_lt.mpr (UInt64.le_trans le back))
  · rcases lookaheadState_eq_ok_iff.mp two with ⟨-, all⟩ | ⟨-, rfl⟩
    · exact kept_processSlots all
    · exact Kept.refl _

/-- The state of the target of an honest vote runs on to the state that the voter reads. -/
private theorem target_runs_to_duty {store : Store preset}
    -- Premises for the internal replay step.
    (reached : store.ForwardReachableWith config checks anchorState anchorBlock)
    -- Premise `anchorSlot`.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    {root : Root} {target : Checkpoint} {start slot : Slot}
    {base targetState headState state : BeaconState preset fork}
    -- Premise `walk`.
    (walk : store.getCheckpointBlock fork root target.epoch = .ok target.root)
    -- Premise `startOk`.
    (startOk : computeStartSlotAtEpoch preset target.epoch = .ok start) (le : start ≤ slot)
    -- Premise `baseFound`.
    (baseFound : store.blockStates[target.root]? = some ⟨fork, base⟩)
    -- Premise `headFound`.
    (headFound : store.blockStates[root]? = some ⟨fork, headState⟩)
    -- Premise `atTarget`.
    (atTarget : lookaheadState config checks base start = .ok targetState)
    -- Premise `atDuty`.
    (atDuty : lookaheadState config checks headState slot = .ok state) :
    -- Postcondition of the internal replay step.
    Kept targetState state := by
  obtain ⟨block, found⟩ := reached.reachable.known_of_blockState headFound
  by_cases early : block.slot < start
  · -- The head block is before the epoch, so it is the target block.
    have same : target.root = root := by
      simp only [Store.getCheckpointBlock, bind_ok_iff, mapError_ok_iff, pure, Except.pure,
        Except.ok.injEq] at walk
      obtain ⟨start', startOk', reach, reachOk, rooted⟩ := walk
      rw [startOk, Except.ok.injEq] at startOk'
      subst startOk'
      rw [Store.getAncestor_of_le found (UInt64.le_of_lt early), Except.ok.injEq] at reachOk
      rw [← rooted, ← reachOk]
    rw [same, headFound] at baseFound
    simp only [Option.some.injEq, ForkedBeaconState.mk.injEq, heq_eq_eq, true_and] at baseFound
    subst baseFound
    exact lookahead_split le atTarget atDuty
  · obtain ⟨boundary, boundaryOk, run⟩ := reached.relation_of_checkpointPrefix Kept
      Kept.refl (fun one two => one.trans two)
      (fun ok => ⟨runKept_stateTransition ok, signingContextKept_stateTransition ok⟩)
      (fun slots bound ok => ⟨runKept_of_processSlots_of_stateTransition slots bound ok,
        relation_of_processSlots_of_stateTransition SigningContextKept
          (fun one two => one.trans two)
          (fun ok => signingContextKept_processSlots ok)
          (fun ok => signingContextKept_processBlock ok) slots bound ok⟩)
      anchorSlot walk found startOk (UInt64.not_lt.mp early) baseFound headFound
    rw [atTarget, Except.ok.injEq] at boundaryOk
    subst boundaryOk
    refine run.trans ?_
    rcases lookaheadState_eq_ok_iff.mp atDuty with ⟨-, ran⟩ | ⟨-, rfl⟩
    · exact kept_processSlots ran
    · exact Kept.refl _

/-- The block root that the state of a vote records is the ancestor of the head at that slot. -/
private theorem walk_of_read
    -- Premises for the internal replay step.
    (reached : store.ForwardReachableWith config checks anchorState anchorBlock)
    -- Premise `anchorSlot`.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Premise `nonzero`.
    (nonzero : ∀ (root : Root) (block : ForkedBeaconBlock preset),
      store.blocks[root]? = some block → block.stateRoot ≠ Vector.replicate 32 0)
    -- Premise `tied`.
    (tied : ∃ bodyRoot, SszType.hashTreeRoot anchorBlock.body = .ok bodyRoot ∧
      anchorState.latestBlockHeader =
        { slot := anchorBlock.slot, proposerIndex := anchorBlock.proposerIndex,
          parentRoot := anchorBlock.parentRoot, stateRoot := Vector.replicate 32 0, bodyRoot })
    {root readRoot : Root} {state advanced : BeaconState preset fork} {slot query : Slot}
    -- Premise `stored`.
    (stored : store.blockStates[root]? = some ⟨fork, state⟩)
    -- Premise `computed`.
    (computed : lookaheadState config checks state slot = .ok advanced)
    -- Premise `read`.
    (read : getBlockRootAtSlot advanced query = .ok readRoot)
    -- Premise `later`.
    (later : anchorState.slot ≤ query) :
    -- Postcondition of the internal replay step.
    (·.root) <$> store.getAncestor fork ⟨root, .pending⟩ query = .ok readRoot := by
  have reachable := reached.reachable
  obtain ⟨forked, found⟩ := reachable.known_of_blockState stored
  obtain ⟨block, rfl⟩ := reachable.block_of_fork found
  by_cases same : block = anchorBlock
  swap
  · exact reachable.lookahead_history_ancestor_of_ne_anchor anchorSlot nonzero stored
      (fun other otherFound => by
        rw [found] at otherFound
        simp only [Option.some.injEq, Forked.mk.injEq, heq_eq_eq, true_and] at otherFound
        exact otherFound ▸ same) computed read later .pending
  obtain ⟨post, postOk, anchored, -⟩ := reachable.blockStatesFromParents found
  simp only [stored, Option.some.injEq, ForkedBeaconState.mk.injEq, heq_eq_eq, true_and]
    at postOk
  subst post
  obtain rfl := anchored same
  subst same
  rcases lookaheadState_eq_ok_iff.mp computed with ⟨-, slotsOk⟩ | ⟨-, rfl⟩
  · obtain ⟨bodyRoot, bodyOk, header⟩ := tied
    have eq := getBlockRootAtSlot_processSlots_header (reachable.blockState_root found stored)
      (nonzero _ _ found) slotsOk read later
    have filled := processSlots_latestBlockHeader_of_zero (by rw [header])
      (reachable.blockState_root found stored) (nonzero _ _ found) slotsOk
    have blockHash := (BeaconBlock.hashTreeRoot_header bodyOk).trans (reachable.root found)
    rw [filled, header] at eq
    simp only [ForkedBeaconBlock.stateRoot_mk] at eq
    rw [blockHash, Except.ok.injEq] at eq
    rw [Store.getAncestor_of_le found (UInt64.le_trans anchorSlot later)]
    simp only [Functor.map, Except.map, eq]
  · exact reachable.blockState_history_ancestor anchorSlot nonzero stored read later .pending

end TargetRuns

section

open EthLib EthLib.Consensus Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset}

/-- A block checks each attestation it carries, on a state that follows the slots before it. -/
private theorem included_checked (electra : .pectra ≤ fork) (before : fork < .pq)
    -- Premises for the internal replay step.
    {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}
    {block : BeaconBlock preset fork} {attestation : Attestation preset fork}
    -- Premise `computed`.
    (computed : processBlock config .bls engine state block = .ok after)
    -- Premise `included`.
    (included : attestation ∈ block.body.attestations.data) :
    -- Postcondition of the internal replay step.
    ∃ mid : BeaconState preset fork, RunKept state mid ∧ SigningContextKept state mid ∧
      mid.slot = state.slot ∧
      (attestation.data.target.epoch = getPreviousEpoch state ∨
        attestation.data.target.epoch = getCurrentEpoch state) ∧
      attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot ∧
      attestation.data.slot.toNat + (minAttestationInclusionDelay preset fork).toNat ≤
        state.slot.toNat ∧
      checkAttestationCommittees config mid attestation = .ok () ∧
      ∃ indexed, getIndexedAttestation config mid attestation (.absent before) = .ok indexed ∧
        isValidIndexedAttestation config .bls mid indexed = .ok true := by
  obtain ⟨input, proposersDone, slashingsDone, _, started, proposers, slashings, folded, -⟩ :=
    processBlock_folds computed
  obtain ⟨pre, post, mid, next, split, earlier, processed⟩ :=
    foldlM_ok_of_mem (Array.mem_toList_iff.mpr included) folded
  obtain ⟨run, context⟩ := runKept_attestationsPrefix started proposers slashings earlier
  have altair : .altair ≤ fork := Nat.le_trans (by decide) electra
  rw [processAttestation_of_altair altair] at processed
  obtain ⟨step, -⟩ := processAttestationAltair_steps processed
  have midFrame : Frame input mid :=
    (BlockFrame.foldlM (fun _ _ _ ok => frame_processProposerSlashing ok)
      proposers).toFrame.trans <|
    (BlockFrame.foldlM (fun _ _ _ ok => frame_processAttesterSlashing ok)
      slashings).toFrame.trans
        (Frame.foldlM (fun _ _ _ ok => frame_processAttestation ok) earlier)
  have slot : mid.slot = state.slot := midFrame.slot.trans (frame_operationsInput started).slot
  have recent := step.recentOk
  have delay := step.delayOk
  simp only [getPreviousEpoch, getCurrentEpoch, slot] at recent
  rw [slot] at delay
  exact ⟨mid, run, context, slot, recent, step.slotEpochOk, delay, step.committeesOk,
    step.signedOk before⟩

open EthLib.Consensus.Store in
/-- A store passes the checks of an attestation from a block, from the facts they read. -/
private theorem validate_from_block {store : Store preset} (gloas : fork < .glamsterdam)
    -- Premises for the internal replay step.
    {attestation : Attestation preset fork} {target voted : ForkedBeaconBlock preset}
    -- Premise `currentOk`.
    {current : Slot} (currentOk : store.getCurrentSlot config = .ok current)
    -- Premise `epoch`.
    (epoch : attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot)
    -- Premise `targetKnown`.
    (targetKnown : store.blocks[attestation.data.target.root]? = some target)
    -- Premise `votedKnown`.
    (votedKnown : store.blocks[attestation.data.beaconBlockRoot]? = some voted)
    -- Premise `notFuture`.
    (notFuture : voted.slot ≤ attestation.data.slot)
    -- Premise `checkpoint`.
    (checkpoint : store.getCheckpointBlock fork attestation.data.beaconBlockRoot
      attestation.data.target.epoch = .ok attestation.data.target.root)
    -- Premise `past`.
    (past : attestation.data.slot < current) :
    -- Postcondition of the internal replay step.
    store.validateOnAttestation config attestation true = .ok () := by
  have slotBound : attestation.data.slot.toNat + 1 < 2 ^ 64 := by
    have := current.toNat_lt
    have := UInt64.lt_iff_toNat_lt.mp past
    omega
  have dueOk := addChecked_of_lt (a := attestation.data.slot) (b := 1)
    (by simpa using slotBound)
  have dueBound : ¬ current < attestation.data.slot + 1 := by
    rw [UInt64.lt_iff_toNat_lt, toNat_add_of_lt (by simpa using slotBound)]
    have := UInt64.lt_iff_toNat_lt.mp past
    simp only [UInt64.toNat_one]
    omega
  have targetOk := block_ok_iff.mpr targetKnown
  have votedOk := block_ok_iff.mpr votedKnown
  have notEarlier := UInt64.not_lt.mpr notFuture
  have late : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt gloas
  unfold validateOnAttestation
  simp [late, targetOk, votedOk, notEarlier, ← epoch, checkpoint, dueOk, currentOk, dueBound,
    bind, Except.bind, pure, Except.pure, Except.mapError, discard, Functor.mapConst, Except.map]

/-- An included vote for a held block on its target chain is accepted by the store. -/
private theorem block_vote_accepted (electra : .pectra ≤ fork) (gloas : fork < .glamsterdam)
    -- Premises for the internal replay step.
    (reached : store.ForwardReachableWith config .bls anchorState anchorBlock)
    -- Premise `anchorSlot`.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Premise `positive`.
    (positive : 0 < preset.SLOTS_PER_EPOCH)
    -- Premise `delay`.
    (delay : 0 < (minAttestationInclusionDelay preset fork).toNat)
    -- Premise `apart`.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Premise `currentOk`.
    {current : Slot} (currentOk : store.getCurrentSlot config = .ok current)
    -- Premise `window`.
    (window : ∀ next ∈ config.nextConsensusFork fork,
      current.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    {engine : ExecutionEngine preset fork} {parent slotted done : BeaconState preset fork}
    -- Premise `inTime`.
    {block : BeaconBlock preset fork} (inTime : block.slot ≤ current)
    -- Premise `parentHeld`.
    (parentHeld : store.blockStates[block.parentRoot]? = some ⟨fork, parent⟩)
    -- Premise `slots`.
    (slots : processSlots config .bls parent block.slot = .ok slotted)
    -- Premise `processed`.
    (processed : processBlock config .bls engine slotted block = .ok done)
    {attestation : Attestation preset fork}
    -- Premise `included`.
    (included : attestation ∈ block.body.attestations.data)
    -- Premise `advance`.
    (advance : ∀ (state : BeaconState preset fork) (slot : Slot),
      store.blockStates[attestation.data.target.root]? = some ⟨fork, state⟩ →
        state.slot < slot → slot ≤ current →
          ∃ after, processSlots config .bls state slot = .ok after)
    -- Premise `walk`.
    (walk : store.getCheckpointBlock fork block.parentRoot attestation.data.target.epoch =
      .ok attestation.data.target.root)
    {voted : ForkedBeaconBlock preset}
    -- Premise `votedKnown`.
    (votedKnown : store.blocks[attestation.data.beaconBlockRoot]? = some voted)
    -- Premise `notFuture`.
    (notFuture : voted.slot ≤ attestation.data.slot)
    -- Premise `votedWalk`.
    (votedWalk : store.getCheckpointBlock fork attestation.data.beaconBlockRoot
      attestation.data.target.epoch = .ok attestation.data.target.root)
    -- Premise `blockRoot`.
    (blockRoot : .pq ≤ fork → Root) :
    -- Postcondition of the internal replay step.
    ∃ after targetState,
      store.onAttestation config .bls attestation (.block blockRoot) = .ok after ∧
      after.checkpointState attestation.data.target = .ok ⟨fork, targetState⟩ := by
  have beforePq : fork < .pq := Nat.lt_trans gloas (by decide)
  have reachable := reached.reachable
  obtain ⟨mid, run, context, midSlot, recent, slotEpoch, delayed, passed, valid⟩ :=
    included_checked electra beforePq processed included
  have slottedSlot : slotted.slot = block.slot := (processSlots_slot slots).2
  have parentLt : parent.slot < block.slot := (processSlots_slot slots).1
  have voteLt : attestation.data.slot.toNat < block.slot.toNat := by
    rw [slottedSlot] at delayed
    omega
  have inTimeNat := UInt64.le_iff_toNat_le.mp inTime
  -- The first slot of the target epoch is at most the slot of the vote.
  obtain ⟨start, startOk⟩ : ∃ start,
      computeStartSlotAtEpoch preset attestation.data.target.epoch = .ok start := by
    rw [slotEpoch]
    exact ⟨_, computeStartSlotAtEpoch_computeEpochAtSlot _⟩
  have startNat := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
  have startVote : start.toNat ≤ attestation.data.slot.toNat := by
    rw [startNat, slotEpoch, computeEpochAtSlot, UInt64.toNat_div]
    exact Nat.div_mul_le_self _ _
  have startBlock : start ≤ block.slot := UInt64.le_iff_toNat_le.mpr (by omega)
  have startNow : start ≤ current := UInt64.le_iff_toNat_le.mpr (by omega)
  -- The state of the target exists, and the state of the block follows it.
  obtain ⟨_, targetBlock, _, targetKnown, _, _⟩ := Store.isAncestor_of_getCheckpointBlock walk
  obtain ⟨targetValue, rfl⟩ := reachable.block_of_fork targetKnown
  obtain ⟨base, baseFound, -, -⟩ := reachable.blockStatesFromParents targetKnown
  obtain ⟨targetState, targetOk⟩ : ∃ s, lookaheadState config .bls base start = .ok s := by
    by_cases lt : base.slot < start
    · obtain ⟨s, ok⟩ := advance base start baseFound lt startNow
      exact ⟨s, lookaheadState_eq_ok_iff.mpr (.inl ⟨lt, ok⟩)⟩
    · exact ⟨base, lookaheadState_eq_ok_iff.mpr (.inr ⟨UInt64.not_lt.mp lt, rfl⟩)⟩
  have kept := target_runs_to_duty reached anchorSlot walk startOk startBlock baseFound parentHeld
    targetOk (lookaheadState_eq_ok_iff.mpr (.inl ⟨parentLt, slots⟩))
  have low : attestation.data.target.epoch.toNat ≤ (getCurrentEpoch targetState).toNat := by
    have startLe' : start ≤ targetState.slot := by
      rcases lookaheadState_eq_ok_iff.mp targetOk with ⟨-, ran⟩ | ⟨le, rfl⟩
      · exact (processSlots_slot ran).2 ▸ UInt64.le_refl _
      · exact le
    rw [← computeEpochAtSlot_computeStartSlotAtEpoch positive startOk, getCurrentEpoch_toNat]
    exact epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp startLe')
  have midEpoch : getCurrentEpoch mid = getCurrentEpoch slotted := by
    simp only [getCurrentEpoch, midSlot]
  have near : (getCurrentEpoch slotted).toNat ≤ attestation.data.target.epoch.toNat + 1 := by
    rcases recent with eq | eq
    · have previous : (getPreviousEpoch slotted).toNat = (getCurrentEpoch slotted).toNat - 1 := by
        rw [getPreviousEpoch, toNat_saturatingSub, UInt64.toNat_one]
      rw [eq, previous]
      omega
    · rw [eq]
      omega
  have targetLe : (getCurrentEpoch targetState).toNat ≤ (getCurrentEpoch slotted).toNat :=
    UInt64.le_iff_toNat_le.mp kept.run.later
  obtain ⟨targetPassed, targetIndexed, targetIndexedOk, targetValid⟩ :=
    RunKept.attestationChecks electra beforePq (common := targetState) (one := mid)
      (other := targetState) (attestation := attestation) (kept.run.trans run) (RunKept.refl _)
      (kept.signing.trans context) (SigningContextKept.refl _)
      (by rw [← slotEpoch]; omega)
      (UInt64.le_trans (UInt64.le_iff_toNat_le.mpr (by rw [← slotEpoch]; exact low))
        (getCurrentEpoch_le_activityFixedEpoch targetState))
      (by rw [← slotEpoch, midEpoch]; omega) (by rw [← slotEpoch]; omega) slotEpoch passed valid
  have computed : store.computeCheckpointState config .bls attestation.data.target =
      .ok ⟨fork, targetState⟩ :=
    Store.forkedBlockStateAtEpoch_of_lookaheadState baseFound startOk
      (fun next scheduled => (UInt64.le_iff_toNat_le.mp startNow).trans_lt (window next scheduled))
      targetOk
  obtain ⟨stored, readState, storing, reading⟩ :=
    EthLib.Consensus.Models.Network.Store.exists_storeTargetCheckpointState computed
  obtain rfl : readState = ⟨fork, targetState⟩ := by
    have storing' := storing
    unfold Store.storeTargetCheckpointState at storing'
    split at storing'
    · simp only [pure, Except.pure, Except.ok.injEq] at storing'
      subst storing'
      obtain ⟨_, rfl, ok⟩ := reached.checkpointStatesAdvanced
        (Store.checkpointState_ok_iff.mp reading)
      exact Except.ok.inj (ok.symm.trans computed)
    · rw [computed, ok_bind] at storing'
      simp only [pure, Except.pure, Except.ok.injEq] at storing'
      subst storing'
      have := Store.checkpointState_ok_iff.mp reading
      simp only [Std.TreeMap.getElem?_insert_self, Option.some.injEq] at this
      exact this.symm
  have validated : store.validateOnAttestation config attestation true = .ok () :=
    validate_from_block gloas currentOk slotEpoch targetKnown votedKnown notFuture votedWalk
      (UInt64.lt_iff_toNat_lt.mpr (by omega))
  have shuffled : store.validateBlockShuffling attestation (.block blockRoot) = .ok () := by
    unfold Store.validateBlockShuffling
    exact dite_eq_right (Nat.not_le_of_lt beforePq)
  have fromBlock : (AttestationSource.block blockRoot : AttestationSource fork).isFromBlock =
      true := rfl
  have attested : store.onAttestation config .bls attestation (.block blockRoot) =
      .ok (stored.updateLatestMessages targetIndexed.attestingIndices.data.toList
        attestation) := by
    unfold Store.onAttestation
    rw [fromBlock, validated, ok_bind, shuffled, ok_bind, storing, ok_bind, reading, ok_bind]
    simp only [targetPassed, beforePq, ↓reduceDIte, targetIndexedOk, targetValid,
      Except.mapError, bind, Except.bind, pure, Except.pure, ↓reduceIte]
  refine ⟨_, targetState, attested, Store.checkpointState_ok_iff.mpr ?_⟩
  obtain ⟨stored', _, _, _, _, storing', _, _, _, _, _, same⟩ := Store.onAttestation_steps attested
  cases Except.ok.inj (storing.symm.trans storing')
  rw [same]
  exact Store.checkpointState_ok_iff.mp reading

end

section

open EthLib EthLib.Consensus Base Uint64 Models Models.Ffg Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset}

/-- Past the anchor, a justified checkpoint has a vote from the two-thirds group. -/
private theorem justified_has_voter {J : Set ValidatorIndex} [DecidablePred (· ∈ J)]
    -- Premises for the internal replay step.
    (reached : store.ForwardReachableWith config checks anchorState anchorBlock)
    -- Premise `sound`.
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- Premise `anchorHeader`.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    -- Premise `anchorZero`.
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- Premise `nonzero`.
    (nonzero : ∀ (r : Root) (b : ForkedBeaconBlock preset), store.blocks[r]? = some b →
      b.stateRoot ≠ Vector.replicate 32 0)
    -- Premise `positive`.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- Premise `window`.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- Premise `apart`.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (flags : TargetFlagsVoted Set.univ anchorState)
    (pending : PendingVoted config Set.univ anchorState) (early : JustifiedEarly anchorState)
    -- Premise `few`.
    (few : ∀ (root : Root) (base state : BeaconState preset fork) (total : Gwei),
      store.blockStates[root]? = some ⟨fork, base⟩ →
      (state = base ∨ ∃ (slot : Slot) (childRoot : Root) (child : ForkedBeaconBlock preset),
        store.blocks[childRoot]? = some child ∧ child.parentRoot = root ∧ slot ≤ child.slot ∧
          processSlots config checks base slot = .ok state) →
      getTotalActiveBalance state = .ok total →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
          2 * stake (fun index => balanceAt state index.toNat)
            (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ∧
        3 * stake (fun v => balanceAt state v.toNat) {v ∈ quorumVoters state | v ∉ J} <
          2 * total.toNat)
    -- Premise `later`.
    (later : getCurrentEpoch anchorState < store.justifiedCheckpoint.epoch) :
    -- Postcondition of the internal replay step.
    ∃ (root : Root) (vote : ValidatorIndex × AttestationData),
      vote ∈ store.votesBelow fork config checks root ∧ vote.1 ∈ J ∧
      vote.2.target = store.justifiedCheckpoint ∧
      store.getCheckpointBlock fork root vote.2.target.epoch = .ok vote.2.target.root := by
  have laterNat := UInt64.lt_iff_toNat_lt.mp later
  obtain ⟨root, base, counted, pulled, held, shape, pulledOk, pulledC, changed⟩ :=
    reached.justified_counted sound later
  have moved : pulled.currentJustifiedCheckpoint ≠ counted.currentJustifiedCheckpoint :=
    fun same => changed (same.symm.trans pulledC)
  obtain ⟨⟨countedLe, countedGe⟩, ⟨total, totalOk⟩, rootRead⟩ :
      ((getCurrentEpoch counted).toNat ≤ store.justifiedCheckpoint.epoch.toNat + 1 ∧
        store.justifiedCheckpoint.epoch.toNat ≤ (getCurrentEpoch counted).toNat) ∧
      (∃ total, getTotalActiveBalance counted = .ok total) ∧
      getBlockRoot counted store.justifiedCheckpoint.epoch =
        .ok store.justifiedCheckpoint.root := by
    rcases processJustificationAndFinalization_reads pulledOk with ⟨-, same⟩ |
      ⟨late, _, _, total, _, _, _, _, totalOk, _, _, weighed⟩
    · exact (moved (same ▸ rfl)).elim
    rcases weighJustificationAndFinalization_currentJustified weighed with ⟨same, -⟩ |
      ⟨current, -, -, -, -, -, epochEq, rootOk⟩
    · exact (moved same).elim
    have rootRead : getBlockRoot counted store.justifiedCheckpoint.epoch =
        .ok store.justifiedCheckpoint.root := by
      rw [← pulledC]
      exact rootOk
    refine ⟨?_, ⟨total, totalOk⟩, rootRead⟩
    rw [← pulledC, epochEq]
    cases current
    · simp only [Bool.false_eq_true, ↓reduceIte, getPreviousEpoch_toNat]
      have := UInt64.lt_iff_toNat_lt.mp late
      simp only [GENESIS_EPOCH] at this
      omega
    · simp
  obtain ⟨baseFlags, basePending, baseEarly⟩ := reached.held_participation
    (UInt64.le_of_eq anchorSlot) positive window apart flags pending early held
  have shapeCopy := shape
  obtain ⟨state, path, cached, sameSlot⟩ : ∃ state,
      (state = base ∨ ∃ slot, processSlots config checks base slot = .ok state) ∧
        (counted = base ∨ processSlot state = .ok counted) ∧ state.slot = counted.slot := by
    rcases shapeCopy with rfl | ⟨state, -, -, -, -, -, path, -, countedOk⟩
    · exact ⟨counted, .inl rfl, .inl rfl, rfl⟩
    · exact ⟨state, path, .inr countedOk, (processSlot_slot countedOk).symm⟩
  have backed : TargetFlagsVoted ({vote | vote.2.target.epoch ≤ getCurrentEpoch anchorState} ∪
        store.votesBelow fork config checks root) counted ∧
      PendingVoted config ({vote | vote.2.target.epoch ≤ getCurrentEpoch anchorState} ∪
        store.votesBelow fork config checks root) counted := by
    rcases shape with rfl | ⟨state, -, -, -, -, -, path, -, countedOk⟩
    · exact ⟨baseFlags, basePending⟩
    · obtain ⟨stateFlags, statePending, -⟩ : TargetFlagsVoted _ state ∧
          PendingVoted config _ state ∧ JustifiedEarly state := by
        rcases path with rfl | ⟨_, slotsOk⟩
        · exact ⟨baseFlags, basePending, baseEarly⟩
        · exact votedParticipation_processSlots positive window apart baseFlags basePending
            baseEarly slotsOk
      exact ⟨stateFlags.of_processSlot positive window countedOk,
        statePending.of_processSlot countedOk⟩
  obtain ⟨reachedSlot, path'⟩ : ∃ reachedSlot,
      state = base ∨ processSlots config checks base reachedSlot = .ok state := by
    rcases path with same | ⟨reachedSlot, slotsOk⟩
    · exact ⟨0, .inl same⟩
    · exact ⟨reachedSlot, .inr slotsOk⟩
  have walk : store.getCheckpointBlock fork root store.justifiedCheckpoint.epoch =
      .ok store.justifiedCheckpoint.root :=
    (reached.counted_history anchorSlot anchorHeader anchorZero nonzero held path' cached
      (fun _ start startOk => by
        have startNat := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
        have epochLe := countedLe
        rw [getCurrentEpoch_toNat] at epochLe
        have slotLt := Nat.lt_div_mul_add (a := counted.slot.toNat) positive
        have spread := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat epochLe
        rw [Nat.add_mul, Nat.one_mul] at spread
        rw [startNat, sameSlot]
        omega)
      rootRead
      (fun start startOk => by
        have startNat := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
        have epochLt := laterNat
        rw [getCurrentEpoch_toNat] at epochLt
        have slotLt := Nat.lt_div_mul_add (a := anchorState.slot.toNat) positive
        have spread :=
          Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat (Nat.succ_le_of_lt epochLt)
        rw [Nat.succ_mul] at spread
        exact UInt64.le_iff_toNat_le.mpr (by rw [startNat]; omega))).2
  have bounds : 3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * stake (fun index => balanceAt counted index.toNat)
          (getActiveValidatorIndices counted (getCurrentEpoch counted)).toFinset ∧
      3 * stake (fun v => balanceAt counted v.toNat) {v ∈ quorumVoters counted | v ∉ J} <
        2 * total.toNat := by
    rcases shape with rfl | ⟨state, childRoot, child, childFound, parent, before, path, -,
      countedOk⟩
    · exact few root counted counted total held (.inl rfl) totalOk
    · obtain ⟨_, rfl⟩ := processSlot_ok countedOk
      rcases path with rfl | ⟨slot, slotsOk⟩
      · exact few root state state total held (.inl rfl) totalOk
      · exact few root base state total held (.inr ⟨slot, childRoot, child, childFound, parent, by
          rw [← (processSlots_slot slotsOk).2]
          exact UInt64.le_of_lt before, slotsOk⟩) totalOk
  obtain ⟨_, vote, member, voter, -, target⟩ :=
    processJustificationAndFinalization_exists_voter (· ∈ J) backed.1 backed.2 bounds.1
      (fun other otherOk => by
        cases Except.ok.inj (totalOk.symm.trans otherOk)
        exact bounds.2) pulledOk moved
  rw [pulledC] at target
  refine ⟨root, vote, member.resolve_left fun earlier => ?_, voter, target, by
    rw [target]; exact walk⟩
  have : vote.2.target.epoch ≤ getCurrentEpoch anchorState := earlier
  rw [target] at this
  exact absurd this (UInt64.not_le.mpr later)

end

section

open EthLib EthLib.Consensus Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset}

/-- A block that the state after the tip accepts names the tip as its parent. -/
private theorem parent_is_tip {checks : SignatureChecks}
    -- Premises for the internal replay step.
    (reachable : store.ReachableAt config anchorState anchorBlock)
    -- Premise `anchorSlot`.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- Premise `anchorHeader`.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    {tip : Root} {tipBlock : BeaconBlock preset fork}
    {state slotted after : BeaconState preset fork}
    -- Premise `found`.
    (found : store.blocks[tip]? = some ⟨fork, tipBlock⟩)
    -- Premise `stored`.
    (stored : store.blockStates[tip]? = some ⟨fork, state⟩)
    -- Premise `unfilled`.
    (unfilled : state.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- Premise `nonzero`.
    (nonzero : tipBlock.stateRoot ≠ Vector.replicate 32 0)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    -- Premise `slots`.
    (slots : processSlots config checks state block.slot = .ok slotted)
    -- Premise `processed`.
    (processed : processBlock config checks engine slotted block = .ok after) :
    -- Postcondition of the internal replay step.
    block.parentRoot = tip := by
  obtain ⟨-, headerSlot, proposer, parent, body⟩ :=
    reachable.blockState_latestBlockHeader anchorSlot anchorHeader found stored
  have hashed := reachable.blockState_root found stored
  have header := processSlots_latestBlockHeader_of_zero unfilled hashed nonzero slots
  obtain ⟨-, -, named⟩ := processBlock_parentRoot processed
  rw [header] at named
  have rooted := (BeaconBlock.hashTreeRoot_header body).trans (reachable.root found)
  simp only [headerSlot, proposer, parent] at named
  exact Except.ok.inj (named.symm.trans rooted)

/-- The next block of a valid chain passes the checks of the store that holds the chain. -/
private theorem next_valid (electra : .pectra ≤ fork) (gloas : fork < .glamsterdam)
    -- Premises for the internal replay step.
    (consensus : fork.consensus = fork)
    (reachable : store.ReachableAt config anchorState anchorBlock)
    {tip : Root} {tipBlock : BeaconBlock preset fork} {state after : BeaconState preset fork}
    -- Premise `found`.
    (found : store.blocks[tip]? = some ⟨fork, tipBlock⟩)
    -- Premise `stored`.
    (stored : store.blockStates[tip]? = some ⟨fork, state⟩)
    -- Premise `currentOk`.
    {current : Slot} (currentOk : store.getCurrentSlot config = .ok current)
    -- Premise `window`.
    (window : ∀ next ∈ config.nextConsensusFork fork,
      current.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- Premise `finalRead`.
    (finalRead : store.getCheckpointBlock fork tip store.finalizedCheckpoint.epoch =
      .ok store.finalizedCheckpoint.root)
    {finalSlot : Slot}
    -- Premise `finalOk`.
    (finalOk : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalSlot)
    -- Premise `finalLe`.
    (finalLe : finalSlot ≤ tipBlock.slot)
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork} {root : Root}
    -- Premise `inTime`.
    (inTime : signed.message.slot ≤ current) (onTip : signed.message.parentRoot = tip)
    -- Premise `above`.
    (above : tipBlock.slot < signed.message.slot)
    -- Premise `available`.
    (available : validateDataAvailability config sources signed.message root = .ok ())
    -- Premise `allowed`.
    (allowed : attesterSlashingsAllowed config signed.message = true)
    -- Premise `accepted`.
    (accepted : stateTransition config .bls sources.engine state signed true = .ok after) :
    -- Postcondition of the internal replay step.
    store.validateOnBlock config .bls sources signed root = .ok after := by
  have forked : store.forkedBlockState tip = .ok ⟨fork, state⟩ :=
    Store.forkedBlockState_ok_iff.mpr stored
  have late : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt gloas
  have payload : store.validateParentPayload signed.message = .ok () := by
    unfold Store.validateParentPayload
    rw [ite_eq_right late]
    rfl
  have across : stateTransitionAcross config .bls sources.engine ⟨fork, state⟩ signed true =
      .ok after := by
    rw [stateTransitionAcross_of_before consensus fun next scheduled =>
      (UInt64.le_iff_toNat_le.mp inTime).trans_lt (window next scheduled)]
    exact accepted
  have notBellatrix : fork ≠ .bellatrix := by
    rintro rfl
    exact absurd electra (by decide)
  have notFuture : ¬ current < signed.message.slot := UInt64.not_lt.mpr inTime
  have notOld : ¬ signed.message.slot ≤ finalSlot :=
    UInt64.not_le.mpr (UInt64.lt_of_le_of_lt finalLe above)
  unfold Store.validateOnBlock
  simp only [onTip, forked, payload, currentOk, notFuture, finalOk, notOld, finalRead, available,
    allowed,
    across, notBellatrix, bind, Except.bind, pure, Except.pure, Except.mapError, ne_eq,
    not_true_eq_false, ↓reduceIte, ↓reduceDIte]

end

section

open EthLib EthLib.Consensus Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset}

/-- What the votes of a block leave as it was, and the checkpoint states they never drop. -/
private structure Grown (store after : Store preset) : Prop where
  blocks : after.blocks = store.blocks
  states : after.blockStates = store.blockStates
  clock : after.getCurrentSlot config = store.getCurrentSlot config
  justified : after.justifiedCheckpoint = store.justifiedCheckpoint
  finalized : after.finalizedCheckpoint = store.finalizedCheckpoint
  kept : ∀ {c : Checkpoint} {state : ForkedBeaconState preset},
    store.checkpointState c = .ok state → after.checkpointState c = .ok state

private theorem Grown.refl (store : Store preset) : Grown (config := config) store store :=
  ⟨rfl, rfl, rfl, rfl, rfl, id⟩

private theorem Grown.trans {a b c : Store preset} (one : Grown (config := config) a b)
    (two : Grown (config := config) b c) : Grown (config := config) a c :=
  ⟨two.blocks.trans one.blocks, two.states.trans one.states, two.clock.trans one.clock,
    two.justified.trans one.justified, two.finalized.trans one.finalized,
    fun h => two.kept (one.kept h)⟩

/-- One vote of a block, which a node skips when its store refuses it. -/
private theorem grown_vote {checks : SignatureChecks} (attestation : Attestation preset fork)
    (source : AttestationSource fork) :
    Grown (config := config) store
      ((store.onAttestation config checks attestation source).toOption.getD store) := by
  cases attested : store.onAttestation config checks attestation source with
  | error _ => exact .refl _
  | ok after =>
    obtain ⟨-, blocks, states, same, -⟩ := Store.onAttestation_frame attested
    exact ⟨blocks, states, (Store.onAttestation_sameClock attested).getCurrentSlot,
      same.justified, same.finalized, fun held => Store.checkpointState_ok_iff.mpr
        (Store.onAttestation_checkpointStates_of_found attested
          (Store.checkpointState_ok_iff.mp held))⟩

/-- One vote of a block keeps a store reachable. -/
private theorem reached_vote {checks : SignatureChecks}
    (reached : store.ForwardReachableWith config checks anchorState anchorBlock)
    (attestation : Attestation preset fork) (source : AttestationSource fork) :
    ((store.onAttestation config checks attestation source).toOption.getD
      store).ForwardReachableWith config checks anchorState anchorBlock := by
  cases attested : store.onAttestation config checks attestation source with
  | error _ => exact reached
  | ok after => exact .attestation reached attested

/-- Replaying block votes preserves the store and records accepted targets. -/
private theorem replay_votes {checks : SignatureChecks} (source : AttestationSource fork)
    -- Premises for the internal replay step.
    (good : Attestation preset fork → Prop) :
    -- Postcondition of the internal replay step.
    ∀ (votes : List (Attestation preset fork)) {store : Store preset},
      store.ForwardReachableWith config checks anchorState anchorBlock →
      (∀ attestation ∈ votes, good attestation → ∀ later : Store preset,
        later.ForwardReachableWith config checks anchorState anchorBlock →
        Grown (config := config) store later → ∃ after targetState,
          later.onAttestation config checks attestation source = .ok after ∧
          after.checkpointState attestation.data.target = .ok ⟨fork, targetState⟩) →
      ∀ last, last = votes.foldl (fun store attestation =>
          (store.onAttestation config checks attestation source).toOption.getD store) store →
        last.ForwardReachableWith config checks anchorState anchorBlock ∧
        Grown (config := config) store last ∧
        ∀ attestation ∈ votes, good attestation → ∃ targetState,
          last.checkpointState attestation.data.target = .ok ⟨fork, targetState⟩
  | [], store, reached, _, _, eq => by
    subst eq
    exact ⟨reached, .refl _, fun _ member => by simp at member⟩
  | first :: rest, store, reached, accepts, last, eq => by
    have step := grown_vote (config := config) (store := store) (checks := checks) first source
    obtain ⟨final, grown, stored⟩ := replay_votes source good rest
      (reached_vote reached first source)
      (fun attestation member fine later laterReached laterGrown =>
        accepts attestation (List.mem_cons_of_mem _ member) fine later laterReached
          (step.trans laterGrown)) last eq
    refine ⟨final, step.trans grown, fun attestation member fine => ?_⟩
    rcases List.mem_cons.mp member with rfl | member
    · obtain ⟨after, targetState, attested, held⟩ :=
        accepts attestation List.mem_cons_self fine store reached (.refl _)
      refine ⟨targetState, grown.kept ?_⟩
      rw [attested]
      exact held
    · exact stored attestation member fine

/-- The finalized epoch starts at or before the highest ancestor block. -/
private theorem finalized_start_le_tip
    -- Premises for the internal replay step.
    (reached : store.ForwardReachableWith config .bls anchorState anchorBlock)
    -- Premise `anchorSlot`.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    {tipBlock : BeaconBlock preset fork}
    -- Premise `anchorLe`.
    (anchorLe : anchorBlock.slot ≤ tipBlock.slot)
    -- Premise `last`.
    (last : ∀ (root : Root) (block : BeaconBlock preset fork),
      store.blocks[root]? = some ⟨fork, block⟩ → block.slot ≤ tipBlock.slot)
    -- Premise `names`.
    (names : getCurrentEpoch anchorState < store.finalizedCheckpoint.epoch →
      ∃ (root : Root) (state : BeaconState preset fork),
        store.blockStates[root]? = some ⟨fork, state⟩ ∧
        store.finalizedCheckpoint.epoch ≤ getCurrentEpoch state) :
    -- Postcondition of the internal replay step.
    ∃ finalSlot, computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalSlot ∧
      finalSlot ≤ tipBlock.slot := by
  have tipDown := Nat.div_mul_le_self tipBlock.slot.toNat preset.SLOTS_PER_EPOCH.toNat
  have bound : store.finalizedCheckpoint.epoch.toNat ≤
      tipBlock.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    by_cases later : getCurrentEpoch anchorState < store.finalizedCheckpoint.epoch
    · obtain ⟨root, state, held, le⟩ := names later
      obtain ⟨forked, found⟩ := reached.reachable.known_of_blockState held
      obtain ⟨block, rfl⟩ := reached.reachable.block_of_fork found
      have slot := reached.reachable.blockState_slot_eq anchorSlot found held
      have := UInt64.le_iff_toNat_le.mp le
      rw [getCurrentEpoch_toNat, slot] at this
      exact this.trans (Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp (last _ _ found)))
    · obtain ⟨eq, -⟩ := reached.reachable.finalized_eq_anchor_of_epoch_le (UInt64.not_lt.mp later)
      rw [eq, getCurrentEpoch_toNat, ← anchorSlot]
      exact Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp anchorLe)
  have small := (Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat bound).trans tipDown
  have top := tipBlock.slot.toNat_lt
  obtain ⟨start, startNat⟩ := exists_toNat_eq
    (n := store.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat) (by omega)
  exact ⟨start, computeStartSlotAtEpoch_ok_iff.mpr ⟨by omega, startNat⟩,
    UInt64.le_iff_toNat_le.mpr (by omega)⟩

end

section

open EthLib EthLib.Consensus Base Uint64 Serialization.Ssz Models Models.Ffg

variable {fork : Fork} {anchorState : BeaconState Preset.mainnet fork}
  {anchorBlock : BeaconBlock Preset.mainnet fork}

/-- A block of the chain with what the node learns about it from outside. -/
private abbrev Entry (fork : Fork) :=
  BlockSources Preset.mainnet fork × SignedBeaconBlock Preset.mainnet fork

/-- The state transition accepts the blocks in turn, and gives the state after the last. -/
private def Chain (anchorState : BeaconState Preset.mainnet fork) (blocks : List (Entry fork))
    (state : BeaconState Preset.mainnet fork) : Prop :=
  blocks.foldlM (fun state (entry : Entry fork) =>
    stateTransition Config.mainnet .bls entry.1.engine state entry.2 true) anchorState = .ok state

/-- The premises on the chain, the anchor and the clock. -/
private structure Setup (anchorState : BeaconState Preset.mainnet fork)
    (anchorBlock : BeaconBlock Preset.mainnet fork) (blocks : List (Entry fork)) (current : Slot)
    (J : Set ValidatorIndex) [DecidablePred (· ∈ J)] (startEpoch count : Nat) : Prop where
  electra : .pectra ≤ fork
  gloas : fork < .glamsterdam
  consensus : fork.consensus = fork
  started : startEpoch ≤ 2 ^ 40
  holds : ChainHolds Config.mainnet (RunStart.mainnet startEpoch) BlockStep.mainnet (2 ^ 57)
    startEpoch count anchorState
  flags : TargetFlagsVoted Set.univ anchorState
  anchorSlot : anchorBlock.slot = anchorState.slot
  boundary : isStartSlotAtEpoch Preset.mainnet anchorBlock.slot = .ok true
  tied : ∃ bodyRoot, SszType.hashTreeRoot anchorBlock.body = .ok bodyRoot ∧
    anchorState.latestBlockHeader =
      { slot := anchorBlock.slot, proposerIndex := anchorBlock.proposerIndex,
        parentRoot := anchorBlock.parentRoot, stateRoot := Vector.replicate 32 0, bodyRoot }
  atFork : Config.mainnet.consensusForkAtEpoch (computeEpochAtSlot Preset.mainnet current) = fork
  early : ∀ next ∈ Config.mainnet.nextConsensusFork fork,
    current.toNat < next.2.toNat * Preset.mainnet.SLOTS_PER_EPOCH.toNat
  within : current.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 6500
  dependent : ∃ slot, computeShufflingDependentSlot Preset.mainnet
    (computeEpochAtSlot Preset.mainnet current) = .ok slot ∧ anchorBlock.slot ≤ slot
  inTime : ∀ entry ∈ blocks, entry.2.message.slot ≤ current
  nonzero : ∀ block ∈ anchorBlock :: blocks.map (·.2.message),
    block.stateRoot ≠ Vector.replicate 32 0
  hashed : ∀ block ∈ anchorBlock :: blocks.map (·.2.message),
    ∃ root, SszType.hashTreeRoot block = .ok root ∧ root ≠ anchorBlock.parentRoot
  apart : ((anchorBlock :: blocks.map (·.2.message)).map SszType.hashTreeRoot).Nodup
  available : ∀ entry ∈ blocks, ∀ root, SszType.hashTreeRoot entry.2.message = .ok root →
    validateDataAvailability Config.mainnet entry.1 entry.2.message root = .ok ()
  allowed : ∀ entry ∈ blocks, attesterSlashingsAllowed Config.mainnet entry.2.message = true
  bounded : ∀ entry ∈ blocks, BlockBounded BlockLimits.mainnet entry.2.message.body
  runs : ∀ before after state, blocks = before ++ after → Chain anchorState before state →
    SignersAtEnds Config.mainnet .bls ⟨fork, state⟩ (current.toNat - state.slot.toNat) ∧
    DrawsEnd Config.mainnet .bls ⟨fork, state⟩ (current.toNat - state.slot.toNat) ∧
    ∀ count spent, ChainReaches Config.mainnet .bls BlockLimits.mainnet ⟨fork, anchorState⟩
      count spent ⟨fork, state⟩ → spent ≤ BlockStep.mainnet.allowance
  stakes : ∀ before after base, blocks = before ++ after → Chain anchorState before base →
    ∀ state total, (state = base ∨ ∃ slot ≤ current,
      processSlots Config.mainnet .bls base slot = .ok state) →
      getTotalActiveBalance state = .ok total →
      3 * Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat <
          2 * stake (fun index => balanceAt state index.toNat)
            (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ∧
        3 * Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 * total.toNat ∧
        3 * stake (fun v => balanceAt state v.toNat) {v ∈ quorumVoters state | v ∉ J} <
          2 * total.toNat
  seen : ∀ before entry after parent advanced, blocks = before ++ entry :: after →
    Chain anchorState before parent →
    processSlots Config.mainnet .bls parent entry.2.message.slot = .ok advanced →
    ∀ vote ∈ blockVotes Config.mainnet advanced entry.2.message, vote.1 ∈ J →
      getCurrentEpoch anchorState < vote.2.target.epoch →
      getBlockRoot advanced vote.2.target.epoch = .ok vote.2.target.root ∧
      ∃ block ∈ anchorBlock :: before.map (·.2.message),
        SszType.hashTreeRoot block = .ok vote.2.beaconBlockRoot ∧ block.slot ≤ vote.2.slot ∧
        (vote.2.beaconBlockRoot = vote.2.target.root ∨
          vote.2.target.epoch ≤ computeEpochAtSlot Preset.mainnet block.slot)

/-- What the store of the node satisfies after the blocks `before`, whose last state is `state`. -/
private structure Inv (anchorState : BeaconState Preset.mainnet fork)
    (anchorBlock : BeaconBlock Preset.mainnet fork) (current : Slot) (J : Set ValidatorIndex)
    (before : List (Entry fork)) (state : BeaconState Preset.mainnet fork)
    (store : Store Preset.mainnet) : Prop where
  reached : store.ForwardReachableWith Config.mainnet .bls anchorState anchorBlock
  clock : store.getCurrentSlot Config.mainnet = .ok current
  known : ∀ block ∈ anchorBlock :: before.map (·.2.message), ∃ root,
    SszType.hashTreeRoot block = .ok root ∧ store.blocks[root]? = some ⟨fork, block⟩
  only : ∀ (root : Root) (block : BeaconBlock Preset.mainnet fork),
    store.blocks[root]? = some ⟨fork, block⟩ → block ∈ anchorBlock :: before.map (·.2.message)
  tip : ∃ root block, store.blocks[root]? = some ⟨fork, block⟩ ∧
    store.blockStates[root]? = some ⟨fork, state⟩ ∧
    ∀ (other : Root) (held : BeaconBlock Preset.mainnet fork),
      store.blocks[other]? = some ⟨fork, held⟩ → held.slot ≤ block.slot ∧
        store.isAncestor fork ⟨root, .pending⟩ ⟨other, .pending⟩ = .ok true
  states : ∀ (root : Root) (base : BeaconState Preset.mainnet fork),
    store.blockStates[root]? = some ⟨fork, base⟩ →
      ∃ first rest, before = first ++ rest ∧ Chain anchorState first base
  start : ∃ (c : Checkpoint) (held : BeaconState Preset.mainnet fork),
    c.epoch = getCurrentEpoch anchorState ∧ store.checkpointState c = .ok ⟨fork, held⟩ ∧
      (store.justifiedCheckpoint = c ∨ c.epoch < store.justifiedCheckpoint.epoch)
  voted : ∀ (root : Root) (block : BeaconBlock Preset.mainnet fork)
    (parent advanced : BeaconState Preset.mainnet fork),
    store.blocks[root]? = some ⟨fork, block⟩ →
    store.blockStates[block.parentRoot]? = some ⟨fork, parent⟩ →
    processSlots Config.mainnet .bls parent block.slot = .ok advanced →
    ∀ vote ∈ blockVotes Config.mainnet advanced block, vote.1 ∈ J →
      getCurrentEpoch anchorState < vote.2.target.epoch → ∃ held,
        store.checkpointState vote.2.target = .ok ⟨fork, held⟩

section Facts

variable {blocks before after : List (Entry fork)} {current : Slot} {J : Set ValidatorIndex}
  [DecidablePred (· ∈ J)] {startEpoch count : Nat} {state : BeaconState Preset.mainnet fork}
  {store : Store Preset.mainnet}

private theorem Setup.header
    (setup : Setup anchorState anchorBlock blocks current J startEpoch count) :
    (anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot) ∧
    anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0 := by
  obtain ⟨bodyRoot, body, header⟩ := setup.tied
  rw [header]
  exact ⟨⟨rfl, rfl, rfl, body⟩, rfl⟩

private theorem Inv.nonzero (inv : Inv anchorState anchorBlock current J before state store)
    (setup : Setup anchorState anchorBlock blocks current J startEpoch count)
    (split : blocks = before ++ after) :
    ∀ (root : Root) (block : ForkedBeaconBlock Preset.mainnet),
      store.blocks[root]? = some block → block.stateRoot ≠ Vector.replicate 32 0 := by
  intro root block found
  obtain ⟨value, rfl⟩ := inv.reached.reachable.block_of_fork found
  refine setup.nonzero value ?_
  rcases List.mem_cons.mp (inv.only _ _ found) with rfl | member
  · exact List.mem_cons_self
  · rw [split, List.map_append]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ member)

/-- The store holds the state of its justified checkpoint. -/
private theorem Inv.justifiedHeld (inv : Inv anchorState anchorBlock current J before state store)
    (setup : Setup anchorState anchorBlock blocks current J startEpoch count)
    (split : blocks = before ++ after) :
    ∃ held, store.checkpointState store.justifiedCheckpoint = .ok ⟨fork, held⟩ := by
  obtain ⟨c, first, epoch, firstHeld, same | later⟩ := inv.start
  · exact ⟨first, same ▸ firstHeld⟩
  have reachable := inv.reached.reachable
  have altair : ¬ fork < .altair := Nat.not_lt_of_le (Nat.le_trans (by decide) setup.electra)
  obtain ⟨current', currentOk', blocksLe, -⟩ := inv.reached.forwardReachable.slots_le_current
    (by decide) (UInt64.le_of_eq setup.anchorSlot)
  obtain rfl : current = current' := Except.ok.inj (inv.clock.symm.trans currentOk')
  obtain ⟨root, vote, below, member, target, -⟩ := justified_has_voter (J := J) inv.reached
    setup.holds.invariant setup.anchorSlot setup.header.1 setup.header.2
    (inv.nonzero setup split) (by decide) (by decide) (by decide) setup.flags
    (fun late => absurd late altair) setup.holds.early
    (fun root base state total held shape totalOk => by
      obtain ⟨one, two, eq, chain⟩ := inv.states _ _ held
      have bounds := setup.stakes one (two ++ after) base (by rw [split, eq, List.append_assoc])
        chain state total (shape.imp id fun ⟨slot, childRoot, child, found, _, le, ran⟩ =>
          ⟨slot, UInt64.le_trans le (blocksLe _ _ found), ran⟩) totalOk
      exact ⟨bounds.1, bounds.2.2⟩)
    (epoch ▸ later)
  obtain ⟨blockRoot, block, parent, advanced, found, -, parentHeld, slotsOk, cast⟩ := below
  rw [← target]
  exact inv.voted _ _ _ _ found parentHeld slotsOk vote cast member
    (by rw [target]; exact epoch ▸ later)

end Facts

end

section

open EthLib EthLib.Consensus Base Uint64 Serialization.Ssz Models Models.Ffg

section Step

variable {fork : Fork} {anchorState : BeaconState Preset.mainnet fork} {blocks : List (Entry fork)}
  {anchorBlock : BeaconBlock Preset.mainnet fork}
  {blocks before after : List (Entry fork)} {current : Slot} {J : Set ValidatorIndex}
  [DecidablePred (· ∈ J)] {startEpoch count : Nat} {state : BeaconState Preset.mainnet fork}
  {store : Store Preset.mainnet}

private theorem Inv.unknown (inv : Inv anchorState anchorBlock current J before state store)
    (setup : Setup anchorState anchorBlock blocks current J startEpoch count)
    (split : blocks = before ++ after) : store.blocks[anchorBlock.parentRoot]? = none := by
  cases found : store.blocks[anchorBlock.parentRoot]? with
  | none => rfl
  | some block =>
    obtain ⟨value, rfl⟩ := inv.reached.reachable.block_of_fork found
    have member : value ∈ anchorBlock :: blocks.map (·.2.message) := by
      rcases List.mem_cons.mp (inv.only _ _ found) with rfl | member
      · exact List.mem_cons_self
      · rw [split, List.map_append]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ member)
    obtain ⟨root, hashed, other⟩ := setup.hashed value member
    exact absurd (Except.ok.inj (hashed.symm.trans (inv.reached.reachable.root found))) other

omit [DecidablePred (· ∈ J)] in
/-- Every held state keeps the invariant of the state transition. -/
private theorem held_invariant (inv : Inv anchorState anchorBlock current J before state store)
    -- Premises for the internal replay step.
    (sound : Invariant anchorState) {root : Root} {base : BeaconState Preset.mainnet fork}
    (held : store.blockStates[root]? = some ⟨fork, base⟩) : Invariant base :=
  inv.reached.reachable.blockState_induction inv.reached.blockStatesFromParents
    (fun _ state => Invariant state) (fun _ _ => sound)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ transitioned prior =>
      (stateTransition_invariant prior transitioned).1) held

/-- The chain of the last block goes through the finalized checkpoint, which is not after it. -/
private theorem Inv.final (inv : Inv anchorState anchorBlock current J before state store)
    (setup : Setup anchorState anchorBlock blocks current J startEpoch count)
    -- Premise `split`.
    (split : blocks = before ++ after) {tip : Root} {block : BeaconBlock Preset.mainnet fork}
    -- Premise `found`.
    (found : store.blocks[tip]? = some ⟨fork, block⟩)
    -- Premise `above`.
    (above : ∀ (other : Root) (held : BeaconBlock Preset.mainnet fork),
      store.blocks[other]? = some ⟨fork, held⟩ → held.slot ≤ block.slot ∧
        store.isAncestor fork ⟨tip, .pending⟩ ⟨other, .pending⟩ = .ok true) :
    -- Postcondition of the internal replay step.
    store.getCheckpointBlock fork tip store.finalizedCheckpoint.epoch =
      .ok store.finalizedCheckpoint.root ∧
    ∃ slot, computeStartSlotAtEpoch Preset.mainnet store.finalizedCheckpoint.epoch = .ok slot ∧
      slot ≤ block.slot := by
  have reachable := inv.reached.reachable
  have sound := setup.holds.invariant
  have anchorLe := UInt64.le_of_eq setup.anchorSlot
  have notZero : SszType.hashTreeRoot anchorState ≠ .ok (Vector.replicate 32 0) := by
    intro zero
    obtain ⟨root, -, anchorFound⟩ := reachable.anchor_known
    obtain ⟨kept, keptFound, isAnchor, -⟩ := reachable.blockStatesFromParents anchorFound
    rw [isAnchor rfl] at keptFound
    exact setup.nonzero _ List.mem_cons_self
      (Except.ok.inj ((reachable.blockState_root anchorFound keptFound).symm.trans zero))
  have named : getCurrentEpoch anchorState < store.finalizedCheckpoint.epoch →
      ∃ (root : Root) (base : BeaconState Preset.mainnet fork),
        store.blockStates[root]? = some ⟨fork, base⟩ ∧
        store.finalizedCheckpoint.epoch ≤ getCurrentEpoch base ∧
        store.getCheckpointBlock fork root store.finalizedCheckpoint.epoch =
          .ok store.finalizedCheckpoint.root := by
    intro later
    rcases reachable.finalized_origins _ (.inl rfl) with ⟨_, -, same⟩ | ⟨root, base, held, same⟩ |
      ⟨root, base, pulled, held, run, same⟩
    · rw [same] at later
      exact absurd later (UInt64.lt_irrefl _)
    · have good := held_invariant inv sound held
      refine ⟨root, base, held, ?_, ((reachable.getCheckpointBlock_of_blockState sound anchorLe
        (by decide) (by decide) held (.inl (by simp [same])) later).resolve_right notZero).1⟩
      rw [same]
      exact UInt64.le_trans good.ordered.1 (UInt64.le_trans good.ordered.2
        (UInt64.le_trans good.settled (getPreviousEpoch_le base)))
    · have good := held_invariant inv sound held
      refine ⟨root, base, held, ?_, ((reachable.getCheckpointBlock_of_blockState sound anchorLe
        (by decide) (by decide) held (.inr ⟨pulled, run, by simp [same]⟩) later).resolve_right
          notZero).1⟩
      have settled := processJustificationAndFinalization_finalizedSettled good.ordered
        good.settled run
      have slot := processJustificationAndFinalization_slot run
      rw [same]
      refine UInt64.le_trans settled (UInt64.le_trans (getPreviousEpoch_le pulled) ?_)
      rw [getCurrentEpoch, getCurrentEpoch, slot]
      exact UInt64.le_refl _
  obtain ⟨anchorRoot, anchorHash, anchorFound⟩ := reachable.anchor_known
  obtain ⟨slot, slotOk, le⟩ := finalized_start_le_tip inv.reached setup.anchorSlot
    (above _ _ anchorFound).1 (fun _ _ held => (above _ _ held).1)
    (fun later => by
      obtain ⟨root, base, held, le, -⟩ := named later
      exact ⟨root, base, held, le⟩)
  refine ⟨?_, slot, slotOk, le⟩
  by_cases later : getCurrentEpoch anchorState < store.finalizedCheckpoint.epoch
  · obtain ⟨root, base, held, le, read⟩ := named later
    obtain ⟨forked, rootFound⟩ := reachable.known_of_blockState held
    obtain ⟨value, rfl⟩ := reachable.block_of_fork rootFound
    refine Store.getCheckpointBlock_of_ancestor_epoch rootFound (above _ _ rootFound).2 ?_ read
    have := UInt64.le_iff_toNat_le.mp le
    rw [getCurrentEpoch, reachable.blockState_slot_eq setup.anchorSlot rootFound held] at this
    exact this
  · obtain ⟨epochEq, hashed⟩ :=
      reachable.finalized_eq_anchor_of_epoch_le (UInt64.not_lt.mp later)
    rw [epochEq]
    exact reachable.getCheckpointBlock_anchor setup.anchorSlot setup.boundary
      (inv.unknown setup split) found hashed

/-- The handler adds the next block of the chain, at a root that the store did not hold. -/
private theorem Inv.adds {entry : Entry fork} {rest : List (Entry fork)}
    -- Premises for the internal replay step.
    (inv : Inv anchorState anchorBlock current J before state store)
    {blocks : List (Entry fork)}
    (setup : Setup anchorState anchorBlock blocks current J startEpoch count)
    -- Premise `split`.
    (split : blocks = before ++ entry :: rest) (chain : Chain anchorState before state)
    {next : BeaconState Preset.mainnet fork}
    -- Premise `accepted`.
    (accepted : stateTransition Config.mainnet .bls entry.1.engine state entry.2 true =
      .ok next) :
    -- Postcondition of the internal replay step.
    ∃ (added : Store Preset.mainnet) (root : Root),
      store.onBlock Config.mainnet .bls entry.1 entry.2 = .ok added ∧
      SszType.hashTreeRoot entry.2.message = .ok root ∧ store.blocks[root]? = none ∧
      added.blocks = store.blocks.insert root ⟨fork, entry.2.message⟩ ∧
      added.blockStates = store.blockStates.insert root ⟨fork, next⟩ ∧
      store.blockStates[entry.2.message.parentRoot]? = some ⟨fork, state⟩ ∧
      ∃ tip block, entry.2.message.parentRoot = tip ∧
        store.blocks[tip]? = some ⟨fork, block⟩ ∧ block.slot < entry.2.message.slot ∧
        ∀ (other : Root) (held : BeaconBlock Preset.mainnet fork),
          store.blocks[other]? = some ⟨fork, held⟩ → held.slot ≤ block.slot ∧
            store.isAncestor fork ⟨tip, .pending⟩ ⟨other, .pending⟩ = .ok true := by
  have reachable := inv.reached.reachable
  obtain ⟨tip, block, found, stored, above⟩ := inv.tip
  obtain ⟨run, resultEq⟩ := stateTransition_steps accepted
  have stateSlot := reachable.blockState_slot_eq setup.anchorSlot found stored
  have later : block.slot < entry.2.message.slot := by
    have := (processSlots_slot run.advancedOk).1
    rw [stateSlot] at this
    exact this
  have member : entry ∈ blocks := by rw [split]; simp
  have messageIn : entry.2.message ∈ anchorBlock :: blocks.map (·.2.message) :=
    List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun e : Entry fork => e.2.message) member)
  have unfilled : state.latestBlockHeader.stateRoot = Vector.replicate 32 0 := by
    by_cases same : block = anchorBlock
    · obtain ⟨kept, keptFound, isAnchor, -⟩ := reachable.blockStatesFromParents found
      simp only [stored, Option.some.injEq, ForkedBeaconState.mk.injEq, heq_eq_eq, true_and]
        at keptFound
      rw [keptFound, isAnchor same]
      exact setup.header.2
    · obtain ⟨-, -, bodyRoot, -, header⟩ := reachable.blockState_header found stored same
      rw [header]
  have onTip : entry.2.message.parentRoot = tip :=
    parent_is_tip reachable setup.anchorSlot setup.header.1 found stored unfilled
      (inv.nonzero setup split _ _ found) run.advancedOk run.block.processedOk
  obtain ⟨finalRead, finalSlot, finalOk, finalLe⟩ := inv.final setup split found above
  obtain ⟨root, hashed, -⟩ := setup.hashed _ messageIn
  have valid := next_valid setup.electra setup.gloas setup.consensus reachable found stored
    inv.clock setup.early finalRead finalOk finalLe (setup.inTime _ member) onTip later
    (setup.available _ member root hashed) (setup.allowed _ member) accepted
  have fresh : store.blocks[root]? = none := by
    cases other : store.blocks[root]? with
    | none => rfl
    | some held =>
      obtain ⟨value, rfl⟩ := reachable.block_of_fork other
      have distinct := setup.apart
      rw [split, List.map_append, ← List.cons_append, List.map_append, List.map_cons,
        List.map_cons] at distinct
      refine absurd rfl ((List.nodup_append.mp distinct).2.2 (.ok root) ?_ (.ok root) ?_)
      · rw [← reachable.root other]
        exact List.mem_map_of_mem (f := SszType.hashTreeRoot) (inv.only _ _ other)
      · rw [← hashed]
        exact List.mem_cons_self
  obtain ⟨justified, justifiedHeld⟩ := inv.justifiedHeld setup split
  obtain ⟨dependent, dependentOk, anchorLe⟩ := setup.dependent
  have runsHeld : ∀ (root : Root) (base : BeaconState Preset.mainnet fork),
      store.blockStates[root]? = some ⟨fork, base⟩ →
      SignersAtEnds Config.mainnet .bls ⟨fork, base⟩ (current.toNat - base.slot.toNat) ∧
      DrawsEnd Config.mainnet .bls ⟨fork, base⟩ (current.toNat - base.slot.toNat) ∧
      ∀ count spent, ChainReaches Config.mainnet .bls BlockLimits.mainnet ⟨fork, anchorState⟩
        count spent ⟨fork, base⟩ → spent ≤ BlockStep.mainnet.allowance := by
    intro root base held
    obtain ⟨one, two, eq, first⟩ := inv.states _ _ held
    exact setup.runs one (two ++ entry :: rest) base (by rw [split, eq, List.append_assoc]) first
  have chainNext : Chain anchorState (before ++ [entry]) next := by
    unfold Chain at chain ⊢
    rw [List.foldlM_append, chain]
    simp only [List.foldlM_cons, List.foldlM_nil, accepted, bind, Except.bind, pure, Except.pure]
  have splitNext : blocks = (before ++ [entry]) ++ rest := by rw [split]; simp
  obtain ⟨added, addedOk⟩ := inv.reached.onBlock_exists_mainnet setup.electra setup.gloas
    (UInt64.le_of_eq setup.anchorSlot) setup.boundary (inv.unknown setup split) setup.started
    setup.holds setup.flags inv.clock setup.atFork setup.within dependentOk anchorLe
    (fun other held otherFound differs => by
      rcases List.mem_cons.mp (inv.only _ _ otherFound) with same | inside
      · exact absurd same differs
      · obtain ⟨e, eIn, rfl⟩ := List.mem_map.mp inside
        exact setup.bounded e (by rw [split]; exact List.mem_append_left _ eIn))
    (fun r s h => (runsHeld r s h).2.2) (fun r s h => (runsHeld r s h).1)
    (fun r s h => (runsHeld r s h).2.1) justifiedHeld hashed valid (setup.bounded _ member)
    (setup.runs _ _ _ splitNext chainNext).2.2
    (fun total totalOk => (setup.stakes _ _ _ splitNext chainNext next total (.inl rfl)
      totalOk).2.1)
  have parentHeld : store.blockStates[entry.2.message.parentRoot]? = some ⟨fork, state⟩ := by
    rw [onTip]
    exact stored
  refine ⟨added, root, addedOk, hashed, fresh, ?_⟩
  have held : added.blocks[root]? = some ⟨fork, entry.2.message⟩ :=
    (Store.onBlock_new hashed (by
      rw [Std.TreeMap.contains_iff_mem, Std.TreeMap.mem_iff_isSome_getElem?, fresh]
      simp) addedOk).2.1
  rcases Store.onBlock_same_or_insert addedOk with same | ⟨root', hashed', -, blocksEq, pre, made,
    preFound, across, statesEq⟩
  · rw [same, fresh] at held
    cases held
  · cases Except.ok.inj (hashed.symm.trans hashed')
    rw [parentHeld, Option.some.injEq] at preFound
    subst preFound
    rw [stateTransitionAcross_of_before setup.consensus fun next scheduled =>
      (UInt64.le_iff_toNat_le.mp (setup.inTime _ member)).trans_lt (setup.early next scheduled),
      accepted, Except.ok.injEq] at across
    subst across
    exact ⟨blocksEq, statesEq, parentHeld, tip, block, onTip, found, later, above⟩

end Step

end

section

open EthLib EthLib.Consensus Base Uint64 Serialization.Ssz Models Models.Ffg

section Replay

variable {fork : Fork} {anchorState : BeaconState Preset.mainnet fork} {blocks : List (Entry fork)}
  {anchorBlock : BeaconBlock Preset.mainnet fork}
  {blocks before after : List (Entry fork)} {current : Slot} {J : Set ValidatorIndex}
  [DecidablePred (· ∈ J)] {startEpoch count : Nat} {state : BeaconState Preset.mainnet fork}
  {store : Store Preset.mainnet}

/-- The checkpoint read of a block goes through each ancestor that is not before the epoch. -/
private theorem read_at_ancestor {preset : Preset} {store : Store preset}
    {tip root checkpoint : Root}
    -- Premises for the internal replay step.
    {block : ForkedBeaconBlock preset} {epoch : Epoch} {boundary : Slot}
    -- Premise `known`.
    (known : store.blocks[root]? = some block)
    -- Premise `descends`.
    (descends : store.isAncestor fork ⟨tip, .pending⟩ ⟨root, .pending⟩ = .ok true)
    -- Premise `boundaryOk`.
    (boundaryOk : computeStartSlotAtEpoch preset epoch = .ok boundary)
    -- Premise `earlier`.
    (earlier : boundary ≤ block.slot)
    -- Premise `read`.
    (read : store.getCheckpointBlock fork tip epoch = .ok checkpoint) :
    -- Postcondition of the internal replay step.
    store.getCheckpointBlock fork root epoch = .ok checkpoint := by
  obtain ⟨reached, walk, rooted⟩ := Store.getAncestor_of_isAncestor known descends
  have through := Store.getAncestor_trans earlier walk
  have rootWalk := Store.getAncestor_root (fork := fork) (store := store) ⟨tip, .pending⟩ .pending
    boundary
  have reachedWalk := Store.getAncestor_root (fork := fork) (store := store) reached .pending
    boundary
  rw [rooted] at reachedWalk
  simp only [Store.getCheckpointBlock, boundaryOk, Except.mapError, bind, Except.bind] at read ⊢
  change ((fun x => x.root) <$> store.getAncestor fork ⟨tip, .pending⟩ boundary) =
    .ok checkpoint at read
  change ((fun x => x.root) <$> store.getAncestor fork ⟨root, .pending⟩ boundary) =
    .ok checkpoint
  rw [← reachedWalk, ← through]
  exact read

/-- One block of the chain and the votes that it carries keep the invariant. -/
private theorem Inv.step {entry : Entry fork} {blocks before rest : List (Entry fork)}
    -- Premises for the internal replay step.
    (inv : Inv anchorState anchorBlock current J before state store)
    (setup : Setup anchorState anchorBlock blocks current J startEpoch count)
    -- Premise `split`.
    (split : blocks = before ++ entry :: rest) (chain : Chain anchorState before state)
    {next : BeaconState Preset.mainnet fork}
    -- Premise `accepted`.
    (accepted : stateTransition Config.mainnet .bls entry.1.engine state entry.2 true =
      .ok next) :
    -- Postcondition of the internal replay step.
    ∃ added root, store.onBlock Config.mainnet .bls entry.1 entry.2 = .ok added ∧
      SszType.hashTreeRoot entry.2.message = .ok root ∧
      Inv anchorState anchorBlock current J (before ++ [entry]) next
        (entry.2.message.body.attestations.data.toList.foldl (fun store attestation =>
          (store.onAttestation Config.mainnet .bls attestation
            (.block fun _ => root)).toOption.getD store) added) := by
  have reachable := inv.reached.reachable
  have anchorLe := UInt64.le_of_eq setup.anchorSlot
  obtain ⟨added, root, addedOk, hashed, fresh, blocksEq, statesEq, parentHeld, tip, block, onTip,
    found, later, above⟩ := inv.adds setup split chain accepted
  have reachedAdded : added.ForwardReachableWith Config.mainnet .bls anchorState anchorBlock :=
    .block inv.reached addedOk
  have clockAdded : added.getCurrentSlot Config.mainnet = .ok current :=
    (Store.onBlock_sameClock addedOk).getCurrentSlot.trans inv.clock
  have checkpointsEq := (Store.onBlock_checkpointStates_latestMessages addedOk).1
  have keptAdded : ∀ {c : Checkpoint} {s : ForkedBeaconState Preset.mainnet},
      store.checkpointState c = .ok s → added.checkpointState c = .ok s := by
    intro c s held
    rw [Store.checkpointState_ok_iff] at held ⊢
    rw [checkpointsEq]
    exact held
  have blocksKept : ∀ {r : Root} {b : ForkedBeaconBlock Preset.mainnet},
      store.blocks[r]? = some b → added.blocks[r]? = some b :=
    fun held => Store.onBlock_blocks_of_found addedOk held
  have addedBlock : ∀ (r : Root) (b : ForkedBeaconBlock Preset.mainnet),
      added.blocks[r]? = some b → (r = root ∧ b = ⟨fork, entry.2.message⟩) ∨
        (r ≠ root ∧ store.blocks[r]? = some b) := by
    intro r b held
    rw [blocksEq, getElem?_insert_root] at held
    split at held
    · rename_i same
      cases held
      exact .inl ⟨same.symm, rfl⟩
    · rename_i other
      exact .inr ⟨fun same => other same.symm, held⟩
  have stateFresh : ∀ {r : Root} {s : ForkedBeaconState Preset.mainnet},
      store.blockStates[r]? = some s → r ≠ root := by
    rintro r ⟨f, s⟩ held rfl
    obtain rfl := reachable.fork_of_blockState held
    obtain ⟨_, known⟩ := reachable.known_of_blockState held
    rw [fresh] at known
    cases known
  have addedState : ∀ (r : Root) (s : ForkedBeaconState Preset.mainnet),
      added.blockStates[r]? = some s → (r = root ∧ s = ⟨fork, next⟩) ∨
        (r ≠ root ∧ store.blockStates[r]? = some s) := by
    intro r s held
    rw [statesEq, getElem?_insert_root] at held
    split at held
    · rename_i same
      cases held
      exact .inl ⟨same.symm, rfl⟩
    · rename_i other
      exact .inr ⟨fun same => other same.symm, held⟩
  have statesKept : ∀ {r : Root} {s : ForkedBeaconState Preset.mainnet},
      store.blockStates[r]? = some s → added.blockStates[r]? = some s := by
    intro r s held
    rw [statesEq, getElem?_insert_root, ite_eq_right fun same => stateFresh held same.symm]
    exact held
  have member : entry ∈ blocks := by rw [split]; simp
  obtain ⟨run, resultEq⟩ := stateTransition_steps accepted
  obtain ⟨justified, justifiedHeld⟩ := inv.justifiedHeld setup (after := entry :: rest) split
  have runsHeld : ∀ (root : Root) (base : BeaconState Preset.mainnet fork),
      store.blockStates[root]? = some ⟨fork, base⟩ →
      SignersAtEnds Config.mainnet .bls ⟨fork, base⟩ (current.toNat - base.slot.toNat) ∧
      DrawsEnd Config.mainnet .bls ⟨fork, base⟩ (current.toNat - base.slot.toNat) ∧
      ∀ count spent, ChainReaches Config.mainnet .bls BlockLimits.mainnet ⟨fork, anchorState⟩
        count spent ⟨fork, base⟩ → spent ≤ BlockStep.mainnet.allowance := by
    intro root base held
    obtain ⟨one, two, eq, first⟩ := inv.states _ _ held
    exact setup.runs one (two ++ entry :: rest) base (by rw [split, eq, List.append_assoc]) first
  obtain ⟨-, -, -, advance, -⟩ := inv.reached.heldStates_fit_and_advance_mainnet setup.consensus
    anchorLe setup.started setup.holds inv.clock setup.early setup.within
    (fun other held otherFound differs => by
      rcases List.mem_cons.mp (inv.only _ _ otherFound) with same | inside
      · exact absurd same differs
      · obtain ⟨e, eIn, rfl⟩ := List.mem_map.mp inside
        exact setup.bounded e (by rw [split]; exact List.mem_append_left _ eIn))
    (fun r s h => (runsHeld r s h).2.2) (fun r s h => (runsHeld r s h).1)
    (fun r s h => (runsHeld r s h).2.1) (fun _ _ _ steps below _ nextOk gloas => absurd gloas (by
      rw [advanceSlotsAcross_fork_of_before setup.early steps (by omega) nextOk]
      exact Nat.not_le_of_lt setup.gloas))
    justifiedHeld
  have chainNext : Chain anchorState (before ++ [entry]) next := by
    unfold Chain at chain ⊢
    rw [List.foldlM_append, chain]
    simp only [List.foldlM_cons, List.foldlM_nil, accepted, bind, Except.bind, pure, Except.pure]
  -- A vote of the group inside the block is accepted, whatever votes were handled before it.
  let good : Attestation Preset.mainnet fork → Prop := fun attestation =>
    getCurrentEpoch anchorState < attestation.data.target.epoch ∧
      ∃ vote ∈ attestationVotes Config.mainnet run.advanced attestation, vote.1 ∈ J
  have accepts : ∀ attestation ∈ entry.2.message.body.attestations.data.toList,
      good attestation → ∀ late : Store Preset.mainnet,
      late.ForwardReachableWith Config.mainnet .bls anchorState anchorBlock →
      Grown (config := Config.mainnet) added late → ∃ done targetState,
        late.onAttestation Config.mainnet .bls attestation (.block fun _ => root) = .ok done ∧
        done.checkpointState attestation.data.target = .ok ⟨fork, targetState⟩ := by
    rintro attestation inside ⟨epochLt, vote, cast, inGroup⟩ late lateReached grown
    have included := Array.mem_toList_iff.mp inside
    have data : vote.2 = attestation.data := cast.1
    obtain ⟨read, seen, seenIn, seenHash, seenLe, near⟩ := setup.seen before entry rest state
      run.advanced split chain run.advancedOk vote ⟨attestation, included, cast⟩ inGroup
      (by rw [data]; exact epochLt)
    rw [data] at read seenHash seenLe near
    obtain ⟨start, startOk, startRead⟩ := getBlockRoot_ok_iff.mp read
    have startNat := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
    have anchorStart : anchorState.slot ≤ start := by
      have lt := UInt64.lt_iff_toNat_lt.mp epochLt
      rw [getCurrentEpoch_toNat] at lt
      have slotLt := Nat.lt_div_mul_add (a := anchorState.slot.toNat)
        (b := Preset.mainnet.SLOTS_PER_EPOCH.toNat) (by decide)
      have spread := Nat.mul_le_mul_right Preset.mainnet.SLOTS_PER_EPOCH.toNat
        (Nat.succ_le_of_lt lt)
      rw [Nat.succ_mul] at spread
      exact UInt64.le_iff_toNat_le.mpr (by rw [startNat]; omega)
    have walkRoot := walk_of_read inv.reached anchorLe (inv.nonzero setup split) setup.tied
      parentHeld (lookaheadState_eq_ok_iff.mpr
        (.inl ⟨(processSlots_slot run.advancedOk).1, run.advancedOk⟩)) startRead anchorStart
    have walk : store.getCheckpointBlock fork entry.2.message.parentRoot
        attestation.data.target.epoch = .ok attestation.data.target.root := by
      simp only [Store.getCheckpointBlock, startOk, Except.mapError, bind, Except.bind]
      exact walkRoot
    obtain ⟨seenRoot, seenHash', seenFound⟩ := inv.known seen seenIn
    cases Except.ok.inj (seenHash.symm.trans seenHash')
    have votedWalk : store.getCheckpointBlock fork attestation.data.beaconBlockRoot
        attestation.data.target.epoch = .ok attestation.data.target.root := by
      rcases near with same | epochLe
      · rw [same]
        obtain ⟨_, -, -, self⟩ := Store.getCheckpointBlock_self (by decide) walk
        exact self
      · refine read_at_ancestor seenFound ?_ startOk
          (computeStartSlotAtEpoch_le_of_epoch_le startOk (UInt64.le_iff_toNat_le.mp epochLe)) walk
        rw [onTip]
        exact (above _ _ seenFound).2
    obtain ⟨_, _, _, targetKnown, _, _⟩ := Store.isAncestor_of_getCheckpointBlock walk
    have targetOther : attestation.data.target.root ≠ root := by
      intro same
      rw [same, fresh] at targetKnown
      cases targetKnown
    have toLate : ∀ {r : Root} {b : ForkedBeaconBlock Preset.mainnet},
        store.blocks[r]? = some b → late.blocks[r]? = some b :=
      fun held => grown.blocks ▸ blocksKept held
    exact block_vote_accepted setup.electra setup.gloas lateReached anchorLe (by decide)
      (Preset.inclusionDelayPositive_mainnet.atFork fork) (by decide)
      (grown.clock.trans clockAdded) setup.early (setup.inTime _ member)
      (by rw [grown.states]; exact statesKept parentHeld) run.advancedOk run.block.processedOk
      included
      (fun base slot held lt le => by
        rw [grown.states] at held
        rcases addedState _ _ held with ⟨same, -⟩ | ⟨-, old⟩
        · exact absurd same targetOther
        · exact advance _ base slot old lt le)
      (Store.getCheckpointBlock_of_blocks toLate walk) (toLate seenFound) seenLe
      (Store.getCheckpointBlock_of_blocks toLate votedWalk) (fun _ => root)
  obtain ⟨reached, grown, stored⟩ := replay_votes (.block fun _ => root) good _ reachedAdded
    accepts _ rfl
  refine ⟨added, root, addedOk, hashed, ?_⟩
  generalize entry.2.message.body.attestations.data.toList.foldl (fun store attestation =>
    (store.onAttestation Config.mainnet .bls attestation
      (.block fun _ => root)).toOption.getD store) added = last at reached grown stored ⊢
  have rootHeld : added.blocks[root]? = some ⟨fork, entry.2.message⟩ := by
    rw [blocksEq]; simp
  have mapped : anchorBlock :: (before ++ [entry]).map (·.2.message) =
      (anchorBlock :: before.map (·.2.message)) ++ [entry.2.message] := by simp
  refine
    { reached
      clock := grown.clock.trans clockAdded
      known := ?_
      only := ?_
      tip := ?_
      states := ?_
      start := ?_
      voted := ?_ }
  · intro value inside
    rw [mapped, List.mem_append, List.mem_singleton] at inside
    rw [grown.blocks]
    rcases inside with old | rfl
    · obtain ⟨r, rHash, held⟩ := inv.known value old
      exact ⟨r, rHash, blocksKept held⟩
    · exact ⟨root, hashed, rootHeld⟩
  · intro r value held
    rw [grown.blocks] at held
    rw [mapped, List.mem_append, List.mem_singleton]
    rcases addedBlock _ _ held with ⟨-, same⟩ | ⟨-, old⟩
    · simp only [Forked.mk.injEq, heq_eq_eq, true_and] at same
      exact .inr same
    · exact .inl (inv.only _ _ old)
  · refine ⟨root, entry.2.message, by rw [grown.blocks]; exact rootHeld, by
      rw [grown.states, statesEq]; simp, fun other value held => ?_⟩
    rw [grown.blocks] at held
    rcases addedBlock _ _ held with ⟨rfl, same⟩ | ⟨-, old⟩
    · simp only [Forked.mk.injEq, heq_eq_eq, true_and] at same
      subst same
      exact ⟨UInt64.le_refl _, Store.isAncestor_self (by rw [grown.blocks]; exact rootHeld)⟩
    · obtain ⟨le, descends⟩ := above _ _ old
      refine ⟨UInt64.le_of_lt (UInt64.lt_of_le_of_lt le later), ?_⟩
      have parentFound : last.blocks[entry.2.message.parentRoot]? = some ⟨fork, block⟩ := by
        rw [grown.blocks, onTip]; exact blocksKept found
      refine Store.isAncestor_of_parent (block := ⟨fork, entry.2.message⟩)
        (by rw [grown.blocks]; exact rootHeld) parentFound later ?_
      dsimp only [ForkedBeaconBlock.parentRoot_mk]
      rw [onTip]
      have oldLast : last.blocks[other]? = some ⟨fork, value⟩ := by
        rw [grown.blocks]; exact blocksKept old
      obtain ⟨reach, walk, rooted⟩ := Store.getAncestor_of_isAncestor old descends
      have walkLast := Store.getAncestor_of_blocks (after := last)
        (fun held => by rw [grown.blocks]; exact blocksKept held) walk
      have pre : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt setup.gloas
      have walk' : store.getAncestor fork ⟨tip, .pending⟩ value.slot = .ok reach := walk
      have same : reach = ⟨other, .pending⟩ := by
        simpa [Store.isAncestor, Store.block_ok_iff.mpr old, walk', pre, bind, Except.bind, pure,
          Except.pure] using descends
      rw [same] at walkLast
      exact Store.isAncestor_of_getAncestor walkLast
  · intro r base held
    rw [grown.states] at held
    rcases addedState _ _ held with ⟨-, same⟩ | ⟨-, old⟩
    · simp only [ForkedBeaconState.mk.injEq, heq_eq_eq, true_and] at same
      subst same
      exact ⟨before ++ [entry], [], by simp, chainNext⟩
    · obtain ⟨one, two, eq, first⟩ := inv.states _ _ old
      exact ⟨one, two ++ [entry], by rw [eq, List.append_assoc], first⟩
  · obtain ⟨c, held, epoch, heldOk, shape⟩ := inv.start
    refine ⟨c, held, epoch, grown.kept (keptAdded heldOk), ?_⟩
    rw [grown.justified]
    rcases (Store.onBlock_checkpointsAdvance addedOk).1 with same | more
    · rw [same]
      exact shape
    · rcases shape with rfl | lt
      · exact .inr more
      · exact .inr (UInt64.lt_trans lt more)
  · intro r value parent advanced held parentOk slotsOk vote cast inGroup epochLt
    rw [grown.blocks] at held
    rw [grown.states] at parentOk
    rcases addedBlock _ _ held with ⟨-, same⟩ | ⟨-, old⟩
    · simp only [Forked.mk.injEq, heq_eq_eq, true_and] at same
      subst same
      rw [statesKept parentHeld, Option.some.injEq] at parentOk
      simp only [ForkedBeaconState.mk.injEq, heq_eq_eq, true_and] at parentOk
      subst parentOk
      cases Except.ok.inj (run.advancedOk.symm.trans slotsOk)
      obtain ⟨attestation, included, castAt⟩ := cast
      have data : vote.2 = attestation.data := castAt.1
      rw [data] at epochLt ⊢
      exact stored attestation (Array.mem_toList_iff.mpr included)
        ⟨epochLt, vote, castAt, inGroup⟩
    · have oldParent : store.blockStates[value.parentRoot]? = some ⟨fork, parent⟩ := by
        rcases addedState _ _ parentOk with ⟨same, -⟩ | ⟨-, old⟩
        · by_cases anchor : value = anchorBlock
          · obtain ⟨other, otherHash, differs⟩ := setup.hashed entry.2.message
              (List.mem_cons_of_mem _
                (List.mem_map_of_mem (f := fun e : Entry fork => e.2.message) member))
            cases Except.ok.inj (hashed.symm.trans otherHash)
            exact absurd (same.symm.trans (by rw [anchor])) differs
          · obtain ⟨_, -, -, produced⟩ := reachable.blockStatesFromParents old
            obtain ⟨_, _, _, _, -, -, heldParent, -⟩ := produced anchor
            exact absurd same (stateFresh heldParent)
        · exact old
      obtain ⟨state', heldOk⟩ := inv.voted r value parent advanced old oldParent slotsOk vote cast
        inGroup epochLt
      exact ⟨state', grown.kept (keptAdded heldOk)⟩

end Replay

end

section

open EthLib EthLib.Consensus Base Uint64 Serialization.Ssz Models Models.Ffg 
section Run

variable {fork : Fork} {anchorState : BeaconState Preset.mainnet fork}
  {anchorBlock : BeaconBlock Preset.mainnet fork}
  {blocks : List (Entry fork)} {current : Slot} {J : Set ValidatorIndex}
  [DecidablePred (· ∈ J)] {startEpoch count : Nat} {store fresh : Store Preset.mainnet}

/-- The store built from the anchor, after a tick to the present, satisfies the invariant. -/
private theorem Inv.first (setup : Setup anchorState anchorBlock blocks current J startEpoch count)
    (made : getForkchoiceStore Config.mainnet anchorState anchorBlock = .ok fresh)
    {time : UInt64} (ahead : fresh.timeMs ≤ time)
    (ticked : fresh.onTick Config.mainnet time = .ok store)
    (clock : store.getCurrentSlot Config.mainnet = .ok current) :
    Inv anchorState anchorBlock current J [] anchorState store := by
  obtain ⟨-, advances, blocksEq, statesEq⟩ := Store.onTick_frame ticked
  have checkpointsEq := (Store.onTick_checkpointStates_latestMessages ticked).1
  obtain ⟨root, hashed, blocksMade, statesMade⟩ := getForkchoiceStore_maps made
  rw [blocksMade] at blocksEq
  rw [statesMade] at statesEq
  have onlyBlock : ∀ (r : Root) (b : BeaconBlock Preset.mainnet fork),
      store.blocks[r]? = some ⟨fork, b⟩ → r = root ∧ b = anchorBlock := by
    intro r b held
    rw [blocksEq, getElem?_insert_root] at held
    split at held
    · rename_i same
      cases held
      exact ⟨same.symm, rfl⟩
    · simp at held
  have onlyState : ∀ (r : Root) (s : BeaconState Preset.mainnet fork),
      store.blockStates[r]? = some ⟨fork, s⟩ → r = root ∧ s = anchorState := by
    intro r s held
    rw [statesEq, getElem?_insert_root] at held
    split at held
    · rename_i same
      cases held
      exact ⟨same.symm, rfl⟩
    · simp at held
  have rootHeld : store.blocks[root]? = some ⟨fork, anchorBlock⟩ := by rw [blocksEq]; simp
  refine
    { reached := .tick (.anchor made) ahead ticked
      clock
      known := ?_
      only := fun r b held => by simp [(onlyBlock r b held).2]
      tip := ⟨root, anchorBlock, rootHeld, by rw [statesEq]; simp, fun other held found => ?_⟩
      states := fun r base held => ⟨[], [], rfl, by rw [(onlyState r base held).2]; rfl⟩
      start := ?_
      voted := ?_ }
  · intro block member
    simp only [List.map_nil, List.mem_singleton] at member
    subst member
    exact ⟨root, hashed, rootHeld⟩
  · obtain ⟨rfl, rfl⟩ := onlyBlock _ _ found
    exact ⟨UInt64.le_refl _, Store.isAncestor_self found⟩
  · obtain ⟨anchorRun⟩ := getForkchoiceStore_ok made
    obtain ⟨anchorRoot, anchorHash, states⟩ := getForkchoiceStore_checkpointStates made
    refine ⟨fresh.justifiedCheckpoint, anchorState, ?_, ?_, advances.1⟩
    · rw [anchorRun.justifiedCheckpointOk]
    · rw [Store.checkpointState_ok_iff, checkpointsEq, states, anchorRun.justifiedCheckpointOk,
        anchorRun.anchorRoot_eq anchorHash]
      simp
  · intro r block parent advanced found parentHeld
    obtain ⟨rfl, rfl⟩ := onlyBlock _ _ found
    obtain ⟨other, otherHash, differs⟩ := setup.hashed block List.mem_cons_self
    cases Except.ok.inj (hashed.symm.trans otherHash)
    exact absurd (onlyState _ _ parentHeld).1.symm differs

/-- The rest of the blocks of the chain go into the store one by one. -/
private theorem Inv.run (setup : Setup anchorState anchorBlock blocks current J startEpoch count)
    -- Premises for the internal replay step.
    {tip : BeaconState Preset.mainnet fork} :
    -- Resulting invariant condition.
    ∀ (rest before : List (Entry fork)) {state : BeaconState Preset.mainnet fork}
      {store : Store Preset.mainnet}, blocks = before ++ rest →
      Chain anchorState before state → Inv anchorState anchorBlock current J before state store →
      rest.foldlM (fun state (entry : Entry fork) =>
        stateTransition Config.mainnet .bls entry.1.engine state entry.2 true) state = .ok tip →
      ∃ last, rest.foldlM (fun (store : Store Preset.mainnet) (entry : Entry fork) => do
          let added ← store.onBlock Config.mainnet .bls entry.1 entry.2
          let root ← (SszType.hashTreeRoot entry.2.message).mapError ForkChoiceError.ssz
          return entry.2.message.body.attestations.data.toList.foldl (fun store attestation =>
            (store.onAttestation Config.mainnet .bls attestation
              (.block fun _ => root)).toOption.getD store) added) store = .ok last ∧
        -- Resulting invariant condition.
        Inv anchorState anchorBlock current J blocks tip last
  | [], before, state, store, split, _, inv, ends => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ends
    subst ends
    rw [List.append_nil] at split
    subst split
    exact ⟨store, rfl, inv⟩
  | entry :: rest, before, state, store, split, chain, inv, ends => by
    rw [List.foldlM_cons, bind_ok_iff] at ends
    obtain ⟨next, accepted, ends⟩ := ends
    obtain ⟨added, root, addedOk, hashed, invNext⟩ := inv.step setup split chain accepted
    have chainNext : Chain anchorState (before ++ [entry]) next := by
      unfold Chain at chain ⊢
      rw [List.foldlM_append, chain]
      simp only [List.foldlM_cons, List.foldlM_nil, accepted, bind, Except.bind, pure,
        Except.pure]
    obtain ⟨last, ran, final⟩ := Inv.run setup rest (before ++ [entry]) (by rw [split]; simp)
      chainNext invNext ends
    refine ⟨last, ?_, final⟩
    rw [List.foldlM_cons, addedOk, hashed]
    exact ran

end Run

end

section

open EthLib EthLib.Consensus Base Uint64 Serialization.Ssz Models Models.Ffg

section Lists

variable {α σ ε : Type} {step : σ → α → Except ε σ} {item : Nat → α}

/-- A fold over the first items follows a sequence of states that the steps link. -/
private theorem fold_of_steps {states : Nat → σ} : ∀ (n : Nat),
    (∀ i < n, step (states i) (item i) = .ok (states (i + 1))) →
    ((List.range n).map item).foldlM step (states 0) = .ok (states n)
  | 0, _ => rfl
  | n + 1, linked => by
    rw [List.range_succ, List.map_append, List.foldlM_append,
      fold_of_steps n fun i lt => linked i (Nat.lt_succ_of_lt lt)]
    simp only [List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil,
      linked n (Nat.lt_succ_self n), bind, Except.bind, pure, Except.pure]

/-- A fold over the first items that succeeds gives a sequence of states that the steps link. -/
private theorem steps_of_fold {start : σ} : ∀ (n : Nat) {last : σ},
    ((List.range n).map item).foldlM step start = .ok last →
    ∃ states : Nat → σ, states 0 = start ∧ states n = last ∧
      ∀ i < n, step (states i) (item i) = .ok (states (i + 1))
  | 0, last, ran => ⟨fun _ => start, rfl, Except.ok.inj ran, fun _ lt => absurd lt (by omega)⟩
  | n + 1, last, ran => by
    rw [List.range_succ, List.map_append, List.foldlM_append, bind_ok_iff] at ran
    obtain ⟨middle, first, ran⟩ := ran
    obtain ⟨states, zero, ends, linked⟩ := steps_of_fold n first
    simp only [List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil] at ran
    rw [bind_ok_iff] at ran
    obtain ⟨final, made, same⟩ := ran
    cases same
    refine ⟨fun i => if i ≤ n then states i else last, by simp [zero], by simp, fun i lt => ?_⟩
    have le : i ≤ n := Nat.le_of_lt_succ lt
    simp only [le, ite_true]
    by_cases more : i + 1 ≤ n
    · simp only [more, ite_true]
      exact linked i more
    · obtain rfl : i = n := by omega
      simp only [more, ite_false, ends]
      exact made

/-- A prefix of the first items is the first items of a smaller count. -/
private theorem prefix_of_range {n : Nat} {before after : List α}
    (split : (List.range n).map item = before ++ after) :
    before.length ≤ n ∧ before = (List.range before.length).map item ∧
      ∀ next rest, after = next :: rest → before.length < n ∧ next = item before.length := by
  have lengths := congrArg List.length split
  simp only [List.length_map, List.length_range, List.length_append] at lengths
  refine ⟨by omega, ?_, ?_⟩
  · have taken := congrArg (List.take before.length) split
    rw [List.take_left, ← List.map_take, List.take_range,
      Nat.min_eq_left (by omega)] at taken
    exact taken.symm
  · rintro next rest rfl
    simp only [List.length_cons] at lengths
    refine ⟨by omega, ?_⟩
    have read := congrArg (fun l => l[before.length]?) split
    simp only [List.getElem?_map, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, List.getElem?_range (show before.length < n by omega),
      Option.map_some, Option.some.injEq] at read
    exact read.symm

end Lists

section Main

/-- The slot of the state after a block is the slot of the block, after that of the state. -/
private theorem slot_after {preset : Preset} {fork : Fork} {config : Config}
    {engine : ExecutionEngine preset fork} {state next : BeaconState preset fork}
    {signed : SignedBeaconBlock preset fork}
    (accepted : stateTransition config .bls engine state signed true = .ok next) :
    next.slot = signed.message.slot ∧ state.slot < next.slot := by
  obtain ⟨run, rfl⟩ := stateTransition_steps accepted
  have same : run.result.slot = signed.message.slot :=
    (frame_processBlock run.block.processedOk).slot.trans run.advanced_slot
  exact ⟨same, same ▸ (processSlots_slot run.advancedOk).1⟩

/-- A total above one and a half increments is the stake of the active validators. -/
private theorem active_of_total {preset : Preset} {fork : Fork} {state : BeaconState preset fork}
    {total : Gwei} (read : getTotalActiveBalance state = .ok total)
    (large : 3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 * total.toNat) :
    3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
      2 * stake (fun index => balanceAt state index.toNat)
        (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset := by
  have := (getTotalBalance_ok_iff_stake.mp (getTotalActiveBalance_ok read)).2.2
  omega

variable {fork : Fork} {anchorBlock : BeaconBlock Preset.mainnet fork}
  {fresh store : Store Preset.mainnet} {n : Nat}
  {states : Nat → BeaconState Preset.mainnet fork}
  {sources : Nat → BlockSources Preset.mainnet fork}
  {block : Nat → SignedBeaconBlock Preset.mainnet fork} {roots : Nat → Root}

/-- On mainnet before Gloas, a node replays a valid chain block by block and ends with a head. -/
public theorem replayChain_mainnet
    -- The fork is Electra or Fulu.
    (electra : .pectra ≤ fork) (gloas : fork < .glamsterdam) (consensus : fork.consensus = fork)
    -- The node builds its store from the anchor and sets its clock to the present.
    (made : getForkchoiceStore Config.mainnet (states 0) anchorBlock = .ok fresh)
    {time : UInt64}
    -- The target clock time is at or after the initial store time.
    (ahead : fresh.timeMs ≤ time)
    -- Advancing the store clock to `time` succeeds.
    (ticked : fresh.onTick Config.mainnet time = .ok store)
    {current : Slot}
    -- The ticked store reads `current` as its current slot.
    (clock : store.getCurrentSlot Config.mainnet = .ok current)
    -- The state transition accepts the blocks in turn from the anchor state.
    (valid : ∀ i < n, stateTransition Config.mainnet .bls (sources i).engine (states i) (block i)
      true = .ok (states (i + 1)))
    -- The anchor is a sound first block of an epoch, and its state has the header of its block.
    (anchorSlot : anchorBlock.slot = (states 0).slot)
    -- The anchor block starts an epoch.
    (boundary : isStartSlotAtEpoch Preset.mainnet anchorBlock.slot = .ok true)
    {bodyRoot : Root}
    -- The anchor block body hashes to `bodyRoot`.
    (body : SszType.hashTreeRoot anchorBlock.body = .ok bodyRoot)
    -- The anchor state records the anchor block header with a zero state root.
    (tied : (states 0).latestBlockHeader =
      { slot := anchorBlock.slot, proposerIndex := anchorBlock.proposerIndex,
        parentRoot := anchorBlock.parentRoot, stateRoot := Vector.replicate 32 0, bodyRoot })
    {startEpoch count : Nat}
    -- The first epoch of the chain is at most 2^40.
    (started : startEpoch ≤ 2 ^ 40)
    -- The anchor state satisfies the mainnet chain bounds.
    (holds : ChainHolds Config.mainnet (RunStart.mainnet startEpoch) BlockStep.mainnet (2 ^ 57)
      startEpoch count (states 0))
    -- Every target flag in the anchor state comes from a vote.
    (flags : TargetFlagsVoted Set.univ (states 0))
    -- The present is in the fork, within 6500 epochs, and its shuffling is not before the anchor.
    (atFork : Config.mainnet.consensusForkAtEpoch
      (computeEpochAtSlot Preset.mainnet current) = fork)
    -- The current slot is before the next scheduled consensus fork.
    (early : ∀ next ∈ Config.mainnet.nextConsensusFork fork,
      current.toNat < next.2.toNat * Preset.mainnet.SLOTS_PER_EPOCH.toNat)
    -- The current epoch is at most 6500 epochs after `startEpoch`.
    (within : current.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 6500)
    {dependent : Slot}
    -- The shuffling dependent slot for the current epoch is `dependent`.
    (dependentOk : computeShufflingDependentSlot Preset.mainnet
      (computeEpochAtSlot Preset.mainnet current) = .ok dependent)
    -- The anchor block is at or before the dependent slot.
    (anchorLe : anchorBlock.slot ≤ dependent)
    -- Each block is timely, available, respects EIP-8560, fits limits, and has nonzero root.
    (each : ∀ i < n, (block i).message.slot ≤ current ∧
      validateDataAvailability Config.mainnet (sources i) (block i).message (roots (i + 1)) =
        .ok () ∧
      attesterSlashingsAllowed Config.mainnet (block i).message = true ∧
      BlockBounded BlockLimits.mainnet (block i).message.body ∧
      (block i).message.stateRoot ≠ Vector.replicate 32 0)
    -- The anchor and the blocks have distinct roots, none of them the parent of the anchor.
    (anchorRoot : SszType.hashTreeRoot anchorBlock = .ok (roots 0))
    -- Each block in the chain hashes to its corresponding root.
    (hashed : ∀ i < n, SszType.hashTreeRoot (block i).message = .ok (roots (i + 1)))
    -- All roots are distinct and none equals the anchor parent root.
    (apart : ∀ i ≤ n, roots i ≠ anchorBlock.parentRoot ∧ ∀ j < i, roots j ≠ roots i)
    -- The state root that the anchor block carries is not zero.
    (anchorNonzero : anchorBlock.stateRoot ≠ Vector.replicate 32 0)
    -- From each state of the chain the empty slots up to the present can be processed.
    (runs : ∀ i ≤ n,
      SignersAtEnds Config.mainnet .bls ⟨fork, states i⟩
        (current.toNat - (states i).slot.toNat) ∧
      DrawsEnd Config.mainnet .bls ⟨fork, states i⟩ (current.toNat - (states i).slot.toNat) ∧
      ∀ count spent, ChainReaches Config.mainnet .bls BlockLimits.mainnet ⟨fork, states 0⟩
        count spent ⟨fork, states i⟩ → spent ≤ BlockStep.mainnet.allowance)
    -- The validators outside the group `J` hold less than two thirds of the active stake.
    {J : Set ValidatorIndex} [DecidablePred (· ∈ J)]
    -- Active stake exceeds 1.5 increments and validators outside `J` hold under two thirds.
    (stakes : ∀ i ≤ n, ∀ state total, (state = states i ∨ ∃ slot ≤ current,
        processSlots Config.mainnet .bls (states i) slot = .ok state) →
        getTotalActiveBalance state = .ok total →
        3 * Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 * total.toNat ∧
          3 * stake (fun v => balanceAt state v.toNat) {v ∈ quorumVoters state | v ∉ J} <
            2 * total.toNat)
    -- The votes of the group that the blocks carry are for blocks of this chain.
    (seen : ∀ i < n, ∀ advanced,
      processSlots Config.mainnet .bls (states i) (block i).message.slot = .ok advanced →
      ∀ vote ∈ blockVotes Config.mainnet advanced (block i).message, vote.1 ∈ J →
        getCurrentEpoch (states 0) < vote.2.target.epoch →
        getBlockRoot advanced vote.2.target.epoch = .ok vote.2.target.root ∧
        ∃ j ≤ i, vote.2.beaconBlockRoot = roots j ∧ (states j).slot ≤ vote.2.slot ∧
          (roots j = vote.2.target.root ∨ vote.2.target.epoch ≤ getCurrentEpoch (states j))) :
    -- The handler accepts every block in turn; a vote inside a block that it refuses is skipped.
    ∃ stores : Nat → Store Preset.mainnet, stores 0 = store ∧
      (∀ i < n, ∃ added,
        (stores i).onBlock Config.mainnet .bls (sources i) (block i) = .ok added ∧
        stores (i + 1) = (block i).message.body.attestations.data.toList.foldl
          (fun store attestation => (store.onAttestation Config.mainnet .bls attestation
            (.block fun _ => roots (i + 1))).toOption.getD store) added) ∧
      -- The node then holds every block, and the state after the last one.
      (∀ i < n, (stores n).blocks[roots (i + 1)]? = some ⟨fork, (block i).message⟩) ∧
      (stores n).blockStates[roots n]? = some ⟨fork, states n⟩ ∧
      -- It holds the state of its justified checkpoint, and it has a head.
      (∃ justified, (stores n).checkpointState (stores n).justifiedCheckpoint =
        .ok ⟨fork, justified⟩) ∧
      ∃ head, (stores n).getHead Config.mainnet fork = .ok head := by
  have inTime := fun i (hi : i < n) => (each i hi).1
  have available := fun i (hi : i < n) => (each i hi).2.1
  have allowed := fun i (hi : i < n) => (each i hi).2.2.1
  have bounded := fun i (hi : i < n) => (each i hi).2.2.2.1
  have nonzero := fun i (hi : i < n) => (each i hi).2.2.2.2
  let entry : Nat → Entry fork := fun i => (sources i, block i)
  -- Each prefix of the list of blocks ends in the state of its length.
  have reads : ∀ {before after : List (Entry fork)} {state : BeaconState Preset.mainnet fork},
      (List.range n).map entry = before ++ after → Chain (states 0) before state →
      before.length ≤ n ∧ state = states before.length ∧
        before = (List.range before.length).map entry ∧
        ∀ next rest, after = next :: rest →
          before.length < n ∧ next = entry before.length := by
    intro before after state split chain
    obtain ⟨le, eq, next⟩ := prefix_of_range split
    refine ⟨le, ?_, eq, next⟩
    have ran := fold_of_steps (step := fun state (entry : Entry fork) =>
      stateTransition Config.mainnet .bls entry.1.engine state entry.2 true) (item := entry)
      before.length fun i lt => valid i (Nat.lt_of_lt_of_le lt le)
    rw [← eq] at ran
    exact Except.ok.inj (chain.symm.trans ran)
  have message : ∀ value ∈ anchorBlock :: ((List.range n).map entry).map (·.2.message),
      value = anchorBlock ∨ ∃ i < n, value = (block i).message := by
    intro value member
    rcases List.mem_cons.mp member with same | inside
    · exact .inl same
    · simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply] at inside
      obtain ⟨i, lt, rfl⟩ := inside
      exact .inr ⟨i, lt, rfl⟩
  have each : ∀ {P : Entry fork → Prop}, (∀ i < n, P (entry i)) →
      ∀ e ∈ (List.range n).map entry, P e := by
    intro P all e member
    obtain ⟨i, lt, rfl⟩ := List.mem_map.mp member
    exact all i (List.mem_range.mp lt)
  have hashes : (anchorBlock :: ((List.range n).map entry).map (·.2.message)).map
      SszType.hashTreeRoot = (List.range (n + 1)).map fun i => .ok (roots i) := by
    rw [List.range_succ_eq_map, List.map_cons, List.map_cons, anchorRoot]
    simp only [List.map_map]
    refine congrArg _ (List.map_congr_left fun i member => ?_)
    exact hashed i (List.mem_range.mp member)
  have distinct : ∀ i ≤ n, ∀ j ≤ n, roots i = roots j → i = j := by
    intro i iLe j jLe same
    rcases Nat.lt_trichotomy i j with lt | eq | lt
    · exact absurd same ((apart j jLe).2 i lt)
    · exact eq
    · exact absurd same.symm ((apart i iLe).2 j lt)
  have setup : Setup (states 0) anchorBlock ((List.range n).map entry) current J startEpoch
      count :=
    { electra, gloas, consensus, started, holds, flags, anchorSlot, boundary, atFork, early, within
      tied := ⟨bodyRoot, body, tied⟩
      dependent := ⟨dependent, dependentOk, anchorLe⟩
      inTime := each inTime
      nonzero := fun value member => by
        rcases message value member with rfl | ⟨i, lt, rfl⟩
        · exact anchorNonzero
        · exact nonzero i lt
      hashed := fun value member => by
        rcases message value member with rfl | ⟨i, lt, rfl⟩
        · exact ⟨_, anchorRoot, (apart 0 (Nat.zero_le _)).1⟩
        · exact ⟨_, hashed i lt, (apart (i + 1) lt).1⟩
      apart := by
        rw [hashes]
        refine (List.nodup_range).map_on ?_
        intro i iIn j jIn same
        rw [List.mem_range] at iIn jIn
        exact distinct i (by omega) j (by omega) (Except.ok.inj same)
      allowed := each fun i lt => allowed i lt
      available := each fun i lt root rootOk => by
        cases Except.ok.inj ((hashed i lt).symm.trans rootOk)
        exact available i lt
      bounded := each bounded
      runs := fun before after state split chain => by
        obtain ⟨le, rfl, -⟩ := reads split chain
        exact runs _ le
      stakes := fun before after base split chain state total shape totalOk => by
        obtain ⟨le, rfl, -⟩ := reads split chain
        have bounds := stakes _ le state total shape totalOk
        exact ⟨active_of_total totalOk bounds.1, bounds⟩
      seen := fun before next after parent advanced split chain slotsOk vote cast member late => by
        obtain ⟨-, rfl, eq, next⟩ := reads split chain
        obtain ⟨lt, rfl⟩ := next _ _ rfl
        obtain ⟨read, j, le, voted, slotLe, near⟩ :=
          seen _ lt advanced slotsOk vote cast member late
        refine ⟨read, ?_⟩
        rw [voted]
        rcases Nat.eq_zero_or_pos j with rfl | pos
        · refine ⟨anchorBlock, List.mem_cons_self, anchorRoot, by rw [anchorSlot]; exact slotLe, ?_⟩
          rw [anchorSlot]
          exact near
        · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
          have slot := (slot_after (valid k (by omega))).1
          refine ⟨(block k).message, List.mem_cons_of_mem _ ?_, hashed k (by omega),
            by rw [← slot]; exact slotLe, ?_⟩
          · rw [eq]
            simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply]
            exact ⟨k, by omega, rfl⟩
          · rw [← slot]
            exact near }
  have full := fold_of_steps (step := fun state (entry : Entry fork) =>
    stateTransition Config.mainnet .bls entry.1.engine state entry.2 true) (item := entry) n valid
  obtain ⟨last, ran, inv⟩ := Inv.run setup ((List.range n).map entry) [] rfl rfl
    (Inv.first setup made ahead ticked clock) full
  obtain ⟨stores, zero, ends, linked⟩ := steps_of_fold n ran
  have split : (List.range n).map entry = (List.range n).map entry ++ [] :=
    (List.append_nil _).symm
  have held : ∀ i < n, last.blocks[roots (i + 1)]? = some ⟨fork, (block i).message⟩ := by
    intro i lt
    obtain ⟨root, rootOk, found⟩ := inv.known (block i).message (List.mem_cons_of_mem _ (by
      simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply]
      exact ⟨i, lt, rfl⟩))
    cases Except.ok.inj ((hashed i lt).symm.trans rootOk)
    exact found
  -- The state after the last block is held at the root of the last block.
  have grows : ∀ i ≤ n, ∀ j < i, (states j).slot < (states i).slot := by
    intro i
    induction i with
    | zero => exact fun _ j lt => absurd lt (by omega)
    | succ i ih =>
      intro le j lt
      have step := (slot_after (valid i le)).2
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with less | rfl
      · exact UInt64.lt_trans (ih (by omega) j less) step
      · exact step
  have tipHeld : last.blockStates[roots n]? = some ⟨fork, states n⟩ := by
    obtain ⟨root, tipBlock, found, stored, above⟩ := inv.tip
    have slot := inv.reached.reachable.blockState_slot_eq anchorSlot found stored
    have hashedTip := inv.reached.reachable.root found
    suffices root = roots n by rw [← this]; exact stored
    rcases message _ (inv.only _ _ found) with rfl | ⟨i, lt, rfl⟩
    · cases Except.ok.inj (anchorRoot.symm.trans hashedTip)
      rcases Nat.eq_zero_or_pos n with rfl | pos
      · rfl
      · refine absurd (grows n (Nat.le_refl _) 0 pos) ?_
        rw [slot, ← anchorSlot]
        exact UInt64.lt_irrefl _
    · cases Except.ok.inj ((hashed i lt).symm.trans hashedTip)
      by_cases same : i + 1 = n
      · rw [same]
      · refine absurd (grows n (Nat.le_refl _) (i + 1) (by omega)) ?_
        rw [slot, (slot_after (valid i lt)).1]
        exact UInt64.lt_irrefl _
  obtain ⟨justified, justifiedHeld⟩ := inv.justifiedHeld setup split
  have runsHeld : ∀ (root : Root) (base : BeaconState Preset.mainnet fork),
      last.blockStates[root]? = some ⟨fork, base⟩ →
      SignersAtEnds Config.mainnet .bls ⟨fork, base⟩ (current.toNat - base.slot.toNat) ∧
      DrawsEnd Config.mainnet .bls ⟨fork, base⟩ (current.toNat - base.slot.toNat) ∧
      ∀ count spent, ChainReaches Config.mainnet .bls BlockLimits.mainnet ⟨fork, states 0⟩
        count spent ⟨fork, base⟩ → spent ≤ BlockStep.mainnet.allowance := by
    intro root base stored
    obtain ⟨one, two, eq, first⟩ := inv.states _ _ stored
    exact setup.runs one two base eq first
  have sized : ∀ (root : Root) (s : BeaconState Preset.mainnet fork),
      last.blockStates[root]? = some ⟨fork, s⟩ →
        StatesSized Config.mainnet .bls ⟨fork, s⟩ (current.toNat - s.slot.toNat) :=
    fun _ _ _ steps below _ nextOk isGloas => absurd isGloas (by
      rw [advanceSlotsAcross_fork_of_before early steps (by omega) nextOk]
      exact Nat.not_le_of_lt gloas)
  obtain ⟨-, light, -, -⟩ :=
    inv.reached.heldStates_fit_and_advance_mainnet consensus (UInt64.le_of_eq anchorSlot) started
      holds inv.clock early within
      (fun other value otherFound differs => by
        rcases message _ (inv.only _ _ otherFound) with same | ⟨i, lt, rfl⟩
        · exact absurd same differs
        · exact bounded i lt)
      (fun r s h => (runsHeld r s h).2.2) (fun r s h => (runsHeld r s h).1)
      (fun r s h => (runsHeld r s h).2.1) sized justifiedHeld
  obtain ⟨base, _, baseHeld, -, -⟩ :=
    inv.reached.checkpointStatesFromBlocks (Store.checkpointState_ok_iff.mp justifiedHeld)
  obtain ⟨nodes, tree⟩ := inv.reached.forwardReachable.getFilteredNodeTree_exists holds.invariant
    (by decide) (UInt64.le_of_eq anchorSlot) boundary (inv.unknown setup split) (by decide)
    (inv.reached.reachable.known_of_blockState baseHeld)
  have head := Store.getHead_exists gloas inv.reached.forwardReachable
    (UInt64.le_of_eq anchorSlot) (inv.unknown setup split) (by decide)
    Config.proposerScoreFits_mainnet tree justifiedHeld
    ((Store.headWeightAtMost_of_effectiveBalanceSum_le last light _
      fun _ member => .inl member).trans (by decide))
  subst ends
  refine ⟨stores, zero, fun i lt => ?_, held, tipHeld, ⟨justified, justifiedHeld⟩, head⟩
  have link := linked i lt
  rw [bind_ok_iff] at link
  obtain ⟨added, addedOk, link⟩ := link
  rw [hashed i lt] at link
  exact ⟨added, addedOk, (Except.ok.inj link).symm⟩

end Main

end

end EthLib.Consensus
