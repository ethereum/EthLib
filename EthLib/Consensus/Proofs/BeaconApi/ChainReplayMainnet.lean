-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
module

public import EthLib.Consensus.Proofs.BeaconApi.OnBlockMainnet
public import EthLib.Cryptography.Hash.Collision
import EthLib.Consensus.Proofs.ForkChoice.CheckpointAncestry

/-!
# Proofs: block-by-block chain replay on mainnet at Electra and Fulu

On mainnet at Electra or Fulu, a node built from an anchor replays a valid chain block by block.

Every block is accepted by the block handler while refused votes are skipped.

At the end the store holds every block, the final state and its justified state.

Its head is then the anchor block or a block of the chain.

Otherwise the chain shows a hash coincidence, which the statement names.
-/

namespace EthLib.Consensus

open EthLib EthLib.Consensus Base Uint64 Serialization.Ssz Models Models.Ffg

section Votes

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset}

/-- A block checks each attestation it carries, on a state reached by the operations before it. -/
private theorem included_checked (electra : .pectra ≤ fork) (before : fork < .pq)
    -- The engine, the states before and after the block, and one of its votes.
    {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}
    {block : BeaconBlock preset fork} {attestation : Attestation preset fork}
    -- The block runs on `state`, giving `after`.
    (computed : processBlock config .bls engine state block = .ok after)
    -- The block carries the vote.
    (included : attestation ∈ block.body.attestations.data) :
    -- A state on the way keeps the committees and the slot, and passes the checks of the vote.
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
    -- The vote, the block of its target and the block it votes for.
    {attestation : Attestation preset fork} {target voted : ForkedBeaconBlock preset}
    -- The store reads its current slot `current`.
    {current : Slot} (currentOk : store.getCurrentSlot config = .ok current)
    -- The target epoch is the epoch of the vote's slot.
    (epoch : attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot)
    -- The store holds the block of the target.
    (targetKnown : store.blocks[attestation.data.target.root]? = some target)
    -- The store holds the block that the vote names.
    (votedKnown : store.blocks[attestation.data.beaconBlockRoot]? = some voted)
    -- That block is not after the slot of the vote.
    (notFuture : voted.slot ≤ attestation.data.slot)
    -- The chain of that block goes through the target.
    (checkpoint : store.getCheckpointBlock fork attestation.data.beaconBlockRoot
      attestation.data.target.epoch = .ok attestation.data.target.root)
    -- The vote is from a slot before the current one.
    (past : attestation.data.slot < current) :
    -- The store passes the checks of the vote as a vote from a block.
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
    -- The store is built from the anchor by the handlers, with the BLS checks.
    (reached : store.ForwardReachableWith config .bls anchorState anchorBlock)
    -- The anchor block is not after the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- An epoch has a slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH)
    -- A vote waits at least one slot before a block includes it.
    (delay : 0 < (minAttestationInclusionDelay preset fork).toNat)
    -- The seed lookahead fits in the buffer of random mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The store reads its current slot `current`.
    {current : Slot} (currentOk : store.getCurrentSlot config = .ok current)
    -- The current slot is before the next scheduled consensus fork.
    (window : ∀ next ∈ config.nextConsensusFork fork,
      current.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    {engine : ExecutionEngine preset fork} {parent slotted done : BeaconState preset fork}
    -- The block is not from the future.
    {block : BeaconBlock preset fork} (inTime : block.slot ≤ current)
    -- The store holds the state of the parent of the block.
    (parentHeld : store.blockStates[block.parentRoot]? = some ⟨fork, parent⟩)
    -- Slots from the parent state to the block give `slotted`.
    (slots : processSlots config .bls parent block.slot = .ok slotted)
    -- The block runs on `slotted`, giving `done`.
    (processed : processBlock config .bls engine slotted block = .ok done)
    {attestation : Attestation preset fork}
    -- The block carries the vote.
    (included : attestation ∈ block.body.attestations.data)
    -- The state of the target block goes through the empty slots up to the current one.
    (advance : ∀ (state : BeaconState preset fork) (slot : Slot),
      store.blockStates[attestation.data.target.root]? = some ⟨fork, state⟩ →
        state.slot < slot → slot ≤ current →
          ∃ after, processSlots config .bls state slot = .ok after)
    -- The chain of the parent goes through the target of the vote.
    (walk : store.getCheckpointBlock fork block.parentRoot attestation.data.target.epoch =
      .ok attestation.data.target.root)
    {voted : ForkedBeaconBlock preset}
    -- The store holds the block that the vote names.
    (votedKnown : store.blocks[attestation.data.beaconBlockRoot]? = some voted)
    -- That block is not after the slot of the vote.
    (notFuture : voted.slot ≤ attestation.data.slot)
    -- The chain of that block goes through the target.
    (votedWalk : store.getCheckpointBlock fork attestation.data.beaconBlockRoot
      attestation.data.target.epoch = .ok attestation.data.target.root)
    -- The block root that the vote source carries from PQ on.
    (blockRoot : .pq ≤ fork → Root) :
    -- The store accepts the vote and then holds the state of its target.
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
  have kept := reached.runAndSigningKept_target_to_duty anchorSlot walk startOk startBlock baseFound
    parentHeld targetOk (lookaheadState_eq_ok_iff.mpr (.inl ⟨parentLt, slots⟩))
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
    UInt64.le_iff_toNat_le.mp kept.1.later
  obtain ⟨targetPassed, targetIndexed, targetIndexedOk, targetValid⟩ :=
    RunKept.attestationChecks electra beforePq (common := targetState) (one := mid)
      (other := targetState) (attestation := attestation) (kept.1.trans run) (RunKept.refl _)
      (kept.2.trans context) (SigningContextKept.refl _)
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

/-- Past the anchor, a justified checkpoint has a vote from the group `J`. -/
private theorem justified_has_voter {J : Set ValidatorIndex} [DecidablePred (· ∈ J)]
    -- The store is built from the anchor by the handlers.
    (reached : store.ForwardReachableWith config checks anchorState anchorBlock)
    -- The anchor state keeps the invariant, and its slot is the slot of the anchor block.
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor state records the header of the anchor block.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    -- That header has a zero state root.
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- No held block has a zero state root.
    (nonzero : ∀ (r : Root) (b : ForkedBeaconBlock preset), store.blocks[r]? = some b →
      b.stateRoot ≠ Vector.replicate 32 0)
    -- An epoch has a slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of block roots covers two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The seed lookahead fits in the buffer of random mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The participation of the anchor state comes from votes, and its justification is early.
    (flags : TargetFlagsVoted Set.univ anchorState)
    (pending : PendingVoted config Set.univ anchorState) (early : JustifiedEarly anchorState)
    -- Each held state, or one advanced toward a child, meets the stake bounds of `J`.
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
    -- The justified epoch is after the epoch of the anchor state.
    (later : getCurrentEpoch anchorState < store.justifiedCheckpoint.epoch) :
    -- A held block at or below `root` carries a vote of `J` for the justified checkpoint.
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

/-- A block that the state after the tip accepts names the tip as its parent. -/
private theorem parent_is_tip {checks : SignatureChecks}
    -- The store is built from the anchor by the handlers.
    (reachable : store.ReachableAt config anchorState anchorBlock)
    -- The slot of the anchor block is the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor state records the header of the anchor block.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    {tip : Root} {tipBlock : BeaconBlock preset fork}
    {state slotted after : BeaconState preset fork}
    -- The store holds the tip block.
    (found : store.blocks[tip]? = some ⟨fork, tipBlock⟩)
    -- The store holds the state of the tip block.
    (stored : store.blockStates[tip]? = some ⟨fork, state⟩)
    -- That state has not filled the state root of its header yet.
    (unfilled : state.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- The tip block has a nonzero state root.
    (nonzero : tipBlock.stateRoot ≠ Vector.replicate 32 0)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    -- Slots from that state to the next block give `slotted`.
    (slots : processSlots config checks state block.slot = .ok slotted)
    -- The next block runs on `slotted`, giving `after`.
    (processed : processBlock config checks engine slotted block = .ok after) :
    -- The next block names the tip as its parent.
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

/-- A vote of a block, skipped when refused, keeps the blocks, states, clock and checkpoints. -/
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

/-- Replaying block votes keeps the blocks, states and clock, and holds the accepted targets. -/
private theorem replay_votes {checks : SignatureChecks} (source : AttestationSource fork)
    -- The votes that the store must accept.
    (good : Attestation preset fork → Prop) :
    -- The fold keeps the store reachable, and it holds the target state of each such vote.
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

/-- The finalized epoch starts at or before the highest held block. -/
private theorem finalized_start_le_tip
    -- The store is built from the anchor by the handlers, with the BLS checks.
    (reached : store.ForwardReachableWith config .bls anchorState anchorBlock)
    -- The slot of the anchor block is the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    {tipBlock : BeaconBlock preset fork}
    -- The tip block is not before the anchor block.
    (anchorLe : anchorBlock.slot ≤ tipBlock.slot)
    -- No held block is after the tip block.
    (last : ∀ (root : Root) (block : BeaconBlock preset fork),
      store.blocks[root]? = some ⟨fork, block⟩ → block.slot ≤ tipBlock.slot)
    -- A finalized epoch past the anchor is at most the epoch of a held state.
    (names : getCurrentEpoch anchorState < store.finalizedCheckpoint.epoch →
      ∃ (root : Root) (state : BeaconState preset fork),
        store.blockStates[root]? = some ⟨fork, state⟩ ∧
        store.finalizedCheckpoint.epoch ≤ getCurrentEpoch state) :
    -- The finalized epoch starts at or before the tip block.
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

end Votes

section Replay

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
    (J : Epoch → Set ValidatorIndex) [∀ epoch, DecidablePred (· ∈ J epoch)]
    (startEpoch count : Nat) : Prop where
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
        ∀ epoch, 3 * stake (fun v => balanceAt state v.toNat)
          {v ∈ quorumVoters state | v ∉ J epoch} < 2 * total.toNat
  seen : ∀ before entry after parent advanced, blocks = before ++ entry :: after →
    Chain anchorState before parent →
    processSlots Config.mainnet .bls parent entry.2.message.slot = .ok advanced →
    ∀ vote ∈ blockVotes Config.mainnet advanced entry.2.message, vote.1 ∈ J vote.2.target.epoch →
      getCurrentEpoch anchorState < vote.2.target.epoch →
      getBlockRoot advanced vote.2.target.epoch = .ok vote.2.target.root ∧
      ∃ block ∈ anchorBlock :: before.map (·.2.message),
        SszType.hashTreeRoot block = .ok vote.2.beaconBlockRoot ∧ block.slot ≤ vote.2.slot ∧
        (vote.2.beaconBlockRoot = vote.2.target.root ∨
          vote.2.target.epoch ≤ computeEpochAtSlot Preset.mainnet block.slot)

/-- What the store of the node satisfies after the blocks `before`, whose last state is `state`. -/
private structure Inv (anchorState : BeaconState Preset.mainnet fork)
    (anchorBlock : BeaconBlock Preset.mainnet fork) (current : Slot)
    (J : Epoch → Set ValidatorIndex)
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
        store.isAncestor fork { root := root } { root := other } = .ok true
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
    ∀ vote ∈ blockVotes Config.mainnet advanced block, vote.1 ∈ J vote.2.target.epoch →
      getCurrentEpoch anchorState < vote.2.target.epoch → ∃ held,
        store.checkpointState vote.2.target = .ok ⟨fork, held⟩

section Steps

variable {blocks before after : List (Entry fork)} {current : Slot}
  {J : Epoch → Set ValidatorIndex} [∀ epoch, DecidablePred (· ∈ J epoch)] {startEpoch count : Nat}
  {state : BeaconState Preset.mainnet fork}
  {store fresh : Store Preset.mainnet}

/-- The anchor state records the anchor block header with a zero state root. -/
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

/-- A lookup after an insertion finds the inserted value, or an old value at another root. -/
private theorem getElem?_insert_root_cases {α : Type} {m : Std.TreeMap Root α} {key root : Root}
    {value found : α} (held : (m.insert key value)[root]? = some found) :
    (root = key ∧ found = value) ∨ (root ≠ key ∧ m[root]? = some found) := by
  rw [getElem?_insert_root] at held
  split at held
  · rename_i same
    cases held
    exact .inl ⟨same.symm, rfl⟩
  · rename_i other
    exact .inr ⟨fun same => other same.symm, held⟩

/-- The state transition accepts one more block after a chain. -/
private theorem Chain.snoc {entry : Entry fork} {next : BeaconState Preset.mainnet fork}
    -- The blocks `before` lead from the anchor state to `state`.
    (chain : Chain anchorState before state)
    -- The state transition accepts the next block on `state`, giving `next`.
    (accepted : stateTransition Config.mainnet .bls entry.1.engine state entry.2 true = .ok next) :
    -- The blocks `before` and then the next block lead to `next`.
    Chain anchorState (before ++ [entry]) next := by
  unfold Chain at chain ⊢
  rw [List.foldlM_append, chain]
  simp only [List.foldlM_cons, List.foldlM_nil, accepted, bind, Except.bind, pure, Except.pure]

omit [∀ epoch, DecidablePred (· ∈ J epoch)] in
/-- A block that the store holds is the anchor block or a block of the chain. -/
private theorem Inv.member (inv : Inv anchorState anchorBlock current J before state store)
    (split : blocks = before ++ after) {root : Root} {block : BeaconBlock Preset.mainnet fork}
    (found : store.blocks[root]? = some ⟨fork, block⟩) :
    block ∈ anchorBlock :: blocks.map (·.2.message) := by
  rcases List.mem_cons.mp (inv.only _ _ found) with rfl | member
  · exact List.mem_cons_self
  · rw [split, List.map_append]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ member)

/-- Each block that the store holds after the anchor fits the mainnet block limits. -/
private theorem Inv.bounded (inv : Inv anchorState anchorBlock current J before state store)
    -- The premises on the chain.
    (setup : Setup anchorState anchorBlock blocks current J startEpoch count)
    -- The blocks `before` are a prefix of the chain.
    (split : blocks = before ++ after) :
    -- Each held block other than the anchor block fits the limits.
    ∀ (root : Root) (block : BeaconBlock Preset.mainnet fork),
      store.blocks[root]? = some ⟨fork, block⟩ → block ≠ anchorBlock →
        BlockBounded BlockLimits.mainnet block.body := by
  intro root block found differs
  rcases List.mem_cons.mp (inv.member split found) with same | inside
  · exact absurd same differs
  · obtain ⟨entry, member, rfl⟩ := List.mem_map.mp inside
    exact setup.bounded entry member

/-- Each state that the store holds meets the bounds that the premises give its chain. -/
private theorem Inv.runs (inv : Inv anchorState anchorBlock current J before state store)
    -- The premises on the chain.
    (setup : Setup anchorState anchorBlock blocks current J startEpoch count)
    -- The blocks `before` are a prefix of the chain.
    (split : blocks = before ++ after) :
    -- Each held state meets the signer and draw bounds, and its chain spends within the allowance.
    ∀ (root : Root) (base : BeaconState Preset.mainnet fork),
      store.blockStates[root]? = some ⟨fork, base⟩ →
      SignersAtEnds Config.mainnet .bls ⟨fork, base⟩ (current.toNat - base.slot.toNat) ∧
      DrawsEnd Config.mainnet .bls ⟨fork, base⟩ (current.toNat - base.slot.toNat) ∧
      ∀ count spent, ChainReaches Config.mainnet .bls BlockLimits.mainnet ⟨fork, anchorState⟩
        count spent ⟨fork, base⟩ → spent ≤ BlockStep.mainnet.allowance := by
  intro root base held
  obtain ⟨one, two, eq, first⟩ := inv.states _ _ held
  exact setup.runs one (two ++ after) base (by rw [split, eq, List.append_assoc]) first

/-- No block that the store holds has a zero state root. -/
private theorem Inv.nonzero (inv : Inv anchorState anchorBlock current J before state store)
    (setup : Setup anchorState anchorBlock blocks current J startEpoch count)
    (split : blocks = before ++ after) :
    ∀ (root : Root) (block : ForkedBeaconBlock Preset.mainnet),
      store.blocks[root]? = some block → block.stateRoot ≠ Vector.replicate 32 0 := by
  intro root block found
  obtain ⟨value, rfl⟩ := inv.reached.reachable.block_of_fork found
  exact setup.nonzero value (inv.member split found)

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
  obtain ⟨root, vote, below, member, target, -⟩ :=
    justified_has_voter (J := J store.justifiedCheckpoint.epoch) inv.reached
      setup.holds.invariant setup.anchorSlot setup.header.1 setup.header.2
      (inv.nonzero setup split) (by decide) (by decide) (by decide) setup.flags
      (fun late => absurd late altair) setup.holds.early
      (fun root base state total held shape totalOk => by
        obtain ⟨one, two, eq, chain⟩ := inv.states _ _ held
        have bounds := setup.stakes one (two ++ after) base (by rw [split, eq, List.append_assoc])
          chain state total (shape.imp id fun ⟨slot, childRoot, child, found, _, le, ran⟩ =>
            ⟨slot, UInt64.le_trans le (blocksLe _ _ found), ran⟩) totalOk
        exact ⟨bounds.1, bounds.2.2 _⟩)
      (epoch ▸ later)
  obtain ⟨blockRoot, block, parent, advanced, found, -, parentHeld, slotsOk, cast⟩ := below
  rw [← target]
  exact inv.voted _ _ _ _ found parentHeld slotsOk vote cast (by rw [target]; exact member)
    (by rw [target]; exact epoch ▸ later)

/-- The store does not hold the parent of the anchor block. -/
private theorem Inv.unknown (inv : Inv anchorState anchorBlock current J before state store)
    (setup : Setup anchorState anchorBlock blocks current J startEpoch count)
    (split : blocks = before ++ after) : store.blocks[anchorBlock.parentRoot]? = none := by
  cases found : store.blocks[anchorBlock.parentRoot]? with
  | none => rfl
  | some block =>
    obtain ⟨value, rfl⟩ := inv.reached.reachable.block_of_fork found
    obtain ⟨root, hashed, other⟩ := setup.hashed value (inv.member split found)
    exact absurd (Except.ok.inj (hashed.symm.trans (inv.reached.reachable.root found))) other

/-- The chain of the last block goes through the finalized checkpoint, which is not after it. -/
private theorem Inv.final (inv : Inv anchorState anchorBlock current J before state store)
    (setup : Setup anchorState anchorBlock blocks current J startEpoch count)
    -- The blocks `before` are a prefix of the chain.
    (split : blocks = before ++ after)
    {tip : Root} {block : BeaconBlock Preset.mainnet fork}
    -- The store holds the tip block.
    (found : store.blocks[tip]? = some ⟨fork, block⟩)
    -- Every held block is at or before the tip, and an ancestor of it.
    (above : ∀ (other : Root) (held : BeaconBlock Preset.mainnet fork),
      store.blocks[other]? = some ⟨fork, held⟩ → held.slot ≤ block.slot ∧
        store.isAncestor fork { root := tip } { root := other } = .ok true) :
    -- The chain of the tip goes through the finalized checkpoint, which starts at or before it.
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
    · have good := (reachable.ordered sound).2 held
      refine ⟨root, base, held, ?_, ((reachable.getCheckpointBlock_of_blockState sound anchorLe
        (by decide) (by decide) held (.inl (by simp [same])) later).resolve_right notZero).1⟩
      rw [same]
      exact UInt64.le_trans good.ordered.1 (UInt64.le_trans good.ordered.2
        (UInt64.le_trans good.settled (getPreviousEpoch_le base)))
    · have good := (reachable.ordered sound).2 held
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
    -- The store holds the blocks `before`, which end in `state`.
    (inv : Inv anchorState anchorBlock current J before state store)
    {blocks : List (Entry fork)}
    (setup : Setup anchorState anchorBlock blocks current J startEpoch count)
    -- The next block follows the blocks `before` in the chain.
    (split : blocks = before ++ entry :: rest) (chain : Chain anchorState before state)
    {next : BeaconState Preset.mainnet fork}
    -- The state transition accepts the next block on `state`, giving `next`.
    (accepted : stateTransition Config.mainnet .bls entry.1.engine state entry.2 true =
      .ok next) :
    -- The handler adds the block at its new root, with its state, on top of the old tip.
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
            store.isAncestor fork { root := tip } { root := other } = .ok true := by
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
  have valid := Store.validateOnBlock_of_checks setup.electra setup.consensus
    stored inv.clock setup.early finalOk onTip (setup.inTime _ member)
    (UInt64.lt_of_le_of_lt finalLe later) finalRead (Store.validateParentPayload_of_lt setup.gloas)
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
  have runsHeld := inv.runs setup split
  have chainNext := chain.snoc accepted
  have splitNext : blocks = (before ++ [entry]) ++ rest := by rw [split]; simp
  -- Before Gloas, the premises of the handler at Gloas do not apply.
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt setup.gloas
  obtain ⟨added, addedOk⟩ := inv.reached.onBlock_exists_mainnet setup.electra
    (UInt64.le_of_eq setup.anchorSlot) setup.boundary (inv.unknown setup split) setup.started
    setup.holds setup.flags inv.clock setup.atFork setup.within dependentOk anchorLe
    (inv.bounded setup split)
    (fun r s h => (runsHeld r s h).2.2) (fun r s h => (runsHeld r s h).1)
    (fun r s h => (runsHeld r s h).2.1) (fun gloas => absurd gloas notGloas) justifiedHeld
    (fun gloas => absurd gloas notGloas) hashed valid (setup.bounded _ member)
    (fun _ _ _ _ _ next => (setup.runs _ _ _ splitNext chainNext).2.2 _ _ next)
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

/-- One block of the chain and the votes that it carries keep the invariant. -/
private theorem Inv.step {entry : Entry fork} {blocks before rest : List (Entry fork)}
    -- The store holds the blocks `before`, which end in `state`.
    (inv : Inv anchorState anchorBlock current J before state store)
    (setup : Setup anchorState anchorBlock blocks current J startEpoch count)
    -- The next block follows the blocks `before` in the chain.
    (split : blocks = before ++ entry :: rest) (chain : Chain anchorState before state)
    {next : BeaconState Preset.mainnet fork}
    -- The state transition accepts the next block on `state`, giving `next`.
    (accepted : stateTransition Config.mainnet .bls entry.1.engine state entry.2 true =
      .ok next) :
    -- The handler adds the block, and after its votes the invariant holds with one more block.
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
        (r ≠ root ∧ store.blocks[r]? = some b) :=
    fun _ _ held => getElem?_insert_root_cases (blocksEq ▸ held)
  have stateFresh : ∀ {r : Root} {s : ForkedBeaconState Preset.mainnet},
      store.blockStates[r]? = some s → r ≠ root := by
    rintro r ⟨f, s⟩ held rfl
    obtain rfl := reachable.fork_of_blockState held
    obtain ⟨_, known⟩ := reachable.known_of_blockState held
    rw [fresh] at known
    cases known
  have addedState : ∀ (r : Root) (s : ForkedBeaconState Preset.mainnet),
      added.blockStates[r]? = some s → (r = root ∧ s = ⟨fork, next⟩) ∨
        (r ≠ root ∧ store.blockStates[r]? = some s) :=
    fun _ _ held => getElem?_insert_root_cases (statesEq ▸ held)
  have statesKept : ∀ {r : Root} {s : ForkedBeaconState Preset.mainnet},
      store.blockStates[r]? = some s → added.blockStates[r]? = some s := by
    intro r s held
    rw [statesEq, getElem?_insert_root, ite_eq_right fun same => stateFresh held same.symm]
    exact held
  have member : entry ∈ blocks := by rw [split]; simp
  obtain ⟨run, resultEq⟩ := stateTransition_steps accepted
  obtain ⟨justified, justifiedHeld⟩ := inv.justifiedHeld setup (after := entry :: rest) split
  have runsHeld := inv.runs setup split
  obtain ⟨-, -, -, advance, -⟩ := inv.reached.heldStates_fit_and_advance_mainnet setup.consensus
    anchorLe setup.started setup.holds inv.clock setup.early setup.within
    (inv.bounded setup split)
    (fun r s h => (runsHeld r s h).2.2) (fun r s h => (runsHeld r s h).1)
    (fun r s h => (runsHeld r s h).2.1) (fun _ _ _ steps below _ nextOk gloas => absurd gloas (by
      rw [advanceSlotsAcross_fork_of_before setup.early steps (by omega) nextOk]
      exact Nat.not_le_of_lt setup.gloas))
    justifiedHeld
  have chainNext := chain.snoc accepted
  -- A vote of the group inside the block is accepted, whatever votes were handled before it.
  let good : Attestation Preset.mainnet fork → Prop := fun attestation =>
    getCurrentEpoch anchorState < attestation.data.target.epoch ∧
      ∃ vote ∈ attestationVotes Config.mainnet run.advanced attestation,
        vote.1 ∈ J vote.2.target.epoch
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
    have walkRoot := inv.reached.getAncestor_of_lookahead_blockRoot anchorLe
      (inv.nonzero setup split) setup.tied parentHeld (lookaheadState_eq_ok_iff.mpr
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
      · refine Store.getCheckpointBlock_of_descendant seenFound ?_ startOk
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
      have walk' : store.getAncestor fork { root := tip } value.slot = .ok reach := walk
      have same : reach = { root := other } := by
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

/-- The store built from the anchor, after a tick to the present, satisfies the invariant. -/
private theorem Inv.first (setup : Setup anchorState anchorBlock blocks current J startEpoch count)
    -- The node builds its store from the anchor state and block.
    (made : getForkchoiceStore Config.mainnet anchorState anchorBlock = .ok fresh)
    -- The tick is to a time not before the store time.
    {time : UInt64} (ahead : fresh.timeMs ≤ time)
    -- The tick gives `store`.
    (ticked : fresh.onTick Config.mainnet time = .ok store)
    -- The ticked store reads `current` as its current slot.
    (clock : store.getCurrentSlot Config.mainnet = .ok current) :
    -- The store satisfies the invariant with no block of the chain yet.
    Inv anchorState anchorBlock current J [] anchorState store := by
  obtain ⟨-, advances, blocksEq, statesEq⟩ := Store.onTick_frame ticked
  have checkpointsEq := (Store.onTick_checkpointStates_latestMessages ticked).1
  obtain ⟨root, hashed, blocksMade, statesMade⟩ := getForkchoiceStore_maps made
  rw [blocksMade] at blocksEq
  rw [statesMade] at statesEq
  have onlyBlock : ∀ (r : Root) (b : BeaconBlock Preset.mainnet fork),
      store.blocks[r]? = some ⟨fork, b⟩ → r = root ∧ b = anchorBlock := by
    intro r b held
    rcases getElem?_insert_root_cases (blocksEq ▸ held) with ⟨same, eq⟩ | ⟨-, empty⟩
    · cases eq
      exact ⟨same, rfl⟩
    · simp at empty
  have onlyState : ∀ (r : Root) (s : BeaconState Preset.mainnet fork),
      store.blockStates[r]? = some ⟨fork, s⟩ → r = root ∧ s = anchorState := by
    intro r s held
    rcases getElem?_insert_root_cases (statesEq ▸ held) with ⟨same, eq⟩ | ⟨-, empty⟩
    · cases eq
      exact ⟨same, rfl⟩
    · simp at empty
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
    -- The state after the whole chain.
    {tip : BeaconState Preset.mainnet fork} :
    -- From each prefix that the store holds, the rest of the chain goes in.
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
        -- The final store holds the whole chain.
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
    have chainNext := chain.snoc accepted
    obtain ⟨last, ran, final⟩ := Inv.run setup rest (before ++ [entry]) (by rw [split]; simp)
      chainNext invNext ends
    refine ⟨last, ?_, final⟩
    rw [List.foldlM_cons, addedOk, hashed]
    exact ran

end Steps

end Replay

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

/-- When the total active balance exceeds one and a half increments, so does the active stake. -/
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

open Classical in
/-- The earliest block with a root that a later different block of the list shares, and that one. -/
public noncomputable def findBlockRootCollision {preset : Preset} {fork : Fork} :
    List (BeaconBlock preset fork) → Option (BeaconBlock preset fork × BeaconBlock preset fork)
  | [] => none
  | first :: rest =>
    match rest.find? fun other =>
        other ≠ first ∧ (∃ root, SszType.hashTreeRoot first = .ok root) ∧
          SszType.hashTreeRoot other = SszType.hashTreeRoot first with
    | some other => some (first, other)
    | none => findBlockRootCollision rest

/-- Every pair that the search returns is a collision of two roots that the hash computes. -/
public theorem findBlockRootCollision_valid {preset : Preset} {fork : Fork} :
    ∀ {blocks : List (BeaconBlock preset fork)} {pair}, findBlockRootCollision blocks = some pair →
      -- The two blocks differ and have one hash result.
      Cryptography.Hash.IsCollision (fun block : BeaconBlock preset fork =>
        SszType.hashTreeRoot block) pair ∧
      -- That result is a root, not an error.
      ∃ root, SszType.hashTreeRoot pair.1 = .ok root
  | [], _, found => by cases found
  | first :: rest, pair, found => by
    unfold findBlockRootCollision at found
    split at found
    · rename_i other otherFound
      cases found
      have other := List.find?_some otherFound
      simp only [ne_eq, decide_eq_true_eq] at other
      exact ⟨⟨fun same => other.1 same.symm, other.2.2.symm⟩, other.2.1⟩
    · exact findBlockRootCollision_valid found

/-- Blocks with distinct roots have no collision, so the search can return none. -/
public theorem findBlockRootCollision_of_nodup {preset : Preset} {fork : Fork} :
    ∀ {blocks : List (BeaconBlock preset fork)}, (blocks.map SszType.hashTreeRoot).Nodup →
      findBlockRootCollision blocks = none
  | [], _ => rfl
  | first :: rest, distinct => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at distinct
    unfold findBlockRootCollision
    rw [List.find?_eq_none.mpr fun other member found => distinct.1 other member (by
      simp only [ne_eq, decide_eq_true_eq] at found
      exact found.2.2)]
    exact findBlockRootCollision_of_nodup distinct.2

/-- When the search finds nothing, two blocks of the list with one root are the same block. -/
private theorem eq_of_findBlockRootCollision_none {preset : Preset} {fork : Fork} :
    ∀ {blocks : List (BeaconBlock preset fork)}, findBlockRootCollision blocks = none →
      ∀ low ∈ blocks, ∀ high ∈ blocks, (∃ root, SszType.hashTreeRoot low = .ok root) →
        SszType.hashTreeRoot low = SszType.hashTreeRoot high → low = high
  | [], _, _, member, _, _, _, _ => by cases member
  | first :: rest, empty, low, lowIn, high, highIn, lowOk, same => by
    unfold findBlockRootCollision at empty
    split at empty
    · cases empty
    · rename_i missing
      -- A block of the rest with the root of the first block is the first block.
      have back : ∀ other ∈ rest, (∃ root, SszType.hashTreeRoot first = .ok root) →
          SszType.hashTreeRoot other = SszType.hashTreeRoot first → other = first := by
        intro other member firstOk root
        have := List.find?_eq_none.mp missing other member
        simp only [ne_eq, decide_eq_true_eq, not_and] at this
        exact Classical.byContradiction fun differs => this differs firstOk root
      rcases List.mem_cons.mp lowIn with rfl | lowRest <;>
        rcases List.mem_cons.mp highIn with rfl | highRest
      · rfl
      · exact (back high highRest lowOk same.symm).symm
      · exact back low lowRest (same ▸ lowOk) same
      · exact eq_of_findBlockRootCollision_none empty low lowRest high highRest lowOk same

/-- At Electra or Fulu on mainnet, a node replays a valid chain to a head unless hashes coincide. -/
public theorem getForkchoiceStore_replays_chain_mainnet
    -- The fork is Electra or Fulu.
    (electra : .pectra ≤ fork) (gloas : fork < .glamsterdam)
    -- The node builds its store from the anchor state and block.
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
    -- The anchor block is at the slot of the anchor state.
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
    -- Each target flag of the anchor state is for the link of its epoch, whose root it records.
    (flags : TargetFlagsVoted Set.univ (states 0))
    -- The current epoch is in the fork.
    (atFork : Config.mainnet.consensusForkAtEpoch
      (computeEpochAtSlot Preset.mainnet current) = fork)
    -- The current epoch is at most 6500 epochs after `startEpoch`.
    (within : current.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 6500)
    {dependent : Slot}
    -- The shuffling dependent slot for the current epoch is `dependent`.
    (dependentOk : computeShufflingDependentSlot Preset.mainnet
      (computeEpochAtSlot Preset.mainnet current) = .ok dependent)
    -- The anchor block is at or before the dependent slot.
    (anchorLe : anchorBlock.slot ≤ dependent)
    -- Each block is timely, available, allowed by EIP-8560, and within the block limits.
    (each : ∀ i < n, (block i).message.slot ≤ current ∧
      validateDataAvailability Config.mainnet (sources i) (block i).message (roots (i + 1)) =
        .ok () ∧
      attesterSlashingsAllowed Config.mainnet (block i).message = true ∧
      BlockBounded BlockLimits.mainnet (block i).message.body)
    -- The anchor block hashes to the first root.
    (anchorRoot : SszType.hashTreeRoot anchorBlock = .ok (roots 0))
    -- Each block in the chain hashes to its corresponding root.
    (hashed : ∀ i < n, SszType.hashTreeRoot (block i).message = .ok (roots (i + 1)))
    -- Each state of the chain meets the signer, draw and spending bounds up to the present.
    (runs : ∀ i ≤ n,
      SignersAtEnds Config.mainnet .bls ⟨fork, states i⟩
        (current.toNat - (states i).slot.toNat) ∧
      DrawsEnd Config.mainnet .bls ⟨fork, states i⟩ (current.toNat - (states i).slot.toNat) ∧
      ∀ count spent, ChainReaches Config.mainnet .bls BlockLimits.mainnet ⟨fork, states 0⟩
        count spent ⟨fork, states i⟩ → spent ≤ BlockStep.mainnet.allowance)
    -- A group of validators for each target epoch.
    {J : Epoch → Set ValidatorIndex} [∀ epoch, DecidablePred (· ∈ J epoch)]
    -- The total active balance exceeds 1.5 increments, and outside each group lies under 2/3 of it.
    (stakes : ∀ i ≤ n, ∀ state total, (state = states i ∨ ∃ slot ≤ current,
        processSlots Config.mainnet .bls (states i) slot = .ok state) →
        getTotalActiveBalance state = .ok total →
        3 * Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 * total.toNat ∧
          ∀ epoch, 3 * stake (fun v => balanceAt state v.toNat)
            {v ∈ quorumVoters state | v ∉ J epoch} < 2 * total.toNat)
    -- Group votes past the anchor epoch match the target root that the block's state records.
    (seen : ∀ i < n, ∀ advanced,
      processSlots Config.mainnet .bls (states i) (block i).message.slot = .ok advanced →
      ∀ vote ∈ blockVotes Config.mainnet advanced (block i).message,
        vote.1 ∈ J vote.2.target.epoch →
        getCurrentEpoch (states 0) < vote.2.target.epoch →
        getBlockRoot advanced vote.2.target.epoch = .ok vote.2.target.root ∧
        -- Each such vote names a chain block at or before its own block, not after the vote slot.
        ∃ j ≤ i, vote.2.beaconBlockRoot = roots j ∧ (states j).slot ≤ vote.2.slot ∧
          -- That block is the target, or the target epoch is not after the block's epoch.
          (roots j = vote.2.target.root ∨ vote.2.target.epoch ≤ getCurrentEpoch (states j))) :
    -- The handler accepts every block in turn; a vote inside a block that it refuses is skipped.
    (∃ stores : Nat → Store Preset.mainnet, stores 0 = store ∧
      (∀ i < n, ∃ added,
        (stores i).onBlock Config.mainnet .bls (sources i) (block i) = .ok added ∧
        stores (i + 1) = (block i).message.body.attestations.data.toList.foldl
          (fun store attestation => (store.onAttestation Config.mainnet .bls attestation
            (.block fun _ => roots (i + 1))).toOption.getD store) added) ∧
      -- The node then holds every block, and the state after the last one.
      (∀ i < n, (stores n).blocks[roots (i + 1)]? = some ⟨fork, (block i).message⟩) ∧
      (stores n).blockStates[roots n]? = some ⟨fork, states n⟩ ∧
      -- It holds its justified checkpoint state, and its head is the anchor or a chain block.
      (∃ justified, (stores n).checkpointState (stores n).justifiedCheckpoint =
        .ok ⟨fork, justified⟩) ∧
      ∃ head, (stores n).getHead Config.mainnet fork = .ok head ∧ ∃ i ≤ n, head.root = roots i) ∨
    -- Or a search names two different blocks of the chain with one root.
    (∃ pair, findBlockRootCollision (anchorBlock :: (List.range n).map fun i => (block i).message) =
      some pair ∧ Cryptography.Hash.IsCollision (fun block : BeaconBlock Preset.mainnet fork =>
        SszType.hashTreeRoot block) pair ∧ ∃ root, SszType.hashTreeRoot pair.1 = .ok root) ∨
    -- Or a root of the chain is the parent root of the anchor block.
    (∃ i ≤ n, roots i = anchorBlock.parentRoot) ∨
    -- Or a block, the anchor included, has a zero state root, so its state hashes to zero.
    ∃ value ∈ anchorBlock :: (List.range n).map fun i => (block i).message,
      value.stateRoot = Vector.replicate 32 0 := by
  by_cases parentHit : ∃ i ≤ n, roots i = anchorBlock.parentRoot
  · exact .inr (.inr (.inl parentHit))
  by_cases zeroRoot : ∃ value ∈ anchorBlock :: (List.range n).map fun i => (block i).message,
      value.stateRoot = Vector.replicate 32 0
  · exact .inr (.inr (.inr zeroRoot))
  have parentApart : ∀ i ≤ n, roots i ≠ anchorBlock.parentRoot :=
    fun i le same => parentHit ⟨i, le, same⟩
  have anchorNonzero : anchorBlock.stateRoot ≠ Vector.replicate 32 0 :=
    fun same => zeroRoot ⟨anchorBlock, List.mem_cons_self, same⟩
  have nonzero : ∀ i < n, (block i).message.stateRoot ≠ Vector.replicate 32 0 :=
    fun i lt same => zeroRoot ⟨_, List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨i, List.mem_range.mpr lt, rfl⟩), same⟩
  have consensus : fork.consensus = fork := atFork ▸ Config.consensusForkAtEpoch_consensus _
  have early := Config.lt_nextConsensusFork_of_consensusForkAtEpoch (by decide) atFork
  cases search : findBlockRootCollision
      (anchorBlock :: (List.range n).map fun i => (block i).message) with
  | some pair => exact .inr (.inl ⟨pair, rfl, findBlockRootCollision_valid search⟩)
  | none =>
  refine .inl ?_
  -- The slots of the states of the chain increase.
  have grows : ∀ i ≤ n, ∀ j < i, (states j).slot < (states i).slot := by
    intro i
    induction i with
    | zero => exact fun _ j lt => absurd lt (by omega)
    | succ i ih =>
      intro le j lt
      have step := (stateTransition_slot (valid i le)).2 ▸ (stateTransition_slot (valid i le)).1
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with less | rfl
      · exact UInt64.lt_trans (ih (by omega) j less) step
      · exact step
  -- Each root of the chain is the root of a block of the list, at the slot of its state.
  have listed : ∀ k ≤ n, ∃ value ∈ anchorBlock :: (List.range n).map fun i => (block i).message,
      SszType.hashTreeRoot value = .ok (roots k) ∧ value.slot = (states k).slot := by
    intro k le
    rcases k with _ | k
    · exact ⟨anchorBlock, List.mem_cons_self, anchorRoot, anchorSlot⟩
    · exact ⟨(block k).message, List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩), hashed k (by omega),
        (stateTransition_slot (valid k (by omega))).2.symm⟩
  -- Without a collision, chain roots differ from each other and from the anchor's parent root.
  have apart : ∀ i ≤ n, roots i ≠ anchorBlock.parentRoot ∧ ∀ j < i, roots j ≠ roots i := by
    refine fun i le => ⟨parentApart i le, fun j lt same => ?_⟩
    obtain ⟨high, highIn, highHash, highSlot⟩ := listed i le
    obtain ⟨low, lowIn, lowHash, lowSlot⟩ := listed j (by omega)
    have eq := eq_of_findBlockRootCollision_none search low lowIn high highIn ⟨_, lowHash⟩
      (by rw [lowHash, highHash, same])
    have := grows i le j lt
    rw [← highSlot, ← lowSlot, eq] at this
    exact UInt64.lt_irrefl _ this
  have inTime := fun i (hi : i < n) => (each i hi).1
  have available := fun i (hi : i < n) => (each i hi).2.1
  have allowed := fun i (hi : i < n) => (each i hi).2.2.1
  have bounded := fun i (hi : i < n) => (each i hi).2.2.2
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
          have slot := (stateTransition_slot (valid k (by omega))).2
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
        rw [slot, (stateTransition_slot (valid i lt)).2]
        exact UInt64.lt_irrefl _
  obtain ⟨justified, justifiedHeld⟩ := inv.justifiedHeld setup split
  have runsHeld := inv.runs setup split
  have sized : ∀ (root : Root) (s : BeaconState Preset.mainnet fork),
      last.blockStates[root]? = some ⟨fork, s⟩ →
        StatesSized Config.mainnet .bls ⟨fork, s⟩ (current.toNat - s.slot.toNat) :=
    fun _ _ _ steps below _ nextOk isGloas => absurd isGloas (by
      rw [advanceSlotsAcross_fork_of_before early steps (by omega) nextOk]
      exact Nat.not_le_of_lt gloas)
  obtain ⟨-, light, -, -⟩ :=
    inv.reached.heldStates_fit_and_advance_mainnet consensus (UInt64.le_of_eq anchorSlot) started
      holds inv.clock early within
      (inv.bounded setup split)
      (fun r s h => (runsHeld r s h).2.2) (fun r s h => (runsHeld r s h).1)
      (fun r s h => (runsHeld r s h).2.1) sized justifiedHeld
  obtain ⟨base, _, baseHeld, -, -⟩ :=
    inv.reached.checkpointStatesFromBlocks (Store.checkpointState_ok_iff.mp justifiedHeld)
  obtain ⟨nodes, tree⟩ := inv.reached.forwardReachable.getFilteredNodeTree_exists holds.invariant
    (by decide) (UInt64.le_of_eq anchorSlot) boundary (inv.unknown setup split) (by decide)
    (inv.reached.reachable.known_of_blockState baseHeld)
  obtain ⟨head, headOk⟩ := Store.getHead_exists gloas inv.reached.forwardReachable
    (UInt64.le_of_eq anchorSlot) (inv.unknown setup split) (by decide)
    Config.proposerScoreFits_mainnet tree justifiedHeld
    ((Store.headWeightAtMost_of_effectiveBalanceSum_le last light _
      fun _ member => .inl member).trans (by decide))
  -- The head is a held block, so the anchor block or a block of the chain.
  have headRoot : ∃ i ≤ n, head.root = roots i := by
    obtain ⟨forked, found⟩ := Store.getHead_known headOk
    obtain ⟨value, rfl⟩ := inv.reached.reachable.block_of_fork found
    have rooted := inv.reached.reachable.root found
    rcases message _ (inv.only _ _ found) with rfl | ⟨i, lt, rfl⟩
    · exact ⟨0, Nat.zero_le _, Except.ok.inj (rooted.symm.trans anchorRoot)⟩
    · exact ⟨i + 1, lt, Except.ok.inj (rooted.symm.trans (hashed i lt))⟩
  subst ends
  refine ⟨stores, zero, fun i lt => ?_, held, tipHeld, ⟨justified, justifiedHeld⟩, head, headOk,
    headRoot⟩
  have link := linked i lt
  rw [bind_ok_iff] at link
  obtain ⟨added, addedOk, link⟩ := link
  rw [hashed i lt] at link
  exact ⟨added, addedOk, (Except.ok.inj link).symm⟩

end Main

end EthLib.Consensus
