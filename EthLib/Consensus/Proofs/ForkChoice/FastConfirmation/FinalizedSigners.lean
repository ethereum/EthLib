module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalSigners

/-!
# Honest signers of later finalized checkpoints

Each finalized checkpoint after the anchor was set by one count of votes in a held chain.

Two thirds of the active stake of that counted state signed a vote for it in sent messages.

Every honest signer had the finalized block on the chain of its own head when it voted.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models Models.Ffg Serialization.Ssz

section Origin

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}

/-- The three checkpoints of a state share one property. -/
private structure CheckpointFields (Q : Checkpoint → Prop) (s : BeaconState preset fork) : Prop
    where
  prev : Q s.previousJustifiedCheckpoint
  cur : Q s.currentJustifiedCheckpoint
  fin : Q s.finalizedCheckpoint

private theorem CheckpointFields.of_frame {Q : Checkpoint → Prop} {s t : BeaconState preset fork}
    (h : CheckpointFields Q s) (frame : Frame s t) : CheckpointFields Q t :=
  ⟨by rw [frame.previousJustified]; exact h.prev, by rw [frame.currentJustified]; exact h.cur,
    by rw [frame.finalized]; exact h.fin⟩

private theorem CheckpointFields.of_count {Q : Checkpoint → Prop} {s t : BeaconState preset fork}
    (h : CheckpointFields Q s) (ok : processJustificationAndFinalization s = .ok t)
    (new : t.currentJustifiedCheckpoint ≠ s.currentJustifiedCheckpoint →
      Q t.currentJustifiedCheckpoint) : CheckpointFields Q t := by
  have cur : Q t.currentJustifiedCheckpoint := by
    by_cases same : t.currentJustifiedCheckpoint = s.currentJustifiedCheckpoint
    · rw [same]; exact h.cur
    · exact new same
  rcases processJustificationAndFinalization_reads ok with ⟨-, same⟩ |
    ⟨-, _, _, _, _, _, _, _, _, _, _, weighed⟩
  · exact same ▸ h
  obtain ⟨prev, -, fin, -⟩ := weighJustificationAndFinalization_checkpoints weighed
  refine ⟨by rw [prev]; exact h.cur, cur, ?_⟩
  rcases fin with f | f | f <;> rw [f]
  exacts [h.fin, h.prev, h.cur]

private theorem advanceSlots_snoc : ∀ (count : Nat) {state mid after : BeaconState preset fork},
    advanceSlots config checks count state = .ok mid →
    advanceSlot config checks mid = .ok after →
      advanceSlots config checks (count + 1) state = .ok after
  | 0, _, _, _, computed, step => by
    simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    simp only [advanceSlots, bind_ok_iff]
    exact ⟨_, step, rfl⟩
  | count + 1, _, _, _, computed, step => by
    rw [advanceSlots, bind_ok_iff] at computed ⊢
    obtain ⟨next, nextOk, rest⟩ := computed
    exact ⟨next, nextOk, advanceSlots_snoc count rest step⟩

private theorem advanceSlots_shape {count : Nat} {base state : BeaconState preset fork}
    (computed : advanceSlots config checks count base = .ok state) :
    state = base ∨ ∃ slot, processSlots config checks base slot = .ok state := by
  rcases count with _ | count
  · simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at computed
    exact .inl computed.symm
  · have slotNat := advanceSlots_slot _ computed
    simp only [processSlots, bind_ok_iff, ensure_ok_iff]
    exact .inr ⟨state.slot, (), UInt64.lt_iff_toNat_lt.mpr (by omega),
      by rwa [show state.slot.toNat - base.slot.toNat = count + 1 by omega]⟩

/-- Slot steps keep the property when each count that moves the checkpoint gives it. -/
private theorem CheckpointFields.of_slots {Q : Checkpoint → Prop} {base : BeaconState preset fork}
    {bound : Nat}
    -- Every count below the bound that moves the justified checkpoint gives `Q`.
    (new : ∀ {steps : Nat} {state counted pulled : BeaconState preset fork},
      advanceSlots config checks steps base = .ok state → state.slot.toNat < bound →
      processSlot state = .ok counted →
      processJustificationAndFinalization counted = .ok pulled →
      pulled.currentJustifiedCheckpoint ≠ counted.currentJustifiedCheckpoint →
        Q pulled.currentJustifiedCheckpoint) :
    -- Advancing slots from a reached state up to the bound keeps `Q` on all checkpoints.
    ∀ (count : Nat) {done : Nat} {start final : BeaconState preset fork},
      advanceSlots config checks done base = .ok start →
      advanceSlots config checks count start = .ok final →
      final.slot.toNat ≤ bound → CheckpointFields Q start → CheckpointFields Q final
  | 0, _, _, _, _, computed, _, h => by
    simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ h
  | count + 1, done, start, final, before, computed, le, h => by
    have finalSlot := advanceSlots_slot _ computed
    simp only [advanceSlots, bind_ok_iff] at computed
    obtain ⟨next, step, rest⟩ := computed
    refine CheckpointFields.of_slots new count (advanceSlots_snoc done before step) rest le ?_
    obtain ⟨run, rfl⟩ := advanceSlot_steps step
    have cached := h.of_frame (frame_processSlot run.cachedOk)
    obtain ⟨last, epochedOk⟩ | ⟨_, unchanged⟩ := processEpochIfLastSlot_cases run.epochedOk
    · obtain ⟨pulled, pulledOk, frame⟩ := processEpoch_frame epochedOk
      have done' := (cached.of_count pulledOk
        (new before (by omega) run.cachedOk pulledOk)).of_frame frame.toFrame
      exact ⟨done'.prev, done'.cur, done'.fin⟩
    · rw [← unchanged] at cached
      exact ⟨cached.prev, cached.cur, cached.fin⟩

/-- One count over held data made the checkpoint the justified one. -/
private def FinalizedCounted (config : Config) (checks : SignatureChecks)
    (store : Store preset fork)
    (c : Checkpoint) : Prop :=
  ∃ (root : Root) (base counted pulled : BeaconState preset fork),
    store.blockStates[root]? = some base ∧
    (counted = base ∨
      ∃ (state : BeaconState preset fork) (childRoot : Root) (child : BeaconBlock preset fork),
        store.blocks[childRoot]? = some child ∧ child.parentRoot = root ∧
        state.slot < child.slot ∧
        (state = base ∨ ∃ slot, processSlots config checks base slot = .ok state) ∧
        processSlot state = .ok counted) ∧
    processJustificationAndFinalization counted = .ok pulled ∧
    pulled.currentJustifiedCheckpoint = c ∧ counted.currentJustifiedCheckpoint ≠ c

private theorem held_checkpointFields {store : Store preset fork}
    (reached : store.ForwardReachableWith config checks anchorState anchorBlock)
    (sound : Invariant anchorState) {root : Root} {held : BeaconState preset fork}
    (found : store.blockStates[root]? = some held) :
    CheckpointFields (fun c => getCurrentEpoch anchorState < c.epoch →
      FinalizedCounted config checks store c) held := by
  induction hslot : held.slot.toNat using Nat.strong_induction_on generalizing root held with
  | _ n ih =>
  obtain ⟨block, blockFound⟩ := reached.reachable.known_of_blockState found
  obtain ⟨kept, keptFound, isAnchor, notAnchor⟩ := reached.blockStatesFromParents blockFound
  simp only [found, Option.some.injEq] at keptFound
  subst keptFound
  by_cases anchored : block = anchorBlock
  · rw [isAnchor anchored]
    have settled := UInt64.le_trans sound.settled (getPreviousEpoch_le _)
    have two := sound.ordered.2
    have one := UInt64.le_trans sound.ordered.1 two
    exact ⟨fun lt => absurd (UInt64.le_trans two settled) (UInt64.not_le.mpr lt),
      fun lt => absurd settled (UInt64.not_le.mpr lt),
      fun lt => absurd (UInt64.le_trans one settled) (UInt64.not_le.mpr lt)⟩
  obtain ⟨parent, _, engine, signed, rfl, message, parentFound, transition⟩ :=
    notAnchor anchored
  obtain ⟨lower, atBlock⟩ := stateTransition_slot transition
  obtain ⟨run, rfl⟩ := stateTransition_steps transition
  have slotsOk := run.advancedOk
  simp only [processSlots, bind_ok_iff, ensure_ok_iff] at slotsOk
  obtain ⟨-, -, advancedOk⟩ := slotsOk
  rw [← atBlock] at lower
  have start := ih _ (hslot ▸ UInt64.lt_iff_toNat_lt.mp lower) parentFound rfl
  refine (CheckpointFields.of_slots (bound := run.advanced.slot.toNat) ?_ _ (done := 0) rfl
    advancedOk (Nat.le_refl _) start).of_frame (frame_processBlock run.block.processedOk)
  intro steps state counted pulled reach below countedOk pulledOk moved _
  refine ⟨block.parentRoot, parent, counted, pulled, parentFound,
    .inr ⟨state, root, block, blockFound, rfl, ?_, advanceSlots_shape reach, countedOk⟩,
    pulledOk, rfl, moved.symm⟩
  show state.slot < block.slot
  rw [← message, ← run.advanced_slot]
  exact UInt64.lt_iff_toNat_lt.mpr below

/-- A finalized checkpoint after the anchor was justified by one count over held data. -/
private theorem finalized_counted {store : Store preset fork}
    (reached : store.ForwardReachableWith config checks anchorState anchorBlock)
    (sound : Invariant anchorState)
    (after : getCurrentEpoch anchorState < store.finalizedCheckpoint.epoch) :
    FinalizedCounted config checks store store.finalizedCheckpoint := by
  rcases reached.reachable.finalized_origins _ (.inl rfl) with ⟨_, -, anchored⟩ |
      ⟨root, state, found, same⟩ | ⟨root, state, pulled, found, pulledOk, same⟩
  · rw [anchored] at after
    exact absurd after (UInt64.lt_irrefl _)
  · rw [same] at after ⊢
    exact (held_checkpointFields reached sound found).fin after
  · rw [same] at after ⊢
    exact ((held_checkpointFields reached sound found).of_count pulledOk fun moved _ =>
      ⟨root, state, state, pulled, found, .inl rfl, pulledOk, rfl, moved.symm⟩).fin after

end Origin

section Quorum

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset fork}

open Classical in
/-- Two thirds of the active stake of one counted state voted for a finalized checkpoint. -/
private theorem finalized_quorum
    -- The store is forward-reachable from the anchor state and block.
    (reached : store.ForwardReachableWith config checks anchorState anchorBlock)
    -- The anchor state satisfies the checkpoint invariant and matches the anchor block slot.
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor state latest header matches the anchor block with a zero state root.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    -- The anchor state latest header has a zero state root.
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- Every held block has a nonzero state root.
    (nonzero : ∀ (r : Root) (b : BeaconBlock preset fork), store.blocks[r]? = some b →
      b.stateRoot ≠ Vector.replicate 32 0)
    -- Epochs have positive length and fit in the historical roots and lookahead windows.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- Historical roots span at least two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The lookahead fits strictly inside the historical vector.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Participation flags in the anchor state are backed by votes up to the anchor epoch.
    (flags : TargetFlagsVoted {vote | vote.2.target.epoch ≤ getCurrentEpoch anchorState}
      anchorState)
    -- Pending attestations in the anchor state are backed by votes up to the anchor epoch.
    (pending : PendingVoted {vote | vote.2.target.epoch ≤ getCurrentEpoch anchorState}
      anchorState) (early : JustifiedEarly anchorState)
    -- Active stake in every held state and empty-slot continuation exceeds 1.5 increments.
    (floor : ∀ (root : Root) (base state : BeaconState preset fork),
      store.blockStates[root]? = some base →
      (state = base ∨ ∃ slot, processSlots config checks base slot = .ok state) →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * stake (fun index => balanceAt state index.toNat)
          (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset)
    -- The finalized checkpoint lies strictly after the anchor epoch.
    (later : getCurrentEpoch anchorState < store.finalizedCheckpoint.epoch) :
    -- Some held state or empty-slot continuation has two thirds of active stake voting for it.
    ∃ (root : Root) (base state : BeaconState preset fork) (total : Gwei),
      store.blockStates[root]? = some base ∧
      (state = base ∨ ∃ slot, processSlots config checks base slot = .ok state) ∧
      getTotalActiveBalance state = .ok total ∧
      store.getCheckpointBlock root store.finalizedCheckpoint.epoch =
        .ok store.finalizedCheckpoint.root ∧
      2 * total.toNat ≤ 3 * stake (fun v => balanceAt state v.toNat)
        {v ∈ quorumVoters state | ∃ data,
          (v, data) ∈ store.votesBelow config checks root ∧
            data.target = store.finalizedCheckpoint} := by
  have laterNat := UInt64.lt_iff_toNat_lt.mp later
  obtain ⟨root, base, counted, pulled, held, shape, pulledOk, pulledC, changed⟩ :=
    finalized_counted reached sound later
  have moved : pulled.currentJustifiedCheckpoint ≠ counted.currentJustifiedCheckpoint :=
    fun same => changed (same.symm.trans pulledC)
  obtain ⟨⟨countedLe, countedGe⟩, ⟨total, totalOk⟩, rootRead⟩ :
      ((getCurrentEpoch counted).toNat ≤ store.finalizedCheckpoint.epoch.toNat + 1 ∧
        store.finalizedCheckpoint.epoch.toNat ≤ (getCurrentEpoch counted).toNat) ∧
      (∃ total, getTotalActiveBalance counted = .ok total) ∧
      getBlockRoot counted store.finalizedCheckpoint.epoch =
        .ok store.finalizedCheckpoint.root := by
    rcases processJustificationAndFinalization_reads pulledOk with ⟨-, same⟩ |
      ⟨late, _, _, total, _, _, _, _, totalOk, _, _, weighed⟩
    · exact (moved (same ▸ rfl)).elim
    rcases weighJustificationAndFinalization_currentJustified weighed with ⟨same, -⟩ |
      ⟨current, -, -, -, -, -, epochEq, rootOk⟩
    · exact (moved same).elim
    have rootRead : getBlockRoot counted store.finalizedCheckpoint.epoch =
        .ok store.finalizedCheckpoint.root := by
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
    rcases shapeCopy with rfl | ⟨state, -, -, -, -, -, path, countedOk⟩
    · exact ⟨counted, .inl rfl, .inl rfl, rfl⟩
    · exact ⟨state, path, .inr countedOk, (processSlot_slot countedOk).symm⟩
  have backed : TargetFlagsVoted ({vote | vote.2.target.epoch ≤ getCurrentEpoch anchorState} ∪
        store.votesBelow config checks root) counted ∧
      PendingVoted ({vote | vote.2.target.epoch ≤ getCurrentEpoch anchorState} ∪
        store.votesBelow config checks root) counted := by
    rcases shape with rfl | ⟨state, -, -, -, -, -, path, countedOk⟩
    · exact ⟨baseFlags, basePending⟩
    · obtain ⟨stateFlags, statePending, -⟩ : TargetFlagsVoted _ state ∧
          PendingVoted _ state ∧ JustifiedEarly state := by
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
  have walk : store.getCheckpointBlock root store.finalizedCheckpoint.epoch =
      .ok store.finalizedCheckpoint.root :=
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
  obtain ⟨last, lastShape, lastTotal, large, sameStake⟩ : ∃ last : BeaconState preset fork,
      (last = base ∨ ∃ slot, processSlots config checks base slot = .ok last) ∧
      getTotalActiveBalance last = .ok total ∧
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * stake (fun index => balanceAt counted index.toNat)
          (getActiveValidatorIndices counted (getCurrentEpoch counted)).toFinset ∧
      ∀ p : ValidatorIndex → Prop, stake (fun v => balanceAt counted v.toNat)
          {v ∈ quorumVoters counted | p v} =
        stake (fun v => balanceAt last v.toNat) {v ∈ quorumVoters last | p v} := by
    rcases cached with rfl | countedOk
    · exact ⟨counted, .inl rfl, totalOk, floor root counted counted held (.inl rfl),
        fun _ => rfl⟩
    · obtain ⟨_, rfl⟩ := processSlot_ok countedOk
      exact ⟨state, path, totalOk, floor root base state held path, fun _ => rfl⟩
  refine ⟨root, base, last, total, held, lastShape, lastTotal, walk, ?_⟩
  rw [← sameStake]
  by_contra short
  obtain ⟨_, vote, member, unsigned, -, target⟩ :=
    processJustificationAndFinalization_exists_voter
      (fun v => ¬ ∃ data, (v, data) ∈ store.votesBelow config checks root ∧
        data.target = store.finalizedCheckpoint) backed.1 backed.2 large
      (fun other otherOk => by
        cases Except.ok.inj (totalOk.symm.trans otherOk)
        simp only [not_not]
        exact Nat.lt_of_not_le short) pulledOk moved
  rw [pulledC] at target
  rcases member with earlier | below
  · have : vote.2.target.epoch ≤ getCurrentEpoch anchorState := earlier
    rw [target] at this
    exact absurd this (UInt64.not_le.mpr later)
  · exact unsigned ⟨vote.2, below, target⟩

end Quorum

section Main

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex} [DecidablePred (· ∈ J)]
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- Two thirds of active stake signed each block finalized after the anchor. -/
theorem Execution.finalized_quorum_signers {last : ℕ} {anchor : Store preset fork}
    -- Every honest store starts at the anchor store, whose block starts an epoch.
    (anchorCtx : AnchorCtx (e := e) anchor)
    -- The latest header of the anchor state is that of the anchor block, with a zero state root.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    -- That latest block header has a zero state root.
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- A slot lasts a positive time, and a vote is included one slot later at the earliest.
    (slots : 0 < config.SLOT_DURATION_MS) (delay : preset.InclusionDelayPositive)
    -- The preset meets the conditions of the direct-safety proof.
    (parameters : DirectSafety.Parameters preset)
    -- A run reaches the anchor state from a genesis state `g` built from deposits.
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    -- A chain run leads from that genesis state to the anchor state.
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- Up to `last`, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) last)
    -- Up to `last`, honest stores do not hold the parent of the anchor block.
    (absent : AnchorParentAbsent (e := e) last)
    -- Take the store `store` of an honest node `w` at an event by the time `last`.
    {w : ValidatorIndex} (honest : w ∈ J) {k : ℕ} (inTime : (e.world k).time ≤ last)
    -- That honest node holds the store `store` at event `k`.
    {store : Store preset fork} (atEvent : (e.world k).state w = store)
    -- The active stake of each held state, also after empty slots, is above 1.5 increments.
    (floor : ∀ (root : Root) (base state : BeaconState preset fork),
      store.blockStates[root]? = some base →
      (state = base ∨ ∃ slot, processSlots config checks base slot = .ok state) →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * stake (fun index => balanceAt state index.toNat)
          (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset) :
    -- Its finalized checkpoint is the anchor's.
    (store.finalizedCheckpoint.epoch = getCurrentEpoch anchorState ∧
      SszType.hashTreeRoot anchorBlock = .ok store.finalizedCheckpoint.root) ∨
    -- Or it is a checkpoint of a chain of the store, with a state of that chain ...
    ∃ (root : Root) (base state : BeaconState preset fork) (total : Gwei)
      (signers : Finset ValidatorIndex),
      store.blockStates[root]? = some base ∧
      (state = base ∨ ∃ slot, processSlots config checks base slot = .ok state) ∧
      store.getCheckpointBlock root store.finalizedCheckpoint.epoch =
        .ok store.finalizedCheckpoint.root ∧
      -- ... where unslashed active signers hold two thirds of the active stake.
      getTotalActiveBalance state = .ok total ∧ signers ⊆ quorumVoters state ∧
      2 * total.toNat ≤ 3 * stake (fun v => balanceAt state v.toNat) signers ∧
      -- Each of them signed a vote for that checkpoint, in a message sent before.
      (∀ v ∈ signers, ∃ data, data.target = store.finalizedCheckpoint ∧
        (∃ m ∈ (e.world k).sent,
          (v, data) ∈ statements config checks anchorState anchorBlock m) ∧
        -- Each honest one did so at the deadline of the vote, from an up-to-date store,
        (v ∈ J → ∃ i < k, IsAttestationDeadline fork config genesisTimeMs data.slot
            (e.world i).time ∧
          UpToDate config checks sources (e.world i).time ((e.world i).view v)
            ((e.world i).state v) ∧
          -- with the finalized block on the chain of its own head.
          ∃ head, ((e.world i).state v).getHead config = .ok head ∧
            ((e.world i).state v).getCheckpointBlock head.root
              store.finalizedCheckpoint.epoch = .ok store.finalizedCheckpoint.root)) ∧
      -- When the others hold less than two thirds, an honest validator is among the signers.
      (3 * stake (fun v => balanceAt state v.toNat) {v ∈ quorumVoters state | v ∉ J} <
        2 * total.toNat → ∃ v ∈ signers, v ∈ J) := by
  classical
  subst atEvent
  obtain ⟨anchored, anchorSlot, boundary, start⟩ := anchorCtx
  have forward := e.forwardReachableWith
    (fun u hu => (start u hu) ▸ Store.ForwardReachableWith.anchor anchored)
  have reached := forward k w honest
  obtain ⟨sound, early, -⟩ := DirectSafety.run_justified_separated pre genesis
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by have := parameters.slots; omega
  have window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
    have := parameters.roots; omega
  have apart := parameters.lookahead
  by_cases low : ((e.world k).state w).finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState
  · exact .inl (reached.reachable.finalized_eq_anchor_of_epoch_le low)
  right
  obtain ⟨pending, flags⟩ := DirectSafety.inherited_participation pre Run.nil parameters genesis
  obtain ⟨flags, pending⟩ := TargetFlagsVoted.earlier flags pending
  obtain ⟨root, base, state, total, held, shape, totalOk, walk, heavy⟩ :=
    finalized_quorum reached sound anchorSlot anchorHeader anchorZero (roots w honest k inTime)
      positive window apart flags pending early floor (UInt64.not_le.mp low)
  refine ⟨root, base, state, total, _, held, shape, walk, totalOk, Finset.filter_subset _ _,
    heavy, ?_, ?_⟩
  · intro v member
    obtain ⟨-, data, below, target⟩ := Finset.mem_filter.mp member
    obtain ⟨cur, curOk, -⟩ := reached.forwardReachable.slots_le_current slots
      (UInt64.le_of_eq anchorSlot)
    obtain ⟨m, sent, signed, -⟩ := e.exists_sent_of_votesBelow anchored start anchorSlot slots
      positive apart delay honest (absent w honest k inTime) below
      (by rw [target]; exact walk) curOk
    refine ⟨data, target, ⟨m, sent, signed⟩, fun good => ?_⟩
    obtain ⟨i, before, _, -, deadline, -, ready, made, -⟩ :=
      e.exists_maySign_of_signed sent signed good
    have earlier := (e.monotone_time (Nat.le_of_lt before)).trans inTime
    obtain ⟨_, known⟩ := reached.reachable.finalized_known sound
      (UInt64.le_of_eq anchorSlot) positive window
      (Execution.anchor_stateRoot_nonzero anchored start roots honest inTime)
    obtain ⟨head, headOk, read⟩ := made.target_read (forward i v good).reachable anchorSlot
      boundary (roots v good i earlier) reached.reachable (by rw [target]; exact known)
    rw [target] at read
    exact ⟨i, before, deadline, ready, head, headOk, read⟩
  · intro few
    by_contra none
    push Not at none
    have sub : stake (fun v => balanceAt state v.toNat) {v ∈ quorumVoters state |
          ∃ data, (v, data) ∈ ((e.world k).state w).votesBelow config checks root ∧
            data.target = ((e.world k).state w).finalizedCheckpoint} ≤
        stake (fun v => balanceAt state v.toNat) {v ∈ quorumVoters state | v ∉ J} :=
      Finset.sum_le_sum_of_subset fun v member =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp member).1, none v member⟩
    omega

end Main

end EthLib.Consensus.Models.Network
