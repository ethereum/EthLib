module

public import EthLib.Consensus.ForkChoice.FastConfirmation
public import EthLib.Consensus.Proofs.ForkChoice.ForwardClock
public import EthLib.Consensus.Proofs.ForkChoice.Reachable
import EthLib.Consensus.Proofs.Preset

/-!
# Proofs: the checkpoints of a store and its states

The finalized epoch of a reachable store is at most its justified epoch.

Other proofs take each checkpoint of a block state after the anchor epoch.

They show that it names an ancestor of that block.

They also show that each checkpoint of the store is that of the anchor, or names a known block.

The one exception is an anchor state that hashes to the zero root.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-- A slot at the start of an epoch is at most the first slot of the epoch of each later slot. -/
theorem le_computeStartSlotAtEpoch_of_isStartSlotAtEpoch {start slot first : Slot}
    (boundary : isStartSlotAtEpoch preset start = .ok true) (le : start ≤ slot)
    (firstOk : computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok first) :
    start ≤ first := by
  have rounded : start / preset.SLOTS_PER_EPOCH * preset.SLOTS_PER_EPOCH = start := by
    apply epoch_floor_eq_of_sub_eq_zero
    simpa [isStartSlotAtEpoch, computeSlotsSinceEpochStart,
      computeStartSlotAtEpoch_computeEpochAtSlot, Except.mapError, bind, Except.bind,
      pure, Except.pure] using boundary
  have a := (computeStartSlotAtEpoch_ok_iff.mp
    (computeStartSlotAtEpoch_computeEpochAtSlot (preset := preset) start)).2
  rw [rounded] at a
  simp only [computeEpochAtSlot, UInt64.toNat_div] at a
  have b := (computeStartSlotAtEpoch_ok_iff.mp firstOk).2
  simp only [computeEpochAtSlot, UInt64.toNat_div] at b
  have mono := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat
    (Nat.div_le_div_right (c := preset.SLOTS_PER_EPOCH.toNat) (UInt64.le_iff_toNat_le.mp le))
  exact UInt64.le_iff_toNat_le.mpr (by omega)

/-- The start test of a slot is its remainder by the epoch length. -/
theorem isStartSlotAtEpoch_eq (slot : Slot) :
    isStartSlotAtEpoch preset slot =
      .ok (decide (slot.toNat % preset.SLOTS_PER_EPOCH.toNat = 0)) := by
  have rounded := (computeStartSlotAtEpoch_ok_iff.mp
    (computeStartSlotAtEpoch_computeEpochAtSlot (preset := preset) slot)).2
  rw [computeEpochAtSlot, UInt64.toNat_div] at rounded
  have below := Nat.div_mul_le_self slot.toNat preset.SLOTS_PER_EPOCH.toNat
  have le : slot / preset.SLOTS_PER_EPOCH * preset.SLOTS_PER_EPOCH ≤ slot :=
    UInt64.le_iff_toNat_le.mpr (by omega)
  have sub := UInt64.toNat_sub_of_le _ _ le
  have modNat := Nat.mod_add_div slot.toNat preset.SLOTS_PER_EPOCH.toNat
  simp only [isStartSlotAtEpoch, computeSlotsSinceEpochStart,
    computeStartSlotAtEpoch_computeEpochAtSlot, Except.mapError, bind, Except.bind, pure,
    Except.pure, Except.ok.injEq]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [Nat.mul_comm] at rounded
  constructor
  · intro zero
    have := congrArg UInt64.toNat zero
    rw [sub, UInt64.toNat_zero] at this
    omega
  · intro zero
    apply UInt64.toNat_inj.mp
    rw [sub, UInt64.toNat_zero]
    omega

/-- The slot after an epoch's first slot does not start an epoch. -/
theorem isStartSlotAtEpoch_next_eq_false (long : 1 < preset.SLOTS_PER_EPOCH) {slot next : Slot}
    (nextOk : addChecked slot 1 = .ok next)
    (atStart : isStartSlotAtEpoch preset slot = .ok true) :
    isStartSlotAtEpoch preset next = .ok false := by
  rw [isStartSlotAtEpoch_eq, Except.ok.injEq, decide_eq_true_eq] at atStart
  have value := (addChecked_ok_iff.mp nextOk).2
  have P := UInt64.lt_iff_toNat_lt.mp long
  simp only [UInt64.toNat_one] at value P
  have one : (slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 1 := by
    rw [Nat.add_mod, atStart, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt P]
  rw [isStartSlotAtEpoch_eq, Except.ok.injEq, decide_eq_false_iff_not, value, one]
  omega

/-- A slot that starts an epoch is the first slot of its epoch. -/
theorem computeStartSlotAtEpoch_of_isStartSlotAtEpoch (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    {slot : Slot} (atStart : isStartSlotAtEpoch preset slot = .ok true) :
    computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok slot := by
  have rounded := computeStartSlotAtEpoch_computeEpochAtSlot (preset := preset) slot
  have up := le_computeStartSlotAtEpoch_of_isStartSlotAtEpoch atStart (UInt64.le_refl slot)
    rounded
  have down := (computeStartSlotAtEpoch_le_lt (UInt64.lt_iff_toNat_lt.mpr positive) rounded).1
  rw [rounded, UInt64.le_antisymm (UInt64.le_iff_toNat_le.mpr down) up]

namespace Store

/-- The finalized epoch is at most the justified epoch, for both pairs of checkpoints. -/
def EpochsOrdered (store : Store preset fork) : Prop :=
  store.finalizedCheckpoint.epoch ≤ store.justifiedCheckpoint.epoch ∧
    -- The unrealized checkpoints become those of the store at a new epoch.
    store.unrealizedFinalizedCheckpoint.epoch ≤ store.unrealizedJustifiedCheckpoint.epoch

/-- Every state that the store keeps for a block keeps the invariant of the state transition. -/
def StatesHold (store : Store preset fork) : Prop :=
  ∀ {root : Root} {state : BeaconState preset fork},
    store.blockStates[root]? = some state → Invariant state

/-- Each state that the store keeps for a checkpoint keeps the invariant. -/
def CheckpointStatesHold (store : Store preset fork) : Prop :=
  ∀ {checkpoint : Checkpoint} {state : BeaconState preset fork},
    store.checkpointStates[checkpoint]? = some state → Invariant state

/-- Each state that the store keeps for a checkpoint comes from the state of its block.

It is that state when that state is at the start of the epoch or later.

Otherwise it is that state with its slots processed to the start of the epoch.

The slots run with a setting of the signature checks that the given predicate allows. -/
def CheckpointStatesFromBlocks (config : Config) (allowed : SignatureChecks → Prop)
    (store : Store preset fork) : Prop :=
  ∀ ⦃checkpoint : Checkpoint⦄ ⦃state : BeaconState preset fork⦄,
    store.checkpointStates[checkpoint]? = some state →
      ∃ base start, store.blockStates[checkpoint.root]? = some base ∧
        computeStartSlotAtEpoch preset checkpoint.epoch = .ok start ∧
        ((start ≤ base.slot ∧ state = base) ∨
          (base.slot < start ∧
            ∃ checks, allowed checks ∧ processSlots config checks base start = .ok state))

variable {config : Config} {store after : Store preset fork}

theorem StatesHold.of_eq (holds : store.StatesHold)
    (states : after.blockStates = store.blockStates) : after.StatesHold := by
  intro root state found
  rw [states] at found
  exact holds found

/-- The finalized epoch of an ordered state is at most its current justified epoch. -/
theorem finalized_le_currentJustified {state : BeaconState preset fork}
    (ordered : CheckpointsOrdered state) :
    state.finalizedCheckpoint.epoch ≤ state.currentJustifiedCheckpoint.epoch :=
  UInt64.le_trans ordered.1 ordered.2

/-- Replacing the checkpoints by an ordered pair keeps them ordered. -/
theorem updateCheckpoints_ordered {justified finalized : Checkpoint}
    (ordered : store.EpochsOrdered) (le : finalized.epoch ≤ justified.epoch) :
    (store.updateCheckpoints justified finalized).EpochsOrdered := by
  simp only [updateCheckpoints_eq, EpochsOrdered, UInt64.le_iff_toNat_le,
    Checkpoint.toNat_epoch_ite] at ordered le ⊢
  omega

/-- Replacing the unrealized checkpoints by an ordered pair keeps them ordered. -/
theorem updateUnrealizedCheckpoints_ordered {justified finalized : Checkpoint}
    (ordered : store.EpochsOrdered) (le : finalized.epoch ≤ justified.epoch) :
    (store.updateUnrealizedCheckpoints justified finalized).EpochsOrdered := by
  simp only [updateUnrealizedCheckpoints_eq, EpochsOrdered, UInt64.le_iff_toNat_le,
    Checkpoint.toNat_epoch_ite] at ordered le ⊢
  omega

/-- Replacing the checkpoints leaves a justified epoch at least that of the given one. -/
private theorem justified_le_updateCheckpoints (justified finalized : Checkpoint) :
    justified.epoch ≤ (store.updateCheckpoints justified finalized).justifiedCheckpoint.epoch := by
  simp only [updateCheckpoints_eq, UInt64.le_iff_toNat_le, Checkpoint.toNat_epoch_ite]
  omega

/-- Replacing the checkpoints leaves a finalized epoch at least that of the given one. -/
private theorem finalized_le_updateCheckpoints (justified finalized : Checkpoint) :
    finalized.epoch ≤ (store.updateCheckpoints justified finalized).finalizedCheckpoint.epoch := by
  simp only [updateCheckpoints_eq, UInt64.le_iff_toNat_le, Checkpoint.toNat_epoch_ite]
  omega

/-- A store with the checkpoints of an ordered store is ordered. -/
private theorem EpochsOrdered.of_checkpoints (ordered : store.EpochsOrdered)
    (same : SameCheckpoints store after) : after.EpochsOrdered := by
  unfold EpochsOrdered
  rw [same.justified, same.finalized, same.unrealizedJustified, same.unrealizedFinalized]
  exact ordered

/-- The tip pulled up to the end of its epoch keeps the checkpoints ordered. -/
theorem computePulledUpTip_ordered {root : Root}
    (ordered : store.EpochsOrdered) (holds : store.StatesHold)
    (pulled : store.computePulledUpTip config root = .ok after) : after.EpochsOrdered := by
  obtain ⟨-, -, -, -, state, counted, found, countedOk, moved, which, same, -⟩ :=
    computePulledUpTip_frame pulled
  have invariant : Invariant state := holds found
  have le := finalized_le_currentJustified
    (processJustificationAndFinalization_ordered invariant.ordered invariant.settled countedOk).1
  have unrealized := updateUnrealizedCheckpoints_ordered ordered le
  refine EpochsOrdered.of_checkpoints ?_ same
  rcases which with rfl | rfl
  · exact unrealized
  · exact updateCheckpoints_ordered unrealized le

/-- A tick within a slot keeps the checkpoints ordered. -/
theorem onTickPerSlot_ordered {timeMs : UInt64} (ordered : store.EpochsOrdered)
    (ticked : store.onTickPerSlot config timeMs = .ok after) : after.EpochsOrdered := by
  obtain ⟨-, -, -, -, -, moved, which, same, -⟩ := onTickPerSlot_frame ticked
  refine EpochsOrdered.of_checkpoints ?_ same
  rcases which with rfl | rfl
  · exact ordered
  -- A new epoch writes the unrealized checkpoints, which are in order too.
  · exact updateCheckpoints_ordered ordered ordered.2

/-- The catch-up loop keeps the checkpoints ordered. -/
theorem tickToSlot_ordered {tickSlot : Slot} {start : Store preset fork}
    (ordered : start.EpochsOrdered) (caught : tickToSlot config start tickSlot = .ok after) :
    after.EpochsOrdered :=
  tickToSlot_preserves (fun ordered tick => onTickPerSlot_ordered ordered tick) ordered caught

/-- A tick keeps the checkpoints ordered. -/
theorem onTick_ordered {timeMs : UInt64} (ordered : store.EpochsOrdered)
    (ticked : store.onTick config timeMs = .ok after) : after.EpochsOrdered := by
  obtain ⟨_, caught, -, caughtUp, ticked⟩ := onTick_ok ticked
  exact onTickPerSlot_ordered (tickToSlot_ordered ordered caughtUp) ticked

/-- An attestation keeps the checkpoints. -/
theorem onAttestation_ordered {checks : SignatureChecks} {attestation : Attestation preset fork}
    {isFromBlock : Bool} (ordered : store.EpochsOrdered)
    (attested : store.onAttestation config checks attestation isFromBlock = .ok after) :
    after.EpochsOrdered := by
  exact ordered.of_checkpoints (onAttestation_frame attested).2.2.2.1

/-- An attester slashing keeps the checkpoints. -/
theorem onAttesterSlashing_ordered {checks : SignatureChecks}
    {slashing : AttesterSlashing preset fork} (ordered : store.EpochsOrdered)
    (slashed : store.onAttesterSlashing config checks slashing = .ok after) :
    after.EpochsOrdered := by
  exact ordered.of_checkpoints (onAttesterSlashing_frame slashed).2.2.2.1

/-- From Gloas, a vote of the payload committee keeps the checkpoints. -/
theorem onPayloadAttestationMessage_ordered {checks : SignatureChecks}
    {gloas : .glamsterdam ≤ fork} {message : PayloadAttestationMessage} {isFromBlock : Bool}
    (ordered : store.EpochsOrdered)
    (voted : store.onPayloadAttestationMessage config checks gloas message isFromBlock =
      .ok after) :
    after.EpochsOrdered := by
  obtain ⟨_, _, rfl⟩ := onPayloadAttestationMessage_onlyPtcVotes voted
  exact ordered

/-- From Gloas, an accepted envelope keeps the checkpoints. -/
theorem onExecutionPayloadEnvelope_ordered {checks : SignatureChecks}
    {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} (ordered : store.EpochsOrdered)
    (accepted : store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after) :
    after.EpochsOrdered := by
  obtain ⟨_, rfl⟩ := onExecutionPayloadEnvelope_changes accepted
  exact ordered

/-- A block keeps the state of each block within the invariant. -/
theorem onBlock_statesHold {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork}
    (holds : store.StatesHold) (added : store.onBlock config checks sources signed = .ok after) :
    after.StatesHold := by
  obtain same | ⟨blockRoot, -, -, -, pre, state, found, transition, states⟩ :=
    onBlock_same_or_insert added
  · subst same
    exact holds
  intro root kept keptFound
  rw [states, Std.TreeMap.getElem?_insert] at keptFound
  split at keptFound
  · cases keptFound
    -- Each valid block keeps the invariant in the state after it, whose checkpoints are in order.
    exact (stateTransition_invariant (holds found) transition).1
  · exact holds keptFound

/-- Keeping held states and advancing realized finality preserves their finality bound. -/
private theorem held_finalized_of_frame
    -- Each state held for a block has a finalized epoch at most that of the store.
    (holds : ∀ {root : Root} {state : BeaconState preset fork},
      store.blockStates[root]? = some state →
      state.finalizedCheckpoint.epoch ≤ store.finalizedCheckpoint.epoch)
    -- The store after holds the same states of blocks.
    (states : after.blockStates = store.blockStates)
    -- The finalized checkpoint stays, or moves to a greater epoch.
    (later : CheckpointAdvances store.finalizedCheckpoint after.finalizedCheckpoint) :
    -- Each state held after has a finalized epoch at most that of the store after.
    ∀ {root : Root} {state : BeaconState preset fork}, after.blockStates[root]? = some state →
      state.finalizedCheckpoint.epoch ≤ after.finalizedCheckpoint.epoch :=
  fun found => UInt64.le_trans (holds (states ▸ found)) later.epoch_le

/-- A block keeps checkpoint order and any bound on the finality of its held states. -/
theorem onBlock_ordered_finalized {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork}
    -- In both pairs of checkpoints, the finalized epoch is at most the justified epoch.
    (ordered : store.EpochsOrdered)
    -- Each state held for a block keeps the invariant of the state transition.
    (holds : store.StatesHold)
    -- The store imports the signed block.
    (added : store.onBlock config checks sources signed = .ok after) :
    -- The store after keeps both pairs of checkpoints in order.
    after.EpochsOrdered ∧
      -- Suppose each held state has a finalized epoch at most that of the store before.
      ((∀ {root : Root} {state : BeaconState preset fork}, store.blockStates[root]? = some state →
        state.finalizedCheckpoint.epoch ≤ store.finalizedCheckpoint.epoch) →
      -- Then each state held after has a finalized epoch at most that of the store after.
      ∀ {root : Root} {state : BeaconState preset fork}, after.blockStates[root]? = some state →
        state.finalizedCheckpoint.epoch ≤ after.finalizedCheckpoint.epoch) := by
  rcases onBlock_cases added with rfl | ⟨blockRoot, -, -, -, ⟨run⟩⟩
  · exact ⟨ordered, id⟩
  have forward := run.checkpointsAdvance.2
  obtain ⟨pre, found, transition⟩ := run.parentState
  have invariant := (stateTransition_invariant (holds found) transition).1
  have boostedOrdered : run.boosted.EpochsOrdered :=
    ordered.of_checkpoints run.boosted_sameCheckpoints
  have statesHold : (run.boosted.updateCheckpoints run.state.currentJustifiedCheckpoint
      run.state.finalizedCheckpoint).StatesHold := by
    refine StatesHold.of_eq (store := { store with
      blocks := store.blocks.insert blockRoot signed.message
      blockStates := store.blockStates.insert blockRoot run.state }) ?_ ?_
    · intro root kept keptFound
      simp only [Std.TreeMap.getElem?_insert] at keptFound
      split at keptFound
      · cases keptFound
        exact invariant
      · exact holds keptFound
    · rw [updateCheckpoints_blockStates, run.boosted_blockStates]
  -- A block writes the checkpoints of its state, which keeps the invariant.
  --
  -- It also writes those that it reaches at the end of its epoch.
  refine ⟨computePulledUpTip_ordered
    (updateCheckpoints_ordered boostedOrdered (finalized_le_currentJustified invariant.ordered))
    statesHold run.pulledOk, ?_⟩
  intro bounded r kept keptFound
  obtain ⟨later, _, states, _⟩ := computePulledUpTip_frame run.pulledOk
  rw [states, updateCheckpoints_blockStates, run.boosted_blockStates,
    Std.TreeMap.getElem?_insert] at keptFound
  split at keptFound
  · cases keptFound
    apply UInt64.le_trans (b :=
      (run.boosted.updateCheckpoints run.state.currentJustifiedCheckpoint
        run.state.finalizedCheckpoint).finalizedCheckpoint.epoch) ?_ later.2.epoch_le
    simp only [updateCheckpoints_eq, UInt64.le_iff_toNat_le, Checkpoint.toNat_epoch_ite]
    omega
  · exact UInt64.le_trans (bounded keptFound) forward.epoch_le

/-- A block keeps the checkpoints ordered, when each state of the store keeps the invariant. -/
theorem onBlock_ordered {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork}
    (ordered : store.EpochsOrdered) (holds : store.StatesHold)
    (added : store.onBlock config checks sources signed = .ok after) : after.EpochsOrdered :=
  (onBlock_ordered_finalized ordered holds added).1

/-- Replacing the checkpoints keeps the states of the checkpoints and the latest votes. -/
private theorem updateCheckpoints_checkpointStates_latestMessages
    (justified finalized : Checkpoint) :
    (store.updateCheckpoints justified finalized).checkpointStates = store.checkpointStates ∧
      (store.updateCheckpoints justified finalized).latestMessages = store.latestMessages := by
  rw [updateCheckpoints_eq]
  exact ⟨rfl, rfl⟩

/-- The tip pulled up to the end of its epoch keeps the checkpoint states and the latest votes. -/
private theorem computePulledUpTip_checkpointStates_latestMessages {root : Root}
    (pulled : store.computePulledUpTip config root = .ok after) :
    after.checkpointStates = store.checkpointStates ∧
      after.latestMessages = store.latestMessages := by
  unfold computePulledUpTip at pulled
  simp only [bind_ok_iff] at pulled
  obtain ⟨state, -, pulledState, -, block, -, epoch, -, pulled⟩ := pulled
  split at pulled <;> simp only [pure, Except.pure, Except.ok.injEq] at pulled <;> subst pulled
  · simp [updateCheckpoints_checkpointStates_latestMessages, updateUnrealizedCheckpoints_eq]
  · simp [updateUnrealizedCheckpoints_eq]

/-- A tick within a slot keeps the states of the checkpoints and the latest votes. -/
private theorem onTickPerSlot_checkpointStates_latestMessages {timeMs : UInt64}
    (ticked : store.onTickPerSlot config timeMs = .ok after) :
    after.checkpointStates = store.checkpointStates ∧
      after.latestMessages = store.latestMessages := by
  unfold onTickPerSlot at ticked
  simp only [bind_ok_iff] at ticked
  obtain ⟨previous, -, current, -, ticked⟩ := ticked
  split at ticked <;>
    · obtain ⟨_, _, ticked⟩ := ticked
      split at ticked <;> simp only [pure, Except.pure, Except.ok.injEq] at ticked <;>
        subst ticked
      · exact updateCheckpoints_checkpointStates_latestMessages _ _
      · exact ⟨rfl, rfl⟩

/-- The catch-up loop keeps the states of the checkpoints and the latest votes. -/
private theorem tickToSlot_checkpointStates_latestMessages {tickSlot : Slot}
    {start : Store preset fork} (caught : tickToSlot config start tickSlot = .ok after) :
    after.checkpointStates = start.checkpointStates ∧
      after.latestMessages = start.latestMessages :=
  tickToSlot_preserves (P := fun s => s.checkpointStates = start.checkpointStates ∧
      s.latestMessages = start.latestMessages)
    (fun same tick => by
      have step := onTickPerSlot_checkpointStates_latestMessages tick
      exact ⟨step.1.trans same.1, step.2.trans same.2⟩)
    ⟨rfl, rfl⟩ caught

/-- A tick keeps the states of the checkpoints and the latest votes. -/
theorem onTick_checkpointStates_latestMessages {timeMs : UInt64}
    (ticked : store.onTick config timeMs = .ok after) :
    after.checkpointStates = store.checkpointStates ∧
      after.latestMessages = store.latestMessages := by
  obtain ⟨_, caught, -, caughtUp, ticked⟩ := onTick_ok ticked
  have step := onTickPerSlot_checkpointStates_latestMessages ticked
  have rest := tickToSlot_checkpointStates_latestMessages caughtUp
  exact ⟨step.1.trans rest.1, step.2.trans rest.2⟩

/-- An attester slashing keeps the states of the checkpoints and the latest votes. -/
theorem onAttesterSlashing_checkpointStates_latestMessages {checks : SignatureChecks}
    {slashing : AttesterSlashing preset fork}
    (slashed : store.onAttesterSlashing config checks slashing = .ok after) :
    after.checkpointStates = store.checkpointStates ∧
      after.latestMessages = store.latestMessages := by
  unfold onAttesterSlashing at slashed
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at slashed
  obtain ⟨_, _, slashed⟩ := slashed
  subst slashed
  exact ⟨rfl, rfl⟩

/-- A block keeps the states of the checkpoints and the latest votes. -/
theorem onBlock_checkpointStates_latestMessages {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork}
    (added : store.onBlock config checks sources signed = .ok after) :
    after.checkpointStates = store.checkpointStates ∧
      after.latestMessages = store.latestMessages := by
  rcases onBlock_cases added with rfl | ⟨_, -, -, -, ⟨run⟩⟩
  · exact ⟨rfl, rfl⟩
  have voted := run.votedEq
  have recordedKept : run.recorded.checkpointStates = store.checkpointStates ∧
      run.recorded.latestMessages = store.latestMessages := by
    have record := run.recordedOk
    rw [voted] at record
    generalize run.recorded = recorded at record ⊢
    obtain ⟨_, _, _, _, -, -, -, -, _, -, rfl⟩ := recordBlockTimeliness_eq_ok_iff.mp record
    exact ⟨rfl, rfl⟩
  have boostedKept : run.boosted.checkpointStates = run.recorded.checkpointStates ∧
      run.boosted.latestMessages = run.recorded.latestMessages := by
    have boost := run.boostedOk
    generalize run.boosted = boosted at boost ⊢
    obtain ⟨_, _, _, _, -, -, -, -, rfl⟩ := updateProposerBoostRoot_eq_ok_iff.mp boost
    split <;> exact ⟨rfl, rfl⟩
  have pulled := computePulledUpTip_checkpointStates_latestMessages run.pulledOk
  have updated := updateCheckpoints_checkpointStates_latestMessages
    (store := run.boosted) run.state.currentJustifiedCheckpoint run.state.finalizedCheckpoint
  exact ⟨by rw [pulled.1, updated.1, boostedKept.1, recordedKept.1],
    by rw [pulled.2, updated.2, boostedKept.2, recordedKept.2]⟩

/-- The state of a checkpoint, computed from a state within the invariant, keeps the invariant. -/
private theorem computeCheckpointState_invariant {checks : SignatureChecks} {target : Checkpoint}
    {state : BeaconState preset fork} (holds : store.StatesHold)
    (computed : store.computeCheckpointState config checks target = .ok state) :
    Invariant state := by
  unfold computeCheckpointState Store.blockStateAtEpoch at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨base, found, start, -, computed⟩ := computed
  have invariant : Invariant base := holds (blockState_ok_iff.mp found)
  split at computed
  · exact (processSlots_invariant invariant (Base.mapError_ok_iff.mp computed)).1
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact invariant

/-- An attestation keeps the state of each checkpoint within the invariant. -/
private theorem onAttestation_checkpointStatesHold {checks : SignatureChecks}
    {attestation : Attestation preset fork} {isFromBlock : Bool}
    (holds : store.StatesHold) (kept : store.CheckpointStatesHold)
    (attested : store.onAttestation config checks attestation isFromBlock = .ok after) :
    after.CheckpointStatesHold := by
  unfold onAttestation at attested
  simp only [bind_ok_iff] at attested
  obtain ⟨_, _, stored, storing, _, _, _, _, _, _, valid, _, attested⟩ := attested
  have storedHolds : stored.CheckpointStatesHold := by
    rcases storeTargetCheckpointState_eq_ok_iff.mp storing with ⟨-, rfl⟩ | ⟨state, -, computed, rfl⟩
    · exact kept
    · intro checkpoint found keptFound
      simp only [Std.TreeMap.getElem?_insert] at keptFound
      split at keptFound
      · cases keptFound
        exact computeCheckpointState_invariant holds computed
      · exact kept keptFound
  split at attested
  · simp only [pure, Except.pure, Except.ok.injEq] at attested
    subst attested
    intro checkpoint state found
    exact storedHolds found
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at attested

/-- Two checkpoints equal in the order of checkpoints are the same checkpoint. -/
private theorem checkpoint_eq_of_compare_eq {a b : Checkpoint}
    (same : Checkpoint.compare a b = .eq) : a = b := by
  unfold Checkpoint.compare at same
  rw [Ordering.then_eq_eq, Std.LawfulEqCmp.compare_eq_iff_eq,
    Std.LawfulEqCmp.compare_eq_iff_eq] at same
  cases a
  cases b
  cases same.1
  cases same.2
  rfl

/-- The state of a checkpoint, computed by the store, comes from the state of its block. -/
private theorem computeCheckpointState_fromBlock {allowed : SignatureChecks → Prop}
    {checks : SignatureChecks} {target : Checkpoint} {state : BeaconState preset fork}
    -- The signature checks are allowed.
    (ok : allowed checks)
    -- The store computes `state` as the state of the checkpoint `target`.
    (computed : store.computeCheckpointState config checks target = .ok state) :
    -- The store holds a state `base` for the block of the checkpoint.
    ∃ base start, store.blockStates[target.root]? = some base ∧
      -- The first slot of the epoch of the checkpoint is `start`.
      computeStartSlotAtEpoch preset target.epoch = .ok start ∧
      -- Either `base` is at or after `start`, and it is the state of the checkpoint.
      ((start ≤ base.slot ∧ state = base) ∨
        -- Or `base` is before `start`.
        (base.slot < start ∧
          -- Then some allowed setting of the checks takes `base` to `start` and gives that state.
          ∃ checks, allowed checks ∧ processSlots config checks base start = .ok state)) := by
  unfold computeCheckpointState Store.blockStateAtEpoch at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨base, found, start, startOk, computed⟩ := computed
  refine ⟨base, start, blockState_ok_iff.mp found, Base.mapError_ok_iff.mp startOk, ?_⟩
  split at computed
  · exact .inr ⟨‹_›, checks, ok, Base.mapError_ok_iff.mp computed⟩
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact .inl ⟨UInt64.not_lt.mp ‹_›, computed.symm⟩

/-- A store with the same states of blocks and of checkpoints keeps their link. -/
private theorem CheckpointStatesFromBlocks.of_maps {allowed : SignatureChecks → Prop}
    (holds : store.CheckpointStatesFromBlocks config allowed)
    (states : after.blockStates = store.blockStates)
    (kept : after.checkpointStates = store.checkpointStates) :
    after.CheckpointStatesFromBlocks config allowed := by
  intro checkpoint state found
  rw [kept] at found
  rw [states]
  exact holds found

/-- Replacing the checkpoints keeps the unrealized justified checkpoint. -/
theorem updateCheckpoints_unrealizedJustifiedCheckpoint (justified finalized : Checkpoint) :
    (store.updateCheckpoints justified finalized).unrealizedJustifiedCheckpoint =
      store.unrealizedJustifiedCheckpoint := by
  rw [updateCheckpoints_eq]

/-- Replacing the checkpoints keeps the unrealized finalized checkpoint. -/
theorem updateCheckpoints_unrealizedFinalizedCheckpoint (justified finalized : Checkpoint) :
    (store.updateCheckpoints justified finalized).unrealizedFinalizedCheckpoint =
      store.unrealizedFinalizedCheckpoint := by
  rw [updateCheckpoints_eq]

/-- The justified checkpoint after the update: the new one for a greater epoch, else the old one. -/
theorem updateCheckpoints_justifiedCheckpoint_eq (s : Store preset fork) (j f : Checkpoint) :
    (s.updateCheckpoints j f).justifiedCheckpoint =
      if s.justifiedCheckpoint.epoch < j.epoch then j else s.justifiedCheckpoint := by
  rw [updateCheckpoints_eq]

/-- The finalized checkpoint after the update: the new one for a greater epoch, else the old one. -/
theorem updateCheckpoints_finalizedCheckpoint_eq (s : Store preset fork) (j f : Checkpoint) :
    (s.updateCheckpoints j f).finalizedCheckpoint =
      if s.finalizedCheckpoint.epoch < f.epoch then f else s.finalizedCheckpoint := by
  rw [updateCheckpoints_eq]

/-- Replacing the checkpoints keeps the justified checkpoint, or adopts the given one. -/
theorem updateCheckpoints_justifiedCheckpoint (s : Store preset fork) (j f : Checkpoint) :
    (s.updateCheckpoints j f).justifiedCheckpoint = s.justifiedCheckpoint ∨
      (s.updateCheckpoints j f).justifiedCheckpoint = j := by
  rw [updateCheckpoints_justifiedCheckpoint_eq]
  split
  · exact .inr rfl
  · exact .inl rfl

/-- Replacing the checkpoints keeps the finalized checkpoint, or adopts the given one. -/
theorem updateCheckpoints_finalizedCheckpoint (s : Store preset fork) (j f : Checkpoint) :
    (s.updateCheckpoints j f).finalizedCheckpoint = s.finalizedCheckpoint ∨
      (s.updateCheckpoints j f).finalizedCheckpoint = f := by
  rw [updateCheckpoints_finalizedCheckpoint_eq]
  split
  · exact .inr rfl
  · exact .inl rfl

/-- A tick within a slot keeps the unrealized justified checkpoint.

It keeps the justified checkpoint, or adopts the unrealized one. -/
private theorem onTickPerSlot_unrealized {a b : Store preset fork} {time : UInt64}
    (step : a.onTickPerSlot config time = .ok b) :
    b.unrealizedJustifiedCheckpoint = a.unrealizedJustifiedCheckpoint ∧
      (b.justifiedCheckpoint = a.justifiedCheckpoint ∨
        b.justifiedCheckpoint = a.unrealizedJustifiedCheckpoint) := by
  obtain ⟨-, -, -, -, -, moved, which, same, -⟩ := Store.onTickPerSlot_frame step
  rw [same.unrealizedJustified, same.justified]
  rcases which with rfl | rfl
  · exact ⟨rfl, .inl rfl⟩
  · exact ⟨updateCheckpoints_unrealizedJustifiedCheckpoint _ _,
      updateCheckpoints_justifiedCheckpoint _ _ _⟩

/-- Any tick keeps the unrealized justified checkpoint.

It keeps the justified checkpoint, or adopts the unrealized one.

The tick need not move the clock forward. -/
theorem onTick_unrealizedJustifiedCheckpoint {s t : Store preset fork} {time : UInt64}
    (ticked : s.onTick config time = .ok t) :
    t.unrealizedJustifiedCheckpoint = s.unrealizedJustifiedCheckpoint ∧
      (t.justifiedCheckpoint = s.justifiedCheckpoint ∨
        t.justifiedCheckpoint = s.unrealizedJustifiedCheckpoint) := by
  have chain {a b c : Store preset fork}
      (first : b.unrealizedJustifiedCheckpoint = a.unrealizedJustifiedCheckpoint ∧
        (b.justifiedCheckpoint = a.justifiedCheckpoint ∨
          b.justifiedCheckpoint = a.unrealizedJustifiedCheckpoint))
      (second : c.unrealizedJustifiedCheckpoint = b.unrealizedJustifiedCheckpoint ∧
        (c.justifiedCheckpoint = b.justifiedCheckpoint ∨
          c.justifiedCheckpoint = b.unrealizedJustifiedCheckpoint)) :
      c.unrealizedJustifiedCheckpoint = a.unrealizedJustifiedCheckpoint ∧
        (c.justifiedCheckpoint = a.justifiedCheckpoint ∨
          c.justifiedCheckpoint = a.unrealizedJustifiedCheckpoint) := by
    refine ⟨second.1.trans first.1, ?_⟩
    rcases second.2 with eq | eq <;> rw [eq]
    · exact first.2
    · exact .inr first.1
  obtain ⟨_, _, -, caughtUp, ticked⟩ := Store.onTick_ok ticked
  have caught := Store.tickToSlot_preserves (P := fun c =>
      c.unrealizedJustifiedCheckpoint = s.unrealizedJustifiedCheckpoint ∧
        (c.justifiedCheckpoint = s.justifiedCheckpoint ∨
          c.justifiedCheckpoint = s.unrealizedJustifiedCheckpoint))
    (fun held step => chain held (onTickPerSlot_unrealized step)) ⟨rfl, .inl rfl⟩ caughtUp
  exact chain caught (onTickPerSlot_unrealized ticked)

/-! ### What a forward tick does to the two justified checkpoints -/

/-- A forward tick passes a fact of a store at its slot to the store after it. -/
theorem onTick_slot_induction
    -- The fact relates a store and its current slot.
    (P : Store preset fork → Slot → Prop)
    -- Each tick within a slot passes it on, from a slot to a slot at most one later.
    (step : ∀ {s t : Store preset fork} {time : UInt64} {old new : Slot},
      s.getCurrentSlot config = .ok old → t.getCurrentSlot config = .ok new → old ≤ new →
      new.toNat ≤ old.toNat + 1 → P s old → s.onTickPerSlot config time = .ok t → P t new)
    {s t : Store preset fork} {time : UInt64} {old : Slot}
    -- The store `s` is at slot `old`.
    (oldOk : s.getCurrentSlot config = .ok old)
    -- The time of the tick is at or after the time of `s`.
    (forward : s.timeMs ≤ time)
    -- The fact holds for `s` at `old`.
    (holds : P s old)
    -- The tick takes `s` to `t`.
    (tick : s.onTick config time = .ok t) :
    -- The store `t` is at a slot `current`.
    ∃ current, t.getCurrentSlot config = .ok current ∧
      -- That slot is at or after `old`.
      old ≤ current ∧
      -- The fact holds for `t` at `current`.
      P t current := by
  -- The catch-up loop ticks once for each slot up to the target.
  have tickToSlot : ∀ {s t : Store preset fork} {old target : Slot},
      s.getCurrentSlot config = .ok old → old ≤ target → P s old →
      Store.tickToSlot config s target = .ok t →
      t.getCurrentSlot config = .ok target ∧ P t target := by
    intro s t old target oldOk le holds caught
    induction s using Store.tickToSlot.induct config target generalizing old with
    | case1 s ih =>
      rw [Store.tickToSlot.eq_1, bind_ok_iff] at caught
      obtain ⟨current, currentOk, caught⟩ := caught
      rw [oldOk, Except.ok.injEq] at currentOk
      subst current
      split at caught
      · rename_i lt
        simp only [bind_ok_iff] at caught
        obtain ⟨next, nextOk, time, timeOk, ticked, tick, caught⟩ := caught
        split at caught
        · have nextOk := mapError_ok_iff.mp nextOk
          have timeOk := mapError_ok_iff.mp timeOk
          have tickSlot : ticked.getCurrentSlot config = .ok next := by
            unfold Store.getCurrentSlot
            rw [(Store.onTickPerSlot_frame tick).1, (Store.onTickPerSlot_frame tick).2.1,
              computeSlotAtTimeMs_computeTimeAtSlotMs (Store.slotDuration_pos oldOk) timeOk]
            rfl
          have sum := (addChecked_ok_iff.mp nextOk).2
          simp only [UInt64.toNat_one] at sum
          have high : next ≤ target := UInt64.le_iff_toNat_le.mpr (by
            have lt := UInt64.lt_iff_toNat_lt.mp lt
            omega)
          exact ih ticked ‹_› tickSlot high
            (step oldOk tickSlot (UInt64.le_iff_toNat_le.mpr (by omega)) (by omega) holds tick)
            caught
        · cases caught
      · have same : old = target := UInt64.le_antisymm le (UInt64.not_lt.mp ‹_›)
        cases Except.ok.inj caught
        subst target
        exact ⟨oldOk, holds⟩
  have finalSlot := Store.getCurrentSlot_onTick tick
  obtain ⟨target, caught, targetOk, caughtOk, tick⟩ := onTick_ok tick
  have low : old ≤ target := computeSlotAtTimeMs_mono forward
    (mapError_ok_iff.mp oldOk) (mapError_ok_iff.mp targetOk)
  have targetFinal := finalSlot.trans targetOk
  obtain ⟨caughtSlot, caughtHolds⟩ := tickToSlot oldOk low holds caughtOk
  exact ⟨target, targetFinal, low,
    step caughtSlot targetFinal (UInt64.le_refl _) (by omega) caughtHolds tick⟩

/-- A tick within a slot keeps the unrealized checkpoints and may adopt them. -/
private theorem onTickPerSlot_realizes {s t : Store preset fork} {time : UInt64} {old new : Slot}
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The store `s` is at slot `old`.
    (oldOk : s.getCurrentSlot config = .ok old)
    -- The store `t` is at slot `new`.
    (newOk : t.getCurrentSlot config = .ok new)
    -- The tick within a slot takes `s` to `t`.
    (tick : s.onTickPerSlot config time = .ok t) :
    -- The unrealized justified checkpoint stays.
    t.unrealizedJustifiedCheckpoint = s.unrealizedJustifiedCheckpoint ∧
      -- The unrealized finalized checkpoint stays.
      t.unrealizedFinalizedCheckpoint = s.unrealizedFinalizedCheckpoint ∧
      -- Either the justified checkpoint stays.
      (t.justifiedCheckpoint = s.justifiedCheckpoint ∨
        -- Or it becomes the unrealized one.
        t.justifiedCheckpoint = s.unrealizedJustifiedCheckpoint ∧
          -- Then `new` is in a later epoch than `old`.
          computeEpochAtSlot preset old < computeEpochAtSlot preset new) ∧
      -- Either the finalized checkpoint stays.
      (t.finalizedCheckpoint = s.finalizedCheckpoint ∨
        -- Or it becomes the unrealized one.
        t.finalizedCheckpoint = s.unrealizedFinalizedCheckpoint ∧
          -- Then `new` is in a later epoch than `old`.
          computeEpochAtSlot preset old < computeEpochAtSlot preset new) ∧
      -- Suppose `new` is at most one slot after `old`.
      (new.toNat ≤ old.toNat + 1 →
        -- Suppose too that `new` is in a later epoch than `old`.
        computeEpochAtSlot preset old < computeEpochAtSlot preset new →
        -- Then the justified epoch after is at least the unrealized justified epoch before.
        s.unrealizedJustifiedCheckpoint.epoch ≤ t.justifiedCheckpoint.epoch ∧
          -- The same holds for the finalized epochs.
          s.unrealizedFinalizedCheckpoint.epoch ≤ t.finalizedCheckpoint.epoch) := by
  have clock : ({s with timeMs := time} : Store preset fork).getCurrentSlot config = .ok new := by
    simpa only [Store.getCurrentSlot, (Store.onTickPerSlot_frame tick).1,
      (Store.onTickPerSlot_frame tick).2.1] using newOk
  have boundary (step : new.toNat ≤ old.toNat + 1)
      (cross : computeEpochAtSlot preset old < computeEpochAtSlot preset new) :
      old < new ∧ computeSlotsSinceEpochStart preset new = .ok 0 := by
    have lt := UInt64.lt_iff_toNat_lt.mp cross
    simp only [computeEpochAtSlot, UInt64.toNat_div] at lt
    have low := (Nat.div_lt_iff_lt_mul positive).mp lt
    have high := Nat.div_mul_le_self new.toNat preset.SLOTS_PER_EPOCH.toNat
    have rounded := (computeStartSlotAtEpoch_ok_iff.mp
      (computeStartSlotAtEpoch_computeEpochAtSlot (preset := preset) new)).2
    have same : new / preset.SLOTS_PER_EPOCH * preset.SLOTS_PER_EPOCH = new := by
      apply UInt64.toNat_inj.mp
      rw [rounded, computeEpochAtSlot, UInt64.toNat_div]
      omega
    refine ⟨UInt64.lt_iff_toNat_lt.mpr (by omega), ?_⟩
    simp [computeSlotsSinceEpochStart, computeStartSlotAtEpoch_computeEpochAtSlot, same,
      bind, Except.bind, pure, Except.pure]
  unfold Store.onTickPerSlot at tick
  simp only [bind_ok_iff, oldOk, clock, Except.ok.injEq] at tick
  obtain ⟨_, rfl, _, rfl, offset, offsetOk, tick⟩ := tick
  split at tick
  · rename_i realize
    obtain ⟨lt, rfl⟩ := realize
    have cross := epoch_lt_of_offset_zero lt (mapError_ok_iff.mp offsetOk)
    split at tick <;>
    · cases Except.ok.inj tick
      exact ⟨updateCheckpoints_unrealizedJustifiedCheckpoint _ _,
        updateCheckpoints_unrealizedFinalizedCheckpoint _ _,
        (updateCheckpoints_justifiedCheckpoint _ _ _).imp id fun eq => ⟨eq, cross⟩,
        (updateCheckpoints_finalizedCheckpoint _ _ _).imp id fun eq => ⟨eq, cross⟩,
        fun _ _ => ⟨justified_le_updateCheckpoints _ _, finalized_le_updateCheckpoints _ _⟩⟩
  · rename_i kept
    split at tick <;>
    · cases Except.ok.inj tick
      refine ⟨rfl, rfl, .inl rfl, .inl rfl, fun step cross => ?_⟩
      obtain ⟨lt, zero⟩ := boundary step cross
      rw [zero] at offsetOk
      have eq : offset = 0 := by simpa [Except.mapError] using offsetOk.symm
      exact (kept ⟨lt, eq⟩).elim

/-- A forward tick keeps the unrealized checkpoints, and adopts them across an epoch. -/
theorem onTick_realizes {s t : Store preset fork} {time : UInt64}
    {old : Slot}
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The store `s` is at slot `old`.
    (oldOk : s.getCurrentSlot config = .ok old)
    -- The time of the tick is at or after the time of `s`.
    (forward : s.timeMs ≤ time)
    -- The tick takes `s` to `t`.
    (tick : s.onTick config time = .ok t) :
    -- The store `t` is at a slot `current`, at or after `old`.
    ∃ current, t.getCurrentSlot config = .ok current ∧ old ≤ current ∧
      -- The unrealized justified checkpoint stays.
      t.unrealizedJustifiedCheckpoint = s.unrealizedJustifiedCheckpoint ∧
      -- The unrealized finalized checkpoint stays.
      t.unrealizedFinalizedCheckpoint = s.unrealizedFinalizedCheckpoint ∧
      -- Either the justified checkpoint stays.
      (t.justifiedCheckpoint = s.justifiedCheckpoint ∨
        -- Or it becomes the unrealized one.
        t.justifiedCheckpoint = s.unrealizedJustifiedCheckpoint ∧
          -- Then `current` is in a later epoch than `old`.
          computeEpochAtSlot preset old < computeEpochAtSlot preset current) ∧
      -- Either the finalized checkpoint stays.
      (t.finalizedCheckpoint = s.finalizedCheckpoint ∨
        -- Or it becomes the unrealized one.
        t.finalizedCheckpoint = s.unrealizedFinalizedCheckpoint ∧
          -- Then `current` is in a later epoch than `old`.
          computeEpochAtSlot preset old < computeEpochAtSlot preset current) ∧
      -- Suppose `current` is in a later epoch than `old`.
      (computeEpochAtSlot preset old < computeEpochAtSlot preset current →
        -- Then the justified epoch after is at least the unrealized justified epoch before.
        s.unrealizedJustifiedCheckpoint.epoch ≤ t.justifiedCheckpoint.epoch ∧
          -- The same holds for the finalized epochs.
          s.unrealizedFinalizedCheckpoint.epoch ≤ t.finalizedCheckpoint.epoch) := by
  obtain ⟨current, currentOk, le, pending, pendingF, justified, finalized, realized, -⟩ :=
    onTick_slot_induction
    (fun u slot => u.unrealizedJustifiedCheckpoint = s.unrealizedJustifiedCheckpoint ∧
      u.unrealizedFinalizedCheckpoint = s.unrealizedFinalizedCheckpoint ∧
      (u.justifiedCheckpoint = s.justifiedCheckpoint ∨
        u.justifiedCheckpoint = s.unrealizedJustifiedCheckpoint ∧
          computeEpochAtSlot preset old < computeEpochAtSlot preset slot) ∧
      (u.finalizedCheckpoint = s.finalizedCheckpoint ∨
        u.finalizedCheckpoint = s.unrealizedFinalizedCheckpoint ∧
          computeEpochAtSlot preset old < computeEpochAtSlot preset slot) ∧
      (computeEpochAtSlot preset old < computeEpochAtSlot preset slot →
        s.unrealizedJustifiedCheckpoint.epoch ≤ u.justifiedCheckpoint.epoch ∧
          s.unrealizedFinalizedCheckpoint.epoch ≤ u.finalizedCheckpoint.epoch) ∧
      computeEpochAtSlot preset old ≤ computeEpochAtSlot preset slot)
    (fun {u v _ before after} beforeOk afterOk le next
        ⟨pending, pendingF, justified, finalized, realized, oldLe⟩ tick => by
      obtain ⟨same, sameF, step, stepF, stepRealized⟩ :=
        onTickPerSlot_realizes positive beforeOk afterOk tick
      have afterLe : computeEpochAtSlot preset before ≤ computeEpochAtSlot preset after :=
        UInt64.le_iff_toNat_le.mpr (epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp le))
      -- A realized checkpoint stays, or takes the pending one across an epoch.
      have chain {get pend : Store preset fork → Checkpoint}
          (step : get v = get u ∨ get v = pend u ∧
            computeEpochAtSlot preset before < computeEpochAtSlot preset after)
          (held : get u = get s ∨ get u = pend s ∧
            computeEpochAtSlot preset old < computeEpochAtSlot preset before)
          (kept : pend u = pend s) :
          get v = get s ∨ get v = pend s ∧
            computeEpochAtSlot preset old < computeEpochAtSlot preset after := by
        rcases step with eq | ⟨eq, cross⟩
        · rcases held with eq' | ⟨eq', cross'⟩
          · exact .inl (eq.trans eq')
          · exact .inr ⟨eq.trans eq', UInt64.lt_of_lt_of_le cross' afterLe⟩
        · exact .inr ⟨eq.trans kept, UInt64.lt_of_le_of_lt oldLe cross⟩
      refine ⟨same.trans pending, sameF.trans pendingF,
        chain (get := (·.justifiedCheckpoint)) (pend := (·.unrealizedJustifiedCheckpoint))
          step justified pending,
        chain (get := (·.finalizedCheckpoint)) (pend := (·.unrealizedFinalizedCheckpoint))
          stepF finalized pendingF, fun cross => ?_, UInt64.le_trans oldLe afterLe⟩
      · by_cases first : computeEpochAtSlot preset old < computeEpochAtSlot preset before
        · have advance := (Store.onTickPerSlot_frame tick).2.2.1
          exact ⟨UInt64.le_trans (realized first).1 advance.1.epoch_le,
            UInt64.le_trans (realized first).2 advance.2.epoch_le⟩
        · rw [← pending, ← pendingF]
          exact stepRealized next (UInt64.lt_of_le_of_lt (UInt64.not_lt.mp first) cross))
    oldOk forward
    ⟨rfl, rfl, .inl rfl, .inl rfl, fun cross => (UInt64.lt_irrefl _ cross).elim,
      UInt64.le_refl _⟩ tick
  exact ⟨current, currentOk, le, pending, pendingF, justified, finalized, realized⟩

/-! ### The pull-up of a held block reaches the checkpoints of the store after its epoch -/

/-- The pull-up of each held block is at most the unrealized checkpoints.

It is at most the realized checkpoints once the epoch is past that of the block. -/
private def Adoption (store : Store preset fork) (epoch : Epoch) : Prop :=
  ∀ (root : Root) (block : BeaconBlock preset fork) (state pulled : BeaconState preset fork),
    store.blocks[root]? = some block → store.blockStates[root]? = some state →
    processJustificationAndFinalization state = .ok pulled →
    (pulled.currentJustifiedCheckpoint.epoch ≤ store.unrealizedJustifiedCheckpoint.epoch ∧
      pulled.finalizedCheckpoint.epoch ≤ store.unrealizedFinalizedCheckpoint.epoch) ∧
      (computeEpochAtSlot preset block.slot < epoch →
        pulled.currentJustifiedCheckpoint.epoch ≤ store.justifiedCheckpoint.epoch ∧
          pulled.finalizedCheckpoint.epoch ≤ store.finalizedCheckpoint.epoch)

/-- Replacing the unrealized checkpoints lowers no unrealized epoch. -/
private theorem unrealized_bounds (s : Store preset fork) (j f : Checkpoint) :
    (s.unrealizedJustifiedCheckpoint.epoch ≤
          (s.updateUnrealizedCheckpoints j f).unrealizedJustifiedCheckpoint.epoch ∧
        j.epoch ≤ (s.updateUnrealizedCheckpoints j f).unrealizedJustifiedCheckpoint.epoch) ∧
      s.unrealizedFinalizedCheckpoint.epoch ≤
          (s.updateUnrealizedCheckpoints j f).unrealizedFinalizedCheckpoint.epoch ∧
        f.epoch ≤ (s.updateUnrealizedCheckpoints j f).unrealizedFinalizedCheckpoint.epoch := by
  simp only [Store.updateUnrealizedCheckpoints_eq, UInt64.le_iff_toNat_le,
    Checkpoint.toNat_epoch_ite]
  omega

/-- A block that the store adds runs the pull-up of its state, on a store with its checkpoints. -/
theorem onBlock_pulledUp {before after : Store preset fork} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork}
    -- The store handles the signed block and becomes `after`.
    (added : before.onBlock config checks sources signed = .ok after) :
    -- A known block leaves the store as it was.
    after = before ∨ ∃ (blockRoot : Root) (state pulled : BeaconState preset fork)
        (base : Store preset fork) (epoch : Epoch),
      -- Otherwise the block has the root `blockRoot`.
      SszType.hashTreeRoot signed.message = .ok blockRoot ∧
      -- The store before held no block at that root.
      ¬ before.blocks.contains blockRoot ∧
      -- A new block enters the store at its root, with the state after it.
      after.blocks = before.blocks.insert blockRoot signed.message ∧
      after.blockStates = before.blockStates.insert blockRoot state ∧
      -- The store pulls up the state of the block, by justification and finalization.
      processJustificationAndFinalization state = .ok pulled ∧
      -- The store before the block is in the epoch `epoch`.
      before.getCurrentStoreEpoch config = .ok epoch ∧
      -- The store before the pull-up has the old justified checkpoint or the state's current one.
      (base.justifiedCheckpoint = before.justifiedCheckpoint ∨
        base.justifiedCheckpoint = state.currentJustifiedCheckpoint) ∧
      -- Its finalized checkpoint is that of the store before the block or that of the state.
      (base.finalizedCheckpoint = before.finalizedCheckpoint ∨
        base.finalizedCheckpoint = state.finalizedCheckpoint) ∧
      -- Its unrealized justified checkpoint is that of the store before the block.
      base.unrealizedJustifiedCheckpoint = before.unrealizedJustifiedCheckpoint ∧
      -- So is its unrealized finalized checkpoint.
      base.unrealizedFinalizedCheckpoint = before.unrealizedFinalizedCheckpoint ∧
      -- Either the epoch of the block is before the store's epoch.
      ((computeEpochAtSlot preset signed.message.slot < epoch ∧
          -- Then the pull-up records the pulled-up checkpoints as unrealized, then as realized.
          after = (base.updateUnrealizedCheckpoints pulled.currentJustifiedCheckpoint
            pulled.finalizedCheckpoint).updateCheckpoints pulled.currentJustifiedCheckpoint
              pulled.finalizedCheckpoint) ∨
        -- Or the epoch of the block is not before the store's epoch.
        (¬ computeEpochAtSlot preset signed.message.slot < epoch ∧
          -- Then the pull-up records the pulled-up checkpoints as unrealized only.
          after = base.updateUnrealizedCheckpoints pulled.currentJustifiedCheckpoint
            pulled.finalizedCheckpoint)) := by
  rcases Store.onBlock_cases added with rfl | ⟨blockRoot, hashed, fresh, -, ⟨run⟩⟩
  · exact .inl rfl
  have boostSame := run.boosted_sameCheckpoints
  have added := run.pulledOk
  unfold Store.computePulledUpTip at added
  simp only [bind_ok_iff] at added
  obtain ⟨s, found, pulled, processed, block, blockOk, now, nowOk, added⟩ := added
  have found := Store.blockState_ok_iff.mp found
  rw [Store.updateCheckpoints_blockStates, run.boosted_blockStates] at found
  simp only [Std.TreeMap.getElem?_insert_self, Option.some.injEq] at found
  subst s
  have blockFound := Store.block_ok_iff.mp blockOk
  rw [Store.updateUnrealizedCheckpoints_blocks, Store.updateCheckpoints_blocks,
    run.boosted_blocks] at blockFound
  simp only [Std.TreeMap.getElem?_insert_self, Option.some.injEq] at blockFound
  subst block
  have boostedClock := run.boosted_sameClock
  have clock : before.getCurrentStoreEpoch config = .ok now := by
    simp only [Store.getCurrentStoreEpoch, Store.getCurrentSlot,
      Store.updateUnrealizedCheckpoints_timeMs, Store.updateUnrealizedCheckpoints_genesisTimeMs,
      Store.updateCheckpoints_timeMs, Store.updateCheckpoints_genesisTimeMs, boostedClock.1,
      boostedClock.2] at nowOk
    simpa [Store.getCurrentStoreEpoch, Store.getCurrentSlot] using nowOk
  have justified := run.boosted.updateCheckpoints_justifiedCheckpoint
    run.state.currentJustifiedCheckpoint run.state.finalizedCheckpoint
  rw [boostSame.justified] at justified
  have finalized : (run.boosted.updateCheckpoints run.state.currentJustifiedCheckpoint
      run.state.finalizedCheckpoint).finalizedCheckpoint = before.finalizedCheckpoint ∨
      (run.boosted.updateCheckpoints run.state.currentJustifiedCheckpoint
        run.state.finalizedCheckpoint).finalizedCheckpoint = run.state.finalizedCheckpoint :=
    (run.boosted.updateCheckpoints_finalizedCheckpoint _ _).imp_left (·.trans boostSame.finalized)
  refine .inr ⟨blockRoot, run.state, pulled,
    { run.boosted.updateCheckpoints run.state.currentJustifiedCheckpoint
        run.state.finalizedCheckpoint with
      unrealizedJustifications :=
        (run.boosted.updateCheckpoints run.state.currentJustifiedCheckpoint
          run.state.finalizedCheckpoint).unrealizedJustifications.insert blockRoot
            pulled.currentJustifiedCheckpoint }, now, hashed, fresh, run.blocks,
    run.blockStates, mapError_ok_iff.mp processed, clock, justified, finalized, ?_, ?_, ?_⟩
  · show (run.boosted.updateCheckpoints _ _).unrealizedJustifiedCheckpoint = _
    rw [updateCheckpoints_unrealizedJustifiedCheckpoint, boostSame.unrealizedJustified]
  · show (run.boosted.updateCheckpoints _ _).unrealizedFinalizedCheckpoint = _
    rw [updateCheckpoints_unrealizedFinalizedCheckpoint, boostSame.unrealizedFinalized]
  · split at added
    · exact .inl ⟨‹_›, (Except.ok.inj added).symm⟩
    · exact .inr ⟨‹_›, (Except.ok.inj added).symm⟩

/-- Importing a block lowers no unrealized justified epoch. -/
theorem onBlock_unrealized_epoch_le {before after : Store preset fork}
    {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    -- The store imports the signed block.
    (added : before.onBlock config checks sources signed = .ok after) :
    -- The unrealized justified epoch does not go down.
    before.unrealizedJustifiedCheckpoint.epoch ≤ after.unrealizedJustifiedCheckpoint.epoch ∧
      -- Either the justified checkpoint stays.
      (after.justifiedCheckpoint = before.justifiedCheckpoint ∨
        -- Or the store after holds a state `state` at some root `root`.
        ∃ (root : Root) (state pulled : BeaconState preset fork),
          after.blockStates[root]? = some state ∧
          -- Justification and finalization on `state` give its pull-up `pulled`.
          processJustificationAndFinalization state = .ok pulled ∧
          -- The justified epoch of `pulled` is at most the unrealized one after.
          pulled.currentJustifiedCheckpoint.epoch ≤ after.unrealizedJustifiedCheckpoint.epoch ∧
          -- The justified checkpoint becomes that of `state` or of `pulled`.
          (after.justifiedCheckpoint = state.currentJustifiedCheckpoint ∨
            after.justifiedCheckpoint = pulled.currentJustifiedCheckpoint)) := by
  rcases onBlock_pulledUp added with rfl | ⟨blockRoot, state, pulled, base, epoch, -, -, -,
      states, run, -, mid, -, baseU, -, moved⟩
  · exact ⟨UInt64.le_refl _, .inl rfl⟩
  have bounds := (unrealized_bounds base pulled.currentJustifiedCheckpoint
    pulled.finalizedCheckpoint).1
  rw [baseU] at bounds
  have stateHeld : after.blockStates[blockRoot]? = some state := by
    rw [states]
    exact Std.TreeMap.getElem?_insert_self
  rcases moved with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · rw [updateCheckpoints_unrealizedJustifiedCheckpoint]
    refine ⟨bounds.1, ?_⟩
    rcases updateCheckpoints_justifiedCheckpoint _ pulled.currentJustifiedCheckpoint
      pulled.finalizedCheckpoint with eq | eq
    · rw [eq, Store.updateUnrealizedCheckpoints_justifiedCheckpoint]
      rcases mid with eq' | eq'
      · exact .inl eq'
      · exact .inr ⟨blockRoot, state, pulled, stateHeld, run,
          bounds.2, .inl eq'⟩
    · exact .inr ⟨blockRoot, state, pulled, stateHeld, run,
        bounds.2, .inr eq⟩
  · refine ⟨bounds.1, ?_⟩
    rw [Store.updateUnrealizedCheckpoints_justifiedCheckpoint]
    rcases mid with eq | eq
    · exact .inl eq
    · exact .inr ⟨blockRoot, state, pulled, stateHeld, run, bounds.2, .inl eq⟩

/-- Importing a block lowers no unrealized finalized epoch. -/
private theorem onBlock_unrealizedFinalized_epoch_le {before after : Store preset fork}
    {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    (added : before.onBlock config checks sources signed = .ok after) :
    before.unrealizedFinalizedCheckpoint.epoch ≤ after.unrealizedFinalizedCheckpoint.epoch := by
  rcases Store.onBlock_cases added with rfl | ⟨_, -, -, -, ⟨run⟩⟩
  · exact UInt64.le_refl _
  obtain ⟨-, -, -, -, _, tip, -, -, _, moved, same, -⟩ :=
    Store.computePulledUpTip_frame run.pulledOk
  have kept : (run.boosted.updateCheckpoints run.state.currentJustifiedCheckpoint
      run.state.finalizedCheckpoint).unrealizedFinalizedCheckpoint =
        before.unrealizedFinalizedCheckpoint :=
    (updateCheckpoints_unrealizedFinalizedCheckpoint _ _).trans
      run.boosted_sameCheckpoints.unrealizedFinalized
  have bounds := (unrealized_bounds (run.boosted.updateCheckpoints
    run.state.currentJustifiedCheckpoint run.state.finalizedCheckpoint)
      tip.currentJustifiedCheckpoint tip.finalizedCheckpoint).2.1
  rw [kept] at bounds
  rw [same.unrealizedFinalized]
  rcases moved with eq | eq <;> rw [eq]
  · exact bounds
  · rw [updateCheckpoints_unrealizedFinalizedCheckpoint]
    exact bounds

/-- Importing a block adopts its pull-up without losing those of the other blocks. -/
private theorem adoption_block {before after : Store preset fork} {epoch : Epoch}
    {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    (clock : before.getCurrentStoreEpoch config = .ok epoch)
    (old : Adoption before epoch)
    (added : before.onBlock config checks sources signed = .ok after) :
    Adoption after epoch := by
  have monotone := Store.onBlock_checkpointsAdvance added
  have raised := (onBlock_unrealized_epoch_le added).1
  have raisedF := onBlock_unrealizedFinalized_epoch_le added
  rcases onBlock_pulledUp added with rfl | ⟨blockRoot, state, pulled, base, now, -, -,
      blockFields, fields, run, nowOk, -, -, -, -, moved⟩
  · exact old
  cases Except.ok.inj (nowOk.symm.trans clock)
  have pending := unrealized_bounds base pulled.currentJustifiedCheckpoint
    pulled.finalizedCheckpoint
  have finish (pendingNew : pulled.currentJustifiedCheckpoint.epoch ≤
          after.unrealizedJustifiedCheckpoint.epoch ∧
        pulled.finalizedCheckpoint.epoch ≤ after.unrealizedFinalizedCheckpoint.epoch)
      (realized : computeEpochAtSlot preset signed.message.slot < epoch →
        pulled.currentJustifiedCheckpoint.epoch ≤ after.justifiedCheckpoint.epoch ∧
          pulled.finalizedCheckpoint.epoch ≤ after.finalizedCheckpoint.epoch) :
      Adoption after epoch := by
    intro r b s p known held runAt
    rw [fields, Std.TreeMap.getElem?_insert] at held
    rw [blockFields, Std.TreeMap.getElem?_insert] at known
    split at held
    · rename_i eq
      simp only [eq, ↓reduceIte] at known
      cases held
      cases known
      cases Except.ok.inj (run.symm.trans runAt)
      exact ⟨pendingNew, realized⟩
    · rename_i ne
      simp only [ne, ↓reduceIte] at known
      obtain ⟨a, b⟩ := old r b s p known held runAt
      exact ⟨⟨UInt64.le_trans a.1 raised, UInt64.le_trans a.2 raisedF⟩,
        fun earlier => ⟨UInt64.le_trans (b earlier).1 monotone.1.epoch_le,
          UInt64.le_trans (b earlier).2 monotone.2.epoch_le⟩⟩
  rcases moved with ⟨-, rfl⟩ | ⟨notEarlier, rfl⟩
  · apply finish
    · rw [updateCheckpoints_unrealizedJustifiedCheckpoint,
        updateCheckpoints_unrealizedFinalizedCheckpoint]
      exact ⟨pending.1.2, pending.2.2⟩
    · intro _
      exact ⟨justified_le_updateCheckpoints _ _, finalized_le_updateCheckpoints _ _⟩
  · apply finish ⟨pending.1.2, pending.2.2⟩
    intro earlier
    exact (notEarlier earlier).elim

end Store

variable {config : Config} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {store : Store preset fork}

/-- A reachable store keeps checkpoint order, state invariants and held-state finality bounds.

The anchor state must keep the invariant. -/
theorem Store.Reachable.ordered_finalized (anchor : Invariant anchorState)
    (reachable : Store.Reachable config anchorState anchorBlock store) :
    (store.EpochsOrdered ∧ store.StatesHold) ∧
      ∀ {root : Root} {state : BeaconState preset fork}, store.blockStates[root]? = some state →
        state.finalizedCheckpoint.epoch ≤ store.finalizedCheckpoint.epoch := by
  induction reachable with
  | anchor made =>
    obtain ⟨anchorRun⟩ := getForkchoiceStore_ok made
    obtain ⟨root, -, -, states⟩ := getForkchoiceStore_maps made
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · unfold Store.EpochsOrdered
      rw [anchorRun.justifiedCheckpointOk, anchorRun.finalizedCheckpointOk,
        anchorRun.unrealizedJustifiedCheckpointOk, anchorRun.unrealizedFinalizedCheckpointOk]
      exact ⟨UInt64.le_refl _, UInt64.le_refl _⟩
    · intro blockRoot state found
      rw [states, Std.TreeMap.getElem?_insert] at found
      split at found
      · cases found
        exact anchor
      · simp at found
    · intro blockRoot state found
      rw [states, Std.TreeMap.getElem?_insert] at found
      split at found
      · cases found
        rw [anchorRun.finalizedCheckpointOk]
        exact UInt64.le_trans (Store.finalized_le_currentJustified anchor.ordered)
          (UInt64.le_trans anchor.settled (getPreviousEpoch_le _))
      · simp at found
  | tick _ ticked ih =>
    exact ⟨⟨Store.onTick_ordered ih.1.1 ticked,
      Store.StatesHold.of_eq ih.1.2 (Store.onTick_frame ticked).2.2.2⟩,
      Store.held_finalized_of_frame ih.2
        (Store.onTick_frame ticked).2.2.2 (Store.onTick_frame ticked).2.1.2⟩
  | block _ added ih =>
    have result := Store.onBlock_ordered_finalized ih.1.1 ih.1.2 added
    exact ⟨⟨result.1, Store.onBlock_statesHold ih.1.2 added⟩, result.2 ih.2⟩
  | attestation _ attested ih =>
    exact ⟨⟨Store.onAttestation_ordered ih.1.1 attested,
      Store.StatesHold.of_eq ih.1.2 (Store.onAttestation_frame attested).2.2.1⟩,
      Store.held_finalized_of_frame ih.2 (Store.onAttestation_frame attested).2.2.1
        (Store.onAttestation_frame attested).1.2⟩
  | attesterSlashing _ slashed ih =>
    exact ⟨⟨Store.onAttesterSlashing_ordered ih.1.1 slashed,
      Store.StatesHold.of_eq ih.1.2 (Store.onAttesterSlashing_frame slashed).2.2.1⟩,
      Store.held_finalized_of_frame ih.2 (Store.onAttesterSlashing_frame slashed).2.2.1
        (Store.onAttesterSlashing_frame slashed).1.2⟩
  | payloadAttestation _ voted ih =>
    exact ⟨⟨Store.onPayloadAttestationMessage_ordered ih.1.1 voted,
      Store.StatesHold.of_eq ih.1.2 (onPayloadAttestationMessage_onlyPtcVotes voted).frame.2.2⟩,
      Store.held_finalized_of_frame ih.2
        (onPayloadAttestationMessage_onlyPtcVotes voted).frame.2.2
        (onPayloadAttestationMessage_onlyPtcVotes voted).frame.1.2⟩
  | envelope _ accepted ih =>
    exact ⟨⟨Store.onExecutionPayloadEnvelope_ordered ih.1.1 accepted,
      Store.StatesHold.of_eq ih.1.2 (Store.onExecutionPayloadEnvelope_frame accepted).2.2⟩,
      Store.held_finalized_of_frame ih.2 (Store.onExecutionPayloadEnvelope_frame accepted).2.2
        (Store.onExecutionPayloadEnvelope_frame accepted).1.2⟩

/-- A reachable store keeps its checkpoints ordered and its states in the invariant.

The anchor state must keep the invariant. -/
theorem Store.Reachable.ordered (anchor : Invariant anchorState)
    (reachable : Store.Reachable config anchorState anchorBlock store) :
    store.EpochsOrdered ∧ store.StatesHold :=
  (reachable.ordered_finalized anchor).1

/-- A reachable store keeps the state of each checkpoint in the invariant.

The anchor state must keep the invariant. -/
theorem Store.Reachable.checkpointStatesHold (anchor : Invariant anchorState)
    (reachable : Store.Reachable config anchorState anchorBlock store) :
    store.CheckpointStatesHold := by
  induction reachable with
  | anchor made =>
    obtain ⟨anchorRoot, -, states⟩ := getForkchoiceStore_checkpointStates made
    intro checkpoint state found
    rw [states, Std.TreeMap.getElem?_insert] at found
    split at found
    · cases found
      exact anchor
    · simp at found
  | tick _ ticked ih =>
    intro checkpoint state found
    exact ih (by rwa [(Store.onTick_checkpointStates_latestMessages ticked).1] at found)
  | block _ added ih =>
    intro checkpoint state found
    exact ih (by rwa [(Store.onBlock_checkpointStates_latestMessages added).1] at found)
  | attestation previous attested ih =>
    exact Store.onAttestation_checkpointStatesHold (previous.ordered anchor).2 ih attested
  | attesterSlashing _ slashed ih =>
    intro checkpoint state found
    rw [(Store.onAttesterSlashing_checkpointStates_latestMessages slashed).1] at found
    exact ih found
  | payloadAttestation _ voted ih =>
    obtain ⟨_, _, rfl⟩ := onPayloadAttestationMessage_onlyPtcVotes voted
    exact ih
  | envelope _ accepted ih =>
    obtain ⟨_, rfl⟩ := onExecutionPayloadEnvelope_changes accepted
    exact ih

/-- The finalized epoch of a reachable store is at most its justified epoch.

The anchor state must keep the invariant of the state transition, as a genesis state does.

Another module ties the finalized checkpoint to the justified one after the anchor epoch.

There it is on the justified chain, or two runs bound the accountable stake or show hash evidence.
-/
theorem Store.Reachable.finalized_le_justified (anchor : Invariant anchorState)
    (reachable : Store.Reachable config anchorState anchorBlock store) :
    store.finalizedCheckpoint.epoch ≤ store.justifiedCheckpoint.epoch :=
  (reachable.ordered anchor).1.1

/-- The current justified epoch of each held state is at most the justified epoch of the store.

A block passes the current justified checkpoint of its state to the store.

The justified epoch of the store never decreases.

The anchor state must keep the invariant of the state transition. -/
theorem Store.Reachable.justified_le_of_blockState (anchor : Invariant anchorState)
    (reachable : Store.Reachable config anchorState anchorBlock store) {root : Root}
    {state : BeaconState preset fork} (held : store.blockStates[root]? = some state) :
    state.currentJustifiedCheckpoint.epoch ≤ store.justifiedCheckpoint.epoch := by
  refine (Store.ReachableRules.mk (P := fun store => ∀ (r : Root) (s : BeaconState preset fork),
      store.blockStates[r]? = some s →
        s.currentJustifiedCheckpoint.epoch ≤ store.justifiedCheckpoint.epoch)
    ?_ ?_ ?_).reachable reachable root state held
  · intro _ made r s found
    obtain ⟨anchorRoot, _, _, states⟩ := getForkchoiceStore_maps made
    obtain ⟨anchorRun⟩ := getForkchoiceStore_ok made
    rw [states, getElem?_insert_root] at found
    split at found
    · cases Option.some.inj found
      rw [anchorRun.justifiedCheckpointOk]
      exact UInt64.le_trans anchor.settled (getPreviousEpoch_le _)
    · simp at found
  · intro _ _ _ _ _ _ _ ih added
    rcases Store.onBlock_cases added with rfl | ⟨_, -, -, -, ⟨run⟩⟩
    · exact ih
    intro r s found
    rw [run.blockStates, Std.TreeMap.getElem?_insert] at found
    split at found
    · cases found
      exact UInt64.le_trans (Store.justified_le_updateCheckpoints _ _)
        (Store.computePulledUpTip_frame run.pulledOk).1.1.epoch_le
    · exact UInt64.le_trans (ih _ _ found) run.checkpointsAdvance.1.epoch_le
  · exact fun ih step r s found =>
      UInt64.le_trans (ih r s (step.blockStates ▸ found)) step.checkpointsAdvance.1.epoch_le

/-- Forward clocks adopt the pull-up of each held block by the epoch after that block. -/
private theorem Store.ForwardReachable.adoption (anchor : Invariant anchorState)
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (slots : 0 < config.SLOT_DURATION_MS) :
    ∃ current, store.getCurrentSlot config = .ok current ∧
      store.Adoption (computeEpochAtSlot preset current) := by
  induction forward with
  | anchor made =>
    refine ⟨anchorState.slot, getCurrentSlot_getForkchoiceStore slots made, ?_⟩
    obtain ⟨_, _, _, states⟩ := getForkchoiceStore_maps made
    obtain ⟨anchorRun⟩ := getForkchoiceStore_ok made
    intro root block state pulled _ held run
    rw [states, getElem?_insert_root] at held
    split at held
    · cases Option.some.inj held
      have facts := processJustificationAndFinalization_invariant anchor.ordered anchor.settled run
      have bound := facts.2.2.1
      have boundF := UInt64.le_trans (Store.finalized_le_currentJustified facts.1) bound
      exact ⟨⟨anchorRun.unrealizedJustifiedCheckpointOk ▸ bound,
          anchorRun.unrealizedFinalizedCheckpointOk ▸ boundF⟩,
        fun _ => ⟨anchorRun.justifiedCheckpointOk ▸ bound,
          anchorRun.finalizedCheckpointOk ▸ boundF⟩⟩
    · simp at held
  | tick _ le tick ih =>
    obtain ⟨old, clock, oldAdoption⟩ := ih
    obtain ⟨current, currentOk, _, same, sameF, _, _, realized⟩ :=
      Store.onTick_realizes positive clock le tick
    refine ⟨current, currentOk, ?_⟩
    intro root block state pulled known held run
    obtain ⟨a, b⟩ := oldAdoption root block state pulled
      ((Store.onTick_frame tick).2.2.1 ▸ known) ((Store.onTick_frame tick).2.2.2 ▸ held) run
    refine ⟨⟨same ▸ a.1, sameF ▸ a.2⟩, fun earlier => ?_⟩
    by_cases cross : computeEpochAtSlot preset old < computeEpochAtSlot preset current
    · exact ⟨UInt64.le_trans a.1 (realized cross).1, UInt64.le_trans a.2 (realized cross).2⟩
    · have b := b (UInt64.lt_of_lt_of_le earlier (UInt64.not_lt.mp cross))
      have advance := (Store.onTick_frame tick).2.1
      exact ⟨UInt64.le_trans b.1 advance.1.epoch_le, UInt64.le_trans b.2 advance.2.epoch_le⟩
  | block _ added ih =>
    obtain ⟨current, clock, h⟩ := ih
    exact ⟨current, (Store.onBlock_sameClock added).getCurrentSlot.trans clock,
      Store.adoption_block (by simp [Store.getCurrentStoreEpoch, clock, bind, Except.bind,
        pure, Except.pure]) h added⟩
  | attestation _ attested ih =>
    obtain ⟨current, clock, h⟩ := ih
    refine ⟨current, (Store.onAttestation_sameClock attested).getCurrentSlot.trans clock, ?_⟩
    have frame := Store.onAttestation_frame attested
    intro root block state pulled known held run
    obtain ⟨a, b⟩ := h root block state pulled (frame.2.1 ▸ known) (frame.2.2.1 ▸ held) run
    have same := frame.2.2.2.1
    exact ⟨by rw [same.unrealizedJustified, same.unrealizedFinalized]; exact a,
      fun earlier => by rw [same.justified, same.finalized]; exact b earlier⟩
  | attesterSlashing _ slashed ih =>
    obtain ⟨current, clock, h⟩ := ih
    refine ⟨current, (Store.onAttesterSlashing_sameClock slashed).getCurrentSlot.trans clock, ?_⟩
    have frame := Store.onAttesterSlashing_frame slashed
    intro root block state pulled known held run
    obtain ⟨a, b⟩ := h root block state pulled (frame.2.1 ▸ known) (frame.2.2.1 ▸ held) run
    have same := frame.2.2.2.1
    exact ⟨by rw [same.unrealizedJustified, same.unrealizedFinalized]; exact a,
      fun earlier => by rw [same.justified, same.finalized]; exact b earlier⟩
  | payloadAttestation _ voted ih =>
    obtain ⟨_, _, rfl⟩ := Store.onPayloadAttestationMessage_onlyPtcVotes voted
    exact ih
  | envelope _ accepted ih =>
    obtain ⟨_, rfl⟩ := Store.onExecutionPayloadEnvelope_changes accepted
    exact ih

/-- Past the epoch of a held block, its pull-up is at most the justified checkpoint of the store. -/
theorem Store.ForwardReachable.justified_le_of_pulledUp
    -- The anchor state keeps the invariant of the state transition.
    (anchor : Invariant anchorState)
    -- The handlers build the store from the anchor, and no tick sets the time back.
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The store is at slot `current`.
    {current : Slot} (currentOk : store.getCurrentSlot config = .ok current) {root : Root}
    {block : BeaconBlock preset fork} {state pulled : BeaconState preset fork}
    -- The store knows the block at `root`.
    (known : store.blocks[root]? = some block)
    -- The store holds `state` for that block.
    (held : store.blockStates[root]? = some state)
    -- Justification and finalization on `state` give its pull-up `pulled`.
    (run : processJustificationAndFinalization state = .ok pulled)
    -- The block is in an epoch before that of `current`.
    (earlier : computeEpochAtSlot preset block.slot < computeEpochAtSlot preset current) :
    -- The justified epoch of the pull-up is at most that of the store.
    pulled.currentJustifiedCheckpoint.epoch ≤ store.justifiedCheckpoint.epoch := by
  -- A block of an earlier epoch passes its pull-up to the store when it arrives.
  --
  -- The first tick of a new epoch adopts the unrealized justified checkpoint.
  --
  -- That checkpoint is at least the pull-up of each held block.
  obtain ⟨now, nowOk, adopted⟩ := forward.adoption anchor positive slots
  cases Except.ok.inj (currentOk.symm.trans nowOk)
  exact ((adopted root block state pulled known held run).2 earlier).1

/-- Past the epoch of a held block, its pull-up is at most the finalized checkpoint of the store. -/
theorem Store.ForwardReachable.finalized_le_of_pulledUp
    -- The anchor state keeps the invariant of the state transition.
    (anchor : Invariant anchorState)
    -- The handlers build the store from the anchor, and no tick sets the time back.
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    -- The store is at slot `current`.
    {current : Slot} (currentOk : store.getCurrentSlot config = .ok current) {root : Root}
    {block : BeaconBlock preset fork} {state pulled : BeaconState preset fork}
    -- The store knows the block at `root`.
    (known : store.blocks[root]? = some block)
    -- The store holds `state` for that block.
    (held : store.blockStates[root]? = some state)
    -- Justification and finalization on `state` give its pull-up `pulled`.
    (run : processJustificationAndFinalization state = .ok pulled)
    -- The block is in an epoch before that of `current`.
    (earlier : computeEpochAtSlot preset block.slot < computeEpochAtSlot preset current) :
    -- The finalized epoch of the pull-up is at most that of the store.
    pulled.finalizedCheckpoint.epoch ≤ store.finalizedCheckpoint.epoch := by
  obtain ⟨now, nowOk, adopted⟩ := forward.adoption anchor preset.slotsPerEpoch_toNat_pos
    (Store.slotDuration_pos currentOk)
  cases Except.ok.inj (currentOk.symm.trans nowOk)
  exact ((adopted root block state pulled known held run).2 earlier).2

/-- The pull-up of each held block is at most the unrealized justified checkpoint of the store.

The anchor state must keep the invariant of the state transition. -/
theorem Store.ForwardReachable.pulledUp_le_unrealized (anchor : Invariant anchorState)
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (slots : 0 < config.SLOT_DURATION_MS)
    {root : Root} {block : BeaconBlock preset fork} {state pulled : BeaconState preset fork}
    (known : store.blocks[root]? = some block) (held : store.blockStates[root]? = some state)
    (run : processJustificationAndFinalization state = .ok pulled) :
    pulled.currentJustifiedCheckpoint.epoch ≤ store.unrealizedJustifiedCheckpoint.epoch := by
  obtain ⟨_, _, adopted⟩ := forward.adoption anchor positive slots
  exact (adopted root block state pulled known held run).1.1

/-- The state of a block of a reachable store, pulled up to the current epoch, keeps the invariant.

The anchor state must keep the invariant of the state transition. -/
theorem Store.Reachable.getPulledUpHeadState_invariant (anchor : Invariant anchorState)
    (reachable : Store.Reachable config anchorState anchorBlock store) {head : Root}
    {state : BeaconState preset fork}
    (pulled : store.getPulledUpHeadState config head = .ok state) : Invariant state := by
  have states : store.StatesHold := (reachable.ordered anchor).2
  unfold Store.getPulledUpHeadState at pulled
  simp only [bind_ok_iff] at pulled
  obtain ⟨headState, found, _, _, pulled⟩ := pulled
  have holds : Invariant headState := states (Store.blockState_ok_iff.mp found)
  split at pulled
  · simp only [bind_ok_iff] at pulled
    obtain ⟨_, _, processed⟩ := pulled
    exact (processSlots_invariant holds (Base.mapError_ok_iff.mp processed)).1
  · simp only [pure, Except.pure, Except.ok.injEq] at pulled
    subst pulled
    exact holds

/-- The state of a block of a reachable store, pulled up to the current epoch, has whole balances.

Each of its effective balances is a whole number of increments.

This is the source of balances of the votes for the target of the current epoch.

The anchor state must keep the invariant of the state transition. -/
theorem Store.Reachable.getPulledUpHeadState_aligned (anchor : Invariant anchorState)
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The largest effective balances of the preset must be whole numbers of increments.
    (maxAligned : MaxEffectiveBalancesAligned preset) {head : Root}
    {state : BeaconState preset fork}
    (pulled : store.getPulledUpHeadState config head = .ok state) :
    EffectiveBalancesAligned state :=
  (reachable.getPulledUpHeadState_invariant anchor pulled).aligned maxAligned

/-- The state of a checkpoint of a reachable store has whole effective balances.

This is the source of balances of the confirmation of a block.

The anchor state must keep the invariant of the state transition.

The largest effective balances of the preset must be whole numbers of increments. -/
theorem Store.Reachable.checkpointState_aligned (anchor : Invariant anchorState)
    (reachable : Store.Reachable config anchorState anchorBlock store)
    (maxAligned : MaxEffectiveBalancesAligned preset) {checkpoint : Checkpoint}
    {state : BeaconState preset fork} (found : store.checkpointState checkpoint = .ok state) :
    EffectiveBalancesAligned state :=
  ((reachable.checkpointStatesHold anchor) (Store.checkpointState_ok_iff.mp found)).aligned
    maxAligned

/-- The store built from the anchor has each checkpoint state from its block. -/
private theorem Store.CheckpointStatesFromBlocks.anchor {allowed : SignatureChecks → Prop}
    (made : getForkchoiceStore config anchorState anchorBlock = .ok store) :
    store.CheckpointStatesFromBlocks config allowed := by
  obtain ⟨anchorRoot, rootOk, states⟩ := getForkchoiceStore_checkpointStates made
  obtain ⟨_, rootOk', blocks, blockStates⟩ := getForkchoiceStore_maps made
  rw [rootOk, Except.ok.injEq] at rootOk'
  subst rootOk'
  intro checkpoint state found
  rw [states, Std.TreeMap.getElem?_insert] at found
  split at found
  · rename_i same
    cases found
    obtain rfl := Store.checkpoint_eq_of_compare_eq same
    have startOk := computeStartSlotAtEpoch_computeEpochAtSlot (preset := preset)
      anchorState.slot
    refine ⟨anchorState, _, by simp [blockStates], startOk, .inl ⟨?_, rfl⟩⟩
    obtain ⟨-, value⟩ := computeStartSlotAtEpoch_ok_iff.mp startOk
    rw [UInt64.le_iff_toNat_le, value, computeEpochAtSlot, UInt64.toNat_div]
    exact Nat.div_mul_le_self _ _
  · simp at found

/-- A block keeps each checkpoint state linked to the state of its block. -/
private theorem Store.CheckpointStatesFromBlocks.onBlock {allowed : SignatureChecks → Prop}
    {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork} {prior after : Store preset fork}
    (previous : Store.Reachable config anchorState anchorBlock prior)
    (ih : prior.CheckpointStatesFromBlocks config allowed)
    (added : prior.onBlock config checks sources signed = .ok after) :
    after.CheckpointStatesFromBlocks config allowed := by
  rcases Store.onBlock_same_or_insert added with
    same | ⟨blockRoot, -, fresh, blocks, -, state, -, -, states⟩
  · subst same
    exact ih
  have kept := (Store.onBlock_checkpointStates_latestMessages added).1
  intro checkpoint checkpointState found
  rw [kept] at found
  obtain ⟨base, start, baseFound, rest⟩ := ih found
  refine ⟨base, start, ?_, rest⟩
  have other : blockRoot ≠ checkpoint.root := by
    rintro rfl
    rw [previous.blockState_eq_none fresh] at baseFound
    cases baseFound
  rw [states, getElem?_insert_root]
  simp only [other, ↓reduceIte]
  exact baseFound

/-- An attestation handled with an allowed setting keeps each checkpoint state linked to its block.

Its target state is computed from the state of the block of the target. -/
private theorem Store.CheckpointStatesFromBlocks.onAttestation
    {allowed : SignatureChecks → Prop} {checks : SignatureChecks}
    {attestation : Attestation preset fork} {isFromBlock : Bool} {prior after : Store preset fork}
    (ok : allowed checks) (ih : prior.CheckpointStatesFromBlocks config allowed)
    (attested : prior.onAttestation config checks attestation isFromBlock = .ok after) :
    after.CheckpointStatesFromBlocks config allowed := by
  obtain ⟨-, -, states, -⟩ := Store.onAttestation_frame attested
  unfold Store.onAttestation at attested
  simp only [bind_ok_iff] at attested
  obtain ⟨_, _, stored, storing, _, _, _, _, _, _, _, _, attested⟩ := attested
  have storedFrom : stored.CheckpointStatesFromBlocks config allowed := by
    rcases Store.storeTargetCheckpointState_eq_ok_iff.mp storing with
        ⟨-, rfl⟩ | ⟨_, -, computed, rfl⟩
    · exact ih
    · intro checkpoint state keptFound
      simp only [Std.TreeMap.getElem?_insert] at keptFound
      split at keptFound
      · rename_i same
        cases keptFound
        obtain rfl := Store.checkpoint_eq_of_compare_eq same
        exact Store.computeCheckpointState_fromBlock ok computed
      · exact ih keptFound
  split at attested
  · simp only [pure, Except.pure, Except.ok.injEq] at attested
    subst attested
    intro checkpoint state found
    exact storedFrom found
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at attested

/-- Each state that a reachable store keeps for a checkpoint comes from the state of its block.

It is that state when that state is at the start of the epoch or later.

Otherwise it is that state with its slots processed to the start of the epoch.

The slots may run with any setting of the signature checks. -/
theorem Store.Reachable.checkpointStatesFromBlocks
    (reachable : Store.Reachable config anchorState anchorBlock store) :
    store.CheckpointStatesFromBlocks config (fun _ => True) := by
  induction reachable with
  | anchor made => exact .anchor made
  | tick _ ticked ih =>
    exact ih.of_maps (Store.onTick_frame ticked).2.2.2
      (Store.onTick_checkpointStates_latestMessages ticked).1
  | block previous added ih => exact .onBlock previous ih added
  | attestation _ attested ih => exact .onAttestation trivial ih attested
  | attesterSlashing _ slashed ih =>
    exact ih.of_maps (Store.onAttesterSlashing_frame slashed).2.2.1
      (Store.onAttesterSlashing_checkpointStates_latestMessages slashed).1
  | payloadAttestation _ voted ih =>
    obtain ⟨_, _, rfl⟩ := onPayloadAttestationMessage_onlyPtcVotes voted
    exact ih
  | envelope _ accepted ih =>
    obtain ⟨_, rfl⟩ := onExecutionPayloadEnvelope_changes accepted
    exact ih

/-- In a store built with one setting of the checks, each checkpoint state comes from its block.

It is the state of its block, or that state processed to the start of the epoch of the checkpoint.

The slots run with that setting. -/
theorem Store.ForwardReachableWith.checkpointStatesFromBlocks {checks : SignatureChecks}
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store) :
    store.CheckpointStatesFromBlocks config (· = checks) := by
  induction reached with
  | anchor made => exact .anchor made
  | tick _ _ ticked ih =>
    exact ih.of_maps (Store.onTick_frame ticked).2.2.2
      (Store.onTick_checkpointStates_latestMessages ticked).1
  | block previous added ih => exact .onBlock previous.reachable ih added
  | attestation _ attested ih => exact .onAttestation rfl ih attested
  | attesterSlashing _ slashed ih =>
    exact ih.of_maps (Store.onAttesterSlashing_frame slashed).2.2.1
      (Store.onAttesterSlashing_checkpointStates_latestMessages slashed).1
  | payloadAttestation _ voted ih =>
    obtain ⟨_, _, rfl⟩ := onPayloadAttestationMessage_onlyPtcVotes voted
    exact ih
  | envelope _ accepted ih =>
    obtain ⟨_, rfl⟩ := onExecutionPayloadEnvelope_changes accepted
    exact ih

/-- A checkpoint state is in the epoch of its checkpoint or a later one.

The epoch of the checkpoint must be that of a slot, so that a zero epoch length is covered.

The state comes from the state of the checkpoint block, perhaps processed to the start of the epoch.

The store is built with one setting of the checks. -/
theorem Store.ForwardReachableWith.epoch_le_of_checkpointState {checks : SignatureChecks}
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    {slot : Slot} {checkpoint : Checkpoint} {state : BeaconState preset fork}
    (found : store.checkpointStates[checkpoint]? = some state)
    (epochOf : checkpoint.epoch = computeEpochAtSlot preset slot) :
    (computeEpochAtSlot preset slot).toNat ≤ (getCurrentEpoch state).toNat := by
  obtain ⟨base, start, baseFound, startOk, fromBlock⟩ := reached.checkpointStatesFromBlocks found
  have startLe : start ≤ state.slot := by
    rcases fromBlock with ⟨baseLe, rfl⟩ | ⟨-, _, -, slotsOk⟩
    · exact baseLe
    · exact (processSlots_slot slotsOk).2 ▸ UInt64.le_refl _
  rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | positive
  · rw [computeEpochAtSlot, UInt64.toNat_div, zero, Nat.div_zero]
    exact Nat.zero_le _
  · rw [epochOf] at startOk
    rw [← computeEpochAtSlot_computeStartSlotAtEpoch (UInt64.lt_iff_toNat_lt.mpr positive)
      startOk, getCurrentEpoch_toNat]
    exact epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp startLe)

end EthLib.Consensus
