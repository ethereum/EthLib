module

public import EthLib.Consensus.ForkChoice.FastConfirmation
public import EthLib.Consensus.Proofs.ForkChoice.ForwardClock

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
def EpochsOrdered (store : Store preset) : Prop :=
  store.finalizedCheckpoint.epoch ≤ store.justifiedCheckpoint.epoch ∧
    -- The unrealized checkpoints become those of the store at a new epoch.
    store.unrealizedFinalizedCheckpoint.epoch ≤ store.unrealizedJustifiedCheckpoint.epoch

/-- Every block state of the store at its fork keeps the invariant of the state transition. -/
def StatesHold (store : Store preset) (fork : Fork) : Prop :=
  ∀ {root : Root} {state : BeaconState preset fork},
    store.blockStates[root]? = some ⟨fork, state⟩ → Invariant state

/-- Each state at its fork that the store keeps for a checkpoint keeps the invariant. -/
def CheckpointStatesHold (store : Store preset) (fork : Fork) : Prop :=
  ∀ {checkpoint : Checkpoint} {state : BeaconState preset fork},
    store.checkpointStates[checkpoint]? = some ⟨fork, state⟩ → Invariant state

/-- Each state that the store keeps for a checkpoint comes from the state of its block.

It is that state when that state is at the start of the epoch or later.

Otherwise it is that state with its slots processed to the start of the epoch.

The slots run with a setting of the signature checks that the given predicate allows. -/
def CheckpointStatesFromBlocks (config : Config) (allowed : SignatureChecks → Prop)
    (store : Store preset) (fork : Fork) : Prop :=
  ∀ ⦃checkpoint : Checkpoint⦄ ⦃state : BeaconState preset fork⦄,
    store.checkpointStates[checkpoint]? = some ⟨fork, state⟩ →
      ∃ base start, store.blockStates[checkpoint.root]? = some ⟨fork, base⟩ ∧
        computeStartSlotAtEpoch preset checkpoint.epoch = .ok start ∧
        ((start ≤ base.slot ∧ state = base) ∨
          (base.slot < start ∧
            ∃ checks, allowed checks ∧ processSlots config checks base start = .ok state))

variable {config : Config} {store after : Store preset}

theorem StatesHold.of_eq (holds : store.StatesHold fork)
    (states : after.blockStates = store.blockStates) : after.StatesHold fork := by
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

/-- A store with the checkpoints of an ordered store is ordered. -/
private theorem EpochsOrdered.of_checkpoints (ordered : store.EpochsOrdered)
    (same : SameCheckpoints store after) : after.EpochsOrdered := by
  unfold EpochsOrdered
  rw [same.justified, same.finalized, same.unrealizedJustified, same.unrealizedFinalized]
  exact ordered

/-- The tip pulled up to the end of its epoch keeps the checkpoints ordered. -/
theorem computePulledUpTip_ordered {root : Root}
    (ordered : store.EpochsOrdered) (holds : store.StatesHold fork)
    (pulled : store.computePulledUpTip config fork root = .ok after) : after.EpochsOrdered := by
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
theorem catchUp_ordered {tickSlot : Slot} {start : Store preset}
    (ordered : start.EpochsOrdered) (caught : catchUp config start tickSlot = .ok after) :
    after.EpochsOrdered :=
  catchUp_preserves (fun ordered tick => onTickPerSlot_ordered ordered tick) ordered caught

/-- A tick keeps the checkpoints ordered. -/
theorem onTick_ordered {timeMs : UInt64} (ordered : store.EpochsOrdered)
    (ticked : store.onTick config timeMs = .ok after) : after.EpochsOrdered := by
  obtain ⟨_, caught, -, caughtUp, ticked⟩ := onTick_ok ticked
  exact onTickPerSlot_ordered (catchUp_ordered ordered caughtUp) ticked

/-- An attestation keeps the checkpoints. -/
theorem onAttestation_ordered {checks : SignatureChecks} {attestation : Attestation preset fork}
    {source : AttestationSource fork} (ordered : store.EpochsOrdered)
    (attested : store.onAttestation config checks attestation source = .ok after) :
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
    {gloas : .glamsterdam ≤ fork} {message : PayloadAttestationMessage fork} {isFromBlock : Bool}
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

/-- A block keeps the state of each block within the invariant.

The parent's state, of any fork, must keep the invariant. -/
theorem onBlock_statesHold {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork}
    (holds : store.StatesHold fork)
    (parentHolds : ∀ {pre : ForkedBeaconState preset},
      store.blockStates[signed.message.parentRoot]? = some pre → Invariant pre.state)
    (added : store.onBlock config checks sources signed = .ok after) :
    after.StatesHold fork := by
  obtain same | ⟨blockRoot, -, -, -, pre, state, found, transition, states⟩ :=
    onBlock_same_or_insert added
  · subst same
    exact holds
  intro root kept keptFound
  rw [states, Std.TreeMap.getElem?_insert] at keptFound
  split at keptFound
  · cases keptFound
    -- Each valid block keeps the invariant in the state after it, across the upgrades on the way.
    exact (stateTransitionAcross_invariant (parentHolds found) transition).1
  · exact holds keptFound

/-- Keeping held states and advancing realized finality preserves their finality bound. -/
private theorem held_finalized_of_frame
    (holds : ∀ {root : Root} {state : BeaconState preset fork},
      store.blockStates[root]? = some ⟨fork, state⟩ →
      state.finalizedCheckpoint.epoch ≤ store.finalizedCheckpoint.epoch)
    (states : after.blockStates = store.blockStates)
    (later : CheckpointAdvances store.finalizedCheckpoint after.finalizedCheckpoint) :
    ∀ {root : Root} {state : BeaconState preset fork},
      after.blockStates[root]? = some ⟨fork, state⟩ →
        state.finalizedCheckpoint.epoch ≤ after.finalizedCheckpoint.epoch :=
  fun found => UInt64.le_trans (holds (states ▸ found)) later.epoch_le

/-- A block keeps checkpoint order and any bound on the finality of its held states.

This holds when the parent's state, of any fork, keeps the invariant. -/
theorem onBlock_ordered_finalized {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork}
    (ordered : store.EpochsOrdered) (holds : store.StatesHold fork)
    (parentHolds : ∀ {pre : ForkedBeaconState preset},
      store.blockStates[signed.message.parentRoot]? = some pre → Invariant pre.state)
    (added : store.onBlock config checks sources signed = .ok after) :
    after.EpochsOrdered ∧
      ((∀ {root : Root} {state : BeaconState preset fork},
        store.blockStates[root]? = some ⟨fork, state⟩ →
          state.finalizedCheckpoint.epoch ≤ store.finalizedCheckpoint.epoch) →
      ∀ {root : Root} {state : BeaconState preset fork},
        after.blockStates[root]? = some ⟨fork, state⟩ →
          state.finalizedCheckpoint.epoch ≤ after.finalizedCheckpoint.epoch) := by
  cases root : SszType.hashTreeRoot signed.message with
  | error e =>
    simp [onBlock, root, bind, Except.bind, Except.mapError] at added
  | ok blockRoot =>
    by_cases known : store.blocks.contains blockRoot
    · rw [onBlock_known root known] at added
      cases added
      exact ⟨ordered, id⟩
    simp only [onBlock, root, known, bind, Except.bind, Except.mapError, ↓reduceIte,
      Bool.false_eq_true] at added
    have forward := (addBlock_ok added).1.2
    unfold addBlock at added
    simp only [bind_ok_iff] at added
    obtain ⟨state, valid, -, -, head, -, voted, vote, recorded, record, boosted,
        boost, added⟩ := added
    obtain ⟨_, _, rfl⟩ := recordBlockPtcVotes_onlyPtcVotes vote
    obtain ⟨pre, found, -, -, transition⟩ := validateOnBlock_ok valid
    -- The block keeps the invariant from its parent's state, across the upgrades on the way.
    have invariant := (stateTransitionAcross_invariant (parentHolds found) transition).1
    have recordedOrdered : recorded.EpochsOrdered :=
      ordered.of_checkpoints (recordBlockTimeliness_frame record).2.2.2.2.1
    have boostedOrdered : boosted.EpochsOrdered :=
      recordedOrdered.of_checkpoints (updateProposerBoostRoot_frame boost).2.2.2.2.1
    have statesHold : (boosted.updateCheckpoints state.currentJustifiedCheckpoint
        state.finalizedCheckpoint).StatesHold fork := by
      refine StatesHold.of_eq (store := { store with
        blocks := store.blocks.insert blockRoot ⟨fork, signed.message⟩
        blockStates := store.blockStates.insert blockRoot ⟨fork, state⟩ }) ?_ ?_
      · intro root kept keptFound
        simp only [Std.TreeMap.getElem?_insert] at keptFound
        split at keptFound
        · cases keptFound
          exact invariant
        · exact holds keptFound
      · rw [updateCheckpoints_blockStates, (updateProposerBoostRoot_frame boost).2.2.1,
          (recordBlockTimeliness_frame record).2.2.1]
    -- A block writes the checkpoints of its state, which keeps the invariant.
    --
    -- It also writes those that it reaches at the end of its epoch.
    refine ⟨computePulledUpTip_ordered
      (updateCheckpoints_ordered boostedOrdered (finalized_le_currentJustified invariant.ordered))
      statesHold added, ?_⟩
    intro bounded r kept keptFound
    obtain ⟨later, _, states, _⟩ := computePulledUpTip_frame added
    rw [states, updateCheckpoints_blockStates,
      (updateProposerBoostRoot_frame boost).2.2.1,
      (recordBlockTimeliness_frame record).2.2.1, Std.TreeMap.getElem?_insert] at keptFound
    split at keptFound
    · cases keptFound
      apply UInt64.le_trans (b :=
        (boosted.updateCheckpoints state.currentJustifiedCheckpoint
          state.finalizedCheckpoint).finalizedCheckpoint.epoch) ?_ later.2.epoch_le
      simp only [updateCheckpoints_eq, UInt64.le_iff_toNat_le, Checkpoint.toNat_epoch_ite]
      omega
    · exact UInt64.le_trans (bounded keptFound) forward.epoch_le

/-- A block keeps the checkpoints ordered, when each state of the store keeps the invariant.

This holds when the parent's state, of any fork, keeps the invariant. -/
theorem onBlock_ordered {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork}
    (ordered : store.EpochsOrdered) (holds : store.StatesHold fork)
    (parentHolds : ∀ {pre : ForkedBeaconState preset},
      store.blockStates[signed.message.parentRoot]? = some pre → Invariant pre.state)
    (added : store.onBlock config checks sources signed = .ok after) : after.EpochsOrdered :=
  (onBlock_ordered_finalized ordered holds parentHolds added).1

/-- Replacing the checkpoints keeps the states of the checkpoints and the latest votes. -/
private theorem updateCheckpoints_checkpointStates_latestMessages
    (justified finalized : Checkpoint) :
    (store.updateCheckpoints justified finalized).checkpointStates = store.checkpointStates ∧
      (store.updateCheckpoints justified finalized).latestMessages = store.latestMessages := by
  rw [updateCheckpoints_eq]
  exact ⟨rfl, rfl⟩

/-- The tip pulled up to the end of its epoch keeps the checkpoint states and the latest votes. -/
private theorem computePulledUpTip_checkpointStates_latestMessages {root : Root}
    (pulled : store.computePulledUpTip config fork root = .ok after) :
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
private theorem catchUp_checkpointStates_latestMessages {tickSlot : Slot}
    {start : Store preset} (caught : catchUp config start tickSlot = .ok after) :
    after.checkpointStates = start.checkpointStates ∧
      after.latestMessages = start.latestMessages :=
  catchUp_preserves (P := fun s => s.checkpointStates = start.checkpointStates ∧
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
  have rest := catchUp_checkpointStates_latestMessages caughtUp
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
  cases root : SszType.hashTreeRoot signed.message with
  | error e =>
    simp [onBlock, root, bind, Except.bind, Except.mapError] at added
  | ok blockRoot =>
    by_cases known : store.blocks.contains blockRoot
    · rw [onBlock_known root known] at added
      cases added
      exact ⟨rfl, rfl⟩
    simp only [onBlock, root, known, bind, Except.bind, Except.mapError, ↓reduceIte,
      Bool.false_eq_true] at added
    unfold addBlock at added
    simp only [bind_ok_iff] at added
    obtain ⟨state, valid, -, -, head, -, voted, vote, recorded, record, boosted,
        boost, added⟩ := added
    obtain ⟨_, _, rfl⟩ := recordBlockPtcVotes_onlyPtcVotes vote
    have recordedKept : recorded.checkpointStates = store.checkpointStates ∧
        recorded.latestMessages = store.latestMessages := by
      unfold recordBlockTimeliness at record
      simp only [bind_ok_iff, pure, Except.pure] at record
      obtain ⟨_, _, _, _, _, _, _, _, record⟩ := record
      split at record
      · simp only [bind_ok_iff, Except.ok.injEq] at record
        obtain ⟨_, _, rfl⟩ := record
        exact ⟨rfl, rfl⟩
      · cases record
        exact ⟨rfl, rfl⟩
    have boostedKept : boosted.checkpointStates = recorded.checkpointStates ∧
        boosted.latestMessages = recorded.latestMessages := by
      unfold updateProposerBoostRoot at boost
      split at boost
      rotate_left
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at boost
      simp only [bind_ok_iff, pure_bind] at boost
      obtain ⟨_, _, _, _, _, _, boost⟩ := boost
      split at boost <;> simp only [pure, Except.pure, Except.ok.injEq] at boost <;>
        subst boost <;> exact ⟨rfl, rfl⟩
    have pulled := computePulledUpTip_checkpointStates_latestMessages added
    have updated := updateCheckpoints_checkpointStates_latestMessages
      (store := boosted) state.currentJustifiedCheckpoint state.finalizedCheckpoint
    exact ⟨by rw [pulled.1, updated.1, boostedKept.1, recordedKept.1],
      by rw [pulled.2, updated.2, boostedKept.2, recordedKept.2]⟩

/-- The state of a checkpoint, computed from a state within the invariant, keeps the invariant. -/
private theorem computeCheckpointState_invariant {checks : SignatureChecks} {target : Checkpoint}
    {state : BeaconState preset fork} (holds : store.StatesHold fork)
    -- Every state after a block of the store is of the fork of the rule.
    (oneFork : ∀ {root : Root} {forked : ForkedBeaconState preset},
      store.blockStates[root]? = some forked → forked.fork = fork)
    (computed : store.computeCheckpointState config fork checks target = .ok state) :
    Invariant state := by
  unfold computeCheckpointState Store.blockStateAtEpoch at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨⟨blockFork, held⟩, found, start, -, base, read, computed⟩ := computed
  have found := forkedBlockState_ok_iff.mp found
  obtain rfl : blockFork = fork := oneFork found
  rw [forkedStateAt_self] at read
  cases read
  have invariant : Invariant held := holds found
  split at computed
  · exact (processSlots_invariant invariant (Base.mapError_ok_iff.mp computed)).1
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact invariant

/-- An attestation keeps the state of each checkpoint within the invariant. -/
private theorem onAttestation_checkpointStatesHold {checks : SignatureChecks}
    {attestation : Attestation preset fork} {source : AttestationSource fork}
    (holds : store.StatesHold fork) (kept : store.CheckpointStatesHold fork)
    -- Every state after a block of the store is of the fork of the rule.
    (oneFork : ∀ {root : Root} {forked : ForkedBeaconState preset},
      store.blockStates[root]? = some forked → forked.fork = fork)
    (attested : store.onAttestation config checks attestation source = .ok after) :
    after.CheckpointStatesHold fork := by
  obtain ⟨stored, -, -, -, -, storing, -, -, -, -, -, rfl⟩ := onAttestation_steps attested
  have storedHolds : stored.CheckpointStatesHold fork := by
    unfold storeTargetCheckpointState at storing
    split at storing
    · simp only [pure, Except.pure, Except.ok.injEq] at storing
      subst storing
      exact kept
    · simp only [bind_ok_iff] at storing
      obtain ⟨state, computed, storing⟩ := storing
      simp only [pure, Except.pure, Except.ok.injEq] at storing
      subst storing
      intro checkpoint found keptFound
      simp only [Std.TreeMap.getElem?_insert] at keptFound
      split at keptFound
      · cases keptFound
        exact computeCheckpointState_invariant holds oneFork computed
      · exact kept keptFound
  intro checkpoint state found
  exact storedHolds found

/-- The state of a checkpoint, computed by the store, comes from the state of its block. -/
private theorem computeCheckpointState_fromBlock {allowed : SignatureChecks → Prop}
    {checks : SignatureChecks} {target : Checkpoint} {state : BeaconState preset fork}
    (ok : allowed checks)
    -- Every state after a block of the store is of the fork of the rule.
    (oneFork : ∀ {root : Root} {forked : ForkedBeaconState preset},
      store.blockStates[root]? = some forked → forked.fork = fork)
    (computed : store.computeCheckpointState config fork checks target = .ok state) :
    ∃ base start, store.blockStates[target.root]? = some ⟨fork, base⟩ ∧
      computeStartSlotAtEpoch preset target.epoch = .ok start ∧
      ((start ≤ base.slot ∧ state = base) ∨
        (base.slot < start ∧
          ∃ checks, allowed checks ∧ processSlots config checks base start = .ok state)) := by
  unfold computeCheckpointState Store.blockStateAtEpoch at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨⟨blockFork, base⟩, found, start, startOk, read, readOk, computed⟩ := computed
  have found := forkedBlockState_ok_iff.mp found
  obtain rfl : blockFork = fork := oneFork found
  rw [forkedStateAt_self] at readOk
  cases readOk
  refine ⟨base, start, found, Base.mapError_ok_iff.mp startOk, ?_⟩
  split at computed
  · exact .inr ⟨‹_›, checks, ok, Base.mapError_ok_iff.mp computed⟩
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact .inl ⟨UInt64.not_lt.mp ‹_›, computed.symm⟩

/-- A store with the same states of blocks and of checkpoints keeps their link. -/
private theorem CheckpointStatesFromBlocks.of_maps {allowed : SignatureChecks → Prop}
    (holds : store.CheckpointStatesFromBlocks config allowed fork)
    (states : after.blockStates = store.blockStates)
    (kept : after.checkpointStates = store.checkpointStates) :
    after.CheckpointStatesFromBlocks config allowed fork := by
  intro checkpoint state found
  rw [kept] at found
  rw [states]
  exact holds found

/-- Replacing the checkpoints keeps the unrealized justified checkpoint. -/
theorem updateCheckpoints_unrealizedJustifiedCheckpoint (justified finalized : Checkpoint) :
    (store.updateCheckpoints justified finalized).unrealizedJustifiedCheckpoint =
      store.unrealizedJustifiedCheckpoint := by
  rw [updateCheckpoints_eq]

/-- The justified checkpoint after the update: the new one for a greater epoch, else the old one. -/
theorem updateCheckpoints_justifiedCheckpoint_eq (s : Store preset) (j f : Checkpoint) :
    (s.updateCheckpoints j f).justifiedCheckpoint =
      if s.justifiedCheckpoint.epoch < j.epoch then j else s.justifiedCheckpoint := by
  rw [updateCheckpoints_eq]

/-- The finalized checkpoint after the update: the new one for a greater epoch, else the old one. -/
theorem updateCheckpoints_finalizedCheckpoint_eq (s : Store preset) (j f : Checkpoint) :
    (s.updateCheckpoints j f).finalizedCheckpoint =
      if s.finalizedCheckpoint.epoch < f.epoch then f else s.finalizedCheckpoint := by
  rw [updateCheckpoints_eq]

/-- Replacing the checkpoints keeps the justified checkpoint, or adopts the given one. -/
theorem updateCheckpoints_justifiedCheckpoint (s : Store preset) (j f : Checkpoint) :
    (s.updateCheckpoints j f).justifiedCheckpoint = s.justifiedCheckpoint ∨
      (s.updateCheckpoints j f).justifiedCheckpoint = j := by
  rw [updateCheckpoints_justifiedCheckpoint_eq]
  split
  · exact .inr rfl
  · exact .inl rfl

/-- Replacing the checkpoints keeps the finalized checkpoint, or adopts the given one. -/
theorem updateCheckpoints_finalizedCheckpoint (s : Store preset) (j f : Checkpoint) :
    (s.updateCheckpoints j f).finalizedCheckpoint = s.finalizedCheckpoint ∨
      (s.updateCheckpoints j f).finalizedCheckpoint = f := by
  rw [updateCheckpoints_finalizedCheckpoint_eq]
  split
  · exact .inr rfl
  · exact .inl rfl

/-- A tick within a slot keeps the unrealized justified checkpoint.

It keeps the justified checkpoint, or adopts the unrealized one. -/
private theorem onTickPerSlot_unrealized {a b : Store preset} {time : UInt64}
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
theorem onTick_unrealizedJustifiedCheckpoint {s t : Store preset} {time : UInt64}
    (ticked : s.onTick config time = .ok t) :
    t.unrealizedJustifiedCheckpoint = s.unrealizedJustifiedCheckpoint ∧
      (t.justifiedCheckpoint = s.justifiedCheckpoint ∨
        t.justifiedCheckpoint = s.unrealizedJustifiedCheckpoint) := by
  have chain {a b c : Store preset}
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
  have caught := Store.catchUp_preserves (P := fun c =>
      c.unrealizedJustifiedCheckpoint = s.unrealizedJustifiedCheckpoint ∧
        (c.justifiedCheckpoint = s.justifiedCheckpoint ∨
          c.justifiedCheckpoint = s.unrealizedJustifiedCheckpoint))
    (fun held step => chain held (onTickPerSlot_unrealized step)) ⟨rfl, .inl rfl⟩ caughtUp
  exact chain caught (onTickPerSlot_unrealized ticked)

/-! ### What a forward tick does to the two justified checkpoints -/

/-- A forward tick passes a fact of a store at its slot to the store after it.

Each tick within a slot must pass it on, from a slot to a slot at most one later. -/
theorem onTick_slot_induction (P : Store preset → Slot → Prop)
    (step : ∀ {s t : Store preset} {time : UInt64} {old new : Slot},
      s.getCurrentSlot config = .ok old → t.getCurrentSlot config = .ok new → old ≤ new →
      new.toNat ≤ old.toNat + 1 → P s old → s.onTickPerSlot config time = .ok t → P t new)
    {s t : Store preset} {time : UInt64} {old : Slot}
    (oldOk : s.getCurrentSlot config = .ok old) (forward : s.timeMs ≤ time) (holds : P s old)
    (tick : s.onTick config time = .ok t) :
    ∃ current, t.getCurrentSlot config = .ok current ∧ old ≤ current ∧ P t current := by
  -- The catch-up loop ticks once for each slot up to the target.
  have catchUp : ∀ {s t : Store preset} {old target : Slot},
      s.getCurrentSlot config = .ok old → old ≤ target → P s old →
      Store.catchUp config s target = .ok t →
      t.getCurrentSlot config = .ok target ∧ P t target := by
    intro s t old target oldOk le holds caught
    induction s using Store.catchUp.induct config target generalizing old with
    | case1 s ih =>
      rw [Store.catchUp.eq_1, bind_ok_iff] at caught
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
  obtain ⟨caughtSlot, caughtHolds⟩ := catchUp oldOk low holds caughtOk
  exact ⟨target, targetFinal, low,
    step caughtSlot targetFinal (UInt64.le_refl _) (by omega) caughtHolds tick⟩

/-- A tick within a slot keeps the unrealized justified checkpoint.

It keeps the justified one, or adopts the unrealized one at a new epoch.

A step of one slot that crosses an epoch adopts it. -/
private theorem onTickPerSlot_realizes {s t : Store preset} {time : UInt64} {old new : Slot}
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (oldOk : s.getCurrentSlot config = .ok old) (newOk : t.getCurrentSlot config = .ok new)
    (tick : s.onTickPerSlot config time = .ok t) :
    t.unrealizedJustifiedCheckpoint = s.unrealizedJustifiedCheckpoint ∧
      (t.justifiedCheckpoint = s.justifiedCheckpoint ∨
        t.justifiedCheckpoint = s.unrealizedJustifiedCheckpoint ∧
          computeEpochAtSlot preset old < computeEpochAtSlot preset new) ∧
      (new.toNat ≤ old.toNat + 1 →
        computeEpochAtSlot preset old < computeEpochAtSlot preset new →
        s.unrealizedJustifiedCheckpoint.epoch ≤ t.justifiedCheckpoint.epoch) := by
  have clock : ({s with timeMs := time} : Store preset).getCurrentSlot config = .ok new := by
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
        (updateCheckpoints_justifiedCheckpoint _ _ _).imp id fun eq => ⟨eq, cross⟩,
        fun _ _ => justified_le_updateCheckpoints _ _⟩
  · rename_i kept
    split at tick <;>
    · cases Except.ok.inj tick
      refine ⟨rfl, .inl rfl, fun step cross => ?_⟩
      obtain ⟨lt, zero⟩ := boundary step cross
      rw [zero] at offsetOk
      have eq : offset = 0 := by simpa [Except.mapError] using offsetOk.symm
      exact (kept ⟨lt, eq⟩).elim

/-- A forward tick keeps the unrealized justified checkpoint.

It keeps the justified one, or adopts the unrealized one at a crossed epoch.

It adopts it whenever it crosses an epoch. -/
theorem onTick_justifiedCheckpoint_of_unrealized {s t : Store preset} {time : UInt64}
    {old : Slot}
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (oldOk : s.getCurrentSlot config = .ok old) (forward : s.timeMs ≤ time)
    (tick : s.onTick config time = .ok t) :
    ∃ current, t.getCurrentSlot config = .ok current ∧ old ≤ current ∧
      t.unrealizedJustifiedCheckpoint = s.unrealizedJustifiedCheckpoint ∧
      (t.justifiedCheckpoint = s.justifiedCheckpoint ∨
        t.justifiedCheckpoint = s.unrealizedJustifiedCheckpoint ∧
          computeEpochAtSlot preset old < computeEpochAtSlot preset current) ∧
      (computeEpochAtSlot preset old < computeEpochAtSlot preset current →
        s.unrealizedJustifiedCheckpoint.epoch ≤ t.justifiedCheckpoint.epoch) := by
  obtain ⟨current, currentOk, le, pending, justified, realized, -⟩ := onTick_slot_induction
    (fun u slot => u.unrealizedJustifiedCheckpoint = s.unrealizedJustifiedCheckpoint ∧
      (u.justifiedCheckpoint = s.justifiedCheckpoint ∨
        u.justifiedCheckpoint = s.unrealizedJustifiedCheckpoint ∧
          computeEpochAtSlot preset old < computeEpochAtSlot preset slot) ∧
      (computeEpochAtSlot preset old < computeEpochAtSlot preset slot →
        s.unrealizedJustifiedCheckpoint.epoch ≤ u.justifiedCheckpoint.epoch) ∧
      computeEpochAtSlot preset old ≤ computeEpochAtSlot preset slot)
    (fun {u v _ before after} beforeOk afterOk le next ⟨pending, justified, realized, oldLe⟩
        tick => by
      obtain ⟨same, step, stepRealized⟩ := onTickPerSlot_realizes positive beforeOk afterOk tick
      have afterLe : computeEpochAtSlot preset before ≤ computeEpochAtSlot preset after :=
        UInt64.le_iff_toNat_le.mpr (epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp le))
      refine ⟨same.trans pending, ?_, fun cross => ?_, UInt64.le_trans oldLe afterLe⟩
      · rcases step with eq | ⟨eq, cross⟩
        · rcases justified with eq' | ⟨eq', cross'⟩
          · exact .inl (eq.trans eq')
          · exact .inr ⟨eq.trans eq', UInt64.lt_of_lt_of_le cross' afterLe⟩
        · exact .inr ⟨eq.trans pending, UInt64.lt_of_le_of_lt oldLe cross⟩
      · by_cases first : computeEpochAtSlot preset old < computeEpochAtSlot preset before
        · exact UInt64.le_trans (realized first) (Store.onTickPerSlot_frame tick).2.2.1.1.epoch_le
        · rw [← pending]
          exact stepRealized next (UInt64.lt_of_le_of_lt (UInt64.not_lt.mp first) cross))
    oldOk forward
    ⟨rfl, .inl rfl, fun cross => (UInt64.lt_irrefl _ cross).elim, UInt64.le_refl _⟩ tick
  exact ⟨current, currentOk, le, pending, justified, realized⟩

/-! ### The pull-up of a held block reaches the justified checkpoint after its epoch -/

/-- The pull-up of each held block is at most the unrealized justified checkpoint.

It is at most the justified checkpoint once the epoch is past that of the block. -/
private def Adoption (config : Config) (store : Store preset) (fork : Fork) (epoch : Epoch) :
    Prop :=
  ∀ (root : Root) (block : ForkedBeaconBlock preset) (state pulled : BeaconState preset fork),
    store.blocks[root]? = some block → store.blockStates[root]? = some ⟨fork, state⟩ →
    processJustificationAndFinalization config state = .ok pulled →
    pulled.currentJustifiedCheckpoint.epoch ≤ store.unrealizedJustifiedCheckpoint.epoch ∧
      (computeEpochAtSlot preset block.slot < epoch →
        pulled.currentJustifiedCheckpoint.epoch ≤ store.justifiedCheckpoint.epoch)

/-- Replacing the unrealized checkpoints lowers no unrealized justified epoch. -/
private theorem unrealized_bounds (s : Store preset) (j f : Checkpoint) :
    s.unrealizedJustifiedCheckpoint.epoch ≤
        (s.updateUnrealizedCheckpoints j f).unrealizedJustifiedCheckpoint.epoch ∧
      j.epoch ≤ (s.updateUnrealizedCheckpoints j f).unrealizedJustifiedCheckpoint.epoch := by
  simp only [Store.updateUnrealizedCheckpoints_eq, UInt64.le_iff_toNat_le,
    Checkpoint.toNat_epoch_ite]
  omega

/-- A block that the store adds runs the pull-up of its state, on a store with its checkpoints.

On that store, the pull-up records the block's pulled-up checkpoint. -/
theorem onBlock_pulledUp {before after : Store preset} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork}
    (added : before.onBlock config checks sources signed = .ok after) :
    -- A known block leaves the store as it was.
    after = before ∨ ∃ (blockRoot : Root) (state pulled : BeaconState preset fork)
        (base : Store preset) (epoch : Epoch),
      SszType.hashTreeRoot signed.message = .ok blockRoot ∧ ¬ before.blocks.contains blockRoot ∧
      -- A new block enters the store at its root, with the state after it.
      after.blocks = before.blocks.insert blockRoot ⟨fork, signed.message⟩ ∧
      after.blockStates = before.blockStates.insert blockRoot ⟨fork, state⟩ ∧
      -- The store pulls up the state of the block, by justification and finalization.
      processJustificationAndFinalization config state = .ok pulled ∧
      before.getCurrentStoreEpoch config = .ok epoch ∧
      -- The store before the pull-up has the old justified checkpoint or the state's current one.
      (base.justifiedCheckpoint = before.justifiedCheckpoint ∨
        base.justifiedCheckpoint = state.currentJustifiedCheckpoint) ∧
      -- Its finalized checkpoint is that of the store before the block or that of the state.
      (base.finalizedCheckpoint = before.finalizedCheckpoint ∨
        base.finalizedCheckpoint = state.finalizedCheckpoint) ∧
      -- Its unrealized justified checkpoint is that of the store before the block.
      base.unrealizedJustifiedCheckpoint = before.unrealizedJustifiedCheckpoint ∧
      -- The pull-up then updates the unrealized checkpoints.
      --
      -- It also updates the realized ones for a block of an earlier epoch.
      ((computeEpochAtSlot preset signed.message.slot < epoch ∧
          after = (base.updateUnrealizedCheckpoints pulled.currentJustifiedCheckpoint
            pulled.finalizedCheckpoint).updateCheckpoints pulled.currentJustifiedCheckpoint
              pulled.finalizedCheckpoint) ∨
        (¬ computeEpochAtSlot preset signed.message.slot < epoch ∧
          after = base.updateUnrealizedCheckpoints pulled.currentJustifiedCheckpoint
            pulled.finalizedCheckpoint)) := by
  have original := added
  unfold Store.onBlock at added
  simp only [bind_ok_iff] at added
  obtain ⟨blockRoot, hashed, added⟩ := added
  split at added
  · cases added
    exact .inl rfl
  rename_i fresh
  have hashed := mapError_ok_iff.mp hashed
  obtain ⟨blockFields, -, state', -, -, stateFields⟩ := Store.onBlock_insert hashed fresh original
  unfold Store.addBlock at added
  simp only [bind_ok_iff] at added
  obtain ⟨state, transitioned, -, -, head, _, voted, vote, recorded, record, boosted,
      boost, added⟩ :=
    added
  obtain ⟨_, _, rfl⟩ := Store.recordBlockPtcVotes_onlyPtcVotes vote
  obtain ⟨-, recordBlocks, recordStates, recordClock, recordSame, -⟩ :=
    Store.recordBlockTimeliness_frame record
  obtain ⟨-, boostBlocks, boostStates, boostClock, boostSame, -⟩ :=
    Store.updateProposerBoostRoot_frame boost
  have stateAt := stateFields
  rw [(Store.computePulledUpTip_frame added).2.2.1, Store.updateCheckpoints_blockStates,
    boostStates, recordStates] at stateAt
  have same : state' = state := by
    have := congrArg (·[blockRoot]?) stateAt
    simpa using this.symm
  subst state'
  unfold Store.computePulledUpTip at added
  simp only [bind_ok_iff] at added
  obtain ⟨s, found, pulled, processed, block, blockOk, now, nowOk, added⟩ := added
  have found := Store.blockState_ok_iff.mp found
  rw [Store.updateCheckpoints_blockStates, boostStates, recordStates] at found
  simp only [Std.TreeMap.getElem?_insert_self, Option.some.injEq, ForkedBeaconState.mk.injEq,
    heq_eq_eq, true_and] at found
  subst s
  have blockFound := Store.block_ok_iff.mp blockOk
  rw [Store.updateUnrealizedCheckpoints_blocks, Store.updateCheckpoints_blocks, boostBlocks,
    recordBlocks] at blockFound
  simp only [Std.TreeMap.getElem?_insert_self, Option.some.injEq] at blockFound
  subst block
  have boostedClock := recordClock.trans boostClock
  have clock : before.getCurrentStoreEpoch config = .ok now := by
    simp only [Store.getCurrentStoreEpoch, Store.getCurrentSlot,
      Store.updateUnrealizedCheckpoints_timeMs, Store.updateUnrealizedCheckpoints_genesisTimeMs,
      Store.updateCheckpoints_timeMs, Store.updateCheckpoints_genesisTimeMs, boostedClock.1,
      boostedClock.2] at nowOk
    simpa [Store.getCurrentStoreEpoch, Store.getCurrentSlot] using nowOk
  have justified := boosted.updateCheckpoints_justifiedCheckpoint state.currentJustifiedCheckpoint
    state.finalizedCheckpoint
  rw [boostSame.justified, recordSame.justified] at justified
  have finalized : (boosted.updateCheckpoints state.currentJustifiedCheckpoint
      state.finalizedCheckpoint).finalizedCheckpoint = before.finalizedCheckpoint ∨
      (boosted.updateCheckpoints state.currentJustifiedCheckpoint
        state.finalizedCheckpoint).finalizedCheckpoint = state.finalizedCheckpoint := by
    have same : boosted.finalizedCheckpoint = before.finalizedCheckpoint := by
      rw [boostSame.finalized, recordSame.finalized]
    exact (boosted.updateCheckpoints_finalizedCheckpoint _ _).imp_left (·.trans same)
  refine .inr ⟨blockRoot, state, pulled,
    { boosted.updateCheckpoints state.currentJustifiedCheckpoint state.finalizedCheckpoint with
      unrealizedJustifications := (boosted.updateCheckpoints state.currentJustifiedCheckpoint
        state.finalizedCheckpoint).unrealizedJustifications.insert blockRoot
          pulled.currentJustifiedCheckpoint }, now, hashed, fresh, blockFields, stateFields,
    mapError_ok_iff.mp processed, clock, justified, finalized, ?_, ?_⟩
  · show (boosted.updateCheckpoints _ _).unrealizedJustifiedCheckpoint = _
    rw [updateCheckpoints_unrealizedJustifiedCheckpoint, boostSame.unrealizedJustified,
      recordSame.unrealizedJustified]
  · split at added
    · exact .inl ⟨‹_›, (Except.ok.inj added).symm⟩
    · exact .inr ⟨‹_›, (Except.ok.inj added).symm⟩

/-- Importing a block lowers no unrealized justified epoch.

A block that the store adds has a held state, whose pull-up is at most the new unrealized one.

The justified checkpoint of the store stays, or becomes that of the state or of its pull-up. -/
theorem onBlock_unrealized_epoch_le {before after : Store preset}
    {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    (added : before.onBlock config checks sources signed = .ok after) :
    before.unrealizedJustifiedCheckpoint.epoch ≤ after.unrealizedJustifiedCheckpoint.epoch ∧
      (after.justifiedCheckpoint = before.justifiedCheckpoint ∨
        ∃ (root : Root) (state pulled : BeaconState preset fork),
          after.blockStates[root]? = some ⟨fork, state⟩ ∧
          processJustificationAndFinalization config state = .ok pulled ∧
          pulled.currentJustifiedCheckpoint.epoch ≤ after.unrealizedJustifiedCheckpoint.epoch ∧
          (after.justifiedCheckpoint = state.currentJustifiedCheckpoint ∨
            after.justifiedCheckpoint = pulled.currentJustifiedCheckpoint)) := by
  rcases onBlock_pulledUp added with rfl | ⟨blockRoot, state, pulled, base, epoch, -, -, -,
      states, run, -, mid, -, baseU, moved⟩
  · exact ⟨UInt64.le_refl _, .inl rfl⟩
  have bounds := unrealized_bounds base pulled.currentJustifiedCheckpoint
    pulled.finalizedCheckpoint
  rw [baseU] at bounds
  have stateHeld : after.blockStates[blockRoot]? = some ⟨fork, state⟩ := by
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

/-- Importing a block adopts its pull-up without losing those of the other blocks. -/
private theorem adoption_block {before after : Store preset} {epoch : Epoch}
    {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    (clock : before.getCurrentStoreEpoch config = .ok epoch)
    (old : Adoption config before fork epoch)
    (added : before.onBlock config checks sources signed = .ok after) :
    Adoption config after fork epoch := by
  have monotone := Store.onBlock_checkpointsAdvance added
  have raised := (onBlock_unrealized_epoch_le added).1
  rcases onBlock_pulledUp added with rfl | ⟨blockRoot, state, pulled, base, now, -, -,
      blockFields, fields, run, nowOk, -, -, -, moved⟩
  · exact old
  cases Except.ok.inj (nowOk.symm.trans clock)
  have pending := unrealized_bounds base pulled.currentJustifiedCheckpoint
    pulled.finalizedCheckpoint
  have finish (pendingNew : pulled.currentJustifiedCheckpoint.epoch ≤
        after.unrealizedJustifiedCheckpoint.epoch)
      (realized : computeEpochAtSlot preset signed.message.slot < epoch →
        pulled.currentJustifiedCheckpoint.epoch ≤ after.justifiedCheckpoint.epoch) :
      Adoption config after fork epoch := by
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
      exact ⟨UInt64.le_trans a raised,
        fun earlier => UInt64.le_trans (b earlier) monotone.1.epoch_le⟩
  rcases moved with ⟨-, rfl⟩ | ⟨notEarlier, rfl⟩
  · apply finish
    · rw [updateCheckpoints_unrealizedJustifiedCheckpoint]
      exact pending.2
    · intro _
      exact justified_le_updateCheckpoints _ _
  · apply finish pending.2
    intro earlier
    exact (notEarlier earlier).elim

end Store

variable {config : Config} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {store : Store preset}

/-- A reachable store keeps checkpoint order, state invariants and held-state finality bounds.

The anchor state must keep the invariant. -/
theorem Store.ReachableAt.ordered_finalized (anchor : Invariant anchorState)
    (reachable : Store.ReachableAt config anchorState anchorBlock store) :
    (store.EpochsOrdered ∧ store.StatesHold fork) ∧
      ∀ {root : Root} {state : BeaconState preset fork},
        store.blockStates[root]? = some ⟨fork, state⟩ →
          state.finalizedCheckpoint.epoch ≤ store.finalizedCheckpoint.epoch := by
  induction reachable with
  | anchor made =>
    obtain ⟨anchorRoot, -, -, -, justified, finalized, unrealizedJustified,
      unrealizedFinalized⟩ := getForkchoiceStore_anchor made
    obtain ⟨root, -, -, states⟩ := getForkchoiceStore_maps made
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · unfold Store.EpochsOrdered
      rw [justified, finalized, unrealizedJustified, unrealizedFinalized]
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
        rw [finalized]
        exact UInt64.le_trans (Store.finalized_le_currentJustified anchor.ordered)
          (UInt64.le_trans anchor.settled (getPreviousEpoch_le _))
      · simp at found
  | tick _ ticked ih =>
    exact ⟨⟨Store.onTick_ordered ih.1.1 ticked,
      Store.StatesHold.of_eq ih.1.2 (Store.onTick_frame ticked).2.2.2⟩,
      Store.held_finalized_of_frame ih.2
        (Store.onTick_frame ticked).2.2.2 (Store.onTick_frame ticked).2.1.2⟩
  | block reach added ih =>
    -- Every state of the store is at the anchor's fork, so the parent's keeps the invariant.
    have result := Store.onBlock_ordered_finalized ih.1.1 ih.1.2 (fun found => by
      obtain ⟨_, rfl⟩ := reach.blockState_of_fork found
      exact ih.1.2 found) added
    exact ⟨⟨result.1, Store.onBlock_statesHold ih.1.2 (fun found => by
      obtain ⟨_, rfl⟩ := reach.blockState_of_fork found
      exact ih.1.2 found) added⟩,
      result.2 ih.2⟩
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
theorem Store.ReachableAt.ordered (anchor : Invariant anchorState)
    (reachable : Store.ReachableAt config anchorState anchorBlock store) :
    store.EpochsOrdered ∧ store.StatesHold fork :=
  (reachable.ordered_finalized anchor).1

/-- A reachable store keeps the state of each checkpoint in the invariant.

The anchor state must keep the invariant. -/
theorem Store.ReachableAt.checkpointStatesHold (anchor : Invariant anchorState)
    (reachable : Store.ReachableAt config anchorState anchorBlock store) :
    store.CheckpointStatesHold fork := by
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
    exact Store.onAttestation_checkpointStatesHold (previous.ordered anchor).2 ih
      previous.fork_of_blockState attested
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
theorem Store.ReachableAt.finalized_le_justified (anchor : Invariant anchorState)
    (reachable : Store.ReachableAt config anchorState anchorBlock store) :
    store.finalizedCheckpoint.epoch ≤ store.justifiedCheckpoint.epoch :=
  (reachable.ordered anchor).1.1

/-- The current justified epoch of each held state is at most the justified epoch of the store.

A block passes the current justified checkpoint of its state to the store.

The justified epoch of the store never decreases.

The anchor state must keep the invariant of the state transition. -/
theorem Store.ReachableAt.justified_le_of_blockState (anchor : Invariant anchorState)
    (reachable : Store.ReachableAt config anchorState anchorBlock store) {root : Root}
    {state : BeaconState preset fork} (held : store.blockStates[root]? = some ⟨fork, state⟩) :
    state.currentJustifiedCheckpoint.epoch ≤ store.justifiedCheckpoint.epoch := by
  have all : ∀ (r : Root) (s : BeaconState preset fork), store.blockStates[r]? = some ⟨fork, s⟩ →
      s.currentJustifiedCheckpoint.epoch ≤ store.justifiedCheckpoint.epoch := by
    clear held state root
    induction reachable with
    | anchor made =>
      obtain ⟨anchorRoot, _, _, states⟩ := getForkchoiceStore_maps made
      obtain ⟨_, _, _, _, justified, _⟩ := getForkchoiceStore_anchor made
      intro r s found
      rw [states, getElem?_insert_root] at found
      split at found
      · cases Option.some.inj found
        rw [justified]
        exact UInt64.le_trans anchor.settled (getPreviousEpoch_le _)
      · simp at found
    | @block before after checks sources signed _ added ih =>
      have forward := Store.onBlock_checkpointsAdvance added
      unfold Store.onBlock at added
      simp only [bind_ok_iff] at added
      obtain ⟨_, _, added⟩ := added
      split at added
      · cases added
        exact ih
      · unfold Store.addBlock at added
        simp only [bind_ok_iff] at added
        obtain ⟨state, _, -, -, head, _, voted, vote, recorded, record, boosted,
            boost, added⟩ := added
        obtain ⟨_, _, bs0⟩ := (Store.recordBlockPtcVotes_onlyPtcVotes vote).frame
        obtain ⟨_, _, bs1, _⟩ := Store.recordBlockTimeliness_frame record
        obtain ⟨_, _, bs2, _⟩ := Store.updateProposerBoostRoot_frame boost
        obtain ⟨later, _, bs3, _⟩ := Store.computePulledUpTip_frame added
        intro r s found
        rw [bs3, Store.updateCheckpoints_blockStates, bs2, bs1, bs0,
          Std.TreeMap.getElem?_insert] at found
        split at found
        · cases found
          exact UInt64.le_trans (Store.justified_le_updateCheckpoints _ _) later.1.epoch_le
        · exact UInt64.le_trans (ih _ _ found) forward.1.epoch_le
    | tick _ handled ih =>
      obtain ⟨_, le, _, states⟩ := Store.onTick_frame handled
      exact fun r s found => UInt64.le_trans (ih r s (states ▸ found)) le.1.epoch_le
    | attestation _ handled ih =>
      obtain ⟨le, _, states, -⟩ := Store.onAttestation_frame handled
      exact fun r s found => UInt64.le_trans (ih r s (states ▸ found)) le.1.epoch_le
    | attesterSlashing _ handled ih =>
      obtain ⟨le, _, states, -⟩ := Store.onAttesterSlashing_frame handled
      exact fun r s found => UInt64.le_trans (ih r s (states ▸ found)) le.1.epoch_le
    | payloadAttestation _ handled ih =>
      obtain ⟨le, _, states⟩ := (Store.onPayloadAttestationMessage_onlyPtcVotes handled).frame
      exact fun r s found => UInt64.le_trans (ih r s (states ▸ found)) le.1.epoch_le
    | envelope _ handled ih =>
      obtain ⟨le, _, states⟩ := Store.onExecutionPayloadEnvelope_frame handled
      exact fun r s found => UInt64.le_trans (ih r s (states ▸ found)) le.1.epoch_le
  exact all root state held

/-- Forward clocks adopt the pull-up of each held block by the epoch after that block. -/
private theorem Store.ForwardReachable.adoption (anchor : Invariant anchorState)
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (slots : 0 < config.SLOT_DURATION_MS) :
    ∃ current, store.getCurrentSlot config = .ok current ∧
      Adoption config store fork (computeEpochAtSlot preset current) := by
  induction forward with
  | anchor made =>
    refine ⟨anchorState.slot, getCurrentSlot_getForkchoiceStore slots made, ?_⟩
    obtain ⟨_, _, _, states⟩ := getForkchoiceStore_maps made
    obtain ⟨_, _, _, _, justified, _, pending, _⟩ := getForkchoiceStore_anchor made
    intro root block state pulled _ held run
    rw [states, getElem?_insert_root] at held
    split at held
    · cases Option.some.inj held
      have bound := (processJustificationAndFinalization_invariant anchor.ordered anchor.settled
        run).2.2.1
      exact ⟨pending ▸ bound, fun _ => justified ▸ bound⟩
    · simp at held
  | tick _ le tick ih =>
    obtain ⟨old, clock, oldAdoption⟩ := ih
    obtain ⟨current, currentOk, _, same, _, realized⟩ :=
      Store.onTick_justifiedCheckpoint_of_unrealized positive clock le tick
    refine ⟨current, currentOk, ?_⟩
    intro root block state pulled known held run
    obtain ⟨a, b⟩ := oldAdoption root block state pulled
      ((Store.onTick_frame tick).2.2.1 ▸ known) ((Store.onTick_frame tick).2.2.2 ▸ held) run
    refine ⟨same ▸ a, fun earlier => ?_⟩
    by_cases cross : computeEpochAtSlot preset old < computeEpochAtSlot preset current
    · exact UInt64.le_trans a (realized cross)
    · exact UInt64.le_trans (b (UInt64.lt_of_lt_of_le earlier (UInt64.not_lt.mp cross)))
        (Store.onTick_frame tick).2.1.1.epoch_le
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
    exact ⟨by rw [frame.2.2.2.1.unrealizedJustified]; exact a,
      fun earlier => by rw [frame.2.2.2.1.justified]; exact b earlier⟩
  | attesterSlashing _ slashed ih =>
    obtain ⟨current, clock, h⟩ := ih
    refine ⟨current, (Store.onAttesterSlashing_sameClock slashed).getCurrentSlot.trans clock, ?_⟩
    have frame := Store.onAttesterSlashing_frame slashed
    intro root block state pulled known held run
    obtain ⟨a, b⟩ := h root block state pulled (frame.2.1 ▸ known) (frame.2.2.1 ▸ held) run
    exact ⟨by rw [frame.2.2.2.1.unrealizedJustified]; exact a,
      fun earlier => by rw [frame.2.2.2.1.justified]; exact b earlier⟩
  | payloadAttestation _ voted ih =>
    obtain ⟨_, _, rfl⟩ := Store.onPayloadAttestationMessage_onlyPtcVotes voted
    exact ih
  | envelope _ accepted ih =>
    obtain ⟨_, rfl⟩ := Store.onExecutionPayloadEnvelope_changes accepted
    exact ih

/-- Past the epoch of a held block, its pull-up is at most the justified checkpoint of the store.

The anchor state must keep the invariant of the state transition. -/
theorem Store.ForwardReachable.justified_le_of_pulledUp (anchor : Invariant anchorState)
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (slots : 0 < config.SLOT_DURATION_MS)
    {current : Slot} (currentOk : store.getCurrentSlot config = .ok current) {root : Root}
    {block : ForkedBeaconBlock preset} {state pulled : BeaconState preset fork}
    (known : store.blocks[root]? = some block)
      (held : store.blockStates[root]? = some ⟨fork, state⟩)
    (run : processJustificationAndFinalization config state = .ok pulled)
    (earlier : computeEpochAtSlot preset block.slot < computeEpochAtSlot preset current) :
    pulled.currentJustifiedCheckpoint.epoch ≤ store.justifiedCheckpoint.epoch := by
  -- A block of an earlier epoch passes its pull-up to the store when it arrives.
  --
  -- The first tick of a new epoch adopts the unrealized justified checkpoint.
  --
  -- That checkpoint is at least the pull-up of each held block.
  obtain ⟨now, nowOk, adopted⟩ := forward.adoption anchor positive slots
  cases Except.ok.inj (currentOk.symm.trans nowOk)
  exact (adopted root block state pulled known held run).2 earlier

/-- The pull-up of each held block is at most the unrealized justified checkpoint of the store.

The anchor state must keep the invariant of the state transition. -/
theorem Store.ForwardReachable.pulledUp_le_unrealized (anchor : Invariant anchorState)
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (slots : 0 < config.SLOT_DURATION_MS)
    {root : Root} {block : ForkedBeaconBlock preset} {state pulled : BeaconState preset fork}
    (known : store.blocks[root]? = some block)
      (held : store.blockStates[root]? = some ⟨fork, state⟩)
    (run : processJustificationAndFinalization config state = .ok pulled) :
    pulled.currentJustifiedCheckpoint.epoch ≤ store.unrealizedJustifiedCheckpoint.epoch := by
  obtain ⟨_, _, adopted⟩ := forward.adoption anchor positive slots
  exact (adopted root block state pulled known held run).1

/-- The state of a block of a reachable store, pulled up to the current epoch, keeps the invariant.

The anchor state must keep the invariant of the state transition. -/
theorem Store.ReachableAt.getPulledUpHeadState_invariant (anchor : Invariant anchorState)
    (reachable : Store.ReachableAt config anchorState anchorBlock store) {head : Root}
    {state : ForkedBeaconState preset}
    (pulled : store.getPulledUpHeadState config head = .ok state) : Invariant state.state := by
  have states : store.StatesHold fork := (reachable.ordered anchor).2
  unfold Store.getPulledUpHeadState at pulled
  simp only [bind_ok_iff] at pulled
  obtain ⟨⟨headFork, headState⟩, found, _, _, pulled⟩ := pulled
  have found := Store.forkedBlockState_ok_iff.mp found
  obtain rfl : headFork = fork := reachable.fork_of_blockState found
  have holds : Invariant headState := states found
  split at pulled
  · simp only [bind_ok_iff] at pulled
    obtain ⟨_, _, processed⟩ := pulled
    exact (processSlotsAcross_invariant holds (Base.mapError_ok_iff.mp processed)).1
  · simp only [pure, Except.pure, Except.ok.injEq] at pulled
    subst pulled
    exact holds

/-- The state of a block of a reachable store, pulled up to the current epoch, has whole balances.

Each of its effective balances is a whole number of increments.

This is the source of balances of the votes for the target of the current epoch.

The anchor state must keep the invariant of the state transition. -/
theorem Store.ReachableAt.getPulledUpHeadState_aligned (anchor : Invariant anchorState)
    (reachable : Store.ReachableAt config anchorState anchorBlock store)
    -- The largest effective balances of the preset must be whole numbers of increments.
    (maxAligned : MaxEffectiveBalancesAligned preset) {head : Root}
    {state : ForkedBeaconState preset}
    (pulled : store.getPulledUpHeadState config head = .ok state) :
    EffectiveBalancesAligned state.state :=
  (reachable.getPulledUpHeadState_invariant anchor pulled).aligned maxAligned

/-- The store built from the anchor has each checkpoint state from its block. -/
private theorem Store.CheckpointStatesFromBlocks.anchor {allowed : SignatureChecks → Prop}
    (made : getForkchoiceStore config anchorState anchorBlock = .ok store) :
    store.CheckpointStatesFromBlocks config allowed fork := by
  obtain ⟨anchorRoot, rootOk, states⟩ := getForkchoiceStore_checkpointStates made
  obtain ⟨_, rootOk', blocks, blockStates⟩ := getForkchoiceStore_maps made
  rw [rootOk, Except.ok.injEq] at rootOk'
  subst rootOk'
  intro checkpoint state found
  rw [states, Std.TreeMap.getElem?_insert] at found
  split at found
  · rename_i same
    cases found
    obtain rfl := Checkpoint.eq_of_compare_eq same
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
    {signed : SignedBeaconBlock preset fork} {prior after : Store preset}
    (previous : Store.ReachableAt config anchorState anchorBlock prior)
    (ih : prior.CheckpointStatesFromBlocks config allowed fork)
    (added : prior.onBlock config checks sources signed = .ok after) :
    after.CheckpointStatesFromBlocks config allowed fork := by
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
    {attestation : Attestation preset fork} {source : AttestationSource fork}
    {prior after : Store preset}
    (ok : allowed checks) (ih : prior.CheckpointStatesFromBlocks config allowed fork)
    -- Every state after a block of the store is of the fork of the rule.
    (oneFork : ∀ {root : Root} {forked : ForkedBeaconState preset},
      prior.blockStates[root]? = some forked → forked.fork = fork)
    (attested : prior.onAttestation config checks attestation source = .ok after) :
    after.CheckpointStatesFromBlocks config allowed fork := by
  obtain ⟨-, -, states, -⟩ := Store.onAttestation_frame attested
  obtain ⟨stored, -, -, -, -, storing, -, -, -, -, -, rfl⟩ := Store.onAttestation_steps attested
  have storedFrom : stored.CheckpointStatesFromBlocks config allowed fork := by
    unfold Store.storeTargetCheckpointState at storing
    split at storing
    · simp only [pure, Except.pure, Except.ok.injEq] at storing
      subst storing
      exact ih
    · simp only [bind_ok_iff] at storing
      obtain ⟨computedState, computed, storing⟩ := storing
      simp only [pure, Except.pure, Except.ok.injEq] at storing
      subst storing
      intro checkpoint state keptFound
      simp only [Std.TreeMap.getElem?_insert] at keptFound
      split at keptFound
      · rename_i same
        cases keptFound
        obtain rfl := Checkpoint.eq_of_compare_eq same
        exact Store.computeCheckpointState_fromBlock ok oneFork computed
      · exact ih keptFound
  intro checkpoint state found
  exact storedFrom found

/-- Each state that a reachable store keeps for a checkpoint comes from the state of its block.

It is that state when that state is at the start of the epoch or later.

Otherwise it is that state with its slots processed to the start of the epoch.

The slots may run with any setting of the signature checks. -/
theorem Store.ReachableAt.checkpointStatesFromBlocks
    (reachable : Store.ReachableAt config anchorState anchorBlock store) :
    store.CheckpointStatesFromBlocks config (fun _ => True) fork := by
  induction reachable with
  | anchor made => exact .anchor made
  | tick _ ticked ih =>
    exact ih.of_maps (Store.onTick_frame ticked).2.2.2
      (Store.onTick_checkpointStates_latestMessages ticked).1
  | block previous added ih => exact .onBlock previous ih added
  | attestation previous attested ih =>
    exact .onAttestation trivial ih previous.fork_of_blockState attested
  | attesterSlashing _ slashed ih =>
    exact ih.of_maps (Store.onAttesterSlashing_frame slashed).2.2.1
      (Store.onAttesterSlashing_checkpointStates_latestMessages slashed).1
  | payloadAttestation _ voted ih =>
    obtain ⟨_, _, rfl⟩ := onPayloadAttestationMessage_onlyPtcVotes voted
    exact ih
  | envelope _ accepted ih =>
    obtain ⟨_, rfl⟩ := onExecutionPayloadEnvelope_changes accepted
    exact ih

/-- Each checkpoint state of a reachable store is a state of the anchor's fork. -/
theorem Store.ReachableAt.checkpointState_of_fork
    (reachable : Store.ReachableAt config anchorState anchorBlock store) {checkpoint : Checkpoint}
    {state : ForkedBeaconState preset} (found : store.checkpointStates[checkpoint]? = some state) :
    ∃ value : BeaconState preset fork, state = ⟨fork, value⟩ := by
  induction reachable generalizing checkpoint state with
  | anchor made =>
    obtain ⟨_, -, states⟩ := getForkchoiceStore_checkpointStates made
    rw [states, Std.TreeMap.getElem?_insert] at found
    split at found
    · exact ⟨anchorState, (Option.some.inj found).symm⟩
    · simp at found
  | tick _ ticked ih => exact ih ((Store.onTick_checkpointStates_latestMessages ticked).1 ▸ found)
  | block _ added ih => exact ih ((Store.onBlock_checkpointStates_latestMessages added).1 ▸ found)
  | attestation _ attested ih =>
    obtain ⟨stored, _, _, -, -, storing, -, -, -, -, -, rfl⟩ := Store.onAttestation_steps attested
    -- The votes leave the checkpoint states as the target checkpoint step stored them.
    change stored.checkpointStates[checkpoint]? = some state at found
    unfold Store.storeTargetCheckpointState at storing
    split at storing
    · simp only [pure, Except.pure, Except.ok.injEq] at storing
      subst storing
      exact ih found
    · simp only [bind_ok_iff] at storing
      obtain ⟨computedState, -, storing⟩ := storing
      simp only [pure, Except.pure, Except.ok.injEq] at storing
      subst storing
      simp only [Std.TreeMap.getElem?_insert] at found
      split at found
      · exact ⟨computedState, (Option.some.inj found).symm⟩
      · exact ih found
  | attesterSlashing _ slashed ih =>
    exact ih ((Store.onAttesterSlashing_checkpointStates_latestMessages slashed).1 ▸ found)
  | payloadAttestation _ voted ih =>
    obtain ⟨_, _, rfl⟩ := onPayloadAttestationMessage_onlyPtcVotes voted
    exact ih found
  | envelope _ accepted ih =>
    obtain ⟨_, rfl⟩ := onExecutionPayloadEnvelope_changes accepted
    exact ih found

/-- A checkpoint state of a store built from an anchor is at the fork of its block state. -/
theorem Store.ReachableAt.checkpointState_fork
    (reachable : Store.ReachableAt config anchorState anchorBlock store) {checkpoint : Checkpoint}
    {state : ForkedBeaconState preset} (found : store.checkpointStates[checkpoint]? = some state) :
    ∃ blockState, store.blockStates[checkpoint.root]? = some blockState ∧
      blockState.fork = state.fork := by
  obtain ⟨value, rfl⟩ := reachable.checkpointState_of_fork found
  obtain ⟨base, -, held, -⟩ := reachable.checkpointStatesFromBlocks found
  exact ⟨_, held, rfl⟩

/-- The state of a checkpoint of a reachable store has whole effective balances.

This is the source of balances of the confirmation of a block.

The anchor state must keep the invariant of the state transition.

The largest effective balances of the preset must be whole numbers of increments. -/
theorem Store.ReachableAt.checkpointState_aligned (anchor : Invariant anchorState)
    (reachable : Store.ReachableAt config anchorState anchorBlock store)
    (maxAligned : MaxEffectiveBalancesAligned preset) {checkpoint : Checkpoint}
    {state : ForkedBeaconState preset} (found : store.checkpointState checkpoint = .ok state) :
    EffectiveBalancesAligned state.state := by
  have held := Store.checkpointState_ok_iff.mp found
  obtain ⟨value, rfl⟩ := reachable.checkpointState_of_fork held
  exact ((reachable.checkpointStatesHold anchor) held).aligned maxAligned

/-- Each latest vote of a reachable store is a vote of the anchor's fork. -/
theorem Store.ReachableAt.latestMessage_of_fork
    (reachable : Store.ReachableAt config anchorState anchorBlock store) {index : ValidatorIndex}
    {message : ForkedLatestMessage} (found : store.latestMessages[index]? = some message) :
    ∃ value : LatestMessage fork, message = ⟨fork, value⟩ := by
  induction reachable generalizing index message with
  | anchor made =>
    obtain ⟨_, -, empty, -⟩ := getForkchoiceStore_fields made
    simp [empty] at found
  | tick _ ticked ih => exact ih ((Store.onTick_checkpointStates_latestMessages ticked).2 ▸ found)
  | block _ added ih => exact ih ((Store.onBlock_checkpointStates_latestMessages added).2 ▸ found)
  | attestation _ attested ih =>
    obtain ⟨stored, _, _, -, -, storing, -, -, -, -, -, rfl⟩ := Store.onAttestation_steps attested
    -- A vote is one from before, or the vote of the attestation at the anchor's fork.
    rcases Store.foldl_recordVote_cases _ _ found with kept | ⟨-, rfl⟩
    · exact ih (Store.storeTargetCheckpointState_latestMessages storing ▸ kept)
    · exact ⟨_, rfl⟩
  | attesterSlashing _ slashed ih =>
    exact ih ((Store.onAttesterSlashing_checkpointStates_latestMessages slashed).2 ▸ found)
  | payloadAttestation _ voted ih =>
    obtain ⟨_, _, rfl⟩ := onPayloadAttestationMessage_onlyPtcVotes voted
    exact ih found
  | envelope _ accepted ih =>
    obtain ⟨_, rfl⟩ := onExecutionPayloadEnvelope_changes accepted
    exact ih found

/-- In a store built with one setting of the checks, each checkpoint state comes from its block.

It is the state of its block, or that state processed to the start of the epoch of the checkpoint.

The slots run with that setting. -/
theorem Store.ForwardReachableWith.checkpointStatesFromBlocks {checks : SignatureChecks}
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store) :
    store.CheckpointStatesFromBlocks config (· = checks) fork := by
  induction reached with
  | anchor made => exact .anchor made
  | tick _ _ ticked ih =>
    exact ih.of_maps (Store.onTick_frame ticked).2.2.2
      (Store.onTick_checkpointStates_latestMessages ticked).1
  | block previous added ih => exact .onBlock previous.reachable ih added
  | attestation previous attested ih =>
    exact .onAttestation rfl ih previous.reachable.fork_of_blockState attested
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
    (found : store.checkpointStates[checkpoint]? = some ⟨fork, state⟩)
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
