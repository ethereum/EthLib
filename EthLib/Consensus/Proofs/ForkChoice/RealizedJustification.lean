module

public import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
public import EthLib.Consensus.Proofs.ForkChoice.CheckpointBlocks
import EthLib.Consensus.Proofs.ForkChoice.UnrealizedCheckpoints

/-!
# Proofs: the realized justification of held blocks

Along a chain of held blocks the realized justification only grows.

The store's realized finality is the anchor's, or strictly before its realized justification.

The store's realized justification is at most its unrealized justification.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

section Transition

variable {config : Config} {checks : SignatureChecks} {engine : ExecutionEngine preset fork}
  {state after : BeaconState preset fork}

/-- Justification and finalization cannot lower a settled current justified epoch. -/
private theorem processJustificationAndFinalization_currentJustified_mono
    (settled : JustifiedSettled state)
    (computed : processJustificationAndFinalization config state = .ok after) :
    state.currentJustifiedCheckpoint.epoch ≤ after.currentJustifiedCheckpoint.epoch := by
  rcases processJustificationAndFinalization_currentJustified computed with same | ⟨recent, -⟩
  · rw [same]
    exact UInt64.le_refl _
  · rcases recent with previous | current
    · rw [previous]
      exact settled
    · rw [current]
      exact UInt64.le_trans settled (getPreviousEpoch_le state)

/-- An epoch transition cannot lower the current justified epoch of an invariant state. -/
private theorem processEpoch_currentJustified_mono (holds : Invariant state)
    (computed : processEpoch config checks state = .ok after) :
    state.currentJustifiedCheckpoint.epoch ≤ after.currentJustifiedCheckpoint.epoch := by
  obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame computed
  rw [frame.toFrame.currentJustified]
  exact processJustificationAndFinalization_currentJustified_mono holds.settled justifiedOk

/-- Advancing one slot cannot lower the current justified epoch of an invariant state. -/
private theorem advanceSlot_currentJustified_mono (holds : Invariant state)
    (computed : advanceSlot config checks state = .ok after) :
    state.currentJustifiedCheckpoint.epoch ≤ after.currentJustifiedCheckpoint.epoch := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have frame := frame_processSlot run.cachedOk
  change state.currentJustifiedCheckpoint.epoch ≤ run.epoched.currentJustifiedCheckpoint.epoch
  rw [← frame.currentJustified]
  obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · exact processEpoch_currentJustified_mono (frame.invariant holds) epochedOk
  · rw [same]
    exact UInt64.le_refl _

/-- Any number of slot steps cannot lower the current justified epoch of an invariant state. -/
theorem advanceSlots_currentJustified_mono {count : Nat} (holds : Invariant state)
    (computed : advanceSlots config checks count state = .ok after) :
    state.currentJustifiedCheckpoint.epoch ≤ after.currentJustifiedCheckpoint.epoch :=
  (advanceSlots_invariant_of (fun s t => s.currentJustifiedCheckpoint.epoch ≤
      t.currentJustifiedCheckpoint.epoch) (fun _ => UInt64.le_refl _)
    (fun _ one two => UInt64.le_trans one two) advanceSlot_currentJustified_mono holds
    computed).2.2

/-- Advancing to a slot cannot lower the current justified epoch of an invariant state. -/
theorem processSlots_currentJustified_mono {slot : Slot} (holds : Invariant state)
    (computed : processSlots config checks state slot = .ok after) :
    state.currentJustifiedCheckpoint.epoch ≤ after.currentJustifiedCheckpoint.epoch := by
  simp only [processSlots, bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨_, _, advanced⟩ := computed
  exact advanceSlots_currentJustified_mono holds advanced

/-- Advancing into a later epoch keeps at least the justified epoch of the justification step. -/
theorem processSlots_currentJustified_mono_of_justification
    {tip : BeaconState preset fork} {slot : Slot}
    -- The block roots of the history cover two epochs, as both presets do.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The state satisfies the invariant.
    (holds : Invariant state)
    -- Running justification and finalization produces `tip`.
    (pulled : processJustificationAndFinalization config state = .ok tip)
    -- The target slot lies in a later epoch than `state`.
    (later : getCurrentEpoch state < computeEpochAtSlot preset slot)
    -- Advancing `state` to `slot` yields `after`.
    (advanced : processSlots config checks state slot = .ok after) :
    -- The advanced state keeps at least the justified epoch of `tip`.
    tip.currentJustifiedCheckpoint.epoch ≤ after.currentJustifiedCheckpoint.epoch := by
  have laterNat := UInt64.lt_iff_toNat_lt.mp later
  simp only [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div] at laterNat
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | pos
    · rw [zero, Nat.div_zero, Nat.div_zero] at laterNat
      omega
    · exact pos
  have slotBound := slot.toNat_lt
  have mulLe : (state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat ≤ slot.toNat :=
    Nat.le_trans (Nat.mul_le_mul_right _ laterNat) (Nat.div_mul_le_self _ _)
  have below : state.slot.toNat < (state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat := by
    have split := Nat.div_add_mod state.slot.toNat preset.SLOTS_PER_EPOCH.toNat
    have small := Nat.mod_lt state.slot.toNat positive
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  have quotient := Nat.div_le_self slot.toNat preset.SLOTS_PER_EPOCH.toNat
  have epochNat : (getCurrentEpoch state + 1).toNat =
      state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one]
    simp only [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨next, startOk⟩ : ∃ next,
      computeStartSlotAtEpoch preset (getCurrentEpoch state + 1) = .ok next :=
    ⟨_, Uint64.mulChecked_of_lt (by rw [epochNat]; omega)⟩
  have nextNat : next.toNat = (state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat := by
    rw [(computeStartSlotAtEpoch_ok_iff.mp startOk).2, epochNat]
  have low : state.slot < next := UInt64.lt_iff_toNat_lt.mpr (by omega)
  rcases Nat.lt_or_ge next.toNat slot.toNat with high | atEnd
  · obtain ⟨mid, midOk, restOk⟩ :=
      processSlots_split low (UInt64.lt_iff_toNat_lt.mpr high) advanced
    rw [← (processSlots_checkpoints_eq_of_justification window pulled startOk midOk).1]
    exact processSlots_currentJustified_mono (processSlots_invariant holds midOk).1 restOk
  · have same : next = slot := UInt64.toNat_inj.mp (by omega)
    subst same
    rw [(processSlots_checkpoints_eq_of_justification window pulled startOk advanced).1]
    exact UInt64.le_refl _

/-- A successful state transition cannot lower an invariant state's current justified epoch.

Block processing keeps the checkpoint produced by the slot steps.

The result holds for every signature check and either value of the result-validation flag.
-/
theorem stateTransition_currentJustified_mono
    {signed : SignedBeaconBlock preset fork} {validateResult : Bool} (holds : Invariant state)
    (computed : stateTransition config checks engine state signed validateResult = .ok after) :
    state.currentJustifiedCheckpoint.epoch ≤ after.currentJustifiedCheckpoint.epoch := by
  obtain ⟨run, rfl⟩ := stateTransition_steps computed
  rw [(frame_processBlock run.block.processedOk).currentJustified]
  exact processSlots_currentJustified_mono holds run.advancedOk

end Transition

/-- A pair whose finality is at most the anchor epoch `a`, or before its justification. -/
private def PairBelow (a : ℕ) (justified finalized : Checkpoint) : Prop :=
  finalized.epoch.toNat ≤ a ∨ finalized.epoch.toNat < justified.epoch.toNat

/-- A state whose finality is at most the anchor epoch `a`, or before its current justification. -/
private def FinalBelow (a : ℕ) (state : BeaconState preset fork) : Prop :=
  PairBelow a state.currentJustifiedCheckpoint state.finalizedCheckpoint

/-- Bit 0 ties the current justified epoch to the previous epoch.

Past two epochs after the anchor, a set bit 0 makes the current justified epoch the previous one. -/
private def BitLinked (a : ℕ) (state : BeaconState preset fork) : Prop :=
  (getCurrentEpoch state).toNat ≤ a + 2 ∨
    (state.justificationBits.bits[0] = true →
      state.currentJustifiedCheckpoint.epoch.toNat + 1 = (getCurrentEpoch state).toNat)

section Transition

variable {config : Config} {checks : SignatureChecks} {engine : ExecutionEngine preset fork}
  {state after : BeaconState preset fork} {a : ℕ}

/-- A justification step keeps the finality order, and links bit 0 when it weighs the votes.

Justification finalizes a checkpoint only below one it justifies at the same time. -/
private theorem justification_step (holds : Invariant state) (below : FinalBelow a state)
    (linked : BitLinked a state)
    (computed : processJustificationAndFinalization config state = .ok after) :
    FinalBelow a after ∧
      (((getCurrentEpoch state).toNat ≤ 1 ∧ after = state) ∨
        (after.justificationBits.bits[0] = true →
          after.currentJustifiedCheckpoint.epoch.toNat = (getCurrentEpoch state).toNat)) := by
  rcases processJustificationAndFinalization_reads computed with ⟨early, same⟩ |
    ⟨-, -, -, total, previous, current, -, -, -, -, -, weighed⟩
  · subst same
    refine ⟨below, .inl ⟨?_, rfl⟩⟩
    have := UInt64.le_iff_toNat_le.mp early
    rwa [toNat_genesisEpoch_add_one] at this
  obtain ⟨threshold, previousWeight, currentWeight, thresholdOk, previousOk, currentOk, bit0,
    bit1, -, -, finalized⟩ := weighJustificationAndFinalization_bits weighed
  have mono := UInt64.le_iff_toNat_le.mp
    (processJustificationAndFinalization_currentJustified_mono holds.settled computed)
  have ordered := holds.ordered
  have previousLe := UInt64.le_iff_toNat_le.mp ordered.2
  have linkAfter : after.justificationBits.bits[0] = true →
      after.currentJustifiedCheckpoint.epoch.toNat = (getCurrentEpoch state).toNat := by
    intro set
    obtain ⟨-, root, -, eq⟩ := bit0 set
    rw [eq]
  refine ⟨?_, .inr linkAfter⟩
  unfold FinalBelow PairBelow at below ⊢
  rcases finalized with same | ⟨same, set, rule⟩ | ⟨same, set, rule⟩
  · rw [same]
    omega
  · -- The old current justified checkpoint is finalized below the newly justified current epoch.
    rw [same, linkAfter set]
    omega
  · -- The old previous justified checkpoint is finalized below a justified previous epoch.
    rw [same]
    by_cases near : (getCurrentEpoch state).toNat ≤ a + 2
    · omega
    have link := linked.resolve_left near
    rcases bit1 set with ⟨passed, -⟩ | old
    · rcases weighJustificationAndFinalization_currentJustified weighed with ⟨-, failed⟩ |
        ⟨which, threshold', weight, thresholdOk', weightOk, -, epochEq, -⟩
      · have below := failed false threshold previousWeight thresholdOk (by simpa using previousOk)
        exact absurd passed (UInt64.not_le.mpr below)
      · have previousNat := getPreviousEpoch_toNat state
        have epochNat := congrArg UInt64.toNat epochEq
        cases which <;> simp only [Bool.false_eq_true, ↓reduceIte] at epochNat <;> omega
    · have := link old
      omega

/-- Processing a slot keeps both state properties. -/
private theorem advanceSlot_keeps (holds : Invariant state) (below : FinalBelow a state)
    (linked : BitLinked a state) (computed : advanceSlot config checks state = .ok after) :
    FinalBelow a after ∧ BitLinked a after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have frame := frame_processSlot run.cachedOk
  have cachedEpoch : getCurrentEpoch run.cached = getCurrentEpoch state := by
    simp only [getCurrentEpoch, frame.slot]
  have cachedBelow : FinalBelow a run.cached := by
    unfold FinalBelow
    rw [frame.currentJustified, frame.finalized]
    exact below
  have cachedLinked : BitLinked a run.cached := by
    unfold BitLinked
    rw [cachedEpoch, frame.currentJustified, frame.justificationBits]
    exact linked
  have epochNat (s : BeaconState preset fork) :
      (getCurrentEpoch { s with slot := run.next }).toNat =
        run.next.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    rw [getCurrentEpoch_toNat]
  obtain ⟨boundary, epochedOk⟩ | ⟨inside, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · obtain ⟨justified, justifiedOk, rest⟩ := processEpoch_frame epochedOk
    obtain ⟨justifiedBelow, link⟩ :=
      justification_step (frame.invariant holds) cachedBelow cachedLinked justifiedOk
    have step := nextSlot_epoch_of_boundary run.next_toNat boundary
    have cachedNat := getCurrentEpoch_toNat run.cached
    rw [frame.slot] at cachedNat
    refine ⟨?_, ?_⟩
    · unfold FinalBelow
      change PairBelow a run.epoched.currentJustifiedCheckpoint run.epoched.finalizedCheckpoint
      rw [rest.toFrame.currentJustified, rest.toFrame.finalized]
      exact justifiedBelow
    · unfold BitLinked
      rw [epochNat]
      change _ ∨ (run.epoched.justificationBits.bits[0] = true →
        run.epoched.currentJustifiedCheckpoint.epoch.toNat + 1 = _)
      rw [rest.toFrame.currentJustified, rest.toFrame.justificationBits]
      rcases link with ⟨early, -⟩ | link
      · left
        omega
      · right
        intro set
        have := link set
        omega
  · rw [AdvanceSlotRun.result, same]
    have step := nextSlot_epoch_of_inside run.next_toNat inside
    have stateNat := getCurrentEpoch_toNat state
    refine ⟨cachedBelow, ?_⟩
    unfold BitLinked at cachedLinked ⊢
    rw [epochNat]
    change _ ∨ (run.cached.justificationBits.bits[0] = true →
      run.cached.currentJustifiedCheckpoint.epoch.toNat + 1 = _)
    rw [cachedEpoch] at cachedLinked
    rcases cachedLinked with early | link
    · left
      omega
    · right
      intro set
      have := link set
      omega

/-- A state transition keeps both state properties. -/
private theorem stateTransition_keeps {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool} (holds : Invariant state) (below : FinalBelow a state)
    (linked : BitLinked a state)
    (computed : stateTransition config checks engine state signed validateResult = .ok after) :
    FinalBelow a after ∧ BitLinked a after := by
  obtain ⟨run, rfl⟩ := stateTransition_steps computed
  have frame := frame_processBlock run.block.processedOk
  have slotsOk := run.advancedOk
  simp only [processSlots, bind_ok_iff, ensure_ok_iff] at slotsOk
  obtain ⟨_, _, slotsOk⟩ := slotsOk
  obtain ⟨advancedBelow, advancedLinked⟩ := (advanceSlots_invariant_of
    (fun s t => FinalBelow a s ∧ BitLinked a s → FinalBelow a t ∧ BitLinked a t)
    (fun _ kept => kept) (fun _ one two kept => two (one kept))
    (fun holds ok kept => advanceSlot_keeps holds kept.1 kept.2 ok) holds slotsOk).2.2
    ⟨below, linked⟩
  refine ⟨?_, ?_⟩
  · unfold FinalBelow
    rw [frame.currentJustified, frame.finalized]
    exact advancedBelow
  · unfold BitLinked
    have epochEq : getCurrentEpoch run.result = getCurrentEpoch run.advanced := by
      simp only [getCurrentEpoch, frame.slot]
    rw [epochEq, frame.currentJustified, frame.justificationBits]
    exact advancedLinked

end Transition

variable {config : Config} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork}

/-- A cached unrealized justification is no older than the stored realized justification. -/
private theorem walk_realized_le_unrealized {store : Store preset}
    (reachable : Store.ReachableAt config anchorState anchorBlock store)
    (sound : Invariant anchorState)
    {root : Root} {state : BeaconState preset fork} {checkpoint : Checkpoint}
    (stored : store.blockStates[root]? = some ⟨fork, state⟩)
    (entry : store.unrealizedJustifications[root]? = some checkpoint) :
    state.currentJustifiedCheckpoint.epoch ≤ checkpoint.epoch := by
  rcases reachable.unrealizedJustification_origin entry with ⟨epoch, held⟩ |
    ⟨base, pulled, held, run, same⟩
  · simp only [stored, Option.some.injEq, ForkedBeaconState.mk.injEq, heq_eq_eq, true_and]
        at held
    subst state
    rw [epoch]
    exact UInt64.le_trans sound.settled (getPreviousEpoch_le _)
  · simp only [stored, Option.some.injEq, ForkedBeaconState.mk.injEq, heq_eq_eq, true_and]
        at held
    subst base
    rw [same]
    exact processJustificationAndFinalization_currentJustified_mono
      ((reachable.ordered sound).2 stored).settled run

/-- Realized justification cannot decrease along a held descendant chain. -/
private theorem walk_realized_mono {store : Store preset}
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.ReachableAt config anchorState anchorBlock store)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The roots of the block and of the tip, the block, and their two states.
    {root tip : Root} {block : ForkedBeaconBlock preset}
    {base state : BeaconState preset fork}
    -- The root names the known block `block`.
    (known : store.blocks[root]? = some block)
    -- The store holds the state `base` of that block.
    (baseStored : store.blockStates[root]? = some ⟨fork, base⟩)
    -- The store holds the state `state` of the tip.
    (tipStored : store.blockStates[tip]? = some ⟨fork, state⟩)
    -- The tip descends from the block.
    (descends : store.isAncestor fork { root := tip } { root } = .ok true) :
    -- The current justified epoch of `base` is at most that of `state`.
    base.currentJustifiedCheckpoint.epoch ≤ state.currentJustifiedCheckpoint.epoch := by
  obtain ⟨reached, walk, rooted⟩ := Store.getAncestor_of_isAncestor known descends
  have rel := reachable.relation_of_getAncestor
    (fun s t => Invariant s →
      Invariant t ∧ s.currentJustifiedCheckpoint.epoch ≤ t.currentJustifiedCheckpoint.epoch)
    (fun _ holds => ⟨holds, UInt64.le_refl _⟩)
    (fun one two holds => ⟨(two (one holds).1).1,
      UInt64.le_trans (one holds).2 (two (one holds).1).2⟩)
    (fun computed holds => ⟨(stateTransition_invariant holds computed).1,
      stateTransition_currentJustified_mono holds computed⟩)
    anchorSlot walk tipStored (rooted ▸ baseStored)
  exact (rel ((reachable.ordered sound).2 baseStored)).2

/-- Every descendant source is at least as recent as the root's realized justification.

A block's voting source is its realized justification, or the unrealized one of its pull-up. -/
theorem Store.ReachableAt.realized_le_source {config : Config}
    -- The anchor state, the anchor block and the store.
    {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset}
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.ReachableAt config anchorState anchorBlock store)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The roots of the block and of the tip, the block, its state and the voting source.
    {root tip : Root} {block : ForkedBeaconBlock preset} {base : BeaconState preset fork}
    {source : Checkpoint}
    -- The root names the known block `block`.
    (known : store.blocks[root]? = some block)
    -- The store holds the state `base` of that block.
    (stored : store.blockStates[root]? = some ⟨fork, base⟩)
    -- The tip descends from the block.
    (descends : store.isAncestor fork { root := tip } { root } = .ok true)
    -- The voting source of the tip is `source`: its realized or its pulled-up justification.
    (read : store.getVotingSource config tip = .ok source) :
    -- The current justified epoch of `base` is at most the epoch of the source.
    base.currentJustifiedCheckpoint.epoch ≤ source.epoch := by
  unfold Store.getVotingSource at read
  simp only [bind_ok_iff] at read
  obtain ⟨tipBlock, tipRead, current, _, read⟩ := read
  obtain ⟨value, atFork⟩ := reachable.block_of_fork (Store.block_ok_iff.mp tipRead)
  obtain ⟨state, held, _⟩ := reachable.blockStatesFromParents
    (atFork ▸ Store.block_ok_iff.mp tipRead)
  have mono := walk_realized_mono reachable sound anchorSlot known stored held descends
  split at read
  · cases entry : store.unrealizedJustifications[tip]? with
    | none => simp [entry] at read
    | some checkpoint =>
      simp only [entry, pure, Except.pure, Except.ok.injEq] at read
      subst source
      exact UInt64.le_trans mono (walk_realized_le_unrealized reachable sound held entry)
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at read
    obtain ⟨_, found, rfl⟩ := read
    rw [Store.forkedBlockState_ok_iff, held, Option.some.injEq] at found
    subst found
    exact mono

/-- Every block state of a reachable store keeps both state properties. -/
private theorem Store.ReachableAt.states_finalBelow {store : Store preset}
    (reachable : Store.ReachableAt config anchorState anchorBlock store)
    (sound : Invariant anchorState) {root : Root} {state : BeaconState preset fork}
    (found : store.blockStates[root]? = some ⟨fork, state⟩) :
    FinalBelow (getCurrentEpoch anchorState).toNat state ∧
      BitLinked (getCurrentEpoch anchorState).toNat state :=
  reachable.blockState_induction reachable.blockStatesFromParents
    (fun _ st => FinalBelow (getCurrentEpoch anchorState).toNat st ∧
      BitLinked (getCurrentEpoch anchorState).toNat st)
    (fun _ _ => ⟨.inl (UInt64.le_iff_toNat_le.mp
        (UInt64.le_trans (Store.finalized_le_currentJustified sound.ordered)
          (UInt64.le_trans sound.settled (getPreviousEpoch_le _)))), .inl (by omega)⟩)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ parentHeld transition ih =>
      stateTransition_keeps ((reachable.ordered sound).2 parentHeld) ih.1 ih.2 transition)
    found

/-- A store whose realized and unrealized pairs are both in order. -/
private def StoreBelow (a : ℕ) (store : Store preset) : Prop :=
  PairBelow a store.justifiedCheckpoint store.finalizedCheckpoint ∧
    PairBelow a store.unrealizedJustifiedCheckpoint store.unrealizedFinalizedCheckpoint

private theorem StoreBelow.same {a : ℕ} {s t : Store preset}
    (same : Store.SameCheckpoints s t) (h : StoreBelow a s) : StoreBelow a t := by
  unfold StoreBelow
  rw [same.justified, same.finalized, same.unrealizedJustified, same.unrealizedFinalized]
  exact h

/-- Moving the realized pair to an ordered pair keeps the store in order. -/
private theorem StoreBelow.update {a : ℕ} {s : Store preset} {j f : Checkpoint}
    (h : StoreBelow a s) (pair : PairBelow a j f) : StoreBelow a (s.updateCheckpoints j f) := by
  obtain ⟨realized, unrealized⟩ := h
  rw [Store.updateCheckpoints_eq]
  refine ⟨?_, unrealized⟩
  simp only [PairBelow, Checkpoint.toNat_epoch_ite] at realized pair ⊢
  omega

/-- Moving the unrealized pair to an ordered pair keeps the store in order. -/
private theorem StoreBelow.updateUnrealized {a : ℕ} {s : Store preset} {j f : Checkpoint}
    (h : StoreBelow a s) (pair : PairBelow a j f) :
    StoreBelow a (s.updateUnrealizedCheckpoints j f) := by
  obtain ⟨realized, unrealized⟩ := h
  rw [Store.updateUnrealizedCheckpoints_eq]
  refine ⟨realized, ?_⟩
  simp only [PairBelow, Checkpoint.toNat_epoch_ite] at unrealized pair ⊢
  omega

/-- A tick within a slot keeps the store in order. -/
private theorem StoreBelow.onTickPerSlot {a : ℕ} {s t : Store preset} {time : UInt64}
    (h : StoreBelow a s) (ticked : s.onTickPerSlot config time = .ok t) : StoreBelow a t := by
  obtain ⟨-, -, -, -, -, moved, which, same, -⟩ := Store.onTickPerSlot_frame ticked
  apply StoreBelow.same same
  rcases which with rfl | rfl
  · exact h
  · exact h.update h.2

/-- Every reachable store has both of its pairs in order. -/
private theorem Store.ReachableAt.storeBelow {store : Store preset}
    (reachable : Store.ReachableAt config anchorState anchorBlock store)
    (sound : Invariant anchorState) : StoreBelow (getCurrentEpoch anchorState).toNat store := by
  induction reachable with
  | anchor made =>
    obtain ⟨anchorRun⟩ := getForkchoiceStore_ok made
    unfold StoreBelow PairBelow
    rw [anchorRun.finalizedCheckpointOk, anchorRun.unrealizedFinalizedCheckpointOk]
    exact ⟨.inl (Nat.le_refl _), .inl (Nat.le_refl _)⟩
  | tick _ ticked ih =>
    obtain ⟨_, caught, -, caughtUp, ticked⟩ := Store.onTick_ok ticked
    exact (Store.tickToSlot_preserves (P := StoreBelow (getCurrentEpoch anchorState).toNat)
      (fun h tick => h.onTickPerSlot tick) ih caughtUp).onTickPerSlot ticked
  | @block prior after checks sources signed reached added ih =>
    have reachedAfter := Store.ReachableAt.block reached added
    cases root : SszType.hashTreeRoot signed.message with
    | error err => simp [Store.onBlock, root, Except.mapError, bind, Except.bind] at added
    | ok blockRoot =>
      by_cases known : prior.blocks.contains blockRoot
      · rw [Store.onBlock_known root known] at added
        cases added
        exact ih
      simp only [Store.onBlock, root, known, bind, Except.bind, Except.mapError,
        ↓reduceIte, Bool.false_eq_true] at added
      unfold Store.addBlock at added
      simp only [bind_ok_iff] at added
      obtain ⟨state, valid, -, -, head, _, voted, vote, recorded, record, boosted, boost, pulled⟩ :=
        added
      obtain ⟨pre, preFound, _, _, transition⟩ := reached.validateOnBlock_at valid
      obtain ⟨preBelow, preLinked⟩ := reached.states_finalBelow sound preFound
      have stateBelow := (stateTransition_keeps ((reached.ordered sound).2 preFound) preBelow
        preLinked transition).1
      obtain ⟨_, _, rfl⟩ := Store.recordBlockPtcVotes_onlyPtcVotes vote
      have boostedBelow : StoreBelow (getCurrentEpoch anchorState).toNat boosted :=
        StoreBelow.same (Store.updateProposerBoostRoot_frame boost).2.2.2.2.1
          (StoreBelow.same (Store.recordBlockTimeliness_frame record).2.2.2.2.1 ih)
      have updatedBelow := boostedBelow.update stateBelow
      obtain ⟨-, -, states, -, counted, countedState, countedFound, countedOk, moved, which,
        same, -⟩ := Store.computePulledUpTip_frame pulled
      have afterFound : after.blockStates[blockRoot]? = some ⟨fork, counted⟩ := by
        rw [states]
        exact countedFound
      obtain ⟨countedBelow, countedLinked⟩ := reachedAfter.states_finalBelow sound afterFound
      have pulledBelow := (justification_step ((reachedAfter.ordered sound).2 afterFound)
        countedBelow countedLinked countedOk).1
      apply StoreBelow.same same
      rcases which with rfl | rfl
      · exact updatedBelow.updateUnrealized pulledBelow
      · exact (updatedBelow.updateUnrealized pulledBelow).update pulledBelow
  | attestation _ attested ih => exact ih.same (Store.onAttestation_frame attested).2.2.2.1
  | attesterSlashing _ slashed ih =>
    exact ih.same (Store.onAttesterSlashing_frame slashed).2.2.2.1
  | payloadAttestation _ voted ih =>
    obtain ⟨_, _, rfl⟩ := Store.onPayloadAttestationMessage_onlyPtcVotes voted
    exact ih
  | envelope _ accepted ih =>
    obtain ⟨_, rfl⟩ := Store.onExecutionPayloadEnvelope_changes accepted
    exact ih

/-- A reachable store finalizes at the anchor's epoch or earlier, or before its justified epoch.

The anchor state must keep the invariant of the state transition. -/
theorem Store.ReachableAt.finalized_lt_justified_or_anchor {store : Store preset}
    (reachable : Store.ReachableAt config anchorState anchorBlock store)
    (sound : Invariant anchorState) :
    store.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState ∨
      store.finalizedCheckpoint.epoch < store.justifiedCheckpoint.epoch := by
  rcases (reachable.storeBelow sound).1 with atAnchor | below
  · exact .inl (UInt64.le_iff_toNat_le.mpr atAnchor)
  · exact .inr (UInt64.lt_iff_toNat_lt.mpr below)

/-- A voting source of a forward-reachable store is no later than its justified checkpoint. -/
theorem Store.ForwardReachable.votingSource_le_justified
    {store : Store preset}
    -- The handlers build the store from the anchor, and no tick sets the time back.
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- A slot lasts at least one millisecond.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The current epoch of the anchor state is at most the justified epoch of the store.
    (anchorLower : getCurrentEpoch anchorState ≤ store.justifiedCheckpoint.epoch)
    -- The tip and its voting source.
    {tip : Root} {source : Checkpoint}
    -- The voting source of the tip is `source`.
    (read : store.getVotingSource config tip = .ok source) :
    -- The epoch of the source is at most the justified epoch of the store.
    source.epoch ≤ store.justifiedCheckpoint.epoch := by
  have reached := forward.reachable
  unfold Store.getVotingSource at read
  simp only [bind_ok_iff] at read
  obtain ⟨block, blockOk, current, currentOk, read⟩ := read
  split at read
  · rename_i older
    cases entry : store.unrealizedJustifications[tip]? with
    | none => simp [entry] at read
    | some value =>
      simp only [entry, pure, Except.pure, Except.ok.injEq] at read
      subst source
      rcases (reached.unrealizedJustification_origin entry).imp And.left id with anchorEpoch |
        ⟨state, pulled, held, run, same⟩
      · rw [anchorEpoch]
        exact anchorLower
      · rw [same]
        have epochRead := currentOk
        unfold Store.getCurrentStoreEpoch at epochRead
        obtain ⟨slot, slotOk, epochEq⟩ := bind_ok_iff.mp epochRead
        simp only [pure, Except.pure, Except.ok.injEq] at epochEq
        subst epochEq
        exact forward.justified_le_of_pulledUp sound positive slots slotOk
          (Store.block_ok_iff.mp blockOk) held run older
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at read
    obtain ⟨state, found, rfl⟩ := read
    have held := Store.forkedBlockState_ok_iff.mp found
    obtain ⟨value, rfl⟩ := reached.blockState_of_fork held
    exact reached.justified_le_of_blockState sound held

/-- The justified epoch of a reachable store is at most its unrealized justified epoch.

The anchor state must keep the invariant of the state transition. -/
theorem Store.ReachableAt.justified_epoch_le_unrealized {store : Store preset}
    (anchor : Invariant anchorState)
    (reachable : Store.ReachableAt config anchorState anchorBlock store) :
    store.justifiedCheckpoint.epoch ≤ store.unrealizedJustifiedCheckpoint.epoch := by
  induction reachable with
  | anchor made =>
    obtain ⟨anchorRun⟩ := getForkchoiceStore_ok made
    rw [anchorRun.justifiedCheckpointOk, anchorRun.unrealizedJustifiedCheckpointOk]
    exact UInt64.le_refl _
  | tick _ ticked ih =>
    obtain ⟨same, justified⟩ := Store.onTick_unrealizedJustifiedCheckpoint ticked
    rw [same]
    rcases justified with eq | eq <;> rw [eq]
    · exact ih
    · exact UInt64.le_refl _
  | block previous added ih =>
    obtain ⟨raised, justified⟩ := Store.onBlock_unrealized_epoch_le added
    rcases justified with eq | ⟨root, state, pulled, held, run, pending, eq | eq⟩ <;> rw [eq]
    · exact UInt64.le_trans ih raised
    · exact UInt64.le_trans (processJustificationAndFinalization_currentJustified_mono
        (((previous.block added).ordered anchor).2 held).settled run) pending
    · exact pending
  | attestation _ attested ih =>
    obtain ⟨-, -, -, same, -⟩ := Store.onAttestation_frame attested
    rw [same.justified, same.unrealizedJustified]
    exact ih
  | attesterSlashing _ slashed ih =>
    obtain ⟨-, -, -, same, -⟩ := Store.onAttesterSlashing_frame slashed
    rw [same.justified, same.unrealizedJustified]
    exact ih
  | payloadAttestation _ voted ih =>
    obtain ⟨_, _, rfl⟩ := Store.onPayloadAttestationMessage_onlyPtcVotes voted
    exact ih
  | envelope _ accepted ih =>
    obtain ⟨_, rfl⟩ := Store.onExecutionPayloadEnvelope_changes accepted
    exact ih

/-- A stored unrealized justification is at most the store's unrealized justified checkpoint.

The anchor state must keep the invariant of the state transition. -/
theorem Store.ForwardReachable.unrealizedJustification_epoch_le {store : Store preset}
    (sound : Invariant anchorState)
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (slots : 0 < config.SLOT_DURATION_MS)
    {root : Root} {checkpoint : Checkpoint}
    (found : store.unrealizedJustifications[root]? = some checkpoint) :
    checkpoint.epoch ≤ store.unrealizedJustifiedCheckpoint.epoch := by
  have reachable := forward.reachable
  rcases reachable.unrealizedJustification_origin found with
    ⟨epochEq, -⟩ | ⟨state, pulled, held, run, rfl⟩
  · rw [epochEq]
    exact UInt64.le_trans reachable.anchor_le_finalized (UInt64.le_trans
      (reachable.finalized_le_justified sound)
      (Store.ReachableAt.justified_epoch_le_unrealized sound reachable))
  · obtain ⟨_, known⟩ := reachable.known_of_blockState held
    exact forward.pulledUp_le_unrealized sound positive slots known held run

/-- A voting source of a store is at most its unrealized justified checkpoint.

The anchor state must keep the invariant of the state transition. -/
theorem Store.ForwardReachable.votingSource_epoch_le {store : Store preset}
    (sound : Invariant anchorState)
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (slots : 0 < config.SLOT_DURATION_MS)
    {root : Root} {source : Checkpoint}
    (voted : store.getVotingSource config root = .ok source) :
    source.epoch ≤ store.unrealizedJustifiedCheckpoint.epoch := by
  unfold Store.getVotingSource at voted
  simp only [bind_ok_iff] at voted
  obtain ⟨_, -, _, -, voted⟩ := voted
  split at voted
  · split at voted
    · rename_i checkpoint found
      cases voted
      exact forward.unrealizedJustification_epoch_le sound positive slots found
    · cases voted
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at voted
    obtain ⟨state, found, rfl⟩ := voted
    have held := Store.forkedBlockState_ok_iff.mp found
    obtain ⟨value, rfl⟩ := forward.reachable.blockState_of_fork held
    exact UInt64.le_trans
      (forward.reachable.justified_le_of_blockState sound held)
      (Store.ReachableAt.justified_epoch_le_unrealized sound forward.reachable)

end EthLib.Consensus
