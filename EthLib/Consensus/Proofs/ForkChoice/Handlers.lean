module

public import EthLib.Base.Except
public import EthLib.Consensus.ForkChoice.Handlers
public import EthLib.Consensus.Proofs.DataAvailability.Sampling
public import EthLib.Consensus.Proofs.ForkChoice.Head
public import EthLib.Consensus.Proofs.Time
import EthLib.Consensus.Proofs.Transition.StateTransition

/-!
# Proofs: the handlers of the fork choice

What each handler of the store keeps, changes and checks, from a tick to an inclusion list.

No handler lowers the epoch of the justified or of the finalized checkpoint.

A tick sets the clock to its time.

Every other handler keeps the clock.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-- From a state before the start, a lookahead ends where processing slots to the start ends.

From a state at or after the start, it ends at that state. -/
theorem lookaheadState_eq_ok_iff {config : Config} {checks : SignatureChecks}
    {base state : BeaconState preset fork} {start : Slot} :
    lookaheadState config checks base start = .ok state ↔
      (base.slot < start ∧ processSlots config checks base start = .ok state) ∨
        (start ≤ base.slot ∧ state = base) := by
  by_cases below : base.slot < start
  · simp only [lookaheadState, below, ↓reduceIte, mapError_ok_iff, true_and,
      UInt64.not_le.mpr below, false_and, or_false]
  · simp only [lookaheadState, below, ↓reduceIte, false_and, false_or, UInt64.not_lt.mp below,
      true_and, pure, Except.pure, Except.ok.injEq, eq_comm]

/-- A lookahead state from a state at or before a slot is at that slot. -/
theorem lookaheadState_slot {config : Config} {checks : SignatureChecks}
    {base state : BeaconState preset fork} {start : Slot} (early : base.slot ≤ start)
    (computed : lookaheadState config checks base start = .ok state) : state.slot = start := by
  rcases lookaheadState_eq_ok_iff.mp computed with ⟨-, computed⟩ | ⟨late, rfl⟩
  · exact (processSlots_slot computed).2
  · exact UInt64.le_antisymm early late

/-- Setting the votes at some positions leaves every other position as it was. -/
theorem setPtcVotes_get_of_not_mem {n : Nat} {votes : Vector (Option Bool) n}
    {positions : List (Fin n)} {value : Bool} {position : Fin n} (notMem : position ∉ positions) :
    (setPtcVotes votes positions value)[position] = votes[position] := by
  unfold setPtcVotes
  induction positions generalizing votes with
  | nil => rfl
  | cons p rest ih =>
    rw [List.foldl_cons, ih (fun h => notMem (List.mem_cons_of_mem _ h))]
    have other : p.val ≠ position.val := fun same => notMem (by simp [Fin.ext same])
    simp [Fin.getElem_fin, other]

/-- Setting the votes at some positions puts the value at each of them. -/
theorem setPtcVotes_get_of_mem {n : Nat} {votes : Vector (Option Bool) n}
    {positions : List (Fin n)} {value : Bool} {position : Fin n} (mem : position ∈ positions) :
    (setPtcVotes votes positions value)[position] = some value := by
  induction positions generalizing votes with
  | nil => cases mem
  | cons first rest ih =>
    by_cases later : position ∈ rest
    · exact ih later
    · obtain rfl : position = first := by simpa [later] using mem
      -- No later position writes this one again.
      have step : setPtcVotes votes (position :: rest) value =
          setPtcVotes (votes.set position.val (some value) position.isLt) rest value := rfl
      rw [step, setPtcVotes_get_of_not_mem later]
      simp [Fin.getElem_fin]

/-- The positions of a validator in a committee are the positions that hold it. -/
theorem mem_ptcPositions {committee : PayloadTimelinessCommittee preset}
    {validator : ValidatorIndex} {position : Fin preset.PTC_SIZE.toNat} :
    position ∈ ptcPositions committee validator ↔ committee[position] = validator := by
  simp [ptcPositions]

/-- A slot at the start of its epoch is in a later epoch than any earlier slot. -/
theorem epoch_lt_of_offset_zero {old new : Slot} (lt : old < new)
    (zero : computeSlotsSinceEpochStart preset new = .ok 0) :
    computeEpochAtSlot preset old < computeEpochAtSlot preset new := by
  simp only [computeSlotsSinceEpochStart, computeStartSlotAtEpoch_computeEpochAtSlot, bind,
    Except.bind, pure, Except.pure, Except.ok.injEq] at zero
  have rounded := congrArg UInt64.toNat (epoch_floor_eq_of_sub_eq_zero zero)
  rw [(computeStartSlotAtEpoch_ok_iff.mp
    (computeStartSlotAtEpoch_computeEpochAtSlot (preset := preset) new)).2, computeEpochAtSlot,
    UInt64.toNat_div] at rounded
  have ltNat := UInt64.lt_iff_toNat_lt.mp lt
  -- An epoch of no slots puts every slot at slot zero, below which no slot lies.
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := Nat.pos_of_ne_zero fun empty => by
    rw [empty, Nat.mul_zero] at rounded
    omega
  apply UInt64.lt_iff_toNat_lt.mpr
  simp only [computeEpochAtSlot, UInt64.toNat_div]
  exact (Nat.div_lt_iff_lt_mul positive).mpr (by omega)

/-- A checkpoint stays as it was, or moves to one at a greater epoch. -/
def CheckpointAdvances (before after : Checkpoint) : Prop :=
  after = before ∨ before.epoch < after.epoch

theorem CheckpointAdvances.refl (checkpoint : Checkpoint) :
    CheckpointAdvances checkpoint checkpoint :=
  .inl rfl

theorem CheckpointAdvances.trans {a b c : Checkpoint} (ab : CheckpointAdvances a b)
    (bc : CheckpointAdvances b c) : CheckpointAdvances a c := by
  rcases ab with rfl | ab <;> rcases bc with rfl | bc
  · exact .inl rfl
  · exact .inr bc
  · exact .inr ab
  · exact .inr (UInt64.lt_trans ab bc)

/-- A checkpoint that advances keeps or raises its epoch. -/
theorem CheckpointAdvances.epoch_le {before after : Checkpoint}
    (advances : CheckpointAdvances before after) : before.epoch ≤ after.epoch := by
  rcases advances with rfl | lt
  · exact UInt64.le_refl _
  · exact UInt64.le_of_lt lt

/-- A checkpoint that advances and changes moves to a greater epoch. -/
theorem CheckpointAdvances.epoch_lt {before after : Checkpoint}
    (advances : CheckpointAdvances before after) (changed : before ≠ after) :
    before.epoch < after.epoch :=
  advances.resolve_left (Ne.symm changed)

/-- Taking `new` only when its epoch exceeds that of `old` keeps the larger epoch.

On equal epochs, `old` is kept. -/
theorem Checkpoint.toNat_epoch_ite (old new : Checkpoint) :
    (if old.epoch < new.epoch then new else old).epoch.toNat =
      max old.epoch.toNat new.epoch.toNat := by
  split
  · have := UInt64.lt_iff_toNat_lt.mp ‹_›
    omega
  · have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp ‹_›)
    omega

namespace Store

/-- The justified and finalized checkpoints of one store each advance to those of another. -/
def CheckpointsAdvance (before after : Store preset fork) : Prop :=
  CheckpointAdvances before.justifiedCheckpoint after.justifiedCheckpoint ∧
    CheckpointAdvances before.finalizedCheckpoint after.finalizedCheckpoint

theorem CheckpointsAdvance.refl (store : Store preset fork) : store.CheckpointsAdvance store :=
  ⟨.refl _, .refl _⟩

theorem CheckpointsAdvance.trans {a b c : Store preset fork} (ab : a.CheckpointsAdvance b)
    (bc : b.CheckpointsAdvance c) : a.CheckpointsAdvance c :=
  ⟨ab.1.trans bc.1, ab.2.trans bc.2⟩

variable {config : Config} {store : Store preset fork}

/-- The lookup of the state of a block succeeds exactly when the store holds it. -/
theorem blockState_ok_iff {root : Root} {state : BeaconState preset fork} :
    store.blockState root = .ok state ↔ store.blockStates[root]? = some state := by
  unfold blockState
  cases store.blockStates[root]? <;>
    simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure]

/-- The state of a block at an epoch is its held state, advanced to the epoch start if earlier. -/
theorem blockStateAtEpoch_eq_ok_iff {checks : SignatureChecks} {root : Root} {epoch : Epoch}
    {state : BeaconState preset fork} :
    store.blockStateAtEpoch config checks root epoch = .ok state ↔
      ∃ base start, store.blockStates[root]? = some base ∧
        computeStartSlotAtEpoch preset epoch = .ok start ∧
        lookaheadState config checks base start = .ok state := by
  unfold blockStateAtEpoch
  cases held : store.blockStates[root]? with
  | none =>
    have missing : store.blockState root = .error (.unknownBlockState root) := by
      simp [blockState, held, throw, throwThe, MonadExceptOf.throw]
    simp [missing, bind, Except.bind]
  | some base =>
    rw [blockState_ok_iff.mpr held]
    cases startOk : computeStartSlotAtEpoch preset epoch with
    | error e => simp [bind, Except.bind, Except.mapError]
    | ok start => simp [bind, Except.bind, Except.mapError, lookaheadState]

/-- Replacing the checkpoints is the store with each one taken when its epoch is greater.

Every other field of the store stays. -/
theorem updateCheckpoints_eq (s : Store preset fork) (j f : Checkpoint) :
    s.updateCheckpoints j f = { s with
      justifiedCheckpoint :=
        if s.justifiedCheckpoint.epoch < j.epoch then j else s.justifiedCheckpoint
      finalizedCheckpoint :=
        if s.finalizedCheckpoint.epoch < f.epoch then f else s.finalizedCheckpoint } := by
  unfold Store.updateCheckpoints
  split <;> dsimp only <;> split <;> simp_all

/-- Replacing the unrealized checkpoints is the store with each one taken when its epoch is greater.

Every other field of the store stays. -/
theorem updateUnrealizedCheckpoints_eq (s : Store preset fork) (j f : Checkpoint) :
    s.updateUnrealizedCheckpoints j f = { s with
      unrealizedJustifiedCheckpoint :=
        if s.unrealizedJustifiedCheckpoint.epoch < j.epoch then j
        else s.unrealizedJustifiedCheckpoint
      unrealizedFinalizedCheckpoint :=
        if s.unrealizedFinalizedCheckpoint.epoch < f.epoch then f
        else s.unrealizedFinalizedCheckpoint } := by
  unfold Store.updateUnrealizedCheckpoints
  split <;> dsimp only <;> split <;> simp_all

/-- Replacing the checkpoints keeps each, or moves it to one at a greater epoch. -/
theorem updateCheckpoints_checkpointsAdvance (justified finalized : Checkpoint) :
    store.CheckpointsAdvance (store.updateCheckpoints justified finalized) := by
  rw [updateCheckpoints_eq]
  -- Each checkpoint advances by its own comparison.
  refine ⟨?_, ?_⟩ <;> dsimp only [CheckpointAdvances] <;> split <;> simp_all

/-- Two stores with the same checkpoints advance from one to the other. -/
theorem CheckpointsAdvance.of_eq {a b : Store preset fork}
    (justified : b.justifiedCheckpoint = a.justifiedCheckpoint)
    (finalized : b.finalizedCheckpoint = a.finalizedCheckpoint) : a.CheckpointsAdvance b :=
  ⟨.inl justified, .inl finalized⟩

@[simp] theorem updateCheckpoints_blocks (justified finalized : Checkpoint) :
    (store.updateCheckpoints justified finalized).blocks = store.blocks := by
  rw [updateCheckpoints_eq]

@[simp] theorem updateCheckpoints_blockStates (justified finalized : Checkpoint) :
    (store.updateCheckpoints justified finalized).blockStates = store.blockStates := by
  rw [updateCheckpoints_eq]

/-- Moving the checkpoints keeps the unrealized justifications. -/
@[simp] theorem updateCheckpoints_unrealizedJustifications (justified finalized : Checkpoint) :
    (store.updateCheckpoints justified finalized).unrealizedJustifications =
      store.unrealizedJustifications := by
  rw [updateCheckpoints_eq]

/-- Moving the unrealized checkpoints keeps the unrealized justifications. -/
@[simp] theorem updateUnrealizedCheckpoints_unrealizedJustifications
    (justified finalized : Checkpoint) :
    (store.updateUnrealizedCheckpoints justified finalized).unrealizedJustifications =
      store.unrealizedJustifications := by
  rw [updateUnrealizedCheckpoints_eq]

@[simp] theorem updateUnrealizedCheckpoints_justifiedCheckpoint (justified finalized : Checkpoint) :
    (store.updateUnrealizedCheckpoints justified finalized).justifiedCheckpoint =
      store.justifiedCheckpoint := by
  rw [updateUnrealizedCheckpoints_eq]

@[simp] theorem updateUnrealizedCheckpoints_finalizedCheckpoint (justified finalized : Checkpoint) :
    (store.updateUnrealizedCheckpoints justified finalized).finalizedCheckpoint =
      store.finalizedCheckpoint := by
  rw [updateUnrealizedCheckpoints_eq]

@[simp] theorem updateUnrealizedCheckpoints_blocks (justified finalized : Checkpoint) :
    (store.updateUnrealizedCheckpoints justified finalized).blocks = store.blocks := by
  rw [updateUnrealizedCheckpoints_eq]

@[simp] theorem updateUnrealizedCheckpoints_blockStates (justified finalized : Checkpoint) :
    (store.updateUnrealizedCheckpoints justified finalized).blockStates = store.blockStates := by
  rw [updateUnrealizedCheckpoints_eq]

/-- Updating the unrealized checkpoints keeps the time. -/
@[simp] theorem updateUnrealizedCheckpoints_timeMs (justified finalized : Checkpoint) :
    (store.updateUnrealizedCheckpoints justified finalized).timeMs = store.timeMs := by
  rw [updateUnrealizedCheckpoints_eq]

/-- Updating the unrealized checkpoints keeps the time of genesis. -/
@[simp] theorem updateUnrealizedCheckpoints_genesisTimeMs (justified finalized : Checkpoint) :
    (store.updateUnrealizedCheckpoints justified finalized).genesisTimeMs =
      store.genesisTimeMs := by
  rw [updateUnrealizedCheckpoints_eq]

@[simp] theorem updateCheckpoints_timeMs (justified finalized : Checkpoint) :
    (store.updateCheckpoints justified finalized).timeMs = store.timeMs := by
  rw [updateCheckpoints_eq]

@[simp] theorem updateCheckpoints_genesisTimeMs (justified finalized : Checkpoint) :
    (store.updateCheckpoints justified finalized).genesisTimeMs = store.genesisTimeMs := by
  rw [updateCheckpoints_eq]

/-- Two stores with one clock: the same time and the same time of genesis. -/
def SameClock (store after : Store preset fork) : Prop :=
  after.timeMs = store.timeMs ∧ after.genesisTimeMs = store.genesisTimeMs

/-- A store has the clock of itself. -/
theorem SameClock.refl (store : Store preset fork) : SameClock store store := ⟨rfl, rfl⟩

/-- One clock passes from store to store. -/
theorem SameClock.trans {a b c : Store preset fork} (ab : SameClock a b)
    (bc : SameClock b c) : SameClock a c := ⟨bc.1.trans ab.1, bc.2.trans ab.2⟩

/-- Two stores with one clock are at the same slot. -/
theorem SameClock.getCurrentSlot {after : Store preset fork} (same : SameClock store after) :
    after.getCurrentSlot config = store.getCurrentSlot config := by
  unfold Store.getCurrentSlot
  rw [same.1, same.2]

/-- Two stores with the same four checkpoints: justified, finalized and their unrealized ones. -/
def SameCheckpoints (store after : Store preset fork) : Prop :=
  after.justifiedCheckpoint = store.justifiedCheckpoint ∧
    after.finalizedCheckpoint = store.finalizedCheckpoint ∧
    after.unrealizedJustifiedCheckpoint = store.unrealizedJustifiedCheckpoint ∧
    after.unrealizedFinalizedCheckpoint = store.unrealizedFinalizedCheckpoint

/-- A store has the checkpoints of itself. -/
theorem SameCheckpoints.refl (store : Store preset fork) : SameCheckpoints store store :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Two stores with the same checkpoints have the same justified checkpoint. -/
theorem SameCheckpoints.justified {after : Store preset fork}
    (same : SameCheckpoints store after) :
    after.justifiedCheckpoint = store.justifiedCheckpoint := same.1

/-- Two stores with the same checkpoints have the same finalized checkpoint. -/
theorem SameCheckpoints.finalized {after : Store preset fork}
    (same : SameCheckpoints store after) :
    after.finalizedCheckpoint = store.finalizedCheckpoint := same.2.1

/-- Two stores with the same checkpoints have the same unrealized justified checkpoint. -/
theorem SameCheckpoints.unrealizedJustified {after : Store preset fork}
    (same : SameCheckpoints store after) :
    after.unrealizedJustifiedCheckpoint = store.unrealizedJustifiedCheckpoint := same.2.2.1

/-- Two stores with the same checkpoints have the same unrealized finalized checkpoint. -/
theorem SameCheckpoints.unrealizedFinalized {after : Store preset fork}
    (same : SameCheckpoints store after) :
    after.unrealizedFinalizedCheckpoint = store.unrealizedFinalizedCheckpoint := same.2.2.2

/-- The tip pulled up to the end of its epoch lowers neither epoch, and keeps the blocks.

It also keeps the clock. -/
theorem computePulledUpTip_frame {root : Root} {after : Store preset fork}
    (pulled : store.computePulledUpTip config root = .ok after) :
    store.CheckpointsAdvance after ∧ after.blocks = store.blocks ∧
      after.blockStates = store.blockStates ∧
      SameClock store after ∧ ∃ state counted, store.blockStates[root]? = some state ∧
        -- It runs justification and finalization on the held state of the tip.
        processJustificationAndFinalization state = .ok counted ∧ ∃ moved : Store preset fork,
          -- The result updates the unrealized checkpoints of the store.
          (moved = store.updateUnrealizedCheckpoints counted.currentJustifiedCheckpoint
              counted.finalizedCheckpoint ∨
            -- It may also update the realized checkpoints with that result.
            moved = (store.updateUnrealizedCheckpoints counted.currentJustifiedCheckpoint
              counted.finalizedCheckpoint).updateCheckpoints counted.currentJustifiedCheckpoint
                counted.finalizedCheckpoint) ∧
          -- The tip's unrealized justification becomes that result's current justified checkpoint.
          SameCheckpoints moved after ∧ after.unrealizedJustifications =
            store.unrealizedJustifications.insert root counted.currentJustifiedCheckpoint := by
  unfold computePulledUpTip at pulled
  simp only [bind_ok_iff] at pulled
  obtain ⟨state, found, counted, countedOk, block, -, epoch, -, pulled⟩ := pulled
  have origin : store.blockStates[root]? = some state ∧
      processJustificationAndFinalization state = .ok counted :=
    ⟨blockState_ok_iff.mp found, mapError_ok_iff.mp countedOk⟩
  split at pulled <;> simp only [pure, Except.pure, Except.ok.injEq] at pulled <;> subst pulled
  · refine ⟨(CheckpointsAdvance.of_eq (by simp) (by simp)).trans
        (updateCheckpoints_checkpointsAdvance _ _), by simp, by simp, ⟨by simp, by simp⟩, state,
      counted, origin.1, origin.2, _, .inr rfl, ?_⟩
    simp [SameCheckpoints, updateCheckpoints_eq, updateUnrealizedCheckpoints_eq]
  · refine ⟨CheckpointsAdvance.of_eq (by simp) (by simp), by simp, by simp,
      ⟨by simp, by simp⟩, state, counted, origin.1, origin.2, _, .inl rfl, ?_⟩
    simp [SameCheckpoints, updateUnrealizedCheckpoints_eq]

/-- A tick within a slot sets the clock to its time, keeps the blocks and lowers no epoch.

Its four checkpoints are those of the store, or those with the unrealized checkpoints realized.

It keeps the unrealized justifications. -/
theorem onTickPerSlot_frame {timeMs : UInt64} {after : Store preset fork}
    (ticked : store.onTickPerSlot config timeMs = .ok after) :
    after.timeMs = timeMs ∧ after.genesisTimeMs = store.genesisTimeMs ∧
      store.CheckpointsAdvance after ∧
      after.blocks = store.blocks ∧ after.blockStates = store.blockStates ∧
      ∃ moved : Store preset fork, (moved = store ∨ moved = store.updateCheckpoints
          store.unrealizedJustifiedCheckpoint store.unrealizedFinalizedCheckpoint) ∧
        SameCheckpoints moved after ∧
        after.unrealizedJustifications = store.unrealizedJustifications := by
  unfold onTickPerSlot at ticked
  simp only [bind_ok_iff] at ticked
  obtain ⟨previous, -, current, -, ticked⟩ := ticked
  split at ticked <;>
    · obtain ⟨_, _, ticked⟩ := ticked
      split at ticked
      · simp only [pure, Except.pure, Except.ok.injEq] at ticked
        subst ticked
        refine ⟨by simp, by simp, ?_, by simp, by simp, _, .inr rfl, ?_⟩
        · exact (CheckpointsAdvance.of_eq (by rfl) (by rfl)).trans
            (updateCheckpoints_checkpointsAdvance _ _)
        · simp [SameCheckpoints, updateCheckpoints_eq]
      · simp only [pure, Except.pure, Except.ok.injEq] at ticked
        subst ticked
        exact ⟨rfl, rfl, CheckpointsAdvance.of_eq (by rfl) (by rfl), rfl, rfl, _, .inl rfl,
          .refl _, rfl⟩

/-- With a current slot, the count is the slot less the current slot, or zero past it. -/
theorem slotsUntil_of_ok {slot current : Slot}
    (clock : store.getCurrentSlot config = .ok current) :
    store.slotsUntil config slot = slot.toNat - current.toNat := by
  simp [slotsUntil, clock]

/-- With no current slot, the count is zero. -/
theorem slotsUntil_of_error {slot : Slot} {error : ForkChoiceError}
    (clock : store.getCurrentSlot config = .error error) :
    store.slotsUntil config slot = 0 := by
  simp [slotsUntil, clock]

/-- The catch-up loop keeps every property of a store that each tick within a slot keeps. -/
theorem tickToSlot_preserves {P : Store preset fork → Prop} {tickSlot : Slot}
    {start after : Store preset fork}
    (tick : ∀ {s s' : Store preset fork} {timeMs : UInt64}, P s →
      s.onTickPerSlot config timeMs = .ok s' → P s')
    (holds : P start) (caught : tickToSlot config start tickSlot = .ok after) : P after := by
  induction start using tickToSlot.induct config tickSlot with
  | _ start ih =>
    rw [tickToSlot.eq_1] at caught
    simp only [bind_ok_iff] at caught
    obtain ⟨current, -, caught⟩ := caught
    split at caught
    · simp only [bind_ok_iff] at caught
      obtain ⟨next, -, nextTimeMs, -, ticked, ticking, caught⟩ := caught
      split at caught
      · exact ih ticked ‹_› (tick holds ticking) caught
      · cases caught
    · simp only [pure, Except.pure, Except.ok.injEq] at caught
      subst caught
      exact holds

/-- The catch-up loop keeps the time of genesis and the blocks, and lowers no epoch. -/
theorem tickToSlot_frame {tickSlot : Slot} {start after : Store preset fork}
    (caught : tickToSlot config start tickSlot = .ok after) :
    after.genesisTimeMs = start.genesisTimeMs ∧ start.CheckpointsAdvance after ∧
      after.blocks = start.blocks ∧ after.blockStates = start.blockStates :=
  tickToSlot_preserves (P := fun s => s.genesisTimeMs = start.genesisTimeMs ∧
      start.CheckpointsAdvance s ∧ s.blocks = start.blocks ∧ s.blockStates = start.blockStates)
    (fun ⟨g, le, b, bs⟩ tick => by
      obtain ⟨-, g', le', b', bs', -⟩ := onTickPerSlot_frame tick
      exact ⟨g'.trans g, le.trans le', b'.trans b, bs'.trans bs⟩)
    ⟨rfl, CheckpointsAdvance.refl _, rfl, rfl⟩ caught

/-- A tick catches up to the slot of its time, then ticks once within that slot. -/
theorem onTick_ok {timeMs : UInt64} {after : Store preset fork}
    (ticked : store.onTick config timeMs = .ok after) :
    ∃ tickSlot caught,
      (computeSlotAtTimeMs config store.genesisTimeMs timeMs).mapError ForkChoiceError.arith =
        .ok tickSlot ∧
        tickToSlot config store tickSlot = .ok caught ∧
        caught.onTickPerSlot config timeMs = .ok after := by
  unfold onTick at ticked
  simp only [bind_ok_iff] at ticked
  obtain ⟨tickSlot, tickOk, caught, caughtUp, ticked⟩ := ticked
  exact ⟨tickSlot, caught, tickOk, caughtUp, ticked⟩

/-- A tick sets the clock to its time, keeps the blocks and lowers no epoch. -/
theorem onTick_frame {timeMs : UInt64} {after : Store preset fork}
    (ticked : store.onTick config timeMs = .ok after) :
    after.timeMs = timeMs ∧ store.CheckpointsAdvance after ∧
      after.blocks = store.blocks ∧ after.blockStates = store.blockStates := by
  obtain ⟨_, caught, -, caughtUp, ticked⟩ := onTick_ok ticked
  obtain ⟨-, le, b, bs⟩ := tickToSlot_frame caughtUp
  obtain ⟨time, -, le', b', bs', -⟩ := onTickPerSlot_frame ticked
  exact ⟨time, le.trans le', b'.trans b, bs'.trans bs⟩

/-- After a tick, the current slot is the slot of the time of the tick. -/
theorem getCurrentSlot_onTick {timeMs : UInt64} {after : Store preset fork}
    (ticked : store.onTick config timeMs = .ok after) :
    after.getCurrentSlot config =
      (computeSlotAtTimeMs config store.genesisTimeMs timeMs).mapError .arith := by
  obtain ⟨_, caught, -, caughtUp, ticked⟩ := onTick_ok ticked
  unfold Store.getCurrentSlot
  rw [(onTickPerSlot_frame ticked).1, (onTickPerSlot_frame ticked).2.1,
    (tickToSlot_frame caughtUp).1]

/-- A tick within a slot fails only on an arithmetic error, never as a stalled clock. -/
theorem onTickPerSlot_ne_tickNotAdvancing {timeMs : UInt64} {slot : Slot} :
    store.onTickPerSlot config timeMs ≠ .error (.tickNotAdvancing slot) := by
  intro stalled
  unfold onTickPerSlot getCurrentSlot at stalled
  cases a : computeSlotAtTimeMs config store.genesisTimeMs store.timeMs with
  | error e => simp [a, Except.mapError, bind, Except.bind] at stalled
  | ok previous =>
    cases b : computeSlotAtTimeMs config store.genesisTimeMs timeMs with
    | error e => simp [a, b, Except.mapError, bind, Except.bind] at stalled
    | ok current =>
      cases c : computeSlotsSinceEpochStart preset current with
      | error e => simp [a, b, c, Except.mapError, bind, Except.bind] at stalled
      | ok since =>
        simp only [a, b, c, Except.mapError, bind, Except.bind] at stalled
        split at stalled <;> simp only [pure, Except.pure, reduceCtorEq] at stalled

/-- A slot that the clock reads implies a slot duration above zero. -/
theorem slotDuration_pos {slot : Slot} (current : store.getCurrentSlot config = .ok slot) :
    0 < config.SLOT_DURATION_MS :=
  (Store.getCurrentSlot_ok_iff.mp current).2.1

/-- The catch-up loop never stalls: each tick moves the clock to the next slot. -/
theorem tickToSlot_ne_tickNotAdvancing {tickSlot slot : Slot} (start : Store preset fork) :
    tickToSlot config start tickSlot ≠ .error (.tickNotAdvancing slot) := by
  induction start using tickToSlot.induct config tickSlot with
  | _ start ih =>
    intro stalled
    rw [tickToSlot.eq_1] at stalled
    cases current : start.getCurrentSlot config with
    | error e =>
      simp only [current, bind, Except.bind, Except.error.injEq] at stalled
      subst stalled
      unfold getCurrentSlot at current
      cases h : computeSlotAtTimeMs config start.genesisTimeMs start.timeMs <;>
        simp [h, Except.mapError] at current
    | ok c =>
      simp only [current, bind, Except.bind] at stalled
      split at stalled
      · rename_i lt
        cases n : addChecked c 1 with
        | error e => simp [n, Except.mapError] at stalled
        | ok next =>
          cases t : computeTimeAtSlotMs config start.genesisTimeMs next with
          | error e => simp [n, t, Except.mapError] at stalled
          | ok nextTime =>
            cases tick : start.onTickPerSlot config nextTime with
            | error e =>
              simp only [n, t, tick, Except.mapError] at stalled
              exact onTickPerSlot_ne_tickNotAdvancing (by rw [tick, stalled])
            | ok ticked =>
              simp only [n, t, tick, Except.mapError] at stalled
              split at stalled
              · exact ih ticked ‹_› stalled
              · rename_i notCloser
                apply notCloser
                obtain ⟨time, genesis, -⟩ := onTickPerSlot_frame tick
                have slot : ticked.getCurrentSlot config = .ok next := by
                  unfold getCurrentSlot
                  rw [time, genesis,
                    computeSlotAtTimeMs_computeTimeAtSlotMs (slotDuration_pos current) t]
                  rfl
                obtain ⟨-, nextValue⟩ := addChecked_ok_iff.mp n
                rw [slotsUntil_of_ok slot, slotsUntil_of_ok current]
                have := UInt64.lt_iff_toNat_lt.mp lt
                simp only [UInt64.toNat_one] at nextValue
                omega
      · simp [pure, Except.pure] at stalled

/-- Storing the state of a target keeps the checkpoints, the blocks, their states and the clock.

It keeps the unrealized justifications too. -/
theorem storeTargetCheckpointState_frame {checks : SignatureChecks} {target : Checkpoint}
    {after : Store preset fork}
    (stored : store.storeTargetCheckpointState config checks target = .ok after) :
    store.CheckpointsAdvance after ∧ after.blocks = store.blocks ∧
      after.blockStates = store.blockStates ∧
      SameClock store after ∧ SameCheckpoints store after ∧
      after.unrealizedJustifications = store.unrealizedJustifications := by
  unfold storeTargetCheckpointState at stored
  split at stored
  · simp only [pure, Except.pure, Except.ok.injEq] at stored
    subst stored
    exact ⟨CheckpointsAdvance.refl _, rfl, rfl, .refl _, .refl _, rfl⟩
  · simp only [bind_ok_iff] at stored
    obtain ⟨_, _, stored⟩ := stored
    simp only [pure, Except.pure, Except.ok.injEq] at stored
    subst stored
    exact ⟨CheckpointsAdvance.of_eq (by rfl) (by rfl), rfl, rfl, ⟨rfl, rfl⟩, .refl _, rfl⟩

/-- An attestation keeps the checkpoints, the blocks and their states.

It keeps the unrealized justifications too. -/
theorem onAttestation_frame {checks : SignatureChecks} {attestation : Attestation preset fork}
    {isFromBlock : Bool} {after : Store preset fork}
    (attested : store.onAttestation config checks attestation isFromBlock = .ok after) :
    store.CheckpointsAdvance after ∧ after.blocks = store.blocks ∧
      after.blockStates = store.blockStates ∧
      SameCheckpoints store after ∧
      after.unrealizedJustifications = store.unrealizedJustifications := by
  unfold onAttestation at attested
  simp only [bind_ok_iff] at attested
  obtain ⟨_, _, stored, storing, _, _, _, _, _, _, valid, _, attested⟩ := attested
  obtain ⟨le, b, bs, -, checkpoints⟩ := storeTargetCheckpointState_frame storing
  split at attested
  · simp only [pure, Except.pure, Except.ok.injEq] at attested
    subst attested
    exact ⟨le, b, bs, checkpoints⟩
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at attested

/-- An attester slashing keeps the checkpoints, the blocks and their states.

It keeps the unrealized justifications too. -/
theorem onAttesterSlashing_frame {checks : SignatureChecks}
    {slashing : AttesterSlashing preset fork} {after : Store preset fork}
    (slashed : store.onAttesterSlashing config checks slashing = .ok after) :
    store.CheckpointsAdvance after ∧ after.blocks = store.blocks ∧
      after.blockStates = store.blockStates ∧
      SameCheckpoints store after ∧
      after.unrealizedJustifications = store.unrealizedJustifications := by
  unfold onAttesterSlashing at slashed
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at slashed
  obtain ⟨_, _, slashed⟩ := slashed
  subst slashed
  exact ⟨CheckpointsAdvance.of_eq (by rfl) (by rfl), rfl, rfl, .refl _, rfl⟩

/-- An attestation keeps the clock. -/
theorem onAttestation_sameClock {checks : SignatureChecks} {attestation : Attestation preset fork}
    {isFromBlock : Bool} {after : Store preset fork}
    (attested : store.onAttestation config checks attestation isFromBlock = .ok after) :
    SameClock store after := by
  unfold onAttestation at attested
  simp only [bind_ok_iff] at attested
  obtain ⟨_, _, stored, storing, _, _, _, _, _, _, valid, _, attested⟩ := attested
  have first := (storeTargetCheckpointState_frame storing).2.2.2.1
  split at attested
  · simp only [pure, Except.pure, Except.ok.injEq] at attested
    subst attested
    exact first
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at attested

/-- An attester slashing keeps the clock. -/
theorem onAttesterSlashing_sameClock {checks : SignatureChecks}
    {slashing : AttesterSlashing preset fork} {after : Store preset fork}
    (slashed : store.onAttesterSlashing config checks slashing = .ok after) :
    SameClock store after := by
  unfold onAttesterSlashing at slashed
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at slashed
  obtain ⟨_, _, slashed⟩ := slashed
  subst slashed
  exact ⟨rfl, rfl⟩

/-- Adding indices one at a time, each only when missing, keeps the known ones and adds the rest. -/
private theorem mem_foldl_addMissing {i : ValidatorIndex} :
    ∀ (indices known : List ValidatorIndex),
      i ∈ indices.foldl (fun known j => if known.contains j then known else known ++ [j]) known ↔
        i ∈ known ∨ i ∈ indices
  | [], known => by simp
  | j :: indices, known => by
    rw [List.foldl_cons, mem_foldl_addMissing indices]
    by_cases found : j ∈ known <;> simp [found] <;> grind

/-- After a slashing a validator equivocates exactly when it did, or is in both attestations. -/
theorem mem_addEquivocators {slashing : AttesterSlashing preset fork} {i : ValidatorIndex} :
    i ∈ (store.addEquivocators slashing).equivocatingIndices ↔
      i ∈ store.equivocatingIndices ∨ (i ∈ slashing.attestation1.attestingIndices.data ∧
        i ∈ slashing.attestation2.attestingIndices.data) := by
  simp only [addEquivocators]
  rw [mem_foldl_addMissing]
  simp

/-- A slashing lists no equivocator twice when the store listed none twice. -/
theorem nodup_addEquivocators {slashing : AttesterSlashing preset fork}
    (nodup : store.equivocatingIndices.Nodup) :
    (store.addEquivocators slashing).equivocatingIndices.Nodup := by
  simp only [addEquivocators]
  -- Each index is added only when missing, so no step adds a repeat.
  refine List.foldlRecOn (motive := List.Nodup) _ _ nodup ?_
  intro known held j _
  by_cases found : j ∈ known
  · simpa [found] using held
  · simpa [found, List.nodup_append] using ⟨held, fun a mem same => found (same ▸ mem)⟩

/-- An attester slashing passes exactly when its votes are slashable together and both are valid.

Each attestation is checked in the state of the justified block.

The store then adds the validators in both attestations to the equivocators. -/
theorem onAttesterSlashing_eq_ok_iff {checks : SignatureChecks}
    {slashing : AttesterSlashing preset fork} {after : Store preset fork} :
    store.onAttesterSlashing config checks slashing = .ok after ↔
      isSlashableAttestationData slashing.attestation1.data slashing.attestation2.data = true ∧
      (∃ state, store.blockState store.justifiedCheckpoint.root = .ok state ∧
        isValidIndexedAttestation config checks state slashing.attestation1 = .ok true ∧
        isValidIndexedAttestation config checks state slashing.attestation2 = .ok true) ∧
      after = store.addEquivocators slashing := by
  unfold onAttesterSlashing validateOnAttesterSlashing
  cases slashable : isSlashableAttestationData slashing.attestation1.data
    slashing.attestation2.data <;>
    simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]
  cases found : store.blockState store.justifiedCheckpoint.root with
  | error _ => simp
  | ok state =>
    simp only [Except.ok.injEq, exists_eq_left']
    cases first : isValidIndexedAttestation config checks state slashing.attestation1 with
    | error _ => simp [Except.mapError]
    | ok b =>
      cases b <;> simp [Except.mapError]
      cases second : isValidIndexedAttestation config checks state slashing.attestation2 with
      | error _ => simp
      | ok b => cases b <;> simp [eq_comm]

/-- After an attester slashing a validator equivocates exactly when it did, or is in both votes. -/
theorem mem_equivocatingIndices_of_onAttesterSlashing {checks : SignatureChecks}
    {slashing : AttesterSlashing preset fork} {after : Store preset fork} {i : ValidatorIndex}
    (slashed : store.onAttesterSlashing config checks slashing = .ok after) :
    i ∈ after.equivocatingIndices ↔
      i ∈ store.equivocatingIndices ∨ (i ∈ slashing.attestation1.attestingIndices.data ∧
        i ∈ slashing.attestation2.attestingIndices.data) := by
  rw [(onAttesterSlashing_eq_ok_iff.mp slashed).2.2]
  exact mem_addEquivocators

/-- Recording the timeliness of a block changes only the timeliness, and keeps the clock.

It keeps the checkpoints and the unrealized justifications too. -/
theorem recordBlockTimeliness_frame {root : Root} {after : Store preset fork}
    (recorded : store.recordBlockTimeliness config root = .ok after) :
    store.CheckpointsAdvance after ∧ after.blocks = store.blocks ∧
      after.blockStates = store.blockStates ∧
      SameClock store after ∧ SameCheckpoints store after ∧
      after.unrealizedJustifications = store.unrealizedJustifications := by
  unfold recordBlockTimeliness at recorded
  simp only [bind_ok_iff, pure, Except.pure] at recorded
  obtain ⟨_, _, _, _, _, _, _, _, recorded⟩ := recorded
  split at recorded
  · simp only [bind_ok_iff, Except.ok.injEq] at recorded
    obtain ⟨_, _, rfl⟩ := recorded
    exact ⟨CheckpointsAdvance.of_eq (by rfl) (by rfl), rfl, rfl, ⟨rfl, rfl⟩, .refl _, rfl⟩
  · cases recorded
    exact ⟨CheckpointsAdvance.of_eq (by rfl) (by rfl), rfl, rfl, ⟨rfl, rfl⟩, .refl _, rfl⟩

/-- From Gloas a recorded block also gets whether it came before the payload committee's deadline.

That holds when the clock is in the block's slot, before the deadline of those votes. -/
theorem recordBlockTimeliness_ptc {root : Root} {after : Store preset fork}
    (gloas : .glamsterdam ≤ fork)
    (recorded : store.recordBlockTimeliness config root = .ok after) :
    ∃ block current time deadline, store.blocks[root]? = some block ∧
      store.getCurrentSlot config = .ok current ∧ store.getTimeIntoSlotMs config = .ok time ∧
      getPayloadAttestationDueMs config = .ok deadline ∧
      (after.ptcTimeliness gloas)[root]? =
        some (decide (current = block.slot ∧ time < deadline)) := by
  unfold recordBlockTimeliness at recorded
  simp only [bind_ok_iff, pure, Except.pure] at recorded
  obtain ⟨block, found, time, timeOk, _, _, current, currentOk, recorded⟩ := recorded
  simp only [gloas, ↓reduceDIte, bind_ok_iff, Except.ok.injEq, mapError_ok_iff] at recorded
  obtain ⟨deadline, deadlineOk, rfl⟩ := recorded
  exact ⟨block, current, time, deadline, block_ok_iff.mp found, currentOk, timeOk, deadlineOk,
    by simp⟩

/-- Updating the boost changes only the boosted root, and keeps the clock.

It keeps the checkpoints and the unrealized justifications too. -/
theorem updateProposerBoostRoot_frame {head root : Root} {after : Store preset fork}
    (updated : store.updateProposerBoostRoot config head root = .ok after) :
    store.CheckpointsAdvance after ∧ after.blocks = store.blocks ∧
      after.blockStates = store.blockStates ∧
      SameClock store after ∧ SameCheckpoints store after ∧
      after.unrealizedJustifications = store.unrealizedJustifications := by
  unfold updateProposerBoostRoot at updated
  split at updated
  rotate_left
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at updated
  simp only [bind_ok_iff, pure_bind] at updated
  obtain ⟨_, _, _, _, _, _, updated⟩ := updated
  split at updated <;> simp only [pure, Except.pure, Except.ok.injEq] at updated <;>
    subst updated <;>
    exact ⟨CheckpointsAdvance.of_eq (by rfl) (by rfl), rfl, rfl, ⟨rfl, rfl⟩, .refl _, rfl⟩

/-- The store changes at most in its two vote maps of the payload committee. -/
def OnlyPtcVotes (before after : Store preset fork) : Prop :=
  ∃ timeliness availability, after = { before with
    payloadTimelinessVote := timeliness, payloadDataAvailabilityVote := availability }

theorem OnlyPtcVotes.refl (store : Store preset fork) : OnlyPtcVotes store store :=
  ⟨store.payloadTimelinessVote, store.payloadDataAvailabilityVote, rfl⟩

theorem OnlyPtcVotes.trans {a b c : Store preset fork} (ab : OnlyPtcVotes a b)
    (bc : OnlyPtcVotes b c) : OnlyPtcVotes a c := by
  obtain ⟨_, _, rfl⟩ := ab
  obtain ⟨t, v, rfl⟩ := bc
  exact ⟨t, v, rfl⟩

/-- A store that changes only in its votes keeps its checkpoints, blocks and states. -/
theorem OnlyPtcVotes.frame {a b : Store preset fork} (only : OnlyPtcVotes a b) :
    a.CheckpointsAdvance b ∧ b.blocks = a.blocks ∧ b.blockStates = a.blockStates := by
  obtain ⟨_, _, rfl⟩ := only
  exact ⟨CheckpointsAdvance.refl _, rfl, rfl⟩

/-- Recording the votes of a payload vote changes only the vote maps. -/
theorem recordPtcVotes_onlyPtcVotes {gloas : .glamsterdam ≤ fork}
    {data : PayloadAttestationData} {positions : List (Fin preset.PTC_SIZE.toNat)}
    {after : Store preset fork}
    (recorded : store.recordPtcVotes gloas data positions = .ok after) :
    OnlyPtcVotes store after := by
  unfold recordPtcVotes at recorded
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at recorded
  obtain ⟨_, _, _, _, rfl⟩ := recorded
  exact ⟨_, _, rfl⟩

/-- A vote of the payload committee changes only the vote maps. -/
theorem onPayloadAttestationMessage_onlyPtcVotes {checks : SignatureChecks}
    {gloas : .glamsterdam ≤ fork} {message : PayloadAttestationMessage} {isFromBlock : Bool}
    {after : Store preset fork}
    (accepted : store.onPayloadAttestationMessage config checks gloas message isFromBlock =
      .ok after) :
    OnlyPtcVotes store after := by
  unfold onPayloadAttestationMessage at accepted
  simp only [bind_ok_iff] at accepted
  obtain ⟨_, _, accepted⟩ := accepted
  split at accepted
  · simp only [pure, Except.pure, Except.ok.injEq] at accepted
    subst accepted
    exact .refl _
  · simp only [bind_ok_iff] at accepted
    obtain ⟨_, _, _, _, accepted⟩ := accepted
    -- Both kinds of vote end with the same record of the votes.
    cases isFromBlock
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok_iff] at accepted
      obtain ⟨_, -, accepted⟩ := accepted
      exact recordPtcVotes_onlyPtcVotes accepted
    · exact recordPtcVotes_onlyPtcVotes (by simpa using accepted)

/-- From Gloas, a vote of the payload committee keeps the clock. -/
theorem onPayloadAttestationMessage_sameClock {checks : SignatureChecks}
    {gloas : .glamsterdam ≤ fork} {message : PayloadAttestationMessage} {isFromBlock : Bool}
    {after : Store preset fork}
    (accepted : store.onPayloadAttestationMessage config checks gloas message isFromBlock =
      .ok after) :
    SameClock store after := by
  obtain ⟨_, _, rfl⟩ := onPayloadAttestationMessage_onlyPtcVotes accepted
  exact ⟨rfl, rfl⟩

/-- The votes of the payload committee that a block carries change only the vote maps. -/
theorem notifyPtcMessages_onlyPtcVotes {checks : SignatureChecks}
    {gloas : .glamsterdam ≤ fork} {state : BeaconState preset fork}
    {attestations : List (PayloadAttestation preset)} {after : Store preset fork}
    (notified : store.notifyPtcMessages config checks gloas state attestations = .ok after) :
    OnlyPtcVotes store after := by
  unfold notifyPtcMessages at notified
  split at notified
  · simp only [pure, Except.pure, Except.ok.injEq] at notified
    subst notified
    exact .refl _
  · refine foldlM_ok_invariant (OnlyPtcVotes store) (fun other attestation next held step => ?_)
      (.refl _) notified
    simp only [bind_ok_iff] at step
    obtain ⟨_, _, step⟩ := step
    exact foldlM_ok_invariant (OnlyPtcVotes store) (fun _ _ _ held step =>
      held.trans (onPayloadAttestationMessage_onlyPtcVotes step)) held step

/-- The votes of the payload committee on a new block change only the vote maps. -/
theorem recordBlockPtcVotes_onlyPtcVotes {checks : SignatureChecks}
    {signed : SignedBeaconBlock preset fork} {blockRoot : Root}
    {state : BeaconState preset fork} {after : Store preset fork}
    (recorded : store.recordBlockPtcVotes config checks signed blockRoot state = .ok after) :
    OnlyPtcVotes store after := by
  unfold recordBlockPtcVotes at recorded
  split at recorded
  · dsimp only at recorded
    exact (OnlyPtcVotes.trans ⟨_, _, rfl⟩ (notifyPtcMessages_onlyPtcVotes recorded))
  · simp only [pure, Except.pure, Except.ok.injEq] at recorded
    subst recorded
    exact .refl _

/-- Before Gloas a block holds its own payload, and the check of its parent's payload passes. -/
theorem validateParentPayload_of_lt {block : BeaconBlock preset fork}
    (before : fork < .glamsterdam) : store.validateParentPayload block = .ok () := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  simp [validateParentPayload, later, pure, Except.pure]

/-- From Gloas the check passes exactly when the store holds the parent.

A block that builds on the payload of its parent must also find that payload verified. -/
theorem validateParentPayload_ok_iff {block : BeaconBlock preset fork}
    (gloas : .glamsterdam ≤ fork) :
    store.validateParentPayload block = .ok () ↔
      ∃ parent, store.blocks[block.parentRoot]? = some parent ∧
        (parentPayloadStatus block parent = .full →
          store.isPayloadVerified gloas block.parentRoot = true) := by
  unfold validateParentPayload isParentNodeFull getParentPayloadStatus
  cases found : store.blocks[block.parentRoot]? with
  | none =>
    simp [gloas, Store.block, found, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  | some parent =>
    cases verified : store.isPayloadVerified gloas block.parentRoot <;>
      by_cases full : parentPayloadStatus block parent = .full <;>
      simp [gloas, Store.block, found, verified, full, bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw]

/-- A new block that passes the checks has a known parent, and its data is available.

From Gloas the payload of its parent passed its check.

Its state is the one that the state transition computes from the parent's. -/
theorem validateOnBlock_ok {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    {blockRoot : Root} {state : BeaconState preset fork}
    (valid : store.validateOnBlock config checks sources signed blockRoot = .ok state) :
    ∃ pre, store.blockStates[signed.message.parentRoot]? = some pre ∧
      store.validateParentPayload signed.message = .ok () ∧
      validateDataAvailability config sources signed.message blockRoot = .ok () ∧
      stateTransition config checks sources.engine pre signed true = .ok state := by
  unfold validateOnBlock at valid
  dsimp only at valid
  cases found : store.blockStates[signed.message.parentRoot]? with
  | none =>
    simp [blockState, found, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at valid
  | some pre =>
    simp only [blockState, found, bind_ok_iff] at valid
    obtain ⟨a, ha, checked, parent, _, _, valid⟩ := valid
    cases checked
    refine ⟨pre, rfl, parent, ?_⟩
    simp only [pure, Except.pure, Except.ok.injEq] at ha
    subst ha
    split at valid
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at valid
    simp only [bind_ok_iff] at valid
    obtain ⟨_, _, valid⟩ := valid
    split at valid
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at valid
    simp only [bind_ok_iff] at valid
    obtain ⟨_, _, valid⟩ := valid
    split at valid
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at valid
    simp only [bind_ok_iff] at valid
    obtain ⟨_, available, after, transition, valid⟩ := valid
    -- The merge check returns the state of the transition, or fails.
    have same : after = state := by
      split at valid
      · split at valid
        · simp only [bind_ok_iff] at valid
          obtain ⟨_, _, valid⟩ := valid
          simpa [pure, Except.pure] using valid
        · simpa [pure, Except.pure] using valid
      · simpa [pure, Except.pure] using valid
    subst same
    exact ⟨available, mapError_ok_iff.mp transition⟩

/-- A block that passes the checks is not from the future, and is after the finalized slot.

The checkpoint block of its parent at the finalized epoch is the finalized block. -/
theorem validateOnBlock_checks {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    {blockRoot : Root} {state : BeaconState preset fork}
    (valid : store.validateOnBlock config checks sources signed blockRoot = .ok state) :
    (∃ current, store.getCurrentSlot config = .ok current ∧ signed.message.slot ≤ current) ∧
      (∃ finalizedSlot,
        computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot ∧
          finalizedSlot < signed.message.slot) ∧
      store.getCheckpointBlock signed.message.parentRoot store.finalizedCheckpoint.epoch =
        .ok store.finalizedCheckpoint.root := by
  unfold validateOnBlock at valid
  dsimp only at valid
  simp only [bind_ok_iff] at valid
  -- The state of the parent and the check of its payload come before the check of the clock.
  obtain ⟨_, _, _, _, current, currentOk, valid⟩ := valid
  split at valid
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at valid
  rename_i notFuture
  simp only [bind_ok_iff] at valid
  obtain ⟨finalizedSlot, start, valid⟩ := valid
  split at valid
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at valid
  rename_i later
  simp only [bind_ok_iff] at valid
  obtain ⟨checkpointBlock, checkpoint, valid⟩ := valid
  split at valid
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at valid
  rename_i same
  simp only [ne_eq, Decidable.not_not] at same
  refine ⟨⟨current, currentOk, UInt64.not_lt.mp notFuture⟩,
    ⟨finalizedSlot, mapError_ok_iff.mp start, UInt64.not_le.mp later⟩, ?_⟩
  rw [checkpoint, same]

/-- From Gloas the data comes with the payload, so the check of a block passes. -/
theorem validateDataAvailability_of_gloas {sources : BlockSources preset fork}
    {block : BeaconBlock preset fork} {blockRoot : Root} (gloas : .glamsterdam ≤ fork) :
    validateDataAvailability config sources block blockRoot = .ok () := by
  simp [validateDataAvailability, gloas, pure, Except.pure]

/-- Before Deneb a block has no blobs, and the check of their availability passes. -/
theorem validateDataAvailability_of_lt {sources : BlockSources preset fork}
    {block : BeaconBlock preset fork} {blockRoot : Root} (before : fork < .dencun) :
    validateDataAvailability config sources block blockRoot = .ok () := by
  have early : ¬ .dencun ≤ fork := Nat.not_le_of_lt before
  have later : ¬ .glamsterdam ≤ fork := fun gloas => early (Nat.le_trans (by decide) gloas)
  simp [validateDataAvailability, early, later, pure, Except.pure]

/-- At Deneb and Electra, the check passes exactly when the node holds the blobs and proofs.

The proofs must also show that the blobs match the commitments of the block. -/
theorem validateDataAvailability_ok {sources : BlockSources preset fork}
    {block : BeaconBlock preset fork} {blockRoot : Root}
    (deneb : .dencun ≤ fork) (before : fork < .fusaka) :
    validateDataAvailability config sources block blockRoot = .ok () ↔
      ∃ blobs proofs, sources.blobsAndProofs blockRoot = some (blobs, proofs) ∧
        Cryptography.Kzg.verifyBlobKzgProofBatch sources.setup blobs
          ((block.body.blobKzgCommitments ⟨deneb, Nat.lt_trans before (by decide)⟩).data.map
            (·.bytes)) (proofs.map (·.bytes)) = .ok true := by
  have fulu : ¬ .fusaka ≤ fork := Nat.not_le_of_lt before
  have gloas : ¬ .glamsterdam ≤ fork := fun later => fulu (Nat.le_trans (by decide) later)
  unfold validateDataAvailability isDataAvailable
  cases found : sources.blobsAndProofs blockRoot with
  | none => simp [fulu, gloas, deneb, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  | some data =>
    obtain ⟨blobs, proofs⟩ := data
    cases verified : Cryptography.Kzg.verifyBlobKzgProofBatch sources.setup blobs
        ((block.body.blobKzgCommitments ⟨deneb, Nat.lt_trans before (by decide)⟩).data.map
          (·.bytes)) (proofs.map (·.bytes)) with
    | error e => simp_all [bind, Except.bind, Except.mapError]
    | ok result =>
      cases result
      · simp_all [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, Except.mapError]
      · refine iff_of_true ?_ ⟨blobs, proofs, rfl, verified⟩
        simp [fulu, gloas, deneb, verified, bind, Except.bind, Except.mapError, pure, Except.pure]

/-- A check that fails with an error unless a test returns true passes exactly then. -/
private theorem unless_ok_iff {ε : Type} {test : Except ε Bool} {e : ε} :
    (do unless (← test) do throw e : Except ε Unit) = .ok () ↔ test = .ok true := by
  cases test with
  | error _ => simp [bind, Except.bind]
  | ok b => cases b <;> simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure,
      Except.pure]

/-- From Gloas every sidecar belongs to the block of any root, since it carries no header. -/
@[simp] theorem isDataColumnSidecarOfBlock_of_gloas (gloas : .glamsterdam ≤ fork)
    {sidecar : DataColumnSidecar preset fork} {root : Root} :
    isDataColumnSidecarOfBlock preset sidecar root = true := by
  unfold isDataColumnSidecarOfBlock
  split
  · exact absurd gloas (not_glamsterdam_le ‹_›)
  · rfl

/-- Before Gloas a sidecar belongs to the block of a root exactly when two checks pass.

Its header has that root, and its branch climbs from its commitments to the body root of the header.
-/
theorem isDataColumnSidecarOfBlock_eq_true_iff_of_lt (beforeGloas : fork < .glamsterdam)
    {sidecar : DataColumnSidecar preset fork} {root : Root} :
    isDataColumnSidecarOfBlock preset sidecar root = true ↔
      SszType.hashTreeRoot (sidecar.signedBlockHeader beforeGloas).message = .ok root ∧
        verifyDataColumnSidecarInclusionProof preset beforeGloas sidecar = true := by
  rw [isDataColumnSidecarOfBlock, dite_eq_left beforeGloas, Bool.and_eq_true]
  split <;> simp_all

/-- Some columns are valid exactly when each of them is.

Each column must belong to the block, have a valid shape, and match the commitments by its proofs.
-/
theorem columnsValid_iff {setup : Cryptography.Kzg.TrustedSetup} {root : Root}
    {sidecars : Array (DataColumnSidecar preset fork)}
    {bidCommitments : Since .glamsterdam fork (BlobKZGCommitments preset fork)} :
    columnsValid config setup root sidecars bidCommitments = true ↔ ∀ sidecar ∈ sidecars,
      isDataColumnSidecarOfBlock preset sidecar root = true ∧
      verifyDataColumnSidecar preset config sidecar bidCommitments = true ∧
        verifyDataColumnSidecarKzgProofs setup sidecar bidCommitments = true := by
  simp only [columnsValid, Array.all_eq_true', Bool.and_eq_true, and_assoc]

/-- The sampled columns are available exactly when the source returns all of them, each valid.

A block with no blob needs no sampled column.

A returned column at a sampled index must belong to the block, be valid, and have matching proofs.
-/
theorem sampledColumnsAvailable_ok_iff {sources : BlockSources preset fork} {root : Root}
    {commitments : BlobKZGCommitments preset fork} {sampled : List DataAvailability.ColumnIndex} :
    sampledColumnsAvailable config sources root commitments sampled = .ok true ↔
      ∃ sidecars, sources.columns root = some sidecars ∧
        (commitments.data.size = 0 ∨
          ∀ column ∈ sampled, ∃ sidecar ∈ sidecars, sidecar.index = column) ∧
        ∀ sidecar ∈ sidecars, sidecar.index ∈ sampled →
          isDataColumnSidecarOfBlock preset sidecar root = true ∧
          verifyDataColumnSidecar preset config sidecar (fun _ => commitments) = true ∧
            verifyDataColumnSidecarKzgProofs sources.setup sidecar (fun _ => commitments) =
              true := by
  unfold sampledColumnsAvailable
  cases found : sources.columns root with
  | none => simp [throw, throwThe, MonadExceptOf.throw]
  | some sidecars =>
    simp only [Option.some.injEq, exists_eq_left']
    have covered : (commitments.data.isEmpty ||
          sampled.all fun column => sidecars.any (·.index == column)) = true ↔
        (commitments.data.size = 0 ∨
          ∀ column ∈ sampled, ∃ sidecar ∈ sidecars, sidecar.index = column) := by
      simp only [Bool.or_eq_true, Array.isEmpty_iff_size_eq_zero, List.all_eq_true,
        Array.any_eq_true', beq_iff_eq]
    -- The check reads the returned columns at sampled indices, and no other.
    have chosen : columnsValid config sources.setup root
          (sidecars.filter fun sidecar => sampled.contains sidecar.index)
          (fun _ => commitments : Since .glamsterdam fork _) = true ↔
        ∀ sidecar ∈ sidecars, sidecar.index ∈ sampled →
          isDataColumnSidecarOfBlock preset sidecar root = true ∧
          verifyDataColumnSidecar preset config sidecar (fun _ => commitments) = true ∧
            verifyDataColumnSidecarKzgProofs sources.setup sidecar (fun _ => commitments) =
              true := by
      refine columnsValid_iff.trans ?_
      simp only [Array.mem_filter, List.elem_eq_mem, decide_eq_true_eq, and_imp]
    by_cases all : (commitments.data.isEmpty ||
        sampled.all fun column => sidecars.any (·.index == column)) = true
    · simp only [all, ite_true]
      simp only [pure, Except.pure, Except.ok.injEq]
      exact chosen.trans ⟨fun valid => ⟨covered.mp all, valid⟩, fun ⟨_, valid⟩ => valid⟩
    · simp only [all]
      constructor
      · intro passed
        simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at passed
      · rintro ⟨covers, _⟩
        exact absurd (covered.mpr covers) all

/-- A block with blobs whose sampled check passes has every sampled column, each valid.

Each sampled column is among the columns that the source returns. -/
theorem sampledColumnsAvailable_sampled {sources : BlockSources preset fork} {root : Root}
    {commitments : BlobKZGCommitments preset fork} {sampled : List DataAvailability.ColumnIndex}
    (blobs : commitments.data.size ≠ 0)
    (available : sampledColumnsAvailable config sources root commitments sampled = .ok true) :
    ∃ sidecars, sources.columns root = some sidecars ∧ ∀ column ∈ sampled,
      ∃ sidecar ∈ sidecars, sidecar.index = column ∧
        isDataColumnSidecarOfBlock preset sidecar root = true ∧
        verifyDataColumnSidecar preset config sidecar (fun _ => commitments) = true ∧
          verifyDataColumnSidecarKzgProofs sources.setup sidecar (fun _ => commitments) = true := by
  obtain ⟨sidecars, found, covered, valid⟩ := sampledColumnsAvailable_ok_iff.mp available
  refine ⟨sidecars, found, fun column sampledColumn => ?_⟩
  obtain ⟨sidecar, mem, same⟩ := covered.resolve_left blobs column sampledColumn
  exact ⟨sidecar, mem, same, valid sidecar mem (same ▸ sampledColumn)⟩

/-- A block with no blob needs no sampled column: the check passes when the source answers.

Each returned column at a sampled index must still be valid. -/
theorem sampledColumnsAvailable_of_no_blobs {sources : BlockSources preset fork} {root : Root}
    {commitments : BlobKZGCommitments preset fork} {sampled : List DataAvailability.ColumnIndex}
    (noBlobs : commitments.data.size = 0) :
    sampledColumnsAvailable config sources root commitments sampled = .ok true ↔
      ∃ sidecars, sources.columns root = some sidecars ∧
        ∀ sidecar ∈ sidecars, sidecar.index ∈ sampled →
          isDataColumnSidecarOfBlock preset sidecar root = true ∧
          verifyDataColumnSidecar preset config sidecar (fun _ => commitments) = true ∧
            verifyDataColumnSidecarKzgProofs sources.setup sidecar (fun _ => commitments) =
              true := by
  rw [sampledColumnsAvailable_ok_iff]
  simp only [noBlobs, true_or, true_and]

/-- For a block with blobs, a sampled column that the source does not return is unavailable. -/
theorem sampledColumnsAvailable_of_missing {sources : BlockSources preset fork} {root : Root}
    {commitments : BlobKZGCommitments preset fork} {sampled : List DataAvailability.ColumnIndex}
    {sidecars : Array (DataColumnSidecar preset fork)} {column : DataAvailability.ColumnIndex}
    (blobs : commitments.data.size ≠ 0) (found : sources.columns root = some sidecars)
    (sampledColumn : column ∈ sampled) (missing : ∀ sidecar ∈ sidecars, sidecar.index ≠ column) :
    sampledColumnsAvailable config sources root commitments sampled =
      .error (.columnsUnavailable root) := by
  unfold sampledColumnsAvailable
  rw [found]
  have notEmpty : commitments.data.isEmpty = false := by
    rw [Bool.eq_false_iff]
    exact fun empty => blobs (Array.isEmpty_iff_size_eq_zero.mp empty)
  have notAll : (sampled.all fun column => sidecars.any (·.index == column)) = false := by
    rw [Bool.eq_false_iff]
    intro all
    rw [List.all_eq_true] at all
    obtain ⟨sidecar, mem, same⟩ := Array.any_eq_true'.mp (all column sampledColumn)
    exact missing sidecar mem (beq_iff_eq.mp same)
  simp [notEmpty, notAll, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- When the node samples exactly the indices of the returned columns, it checks each of them.

The result then ignores the list: the source must answer, and each returned column be valid. -/
theorem sampledColumnsAvailable_of_indices {sources : BlockSources preset fork} {root : Root}
    {commitments : BlobKZGCommitments preset fork} {sampled : List DataAvailability.ColumnIndex}
    (indices : ∀ sidecars, sources.columns root = some sidecars →
      sampled = sidecars.toList.map (·.index)) :
    sampledColumnsAvailable config sources root commitments sampled = (do
      let some sidecars := sources.columns root | throw (.columnsUnavailable root)
      pure (columnsValid config sources.setup root sidecars fun _ => commitments)) := by
  unfold sampledColumnsAvailable
  cases found : sources.columns root with
  | none => rfl
  | some sidecars =>
    have same := indices sidecars found
    subst same
    -- Each sampled column is among the columns that the source returns.
    have all : ((sidecars.toList.map (·.index)).all fun column =>
        sidecars.any (·.index == column)) = true := by
      simp only [List.all_eq_true, List.mem_map, Array.mem_toList_iff]
      rintro _ ⟨sidecar, mem, rfl⟩
      exact Array.any_eq_true'.mpr ⟨sidecar, mem, beq_self_eq_true _⟩
    -- Each returned column is at a sampled index, so the check reads every one of them.
    have kept : (sidecars.filter fun sidecar =>
        (sidecars.toList.map (·.index)).contains sidecar.index) = sidecars := by
      refine Array.filter_eq_self.mpr fun sidecar mem => ?_
      simp only [List.elem_eq_mem, decide_eq_true_eq]
      exact List.mem_map.mpr ⟨sidecar, Array.mem_toList_iff.mpr mem, rfl⟩
    simp only [kept, all, Bool.or_true, ite_true]

/-- A node whose sampling of a block with blobs passes gets every column that it custodies.

Its sampled list must include its sampling columns, and each custody column is valid.

The searches of the custody groups and of the sampled groups may run with different fuel. -/
theorem custodyColumns_available_of_sampled {sources : BlockSources preset fork} {root : Root}
    {commitments : BlobKZGCommitments preset fork}
    {nodeId : DataAvailability.NodeID} {custodyGroupCount : UInt64} {fuel fuel' : Nat}
    {custody sampling sampled : List DataAvailability.ColumnIndex}
    (custodied : DataAvailability.getCustodyColumns config preset nodeId custodyGroupCount fuel =
      .ok custody)
    (computed : DataAvailability.getSamplingColumns config preset nodeId custodyGroupCount fuel' =
      .ok sampling)
    (covers : ∀ column ∈ sampling, column ∈ sampled)
    (blobs : commitments.data.size ≠ 0)
    (available :
      sampledColumnsAvailable config sources root commitments sampled = .ok true) :
    ∃ sidecars, sources.columns root = some sidecars ∧ ∀ column ∈ custody,
      ∃ sidecar ∈ sidecars, sidecar.index = column ∧
        isDataColumnSidecarOfBlock preset sidecar root = true ∧
        verifyDataColumnSidecar preset config sidecar (fun _ => commitments) = true ∧
          verifyDataColumnSidecarKzgProofs sources.setup sidecar (fun _ => commitments) = true := by
  obtain ⟨sidecars, found, all⟩ := sampledColumnsAvailable_sampled blobs available
  exact ⟨sidecars, found, fun column member => all column (covers column
    (DataAvailability.custodyColumns_subset_samplingColumns custodied computed column member))⟩

/-- Suppose the minimum sample count is below the number of custody groups, and the block has blobs.

The fuel that finds the sampling columns suffices to find the custody columns.

A passing check that covers the sampling columns gives a valid sidecar per custody column. -/
theorem exists_custodyColumns_available_of_sampled {sources : BlockSources preset fork}
    {root : Root} {commitments : BlobKZGCommitments preset fork}
    {nodeId : DataAvailability.NodeID} {custodyGroupCount : UInt64} {fuel : Nat}
    {sampling sampled : List DataAvailability.ColumnIndex}
    (fewer : config.SAMPLES_PER_SLOT < config.NUMBER_OF_CUSTODY_GROUPS)
    (computed : DataAvailability.getSamplingColumns config preset nodeId custodyGroupCount fuel =
      .ok sampling)
    (covers : ∀ column ∈ sampling, column ∈ sampled)
    (blobs : commitments.data.size ≠ 0)
    (available :
      sampledColumnsAvailable config sources root commitments sampled = .ok true) :
    ∃ custody, DataAvailability.getCustodyColumns config preset nodeId custodyGroupCount fuel =
      .ok custody ∧ ∃ sidecars, sources.columns root = some sidecars ∧ ∀ column ∈ custody,
        ∃ sidecar ∈ sidecars, sidecar.index = column ∧
          isDataColumnSidecarOfBlock preset sidecar root = true ∧
          verifyDataColumnSidecar preset config sidecar (fun _ => commitments) = true ∧
            verifyDataColumnSidecarKzgProofs sources.setup sidecar (fun _ => commitments) =
              true := by
  obtain ⟨custody, custodied⟩ :=
    DataAvailability.exists_getCustodyColumns_eq_ok_of_getSamplingColumns fewer computed
  exact ⟨custody, custodied,
    custodyColumns_available_of_sampled custodied computed covers blobs available⟩

/-- At Fulu, the sampled check of a block reads the commitments of its body. -/
theorem isSampledDataAvailable_eq {sources : BlockSources preset fork}
    {block : BeaconBlock preset fork} {root : Root} {sampled : List DataAvailability.ColumnIndex}
    {range : .fusaka ≤ fork ∧ fork < .glamsterdam} :
    isSampledDataAvailable config sources block root sampled range =
      sampledColumnsAvailable config sources root
        (block.body.blobKzgCommitments ⟨Nat.le_trans (by decide) range.1, range.2⟩) sampled :=
  rfl

/-- From Gloas, the sampled check of a payload reads the commitments of the bid. -/
theorem isSampledPayloadDataAvailable_eq {sources : BlockSources preset fork} {root : Root}
    {bid : ExecutionPayloadBid preset fork} {sampled : List DataAvailability.ColumnIndex} :
    isSampledPayloadDataAvailable config sources root bid sampled =
      sampledColumnsAvailable config sources root bid.blobKzgCommitments sampled :=
  rfl

/-- At Fulu, when the node samples exactly the indices of the returned columns, it checks them all.

The result then ignores the list: the source must answer, and each returned column be valid. -/
theorem isDataAvailable_of_indices {sources : BlockSources preset fork}
    {block : BeaconBlock preset fork} {root : Root} {range : .dencun ≤ fork ∧ fork < .glamsterdam}
    (fulu : .fusaka ≤ fork)
    (indices : ∀ sidecars, sources.columns root = some sidecars →
      sources.sampled root = sidecars.toList.map (·.index)) :
    isDataAvailable config sources block root range = (do
      let some sidecars := sources.columns root | throw (.columnsUnavailable root)
      pure (columnsValid config sources.setup root sidecars fun _ =>
        block.body.blobKzgCommitments ⟨Nat.le_trans (by decide) fulu, range.2⟩)) := by
  unfold isDataAvailable
  simp only [fulu, dite_true, isSampledDataAvailable_eq]
  exact sampledColumnsAvailable_of_indices indices

/-- At Fulu, the check passes exactly when the source returns every sampled column, each valid.

A block with no blob needs no sampled column.

Each returned column at a sampled index must carry the header of the block and a branch to the body.

It must also have a valid shape, and the proofs of its cells must match its commitments. -/
theorem validateDataAvailability_ok_of_fulu {sources : BlockSources preset fork}
    {block : BeaconBlock preset fork} {blockRoot : Root}
    (fulu : .fusaka ≤ fork) (before : fork < .glamsterdam) :
    validateDataAvailability config sources block blockRoot = .ok () ↔
      ∃ sidecars, sources.columns blockRoot = some sidecars ∧
        ((block.body.blobKzgCommitments ⟨Nat.le_trans (by decide) fulu, before⟩).data.size = 0 ∨
          ∀ column ∈ sources.sampled blockRoot, ∃ sidecar ∈ sidecars, sidecar.index = column) ∧
        ∀ sidecar ∈ sidecars, sidecar.index ∈ sources.sampled blockRoot →
          isDataColumnSidecarOfBlock preset sidecar blockRoot = true ∧
          verifyDataColumnSidecar preset config sidecar
              (fun _ => block.body.blobKzgCommitments
                ⟨Nat.le_trans (by decide) fulu, before⟩) = true ∧
            verifyDataColumnSidecarKzgProofs sources.setup sidecar
              (fun _ => block.body.blobKzgCommitments
                ⟨Nat.le_trans (by decide) fulu, before⟩) = true := by
  have deneb : .dencun ≤ fork := Nat.le_trans (by decide) fulu
  have gloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  unfold validateDataAvailability isDataAvailable
  simp only [gloas, deneb, fulu, dite_false, dite_true, ite_true, isSampledDataAvailable_eq]
  rw [unless_ok_iff]
  exact sampledColumnsAvailable_ok_iff

/-- At Fulu, a block with blobs whose source lacks a sampled column has unavailable columns. -/
theorem validateDataAvailability_of_missing {sources : BlockSources preset fork}
    {block : BeaconBlock preset fork} {blockRoot : Root}
    {sidecars : Array (DataColumnSidecar preset fork)} {column : DataAvailability.ColumnIndex}
    (fulu : .fusaka ≤ fork) (before : fork < .glamsterdam)
    (blobs : (block.body.blobKzgCommitments ⟨Nat.le_trans (by decide) fulu, before⟩).data.size ≠ 0)
    (found : sources.columns blockRoot = some sidecars)
    (sampledColumn : column ∈ sources.sampled blockRoot)
    (missing : ∀ sidecar ∈ sidecars, sidecar.index ≠ column) :
    validateDataAvailability config sources block blockRoot =
      .error (.columnsUnavailable blockRoot) := by
  have deneb : .dencun ≤ fork := Nat.le_trans (by decide) fulu
  have gloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  unfold validateDataAvailability isDataAvailable
  simp only [gloas, deneb, fulu, dite_false, dite_true, isSampledDataAvailable_eq]
  rw [sampledColumnsAvailable_of_missing blobs found sampledColumn missing]
  rfl

/-- From Gloas, when the node samples exactly the indices of the returned columns, it checks each.

The result then ignores the list: the source must answer, and each returned column be valid. -/
theorem validatePayloadData_of_indices {sources : BlockSources preset fork} {root : Root}
    {bid : ExecutionPayloadBid preset fork}
    (indices : ∀ sidecars, sources.columns root = some sidecars →
      sources.sampled root = sidecars.toList.map (·.index)) :
    validatePayloadData config sources root bid = (do
      let some sidecars := sources.columns root | throw (.columnsUnavailable root)
      unless columnsValid config sources.setup root sidecars (fun _ => bid.blobKzgCommitments) do
        throw (.invalidColumns root)) := by
  unfold validatePayloadData
  rw [isSampledPayloadDataAvailable_eq, sampledColumnsAvailable_of_indices indices]
  cases sources.columns root <;> rfl

/-- From Gloas the data of a payload is available exactly when the source gives the sampled columns.

It need not return them when the bid commits to no blob.

Each returned column at a sampled index must be valid against the commitments of the bid. -/
theorem validatePayloadData_ok_iff {sources : BlockSources preset fork} {root : Root}
    {bid : ExecutionPayloadBid preset fork} :
    validatePayloadData config sources root bid = .ok () ↔
      ∃ sidecars, sources.columns root = some sidecars ∧
        (bid.blobKzgCommitments.data.size = 0 ∨
          ∀ column ∈ sources.sampled root, ∃ sidecar ∈ sidecars, sidecar.index = column) ∧
        ∀ sidecar ∈ sidecars, sidecar.index ∈ sources.sampled root →
          isDataColumnSidecarOfBlock preset sidecar root = true ∧
          verifyDataColumnSidecar preset config sidecar (fun _ => bid.blobKzgCommitments) = true ∧
            verifyDataColumnSidecarKzgProofs sources.setup sidecar
              (fun _ => bid.blobKzgCommitments) = true := by
  unfold validatePayloadData
  rw [unless_ok_iff, isSampledPayloadDataAvailable_eq]
  exact sampledColumnsAvailable_ok_iff

/-- From Gloas, a bid with blobs whose source lacks a sampled column has unavailable columns. -/
theorem validatePayloadData_of_missing {sources : BlockSources preset fork} {root : Root}
    {bid : ExecutionPayloadBid preset fork}
    {sidecars : Array (DataColumnSidecar preset fork)} {column : DataAvailability.ColumnIndex}
    (blobs : bid.blobKzgCommitments.data.size ≠ 0)
    (found : sources.columns root = some sidecars)
    (sampledColumn : column ∈ sources.sampled root)
    (missing : ∀ sidecar ∈ sidecars, sidecar.index ≠ column) :
    validatePayloadData config sources root bid = .error (.columnsUnavailable root) := by
  unfold validatePayloadData
  rw [isSampledPayloadDataAvailable_eq, sampledColumnsAvailable_of_missing blobs found
    sampledColumn missing]
  rfl

/-- The first payload passes exactly when it follows a terminal block of proof of work. -/
theorem validateMergeBlock_ok {powBlock : Hash32 → Option PowBlock}
    {block : BeaconBlock preset fork} {bellatrix : .bellatrix ≤ fork ∧ fork < .glamsterdam} :
    validateMergeBlock config powBlock block bellatrix = .ok () ↔
      -- With a configured terminal block hash, the epoch must reach its activation.
      if config.TERMINAL_BLOCK_HASH ≠ Vector.replicate 32 0 then
        config.TERMINAL_BLOCK_HASH_ACTIVATION_EPOCH ≤ computeEpochAtSlot preset block.slot ∧
          -- The payload must then follow that hash.
          (block.body.executionPayload bellatrix).parentHash = config.TERMINAL_BLOCK_HASH
      -- Otherwise the node must know the parent of the payload and its own parent.
      else ∃ terminal parent,
        powBlock (block.body.executionPayload bellatrix).parentHash = some terminal ∧
          powBlock terminal.parentHash = some parent ∧
          -- The first of the two must then be terminal.
          isValidTerminalPowBlock config terminal parent = true := by
  unfold validateMergeBlock
  dsimp only
  by_cases hash : config.TERMINAL_BLOCK_HASH ≠ Vector.replicate 32 0
  · simp only [ne_eq, hash, not_false_eq_true, ↓reduceIte]
    by_cases early :
        computeEpochAtSlot preset block.slot < config.TERMINAL_BLOCK_HASH_ACTIVATION_EPOCH
    · simp [early, UInt64.not_le.mpr early, throw, throwThe, MonadExceptOf.throw, bind,
        Except.bind]
    · by_cases same :
          (block.body.executionPayload bellatrix).parentHash = config.TERMINAL_BLOCK_HASH
      · simp [early, same, pure, Except.pure, UInt64.not_lt.mp early]
      · simp [early, same, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · simp only [hash, ↓reduceIte]
    cases found : powBlock (block.body.executionPayload bellatrix).parentHash with
    | none => simp [throw, throwThe, MonadExceptOf.throw]
    | some terminal =>
      cases foundParent : powBlock terminal.parentHash with
      | none => simp [foundParent, throw, throwThe, MonadExceptOf.throw]
      | some parent =>
        cases valid : isValidTerminalPowBlock config terminal parent <;>
          simp [foundParent, valid, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]

/-- At Bellatrix, a new block with the first payload of its chain passed the merge check. -/
theorem validateOnBlock_merge {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork} {blockRoot : Root}
    {state pre : BeaconState preset fork} (bellatrix : fork = .bellatrix)
    (range : .bellatrix ≤ fork ∧ fork < .glamsterdam)
    (found : store.blockStates[signed.message.parentRoot]? = some pre)
    (merge : isMergeTransitionBlock pre signed.message.body range = true)
    (valid : store.validateOnBlock config checks sources signed blockRoot = .ok state) :
    validateMergeBlock config sources.powBlock signed.message range = .ok () := by
  unfold validateOnBlock at valid
  dsimp only at valid
  simp only [blockState, found, bind_ok_iff] at valid
  obtain ⟨a, ha, _, _, _, _, valid⟩ := valid
  simp only [pure, Except.pure, Except.ok.injEq] at ha
  subst ha
  split at valid
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at valid
  simp only [bind_ok_iff] at valid
  obtain ⟨_, _, valid⟩ := valid
  split at valid
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at valid
  simp only [bind_ok_iff] at valid
  obtain ⟨_, _, valid⟩ := valid
  split at valid
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at valid
  simp only [bind_ok_iff] at valid
  -- The merge test holds, so the step after the transition is the merge check.
  obtain ⟨_, _, _, _, _, checked, _⟩ := valid
  exact checked

/-- Block validation transfers to the same parent state when the receiver passes local checks.

Data availability, the transition and the merge check use the shared sources. -/
theorem validateOnBlock_of_parent_state {checks : SignatureChecks}
    {sources : BlockSources preset fork} {receiver : Store preset fork}
    {signed : SignedBeaconBlock preset fork} {root : Root}
    {state pre : BeaconState preset fork}
    (valid : store.validateOnBlock config checks sources signed root = .ok state)
    (parent : store.blockStates[signed.message.parentRoot]? = some pre)
    (otherParent : receiver.blockStates[signed.message.parentRoot]? = some pre)
    (payload : receiver.validateParentPayload signed.message = .ok ())
    {current finalizedSlot : Slot}
    (clock : receiver.getCurrentSlot config = .ok current)
    (notFuture : signed.message.slot ≤ current)
    (start : computeStartSlotAtEpoch preset receiver.finalizedCheckpoint.epoch = .ok finalizedSlot)
    (above : finalizedSlot < signed.message.slot)
    (ancestor : receiver.getCheckpointBlock signed.message.parentRoot
      receiver.finalizedCheckpoint.epoch = .ok receiver.finalizedCheckpoint.root) :
    receiver.validateOnBlock config checks sources signed root = .ok state := by
  obtain ⟨p, pFound, _, available, transition⟩ := validateOnBlock_ok valid
  have same : p = pre := Option.some.inj (pFound.symm.trans parent)
  subst p
  have merge := fun (bellatrix : fork = .bellatrix)
      (range : .bellatrix ≤ fork ∧ fork < .glamsterdam)
      (h : isMergeTransitionBlock pre signed.message.body range = true) =>
    validateOnBlock_merge bellatrix range parent h valid
  unfold validateOnBlock
  simp only [blockState, otherParent, pure, Except.pure, bind, Except.bind, payload, clock,
    UInt64.not_lt.mpr notFuture, ↓reduceIte, start, Except.mapError,
    UInt64.not_le.mpr above, ancestor, ne_eq, not_true_eq_false, available, transition]
  split
  · rename_i bellatrix
    split
    · rename_i h
      rw [merge bellatrix _ h]
    · rfl
  · rfl

/-- A new block enters the store with the state after it, and no epoch falls.

That state is the one the state transition computes from the state after the parent. -/
theorem addBlock_ok {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    {blockRoot : Root} {after : Store preset fork}
    (added : store.addBlock config checks sources signed blockRoot = .ok after) :
    store.CheckpointsAdvance after ∧ after.blocks[blockRoot]? = some signed.message ∧
      ∃ pre state, store.blockStates[signed.message.parentRoot]? = some pre ∧
        stateTransition config checks sources.engine pre signed true = .ok state ∧
        after.blockStates[blockRoot]? = some state := by
  unfold addBlock at added
  simp only [bind_ok_iff] at added
  obtain ⟨state, valid, head, -, voted, vote, recorded, record, boosted, boost, added⟩ := added
  obtain ⟨le0, b0, bs0⟩ := (recordBlockPtcVotes_onlyPtcVotes vote).frame
  obtain ⟨le1, b1, bs1, -⟩ := recordBlockTimeliness_frame record
  obtain ⟨le2, b2, bs2, -⟩ := updateProposerBoostRoot_frame boost
  obtain ⟨le3, b3, bs3, -⟩ := computePulledUpTip_frame added
  refine ⟨((CheckpointsAdvance.of_eq rfl rfl).trans (le0.trans (le1.trans le2))).trans
    ((updateCheckpoints_checkpointsAdvance _ _).trans le3), ?_, ?_⟩
  · rw [b3, updateCheckpoints_blocks, b2, b1, b0]
    simp
  · obtain ⟨pre, found, -, -, transition⟩ := validateOnBlock_ok valid
    refine ⟨pre, state, found, transition, ?_⟩
    rw [bs3, updateCheckpoints_blockStates, bs2, bs1, bs0]
    simp

/-- A block that the store holds already leaves the store as it was. -/
theorem onBlock_known {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    {blockRoot : Root} (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (known : store.blocks.contains blockRoot) :
    store.onBlock config checks sources signed = .ok store := by
  simp [onBlock, root, known, bind, Except.bind, Except.mapError, pure, Except.pure]

/-- A new block enters the store with the state after it, and no epoch falls.

That state is the one the state transition computes from the state after the parent. -/
theorem onBlock_new {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    {blockRoot : Root} {after : Store preset fork}
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (added : store.onBlock config checks sources signed = .ok after) :
    store.CheckpointsAdvance after ∧ after.blocks[blockRoot]? = some signed.message ∧
      ∃ pre state, store.blockStates[signed.message.parentRoot]? = some pre ∧
        stateTransition config checks sources.engine pre signed true = .ok state ∧
        after.blockStates[blockRoot]? = some state := by
  simp only [onBlock, root, new, bind, Except.bind, Except.mapError, ↓reduceIte,
    Bool.false_eq_true] at added
  exact addBlock_ok added

/-- A new block enters the store at its root, with the state that the transition computes for it.

No other block and no other state changes. -/
theorem onBlock_insert {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    {blockRoot : Root} {after : Store preset fork}
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (added : store.onBlock config checks sources signed = .ok after) :
    after.blocks = store.blocks.insert blockRoot signed.message ∧
      ∃ pre state, store.blockStates[signed.message.parentRoot]? = some pre ∧
        stateTransition config checks sources.engine pre signed true = .ok state ∧
        after.blockStates = store.blockStates.insert blockRoot state := by
  simp only [onBlock, root, new, bind, Except.bind, Except.mapError, ↓reduceIte,
    Bool.false_eq_true] at added
  unfold addBlock at added
  simp only [bind_ok_iff] at added
  obtain ⟨state, valid, head, -, voted, vote, recorded, record, boosted, boost, added⟩ := added
  obtain ⟨-, b0, bs0⟩ := (recordBlockPtcVotes_onlyPtcVotes vote).frame
  obtain ⟨-, b1, bs1, -⟩ := recordBlockTimeliness_frame record
  obtain ⟨-, b2, bs2, -⟩ := updateProposerBoostRoot_frame boost
  obtain ⟨-, b3, bs3, -⟩ := computePulledUpTip_frame added
  obtain ⟨pre, found, -, -, transition⟩ := validateOnBlock_ok valid
  refine ⟨by rw [b3, updateCheckpoints_blocks, b2, b1, b0], pre, state, found, transition, ?_⟩
  rw [bs3, updateCheckpoints_blockStates, bs2, bs1, bs0]

/-- A new block that the handler accepts passed the check of its parent's payload.

From Gloas, a block that builds on a full parent finds that payload verified. -/
theorem onBlock_validateParentPayload {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork}
    {blockRoot : Root} {after : Store preset fork}
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (added : store.onBlock config checks sources signed = .ok after) :
    store.validateParentPayload signed.message = .ok () := by
  simp only [onBlock, root, new, bind, Except.bind, Except.mapError, ↓reduceIte,
    Bool.false_eq_true] at added
  unfold addBlock at added
  simp only [bind_ok_iff] at added
  obtain ⟨state, valid, -⟩ := added
  exact (validateOnBlock_ok valid).choose_spec.2.1

/-- A new block that the handler accepts is not from the future, and is after the finalized slot.

The checkpoint block of its parent at the finalized epoch is the finalized block. -/
theorem onBlock_checks {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    {blockRoot : Root} {after : Store preset fork}
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (added : store.onBlock config checks sources signed = .ok after) :
    (∃ current, store.getCurrentSlot config = .ok current ∧ signed.message.slot ≤ current) ∧
      (∃ finalizedSlot,
        computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot ∧
          finalizedSlot < signed.message.slot) ∧
      store.getCheckpointBlock signed.message.parentRoot store.finalizedCheckpoint.epoch =
        .ok store.finalizedCheckpoint.root := by
  simp only [onBlock, root, new, bind, Except.bind, Except.mapError, ↓reduceIte,
    Bool.false_eq_true] at added
  unfold addBlock at added
  simp only [bind_ok_iff] at added
  obtain ⟨_, valid, -⟩ := added
  exact validateOnBlock_checks valid

/-- At Fulu, a new block with blobs that the handler accepts has every sampled column, each valid.

Each sampled column is among the columns that the source returns for the block.

Each of those columns belongs to the block, has a valid shape, and its proofs match. -/
theorem onBlock_sampled {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    {blockRoot : Root} {after : Store preset fork}
    (fulu : .fusaka ≤ fork) (before : fork < .glamsterdam)
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (blobs : (signed.message.body.blobKzgCommitments
      ⟨Nat.le_trans (by decide) fulu, before⟩).data.size ≠ 0)
    (added : store.onBlock config checks sources signed = .ok after) :
    ∃ sidecars, sources.columns blockRoot = some sidecars ∧
      ∀ column ∈ sources.sampled blockRoot, ∃ sidecar ∈ sidecars, sidecar.index = column ∧
        isDataColumnSidecarOfBlock preset sidecar blockRoot = true ∧
        verifyDataColumnSidecar preset config sidecar
            (fun _ => signed.message.body.blobKzgCommitments
              ⟨Nat.le_trans (by decide) fulu, before⟩) = true ∧
          verifyDataColumnSidecarKzgProofs sources.setup sidecar
            (fun _ => signed.message.body.blobKzgCommitments
              ⟨Nat.le_trans (by decide) fulu, before⟩) = true := by
  simp only [onBlock, root, new, bind, Except.bind, Except.mapError, ↓reduceIte,
    Bool.false_eq_true] at added
  unfold addBlock at added
  simp only [bind_ok_iff] at added
  obtain ⟨_, valid, -⟩ := added
  -- The block passed the check of its data, which is the sampled check at Fulu.
  have data := (validateOnBlock_ok valid).choose_spec.2.2.1
  have deneb : .dencun ≤ fork := Nat.le_trans (by decide) fulu
  have gloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  unfold validateDataAvailability isDataAvailable at data
  simp only [gloas, deneb, fulu, dite_false, dite_true, ite_true, isSampledDataAvailable_eq] at data
  exact sampledColumnsAvailable_sampled blobs (unless_ok_iff.mp data)

/-- At Fulu, the handler rejects a new block with blobs when the source lacks a sampled column. -/
theorem onBlock_of_missing {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork} {blockRoot : Root}
    {sidecars : Array (DataColumnSidecar preset fork)} {column : DataAvailability.ColumnIndex}
    (fulu : .fusaka ≤ fork) (before : fork < .glamsterdam)
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (blobs : (signed.message.body.blobKzgCommitments
      ⟨Nat.le_trans (by decide) fulu, before⟩).data.size ≠ 0)
    (found : sources.columns blockRoot = some sidecars)
    (sampledColumn : column ∈ sources.sampled blockRoot)
    (missing : ∀ sidecar ∈ sidecars, sidecar.index ≠ column) (after : Store preset fork) :
    store.onBlock config checks sources signed ≠ .ok after := by
  intro added
  obtain ⟨returned, returnedFound, all⟩ := onBlock_sampled fulu before root new blobs added
  rw [found, Option.some.injEq] at returnedFound
  subst returnedFound
  obtain ⟨sidecar, mem, same, -⟩ := all column sampledColumn
  exact missing sidecar mem same

/-- At Fulu, a node that samples at least its sampling columns gets each column that it custodies.

This holds for a new block with blobs that the handler accepts, and each of those columns is valid.
-/
theorem onBlock_custody {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork} {blockRoot : Root} {after : Store preset fork}
    {nodeId : DataAvailability.NodeID} {custodyGroupCount : UInt64} {fuel fuel' : Nat}
    {custody sampling : List DataAvailability.ColumnIndex}
    (fulu : .fusaka ≤ fork) (before : fork < .glamsterdam)
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (blobs : (signed.message.body.blobKzgCommitments
      ⟨Nat.le_trans (by decide) fulu, before⟩).data.size ≠ 0)
    (custodied : DataAvailability.getCustodyColumns config preset nodeId custodyGroupCount fuel =
      .ok custody)
    (computed : DataAvailability.getSamplingColumns config preset nodeId custodyGroupCount fuel' =
      .ok sampling)
    (covers : ∀ column ∈ sampling, column ∈ sources.sampled blockRoot)
    (added : store.onBlock config checks sources signed = .ok after) :
    ∃ sidecars, sources.columns blockRoot = some sidecars ∧
      ∀ column ∈ custody, ∃ sidecar ∈ sidecars, sidecar.index = column ∧
        isDataColumnSidecarOfBlock preset sidecar blockRoot = true ∧
        verifyDataColumnSidecar preset config sidecar
            (fun _ => signed.message.body.blobKzgCommitments
              ⟨Nat.le_trans (by decide) fulu, before⟩) = true ∧
          verifyDataColumnSidecarKzgProofs sources.setup sidecar
            (fun _ => signed.message.body.blobKzgCommitments
              ⟨Nat.le_trans (by decide) fulu, before⟩) = true := by
  obtain ⟨sidecars, found, all⟩ := onBlock_sampled fulu before root new blobs added
  exact ⟨sidecars, found, fun column member => all column (covers column
    (DataAvailability.custodyColumns_subset_samplingColumns custodied computed column member))⟩

/-- A block keeps each of its two checkpoints, or moves it to one at a greater epoch. -/
theorem onBlock_checkpointsAdvance {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    {after : Store preset fork} (added : store.onBlock config checks sources signed = .ok after) :
    store.CheckpointsAdvance after := by
  cases root : SszType.hashTreeRoot signed.message with
  | error e => simp [onBlock, root, bind, Except.bind, Except.mapError] at added
  | ok blockRoot =>
    by_cases known : store.blocks.contains blockRoot
    · rw [onBlock_known root known] at added
      cases added
      exact CheckpointsAdvance.refl _
    · exact (onBlock_new root known added).1

/-- A block keeps the clock. -/
theorem onBlock_sameClock {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork} {after : Store preset fork}
    (added : store.onBlock config checks sources signed = .ok after) : SameClock store after := by
  cases root : SszType.hashTreeRoot signed.message with
  | error e =>
    simp [onBlock, root, bind, Except.bind, Except.mapError] at added
  | ok blockRoot =>
    by_cases known : store.blocks.contains blockRoot
    · rw [onBlock_known root known] at added
      cases added
      exact .refl _
    simp only [onBlock, root, known, bind, Except.bind, Except.mapError, ↓reduceIte,
      Bool.false_eq_true] at added
    unfold addBlock at added
    simp only [bind_ok_iff] at added
    obtain ⟨state, valid, head, -, voted, vote, recorded, record, boosted, boost, added⟩ := added
    obtain ⟨_, _, rfl⟩ := recordBlockPtcVotes_onlyPtcVotes vote
    have first := (recordBlockTimeliness_frame record).2.2.2.1
    have second := (updateProposerBoostRoot_frame boost).2.2.2.1
    have third := (computePulledUpTip_frame added).2.2.2.1
    refine ⟨?_, ?_⟩
    · rw [third.1, updateCheckpoints_timeMs, second.1, first.1]
    · rw [third.2, updateCheckpoints_genesisTimeMs, second.2, first.2]

/-- One more vote keeps each latest vote, or replaces it with a vote of a later rank. -/
theorem recordVote_rank {equivocating : List ValidatorIndex} {message : LatestMessage fork}
    {messages : Std.TreeMap ValidatorIndex (LatestMessage fork)} {i j : ValidatorIndex}
    {old : LatestMessage fork} (found : messages[j]? = some old) :
    ∃ m, (recordVote equivocating message messages i)[j]? = some m ∧ old.rank ≤ m.rank := by
  unfold recordVote
  split
  · exact ⟨old, found, UInt64.le_refl _⟩
  · split
    · rename_i previous held
      split
      · rename_i later
        by_cases same : i = j
        · subst same
          rw [found] at held
          cases held
          exact ⟨message, by simp, UInt64.le_of_lt later⟩
        · exact ⟨old, by simpa [Std.TreeMap.getElem?_insert, same] using found,
            UInt64.le_refl _⟩
      · exact ⟨old, found, UInt64.le_refl _⟩
    · rename_i absent
      have other : i ≠ j := by
        intro same
        subst same
        rw [found] at absent
        cases absent
      exact ⟨old, by simpa [Std.TreeMap.getElem?_insert, other] using found,
        UInt64.le_refl _⟩

/-- A vote keeps every other vote at or after its rank at or after it. -/
theorem recordVote_keeps {equivocating : List ValidatorIndex} {message : LatestMessage fork}
    {messages : Std.TreeMap ValidatorIndex (LatestMessage fork)} {i j : ValidatorIndex}
    {old : LatestMessage fork}
    (found : messages[j]? = some old) (late : message.rank ≤ old.rank) :
    ∃ m, (recordVote equivocating message messages i)[j]? = some m ∧ message.rank ≤ m.rank := by
  obtain ⟨m, held, later⟩ := recordVote_rank (i := i) (message := message)
    (equivocating := equivocating) found
  exact ⟨m, held, UInt64.le_trans late later⟩

/-- A run of votes keeps each latest vote, or replaces it with a vote of a later rank. -/
theorem foldl_recordVote_rank {equivocating : List ValidatorIndex} {message : LatestMessage fork}
    (indices : List ValidatorIndex) {messages : Std.TreeMap ValidatorIndex (LatestMessage fork)}
    {j : ValidatorIndex} {old : LatestMessage fork} (found : messages[j]? = some old) :
    ∃ m, (indices.foldl (recordVote equivocating message) messages)[j]? = some m ∧
      old.rank ≤ m.rank := by
  induction indices generalizing messages old with
  | nil => exact ⟨old, found, UInt64.le_refl _⟩
  | cons i rest ih =>
    obtain ⟨m, held, later⟩ := recordVote_rank (i := i) (message := message)
      (equivocating := equivocating) found
    obtain ⟨latest, held', later'⟩ := ih held
    exact ⟨latest, held', UInt64.le_trans later later'⟩

/-- After the vote of a validator that does not equivocate, its vote is at or after the rank. -/
theorem recordVote_self {equivocating : List ValidatorIndex} {message : LatestMessage fork}
    {messages : Std.TreeMap ValidatorIndex (LatestMessage fork)} {i : ValidatorIndex}
    (honest : i ∉ equivocating) :
    ∃ m, (recordVote equivocating message messages i)[i]? = some m ∧ message.rank ≤ m.rank := by
  unfold recordVote
  have : equivocating.contains i = false := by simpa using honest
  simp only [this, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i old found
    split
    · exact ⟨message, by simp, UInt64.le_refl _⟩
    · rename_i notLater
      exact ⟨old, found, UInt64.not_lt.mp notLater⟩
  · exact ⟨message, by simp, UInt64.le_refl _⟩

/-- After a run of votes, each voter that does not equivocate has a vote at or after the rank. -/
theorem foldl_recordVote {equivocating : List ValidatorIndex} {message : LatestMessage fork}
    (indices : List ValidatorIndex) (messages : Std.TreeMap ValidatorIndex (LatestMessage fork))
    {i : ValidatorIndex} (voted : i ∈ indices) (honest : i ∉ equivocating) :
    ∃ m, (indices.foldl (recordVote equivocating message) messages)[i]? = some m ∧
      message.rank ≤ m.rank := by
  induction indices generalizing messages with
  | nil => cases voted
  | cons j rest ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp voted with rfl | voted
    · obtain ⟨m, found, late⟩ := recordVote_self (message := message) (messages := messages) honest
      obtain ⟨latest, held, later⟩ := foldl_recordVote_rank rest found
      exact ⟨latest, held, UInt64.le_trans late later⟩
    · exact ih _ voted

/-- One vote leaves a vote as it was, or sets it to the new vote for the voter. -/
private theorem recordVote_cases {equivocating : List ValidatorIndex}
    {message : LatestMessage fork} {messages : Std.TreeMap ValidatorIndex (LatestMessage fork)}
    {index validator : ValidatorIndex} {latest : LatestMessage fork}
    (found : (recordVote equivocating message messages index)[validator]? = some latest) :
    messages[validator]? = some latest ∨ (validator = index ∧ latest = message) := by
  have inserted : (messages.insert index message)[validator]? = some latest →
      messages[validator]? = some latest ∨ (validator = index ∧ latest = message) := by
    intro found
    rw [Std.TreeMap.getElem?_insert] at found
    simp only [Std.LawfulEqCmp.compare_eq_iff_eq] at found
    split at found
    · rename_i same
      cases found
      exact .inr ⟨same.symm, rfl⟩
    · exact .inl found
  unfold recordVote at found
  split at found
  · exact .inl found
  · split at found
    · split at found
      · exact inserted found
      · exact .inl found
    · exact inserted found

/-- A run of votes leaves a vote as it was, or sets it to the new vote for one of the voters. -/
theorem foldl_recordVote_cases {equivocating : List ValidatorIndex} {message : LatestMessage fork}
    (indices : List ValidatorIndex) (messages : Std.TreeMap ValidatorIndex (LatestMessage fork))
    {validator : ValidatorIndex} {latest : LatestMessage fork}
    (found : (indices.foldl (recordVote equivocating message) messages)[validator]? =
      some latest) :
    messages[validator]? = some latest ∨ (validator ∈ indices ∧ latest = message) := by
  induction indices generalizing messages with
  | nil => exact .inl found
  | cons index rest ih =>
    rw [List.foldl_cons] at found
    rcases ih _ found with kept | ⟨voter, rfl⟩
    · rcases recordVote_cases kept with kept | ⟨rfl, rfl⟩
      · exact .inl kept
      · exact .inr ⟨List.mem_cons_self, rfl⟩
    · exact .inr ⟨List.mem_cons_of_mem _ voter, rfl⟩

/-- A step that throws before the rest passes only when its condition fails. -/
private theorem ite_throw_bind_ok {ε α β : Type} {c : Prop} [Decidable c] {e : ε}
    {f : α → Except ε β} {k : Except ε β} {y : β} :
    (if c then throw e >>= f else k) = .ok y ↔ ¬ c ∧ k = .ok y := by
  by_cases h : c <;> simp [h, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- A check that throws passes only when its condition fails. -/
private theorem ite_throw_ok {ε : Type} {c : Prop} [Decidable c] {e : ε} :
    (if c then throw e else pure () : Except ε Unit) = .ok () ↔ ¬ c := by
  by_cases h : c <;> simp [h, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]

/-- The checks that an attestation passes give the facts on its vote, target and slot. -/
private theorem validateOnAttestation_facts {attestation : Attestation preset fork}
    {voted : BeaconBlock preset fork} {checkpoint : Root} {due current : Slot}
    (epoch : ¬ attestation.data.target.epoch ≠ computeEpochAtSlot preset attestation.data.slot)
    (votedOk : store.block attestation.data.beaconBlockRoot = .ok voted)
    (notFuture : ¬ attestation.data.slot < voted.slot)
    (checkpointOk : store.getCheckpointBlock attestation.data.beaconBlockRoot
      attestation.data.target.epoch = .ok checkpoint)
    (same : ¬ attestation.data.target.root ≠ checkpoint)
    (dueOk : (addChecked attestation.data.slot 1).mapError ForkChoiceError.arith = .ok due)
    (currentOk : store.getCurrentSlot config = .ok current) (notLate : ¬ current < due) :
    (∃ block, store.blocks[attestation.data.beaconBlockRoot]? = some block ∧
      block.slot ≤ attestation.data.slot) ∧
    attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot ∧
    store.getCheckpointBlock attestation.data.beaconBlockRoot attestation.data.target.epoch =
      .ok attestation.data.target.root ∧
    ∃ current, store.getCurrentSlot config = .ok current ∧ attestation.data.slot < current := by
  refine ⟨⟨voted, block_ok_iff.mp votedOk, UInt64.not_lt.mp notFuture⟩, Classical.not_not.mp epoch,
    by rw [checkpointOk, Classical.not_not.mp same], current, currentOk, ?_⟩
  obtain ⟨-, dueNat⟩ := addChecked_ok_iff.mp (mapError_ok_iff.mp dueOk)
  have le := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp notLate)
  rw [UInt64.lt_iff_toNat_lt]
  simp only [UInt64.toNat_one] at dueNat
  omega

/-- An attestation that passes its checks votes for a known block.

Its slot is the slot of that block or later.

Its target is in the epoch of its slot, with the checkpoint block of the chain of its vote as root.

The current slot is after its slot. -/
theorem validateOnAttestation_ok {attestation : Attestation preset fork} {isFromBlock : Bool}
    (valid : store.validateOnAttestation config attestation isFromBlock = .ok ()) :
    (∃ block, store.blocks[attestation.data.beaconBlockRoot]? = some block ∧
      block.slot ≤ attestation.data.slot) ∧
    attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot ∧
    store.getCheckpointBlock attestation.data.beaconBlockRoot attestation.data.target.epoch =
      .ok attestation.data.target.root ∧
    ∃ current, store.getCurrentSlot config = .ok current ∧ attestation.data.slot < current := by
  unfold validateOnAttestation at valid
  cases isFromBlock <;> by_cases gloas : Fork.glamsterdam ≤ fork <;>
    simp only [gloas, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, bind_ok_iff,
      ite_throw_bind_ok, ite_throw_ok] at valid
  · obtain ⟨-, -, epoch, -, -, voted, votedOk, notFuture, -, -, checkpoint, checkpointOk, same,
      due, dueOk, current, currentOk, notLate⟩ := valid
    exact validateOnAttestation_facts epoch votedOk notFuture checkpointOk same dueOk currentOk
      notLate
  · obtain ⟨-, -, epoch, -, -, voted, votedOk, notFuture, checkpoint, checkpointOk, same,
      due, dueOk, current, currentOk, notLate⟩ := valid
    exact validateOnAttestation_facts epoch votedOk notFuture checkpointOk same dueOk currentOk
      notLate
  · obtain ⟨epoch, -, -, voted, votedOk, notFuture, -, -, checkpoint, checkpointOk, same,
      due, dueOk, current, currentOk, notLate⟩ := valid
    exact validateOnAttestation_facts epoch votedOk notFuture checkpointOk same dueOk currentOk
      notLate
  · obtain ⟨epoch, -, -, voted, votedOk, notFuture, checkpoint, checkpointOk, same,
      due, dueOk, current, currentOk, notLate⟩ := valid
    exact validateOnAttestation_facts epoch votedOk notFuture checkpointOk same dueOk currentOk
      notLate

/-- The check of the target epoch of an attestation against the clock, at a current epoch.

It passes exactly when the target is that epoch, or the one just before it.

Otherwise it fails with the target epoch as not recent.

So at epoch 0 only a target at epoch 0 passes. -/
theorem validateTargetEpochAgainstCurrentTime_eq {attestation : Attestation preset fork}
    {epoch : Epoch} (current : store.getCurrentStoreEpoch config = .ok epoch) :
    store.validateTargetEpochAgainstCurrentTime config attestation =
      if attestation.data.target.epoch = epoch ∨
          attestation.data.target.epoch.toNat + 1 = epoch.toNat then .ok ()
      else .error (.targetEpochNotRecent attestation.data.target.epoch epoch) := by
  have recent : (attestation.data.target.epoch = epoch ∨
      attestation.data.target.epoch = saturatingSub epoch 1) ↔
      (attestation.data.target.epoch = epoch ∨
        attestation.data.target.epoch.toNat + 1 = epoch.toNat) := by
    have sub := toNat_saturatingSub epoch 1
    simp only [← UInt64.toNat_inj, sub, UInt64.toNat_one]
    omega
  unfold validateTargetEpochAgainstCurrentTime
  rw [current]
  simp only [bind, Except.bind, pure, Except.pure, ← recent]
  split <;> simp_all [throw, throwThe, MonadExceptOf.throw]

/-- An attestation from the wire that passes its checks has a target in a recent epoch.

That epoch is the current epoch of the store, or the one just before it. -/
theorem validateOnAttestation_targetEpoch {attestation : Attestation preset fork}
    (valid : store.validateOnAttestation config attestation false = .ok ()) :
    ∃ epoch, store.getCurrentStoreEpoch config = .ok epoch ∧
      (attestation.data.target.epoch = epoch ∨
        attestation.data.target.epoch.toNat + 1 = epoch.toNat) := by
  unfold validateOnAttestation at valid
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok_iff] at valid
  obtain ⟨_, checked, -⟩ := valid
  cases current : store.getCurrentStoreEpoch config with
  | error e =>
    simp [validateTargetEpochAgainstCurrentTime, current, bind, Except.bind] at checked
  | ok epoch =>
    rw [validateTargetEpochAgainstCurrentTime_eq current] at checked
    refine ⟨epoch, rfl, ?_⟩
    split at checked
    · assumption
    · simp at checked

/-- An attestation that the store takes has the committees of its slot, as in a block.

They are read in the state of its target, which the store then keeps. -/
theorem onAttestation_committees {checks : SignatureChecks}
    {attestation : Attestation preset fork} {isFromBlock : Bool} {after : Store preset fork}
    (attested : store.onAttestation config checks attestation isFromBlock = .ok after) :
    ∃ targetState, after.checkpointStates[attestation.data.target]? = some targetState ∧
      checkAttestationCommittees targetState attestation = .ok () := by
  unfold onAttestation at attested
  simp only [bind_ok_iff] at attested
  obtain ⟨_, _, stored, _, targetState, found, _, mapped, indexed, _, valid, _, attested⟩ :=
    attested
  split at attested
  · simp only [pure, Except.pure, Except.ok.injEq] at attested
    subst attested
    refine ⟨targetState, ?_, ?_⟩
    · simpa [updateLatestMessages] using checkpointState_ok_iff.mp found
    · cases g : checkAttestationCommittees targetState attestation <;>
        simp_all [Except.mapError]
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at attested

/-- After an attestation, each of its voters that does not equivocate has a recent vote.

That vote is at the rank of the attestation's vote or later.

Its rank is the target epoch before Gloas, and the slot of the attestation from Gloas. -/
theorem onAttestation_voted {checks : SignatureChecks} {attestation : Attestation preset fork}
    {isFromBlock : Bool} {after : Store preset fork}
    (attested : store.onAttestation config checks attestation isFromBlock = .ok after) :
    ∃ targetState indexed, after.checkpointStates[attestation.data.target]? = some targetState ∧
      getIndexedAttestation targetState attestation = .ok indexed ∧
      ∀ i ∈ indexed.attestingIndices.data.toList, i ∉ after.equivocatingIndices →
        ∃ m, after.latestMessages[i]? = some m ∧
          (LatestMessage.ofAttestation attestation).rank ≤ m.rank := by
  unfold onAttestation at attested
  simp only [bind_ok_iff] at attested
  obtain ⟨_, _, stored, _, targetState, found, _, _, indexed, mapped, valid, _, attested⟩ :=
    attested
  split at attested
  · simp only [pure, Except.pure, Except.ok.injEq] at attested
    subst attested
    refine ⟨targetState, indexed, ?_, ?_, fun i voted honest => ?_⟩
    · simpa [updateLatestMessages] using checkpointState_ok_iff.mp found
    · cases g : getIndexedAttestation targetState attestation <;> simp_all [Except.mapError]
    · exact foldl_recordVote _ _ voted honest
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at attested

/-- From Gloas the vote of an attestation on the payload passes exactly in three cases.

Its index is 0 or 1, it is 0 in the slot of the block, and 1 only with a verified payload. -/
theorem validatePayloadVote_ok_iff {gloas : .glamsterdam ≤ fork}
    {attestation : Attestation preset fork} {voted : BeaconBlock preset fork} :
    store.validatePayloadVote gloas attestation voted = .ok () ↔
      (attestation.data.index = 0 ∨ attestation.data.index = 1) ∧
      (voted.slot = attestation.data.slot → attestation.data.index = 0) ∧
      (attestation.data.index = 1 →
        store.isPayloadVerified gloas attestation.data.beaconBlockRoot = true) := by
  unfold validatePayloadVote
  dsimp only
  have failed : ∀ {e : ForkChoiceError}, (throw e : Except ForkChoiceError Unit) ≠ .ok () :=
    fun h => by simp [throw, throwThe, MonadExceptOf.throw] at h
  split
  next bad =>
    refine ⟨fun h => absurd h failed, fun ⟨range, _⟩ => ?_⟩
    rcases range with zero | one
    · exact absurd zero bad.1
    · exact absurd one bad.2
  next bad =>
  split
  next same => exact ⟨fun h => absurd h failed, fun ⟨_, zero, _⟩ => absurd (zero same.1) same.2⟩
  next same =>
  split
  next unverified =>
    refine ⟨fun h => absurd h failed, fun ⟨_, _, verified⟩ => ?_⟩
    have notVerified := unverified.2
    rw [verified unverified.1] at notVerified
    exact absurd notVerified (by decide)
  next unverified =>
  refine ⟨fun _ => ⟨?_, fun slot => ?_, fun one => ?_⟩, fun _ => rfl⟩
  · exact Classical.byContradiction fun range =>
      bad ⟨fun h => range (.inl h), fun h => range (.inr h)⟩
  · exact Classical.byContradiction fun ne => same ⟨slot, ne⟩
  · cases verified : store.isPayloadVerified gloas attestation.data.beaconBlockRoot
    · exact absurd ⟨one, by simp [verified]⟩ unverified
    · rfl

/-- A vote of the payload committee for another slot than its block's changes nothing. -/
theorem onPayloadAttestationMessage_of_other_slot {checks : SignatureChecks}
    {gloas : .glamsterdam ≤ fork} {message : PayloadAttestationMessage} {isFromBlock : Bool}
    {state : BeaconState preset fork}
    (found : store.blockStates[message.data.beaconBlockRoot]? = some state)
    (other : message.data.slot ≠ state.slot) :
    store.onPayloadAttestationMessage config checks gloas message isFromBlock = .ok store := by
  simp [onPayloadAttestationMessage, blockState, found, other, bind, Except.bind, pure,
    Except.pure]

/-- A vote of the payload committee from a block does not read the signature checks. -/
theorem onPayloadAttestationMessage_from_block {checks checks' : SignatureChecks}
    {gloas : .glamsterdam ≤ fork} {message : PayloadAttestationMessage} :
    store.onPayloadAttestationMessage config checks gloas message true =
      store.onPayloadAttestationMessage config checks' gloas message true := by
  simp [onPayloadAttestationMessage]

/-- An accepted vote of the payload committee for the slot of its block sets its votes.

The validator holds at least one position in the committee of that slot.

At each of its positions, the store then holds both values of the vote for that block. -/
theorem onPayloadAttestationMessage_votes {checks : SignatureChecks}
    {gloas : .glamsterdam ≤ fork} {message : PayloadAttestationMessage} {isFromBlock : Bool}
    {state : BeaconState preset fork} {after : Store preset fork}
    (found : store.blockStates[message.data.beaconBlockRoot]? = some state)
    (same : message.data.slot = state.slot)
    (accepted : store.onPayloadAttestationMessage config checks gloas message isFromBlock =
      .ok after) :
    ∃ ptc timeliness availability, getPtc config state gloas message.data.slot = .ok ptc ∧
      ptcPositions ptc message.validatorIndex ≠ [] ∧
      (after.payloadTimelinessVote gloas)[message.data.beaconBlockRoot]? = some timeliness ∧
      (after.payloadDataAvailabilityVote gloas)[message.data.beaconBlockRoot]? =
        some availability ∧
      ∀ position ∈ ptcPositions ptc message.validatorIndex,
        timeliness[position] = some message.data.payloadPresent ∧
        availability[position] = some message.data.blobDataAvailable := by
  unfold onPayloadAttestationMessage at accepted
  rw [bind_ok_iff] at accepted
  obtain ⟨_, stateOk, accepted⟩ := accepted
  rw [blockState_ok_iff, found, Option.some.injEq] at stateOk
  subst stateOk
  simp only [same, ne_eq, not_true_eq_false, ↓reduceIte, bind_ok_iff, mapError_ok_iff] at accepted
  obtain ⟨ptc, ptcOk, first, firstOk, accepted⟩ := accepted
  have nonempty : ptcPositions ptc message.validatorIndex ≠ [] := by
    intro empty
    simp [empty, throw, throwThe, MonadExceptOf.throw] at firstOk
  -- Both kinds of vote end with the same record of the votes.
  replace accepted :
      store.recordPtcVotes gloas message.data (ptcPositions ptc message.validatorIndex) =
        .ok after := by
    cases isFromBlock
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok_iff] at accepted
      obtain ⟨_, -, accepted⟩ := accepted
      exact accepted
    · simpa using accepted
  unfold recordPtcVotes at accepted
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  obtain ⟨timeliness, -, availability, -, rfl⟩ := accepted
  refine ⟨ptc, setPtcVotes timeliness (ptcPositions ptc message.validatorIndex)
    message.data.payloadPresent, setPtcVotes availability
    (ptcPositions ptc message.validatorIndex) message.data.blobDataAvailable,
    same ▸ ptcOk, nonempty, by simp, by simp, fun position mem =>
    ⟨setPtcVotes_get_of_mem mem, setPtcVotes_get_of_mem mem⟩⟩

/-- The votes of the payload committee in a block change nothing at slot 0. -/
theorem notifyPtcMessages_of_zero {checks : SignatureChecks} {gloas : .glamsterdam ≤ fork}
    {state : BeaconState preset fork} {attestations : List (PayloadAttestation preset)}
    (zero : state.slot = 0) :
    store.notifyPtcMessages config checks gloas state attestations = .ok store := by
  simp [notifyPtcMessages, zero, pure, Except.pure]

/-- Recording an envelope changes at most the answers on the inclusion lists. -/
theorem recordEnvelopeInclusionListSatisfaction_frame {sources : BlockSources preset fork}
    {root : Root}
    {payload : ExecutionPayload preset fork} {recorded : Store preset fork}
    (record : store.recordEnvelopeInclusionListSatisfaction sources root payload = .ok recorded) :
    ∃ satisfaction, recorded = { store with payloadInclusionListSatisfaction := satisfaction } := by
  unfold recordEnvelopeInclusionListSatisfaction at record
  split at record
  · unfold recordPayloadInclusionListSatisfaction at record
    simp only [bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at record
    obtain ⟨_, _, _, _, _, _, rfl⟩ := record
    exact ⟨_, rfl⟩
  · simp only [pure, Except.pure, Except.ok.injEq] at record
    exact ⟨_, record.symm⟩

/-- From Heze, an envelope for a block whose payload the store holds leaves the store as is. -/
theorem onExecutionPayloadEnvelope_of_known {checks : SignatureChecks}
    {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork} (heze : .hegota ≤ fork)
    {signed : SignedExecutionPayloadEnvelope preset fork}
    (known : store.isPayloadVerified gloas signed.message.beaconBlockRoot = true) :
    store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok store := by
  simp [onExecutionPayloadEnvelope, heze, known, pure, Except.pure]

/-- A payload new to the store, or any payload before Heze, is not skipped by the handler. -/
private theorem not_known_of_fresh {gloas : .glamsterdam ≤ fork} {root : Root}
    (fresh : .hegota ≤ fork → store.isPayloadVerified gloas root = false) :
    ¬ (.hegota ≤ fork ∧ store.isPayloadVerified gloas root = true) :=
  fun ⟨heze, known⟩ => by simp [fresh heze] at known

/-- An accepted envelope for a new payload names a block whose state the store holds.

The store then keeps the envelope at the root of its block.

From Heze it also records whether the payload satisfied its inclusion lists.

Nothing else in the store changes. -/
theorem onExecutionPayloadEnvelope_ok {checks : SignatureChecks}
    {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} {after : Store preset fork}
    -- From Heze, the store holds no payload for this block yet.
    (fresh : .hegota ≤ fork →
      store.isPayloadVerified gloas signed.message.beaconBlockRoot = false)
    (accepted : store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after) :
    ∃ state, store.blockStates[signed.message.beaconBlockRoot]? = some state ∧
      -- The data of the payload is available against the bid in that state.
      validatePayloadData config sources signed.message.beaconBlockRoot
        (state.latestExecutionPayloadBid gloas) = .ok () ∧
      -- The envelope passes its checks against that state.
      verifyExecutionPayloadEnvelope config checks sources.engine state gloas signed = .ok () ∧
      -- From Heze the store records the answer on the inclusion lists.
      ∃ recorded,
        store.recordEnvelopeInclusionListSatisfaction sources signed.message.beaconBlockRoot
          signed.message.payload = .ok recorded ∧
        after = { recorded with payloads := fun _ =>
          (recorded.payloads gloas).insert signed.message.beaconBlockRoot signed.message } := by
  unfold onExecutionPayloadEnvelope at accepted
  simp only [not_known_of_fresh fresh, ite_false, bind_ok_iff, mapError_ok_iff, pure, Except.pure,
    Except.ok.injEq] at accepted
  obtain ⟨state, found, available, data, checked, verified, recorded, record, rfl⟩ := accepted
  cases available
  cases checked
  exact ⟨state, blockState_ok_iff.mp found, data, verified, recorded, record, rfl⟩

/-- With every check passed, the handler keeps the envelope in the recorded store.

With the theorem above, this makes acceptance an equivalence. -/
theorem onExecutionPayloadEnvelope_of_ok {checks : SignatureChecks}
    {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} {state : BeaconState preset fork}
    -- From Heze, the store holds no payload for this block yet.
    (fresh : .hegota ≤ fork →
      store.isPayloadVerified gloas signed.message.beaconBlockRoot = false)
    {recorded : Store preset fork}
    (found : store.blockStates[signed.message.beaconBlockRoot]? = some state)
    (data : validatePayloadData config sources signed.message.beaconBlockRoot
      (state.latestExecutionPayloadBid gloas) = .ok ())
    (verified : verifyExecutionPayloadEnvelope config checks sources.engine state gloas signed =
      .ok ())
    (record : store.recordEnvelopeInclusionListSatisfaction sources signed.message.beaconBlockRoot
      signed.message.payload = .ok recorded) :
    store.onExecutionPayloadEnvelope config checks sources gloas signed =
      .ok { recorded with payloads := fun _ =>
        (recorded.payloads gloas).insert signed.message.beaconBlockRoot signed.message } := by
  simp [onExecutionPayloadEnvelope, not_known_of_fresh fresh, blockState_ok_iff.mpr found, data,
    verified, record, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- An envelope for a new payload, of a block whose state the store does not hold, is an error. -/
theorem onExecutionPayloadEnvelope_of_unknown {checks : SignatureChecks}
    {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork}
    -- From Heze, the store holds no payload for this block yet.
    (fresh : .hegota ≤ fork →
      store.isPayloadVerified gloas signed.message.beaconBlockRoot = false)
    (missing : store.blockStates[signed.message.beaconBlockRoot]? = none) :
    store.onExecutionPayloadEnvelope config checks sources gloas signed =
      .error (.unknownBlockState signed.message.beaconBlockRoot) := by
  simp [onExecutionPayloadEnvelope, not_known_of_fresh fresh, blockState, missing, throw, throwThe,
    MonadExceptOf.throw, bind, Except.bind]

/-- For a new payload with its state held, an error of the data check is the handler's error. -/
theorem onExecutionPayloadEnvelope_of_data_error {checks : SignatureChecks}
    {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} {state : BeaconState preset fork}
    -- From Heze, the store holds no payload for this block yet.
    (fresh : .hegota ≤ fork →
      store.isPayloadVerified gloas signed.message.beaconBlockRoot = false)
    {e : ForkChoiceError}
    (found : store.blockStates[signed.message.beaconBlockRoot]? = some state)
    (data : validatePayloadData config sources signed.message.beaconBlockRoot
      (state.latestExecutionPayloadBid gloas) = .error e) :
    store.onExecutionPayloadEnvelope config checks sources gloas signed = .error e := by
  simp [onExecutionPayloadEnvelope, not_known_of_fresh fresh, blockState_ok_iff.mpr found, data,
    bind, Except.bind]

/-- From Gloas, an accepted envelope whose bid has blobs has every sampled column.

From Heze the payload must be new.

Each of them is among the columns that the source returns, each valid against the bid. -/
theorem onExecutionPayloadEnvelope_sampled {checks : SignatureChecks}
    {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} {state : BeaconState preset fork}
    {after : Store preset fork}
    -- From Heze, the store holds no payload for this block yet.
    (fresh : .hegota ≤ fork →
      store.isPayloadVerified gloas signed.message.beaconBlockRoot = false)
    (found : store.blockStates[signed.message.beaconBlockRoot]? = some state)
    (blobs : (state.latestExecutionPayloadBid gloas).blobKzgCommitments.data.size ≠ 0)
    (accepted : store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after) :
    ∃ sidecars, sources.columns signed.message.beaconBlockRoot = some sidecars ∧
      ∀ column ∈ sources.sampled signed.message.beaconBlockRoot,
        ∃ sidecar ∈ sidecars, sidecar.index = column ∧
          isDataColumnSidecarOfBlock preset sidecar signed.message.beaconBlockRoot = true ∧
          verifyDataColumnSidecar preset config sidecar
              (fun _ => (state.latestExecutionPayloadBid gloas).blobKzgCommitments) = true ∧
            verifyDataColumnSidecarKzgProofs sources.setup sidecar
              (fun _ => (state.latestExecutionPayloadBid gloas).blobKzgCommitments) = true := by
  obtain ⟨held, heldFound, data, -⟩ := onExecutionPayloadEnvelope_ok fresh accepted
  rw [found, Option.some.injEq] at heldFound
  subst heldFound
  -- The payload passed the sampled check against the commitments of its bid.
  unfold validatePayloadData at data
  exact sampledColumnsAvailable_sampled blobs (unless_ok_iff.mp data)

/-- From Gloas, an envelope for a new payload whose bid has blobs fails without a sampled column.

The error is that the columns of the block are unavailable. -/
theorem onExecutionPayloadEnvelope_of_missing {checks : SignatureChecks}
    {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} {state : BeaconState preset fork}
    {sidecars : Array (DataColumnSidecar preset fork)} {column : DataAvailability.ColumnIndex}
    -- From Heze, the store holds no payload for this block yet.
    (fresh : .hegota ≤ fork →
      store.isPayloadVerified gloas signed.message.beaconBlockRoot = false)
    (found : store.blockStates[signed.message.beaconBlockRoot]? = some state)
    (blobs : (state.latestExecutionPayloadBid gloas).blobKzgCommitments.data.size ≠ 0)
    (returned : sources.columns signed.message.beaconBlockRoot = some sidecars)
    (sampledColumn : column ∈ sources.sampled signed.message.beaconBlockRoot)
    (missing : ∀ sidecar ∈ sidecars, sidecar.index ≠ column) :
    store.onExecutionPayloadEnvelope config checks sources gloas signed =
      .error (.columnsUnavailable signed.message.beaconBlockRoot) :=
  onExecutionPayloadEnvelope_of_data_error fresh found
    (validatePayloadData_of_missing blobs returned sampledColumn missing)

/-- From Gloas, a node that samples at least its sampling columns gets each column it custodies.

This holds for an accepted envelope whose bid has blobs (from Heze, of a new payload), each valid.
-/
theorem onExecutionPayloadEnvelope_custody {checks : SignatureChecks}
    {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} {state : BeaconState preset fork}
    {after : Store preset fork}
    {nodeId : DataAvailability.NodeID} {custodyGroupCount : UInt64} {fuel fuel' : Nat}
    {custody sampling : List DataAvailability.ColumnIndex}
    -- From Heze, the store holds no payload for this block yet.
    (fresh : .hegota ≤ fork →
      store.isPayloadVerified gloas signed.message.beaconBlockRoot = false)
    (found : store.blockStates[signed.message.beaconBlockRoot]? = some state)
    (blobs : (state.latestExecutionPayloadBid gloas).blobKzgCommitments.data.size ≠ 0)
    (custodied : DataAvailability.getCustodyColumns config preset nodeId custodyGroupCount fuel =
      .ok custody)
    (computed : DataAvailability.getSamplingColumns config preset nodeId custodyGroupCount fuel' =
      .ok sampling)
    (covers : ∀ column ∈ sampling, column ∈ sources.sampled signed.message.beaconBlockRoot)
    (accepted : store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after) :
    ∃ sidecars, sources.columns signed.message.beaconBlockRoot = some sidecars ∧
      ∀ column ∈ custody, ∃ sidecar ∈ sidecars, sidecar.index = column ∧
        isDataColumnSidecarOfBlock preset sidecar signed.message.beaconBlockRoot = true ∧
        verifyDataColumnSidecar preset config sidecar
            (fun _ => (state.latestExecutionPayloadBid gloas).blobKzgCommitments) = true ∧
          verifyDataColumnSidecarKzgProofs sources.setup sidecar
            (fun _ => (state.latestExecutionPayloadBid gloas).blobKzgCommitments) = true := by
  obtain ⟨sidecars, columnsFound, all⟩ :=
    onExecutionPayloadEnvelope_sampled fresh found blobs accepted
  exact ⟨sidecars, columnsFound, fun column member => all column (covers column
    (DataAvailability.custodyColumns_subset_samplingColumns custodied computed column member))⟩

/-- For a new payload with the state and the data, an envelope that fails is a transition error. -/
theorem onExecutionPayloadEnvelope_of_invalid {checks : SignatureChecks}
    {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} {state : BeaconState preset fork}
    -- From Heze, the store holds no payload for this block yet.
    (fresh : .hegota ≤ fork →
      store.isPayloadVerified gloas signed.message.beaconBlockRoot = false)
    {e : TransitionError}
    (found : store.blockStates[signed.message.beaconBlockRoot]? = some state)
    (data : validatePayloadData config sources signed.message.beaconBlockRoot
      (state.latestExecutionPayloadBid gloas) = .ok ())
    (invalid : verifyExecutionPayloadEnvelope config checks sources.engine state gloas signed =
      .error e) :
    store.onExecutionPayloadEnvelope config checks sources gloas signed =
      .error (.transition e) := by
  simp [onExecutionPayloadEnvelope, not_known_of_fresh fresh, blockState_ok_iff.mpr found, data,
    invalid, Except.mapError, bind, Except.bind]

/-- For a new payload past every check, an error of the record step is the error of the handler. -/
theorem onExecutionPayloadEnvelope_of_record_error {checks : SignatureChecks}
    {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} {state : BeaconState preset fork}
    -- From Heze, the store holds no payload for this block yet.
    (fresh : .hegota ≤ fork →
      store.isPayloadVerified gloas signed.message.beaconBlockRoot = false)
    {e : ForkChoiceError}
    (found : store.blockStates[signed.message.beaconBlockRoot]? = some state)
    (data : validatePayloadData config sources signed.message.beaconBlockRoot
      (state.latestExecutionPayloadBid gloas) = .ok ())
    (verified : verifyExecutionPayloadEnvelope config checks sources.engine state gloas signed =
      .ok ())
    (failed : store.recordEnvelopeInclusionListSatisfaction sources signed.message.beaconBlockRoot
      signed.message.payload = .error e) :
    store.onExecutionPayloadEnvelope config checks sources gloas signed = .error e := by
  simp [onExecutionPayloadEnvelope, not_known_of_fresh fresh, blockState_ok_iff.mpr found, data,
    verified, failed, Except.mapError, bind, Except.bind]

/-- From Heze: recording for a block that the store does not hold is an error. -/
theorem recordPayloadInclusionListSatisfaction_of_unknown {sources : BlockSources preset fork}
    {heze : .hegota ≤ fork} {root : Root} {payload : ExecutionPayload preset fork}
    (missing : store.blocks[root]? = none) :
    store.recordPayloadInclusionListSatisfaction sources heze root payload =
      .error (.unknownBlock root) := by
  simp [recordPayloadInclusionListSatisfaction, Store.block, missing, throw, throwThe,
    MonadExceptOf.throw, bind, Except.bind]

/-- From Heze: a block at slot 0 has no slot before it, so recording underflows. -/
theorem recordPayloadInclusionListSatisfaction_of_zero {sources : BlockSources preset fork}
    {heze : .hegota ≤ fork} {root : Root} {payload : ExecutionPayload preset fork}
    {block : BeaconBlock preset fork} (found : store.blocks[root]? = some block)
    (zero : block.slot = 0) :
    store.recordPayloadInclusionListSatisfaction sources heze root payload =
      .error (.arith (.underflow 0 1)) := by
  simp [recordPayloadInclusionListSatisfaction, Store.block, found, zero, subChecked,
    Except.mapError, bind, Except.bind, pure, Except.pure]

/-- From Heze: an error of the walk to the dependent root of the slot before is the error. -/
theorem recordPayloadInclusionListSatisfaction_of_dependent_error
    {sources : BlockSources preset fork} {heze : .hegota ≤ fork} {root : Root}
    {payload : ExecutionPayload preset fork} {block : BeaconBlock preset fork} {slot : Slot}
    {e : ForkChoiceError} (found : store.blocks[root]? = some block)
    (previous : subChecked block.slot 1 = .ok slot)
    (failed : store.getShufflingDependentRoot root (computeEpochAtSlot preset slot) = .error e) :
    store.recordPayloadInclusionListSatisfaction sources heze root payload = .error e := by
  simp [recordPayloadInclusionListSatisfaction, Store.block, found, previous, failed,
    Except.mapError, bind, Except.bind, pure, Except.pure]

/-- From Heze: recording stores the answer of the execution layer for the block.

The answer is on the payload and the timely transactions of the slot before the block.

They are those of the dependent root of that slot, on the chain of the block. -/
theorem recordPayloadInclusionListSatisfaction_of_ok {sources : BlockSources preset fork}
    {heze : .hegota ≤ fork} {root : Root} {payload : ExecutionPayload preset fork}
    {block : BeaconBlock preset fork} {slot : Slot} {dependentRoot : Root}
    (found : store.blocks[root]? = some block) (previous : subChecked block.slot 1 = .ok slot)
    (dependent : store.getShufflingDependentRoot root (computeEpochAtSlot preset slot) =
      .ok dependentRoot) :
    store.recordPayloadInclusionListSatisfaction sources heze root payload =
      .ok { store with
        payloadInclusionListSatisfaction := fun _ =>
          (store.payloadInclusionListSatisfaction heze).insert root
            (sources.inclusionListSatisfied payload
              ((store.inclusionLists heze).transactions slot dependentRoot true)) } := by
  simp [recordPayloadInclusionListSatisfaction, Store.block, found, previous, dependent,
    Except.mapError, bind, Except.bind, pure, Except.pure]

/-- After an accepted envelope, the payload of its block counts as verified. -/
theorem onExecutionPayloadEnvelope_verified {checks : SignatureChecks}
    {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} {after : Store preset fork}
    (accepted : store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after) :
    after.isPayloadVerified gloas signed.message.beaconBlockRoot = true := by
  by_cases known : .hegota ≤ fork ∧
      store.isPayloadVerified gloas signed.message.beaconBlockRoot = true
  · rw [onExecutionPayloadEnvelope_of_known known.1 known.2, Except.ok.injEq] at accepted
    exact accepted ▸ known.2
  · obtain ⟨_, _, _, _, _, _, rfl⟩ :=
      onExecutionPayloadEnvelope_ok (fun heze => by simpa [heze] using known) accepted
    simp [isPayloadVerified]

/-- After an accepted envelope, the verified payloads are those before and that of its block. -/
theorem onExecutionPayloadEnvelope_isPayloadVerified_iff {checks : SignatureChecks}
    {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} {after : Store preset fork}
    (accepted : store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after)
    (root : Root) :
    after.isPayloadVerified gloas root = true ↔
      store.isPayloadVerified gloas root = true ∨ root = signed.message.beaconBlockRoot := by
  by_cases known : .hegota ≤ fork ∧
      store.isPayloadVerified gloas signed.message.beaconBlockRoot = true
  · rw [onExecutionPayloadEnvelope_of_known known.1 known.2, Except.ok.injEq] at accepted
    subst accepted
    constructor
    · exact .inl
    · rintro (verified | rfl)
      · exact verified
      · exact known.2
  · obtain ⟨_, _, _, _, recorded, record, rfl⟩ :=
      onExecutionPayloadEnvelope_ok (fun heze => by simpa [heze] using known) accepted
    obtain ⟨_, rfl⟩ := recordEnvelopeInclusionListSatisfaction_frame record
    by_cases same : root = signed.message.beaconBlockRoot
    · subst same
      simp [isPayloadVerified, Std.TreeMap.contains_insert]
    · simp [isPayloadVerified, Std.TreeMap.contains_insert, same, Ne.symm same]

/-- From Heze: for a new payload, an accepted envelope stores the answer of the execution layer.

The answer is for the payload and the timely transactions of the slot before its block.

They are those of the dependent root of that slot, on the chain of the block. -/
theorem onExecutionPayloadEnvelope_inclusionListSatisfied {checks : SignatureChecks}
    {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork} (heze : .hegota ≤ fork)
    {signed : SignedExecutionPayloadEnvelope preset fork} {after : Store preset fork}
    -- The store holds no payload for this block yet.
    (fresh : store.isPayloadVerified gloas signed.message.beaconBlockRoot = false)
    (accepted : store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after) :
    ∃ block slot dependentRoot, store.blocks[signed.message.beaconBlockRoot]? = some block ∧
      subChecked block.slot 1 = .ok slot ∧
      store.getShufflingDependentRoot signed.message.beaconBlockRoot
        (computeEpochAtSlot preset slot) = .ok dependentRoot ∧
      after.isPayloadInclusionListSatisfied heze signed.message.beaconBlockRoot =
        .ok (sources.inclusionListSatisfied signed.message.payload
          ((store.inclusionLists heze).transactions slot dependentRoot true)) := by
  obtain ⟨_, _, _, _, recorded, record, rfl⟩ :=
    onExecutionPayloadEnvelope_ok (fun _ => fresh) accepted
  simp only
    [recordEnvelopeInclusionListSatisfaction, heze, dite_true,
      recordPayloadInclusionListSatisfaction, Store.block,
    bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at record
  obtain ⟨block, found, slot, sub, dependentRoot, dependent, rfl⟩ := record
  refine ⟨block, slot, dependentRoot, ?_, sub, dependent, ?_⟩
  · revert found
    split <;> simp_all [throw, throwThe, MonadExceptOf.throw]
  · simp [isPayloadInclusionListSatisfied, isPayloadVerified, pure, Except.pure]

/-- From Heze: an inclusion list that passes its checks passed those of its sender.

Its dependent block may fix the committee of its slot, and that block's state is known.

In that state, advanced to the start of the lookahead, its sender sits on the committee.

The sender signed it with its key in that state. -/
theorem checkInclusionList_ok {checks : SignatureChecks} {signed : SignedInclusionList preset}
    {timely : Bool} (passed : store.checkInclusionList config checks signed = .ok timely) :
    ∃ dependentSlot start dependentState state committee,
      computeShufflingDependentSlot preset (computeEpochAtSlot preset signed.message.slot) =
        .ok dependentSlot ∧
      store.isValidDependentRoot config signed.message.dependentRoot dependentSlot = .ok true ∧
      store.blockStates[signed.message.dependentRoot]? = some dependentState ∧
      computeShufflingLookaheadStartSlot preset (computeEpochAtSlot preset signed.message.slot) =
        .ok start ∧
      lookaheadState config checks dependentState start = .ok state ∧
      getInclusionListCommittee state signed.message.slot = .ok committee ∧
      signed.message.validatorIndex ∈ committee.toList ∧
      isValidInclusionListSignature config state signed = .ok true := by
  unfold checkInclusionList at passed
  simp only [bind_ok_iff, mapError_ok_iff, ensure_ok_iff] at passed
  obtain ⟨_, -, -, -, _, -, -, -, -, -, -, -, _, -, dependentState, held, dependentSlot, dependent,
    -, -, possible, checked, -, rfl, start, started, state, advanced, committee, made, -, seated,
    valid, signature, _, isValid, -⟩ := passed
  subst isValid
  exact ⟨dependentSlot, start, dependentState, state, committee, dependent, checked,
    blockState_ok_iff.mp held, started, advanced, made, seated, signature⟩

/-- From Heze: an accepted inclusion list passed its checks, and the store then keeps it.

Nothing else in the store changes. -/
theorem onInclusionList_ok {checks : SignatureChecks} (heze : .hegota ≤ fork)
    {signed : SignedInclusionList preset} {after : Store preset fork}
    (accepted : store.onInclusionList config checks heze signed = .ok after) :
    ∃ timely, store.checkInclusionList config checks signed = .ok timely ∧
      after = { store with inclusionLists := fun _ =>
        (store.inclusionLists heze).processInclusionList signed timely } := by
  unfold onInclusionList at accepted
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  obtain ⟨timely, checked, rfl⟩ := accepted
  exact ⟨timely, checked, rfl⟩

/-- An accepted envelope changes at most the envelopes and the answers on the inclusion lists. -/
theorem onExecutionPayloadEnvelope_changes {checks : SignatureChecks}
    {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} {after : Store preset fork}
    (accepted : store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after) :
    ∃ satisfaction payloads, after =
      { store with payloadInclusionListSatisfaction := satisfaction, payloads := payloads } := by
  by_cases known : .hegota ≤ fork ∧
      store.isPayloadVerified gloas signed.message.beaconBlockRoot = true
  · rw [onExecutionPayloadEnvelope_of_known known.1 known.2, Except.ok.injEq] at accepted
    exact ⟨_, _, accepted.symm⟩
  · obtain ⟨_, _, _, _, _, record, rfl⟩ :=
      onExecutionPayloadEnvelope_ok (fun heze => by simpa [heze] using known) accepted
    obtain ⟨_, rfl⟩ := recordEnvelopeInclusionListSatisfaction_frame record
    exact ⟨_, _, rfl⟩

/-- From Heze: the handler never changes the answer on the lists for a payload the store holds. -/
theorem onExecutionPayloadEnvelope_isPayloadInclusionListSatisfied_of_known
    {checks : SignatureChecks} {sources : BlockSources preset fork}
    {gloas : .glamsterdam ≤ fork} (heze : .hegota ≤ fork)
    {signed : SignedExecutionPayloadEnvelope preset fork} {after : Store preset fork}
    {root : Root} (known : store.isPayloadVerified gloas root = true)
    (accepted : store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after) :
    after.isPayloadInclusionListSatisfied heze root =
      store.isPayloadInclusionListSatisfied heze root := by
  by_cases held : store.isPayloadVerified gloas signed.message.beaconBlockRoot = true
  · rw [onExecutionPayloadEnvelope_of_known heze held, Except.ok.injEq] at accepted
    rw [accepted]
  -- An envelope for another payload records its answer at another root.
  have other : signed.message.beaconBlockRoot ≠ root := fun same => held (same ▸ known)
  obtain ⟨_, _, _, _, recorded, record, rfl⟩ :=
    onExecutionPayloadEnvelope_ok (fun _ => by simpa using held) accepted
  simp only
    [recordEnvelopeInclusionListSatisfaction, heze, dite_true,
      recordPayloadInclusionListSatisfaction, Store.block,
    bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at record
  obtain ⟨_, -, _, -, _, -, rfl⟩ := record
  simp [isPayloadInclusionListSatisfied, isPayloadVerified, Std.TreeMap.getElem?_insert,
    Std.TreeMap.contains_insert, other]

/-- An accepted envelope lowers no epoch, and keeps the blocks and their states. -/
theorem onExecutionPayloadEnvelope_frame {checks : SignatureChecks}
    {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} {after : Store preset fork}
    (accepted : store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after) :
    store.CheckpointsAdvance after ∧ after.blocks = store.blocks ∧
      after.blockStates = store.blockStates := by
  obtain ⟨_, _, rfl⟩ := onExecutionPayloadEnvelope_changes accepted
  exact ⟨CheckpointsAdvance.refl _, rfl, rfl⟩

/-- From Heze: an accepted inclusion list lowers no epoch, and keeps the blocks and their states. -/
theorem onInclusionList_frame {checks : SignatureChecks} {heze : .hegota ≤ fork}
    {signed : SignedInclusionList preset} {after : Store preset fork}
    (accepted : store.onInclusionList config checks heze signed = .ok after) :
    store.CheckpointsAdvance after ∧ after.blocks = store.blocks ∧
      after.blockStates = store.blockStates := by
  obtain ⟨_, _, rfl⟩ := onInclusionList_ok heze accepted
  exact ⟨CheckpointsAdvance.refl _, rfl, rfl⟩

/-- From Gloas, an accepted envelope keeps the clock. -/
theorem onExecutionPayloadEnvelope_sameClock {checks : SignatureChecks}
    {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} {after : Store preset fork}
    (accepted : store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after) :
    SameClock store after := by
  obtain ⟨_, _, rfl⟩ := onExecutionPayloadEnvelope_changes accepted
  exact ⟨rfl, rfl⟩

/-- From Heze, an accepted inclusion list keeps the clock. -/
theorem onInclusionList_sameClock {checks : SignatureChecks} {heze : .hegota ≤ fork}
    {signed : SignedInclusionList preset} {after : Store preset fork}
    (accepted : store.onInclusionList config checks heze signed = .ok after) :
    SameClock store after := by
  obtain ⟨_, _, rfl⟩ := onInclusionList_ok heze accepted
  exact ⟨rfl, rfl⟩

/-- From Gloas: the rule for a possible dependent block, once the head is computed.

A block may be the last one at or before a slot when it is the head.

It may also be when a known block after the slot has it as parent.

Such a block may fix the proposers of that slot.

The rule fails exactly when the head fails. -/
theorem isValidDependentRoot_ok_iff {root : Root} {dependentSlot : Slot} {possible : Bool} :
    store.isValidDependentRoot config root dependentSlot = .ok possible ↔
      ∃ head, store.getHead config = .ok head ∧
        (possible = true ↔ root = head.root ∨ ∃ childRoot : Root, ∃ child : BeaconBlock preset fork,
          store.blocks[childRoot]? = some child ∧ child.parentRoot = root ∧
            dependentSlot < child.slot) := by
  unfold isValidDependentRoot
  cases headOk : store.getHead config with
  | error e => simp [bind, Except.bind]
  | ok head =>
    simp only [bind, Except.bind, Except.ok.injEq, exists_eq_left']
    split
    · rename_i isHead
      cases possible <;> simp [pure, Except.pure, isHead]
    · rename_i isHead
      cases possible <;> simp [pure, Except.pure, isHead, List.any_eq_true,
        Std.TreeMap.mem_toList_iff_getElem?_eq_some]

end Store

end EthLib.Consensus
