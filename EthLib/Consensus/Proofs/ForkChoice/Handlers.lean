module

public import EthLib.Base.Except
public import EthLib.Consensus.ForkChoice.Handlers
public import EthLib.Consensus.Proofs.DataAvailability.Sampling
public import EthLib.Consensus.Proofs.ForkChoice.Head
public import EthLib.Consensus.Proofs.Time
import EthLib.Consensus.Proofs.Transition.StateTransition

/-!
# Proofs: the handlers of the fork choice

What each handler of the store keeps, changes and checks, from a tick to a payload envelope.

No handler lowers the epoch of the justified or of the finalized checkpoint.

A tick sets the clock to its time.

Every other handler keeps the clock.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-- From a state before the first slot, a lookahead ends where processing slots to that slot ends.

From a state at or after the first slot, it ends at that state. -/
theorem lookaheadState_eq_ok_iff {config : Config} {checks : SignatureChecks}
    {base state : BeaconState preset fork} {firstSlot : Slot} :
    lookaheadState config checks base firstSlot = .ok state ↔
      (base.slot < firstSlot ∧ processSlots config checks base firstSlot = .ok state) ∨
        (firstSlot ≤ base.slot ∧ state = base) := by
  by_cases below : base.slot < firstSlot
  · simp only [lookaheadState, below, ↓reduceIte, mapError_ok_iff, true_and,
      UInt64.not_le.mpr below, false_and, or_false]
  · simp only [lookaheadState, below, ↓reduceIte, false_and, false_or, UInt64.not_lt.mp below,
      true_and, pure, Except.pure, Except.ok.injEq, eq_comm]

/-- A lookahead state from a state at or before a slot is at that slot. -/
theorem lookaheadState_slot {config : Config} {checks : SignatureChecks}
    {base state : BeaconState preset fork} {firstSlot : Slot} (early : base.slot ≤ firstSlot)
    (computed : lookaheadState config checks base firstSlot = .ok state) :
    state.slot = firstSlot := by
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

/-- From Fulu, a block of the disabled epoch or later that EIP-8560 allows has no attester slashing.

EIP-8560, §Blocks. -/
theorem attesterSlashings_empty_of_attesterSlashingsAllowed {config : Config}
    {block : BeaconBlock preset fork}
    -- The block meets the rule of attester slashings of EIP-8560.
    (allowed : attesterSlashingsAllowed config block = true)
    -- The fork is Fulu or later.
    (fulu : .fusaka ≤ fork)
    -- The block is of the disabled epoch or later.
    (disabled : config.ATTESTER_SLASHINGS_DISABLED_EPOCH ≤ computeEpochAtSlot preset block.slot) :
    -- The block carries no attester slashing.
    block.body.attesterSlashings.data.isEmpty = true := by
  simpa [attesterSlashingsAllowed, fulu, UInt64.not_lt.mpr disabled] using allowed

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
-/
theorem updateUnrealizedCheckpoints_eq (s : Store preset fork) (j f : Checkpoint) :
    -- The result is the store `s` with only its two unrealized checkpoints set.
    s.updateUnrealizedCheckpoints j f = { s with
      -- The unrealized justified checkpoint becomes `j` when the epoch of `j` is greater.
      unrealizedJustifiedCheckpoint :=
        if s.unrealizedJustifiedCheckpoint.epoch < j.epoch then j
        else s.unrealizedJustifiedCheckpoint
      -- The unrealized finalized checkpoint becomes `f` when the epoch of `f` is greater.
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

/-- The tip pulled up to its epoch's end lowers neither epoch, keeps blocks, states and clock. -/
theorem computePulledUpTip_frame {root : Root} {after : Store preset fork}
    -- Pulling up the tip at `root` succeeds with the store `after`.
    (pulled : store.computePulledUpTip config root = .ok after) :
    -- The justified and the finalized checkpoints each stay or move to a greater epoch.
    store.CheckpointsAdvance after ∧
      -- The blocks stay.
      after.blocks = store.blocks ∧
      -- The block states stay.
      after.blockStates = store.blockStates ∧
      -- The time and the genesis time stay.
      SameClock store after ∧
      -- The store holds a state of the tip.
      ∃ state counted, store.blockStates[root]? = some state ∧
        -- It runs justification and finalization on the held state of the tip.
        processJustificationAndFinalization state = .ok counted ∧ ∃ moved : Store preset fork,
          -- The result updates the unrealized checkpoints of the store.
          (moved = store.updateUnrealizedCheckpoints counted.currentJustifiedCheckpoint
              counted.finalizedCheckpoint ∨
            -- It may also update the realized checkpoints with that result.
            moved = (store.updateUnrealizedCheckpoints counted.currentJustifiedCheckpoint
              counted.finalizedCheckpoint).updateCheckpoints counted.currentJustifiedCheckpoint
                counted.finalizedCheckpoint) ∧
          -- The four checkpoints of `after`, realized and unrealized, are those of that store.
          SameCheckpoints moved after ∧
          -- The tip's unrealized justification becomes that result's current justified checkpoint.
          after.unrealizedJustifications =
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

/-- A tick within a slot sets the clock to its time, keeps the blocks and lowers no epoch. -/
theorem onTickPerSlot_frame {timeMs : UInt64} {after : Store preset fork}
    -- The tick to the time `timeMs` succeeds with the store `after`.
    (ticked : store.onTickPerSlot config timeMs = .ok after) :
    -- The clock is at the time of the tick.
    after.timeMs = timeMs ∧
      -- The time of genesis stays.
      after.genesisTimeMs = store.genesisTimeMs ∧
      -- The justified and the finalized checkpoints each stay or move to a greater epoch.
      store.CheckpointsAdvance after ∧
      -- The blocks and the states after them stay.
      after.blocks = store.blocks ∧ after.blockStates = store.blockStates ∧
      -- Some store `moved` is the store, or the store with its unrealized checkpoints realized.
      ∃ moved : Store preset fork, (moved = store ∨ moved = store.updateCheckpoints
          store.unrealizedJustifiedCheckpoint store.unrealizedFinalizedCheckpoint) ∧
        -- The four checkpoints after the tick are those of `moved`.
        SameCheckpoints moved after ∧
        -- The unrealized justifications of the blocks stay.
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

/-- Promote an unrealized checkpoint when the epoch advances and its epoch is greater. -/
private def selectNewer (before after : Epoch) (current unrealized : Checkpoint) : Checkpoint :=
  if before < after ∧ current.epoch < unrealized.epoch then unrealized else current

/-- The store after advancing from one slot to another at a given clock time. -/
private def tickedStore (store : Store preset fork) (old new : Slot) (timeMs : UInt64) :
    Store preset fork :=
  let pick := selectNewer (computeEpochAtSlot preset old) (computeEpochAtSlot preset new)
  { store with
    timeMs := timeMs
    proposerBoostRoot := if old < new then Vector.replicate 32 0 else store.proposerBoostRoot
    justifiedCheckpoint := pick store.justifiedCheckpoint store.unrealizedJustifiedCheckpoint
    finalizedCheckpoint := pick store.finalizedCheckpoint store.unrealizedFinalizedCheckpoint }

/-- Two selections over non-decreasing epochs equal one selection from the first to the last. -/
private theorem selectNewer_twice {first middle last : Epoch}
    (firstLe : first.toNat ≤ middle.toNat) (middleLe : middle.toNat ≤ last.toNat)
    (current unrealized : Checkpoint) :
    selectNewer middle last (selectNewer first middle current unrealized) unrealized =
      selectNewer first last current unrealized := by
  by_cases advanced : first < middle
  · have advancedLast : first < last := UInt64.lt_iff_toNat_lt.mpr
      (Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp advanced) middleLe)
    by_cases newer : current.epoch < unrealized.epoch <;>
      simp [selectNewer, advanced, advancedLast, newer]
  · have same : first = middle := UInt64.toNat_inj.mp
      (Nat.le_antisymm firstLe (Nat.le_of_not_lt (mt UInt64.lt_iff_toNat_lt.mpr advanced)))
    subst middle
    simp [selectNewer]

/-- A forward slot step then a non-decreasing slot step equal one step from the first slot. -/
private theorem tickedStore_twice (store : Store preset fork) {old mid last : Slot}
    (advanced : old < mid) (midLe : mid.toNat ≤ last.toNat) (midTime lastTime : UInt64) :
    tickedStore (tickedStore store old mid midTime) mid last lastTime =
      tickedStore store old last lastTime := by
  have advancedNat := UInt64.lt_iff_toNat_lt.mp advanced
  have advancedLast : old < last :=
    UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le advancedNat midLe)
  have oldEpochLe := epoch_le_of_slot_le (preset := preset) old mid (Nat.le_of_lt advancedNat)
  have midEpochLe := epoch_le_of_slot_le (preset := preset) mid last midLe
  simp [tickedStore, advanced, advancedLast, selectNewer_twice oldEpochLe midEpochLe]

/-- For adjacent slots, the new slot starts its epoch exactly when the epoch advances. -/
private theorem startsEpoch_iff_epoch_lt {old new : Slot} (adjacent : new.toNat = old.toNat + 1) :
    new - new / preset.SLOTS_PER_EPOCH * preset.SLOTS_PER_EPOCH = 0 ↔
      computeEpochAtSlot preset old < computeEpochAtSlot preset new := by
  constructor
  -- A slot that starts its epoch is in a later epoch than the slot before it.
  · intro startsEpoch
    exact epoch_lt_of_offset_zero (UInt64.lt_iff_toNat_lt.mpr (by omega)) (by
      simp [computeSlotsSinceEpochStart, computeStartSlotAtEpoch_computeEpochAtSlot, startsEpoch,
        bind, Except.bind, pure, Except.pure])
  -- One slot into a later epoch is the first slot of that epoch.
  · intro crossed
    have remainder := congrArg UInt64.toNat (nextSlot_boundary_of_crossing adjacent (by
      simpa [computeEpochAtSlot, UInt64.toNat_div] using UInt64.lt_iff_toNat_lt.mp crossed))
    rw [UInt64.toNat_mod, UInt64.toNat_zero] at remainder
    have rounded := (computeStartSlotAtEpoch_ok_iff.mp
      (computeStartSlotAtEpoch_computeEpochAtSlot (preset := preset) new)).2
    rw [computeEpochAtSlot, UInt64.toNat_div] at rounded
    have firstSlot : new / preset.SLOTS_PER_EPOCH * preset.SLOTS_PER_EPOCH = new :=
      UInt64.toNat_inj.mp (by rw [rounded, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero remainder)])
    rw [firstSlot, UInt64.sub_self]

/-- A tick to a slot at most one after the current one gives the store moved between them. -/
private theorem onTickPerSlot_eq_tickedStore {old new : Slot} {timeMs : UInt64}
    (before : store.getCurrentSlot config = .ok old)
    (after : computeSlotAtTimeMs config store.genesisTimeMs timeMs = .ok new)
    (step : new.toNat ≤ old.toNat + 1) :
    store.onTickPerSlot config timeMs = .ok (tickedStore store old new timeMs) := by
  have current : ({ store with timeMs := timeMs } : Store preset fork).getCurrentSlot config =
      .ok new :=
    mapError_ok_iff.mpr after
  unfold onTickPerSlot
  simp only [before, ok_bind, current]
  have boundary := computeStartSlotAtEpoch_computeEpochAtSlot (preset := preset) new
  by_cases advanced : old < new
  · have advancedNat := UInt64.lt_iff_toNat_lt.mp advanced
    have startsEpoch := startsEpoch_iff_epoch_lt (preset := preset) (old := old) (new := new)
      (by omega)
    simp only [computeSlotsSinceEpochStart, boundary, Except.mapError, bind, Except.bind,
      pure, Except.pure, advanced, ite_true, true_and, startsEpoch]
    by_cases crossed : computeEpochAtSlot preset old < computeEpochAtSlot preset new
    · simp [crossed, updateCheckpoints_eq, tickedStore, selectNewer, advanced]
    · simp [crossed, tickedStore, selectNewer, advanced]
  · have backNat := Nat.le_of_not_lt (mt UInt64.lt_iff_toNat_lt.mpr advanced)
    have sameEpoch : ¬computeEpochAtSlot preset old < computeEpochAtSlot preset new :=
      mt UInt64.lt_iff_toNat_lt.mp
        (Nat.not_lt_of_le (epoch_le_of_slot_le (preset := preset) new old backNat))
    simp [computeSlotsSinceEpochStart, boundary, Except.mapError, bind, Except.bind, pure,
      Except.pure, tickedStore, advanced, selectNewer, sameEpoch]

/-- Catching up across any gap of slots, then ticking once, gives the store moved between them. -/
private theorem tickToSlot_bind_onTickPerSlot {old last : Slot} {timeMs : UInt64}
    (before : store.getCurrentSlot config = .ok old)
    (after : computeSlotAtTimeMs config store.genesisTimeMs timeMs = .ok last) :
    ((tickToSlot config store last).bind fun caughtUp => caughtUp.onTickPerSlot config timeMs) =
      .ok (tickedStore store old last timeMs) := by
  induction store using tickToSlot.induct config last generalizing old with
  | case1 s ih =>
    rw [tickToSlot.eq_1, before, ok_bind]
    by_cases behind : old < last
    · obtain ⟨add, nextTime, nextOk, _⟩ := nextSlotStart_le_of_slotAtTime after behind
      have nextNat := (addChecked_ok_iff.mp add).2
      rw [UInt64.toNat_one] at nextNat
      have nextSlot := computeSlotAtTimeMs_computeTimeAtSlotMs (slotDuration_pos before) nextOk
      have oneSlot := onTickPerSlot_eq_tickedStore before nextSlot (Nat.le_of_eq nextNat)
      let mid := tickedStore s old (old + 1) nextTime
      have midOk : mid.getCurrentSlot config = .ok (old + 1) := mapError_ok_iff.mpr nextSlot
      have behindNat := UInt64.lt_iff_toNat_lt.mp behind
      have closer : mid.slotsUntil config last < s.slotsUntil config last := by
        rw [slotsUntil_of_ok midOk, slotsUntil_of_ok before]
        omega
      have recurse := ih mid closer midOk after
      have collapse : tickedStore mid (old + 1) last timeMs = tickedStore s old last timeMs :=
        tickedStore_twice s (UInt64.lt_iff_toNat_lt.mpr (by omega)) (by omega) nextTime timeMs
      rw [collapse] at recurse
      simp only [behind, ite_true, add, nextOk, Except.mapError, ok_bind, oneSlot]
      rw [dite_eq_left closer]
      exact recurse
    · simp only [behind, ite_false, pure, Except.pure]
      exact onTickPerSlot_eq_tickedStore before after (Nat.le_succ_of_le (Nat.le_of_not_lt
        (mt UInt64.lt_iff_toNat_lt.mpr behind)))

/-- Two clock reads determine the whole tick, across any gap of slots, with its first error. -/
theorem onTick_eq_endpoints
    -- The chain configuration, the starting store and the target clock time in milliseconds.
    (config : Config) (store : Store preset fork) (timeMs : UInt64) :
    -- Ticking reads the target slot then the current slot, keeping the first arithmetic error.
    store.onTick config timeMs =
      ((computeSlotAtTimeMs config store.genesisTimeMs timeMs).mapError ForkChoiceError.arith).bind
        -- Once both reads succeed, the tick cannot fail.
        (fun last => (store.getCurrentSlot config).map fun old =>
          -- Whether the target slot is in a later epoch, whether or not it starts that epoch.
          let crossed := computeEpochAtSlot preset old < computeEpochAtSlot preset last
          -- An unrealized checkpoint replaces the current one when it is newer, across an epoch.
          let pick := fun (current unrealized : Checkpoint) =>
            if crossed ∧ current.epoch < unrealized.epoch then unrealized else current
          { store with
            -- The clock is set to the target time.
            timeMs := timeMs
            -- A later slot clears the proposer boost: its root becomes 32 zero bytes.
            proposerBoostRoot :=
              if old < last then Vector.replicate 32 0 else store.proposerBoostRoot
            -- The justified checkpoint may take the unrealized justified one.
            justifiedCheckpoint :=
              pick store.justifiedCheckpoint store.unrealizedJustifiedCheckpoint
            -- The finalized checkpoint may take the unrealized finalized one.
            finalizedCheckpoint :=
              pick store.finalizedCheckpoint store.unrealizedFinalizedCheckpoint }) := by
  unfold onTick
  cases target : computeSlotAtTimeMs config store.genesisTimeMs timeMs with
  | error => rfl
  | ok last =>
    simp only [Except.mapError, ok_bind, Except.bind]
    cases start : store.getCurrentSlot config with
    | error =>
      rw [tickToSlot.eq_1, start]
      rfl
    | ok old => exact tickToSlot_bind_onTickPerSlot start target

/-- Storing a checkpoint state keeps a store that holds it, or inserts the computed state. -/
theorem storeTargetCheckpointState_eq_ok_iff {checks : SignatureChecks} {target : Checkpoint}
    {after : Store preset fork} :
    -- Storing the state of `target` succeeds with the store `after`.
    store.storeTargetCheckpointState config checks target = .ok after ↔
      -- The store holds the state of `target`, and `after` is the store.
      (store.checkpointStates.contains target = true ∧ after = store) ∨
      -- Or the store lacks it, and the state of `target` computes to `state`.
      ∃ state, store.checkpointStates.contains target = false ∧
        store.computeCheckpointState config checks target = .ok state ∧
        -- The store `after` has `state` inserted, and nothing else changes.
        after = { store with checkpointStates := store.checkpointStates.insert target state } := by
  constructor
  · intro stored
    unfold storeTargetCheckpointState at stored
    split at stored
    · -- The store holds the state of the target, and the step returns it unchanged.
      rename_i cached
      simp only [pure, Except.pure, Except.ok.injEq] at stored
      exact .inl ⟨cached, stored.symm⟩
    · -- The store lacks it: the computed state is inserted.
      rename_i absent
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at stored
      obtain ⟨state, computed, rfl⟩ := stored
      exact .inr ⟨state, Bool.eq_false_iff.mpr absent, computed, rfl⟩
  · rintro (⟨held, rfl⟩ | ⟨state, absent, computed, rfl⟩)
    · simp [storeTargetCheckpointState, held, pure, Except.pure]
    · simp [storeTargetCheckpointState, absent, computed, bind, Except.bind, pure, Except.pure]

/-- Storing the state of a target keeps the checkpoints, the blocks, their states and the clock.

It keeps the unrealized justifications too. -/
theorem storeTargetCheckpointState_frame {checks : SignatureChecks} {target : Checkpoint}
    {after : Store preset fork}
    (stored : store.storeTargetCheckpointState config checks target = .ok after) :
    store.CheckpointsAdvance after ∧ after.blocks = store.blocks ∧
      after.blockStates = store.blockStates ∧
      SameClock store after ∧ SameCheckpoints store after ∧
      after.unrealizedJustifications = store.unrealizedJustifications := by
  rcases storeTargetCheckpointState_eq_ok_iff.mp stored with ⟨-, rfl⟩ | ⟨_, -, -, rfl⟩
  · exact ⟨CheckpointsAdvance.refl _, rfl, rfl, .refl _, .refl _, rfl⟩
  · exact ⟨CheckpointsAdvance.of_eq (by rfl) (by rfl), rfl, rfl, ⟨rfl, rfl⟩, .refl _, rfl⟩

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

/-- An attester slashing passes exactly when its votes are slashable together and both are valid. -/
theorem onAttesterSlashing_eq_ok_iff {checks : SignatureChecks}
    -- The slashing and the store that the handler returns.
    {slashing : AttesterSlashing preset fork} {after : Store preset fork} :
    -- The handler accepts the slashing with the store `after` exactly when the parts below hold.
    store.onAttesterSlashing config checks slashing = .ok after ↔
      -- The data of the two attestations are slashable together.
      isSlashableAttestationData slashing.attestation1.data slashing.attestation2.data = true ∧
      -- The store holds the state after the justified block.
      (∃ state, store.blockState store.justifiedCheckpoint.root = .ok state ∧
        -- In that state, the first attestation is valid.
        isValidIndexedAttestation config checks state slashing.attestation1 = .ok true ∧
        -- In that state, the second attestation is valid.
        isValidIndexedAttestation config checks state slashing.attestation2 = .ok true) ∧
      -- The store then adds the validators in both attestations to the equivocators.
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

/-- Recording timeliness inserts the entry of the block that the clock gives, and nothing else. -/
theorem recordBlockTimeliness_eq_ok_iff {root : Root} {after : Store preset fork} :
    -- Recording the timeliness of the block at `root` succeeds with the store `after`.
    store.recordBlockTimeliness config root = .ok after ↔
    -- The store holds the block at `root`, and the current slot is `current`.
    ∃ block current time due, store.blocks[root]? = some block ∧
      store.getCurrentSlot config = .ok current ∧
      -- The time into that slot is `time`, and the attestations are due at `due` into it.
      store.getTimeIntoSlotMs config = .ok time ∧ getAttestationDueMs config fork = .ok due ∧
      -- The map of the payload committee is `ptc`.
      ∃ ptc : Since .glamsterdam fork (Std.TreeMap Root Bool),
        -- From Gloas, `ptc` adds whether the block came before the payload attestations are due.
        (∀ gloas : .glamsterdam ≤ fork, ∃ ptcDue, getPayloadAttestationDueMs config = .ok ptcDue ∧
          ptc gloas = (store.ptcTimeliness gloas).insert root
            (decide (current = block.slot ∧ time < ptcDue))) ∧
        -- The entry of the block is whether its slot is `current` and `time` is before `due`.
        after = { store with
          blockTimeliness :=
            store.blockTimeliness.insert root (decide (current = block.slot ∧ time < due)),
          ptcTimeliness := ptc } := by
  constructor
  · intro recorded
    unfold recordBlockTimeliness at recorded
    simp only [bind_ok_iff, pure, Except.pure] at recorded
    obtain ⟨block, found, time, timeOk, due, dueOk, current, currentOk, recorded⟩ := recorded
    split at recorded
    · -- From Gloas the payload committee's map gets its entry too.
      simp only [bind_ok_iff, Except.ok.injEq, mapError_ok_iff] at recorded
      obtain ⟨ptcDue, ptcDueOk, rfl⟩ := recorded
      exact ⟨block, current, time, due, block_ok_iff.mp found, currentOk, timeOk,
        mapError_ok_iff.mp dueOk, _, fun _ => ⟨ptcDue, ptcDueOk, rfl⟩, rfl⟩
    · -- Before Gloas the payload committee's map is the one of the store.
      cases recorded
      exact ⟨block, current, time, due, block_ok_iff.mp found, currentOk, timeOk,
        mapError_ok_iff.mp dueOk, store.ptcTimeliness, fun gloas => absurd gloas ‹_›, rfl⟩
  · rintro ⟨block, current, time, due, found, currentOk, timeOk, dueOk, ptc, ptcEntry, rfl⟩
    unfold recordBlockTimeliness
    by_cases gloas : Fork.glamsterdam ≤ fork
    · -- From Gloas the map of the payload committee is the store's with the entry inserted.
      obtain ⟨ptcDue, ptcDueOk, entry⟩ := ptcEntry gloas
      have inserted : ptc = fun _ => (store.ptcTimeliness gloas).insert root
          (decide (current = block.slot ∧ time < ptcDue)) := by
        funext
        exact entry
      subst inserted
      simp [block_ok_iff.mpr found, timeOk, dueOk, currentOk, ptcDueOk, gloas, bind,
        Except.bind, pure, Except.pure, Except.mapError]
    · -- Before Gloas the map of the payload committee is the store's.
      have kept : ptc = store.ptcTimeliness := by
        funext gloas'
        exact absurd gloas' gloas
      subst kept
      simp [block_ok_iff.mpr found, timeOk, dueOk, currentOk, gloas, bind, Except.bind, pure,
        Except.pure, Except.mapError]

/-- Recording the timeliness of a block changes only the timeliness, and keeps the clock.

It keeps the checkpoints and the unrealized justifications too. -/
theorem recordBlockTimeliness_frame {root : Root} {after : Store preset fork}
    (recorded : store.recordBlockTimeliness config root = .ok after) :
    store.CheckpointsAdvance after ∧ after.blocks = store.blocks ∧
      after.blockStates = store.blockStates ∧
      SameClock store after ∧ SameCheckpoints store after ∧
      after.unrealizedJustifications = store.unrealizedJustifications := by
  obtain ⟨_, _, _, _, -, -, -, -, _, -, rfl⟩ := recordBlockTimeliness_eq_ok_iff.mp recorded
  exact ⟨CheckpointsAdvance.of_eq (by rfl) (by rfl), rfl, rfl, ⟨rfl, rfl⟩, .refl _, rfl⟩

/-- From Gloas a recorded block also gets whether it came before the payload committee's deadline.
-/
theorem recordBlockTimeliness_ptc {root : Root} {after : Store preset fork}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- Recording the timeliness of the block at `root` succeeds with the store `after`.
    (recorded : store.recordBlockTimeliness config root = .ok after) :
    -- The store holds the block at `root`.
    ∃ block current time deadline, store.blocks[root]? = some block ∧
      -- The current slot is `current`.
      store.getCurrentSlot config = .ok current ∧
      -- The time into that slot is `time`.
      store.getTimeIntoSlotMs config = .ok time ∧
      -- The payload attestations are due at `deadline` into the slot.
      getPayloadAttestationDueMs config = .ok deadline ∧
      -- The block's entry says whether its slot is `current` and `time` is less than `deadline`.
      (after.ptcTimeliness gloas)[root]? =
        some (decide (current = block.slot ∧ time < deadline)) := by
  obtain ⟨block, current, time, -, found, currentOk, timeOk, -, ptc, ptcEntry, rfl⟩ :=
    recordBlockTimeliness_eq_ok_iff.mp recorded
  obtain ⟨deadline, deadlineOk, entry⟩ := ptcEntry gloas
  refine ⟨block, current, time, deadline, found, currentOk, timeOk, deadlineOk, ?_⟩
  show (ptc gloas)[root]? = _
  rw [entry]
  simp

/-- When its reads succeed, the update boosts a timely block if no boost is held and roots agree. -/
theorem updateProposerBoostRoot_eq_ok_iff {head root : Root} {after : Store preset fork} :
    -- The boost update for the block at `root`, with the head at `head`, succeeds with `after`.
    store.updateProposerBoostRoot config head root = .ok after ↔
      -- The store records whether the block is `timely`.
      ∃ timely epoch headDependent blockDependent,
        store.blockTimeliness[root]? = some timely ∧
        -- The current epoch is `epoch`.
        store.getCurrentStoreEpoch config = .ok epoch ∧
        -- The dependent root of the head in that epoch is `headDependent`.
        store.getShufflingDependentRoot head epoch = .ok headDependent ∧
        -- The dependent root of the block in that epoch is `blockDependent`.
        store.getShufflingDependentRoot root epoch = .ok blockDependent ∧
        -- The block takes the boost when it is timely, the store holds none and the roots agree.
        after = if timely = true ∧ store.proposerBoostRoot = Vector.replicate 32 0 ∧
            headDependent = blockDependent then
          { store with proposerBoostRoot := root }
        else store := by
  constructor
  · intro updated
    unfold updateProposerBoostRoot at updated
    split at updated
    rotate_left
    · -- A block with no recorded timeliness makes the update fail.
      simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at updated
    rename_i timely found
    simp only [bind_ok_iff, pure_bind] at updated
    obtain ⟨epoch, epochOk, headDependent, headOk, blockDependent, blockOk, updated⟩ := updated
    refine ⟨timely, epoch, headDependent, blockDependent, found, epochOk, headOk, blockOk, ?_⟩
    split at updated
    · -- The three conditions hold: the block takes the boost.
      rename_i taken
      simp only [pure, Except.pure, Except.ok.injEq] at updated
      rw [ite_eq_left taken]
      exact updated.symm
    · rename_i kept
      simp only [pure, Except.pure, Except.ok.injEq] at updated
      rw [ite_eq_right kept]
      exact updated.symm
  · rintro ⟨timely, epoch, headDependent, blockDependent, found, epochOk, headOk, blockOk, rfl⟩
    simp [updateProposerBoostRoot, found, epochOk, headOk, blockOk, bind, Except.bind, pure,
      Except.pure]
    split <;> rfl

/-- Updating the boost changes only the boosted root, and keeps the clock.

It keeps the checkpoints and the unrealized justifications too. -/
theorem updateProposerBoostRoot_frame {head root : Root} {after : Store preset fork}
    (updated : store.updateProposerBoostRoot config head root = .ok after) :
    store.CheckpointsAdvance after ∧ after.blocks = store.blocks ∧
      after.blockStates = store.blockStates ∧
      SameClock store after ∧ SameCheckpoints store after ∧
      after.unrealizedJustifications = store.unrealizedJustifications := by
  obtain ⟨_, _, _, _, -, -, -, -, rfl⟩ := updateProposerBoostRoot_eq_ok_iff.mp updated
  split <;> exact ⟨CheckpointsAdvance.of_eq (by rfl) (by rfl), rfl, rfl, ⟨rfl, rfl⟩, .refl _, rfl⟩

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

/-- An accepted vote of the payload committee either keeps the store or records its votes. -/
theorem onPayloadAttestationMessage_cases {checks : SignatureChecks}
    {gloas : .glamsterdam ≤ fork} {message : PayloadAttestationMessage} {isFromBlock : Bool}
    {after : Store preset fork}
    -- The handler accepts the vote with the store `after`.
    (accepted : store.onPayloadAttestationMessage config checks gloas message isFromBlock =
      .ok after) :
    -- The store holds the state `state` after the voted block.
    ∃ state, store.blockStates[message.data.beaconBlockRoot]? = some state ∧
      -- Either the vote is for another slot, and the store does not change.
      ((message.data.slot ≠ state.slot ∧ after = store) ∨
        -- Or it is for that slot, and the committee `ptc` of that slot holds its validator.
        message.data.slot = state.slot ∧ ∃ ptc, getPtc config state gloas state.slot = .ok ptc ∧
          ptcPositions ptc message.validatorIndex ≠ [] ∧
          -- The store records the vote at every position of the validator.
          store.recordPtcVotes gloas message.data (ptcPositions ptc message.validatorIndex) =
            .ok after) := by
  unfold onPayloadAttestationMessage at accepted
  rw [bind_ok_iff] at accepted
  obtain ⟨state, stateOk, accepted⟩ := accepted
  refine ⟨state, blockState_ok_iff.mp stateOk, ?_⟩
  split at accepted
  · simp only [pure, Except.pure, Except.ok.injEq] at accepted
    exact .inl ⟨‹_›, accepted.symm⟩
  rename_i same
  have slot := Decidable.of_not_not same
  simp only [bind_ok_iff, mapError_ok_iff] at accepted
  obtain ⟨ptc, ptcOk, first, firstOk, accepted⟩ := accepted
  have nonempty : ptcPositions ptc message.validatorIndex ≠ [] := by
    intro empty
    simp [empty, throw, throwThe, MonadExceptOf.throw] at firstOk
  refine .inr ⟨slot, ptc, slot ▸ ptcOk, nonempty, ?_⟩
  -- Both kinds of vote end with the same record of the votes.
  cases isFromBlock
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok_iff] at accepted
    exact accepted.choose_spec.2
  · simpa using accepted

/-- A vote of the payload committee changes only the vote maps. -/
theorem onPayloadAttestationMessage_onlyPtcVotes {checks : SignatureChecks}
    {gloas : .glamsterdam ≤ fork} {message : PayloadAttestationMessage} {isFromBlock : Bool}
    {after : Store preset fork}
    (accepted : store.onPayloadAttestationMessage config checks gloas message isFromBlock =
      .ok after) :
    OnlyPtcVotes store after := by
  obtain ⟨_, -, ⟨-, rfl⟩ | ⟨-, _, -, -, recorded⟩⟩ := onPayloadAttestationMessage_cases accepted
  · exact .refl _
  · exact recordPtcVotes_onlyPtcVotes recorded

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
  refine foldlM_ok_invariant (OnlyPtcVotes store) (fun other attestation next held step => ?_)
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

/-- A new block that passes the checks has a known parent, and its data is available. -/
theorem validateOnBlock_ok {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    -- The root of the block and the state after it.
    {blockRoot : Root} {state : BeaconState preset fork}
    -- The checks of the block pass and give the state `state`.
    (valid : store.validateOnBlock config checks sources signed blockRoot = .ok state) :
    -- The store holds the state `pre` after the parent.
    ∃ pre, store.blockStates[signed.message.parentRoot]? = some pre ∧
      -- The check of the parent's payload passes, which checks something only from Gloas.
      store.validateParentPayload signed.message = .ok () ∧
      -- The data of the block is available.
      validateDataAvailability config sources signed.message blockRoot = .ok () ∧
      -- The state transition from `pre` with the block gives `state`.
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
    -- From Fulu, the check of the attester slashings comes before the data.
    split at valid
    case isFalse => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at valid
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

/-- From Fulu, a block that passes the checks meets the rule of attester slashings of EIP-8560.

EIP-8560, §Blocks. -/
theorem validateOnBlock_attesterSlashingsAllowed {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork}
    -- The root of the block and the state after it.
    {blockRoot : Root} {state : BeaconState preset fork}
    -- The checks of the block pass and give the state `state`.
    (valid : store.validateOnBlock config checks sources signed blockRoot = .ok state) :
    -- The fork is before Fulu, or the block is before the epoch, or it has no attester slashing.
    attesterSlashingsAllowed config signed.message = true := by
  unfold validateOnBlock at valid
  dsimp only at valid
  cases found : store.blockStates[signed.message.parentRoot]? with
  | none =>
    simp [blockState, found, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at valid
  | some pre =>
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
    -- The check of the attester slashings throws unless they are allowed.
    split at valid
    · assumption
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at valid

/-- From Fulu, a block that passes the checks from the disabled epoch has no attester slashing.

EIP-8560, §Blocks. -/
theorem validateOnBlock_attesterSlashings_empty {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork}
    -- The root of the block and the state after it.
    {blockRoot : Root} {state : BeaconState preset fork}
    -- The checks of the block pass and give the state `state`.
    (valid : store.validateOnBlock config checks sources signed blockRoot = .ok state)
    -- The fork is Fulu or later.
    (fulu : .fusaka ≤ fork)
    -- The block is of the disabled epoch or later.
    (disabled : config.ATTESTER_SLASHINGS_DISABLED_EPOCH ≤
      computeEpochAtSlot preset signed.message.slot) :
    -- The block carries no attester slashing.
    signed.message.body.attesterSlashings.data.isEmpty = true :=
  attesterSlashings_empty_of_attesterSlashingsAllowed
    (validateOnBlock_attesterSlashingsAllowed valid) fulu disabled

/-- A block that passes the checks is not from the future, and is after the finalized slot. -/
theorem validateOnBlock_checks {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    -- The root of the block and the state after it.
    {blockRoot : Root} {state : BeaconState preset fork}
    -- The checks of the block pass and give the state `state`.
    (valid : store.validateOnBlock config checks sources signed blockRoot = .ok state) :
    -- The slot of the block is at most the current slot.
    (∃ current, store.getCurrentSlot config = .ok current ∧ signed.message.slot ≤ current) ∧
      -- The finalized epoch starts at a slot `finalizedSlot`.
      (∃ finalizedSlot,
        computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot ∧
          -- That slot is less than the slot of the block.
          finalizedSlot < signed.message.slot) ∧
      -- The checkpoint block of the parent's chain at the finalized epoch is the finalized block.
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

/-- At Deneb and Electra, the check passes exactly when the node holds the blobs and proofs. -/
theorem validateDataAvailability_ok {sources : BlockSources preset fork}
    -- The block and its root.
    {block : BeaconBlock preset fork} {blockRoot : Root}
    -- The fork is Deneb or later.
    (deneb : .dencun ≤ fork)
    -- The fork is before Fulu.
    (before : fork < .fusaka) :
    -- The check of the data of the block passes exactly when the parts below hold.
    validateDataAvailability config sources block blockRoot = .ok () ↔
      -- The source gives the blobs and the proofs of the block.
      ∃ blobs proofs, sources.blobsAndProofs blockRoot = some (blobs, proofs) ∧
        -- The proofs show that the blobs match the commitments of the block.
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

/-- The sampled columns are available exactly when the source returns all of them, each valid. -/
theorem sampledColumnsAvailable_ok_iff {sources : BlockSources preset fork} {root : Root}
    -- The commitments of the blobs and the indices of the sampled columns.
    {commitments : BlobKZGCommitments preset fork} {sampled : List DataAvailability.ColumnIndex} :
    -- The sampled check passes exactly when the parts below hold.
    sampledColumnsAvailable config sources root commitments sampled = .ok true ↔
      -- The source returns columns for the block.
      ∃ sidecars, sources.columns root = some sidecars ∧
        -- A block with no blob needs no sampled column.
        (commitments.data.size = 0 ∨
          -- Otherwise each sampled index has a returned column.
          ∀ column ∈ sampled, ∃ sidecar ∈ sidecars, sidecar.index = column) ∧
        -- Each returned column at a sampled index passes the three checks below.
        ∀ sidecar ∈ sidecars, sidecar.index ∈ sampled →
          -- The column belongs to the block.
          isDataColumnSidecarOfBlock preset sidecar root = true ∧
          -- The column has a valid shape.
          verifyDataColumnSidecar preset config sidecar (fun _ => commitments) = true ∧
            -- The proofs of its cells match the commitments.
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

/-- The sampled column check passes for every list whose indices all lie in a passing list.

The configuration, source, root and commitments are the same in both checks. -/
theorem sampledColumnsAvailable_ok_of_subset {sources : BlockSources preset fork} {root : Root}
    {commitments : BlobKZGCommitments preset fork}
    {smaller larger : List DataAvailability.ColumnIndex} (subset : smaller ⊆ larger)
    (available : sampledColumnsAvailable config sources root commitments larger = .ok true) :
    sampledColumnsAvailable config sources root commitments smaller = .ok true := by
  obtain ⟨sidecars, found, covered, valid⟩ := sampledColumnsAvailable_ok_iff.mp available
  refine sampledColumnsAvailable_ok_iff.mpr ⟨sidecars, found, ?_, ?_⟩
  · exact covered.imp_right fun covers column member => covers column (subset member)
  · exact fun sidecar member chosen => valid sidecar member (subset chosen)

/-- Two answers with the same columns at the sampled indices, in any order, give the same check. -/
private theorem sampledColumnsAvailable_eq_of_mem_iff {sources : BlockSources preset fork}
    -- The root of the block, the commitments of its blobs and the sampled indices.
    {root : Root} {commitments : BlobKZGCommitments preset fork}
    {sampled : List DataAvailability.ColumnIndex}
    -- Another answer for each block, and the columns that each answer returns for this one.
    {inbox : Root → Option (Array (DataColumnSidecar preset fork))}
    {first second : Array (DataColumnSidecar preset fork)}
    -- The source returns `first`, and the other answer returns `second`.
    (returned : sources.columns root = some first) (answer : inbox root = some second)
    -- At each sampled index, both return the same columns.
    (same : ∀ sidecar, sidecar.index ∈ sampled → (sidecar ∈ second ↔ sidecar ∈ first)) :
    -- The sampled check gives the same result with either answer.
    sampledColumnsAvailable config { sources with columns := inbox } root commitments sampled =
      sampledColumnsAvailable config sources root commitments sampled := by
  -- Both answers cover the sampled indices, or neither does.
  have covers : (sampled.all fun column => second.any (·.index == column)) =
      (sampled.all fun column => first.any (·.index == column)) := by
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, Array.any_eq_true', beq_iff_eq]
    constructor
    · intro held column member
      obtain ⟨sidecar, mem, rfl⟩ := held column member
      exact ⟨sidecar, (same sidecar member).mp mem, rfl⟩
    · intro held column member
      obtain ⟨sidecar, mem, rfl⟩ := held column member
      exact ⟨sidecar, (same sidecar member).mpr mem, rfl⟩
  -- The columns at the sampled indices are the same, so both are valid or neither is.
  have valid : columnsValid config sources.setup root
        (second.filter fun sidecar => sampled.contains sidecar.index)
        (fun _ => commitments : Since .glamsterdam fork _) =
      columnsValid config sources.setup root
        (first.filter fun sidecar => sampled.contains sidecar.index)
        (fun _ => commitments : Since .glamsterdam fork _) := by
    rw [Bool.eq_iff_iff]
    refine columnsValid_iff.trans (Iff.trans ?_ columnsValid_iff.symm)
    simp only [Array.mem_filter, List.contains_iff_mem]
    have mem (sidecar : DataColumnSidecar preset fork) :
        sidecar ∈ second ∧ sidecar.index ∈ sampled ↔ sidecar ∈ first ∧ sidecar.index ∈ sampled :=
      and_congr_left (same sidecar)
    simp only [mem]
  simp only [sampledColumnsAvailable, returned, answer, covers, valid]

/-- A block with blobs whose sampled check passes has every sampled column, each valid. -/
theorem sampledColumnsAvailable_sampled {sources : BlockSources preset fork} {root : Root}
    -- The commitments of the blobs and the indices of the sampled columns.
    {commitments : BlobKZGCommitments preset fork} {sampled : List DataAvailability.ColumnIndex}
    -- The block has at least one blob.
    (blobs : commitments.data.size ≠ 0)
    -- The sampled check passes.
    (available : sampledColumnsAvailable config sources root commitments sampled = .ok true) :
    -- The source returns columns for the block.
    ∃ sidecars, sources.columns root = some sidecars ∧
      -- Each sampled index has a returned column that passes the three checks below.
      ∀ column ∈ sampled, ∃ sidecar ∈ sidecars, sidecar.index = column ∧
        -- The column belongs to the block.
        isDataColumnSidecarOfBlock preset sidecar root = true ∧
        -- The column has a valid shape.
        verifyDataColumnSidecar preset config sidecar (fun _ => commitments) = true ∧
          -- The proofs of its cells match the commitments.
          verifyDataColumnSidecarKzgProofs sources.setup sidecar (fun _ => commitments) = true := by
  obtain ⟨sidecars, found, covered, valid⟩ := sampledColumnsAvailable_ok_iff.mp available
  refine ⟨sidecars, found, fun column sampledColumn => ?_⟩
  obtain ⟨sidecar, mem, same⟩ := covered.resolve_left blobs column sampledColumn
  exact ⟨sidecar, mem, same, valid sidecar mem (same ▸ sampledColumn)⟩

/-- A block with no blob needs no sampled column: the check passes when the source answers. -/
theorem sampledColumnsAvailable_of_no_blobs {sources : BlockSources preset fork} {root : Root}
    -- The commitments of the blobs and the indices of the sampled columns.
    {commitments : BlobKZGCommitments preset fork} {sampled : List DataAvailability.ColumnIndex}
    -- The block has no blob.
    (noBlobs : commitments.data.size = 0) :
    -- The sampled check passes exactly when the parts below hold.
    sampledColumnsAvailable config sources root commitments sampled = .ok true ↔
      -- The source returns columns for the block.
      ∃ sidecars, sources.columns root = some sidecars ∧
        -- Each returned column at a sampled index still passes the three checks below.
        ∀ sidecar ∈ sidecars, sidecar.index ∈ sampled →
          -- The column belongs to the block.
          isDataColumnSidecarOfBlock preset sidecar root = true ∧
          -- The column has a valid shape.
          verifyDataColumnSidecar preset config sidecar (fun _ => commitments) = true ∧
            -- The proofs of its cells match the commitments.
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

/-- A node whose sampling of a block with blobs passes gets every column that it custodies. -/
theorem custodyColumns_available_of_sampled {sources : BlockSources preset fork} {root : Root}
    -- The commitments of the blobs of the block.
    {commitments : BlobKZGCommitments preset fork}
    -- The node, its custody group count, and the fuel of the two searches of groups.
    {nodeId : DataAvailability.NodeID} {custodyGroupCount : UInt64} {fuel fuel' : Nat}
    -- The custody columns, the sampling columns and the indices of the sampled columns.
    {custody sampling sampled : List DataAvailability.ColumnIndex}
    -- The custody columns of the node are `custody`, found with the fuel `fuel`.
    (custodied : DataAvailability.getCustodyColumns config preset nodeId custodyGroupCount fuel =
      .ok custody)
    -- The sampling columns of the node are `sampling`, found with the fuel `fuel'`.
    (computed : DataAvailability.getSamplingColumns config preset nodeId custodyGroupCount fuel' =
      .ok sampling)
    -- Each sampling column is among the sampled indices.
    (covers : ∀ column ∈ sampling, column ∈ sampled)
    -- The block has at least one blob.
    (blobs : commitments.data.size ≠ 0)
    -- The sampled check passes.
    (available :
      sampledColumnsAvailable config sources root commitments sampled = .ok true) :
    -- The source returns columns for the block.
    ∃ sidecars, sources.columns root = some sidecars ∧
      -- Each custody column has a returned column that passes the three checks below.
      ∀ column ∈ custody, ∃ sidecar ∈ sidecars, sidecar.index = column ∧
        -- The column belongs to the block.
        isDataColumnSidecarOfBlock preset sidecar root = true ∧
        -- The column has a valid shape.
        verifyDataColumnSidecar preset config sidecar (fun _ => commitments) = true ∧
          -- The proofs of its cells match the commitments.
          verifyDataColumnSidecarKzgProofs sources.setup sidecar (fun _ => commitments) = true := by
  refine sampledColumnsAvailable_sampled blobs (sampledColumnsAvailable_ok_of_subset ?_ available)
  exact fun column member => covers column
    (DataAvailability.custodyColumns_subset_samplingColumns custodied computed column member)

/-- A passing check that covers the sampling columns gives a valid column per custody column. -/
theorem exists_custodyColumns_available_of_sampled {sources : BlockSources preset fork}
    -- The root of the block and the commitments of its blobs.
    {root : Root} {commitments : BlobKZGCommitments preset fork}
    -- The node, its custody group count, and the fuel of the search of groups.
    {nodeId : DataAvailability.NodeID} {custodyGroupCount : UInt64} {fuel : Nat}
    -- The sampling columns and the indices of the sampled columns.
    {sampling sampled : List DataAvailability.ColumnIndex}
    -- The sample count per slot is less than the number of custody groups.
    (fewer : config.SAMPLES_PER_SLOT < config.NUMBER_OF_CUSTODY_GROUPS)
    -- The sampling columns of the node are `sampling`, found with the fuel `fuel`.
    (computed : DataAvailability.getSamplingColumns config preset nodeId custodyGroupCount fuel =
      .ok sampling)
    -- Each sampling column is among the sampled indices.
    (covers : ∀ column ∈ sampling, column ∈ sampled)
    -- The block has at least one blob.
    (blobs : commitments.data.size ≠ 0)
    -- The sampled check passes.
    (available :
      sampledColumnsAvailable config sources root commitments sampled = .ok true) :
    -- The same fuel finds the custody columns `custody` of the node.
    ∃ custody, DataAvailability.getCustodyColumns config preset nodeId custodyGroupCount fuel =
      .ok custody ∧
      -- The source returns columns for the block.
      ∃ sidecars, sources.columns root = some sidecars ∧
        -- Each custody column has a returned column that passes the three checks below.
        ∀ column ∈ custody, ∃ sidecar ∈ sidecars, sidecar.index = column ∧
          -- The column belongs to the block.
          isDataColumnSidecarOfBlock preset sidecar root = true ∧
          -- The column has a valid shape.
          verifyDataColumnSidecar preset config sidecar (fun _ => commitments) = true ∧
            -- The proofs of its cells match the commitments.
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
-/
theorem isDataAvailable_of_indices {sources : BlockSources preset fork}
    -- The block, its root, and a proof that the fork is from Deneb and before Gloas.
    {block : BeaconBlock preset fork} {root : Root} {range : .dencun ≤ fork ∧ fork < .glamsterdam}
    -- The fork is Fulu or later.
    (fulu : .fusaka ≤ fork)
    -- The sampled indices are those of the returned columns, in their order.
    (indices : ∀ sidecars, sources.columns root = some sidecars →
      sources.sampled root = sidecars.toList.map (·.index)) :
    -- The check of the data then ignores the list of sampled indices.
    isDataAvailable config sources block root range = (do
      -- The source must answer, or the columns are unavailable.
      let some sidecars := sources.columns root | throw (.columnsUnavailable root)
      -- The result is whether each returned column is valid.
      pure (columnsValid config sources.setup root sidecars fun _ =>
        block.body.blobKzgCommitments ⟨Nat.le_trans (by decide) fulu, range.2⟩)) := by
  unfold isDataAvailable
  simp only [fulu, dite_true, isSampledDataAvailable_eq]
  exact sampledColumnsAvailable_of_indices indices

/-- At Fulu, the check passes exactly when the source returns every sampled column, each valid. -/
theorem validateDataAvailability_ok_of_fulu {sources : BlockSources preset fork}
    -- The block and its root.
    {block : BeaconBlock preset fork} {blockRoot : Root}
    -- The fork is Fulu or later.
    (fulu : .fusaka ≤ fork)
    -- The fork is before Gloas.
    (before : fork < .glamsterdam) :
    -- The check of the data of the block passes exactly when the parts below hold.
    validateDataAvailability config sources block blockRoot = .ok () ↔
      -- The source returns columns for the block.
      ∃ sidecars, sources.columns blockRoot = some sidecars ∧
        -- A block with no blob needs no sampled column.
        ((block.body.blobKzgCommitments ⟨Nat.le_trans (by decide) fulu, before⟩).data.size = 0 ∨
          -- Otherwise each sampled index has a returned column.
          ∀ column ∈ sources.sampled blockRoot, ∃ sidecar ∈ sidecars, sidecar.index = column) ∧
        -- Each returned column at a sampled index passes the three checks below.
        ∀ sidecar ∈ sidecars, sidecar.index ∈ sources.sampled blockRoot →
          -- The column carries the header of the block and a branch to the body.
          isDataColumnSidecarOfBlock preset sidecar blockRoot = true ∧
          -- The column has a valid shape.
          verifyDataColumnSidecar preset config sidecar
              (fun _ => block.body.blobKzgCommitments
                ⟨Nat.le_trans (by decide) fulu, before⟩) = true ∧
            -- The proofs of its cells match its commitments.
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
    -- The block and its root.
    {block : BeaconBlock preset fork} {blockRoot : Root}
    -- The returned columns and a column index.
    {sidecars : Array (DataColumnSidecar preset fork)} {column : DataAvailability.ColumnIndex}
    -- The fork is Fulu or later.
    (fulu : .fusaka ≤ fork)
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The block has at least one blob.
    (blobs : (block.body.blobKzgCommitments ⟨Nat.le_trans (by decide) fulu, before⟩).data.size ≠ 0)
    -- The source returns the columns `sidecars` for the block.
    (found : sources.columns blockRoot = some sidecars)
    -- The node samples the index `column`.
    (sampledColumn : column ∈ sources.sampled blockRoot)
    -- No returned column has the index `column`.
    (missing : ∀ sidecar ∈ sidecars, sidecar.index ≠ column) :
    -- The check of the data fails: the columns of the block are unavailable.
    validateDataAvailability config sources block blockRoot =
      .error (.columnsUnavailable blockRoot) := by
  have deneb : .dencun ≤ fork := Nat.le_trans (by decide) fulu
  have gloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  unfold validateDataAvailability isDataAvailable
  simp only [gloas, deneb, fulu, dite_false, dite_true, isSampledDataAvailable_eq]
  rw [sampledColumnsAvailable_of_missing blobs found sampledColumn missing]
  rfl

/-- From Gloas, when the node samples exactly the indices of the returned columns, it checks each.
-/
theorem validatePayloadData_of_indices {sources : BlockSources preset fork} {root : Root}
    -- The bid of the payload.
    {bid : ExecutionPayloadBid preset fork}
    -- The sampled indices are those of the returned columns, in their order.
    (indices : ∀ sidecars, sources.columns root = some sidecars →
      sources.sampled root = sidecars.toList.map (·.index)) :
    -- The check of the data then ignores the list of sampled indices.
    validatePayloadData config sources root bid = (do
      -- The source must answer, or the columns are unavailable.
      let some sidecars := sources.columns root | throw (.columnsUnavailable root)
      -- Each returned column must be valid against the commitments of the bid.
      unless columnsValid config sources.setup root sidecars (fun _ => bid.blobKzgCommitments) do
        throw (.invalidColumns root)) := by
  unfold validatePayloadData
  rw [isSampledPayloadDataAvailable_eq, sampledColumnsAvailable_of_indices indices]
  cases sources.columns root <;> rfl

/-- From Gloas the data of a payload is available exactly when the source gives the sampled columns.
-/
theorem validatePayloadData_ok_iff {sources : BlockSources preset fork} {root : Root}
    -- The bid of the payload.
    {bid : ExecutionPayloadBid preset fork} :
    -- The check of the data of the payload passes exactly when the parts below hold.
    validatePayloadData config sources root bid = .ok () ↔
      -- The source returns columns for the block.
      ∃ sidecars, sources.columns root = some sidecars ∧
        -- A bid that commits to no blob needs no sampled column.
        (bid.blobKzgCommitments.data.size = 0 ∨
          -- Otherwise each sampled index has a returned column.
          ∀ column ∈ sources.sampled root, ∃ sidecar ∈ sidecars, sidecar.index = column) ∧
        -- Each returned column at a sampled index passes the three checks below.
        ∀ sidecar ∈ sidecars, sidecar.index ∈ sources.sampled root →
          -- The check that the column belongs to the block passes; from Gloas it always passes.
          isDataColumnSidecarOfBlock preset sidecar root = true ∧
          -- The column has a valid shape.
          verifyDataColumnSidecar preset config sidecar (fun _ => bid.blobKzgCommitments) = true ∧
            -- The proofs of its cells match the commitments of the bid.
            verifyDataColumnSidecarKzgProofs sources.setup sidecar
              (fun _ => bid.blobKzgCommitments) = true := by
  unfold validatePayloadData
  rw [unless_ok_iff, isSampledPayloadDataAvailable_eq]
  exact sampledColumnsAvailable_ok_iff

/-- From Gloas, a bid with blobs whose source lacks a sampled column has unavailable columns. -/
theorem validatePayloadData_of_missing {sources : BlockSources preset fork} {root : Root}
    -- The bid of the payload.
    {bid : ExecutionPayloadBid preset fork}
    -- The returned columns and a column index.
    {sidecars : Array (DataColumnSidecar preset fork)} {column : DataAvailability.ColumnIndex}
    -- The bid commits to at least one blob.
    (blobs : bid.blobKzgCommitments.data.size ≠ 0)
    -- The source returns the columns `sidecars` for the block.
    (found : sources.columns root = some sidecars)
    -- The node samples the index `column`.
    (sampledColumn : column ∈ sources.sampled root)
    -- No returned column has the index `column`.
    (missing : ∀ sidecar ∈ sidecars, sidecar.index ≠ column) :
    -- The check of the data fails: the columns of the block are unavailable.
    validatePayloadData config sources root bid = .error (.columnsUnavailable root) := by
  unfold validatePayloadData
  rw [isSampledPayloadDataAvailable_eq, sampledColumnsAvailable_of_missing blobs found
    sampledColumn missing]
  rfl

/-- The first payload passes exactly when it follows a terminal block of proof of work. -/
theorem validateMergeBlock_ok {powBlock : Hash32 → Option PowBlock}
    {block : BeaconBlock preset fork}
    -- The fork is from Bellatrix and before Gloas.
    {bellatrix : .bellatrix ≤ fork ∧ fork < .glamsterdam} :
    -- The check of the first payload passes exactly when the condition below holds.
    validateMergeBlock config powBlock block bellatrix = .ok () ↔
      -- With a configured terminal block hash, the epoch must reach its activation.
      if config.TERMINAL_BLOCK_HASH ≠ Vector.replicate 32 0 then
        config.TERMINAL_BLOCK_HASH_ACTIVATION_EPOCH ≤ computeEpochAtSlot preset block.slot ∧
          -- The payload must then follow that hash.
          (block.body.executionPayload bellatrix).parentHash = config.TERMINAL_BLOCK_HASH
      -- Otherwise the node must know the block of proof of work that the payload follows.
      else ∃ terminal,
        powBlock (block.body.executionPayload bellatrix).parentHash = some terminal ∧
          -- A block whose parent hash is zero must reach the terminal total difficulty.
          if terminal.parentHash = ZERO_HASH then
            config.TERMINAL_TOTAL_DIFFICULTY ≤ terminal.totalDifficulty
          -- Any other block must have its parent known, and be terminal with that parent.
          else ∃ parent, powBlock terminal.parentHash = some parent ∧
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
      by_cases genesis : terminal.parentHash = ZERO_HASH
      · by_cases reached : config.TERMINAL_TOTAL_DIFFICULTY ≤ terminal.totalDifficulty <;>
          simp [genesis, reached, throw, throwThe, MonadExceptOf.throw, pure, Except.pure, bind,
            Except.bind]
      cases foundParent : powBlock terminal.parentHash with
      | none => simp [genesis, foundParent, throw, throwThe, MonadExceptOf.throw]
      | some parent =>
        cases valid : isValidTerminalPowBlock config terminal parent <;>
          simp [genesis, foundParent, valid, throw, throwThe, MonadExceptOf.throw, pure,
            Except.pure]

/-- At Bellatrix, a new block with the first payload of its chain passed the merge check. -/
theorem validateOnBlock_merge {checks : SignatureChecks} {sources : BlockSources preset fork}
    -- The signed block and its root.
    {signed : SignedBeaconBlock preset fork} {blockRoot : Root}
    -- The state after the block and the state after its parent.
    {state pre : BeaconState preset fork}
    -- The fork is Bellatrix.
    (bellatrix : fork = .bellatrix)
    -- The fork is from Bellatrix and before Gloas.
    (range : .bellatrix ≤ fork ∧ fork < .glamsterdam)
    -- The store holds the state `pre` after the parent.
    (found : store.blockStates[signed.message.parentRoot]? = some pre)
    -- In `pre`, the block carries the first payload of the chain.
    (merge : isMergeTransitionBlock pre signed.message.body range = true)
    -- The checks of the block pass and give the state `state`.
    (valid : store.validateOnBlock config checks sources signed blockRoot = .ok state) :
    -- The merge check of the block passes.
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
  -- From Fulu, the check of the attester slashings comes before the data.
  split at valid
  case isFalse => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at valid
  simp only [bind_ok_iff] at valid
  -- The merge test holds, so the step after the transition is the merge check.
  obtain ⟨_, _, _, _, _, checked, _⟩ := valid
  exact checked

/-- Block validation transfers to the same parent state when the receiver passes local checks. -/
theorem validateOnBlock_of_parent_state {checks : SignatureChecks}
    -- The sources that both stores share, and the store of the receiver.
    {sources : BlockSources preset fork} {receiver : Store preset fork}
    -- The signed block and its root.
    {signed : SignedBeaconBlock preset fork} {root : Root}
    -- The state after the block and the state after its parent.
    {state pre : BeaconState preset fork}
    -- The checks of the block pass in the store and give the state `state`.
    (valid : store.validateOnBlock config checks sources signed root = .ok state)
    -- The store holds the state `pre` after the parent.
    (parent : store.blockStates[signed.message.parentRoot]? = some pre)
    -- The receiver holds the same state `pre` after the parent.
    (otherParent : receiver.blockStates[signed.message.parentRoot]? = some pre)
    -- In the receiver, the check of the parent's payload passes.
    (payload : receiver.validateParentPayload signed.message = .ok ())
    -- The current slot of the receiver and the start slot of its finalized epoch.
    {current finalizedSlot : Slot}
    -- The current slot of the receiver is `current`.
    (clock : receiver.getCurrentSlot config = .ok current)
    -- The slot of the block is at most `current`.
    (notFuture : signed.message.slot ≤ current)
    -- The finalized epoch of the receiver starts at the slot `finalizedSlot`.
    (start : computeStartSlotAtEpoch preset receiver.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- That slot is less than the slot of the block.
    (above : finalizedSlot < signed.message.slot)
    -- In the receiver, the parent's checkpoint block at the finalized epoch is the finalized block.
    (ancestor : receiver.getCheckpointBlock signed.message.parentRoot
      receiver.finalizedCheckpoint.epoch = .ok receiver.finalizedCheckpoint.root) :
    -- The checks of the block pass in the receiver too, with the same state `state`.
    receiver.validateOnBlock config checks sources signed root = .ok state := by
  obtain ⟨p, pFound, _, available, transition⟩ := validateOnBlock_ok valid
  have same : p = pre := Option.some.inj (pFound.symm.trans parent)
  subst p
  have allowed := validateOnBlock_attesterSlashingsAllowed valid
  have merge := fun (bellatrix : fork = .bellatrix)
      (range : .bellatrix ≤ fork ∧ fork < .glamsterdam)
      (h : isMergeTransitionBlock pre signed.message.body range = true) =>
    validateOnBlock_merge bellatrix range parent h valid
  unfold validateOnBlock
  simp only [blockState, otherParent, pure, Except.pure, bind, Except.bind, payload, clock,
    UInt64.not_lt.mpr notFuture, ↓reduceIte, start, Except.mapError,
    UInt64.not_le.mpr above, ancestor, ne_eq, not_true_eq_false, allowed, available, transition]
  split
  · rename_i bellatrix
    split
    · rename_i h
      rw [merge bellatrix _ h]
    · rfl
  · rfl

/-! ## One run of the block handler -/

/-- The steps that add a new block to a store, with the store after each step. -/
structure AddBlockRun (config : Config) (checks : SignatureChecks)
    (sources : BlockSources preset fork) (signed : SignedBeaconBlock preset fork)
    (blockRoot : Root) (store after : Store preset fork) where
  /-- The state after the block. -/
  state : BeaconState preset fork
  /-- The block passes its checks, with that state. -/
  validOk : store.validateOnBlock config checks sources signed blockRoot = .ok state
  /-- The head before the block, for the boost. -/
  head : ForkChoiceNode
  /-- The store has that head. -/
  headOk : store.getHead config = .ok head
  /-- The store with the block, its state and the votes of the payload committee. -/
  voted : Store preset fork
  /-- The votes go to the store that holds the block and its state. -/
  votedOk : recordBlockPtcVotes config { store with
      blocks := store.blocks.insert blockRoot signed.message
      blockStates := store.blockStates.insert blockRoot state } checks signed blockRoot state =
    .ok voted
  /-- The votes of the payload committee on the timeliness of each payload. -/
  timelinessVotes :
    Since .glamsterdam fork (Std.TreeMap Root (Vector (Option Bool) preset.PTC_SIZE.toNat))
  /-- The votes of the payload committee on the data availability of each payload. -/
  availabilityVotes :
    Since .glamsterdam fork (Std.TreeMap Root (Vector (Option Bool) preset.PTC_SIZE.toNat))
  /-- The votes change only their two maps. -/
  votedEq : voted = { store with
    blocks := store.blocks.insert blockRoot signed.message
    blockStates := store.blockStates.insert blockRoot state
    payloadTimelinessVote := timelinessVotes, payloadDataAvailabilityVote := availabilityVotes }
  /-- The store with the timeliness of the block too. -/
  recorded : Store preset fork
  /-- The timeliness goes to the store with the votes. -/
  recordedOk : voted.recordBlockTimeliness config blockRoot = .ok recorded
  /-- The store with the boost updated too. -/
  boosted : Store preset fork
  /-- The boost reads the head before the block. -/
  boostedOk : recorded.updateProposerBoostRoot config head.root blockRoot = .ok boosted
  /-- The checkpoints of the state, then the tip pulled up to its epoch's end, give the result. -/
  pulledOk : (boosted.updateCheckpoints state.currentJustifiedCheckpoint
    state.finalizedCheckpoint).computePulledUpTip config blockRoot = .ok after

/-- A block that the store takes runs the steps that add it. -/
theorem addBlock_run {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork} {blockRoot : Root} {after : Store preset fork}
    (added : store.addBlock config checks sources signed blockRoot = .ok after) :
    Nonempty (AddBlockRun config checks sources signed blockRoot store after) := by
  unfold addBlock at added
  simp only [bind_ok_iff] at added
  obtain ⟨state, valid, head, headOk, voted, vote, recorded, record, boosted, boost, added⟩ := added
  obtain ⟨timeliness, availability, votedEq⟩ := recordBlockPtcVotes_onlyPtcVotes vote
  exact ⟨⟨state, valid, head, headOk, voted, vote, timeliness, availability, votedEq, recorded,
    record, boosted, boost, added⟩⟩

/-- A new block that the handler accepts is added to the store. -/
theorem onBlock_addBlock {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork} {blockRoot : Root} {after : Store preset fork}
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (added : store.onBlock config checks sources signed = .ok after) :
    store.addBlock config checks sources signed blockRoot = .ok after := by
  simpa only [onBlock, root, new, bind, Except.bind, Except.mapError, ↓reduceIte,
    Bool.false_eq_true] using added

/-- A new block that the handler accepts runs the steps that add it. -/
theorem onBlock_run {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork} {blockRoot : Root} {after : Store preset fork}
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (added : store.onBlock config checks sources signed = .ok after) :
    Nonempty (AddBlockRun config checks sources signed blockRoot store after) :=
  addBlock_run (onBlock_addBlock root new added)

/-- A block leaves the store as it was, or is new at its root and runs the steps that add it. -/
theorem onBlock_cases {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork} {after : Store preset fork}
    (added : store.onBlock config checks sources signed = .ok after) :
    after = store ∨ ∃ blockRoot, SszType.hashTreeRoot signed.message = .ok blockRoot ∧
      ¬ store.blocks.contains blockRoot ∧
      store.addBlock config checks sources signed blockRoot = .ok after ∧
      Nonempty (AddBlockRun config checks sources signed blockRoot store after) := by
  cases root : SszType.hashTreeRoot signed.message with
  | error e => simp [onBlock, root, bind, Except.bind, Except.mapError] at added
  | ok blockRoot =>
    by_cases known : store.blocks.contains blockRoot
    · simp only [onBlock, root, known, bind, Except.bind, Except.mapError, ↓reduceIte, pure,
        Except.pure, Except.ok.injEq] at added
      exact .inl added.symm
    · have added := onBlock_addBlock root known added
      exact .inr ⟨blockRoot, rfl, known, added, addBlock_run added⟩

namespace AddBlockRun

variable {checks : SignatureChecks} {sources : BlockSources preset fork}
  {signed : SignedBeaconBlock preset fork} {blockRoot : Root} {after : Store preset fork}
  (run : AddBlockRun config checks sources signed blockRoot store after)

include run

/-- After the boost, the store holds the new block. -/
theorem boosted_blocks : run.boosted.blocks = store.blocks.insert blockRoot signed.message := by
  rw [(updateProposerBoostRoot_frame run.boostedOk).2.1,
    (recordBlockTimeliness_frame run.recordedOk).2.1, run.votedEq]

/-- After the boost, the store holds the state after the new block. -/
theorem boosted_blockStates :
    run.boosted.blockStates = store.blockStates.insert blockRoot run.state := by
  rw [(updateProposerBoostRoot_frame run.boostedOk).2.2.1,
    (recordBlockTimeliness_frame run.recordedOk).2.2.1, run.votedEq]

/-- The store after the boost has the clock of the store. -/
theorem boosted_sameClock : SameClock store run.boosted := by
  have recorded := (recordBlockTimeliness_frame run.recordedOk).2.2.2.1
  rw [run.votedEq] at recorded
  exact recorded.trans (updateProposerBoostRoot_frame run.boostedOk).2.2.2.1

/-- The store after the boost has the four checkpoints of the store. -/
theorem boosted_sameCheckpoints : SameCheckpoints store run.boosted := by
  obtain ⟨-, -, -, -, ⟨j1, f1, u1, v1⟩, -⟩ := recordBlockTimeliness_frame run.recordedOk
  obtain ⟨-, -, -, -, ⟨j2, f2, u2, v2⟩, -⟩ := updateProposerBoostRoot_frame run.boostedOk
  rw [run.votedEq] at j1 f1 u1 v1
  exact ⟨j2.trans j1, f2.trans f1, u2.trans u1, v2.trans v1⟩

/-- The store after the boost has the unrealized justifications of the store. -/
theorem boosted_unrealizedJustifications :
    run.boosted.unrealizedJustifications = store.unrealizedJustifications := by
  rw [(updateProposerBoostRoot_frame run.boostedOk).2.2.2.2.2,
    (recordBlockTimeliness_frame run.recordedOk).2.2.2.2.2, run.votedEq]

/-- The handler adds the block at its root. -/
theorem blocks : after.blocks = store.blocks.insert blockRoot signed.message := by
  rw [(computePulledUpTip_frame run.pulledOk).2.1, updateCheckpoints_blocks, run.boosted_blocks]

/-- The handler adds the state after the block at its root. -/
theorem blockStates : after.blockStates = store.blockStates.insert blockRoot run.state := by
  rw [(computePulledUpTip_frame run.pulledOk).2.2.1, updateCheckpoints_blockStates,
    run.boosted_blockStates]

/-- The handler lowers neither the justified nor the finalized epoch. -/
theorem checkpointsAdvance : store.CheckpointsAdvance after :=
  ((CheckpointsAdvance.of_eq run.boosted_sameCheckpoints.justified
      run.boosted_sameCheckpoints.finalized).trans
    (updateCheckpoints_checkpointsAdvance _ _)).trans (computePulledUpTip_frame run.pulledOk).1

/-- The handler keeps the clock. -/
theorem sameClock : SameClock store after := by
  have pulled := (computePulledUpTip_frame run.pulledOk).2.2.2.1
  exact run.boosted_sameClock.trans ⟨by rw [pulled.1, updateCheckpoints_timeMs],
    by rw [pulled.2, updateCheckpoints_genesisTimeMs]⟩

/-- The state after the block is the transition of the block from the state of its parent. -/
theorem parentState : ∃ pre, store.blockStates[signed.message.parentRoot]? = some pre ∧
    stateTransition config checks sources.engine pre signed true = .ok run.state := by
  obtain ⟨pre, found, -, -, transition⟩ := validateOnBlock_ok run.validOk
  exact ⟨pre, found, transition⟩

end AddBlockRun

/-- A new block enters the store with the state after it, and no epoch falls. -/
theorem addBlock_ok {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    -- The root of the block and the store after it.
    {blockRoot : Root} {after : Store preset fork}
    -- Adding the block at `blockRoot` succeeds with the store `after`.
    (added : store.addBlock config checks sources signed blockRoot = .ok after) :
    -- The justified and the finalized checkpoints each stay or move to a greater epoch.
    store.CheckpointsAdvance after ∧
      -- The store holds the block at its root.
      after.blocks[blockRoot]? = some signed.message ∧
      -- The store held the state `pre` after the parent.
      ∃ pre state, store.blockStates[signed.message.parentRoot]? = some pre ∧
        -- The state transition from `pre` with the block gives `state`.
        stateTransition config checks sources.engine pre signed true = .ok state ∧
        -- The store holds `state` as the state after the block.
        after.blockStates[blockRoot]? = some state := by
  obtain ⟨run⟩ := addBlock_run added
  obtain ⟨pre, found, transition⟩ := run.parentState
  exact ⟨run.checkpointsAdvance, by simp [run.blocks], pre, run.state, found, transition,
    by simp [run.blockStates]⟩

/-- A block that the store holds already leaves the store as it was. -/
theorem onBlock_known {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    {blockRoot : Root} (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (known : store.blocks.contains blockRoot) :
    store.onBlock config checks sources signed = .ok store := by
  simp [onBlock, root, known, bind, Except.bind, Except.mapError, pure, Except.pure]

/-- A new block enters the store with the state after it, and no epoch falls. -/
theorem onBlock_new {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    -- The root of the block and the store after it.
    {blockRoot : Root} {after : Store preset fork}
    -- The root of the block is `blockRoot`.
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    -- The store holds no block at that root.
    (new : ¬ store.blocks.contains blockRoot)
    -- The handler accepts the block with the store `after`.
    (added : store.onBlock config checks sources signed = .ok after) :
    -- The justified and the finalized checkpoints each stay or move to a greater epoch.
    store.CheckpointsAdvance after ∧
      -- The store holds the block at its root.
      after.blocks[blockRoot]? = some signed.message ∧
      -- The store held the state `pre` after the parent.
      ∃ pre state, store.blockStates[signed.message.parentRoot]? = some pre ∧
        -- The state transition from `pre` with the block gives `state`.
        stateTransition config checks sources.engine pre signed true = .ok state ∧
        -- The store holds `state` as the state after the block.
        after.blockStates[blockRoot]? = some state := by
  exact addBlock_ok (onBlock_addBlock root new added)

/-- A new block enters the store at its root, with the state that the transition computes for it.
-/
theorem onBlock_insert {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    -- The root of the block and the store after it.
    {blockRoot : Root} {after : Store preset fork}
    -- The root of the block is `blockRoot`.
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    -- The store holds no block at that root.
    (new : ¬ store.blocks.contains blockRoot)
    -- The handler accepts the block with the store `after`.
    (added : store.onBlock config checks sources signed = .ok after) :
    -- The blocks gain the block at its root, and no other block changes.
    after.blocks = store.blocks.insert blockRoot signed.message ∧
      -- The store held the state `pre` after the parent.
      ∃ pre state, store.blockStates[signed.message.parentRoot]? = some pre ∧
        -- The state transition from `pre` with the block gives `state`.
        stateTransition config checks sources.engine pre signed true = .ok state ∧
        -- The states gain `state` at the root of the block, and no other state changes.
        after.blockStates = store.blockStates.insert blockRoot state := by
  obtain ⟨run⟩ := onBlock_run root new added
  obtain ⟨pre, found, transition⟩ := run.parentState
  exact ⟨run.blocks, pre, run.state, found, transition, run.blockStates⟩

/-- A new block that the handler accepts passed the check of its parent's payload.

From Gloas, a block that builds on a full parent finds that payload verified. -/
theorem onBlock_validateParentPayload {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork}
    {blockRoot : Root} {after : Store preset fork}
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (added : store.onBlock config checks sources signed = .ok after) :
    store.validateParentPayload signed.message = .ok () := by
  obtain ⟨run⟩ := onBlock_run root new added
  exact (validateOnBlock_ok run.validOk).choose_spec.2.1

/-- A new block that the handler accepts is not from the future, and is after the finalized slot.
-/
theorem onBlock_checks {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    -- The root of the block and the store after it.
    {blockRoot : Root} {after : Store preset fork}
    -- The root of the block is `blockRoot`.
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    -- The store holds no block at that root.
    (new : ¬ store.blocks.contains blockRoot)
    -- The handler accepts the block with the store `after`.
    (added : store.onBlock config checks sources signed = .ok after) :
    -- The slot of the block is at most the current slot.
    (∃ current, store.getCurrentSlot config = .ok current ∧ signed.message.slot ≤ current) ∧
      -- The finalized epoch starts at a slot `finalizedSlot`.
      (∃ finalizedSlot,
        computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot ∧
          -- That slot is less than the slot of the block.
          finalizedSlot < signed.message.slot) ∧
      -- The checkpoint block of the parent's chain at the finalized epoch is the finalized block.
      store.getCheckpointBlock signed.message.parentRoot store.finalizedCheckpoint.epoch =
        .ok store.finalizedCheckpoint.root := by
  obtain ⟨run⟩ := onBlock_run root new added
  exact validateOnBlock_checks run.validOk

/-- At Fulu, a new block with blobs that the handler accepts has every sampled column, each valid.
-/
theorem onBlock_sampled {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    -- The root of the block and the store after it.
    {blockRoot : Root} {after : Store preset fork}
    -- The fork is Fulu or later.
    (fulu : .fusaka ≤ fork)
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The root of the block is `blockRoot`.
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    -- The store holds no block at that root.
    (new : ¬ store.blocks.contains blockRoot)
    -- The block has at least one blob.
    (blobs : (signed.message.body.blobKzgCommitments
      ⟨Nat.le_trans (by decide) fulu, before⟩).data.size ≠ 0)
    -- The handler accepts the block with the store `after`.
    (added : store.onBlock config checks sources signed = .ok after) :
    -- The source returns columns for the block.
    ∃ sidecars, sources.columns blockRoot = some sidecars ∧
      -- Each sampled index has a returned column that passes the three checks below.
      ∀ column ∈ sources.sampled blockRoot, ∃ sidecar ∈ sidecars, sidecar.index = column ∧
        -- The column carries the header of the block and a branch to the body.
        isDataColumnSidecarOfBlock preset sidecar blockRoot = true ∧
        -- The column has a valid shape.
        verifyDataColumnSidecar preset config sidecar
            (fun _ => signed.message.body.blobKzgCommitments
              ⟨Nat.le_trans (by decide) fulu, before⟩) = true ∧
          -- The proofs of its cells match the commitments of the block.
          verifyDataColumnSidecarKzgProofs sources.setup sidecar
            (fun _ => signed.message.body.blobKzgCommitments
              ⟨Nat.le_trans (by decide) fulu, before⟩) = true := by
  obtain ⟨run⟩ := onBlock_run root new added
  -- The block passed the check of its data, which is the sampled check at Fulu.
  have data := (validateOnBlock_ok run.validOk).choose_spec.2.2.1
  have deneb : .dencun ≤ fork := Nat.le_trans (by decide) fulu
  have gloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  unfold validateDataAvailability isDataAvailable at data
  simp only [gloas, deneb, fulu, dite_false, dite_true, ite_true, isSampledDataAvailable_eq] at data
  exact sampledColumnsAvailable_sampled blobs (unless_ok_iff.mp data)

/-- At Fulu, the handler rejects a new block with blobs when the source lacks a sampled column. -/
theorem onBlock_of_missing {checks : SignatureChecks} {sources : BlockSources preset fork}
    -- The signed block and its root.
    {signed : SignedBeaconBlock preset fork} {blockRoot : Root}
    -- The returned columns and a column index.
    {sidecars : Array (DataColumnSidecar preset fork)} {column : DataAvailability.ColumnIndex}
    -- The fork is Fulu or later.
    (fulu : .fusaka ≤ fork)
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The root of the block is `blockRoot`.
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    -- The store holds no block at that root.
    (new : ¬ store.blocks.contains blockRoot)
    -- The block has at least one blob.
    (blobs : (signed.message.body.blobKzgCommitments
      ⟨Nat.le_trans (by decide) fulu, before⟩).data.size ≠ 0)
    -- The source returns the columns `sidecars` for the block.
    (found : sources.columns blockRoot = some sidecars)
    -- The node samples the index `column`.
    (sampledColumn : column ∈ sources.sampled blockRoot)
    -- No returned column has the index `column`.
    (missing : ∀ sidecar ∈ sidecars, sidecar.index ≠ column)
    -- Any store.
    (after : Store preset fork) :
    -- The handler does not accept the block with the store `after`.
    store.onBlock config checks sources signed ≠ .ok after := by
  intro added
  obtain ⟨returned, returnedFound, all⟩ := onBlock_sampled fulu before root new blobs added
  rw [found, Option.some.injEq] at returnedFound
  subst returnedFound
  obtain ⟨sidecar, mem, same, -⟩ := all column sampledColumn
  exact missing sidecar mem same

/-- At Fulu, a node that samples at least its sampling columns gets each column that it custodies.
-/
theorem onBlock_custody {checks : SignatureChecks} {sources : BlockSources preset fork}
    -- The signed block, its root and the store after it.
    {signed : SignedBeaconBlock preset fork} {blockRoot : Root} {after : Store preset fork}
    -- The node, its custody group count, and the fuel of the two searches of groups.
    {nodeId : DataAvailability.NodeID} {custodyGroupCount : UInt64} {fuel fuel' : Nat}
    -- The custody columns and the sampling columns.
    {custody sampling : List DataAvailability.ColumnIndex}
    -- The fork is Fulu or later.
    (fulu : .fusaka ≤ fork)
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The root of the block is `blockRoot`.
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    -- The store holds no block at that root.
    (new : ¬ store.blocks.contains blockRoot)
    -- The block has at least one blob.
    (blobs : (signed.message.body.blobKzgCommitments
      ⟨Nat.le_trans (by decide) fulu, before⟩).data.size ≠ 0)
    -- The custody columns of the node are `custody`, found with the fuel `fuel`.
    (custodied : DataAvailability.getCustodyColumns config preset nodeId custodyGroupCount fuel =
      .ok custody)
    -- The sampling columns of the node are `sampling`, found with the fuel `fuel'`.
    (computed : DataAvailability.getSamplingColumns config preset nodeId custodyGroupCount fuel' =
      .ok sampling)
    -- Each sampling column is among the indices that the node samples for the block.
    (covers : ∀ column ∈ sampling, column ∈ sources.sampled blockRoot)
    -- The handler accepts the block with the store `after`.
    (added : store.onBlock config checks sources signed = .ok after) :
    -- The source returns columns for the block.
    ∃ sidecars, sources.columns blockRoot = some sidecars ∧
      -- Each custody column has a returned column that passes the three checks below.
      ∀ column ∈ custody, ∃ sidecar ∈ sidecars, sidecar.index = column ∧
        -- The column carries the header of the block and a branch to the body.
        isDataColumnSidecarOfBlock preset sidecar blockRoot = true ∧
        -- The column has a valid shape.
        verifyDataColumnSidecar preset config sidecar
            (fun _ => signed.message.body.blobKzgCommitments
              ⟨Nat.le_trans (by decide) fulu, before⟩) = true ∧
          -- The proofs of its cells match the commitments of the block.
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
  rcases onBlock_cases added with rfl | ⟨_, -, -, -, ⟨run⟩⟩
  · exact CheckpointsAdvance.refl _
  · exact run.checkpointsAdvance

/-- A block keeps the clock. -/
theorem onBlock_sameClock {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork} {after : Store preset fork}
    (added : store.onBlock config checks sources signed = .ok after) : SameClock store after := by
  rcases onBlock_cases added with rfl | ⟨_, -, -, -, ⟨run⟩⟩
  · exact .refl _
  · exact run.sameClock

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
    -- The voted block, a checkpoint root, the slot after the attestation and the current slot.
    {voted : BeaconBlock preset fork} {checkpoint : Root} {due current : Slot}
    -- The target epoch is the epoch of the slot of the attestation.
    (epoch : ¬ attestation.data.target.epoch ≠ computeEpochAtSlot preset attestation.data.slot)
    -- The store holds the voted block `voted`.
    (votedOk : store.block attestation.data.beaconBlockRoot = .ok voted)
    -- The slot of the attestation is not less than the slot of `voted`.
    (notFuture : ¬ attestation.data.slot < voted.slot)
    -- The checkpoint block of the chain of the vote at the target epoch is `checkpoint`.
    (checkpointOk : store.getCheckpointBlock attestation.data.beaconBlockRoot
      attestation.data.target.epoch = .ok checkpoint)
    -- The target root is `checkpoint`.
    (same : ¬ attestation.data.target.root ≠ checkpoint)
    -- The slot after the attestation is `due`, with no overflow.
    (dueOk : (addChecked attestation.data.slot 1).mapError ForkChoiceError.arith = .ok due)
    -- The current slot is `current`.
    (currentOk : store.getCurrentSlot config = .ok current)
    -- The current slot is not less than `due`.
    (notLate : ¬ current < due) :
    -- The store holds the voted block.
    (∃ block, store.blocks[attestation.data.beaconBlockRoot]? = some block ∧
      -- Its slot is at most the slot of the attestation.
      block.slot ≤ attestation.data.slot) ∧
    -- The target epoch is the epoch of the slot of the attestation.
    attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot ∧
    -- The target root is the checkpoint block of the chain of the vote at the target epoch.
    store.getCheckpointBlock attestation.data.beaconBlockRoot attestation.data.target.epoch =
      .ok attestation.data.target.root ∧
    -- The slot of the attestation is less than the current slot.
    ∃ current, store.getCurrentSlot config = .ok current ∧ attestation.data.slot < current := by
  refine ⟨⟨voted, block_ok_iff.mp votedOk, UInt64.not_lt.mp notFuture⟩, Classical.not_not.mp epoch,
    by rw [checkpointOk, Classical.not_not.mp same], current, currentOk, ?_⟩
  obtain ⟨-, dueNat⟩ := addChecked_ok_iff.mp (mapError_ok_iff.mp dueOk)
  have le := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp notLate)
  rw [UInt64.lt_iff_toNat_lt]
  simp only [UInt64.toNat_one] at dueNat
  omega

/-- An attestation that passes its checks votes for a known block. -/
theorem validateOnAttestation_ok {attestation : Attestation preset fork} {isFromBlock : Bool}
    -- The checks of the attestation pass.
    (valid : store.validateOnAttestation config attestation isFromBlock = .ok ()) :
    -- The store holds the voted block.
    (∃ block, store.blocks[attestation.data.beaconBlockRoot]? = some block ∧
      -- Its slot is at most the slot of the attestation.
      block.slot ≤ attestation.data.slot) ∧
    -- The target epoch is the epoch of the slot of the attestation.
    attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot ∧
    -- The target root is the checkpoint block of the chain of the vote at the target epoch.
    store.getCheckpointBlock attestation.data.beaconBlockRoot attestation.data.target.epoch =
      .ok attestation.data.target.root ∧
    -- The slot of the attestation is less than the current slot.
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

/-- After the recent target, block, payload and checkpoint checks, a wire vote waits for its slot.

It passes once its slot is past, and is deferred until then. -/
theorem validateOnAttestation_eq_of_facts {attestation : Attestation preset fork}
    {voted : BeaconBlock preset fork}
    -- The current slot of the store is `current`.
    {current : Slot} (currentOk : store.getCurrentSlot config = .ok current)
    -- The target epoch is the current epoch or the one before it.
    (recent : attestation.data.target.epoch = computeEpochAtSlot preset current ∨
      attestation.data.target.epoch = saturatingSub (computeEpochAtSlot preset current) 1)
    -- The target epoch is the epoch of the vote's slot.
    (epoch : attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot)
    -- The store holds the voted block `voted`.
    (votedKnown : store.blocks[attestation.data.beaconBlockRoot]? = some voted)
    -- The voted block is at or before the vote's slot.
    (notFuture : voted.slot ≤ attestation.data.slot)
    -- From Gloas, the store accepts the payload status that the vote names.
    (payload : ∀ gloas : .glamsterdam ≤ fork,
      store.validatePayloadVote gloas attestation voted = .ok ())
    -- The voted block's checkpoint at the target epoch is the target root.
    (checkpoint : store.getCheckpointBlock attestation.data.beaconBlockRoot
      attestation.data.target.epoch = .ok attestation.data.target.root)
    -- The next slot fits in 64 bits.
    (slotBound : attestation.data.slot.toNat + 1 < 2 ^ 64) :
    -- The store accepts a past vote and defers a vote whose slot has yet to end.
    store.validateOnAttestation config attestation false =
      if attestation.data.slot < current then .ok ()
      else .error (.attestationNotYetDue attestation.data.slot current) := by
  have dueOk := addChecked_of_lt (a := attestation.data.slot) (b := 1)
    (by simpa using slotBound)
  have dueBound : current < attestation.data.slot + 1 ↔ ¬ attestation.data.slot < current := by
    rw [UInt64.lt_iff_toNat_lt, toNat_add_of_lt (by simpa using slotBound),
      UInt64.lt_iff_toNat_lt, UInt64.toNat_one]
    omega
  have recentOk : store.validateTargetEpochAgainstCurrentTime config attestation = .ok () := by
    simp [validateTargetEpochAgainstCurrentTime, getCurrentStoreEpoch, currentOk, recent,
      bind, Except.bind, pure, Except.pure]
  -- The checkpoint is an ancestor of the voted block, so the store holds the target block.
  obtain ⟨_, _, -, targetKnown, -, -⟩ := isAncestor_of_getCheckpointBlock checkpoint
  have targetOk := block_ok_iff.mpr targetKnown
  have votedOk := block_ok_iff.mpr votedKnown
  have notEarlier := UInt64.not_lt.mpr notFuture
  unfold validateOnAttestation
  by_cases gloas : .glamsterdam ≤ fork <;> by_cases past : attestation.data.slot < current <;>
    simp [gloas, recentOk, targetOk, votedOk, notEarlier, payload,
      ← epoch, checkpoint, dueOk, currentOk, dueBound, past, bind, Except.bind,
      pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
      Except.mapError, discard, Functor.mapConst, Except.map]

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

/-- After an attestation, each of its voters that does not equivocate has a recent vote. -/
theorem onAttestation_voted {checks : SignatureChecks} {attestation : Attestation preset fork}
    -- Whether the attestation comes from a block, and the store after it.
    {isFromBlock : Bool} {after : Store preset fork}
    -- The handler accepts the attestation with the store `after`.
    (attested : store.onAttestation config checks attestation isFromBlock = .ok after) :
    -- The store after holds the state `targetState` of the target checkpoint.
    ∃ targetState indexed, after.checkpointStates[attestation.data.target]? = some targetState ∧
      -- In that state, the indexed form of the attestation is `indexed`.
      getIndexedAttestation targetState attestation = .ok indexed ∧
      -- Each attester of `indexed` that does not equivocate has a latest vote `m`.
      ∀ i ∈ indexed.attestingIndices.data.toList, i ∉ after.equivocatingIndices →
        ∃ m, after.latestMessages[i]? = some m ∧
          -- The rank of `m` is at least that of the vote of the attestation.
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

/-- An accepted vote of the payload committee for the slot of its block sets its votes. -/
theorem onPayloadAttestationMessage_votes {checks : SignatureChecks}
    -- A proof that the fork is Gloas or later, the vote, and whether it comes from a block.
    {gloas : .glamsterdam ≤ fork} {message : PayloadAttestationMessage} {isFromBlock : Bool}
    -- The state after the voted block, and the store after the vote.
    {state : BeaconState preset fork} {after : Store preset fork}
    -- The store holds the state `state` after the voted block.
    (found : store.blockStates[message.data.beaconBlockRoot]? = some state)
    -- The vote is for the slot of that state.
    (same : message.data.slot = state.slot)
    -- The handler accepts the vote with the store `after`.
    (accepted : store.onPayloadAttestationMessage config checks gloas message isFromBlock =
      .ok after) :
    -- The committee of the slot, read in `state`, is `ptc`.
    ∃ ptc timeliness availability, getPtc config state gloas message.data.slot = .ok ptc ∧
      -- The validator holds at least one position in that committee.
      ptcPositions ptc message.validatorIndex ≠ [] ∧
      -- The timeliness votes on the voted block are `timeliness`.
      (after.payloadTimelinessVote gloas)[message.data.beaconBlockRoot]? = some timeliness ∧
      -- The data availability votes on the voted block are `availability`.
      (after.payloadDataAvailabilityVote gloas)[message.data.beaconBlockRoot]? =
        some availability ∧
      -- At each position of the validator, the store holds both values of the vote.
      ∀ position ∈ ptcPositions ptc message.validatorIndex,
        -- The timeliness vote is whether the payload is present.
        timeliness[position] = some message.data.payloadPresent ∧
        -- The availability vote is whether the blob data is available.
        availability[position] = some message.data.blobDataAvailable := by
  obtain ⟨_, held, ⟨other, -⟩ | ⟨-, ptc, ptcOk, nonempty, accepted⟩⟩ :=
    onPayloadAttestationMessage_cases accepted
  · cases found.symm.trans held
    exact absurd same other
  cases found.symm.trans held
  unfold recordPtcVotes at accepted
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  obtain ⟨timeliness, -, availability, -, rfl⟩ := accepted
  refine ⟨ptc, setPtcVotes timeliness (ptcPositions ptc message.validatorIndex)
    message.data.payloadPresent, setPtcVotes availability
    (ptcPositions ptc message.validatorIndex) message.data.blobDataAvailable,
    same ▸ ptcOk, nonempty, by simp, by simp, fun position mem =>
    ⟨setPtcVotes_get_of_mem mem, setPtcVotes_get_of_mem mem⟩⟩

/-- An accepted envelope names a block whose state the store holds, and the store keeps it. -/
theorem onExecutionPayloadEnvelope_ok {checks : SignatureChecks}
    {sources : BlockSources preset fork}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} {after : Store preset fork}
    -- The store accepts the envelope `signed` and becomes `after`.
    (accepted : store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after) :
    -- The store holds a state of the block that the envelope names.
    ∃ state, store.blockStates[signed.message.beaconBlockRoot]? = some state ∧
      -- The data of the payload is available against the bid in that state.
      validatePayloadData config sources signed.message.beaconBlockRoot
        (state.latestExecutionPayloadBid gloas) = .ok () ∧
      -- The envelope passes its checks against that state.
      verifyExecutionPayloadEnvelope config checks sources.engine state gloas signed = .ok () ∧
      -- The store keeps the envelope at the root of its block, and nothing else changes.
      after = { store with payloads := fun _ =>
        (store.payloads gloas).insert signed.message.beaconBlockRoot signed.message } := by
  unfold onExecutionPayloadEnvelope at accepted
  simp only [bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  obtain ⟨state, found, available, data, checked, verified, rfl⟩ := accepted
  cases available
  cases checked
  exact ⟨state, blockState_ok_iff.mp found, data, verified, rfl⟩

/-- With every check passed, the handler keeps the envelope: the converse of the theorem above. -/
theorem onExecutionPayloadEnvelope_of_ok {checks : SignatureChecks}
    -- The sources, a proof that the fork is Gloas or later, the envelope and a state.
    {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} {state : BeaconState preset fork}
    -- The store holds `state` after the block that the envelope names.
    (found : store.blockStates[signed.message.beaconBlockRoot]? = some state)
    -- The data of the payload is available against the bid in `state`.
    (data : validatePayloadData config sources signed.message.beaconBlockRoot
      (state.latestExecutionPayloadBid gloas) = .ok ())
    -- The envelope passes its checks against `state`.
    (verified : verifyExecutionPayloadEnvelope config checks sources.engine state gloas signed =
      .ok ()) :
    -- The handler accepts the envelope and keeps it at the root of its block, with no other change.
    store.onExecutionPayloadEnvelope config checks sources gloas signed =
      .ok { store with payloads := fun _ =>
        (store.payloads gloas).insert signed.message.beaconBlockRoot signed.message } := by
  simp [onExecutionPayloadEnvelope, blockState_ok_iff.mpr found, data, verified, Except.mapError,
    bind, Except.bind, pure, Except.pure]

/-- An envelope of a block whose state the store does not hold is an error. -/
theorem onExecutionPayloadEnvelope_of_unknown {checks : SignatureChecks}
    {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork}
    (missing : store.blockStates[signed.message.beaconBlockRoot]? = none) :
    store.onExecutionPayloadEnvelope config checks sources gloas signed =
      .error (.unknownBlockState signed.message.beaconBlockRoot) := by
  simp [onExecutionPayloadEnvelope, blockState, missing, throw, throwThe, MonadExceptOf.throw,
    bind, Except.bind]

/-- With the state held, an error of the data check is the handler's error. -/
theorem onExecutionPayloadEnvelope_of_data_error {checks : SignatureChecks}
    -- The sources, a proof that the fork is Gloas or later, the envelope and a state.
    {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} {state : BeaconState preset fork}
    -- An error of the fork choice.
    {e : ForkChoiceError}
    -- The store holds `state` after the block that the envelope names.
    (found : store.blockStates[signed.message.beaconBlockRoot]? = some state)
    -- The check of the data of the payload against the bid in `state` fails with `e`.
    (data : validatePayloadData config sources signed.message.beaconBlockRoot
      (state.latestExecutionPayloadBid gloas) = .error e) :
    -- The handler fails with the same error `e`.
    store.onExecutionPayloadEnvelope config checks sources gloas signed = .error e := by
  simp [onExecutionPayloadEnvelope, blockState_ok_iff.mpr found, data, bind, Except.bind]

/-- From Gloas, an accepted envelope whose bid has blobs has every sampled column, each valid. -/
theorem onExecutionPayloadEnvelope_sampled {checks : SignatureChecks}
    -- The sources, a proof that the fork is Gloas or later, the envelope and a state.
    {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} {state : BeaconState preset fork}
    -- The store after the envelope.
    {after : Store preset fork}
    -- The store holds `state` after the block that the envelope names.
    (found : store.blockStates[signed.message.beaconBlockRoot]? = some state)
    -- The bid in `state` commits to at least one blob.
    (blobs : (state.latestExecutionPayloadBid gloas).blobKzgCommitments.data.size ≠ 0)
    -- The handler accepts the envelope with the store `after`.
    (accepted : store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after) :
    -- The source returns columns for the block.
    ∃ sidecars, sources.columns signed.message.beaconBlockRoot = some sidecars ∧
      -- Each sampled index has a returned column that passes the three checks below.
      ∀ column ∈ sources.sampled signed.message.beaconBlockRoot,
        ∃ sidecar ∈ sidecars, sidecar.index = column ∧
          -- The check that the column belongs to the block passes; from Gloas it always passes.
          isDataColumnSidecarOfBlock preset sidecar signed.message.beaconBlockRoot = true ∧
          -- The column has a valid shape.
          verifyDataColumnSidecar preset config sidecar
              (fun _ => (state.latestExecutionPayloadBid gloas).blobKzgCommitments) = true ∧
            -- The proofs of its cells match the commitments of the bid.
            verifyDataColumnSidecarKzgProofs sources.setup sidecar
              (fun _ => (state.latestExecutionPayloadBid gloas).blobKzgCommitments) = true := by
  obtain ⟨held, heldFound, data, -⟩ := onExecutionPayloadEnvelope_ok accepted
  rw [found, Option.some.injEq] at heldFound
  subst heldFound
  -- The payload passed the sampled check against the commitments of its bid.
  unfold validatePayloadData at data
  exact sampledColumnsAvailable_sampled blobs (unless_ok_iff.mp data)

/-- From Gloas, the handler reports unavailable columns exactly when a sampled column is missing.

This holds for a bid with blobs, when the source answers for the block. -/
theorem onExecutionPayloadEnvelope_eq_columnsUnavailable_iff {checks : SignatureChecks}
    -- The sources, a proof that the fork is Gloas or later, the envelope and a state.
    {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} {state : BeaconState preset fork}
    -- The returned columns.
    {sidecars : Array (DataColumnSidecar preset fork)}
    -- The store holds `state` after the block that the envelope names.
    (found : store.blockStates[signed.message.beaconBlockRoot]? = some state)
    -- The bid in `state` commits to at least one blob.
    (blobs : (state.latestExecutionPayloadBid gloas).blobKzgCommitments.data.size ≠ 0)
    -- The source returns the columns `sidecars` for the block.
    (returned : sources.columns signed.message.beaconBlockRoot = some sidecars) :
    -- The handler fails with unavailable columns.
    store.onExecutionPayloadEnvelope config checks sources gloas signed =
        .error (.columnsUnavailable signed.message.beaconBlockRoot) ↔
      -- The node samples an index that no returned column has.
      ∃ column ∈ sources.sampled signed.message.beaconBlockRoot,
        ∀ sidecar ∈ sidecars, sidecar.index ≠ column := by
  refine ⟨fun failed => ?_, fun ⟨column, sampledColumn, missing⟩ =>
    onExecutionPayloadEnvelope_of_data_error found
      (validatePayloadData_of_missing blobs returned sampledColumn missing)⟩
  -- Only the sampled check fails with this error, and only when a sampled column is missing.
  simpa [onExecutionPayloadEnvelope, blockState_ok_iff.mpr found, bind_eq_error_iff,
    mapError_eq_error_iff, pure_eq_ok, validatePayloadData, isSampledPayloadDataAvailable,
    sampledColumnsAvailable, returned, Array.forall_mem_iff_forall_getElem,
    mt Array.size_eq_zero_iff.mpr blobs, throw_eq_error, error_bind] using failed

/-- From Gloas, when two sources answer, the handler reads only their columns at sampled indices.
-/
theorem onExecutionPayloadEnvelope_eq_of_mem_iff {checks : SignatureChecks}
    -- The sources, a proof that the fork is Gloas or later, and the envelope.
    {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork}
    -- Another answer for each block, and the columns that each answer returns for this one.
    {inbox : Root → Option (Array (DataColumnSidecar preset fork))}
    {first second : Array (DataColumnSidecar preset fork)}
    -- The source returns the columns `first` for the block.
    (returned : sources.columns signed.message.beaconBlockRoot = some first)
    -- The other answer returns the columns `second` for the block.
    (answer : inbox signed.message.beaconBlockRoot = some second)
    -- At each sampled index, both return the same columns.
    (same : ∀ sidecar, sidecar.index ∈ sources.sampled signed.message.beaconBlockRoot →
      (sidecar ∈ second ↔ sidecar ∈ first)) :
    -- The handler gives the same result with either answer.
    store.onExecutionPayloadEnvelope config checks { sources with columns := inbox } gloas signed =
      store.onExecutionPayloadEnvelope config checks sources gloas signed := by
  cases found : store.blockStates[signed.message.beaconBlockRoot]? with
  | none =>
    rw [onExecutionPayloadEnvelope_of_unknown found, onExecutionPayloadEnvelope_of_unknown found]
  | some state =>
    have check := sampledColumnsAvailable_eq_of_mem_iff (config := config)
      (commitments := (state.latestExecutionPayloadBid gloas).blobKzgCommitments) returned answer
      same
    simp only [onExecutionPayloadEnvelope, blockState_ok_iff.mpr found, bind, Except.bind,
      validatePayloadData, isSampledPayloadDataAvailable, check]

/-- From Gloas, a node that samples at least its sampling columns gets each column it custodies.
-/
theorem onExecutionPayloadEnvelope_custody {checks : SignatureChecks}
    -- The sources, a proof that the fork is Gloas or later, the envelope and a state.
    {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} {state : BeaconState preset fork}
    -- The store after the envelope.
    {after : Store preset fork}
    -- The node, its custody group count, and the fuel of the two searches of groups.
    {nodeId : DataAvailability.NodeID} {custodyGroupCount : UInt64} {fuel fuel' : Nat}
    -- The custody columns and the sampling columns.
    {custody sampling : List DataAvailability.ColumnIndex}
    -- The store holds `state` after the block that the envelope names.
    (found : store.blockStates[signed.message.beaconBlockRoot]? = some state)
    -- The bid in `state` commits to at least one blob.
    (blobs : (state.latestExecutionPayloadBid gloas).blobKzgCommitments.data.size ≠ 0)
    -- The custody columns of the node are `custody`, found with the fuel `fuel`.
    (custodied : DataAvailability.getCustodyColumns config preset nodeId custodyGroupCount fuel =
      .ok custody)
    -- The sampling columns of the node are `sampling`, found with the fuel `fuel'`.
    (computed : DataAvailability.getSamplingColumns config preset nodeId custodyGroupCount fuel' =
      .ok sampling)
    -- Each sampling column is among the indices that the node samples for the block.
    (covers : ∀ column ∈ sampling, column ∈ sources.sampled signed.message.beaconBlockRoot)
    -- The handler accepts the envelope with the store `after`.
    (accepted : store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after) :
    -- The source returns columns for the block.
    ∃ sidecars, sources.columns signed.message.beaconBlockRoot = some sidecars ∧
      -- Each custody column has a returned column that passes the three checks below.
      ∀ column ∈ custody, ∃ sidecar ∈ sidecars, sidecar.index = column ∧
        -- The check that the column belongs to the block passes; from Gloas it always passes.
        isDataColumnSidecarOfBlock preset sidecar signed.message.beaconBlockRoot = true ∧
        -- The column has a valid shape.
        verifyDataColumnSidecar preset config sidecar
            (fun _ => (state.latestExecutionPayloadBid gloas).blobKzgCommitments) = true ∧
          -- The proofs of its cells match the commitments of the bid.
          verifyDataColumnSidecarKzgProofs sources.setup sidecar
            (fun _ => (state.latestExecutionPayloadBid gloas).blobKzgCommitments) = true := by
  obtain ⟨sidecars, columnsFound, all⟩ :=
    onExecutionPayloadEnvelope_sampled found blobs accepted
  exact ⟨sidecars, columnsFound, fun column member => all column (covers column
    (DataAvailability.custodyColumns_subset_samplingColumns custodied computed column member))⟩

/-- With the state and the data, an envelope that fails its checks is a transition error. -/
theorem onExecutionPayloadEnvelope_of_invalid {checks : SignatureChecks}
    -- The sources, a proof that the fork is Gloas or later, the envelope and a state.
    {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} {state : BeaconState preset fork}
    -- An error of the state transition.
    {e : TransitionError}
    -- The store holds `state` after the block that the envelope names.
    (found : store.blockStates[signed.message.beaconBlockRoot]? = some state)
    -- The data of the payload is available against the bid in `state`.
    (data : validatePayloadData config sources signed.message.beaconBlockRoot
      (state.latestExecutionPayloadBid gloas) = .ok ())
    -- The checks of the envelope against `state` fail with `e`.
    (invalid : verifyExecutionPayloadEnvelope config checks sources.engine state gloas signed =
      .error e) :
    -- The handler fails with `e` as a transition error.
    store.onExecutionPayloadEnvelope config checks sources gloas signed =
      .error (.transition e) := by
  simp [onExecutionPayloadEnvelope, blockState_ok_iff.mpr found, data, invalid, Except.mapError,
    bind, Except.bind]

/-- After an accepted envelope, the payload of its block counts as verified. -/
theorem onExecutionPayloadEnvelope_verified {checks : SignatureChecks}
    {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} {after : Store preset fork}
    (accepted : store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after) :
    after.isPayloadVerified gloas signed.message.beaconBlockRoot = true := by
  obtain ⟨_, _, _, _, rfl⟩ := onExecutionPayloadEnvelope_ok accepted
  simp [isPayloadVerified]

/-- After an accepted envelope, the verified payloads are those before and that of its block. -/
theorem onExecutionPayloadEnvelope_isPayloadVerified_iff {checks : SignatureChecks}
    {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} {after : Store preset fork}
    (accepted : store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after)
    (root : Root) :
    after.isPayloadVerified gloas root = true ↔
      store.isPayloadVerified gloas root = true ∨ root = signed.message.beaconBlockRoot := by
  obtain ⟨_, _, _, _, rfl⟩ := onExecutionPayloadEnvelope_ok accepted
  by_cases same : root = signed.message.beaconBlockRoot
  · subst same
    simp [isPayloadVerified, Std.TreeMap.contains_insert]
  · simp [isPayloadVerified, Std.TreeMap.contains_insert, same, Ne.symm same]

/-- An accepted envelope changes at most the envelopes. -/
theorem onExecutionPayloadEnvelope_changes {checks : SignatureChecks}
    {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} {after : Store preset fork}
    (accepted : store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after) :
    ∃ payloads, after = { store with payloads := payloads } := by
  obtain ⟨_, _, _, _, rfl⟩ := onExecutionPayloadEnvelope_ok accepted
  exact ⟨_, rfl⟩

/-- An accepted envelope lowers no epoch, and keeps the blocks and their states. -/
theorem onExecutionPayloadEnvelope_frame {checks : SignatureChecks}
    {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} {after : Store preset fork}
    (accepted : store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after) :
    store.CheckpointsAdvance after ∧ after.blocks = store.blocks ∧
      after.blockStates = store.blockStates := by
  obtain ⟨_, rfl⟩ := onExecutionPayloadEnvelope_changes accepted
  exact ⟨CheckpointsAdvance.refl _, rfl, rfl⟩

/-- From Gloas, an accepted envelope keeps the clock. -/
theorem onExecutionPayloadEnvelope_sameClock {checks : SignatureChecks}
    {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} {after : Store preset fork}
    (accepted : store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after) :
    SameClock store after := by
  obtain ⟨_, rfl⟩ := onExecutionPayloadEnvelope_changes accepted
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
