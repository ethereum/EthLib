module

public import EthLib.Consensus.PayloadTimeliness
public import EthLib.Consensus.Proofs.ForkChoice.BlockAgreement
public import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
import EthLib.Consensus.Proofs.PayloadTimeliness
import EthLib.Consensus.Proofs.Preset
import EthLib.Consensus.Proofs.Time
import EthLib.Consensus.Proofs.Transition.PtcKept
import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance

/-!
# Proofs: one shuffling dependent root fixes the payload committees of an epoch

The dependent root of an epoch is the root of the last block at or before its dependent slot.

That slot is the one before the epoch's lookahead starts, or slot 0 when it starts at slot 0.

Two blocks of one store with the same dependent root run on from one state, at or after that start.

So the states after them give a slot the same payload timeliness committee, while both keep it.

The two blocks can also be in the stores of two honest nodes, unless those stores collide.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset fork}

/-- The dependent root that a store finds is the root of a held block. -/
private theorem Store.ForwardReachableWith.held_of_dependentRoot
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    {root dependent : Root} {epoch : Epoch}
    (dependentOk : store.getShufflingDependentRoot root epoch = .ok dependent) :
    ∃ base, store.blockStates[dependent]? = some base := by
  obtain ⟨_, -, walked⟩ := bind_ok_iff.mp dependentOk
  obtain ⟨node, walk, rooted⟩ := map_ok_iff.mp walked
  obtain ⟨block, blockFound, -⟩ := Store.getAncestor_le walk
  obtain ⟨base, baseFound, -, -⟩ := reached.reachable.blockStatesFromParents blockFound
  exact ⟨base, rooted ▸ baseFound⟩

/-- An epoch with a dependent root has a first slot of its lookahead. -/
private theorem start_of_dependentRoot {root dependent : Root} {epoch : Epoch}
    (dependentOk : store.getShufflingDependentRoot root epoch = .ok dependent) :
    ∃ start, computeShufflingLookaheadStartSlot preset epoch = .ok start := by
  obtain ⟨_, slotOk, -⟩ := bind_ok_iff.mp dependentOk
  obtain ⟨start, startOk, -⟩ := bind_ok_iff.mp (mapError_ok_iff.mp slotOk)
  exact ⟨start, startOk⟩

/-- The lookahead of an epoch starts `MIN_SEED_LOOKAHEAD` epochs earlier, or at slot 0. -/
private theorem lookaheadStart_toNat {epoch : Epoch} {start : Slot}
    (startOk : computeShufflingLookaheadStartSlot preset epoch = .ok start) :
    start.toNat =
      (epoch.toNat - preset.MIN_SEED_LOOKAHEAD.toNat) * preset.SLOTS_PER_EPOCH.toNat := by
  rw [(computeStartSlotAtEpoch_ok_iff.mp startOk).2, toNat_saturatingSub]

/-- A state at or after the lookahead start is at most `MIN_SEED_LOOKAHEAD` epochs early. -/
private theorem epoch_le_of_late {epoch : Epoch} {start : Slot} {state : BeaconState preset fork}
    (startOk : computeShufflingLookaheadStartSlot preset epoch = .ok start)
    (late : start ≤ state.slot) :
    epoch.toNat ≤ (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat := by
  have lateNat := UInt64.le_iff_toNat_le.mp late
  rw [lookaheadStart_toNat startOk] at lateNat
  have := (Nat.le_div_iff_mul_le preset.slotsPerEpoch_toNat_pos).mpr lateNat
  rw [getCurrentEpoch_toNat]
  omega

/-- A state at most `MIN_SEED_LOOKAHEAD` epochs early is at or after the lookahead start. -/
private theorem late_of_epoch_le {epoch : Epoch} {start : Slot} {state : BeaconState preset fork}
    (startOk : computeShufflingLookaheadStartSlot preset epoch = .ok start)
    (near : epoch.toNat ≤ (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat) :
    start ≤ state.slot := by
  rw [UInt64.le_iff_toNat_le, lookaheadStart_toNat startOk]
  rw [getCurrentEpoch_toNat] at near
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le_iff_le_add.mpr near))
    (Nat.div_mul_le_self _ _)

/-- A lookahead state is at or after the slot that it leads to. -/
private theorem le_slot_of_lookaheadState {base state : BeaconState preset fork} {start : Slot}
    (ok : lookaheadState config checks base start = .ok state) : start ≤ state.slot := by
  rcases lookaheadState_eq_ok_iff.mp ok with ⟨-, slotsOk⟩ | ⟨le, rfl⟩
  · exact UInt64.le_of_eq (processSlots_slot slotsOk).2.symm
  · exact le

/-- Two held blocks with one dependent root run on from one state, by any relation of a run.

The blocks can be in two stores that hold one state at that root. -/
private theorem Store.ForwardReachableWith.common_of_dependentRoot {other : Store preset fork}
    -- A relation between two states.
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation is reflexive.
    (refl : ∀ s, R s s)
    -- The relation is transitive.
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    -- It holds across the processing of slots up to any slot.
    (slots : ∀ {s t : BeaconState preset fork} {slot : Slot},
      processSlots config checks s slot = .ok t → R s t)
    -- It holds across the processing of any block.
    (blocks : ∀ {s t : BeaconState preset fork} {engine : ExecutionEngine preset fork}
      {b : BeaconBlock preset fork}, processBlock config checks engine s b = .ok t → R s t)
    -- The handlers build the store from the anchor, with one check setting and a forward clock.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The handlers build the store `other` that way too.
    (otherReached : Store.ForwardReachableWith config checks anchorState anchorBlock other)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    {one two dependent : Root} {base oneHeld twoHeld oneState twoState : BeaconState preset fork}
    {epoch : Epoch} {start oneSlot twoSlot : Slot}
    -- The chain of the block `one` has the dependent root `dependent` for the epoch.
    (oneRoot : store.getShufflingDependentRoot one epoch = .ok dependent)
    -- In `other`, the chain of the block `two` has the same dependent root.
    (twoRoot : other.getShufflingDependentRoot two epoch = .ok dependent)
    -- The store holds the state `base` at that root.
    (oneBase : store.blockStates[dependent]? = some base)
    -- The store `other` holds the same state there.
    (twoBase : other.blockStates[dependent]? = some base)
    -- The lookahead of the epoch starts at the slot `start`.
    (startOk : computeShufflingLookaheadStartSlot preset epoch = .ok start)
    -- The store holds the state `oneHeld` of the block `one`.
    (oneFound : store.blockStates[one]? = some oneHeld)
    -- The store `other` holds the state `twoHeld` of the block `two`.
    (twoFound : other.blockStates[two]? = some twoHeld)
    -- Empty slots take `oneHeld` to `oneState` at `oneSlot`, unless it is there or later already.
    (oneRun : lookaheadState config checks oneHeld oneSlot = .ok oneState)
    -- Empty slots take `twoHeld` to `twoState` at `twoSlot`, unless it is there or later already.
    (twoRun : lookaheadState config checks twoHeld twoSlot = .ok twoState)
    -- Both states are at or after that slot.
    (oneLate : start ≤ oneState.slot) (twoLate : start ≤ twoState.slot) :
    -- Some state at or after that slot is related to both.
    ∃ common : BeaconState preset fork, start ≤ common.slot ∧ R common oneState ∧
      R common twoState := by
  obtain ⟨common, commonOk, toOne⟩ := reached.relation_of_dependentRoot R refl trans slots blocks
    anchorSlot oneRoot startOk oneBase oneFound oneRun oneLate
  obtain ⟨boundary, boundaryOk, toTwo⟩ := otherReached.relation_of_dependentRoot R refl trans
    slots blocks anchorSlot twoRoot startOk twoBase twoFound twoRun twoLate
  obtain rfl := Except.ok.inj (commonOk.symm.trans boundaryOk)
  exact ⟨common, le_slot_of_lookaheadState commonOk, toOne, toTwo⟩

/-- What a run within one fork from Gloas keeps of the payload timeliness committees. -/
private structure PtcKept (config : Config) (gloas : .glamsterdam ≤ fork)
    (state after : BeaconState preset fork) : Prop where
  later : (getCurrentEpoch state).toNat ≤ (getCurrentEpoch after).toNat
  /-- A step into a new epoch checked these sums as it drew the committees of a further epoch. -/
  fits : (getCurrentEpoch state).toNat < (getCurrentEpoch after).toNat →
    (getCurrentEpoch after).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64 ∧
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64
  kept : ∀ slot committee, (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat →
    getPtc config after gloas slot = .ok committee → getPtc config state gloas slot = .ok committee

private theorem PtcKept.refl (gloas : .glamsterdam ≤ fork) (state : BeaconState preset fork) :
    PtcKept config gloas state state :=
  ⟨Nat.le_refl _, fun lt => absurd lt (Nat.lt_irrefl _), fun _ _ _ read => read⟩

private theorem PtcKept.trans {gloas : .glamsterdam ≤ fork}
    {first second third : BeaconState preset fork} (one : PtcKept config gloas first second)
    (two : PtcKept config gloas second third) : PtcKept config gloas first third where
  later := Nat.le_trans one.later two.later
  fits lt := by
    by_cases moved : (getCurrentEpoch second).toNat < (getCurrentEpoch third).toNat
    · exact two.fits moved
    · have := two.later
      have same : (getCurrentEpoch third).toNat = (getCurrentEpoch second).toNat := by omega
      rw [same] at lt ⊢
      exact one.fits lt
  kept slot committee near read := one.kept slot committee near
    (two.kept slot committee (Nat.le_trans near (Nat.add_le_add_right one.later _)) read)

/-- Moving the window checks the last epoch of the next lookahead, and the length of the window. -/
private theorem fits_of_processPtcWindow {gloas : .glamsterdam ≤ fork}
    {state moved : BeaconState preset fork} (move : processPtcWindow state gloas = .ok moved) :
    (getCurrentEpoch state).toNat + 1 + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64 ∧
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
  unfold processPtcWindow at move
  obtain ⟨_, nextOk, -⟩ := bind_ok_iff.mp move
  obtain ⟨last, lastOk, nextOk⟩ := bind_ok_iff.mp (mapError_ok_iff.mp nextOk)
  obtain ⟨epoch, epochOk, nextOk⟩ := bind_ok_iff.mp nextOk
  obtain ⟨_, listed, -⟩ := bind_ok_iff.mp nextOk
  obtain ⟨-, lastNat⟩ := addChecked_ok_iff.mp lastOk
  obtain ⟨epochFits, epochNat⟩ := addChecked_ok_iff.mp epochOk
  rw [UInt64.toNat_one] at epochFits epochNat
  refine ⟨by omega, Nat.lt_of_le_of_lt ?_ (epochSlots_eq_ok_iff.mp listed).1⟩
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem ptcKept_advanceSlot {gloas : .glamsterdam ≤ fork}
    {state after : BeaconState preset fork} (ok : advanceSlot config checks state = .ok after) :
    PtcKept config gloas state after := by
  have whole := ok
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have epochedOk := run.epochedOk
  rw [cachedEq] at epochedOk
  rcases processEpochIfLastSlot_cases epochedOk with ⟨boundary, epochOk⟩ | ⟨inside, same⟩
  · -- A step into a new epoch moves the window, which checks both sums.
    obtain ⟨m, mSlot, -, move⟩ := processEpoch_ptcWindow_cut gloas epochOk
    obtain ⟨lastFits, windowFits⟩ := fits_of_processPtcWindow move
    have next : (getCurrentEpoch run.result).toNat = (getCurrentEpoch state).toNat + 1 := by
      simp only [getCurrentEpoch_toNat]
      exact nextSlot_epoch_of_boundary run.next_toNat boundary
    have mEpoch : getCurrentEpoch m = getCurrentEpoch state := by
      simp only [getCurrentEpoch, mSlot]
    rw [mEpoch] at lastFits
    exact ⟨by omega, fun _ => ⟨by omega, windowFits⟩, fun slot committee near read =>
      getPtc_ok_of_advanceSlot whole near (by omega) windowFits read⟩
  · -- Inside an epoch the slot step keeps the epoch and the window.
    have epoch : getCurrentEpoch run.result = getCurrentEpoch state := by
      apply UInt64.toNat_inj.mp
      simp only [getCurrentEpoch_toNat]
      exact nextSlot_epoch_of_inside run.next_toNat inside
    refine ⟨by rw [epoch], fun lt => absurd lt (by rw [epoch]; exact Nat.lt_irrefl _),
      fun slot committee _ read => ?_⟩
    rw [AdvanceSlotRun.result, same] at read
    exact getPtc_ok_of_window (other := { run.epoched with slot := run.next })
      (by rw [← epoch]) (by rw [same]) (by rw [same]; exact read)

/-- Two blocks with one dependent root, and one state there, run on from one committee window. -/
private theorem Store.ForwardReachableWith.ptcKept_of_dependentRoot (gloas : .glamsterdam ≤ fork)
    {other : Store preset fork}
    -- The handlers build the store from the anchor, with one check setting and a forward clock.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The handlers build the store `other` that way too.
    (otherReached : Store.ForwardReachableWith config checks anchorState anchorBlock other)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    {one two dependent : Root} {base oneHeld twoHeld oneState twoState : BeaconState preset fork}
    {epoch : Epoch} {oneSlot twoSlot : Slot}
    -- The chain of the block `one` has the dependent root `dependent` for the epoch.
    (oneRoot : store.getShufflingDependentRoot one epoch = .ok dependent)
    -- In `other`, the chain of the block `two` has the same dependent root.
    (twoRoot : other.getShufflingDependentRoot two epoch = .ok dependent)
    -- The store holds the state `base` at that root.
    (oneBase : store.blockStates[dependent]? = some base)
    -- The store `other` holds the same state there.
    (twoBase : other.blockStates[dependent]? = some base)
    -- The store holds the state `oneHeld` of the block `one`.
    (oneFound : store.blockStates[one]? = some oneHeld)
    -- The store `other` holds the state `twoHeld` of the block `two`.
    (twoFound : other.blockStates[two]? = some twoHeld)
    -- Empty slots take `oneHeld` to `oneState` at `oneSlot`, unless it is there or later already.
    (oneRun : lookaheadState config checks oneHeld oneSlot = .ok oneState)
    -- Empty slots take `twoHeld` to `twoState` at `twoSlot`, unless it is there or later already.
    (twoRun : lookaheadState config checks twoHeld twoSlot = .ok twoState)
    -- The epoch is in the lookahead of `oneState`.
    (oneNear : epoch.toNat ≤
      (getCurrentEpoch oneState).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- It is in the lookahead of `twoState` too.
    (twoNear : epoch.toNat ≤
      (getCurrentEpoch twoState).toNat + preset.MIN_SEED_LOOKAHEAD.toNat) :
    -- Some state has the epoch in its lookahead too.
    ∃ common : BeaconState preset fork,
      epoch.toNat ≤ (getCurrentEpoch common).toNat + preset.MIN_SEED_LOOKAHEAD.toNat ∧
      -- The runs from it to both states keep the committees.
      PtcKept config gloas common oneState ∧ PtcKept config gloas common twoState := by
  obtain ⟨start, startOk⟩ := start_of_dependentRoot oneRoot
  obtain ⟨common, commonLate, toOne, toTwo⟩ := reached.common_of_dependentRoot
    (PtcKept config gloas) (PtcKept.refl gloas) (fun one two => one.trans two)
    (fun ok => relation_of_advanceSlots (PtcKept config gloas) (PtcKept.refl gloas)
      (fun one two => one.trans two) (fun ok => ptcKept_advanceSlot ok)
      (processSlots_ok_iff.mp ok).2)
    (fun ok => by
      have epoch := (frame_processBlock ok).epochs.1
      exact ⟨by rw [epoch], fun lt => absurd lt (by rw [epoch]; exact Nat.lt_irrefl _),
        fun _ _ _ read =>
          getPtc_ok_of_window epoch (congrFun (processBlock_ptcWindow ok) gloas) read⟩)
    otherReached anchorSlot oneRoot twoRoot oneBase twoBase startOk oneFound twoFound oneRun twoRun
    (late_of_epoch_le startOk oneNear) (late_of_epoch_le startOk twoNear)
  exact ⟨common, epoch_le_of_late startOk commonLate, toOne, toTwo⟩

/-- The position of a slot in the window reads only the current epoch of the state. -/
private theorem ptcWindowPosition_of_epoch {state other : BeaconState preset fork} {slot : Slot}
    {position : UInt64} (same : getCurrentEpoch other = getCurrentEpoch state)
    (computed : ptcWindowPosition config state slot = .ok position) :
    ptcWindowPosition config other slot = .ok position := by
  simp only [ptcWindowPosition, same] at computed ⊢
  by_cases started : config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset slot
  swap
  · simp [started, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at computed
  by_cases before : computeEpochAtSlot preset slot < getCurrentEpoch state
  · by_cases next : computeEpochAtSlot preset slot + 1 = getCurrentEpoch state
    · simpa [started, before, next] using computed
    · simp [started, before, next, throw, throwThe, MonadExceptOf.throw, bind,
        Except.bind] at computed
  · simp only [started, before, ↓reduceIte] at computed ⊢
    obtain ⟨last, lastOk, computed⟩ := bind_ok_iff.mp computed
    rw [lastOk]
    by_cases near : computeEpochAtSlot preset slot ≤ last
    · simpa [near, bind, Except.bind] using computed
    · simp [near, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at computed

/-- A state that gives a slot a payload timeliness committee has the slot in its window. -/
private theorem near_of_getPtc {gloas : .glamsterdam ≤ fork} {state : BeaconState preset fork}
    {slot : Slot} {committee : PayloadTimelinessCommittee preset}
    (read : getPtc config state gloas slot = .ok committee) :
    (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat := by
  obtain ⟨_, positionOk, -⟩ := getPtc_ok read
  rcases (ptcWindowPosition_sound positionOk).2 with ⟨before, -⟩ | ⟨-, near, -⟩ <;> omega

/-- Two runs from one state in whose lookahead a slot lies give the slot one committee. -/
private theorem PtcKept.getPtc_eq {gloas : .glamsterdam ≤ fork}
    {common oneState twoState : BeaconState preset fork} {slot : Slot}
    {committee : PayloadTimelinessCommittee preset}
    -- The epoch of the slot is in the lookahead of `common`.
    (near : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch common).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The runs from `common` to both states keep the committees.
    (toOne : PtcKept config gloas common oneState) (toTwo : PtcKept config gloas common twoState)
    -- The state `oneState` gives the slot the committee `committee`.
    (oneRead : getPtc config oneState gloas slot = .ok committee)
    -- The epoch of the slot is in the lookahead of `twoState`.
    (covers : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch twoState).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- It is the epoch before that of `twoState`, or a later one.
    (recent : (getCurrentEpoch twoState).toNat ≤ (computeEpochAtSlot preset slot).toNat + 1) :
    -- The state `twoState` gives the slot the same committee.
    getPtc config twoState gloas slot = .ok committee := by
  have shared := toOne.kept _ _ near oneRead
  obtain ⟨position, positionOk, inside, -⟩ := getPtc_ok shared
  -- The state `twoState` gives the slot some committee.
  obtain ⟨other, read⟩ : ∃ other, getPtc config twoState gloas slot = .ok other := by
    rcases Nat.lt_or_eq_of_le toTwo.later with crossed | same
    · -- A step into a new epoch checked the sums that the read needs.
      obtain ⟨lastFits, windowFits⟩ := toTwo.fits crossed
      exact getPtc_exists gloas preset.slotsPerEpoch_toNat_pos lastFits windowFits
        (ptcWindowPosition_sound positionOk).1 recent covers
    · -- In the epoch of the common state, the slot keeps its position in the window.
      have positionHere := ptcWindowPosition_of_epoch (UInt64.toNat_inj.mp same).symm positionOk
      refine ⟨(twoState.ptcWindow gloas).elements[position.toNat], ?_⟩
      simp only [getPtc, positionHere, bind, Except.bind, Vector.getElem?_eq_getElem inside]
      rfl
  exact read.trans ((toTwo.kept _ _ near read).symm.trans shared)

/-- From Gloas, in one store, one dependent root gives a slot the same payload committee.

The dependent root is the one for the epoch of the slot. -/
theorem Store.ForwardReachableWith.getPtc_of_dependentRoot
    -- The handlers build the store from the anchor, with one check setting and a forward clock.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {one two dependent : Root} {oneHeld twoHeld oneState twoState : BeaconState preset fork}
    {oneSlot twoSlot slot : Slot} {committee : PayloadTimelinessCommittee preset}
    -- For the epoch of the slot, the chain of the block `one` has the root `dependent`.
    (oneRoot :
      store.getShufflingDependentRoot one (computeEpochAtSlot preset slot) = .ok dependent)
    -- The chain of the block `two` has the same dependent root for that epoch.
    (twoRoot :
      store.getShufflingDependentRoot two (computeEpochAtSlot preset slot) = .ok dependent)
    -- The store holds the state `oneHeld` of the block `one`.
    (oneFound : store.blockStates[one]? = some oneHeld)
    -- The store holds the state `twoHeld` of the block `two`.
    (twoFound : store.blockStates[two]? = some twoHeld)
    -- Empty slots take `oneHeld` to `oneState` at `oneSlot`, unless it is there or later already.
    (oneRun : lookaheadState config checks oneHeld oneSlot = .ok oneState)
    -- Empty slots take `twoHeld` to `twoState` at `twoSlot`, unless it is there or later already.
    (twoRun : lookaheadState config checks twoHeld twoSlot = .ok twoState)
    -- The state `oneState` gives the slot the committee `committee`.
    (oneRead : getPtc config oneState gloas slot = .ok committee)
    -- The epoch of the slot is in the lookahead of `twoState`.
    (covers : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch twoState).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- It is the epoch before that of `twoState`, or a later one.
    (recent : (getCurrentEpoch twoState).toNat ≤ (computeEpochAtSlot preset slot).toNat + 1) :
    -- The state `twoState` gives the slot the same committee.
    getPtc config twoState gloas slot = .ok committee := by
  obtain ⟨base, baseFound⟩ := reached.held_of_dependentRoot oneRoot
  obtain ⟨common, near, toOne, toTwo⟩ := reached.ptcKept_of_dependentRoot gloas reached anchorSlot
    oneRoot twoRoot baseFound baseFound oneFound twoFound oneRun twoRun (near_of_getPtc oneRead)
    covers
  exact toOne.getPtc_eq near toTwo oneRead covers recent

end EthLib.Consensus

namespace EthLib.Consensus.Models.Network

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}

/-- From Gloas, one dependent root gives a slot the same payload committee at two honest nodes.

Otherwise the two stores hold different blocks at one root. -/
theorem Execution.getPtc_of_dependentRoot
    {ν κ : Type*} [DecidableEq ν] {sources : BlockSources preset fork}
    {signed : Message preset fork → Set (ν × κ)}
    {sends : ν → ℕ → Set (Message preset fork) → Store preset fork → Message preset fork → Prop}
    {J : Set ν} (e : Execution (forkChoice config checks sources signed sends) J)
    {anchor : Store preset fork}
    -- The anchor state and block give the anchor store.
    (initial : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- All honest stores start from it.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The honest validators `u` after `n` events and `w` after `k` events.
    {u w : ν} (first : u ∈ J) (second : w ∈ J) {n k : ℕ}
    {one two dependent : Root} {oneHeld twoHeld oneState twoState : BeaconState preset fork}
    {oneSlot twoSlot slot : Slot} {committee : PayloadTimelinessCommittee preset}
    -- For the epoch of the slot, the store of `u` gives the block `one` the root `dependent`.
    (oneRoot : ((e.world n).state u).getShufflingDependentRoot one
      (computeEpochAtSlot preset slot) = .ok dependent)
    -- The store of `w` gives the block `two` the same dependent root for that epoch.
    (twoRoot : ((e.world k).state w).getShufflingDependentRoot two
      (computeEpochAtSlot preset slot) = .ok dependent)
    -- The store of `u` holds the state `oneHeld` of the block `one`.
    (oneFound : ((e.world n).state u).blockStates[one]? = some oneHeld)
    -- The store of `w` holds the state `twoHeld` of the block `two`.
    (twoFound : ((e.world k).state w).blockStates[two]? = some twoHeld)
    -- Empty slots take `oneHeld` to `oneState` at `oneSlot`, unless it is there or later already.
    (oneRun : lookaheadState config checks oneHeld oneSlot = .ok oneState)
    -- Empty slots take `twoHeld` to `twoState` at `twoSlot`, unless it is there or later already.
    (twoRun : lookaheadState config checks twoHeld twoSlot = .ok twoState)
    -- The state `oneState` gives the slot the committee `committee`.
    (oneRead : getPtc config oneState gloas slot = .ok committee)
    -- The epoch of the slot is in the lookahead of `twoState`.
    (covers : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch twoState).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- It is the epoch before that of `twoState`, or a later one.
    (recent : (getCurrentEpoch twoState).toNat ≤ (computeEpochAtSlot preset slot).toNat + 1) :
    -- The state `twoState` gives the slot the same committee.
    getPtc config twoState gloas slot = .ok committee ∨
      -- Or a search over one root names a collision between the two stores.
      ∃ root collision, Store.findBlockCollision ((e.world n).state u) ((e.world k).state w)
        [root] = some collision := by
  have started : ∀ v ∈ J, Store.ForwardReachableWith config checks anchorState anchorBlock
      (e.start v) := fun v honest => by
    rw [start v honest]
    exact Store.ForwardReachableWith.anchor initial
  have oneReached := e.forwardReachableWith started n u first
  have twoReached := e.forwardReachableWith started k w second
  by_cases agree : ∀ (root : Root) left right, ((e.world n).state u).blocks[root]? = some left →
      ((e.world k).state w).blocks[root]? = some right → left = right
  · -- The stores agree on their shared blocks, so they hold one state at the dependent root.
    left
    obtain ⟨base, oneBase⟩ := oneReached.held_of_dependentRoot oneRoot
    obtain ⟨other, twoBase⟩ := twoReached.held_of_dependentRoot twoRoot
    obtain rfl := e.blockStates_eq initial (start u first) (start w second) agree oneBase twoBase
    obtain ⟨common, near, toOne, toTwo⟩ := oneReached.ptcKept_of_dependentRoot gloas twoReached
      anchorSlot oneRoot twoRoot oneBase twoBase oneFound twoFound oneRun twoRun
      (near_of_getPtc oneRead) covers
    exact toOne.getPtc_eq near toTwo oneRead covers recent
  · -- Otherwise a search over a shared root finds two different blocks.
    right
    push Not at agree
    obtain ⟨root, left, right, heldLeft, heldRight, different⟩ := agree
    exact ⟨root, (root, left, right),
      by simp [Store.findBlockCollision, heldLeft, heldRight, different]⟩

end EthLib.Consensus.Models.Network
