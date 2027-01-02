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
# Proofs: one shuffling dependent root fixes the committees of an epoch

The dependent root of an epoch is the root of its last block before its lookahead, or at slot 0.

Two blocks of one store with that root run on from one state, at or after that start.

The beacon committees agree when the states retain the seed mix and activity is fixed that far.

From Gloas, the states after them give a slot of the epoch the same payload timeliness committee.

The two blocks can also be in the stores of two honest nodes, unless those stores collide on a hash.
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

/-- In one store, a shared dependent root fixes the beacon committees and their count. -/
theorem Store.ForwardReachableWith.committees_of_dependentRoot
    -- One setting of the checks and a forward clock lead from the anchor to the store.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The anchor block is no later than its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Validator activity is fixed at least as far ahead as the seed.
    (lookahead : preset.MIN_SEED_LOOKAHEAD ≤ preset.MAX_SEED_LOOKAHEAD)
    {one two dependent : Root} {epoch : Epoch} {oneSlot twoSlot : Slot}
    {oneHeld twoHeld oneState twoState : BeaconState preset fork}
    -- The first branch gives the dependent root for this epoch.
    (oneRoot : store.getShufflingDependentRoot one epoch = .ok dependent)
    -- The second gives the same root.
    (twoRoot : store.getShufflingDependentRoot two epoch = .ok dependent)
    -- The store holds the first block state.
    (oneFound : store.blockStates[one]? = some oneHeld)
    -- It holds the second block state too.
    (twoFound : store.blockStates[two]? = some twoHeld)
    -- The first state may advance through empty slots.
    (oneRun : lookaheadState config checks oneHeld oneSlot = .ok oneState)
    -- So may the second state.
    (twoRun : lookaheadState config checks twoHeld twoSlot = .ok twoState)
    -- The first resulting state has reached the start of the lookahead.
    (oneNear : epoch.toNat ≤ (getCurrentEpoch oneState).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- So has the second.
    (twoNear : epoch.toNat ≤ (getCurrentEpoch twoState).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The first state retains the mix for the attester seed.
    (oneMix : (getCurrentEpoch oneState).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- So does the second.
    (twoMix : (getCurrentEpoch twoState).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    -- Every slot and committee index of the epoch gives the same committee.
    CommitteesKept epoch oneState twoState ∧
      -- The two states also agree on the count per slot.
      getCommitteeCountPerSlot twoState epoch = getCommitteeCountPerSlot oneState epoch := by
  obtain ⟨base, held⟩ := reached.held_of_dependentRoot oneRoot
  obtain ⟨start, startOk⟩ := start_of_dependentRoot oneRoot
  -- Advance the dependent block to the lookahead start, even across skipped slots.
  obtain ⟨common, late, toOne, toTwo⟩ := reached.common_of_dependentRoot RunKept RunKept.refl
    (fun a b => a.trans b) (fun ok => runKept_processSlots ok) (fun ok => runKept_processBlock ok)
    reached anchorSlot oneRoot twoRoot held held startOk oneFound twoFound oneRun twoRun
    (late_of_epoch_le startOk oneNear) (late_of_epoch_le startOk twoNear)
  have near := epoch_le_of_late startOk late
  refine toOne.committees_agree toTwo near ?_ oneMix twoMix
  rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
  have := UInt64.le_iff_toNat_le.mp lookahead
  have := epoch.toNat_lt
  omega

/-- In a reachable store, a walk from a held block to the anchor state's slot or later succeeds.

This needs no condition on the parent root of the anchor block. -/
private theorem Store.Reachable.getAncestor_ok_of_anchorState_le
    -- The handlers built the store from the anchor.
    (reached : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block is at or before the slot of its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    {node : ForkChoiceNode} {block : BeaconBlock preset fork} {slot : Slot}
    -- The store holds the node's block, and `slot` is at or after the anchor state.
    (held : store.blocks[node.root]? = some block) (above : anchorState.slot ≤ slot) :
    -- The walk from the node to `slot` succeeds.
    ∃ ancestor, store.getAncestor node slot = .ok ancestor := by
  generalize size : block.slot.toNat = n
  induction n using Nat.strongRecOn generalizing block node with
  | ind n ih =>
    by_cases le : block.slot ≤ slot
    · exact ⟨node, Store.getAncestor_of_le held le⟩
    -- A block above the anchor state is not the anchor block, so its parent is held below it.
    obtain ⟨parent, found, lower⟩ := reached.parent_of_ne_anchor anchorSlot held fun same =>
      UInt64.not_lt.mpr anchorSlot (same ▸ UInt64.lt_of_le_of_lt above (UInt64.not_le.mp le))
    rw [Store.getAncestor_step held le found lower]
    exact ih _ (size ▸ UInt64.lt_iff_toNat_lt.mp lower) found rfl

/-- The walk to the slot before `start` ends at the checkpoint's parent if it fills `start`.

The checkpoint is the last held block at or before `start` on the node's branch.

Otherwise the walk ends at the checkpoint. -/
private theorem Store.Reachable.getAncestor_pred_root
    -- The handlers built the store from the anchor.
    (reached : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block is at or before the slot of its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    {node checkpoint : ForkChoiceNode} {start slot : Slot} {block : BeaconBlock preset fork}
    -- The walk from the node to `start` ends at the checkpoint.
    (walk : store.getAncestor node start = .ok checkpoint)
    -- The store holds the checkpoint block, at or before `start`.
    (held : store.blocks[checkpoint.root]? = some block) (le : block.slot ≤ start)
    -- The slot `slot` is just before `start`, and at or after the anchor state.
    (above : anchorState.slot ≤ slot) (adjacent : start.toNat = slot.toNat + 1) :
    -- The walk to `slot` ends at the checkpoint's parent or at the checkpoint itself.
    (·.root) <$> store.getAncestor node slot =
      .ok (if block.slot = start then block.parentRoot else checkpoint.root) := by
  have lt : slot < start := UInt64.lt_iff_toNat_lt.mpr (by omega)
  rw [Store.getAncestor_trans (UInt64.le_of_lt lt) walk]
  split
  · rename_i same
    have high : slot < block.slot := by rwa [same]
    obtain ⟨parent, found, lower⟩ := reached.parent_of_ne_anchor anchorSlot held fun eq =>
      UInt64.not_lt.mpr anchorSlot (eq ▸ UInt64.lt_of_le_of_lt above high)
    have below : parent.slot ≤ slot := by
      rw [UInt64.le_iff_toNat_le]
      rw [same, UInt64.lt_iff_toNat_lt] at lower
      omega
    rw [Store.getAncestor_step held (UInt64.not_le.mpr high) found lower,
      Store.getAncestor_of_le found below]
    rfl
  · rename_i earlier
    have below : block.slot ≤ slot := by
      rw [UInt64.le_iff_toNat_le]
      rw [UInt64.le_iff_toNat_le] at le
      rw [← UInt64.toNat_inj] at earlier
      omega
    rw [Store.getAncestor_of_le held below]
    rfl

/-- All blocks with one checkpoint at an epoch have the same dependent root for that epoch.

The root is the previous epoch's checkpoint on that branch.

When that checkpoint fills the first slot of the previous epoch, the root is its parent.

It stays so in any later store that keeps the blocks of this one. -/
theorem Store.Reachable.getShufflingDependentRoot_of_getCheckpointBlock
    {epoch : Epoch} {voted target : Root}
    -- The handlers built the store from the anchor.
    (reached : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block is at or before the slot of its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor state is in an epoch before the one that precedes `epoch`.
    (history : anchorState.slot.toNat < (epoch.toNat - 1) * preset.SLOTS_PER_EPOCH.toNat)
    -- The preset gives the store one epoch of lookahead.
    (lag : preset.MIN_SEED_LOOKAHEAD = 1)
    -- The branch of `voted` has the checkpoint `target` at `epoch`, as a valid vote's target has.
    (vote : store.getCheckpointBlock voted epoch = .ok target) :
    -- The first slot of the previous epoch.
    ∃ start previous block, computeStartSlotAtEpoch preset (epoch - 1) = .ok start ∧
      -- The checkpoint of the previous epoch on the branch of `target`, and its block.
      store.getCheckpointBlock target (epoch - 1) = .ok previous ∧
      store.blocks[previous]? = some block ∧
      -- In any store that keeps every block of this one.
      ∀ later : Store preset fork,
        (∀ {root : Root} {block : BeaconBlock preset fork},
          store.blocks[root]? = some block → later.blocks[root]? = some block) →
        -- Each block with the checkpoint `target` at `epoch` has this dependent root.
        ∀ root, later.getCheckpointBlock root epoch = .ok target →
          later.getShufflingDependentRoot root epoch =
            .ok (if block.slot = start then block.parentRoot else previous) := by
  have late : 1 < epoch.toNat :=
    Nat.lt_of_sub_pos (Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) history))
  have back : (epoch - 1).toNat = epoch.toNat - 1 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt late))
  have lagged : Uint64.saturatingSub epoch preset.MIN_SEED_LOOKAHEAD = epoch - 1 := by
    rw [← UInt64.toNat_inj, lag, Uint64.toNat_saturatingSub, back, UInt64.toNat_one]
  -- The vote reads the first slot of `epoch`, so that of the previous epoch fits too.
  obtain ⟨_, tip, boundaryOk, walked, same⟩ := Store.getCheckpointBlock_walk_root vote
  have fits := (computeStartSlotAtEpoch_ok_iff.mp boundaryOk).1
  have smaller := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat (Nat.sub_le epoch.toNat 1)
  obtain ⟨start, startNat⟩ := Uint64.exists_toNat_eq (Nat.lt_of_le_of_lt smaller fits)
  have startOk : computeStartSlotAtEpoch preset (epoch - 1) = .ok start :=
    computeStartSlotAtEpoch_ok_iff.mpr ⟨by rw [back]; omega, by rw [back, startNat]⟩
  -- The dependent slot is the slot before `start`, at or after the anchor state.
  have computed : computeShufflingDependentSlot preset epoch =
      .ok (Uint64.saturatingSub start 1) := by
    simp only [computeShufflingDependentSlot, computeShufflingLookaheadStartSlot, lagged, startOk,
      bind, Except.bind, pure, Except.pure]
  have slotNat := Uint64.toNat_saturatingSub start 1
  rw [UInt64.toNat_one] at slotNat
  have adjacent : start.toNat = (Uint64.saturatingSub start 1).toNat + 1 := by omega
  have above : anchorState.slot ≤ Uint64.saturatingSub start 1 :=
    UInt64.le_iff_toNat_le.mpr (by omega)
  -- The walk from `target` to `start` gives the previous checkpoint.
  obtain ⟨_, found, -⟩ := Store.getAncestor_le walked
  rw [same] at found
  obtain ⟨checkpoint, walk⟩ := reached.getAncestor_ok_of_anchorState_le anchorSlot
    (node := { root := target }) (slot := start) found (UInt64.le_iff_toNat_le.mpr (by omega))
  obtain ⟨block, held, le⟩ := Store.getAncestor_le walk
  have previous : store.getCheckpointBlock target (epoch - 1) = .ok checkpoint.root :=
    bind_ok_iff.mpr ⟨start, mapError_ok_iff.mpr startOk, bind_ok_iff.mpr ⟨_, walk, rfl⟩⟩
  refine ⟨start, checkpoint.root, block, startOk, previous, held, ?_⟩
  obtain ⟨ancestor, reachedSlot, expected⟩ :=
    map_ok_iff.mp (reached.getAncestor_pred_root anchorSlot walk held le above adjacent)
  intro later kept root other
  have replay := Store.getAncestor_of_blocks (after := later) kept reachedSlot
  -- The block's walk passes through `target`, at or after the dependent slot.
  obtain ⟨boundary, high, ok, toTarget, sameTarget⟩ := Store.getCheckpointBlock_walk_root other
  have lower : Uint64.saturatingSub start 1 ≤ boundary := by
    rw [UInt64.le_iff_toNat_le, (computeStartSlotAtEpoch_ok_iff.mp ok).2]
    omega
  have value : later.getShufflingDependentRoot root epoch =
      (·.root) <$> later.getAncestor { root } (Uint64.saturatingSub start 1) := by
    simp only [Store.getShufflingDependentRoot, computed, Except.mapError, bind, Except.bind]
    rfl
  rw [value, Store.getAncestor_trans lower toTarget, Store.getAncestor_root high .pending,
    sameTarget, replay]
  change Except.ok (ε := ForkChoiceError) ancestor.root = _
  rw [expected]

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
      have positionHere := ptcWindowPosition_ok_of_epoch (UInt64.toNat_inj.mp same) positionOk
      refine ⟨(twoState.ptcWindow gloas).elements[position.toNat], ?_⟩
      simp only [getPtc, positionHere, bind, Except.bind, Vector.getElem?_eq_getElem inside]
      rfl
  exact read.trans ((toTwo.kept _ _ near read).symm.trans shared)

/-- From Gloas, in one store, one dependent root gives a slot the same payload committee.

The dependent root is the one for the epoch of the slot.

The slot must be in the lookahead of the second state, and not before its previous epoch. -/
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

Otherwise the two stores hold different blocks at one root, which is a hash collision. -/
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
