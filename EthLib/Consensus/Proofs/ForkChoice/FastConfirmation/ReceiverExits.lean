module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalStatements
public import EthLib.Consensus.Proofs.Transition.Committees
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.SourceWindowMargin
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalTransport

/-!
# The exits that a near receiver's window can see

A fast confirmation reads its stake from a checkpoint state, the source.

A receiver near the call reads the committees of an epoch at most three epochs after the source.

The stake that leaves the active set by then must fit the near exit reserve of the source.

Each member of a shorter window of a receiver above the parent is held by the source.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork}

/-- Active stake of the source state already scheduled to exit within `epochs` epochs.

It counts the active validators whose exit epoch is at most `epochs` after the current one.

Every exit placed at the source or later lands at least `MAX_SEED_LOOKAHEAD + 1` epochs after it.

So when `MAX_SEED_LOOKAHEAD` is at least that number, no other validator leaves by then. -/
def exitReserveWithin (source : BeaconState preset fork) (epochs : ℕ) : ℕ :=
  stake (fun v => balanceAt source v.toNat)
    {v ∈ activeVoters source | (source.validators.data[v.toNat]?).any fun validator =>
      validator.exitEpoch.toNat ≤ (getCurrentEpoch source).toNat + epochs}

/-- Active stake of the source state already scheduled to exit within three epochs. -/
abbrev exitReserveNear (source : BeaconState preset fork) : ℕ :=
  exitReserveWithin source 3

/-- Stake active at the source and inactive at a near epoch of a later state fits the reserve. -/
private theorem exitStake_le_exitReserveNear {post : Fork}
    {source : BeaconState preset fork} {later : BeaconState preset post}
    -- The source state's registry is within the limit.
    (within : source.RegistryWithinLimit)
    -- The seed lookahead is at least three, so each exit within three epochs is set at the source.
    (fixedWindow : preset.SeedLookaheadAtLeastThree)
    -- The later state keeps the source's activity up to its fixed epoch, as every run does.
    (kept : ActiveKept (activityFixedEpoch source) source later)
    {epoch : Epoch}
    -- The epoch is at or after the source's epoch.
    (low : getCurrentEpoch source ≤ epoch)
    -- The epoch is at most three epochs after the source's epoch.
    (high : epoch.toNat ≤ (getCurrentEpoch source).toNat + 3) :
    -- The source's active stake inactive in the later state at the epoch is at most the reserve.
    stake (fun v => balanceAt source v.toNat)
        {v ∈ activeVoters source | isActiveAt later epoch v.toNat = false} ≤
      exitReserveNear source := by
  apply stake_mono
  intro v member
  rw [Finset.mem_filter] at member ⊢
  obtain ⟨active, absent⟩ := member
  refine ⟨active, ?_⟩
  -- Every exit is placed at `current + 1 + MAX_SEED_LOOKAHEAD` or later.
  --
  -- Here `current` is the epoch where the exit starts.
  --
  -- So each state fixes activity up to `current + MAX_SEED_LOOKAHEAD`.
  --
  -- The epoch is within the source's fixed epoch, so the later state reads the source's activity.
  have fixed : epoch ≤ activityFixedEpoch source := by
    rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
    have := epoch.toNat_lt
    have : 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := fixedWindow
    omega
  -- Take a validator active at the source and inactive at that epoch.
  --
  -- It was inactive at that epoch in the source too.
  rw [kept epoch fixed] at absent
  unfold activeVoters at active
  rw [List.mem_toFinset, mem_getActiveValidatorIndices within] at active
  obtain ⟨validator, found, current⟩ := active
  simp only [isActiveAt, found, Option.map_some, Option.getD_some] at absent
  simp only [found, Option.any_some, decide_eq_true_eq]
  -- So its exit epoch in the source is at most that epoch, which the near exit reserve counts.
  --
  -- Active at the source's epoch and not at the later one: activation is early, so exit is due.
  simp only [isActiveValidator, Bool.and_eq_true, Bool.and_eq_false_iff, decide_eq_true_eq,
    decide_eq_false_iff_not, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at current absent
  rw [UInt64.le_iff_toNat_le] at low
  omega

/-- A head state that keeps the source's fixed activity omits at most the near reserve per epoch. -/
private theorem windowExitBoundWith_of_activeKept {config : Config}
    (valid : config.CommitteeCountsValid preset)
    -- A store, a source state, a head and the slots `first` and `last` of a window.
    (store : Store preset)
    (source : BeaconState preset fork) (head : Root) (first last : Slot)
    {headState : BeaconState preset fork}
    -- The registry of the source holds at most the number of validators the preset allows.
    (within : source.RegistryWithinLimit)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The seed lookahead is at least three epochs.
    (fixedWindow : preset.SeedLookaheadAtLeastThree)
    -- The store holds the state `headState` of `head`.
    (headOk : store.blockState fork head = .ok headState)
    -- The head state agrees with the source on activity up to the source's fixed epoch.
    (kept : ActiveKept (activityFixedEpoch source) source headState)
    -- Each full epoch of the window lies from the source's epoch to three epochs after it.
    (near : ∀ (epoch : Epoch) (epochStart next epochEnd : Slot),
      computeStartSlotAtEpoch preset epoch = .ok epochStart →
      addChecked epochStart preset.SLOTS_PER_EPOCH = .ok next →
      subChecked next 1 = .ok epochEnd → first ≤ epochStart → epochEnd ≤ last →
      getCurrentEpoch source ≤ epoch ∧ epoch.toNat ≤ (getCurrentEpoch source).toNat + 3) :
    -- Each full epoch of the window omits at most the near exit reserve of active source stake.
    WindowExitBoundWith config store source head first last (exitReserveNear source) := by
  -- Each omitted source validator is inactive there, and the near reserve bounds their stake.
  intro epoch epochStart next epochEnd members startOk nextOk endOk firstLe lastLe membersOk
  obtain ⟨low, high⟩ := near epoch epochStart next epochEnd startOk nextOk endOk firstLe lastLe
  refine Nat.le_trans (stake_mono ?_)
    (exitStake_le_exitReserveNear within fixedWindow kept low high)
  intro v member
  simp only [Finset.mem_filter] at member ⊢
  refine ⟨member.1, ?_⟩
  -- The committees of a full epoch hold every validator active in it at the head state.
  cases active : isActiveAt headState epoch v.toNat
  · rfl
  · -- The window's slots cover the whole epoch, so its committees hold the active validator.
    have startNat := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
    have nextNat := (addChecked_ok_iff.mp nextOk).2
    have endNat := (subChecked_ok_iff.mp endOk)
    simp only [UInt64.toNat_one] at endNat
    exact absurd (Store.mem_getCommitteesBetweenSlots_of_active valid (store := store) positive
      membersOk (Store.blockState_ok_iff.mp headOk) (by omega) (by rw [Nat.succ_mul]; omega)
      (mem_getActiveValidatorIndices_of_isActiveAt active)) member.2

/-- The balance source of a call is a checkpoint on the parent's chain, recent for the parent.

The checkpoint block is the parent's ancestor at the start of the checkpoint's epoch.

The checkpoint's epoch is at most two epochs before the parent's, and not after it.

It is a fact about the call, which the near exit bound of its receivers reads. -/
def SourceOnParentChain (store : Store preset) (fork : Fork) (checkpoint : Checkpoint)
    (parentRoot : Root) (parent : ForkedBeaconBlock preset) : Prop :=
  checkpoint.epoch.toNat ≤ (computeEpochAtSlot preset parent.slot).toNat ∧
    (computeEpochAtSlot preset parent.slot).toNat ≤ checkpoint.epoch.toNat + 2 ∧
    store.getCheckpointBlock fork parentRoot checkpoint.epoch = .ok checkpoint.root

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- A receiver's head above the parent has a state that the call's source runs on to. -/
private theorem Execution.headRun_of_sourceOnParentChain
    -- An anchor store.
    {anchor : Store preset}
    -- The anchor store is the store of the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The honest stores start from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The caller `u` is honest.
    {u w : ValidatorIndex} (caller : u ∈ J)
    -- The receiver `w` is honest.
    (receiver : w ∈ J) {n k : ℕ}
    -- The caller's and the receiver's stores agree on the blocks that both hold.
    (same : ∀ (r : Root) left right, ((e.world n).state u).blocks[r]? = some left →
      ((e.world k).state w).blocks[r]? = some right → left = right)
    {checkpoint : Checkpoint} {source : BeaconState preset fork} {parentRoot : Root}
    {parent : ForkedBeaconBlock preset}
    -- The caller's state of the checkpoint is the source.
    (sourceOk : ((e.world n).state u).checkpointState checkpoint = .ok ⟨fork, source⟩)
    -- The caller holds the block `parent` at `parentRoot`.
    (parentOk : ((e.world n).state u).block parentRoot = .ok parent)
    -- The checkpoint is on the parent's chain, in the parent's epoch or up to two epochs before.
    (onChain : SourceOnParentChain ((e.world n).state u) fork checkpoint parentRoot parent)
    {head : ForkChoiceNode}
    -- In the receiver's store, `head` descends from the parent.
    (descends : ((e.world k).state w).isAncestor fork head { root := parentRoot } = .ok true) :
    -- The receiver holds a state `headState` of the head's block.
    ∃ headState, ((e.world k).state w).blockStates[head.root]? = some ⟨fork, headState⟩ ∧
      -- The source is at the checkpoint's epoch.
      RunKept source headState ∧ getCurrentEpoch source = checkpoint.epoch := by
  have reached (a : ValidatorIndex) (honest : a ∈ J) (i : ℕ) :=
    e.reachable (fun a ha => (start a ha) ▸ Store.ReachableAt.anchor anchored) i a honest
  have forward := e.forwardReachableWith
    (fun a ha => (start a ha) ▸ Store.ForwardReachableWith.anchor anchored) k w receiver
  obtain ⟨parentLow, -, callerRead⟩ := onChain
  have callerParent := Store.block_ok_iff.mp parentOk
  -- The caller's checkpoint block, at or before the first slot of the checkpoint's epoch.
  obtain ⟨boundary, checkpointBlock, boundaryOk, checkpointFound, checkpointLe, -⟩ :=
    Store.isAncestor_of_getCheckpointBlock callerRead
  have boundaryLe : boundary ≤ parent.slot :=
    computeStartSlotAtEpoch_le_of_epoch_le boundaryOk parentLow
  -- The receiver holds the parent as the caller does.
  have receiverParent : ((e.world k).state w).blocks[parentRoot]? = some parent := by
    have read := descends
    simp only [Store.isAncestor, bind_ok_iff] at read
    obtain ⟨held, heldOk, -⟩ := read
    have heldFound := Store.block_ok_iff.mp heldOk
    rw [same _ parent held callerParent heldFound]
    exact heldFound
  obtain ⟨headBlock, headFound, parentLeHead⟩ := Store.slot_le_of_isAncestor receiverParent descends
  -- The receiver's head reads the same checkpoint block.
  have aboveAnchor : anchorBlock.slot ≤ boundary :=
    UInt64.le_trans ((reached u caller n).anchorSlot_le (UInt64.le_of_eq anchorSlot)
      checkpointFound) checkpointLe
  have receiverRead := Store.getCheckpointBlock_of_same_blocks (reached w receiver k) same
    boundaryOk aboveAnchor ⟨parent, receiverParent⟩ callerRead
  have headRead := Store.getCheckpointBlock_of_isAncestor receiverParent descends
    boundaryOk boundaryLe receiverRead
  -- The block states of the checkpoint block and of the head.
  obtain ⟨-, receiverCheckpoint, -, receiverCheckpointFound, -, -⟩ :=
    Store.isAncestor_of_getCheckpointBlock headRead
  obtain ⟨value, atFork⟩ := (reached w receiver k).block_of_fork receiverCheckpointFound
  obtain ⟨base, baseFound, -, -⟩ :=
    (reached w receiver k).blockStatesFromParents (atFork ▸ receiverCheckpointFound)
  obtain ⟨headValue, headAtFork⟩ := (reached w receiver k).block_of_fork headFound
  obtain ⟨headState, headStateFound, -, -⟩ :=
    (reached w receiver k).blockStatesFromParents (headAtFork ▸ headFound)
  -- In the receiver's store, the checkpoint block's state runs on to the head's state.
  obtain ⟨boundaryState, boundaryStateOk, run⟩ := forward.relation_of_checkpointPrefix RunKept
    RunKept.refl (fun one two => one.trans two) (fun ok => runKept_stateTransition ok)
    (fun slots bound ok => runKept_of_processSlots_of_stateTransition slots bound ok)
    (UInt64.le_of_eq anchorSlot) headRead headFound boundaryOk
    (UInt64.le_trans boundaryLe parentLeHead) baseFound headStateFound
  -- In the caller's store, the source is the same state processed with the same checks.
  obtain ⟨callerBase, slot, callerBaseFound, slotOk, sourceComputed⟩ :=
    e.checkpointStates_fixedChecks anchored start caller (Store.checkpointState_ok_iff.mp sourceOk)
  rw [boundaryOk, Except.ok.injEq] at slotOk
  subst slot
  have sameBase : callerBase = base :=
    e.blockStates_eq anchored (start u caller) (start w receiver) same
      callerBaseFound baseFound
  subst sameBase
  have sameSource : boundaryState = source :=
    Except.ok.inj (boundaryStateOk.symm.trans sourceComputed)
  subst sameSource
  -- The source is at the first slot of the checkpoint's epoch.
  have baseSlot := (reached u caller n).blockState_slot_eq anchorSlot checkpointFound
    callerBaseFound
  have sourceSlot := lookaheadState_slot (baseSlot ▸ checkpointLe) sourceComputed
  refine ⟨headState, headStateFound, run, ?_⟩
  rw [getCurrentEpoch, sourceSlot]
  exact computeEpochAtSlot_computeStartSlotAtEpoch (UInt64.lt_iff_toNat_lt.mpr positive)
    boundaryOk

/-- The near exit bound of a call, from the call's source on the parent's chain. -/
theorem Execution.receiverWindowExitsNear_of_sourceOnParentChain
    (valid : config.CommitteeCountsValid preset) {anchor : Store preset}
    -- The store `anchor` is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The bound needs a seed lookahead of at least three epochs.
    (fixedWindow : preset.SeedLookaheadAtLeastThree)
    {time : ℕ} {u : ValidatorIndex}
    -- The caller `u` is honest.
    (caller : u ∈ J) {n : ℕ}
    -- The call's event `n` is at or before `time`.
    (callerTime : (e.world n).time ≤ time) {checkpoint : Checkpoint}
    {source : BeaconState preset fork} {block parent : ForkedBeaconBlock preset} {first : Slot}
    -- At the call, the caller's store reads `source` as the state of `checkpoint`.
    (sourceOk : ((e.world n).state u).checkpointState checkpoint = .ok ⟨fork, source⟩)
    -- The source state's registry is within the limit, which from Gloas its type does not give.
    (within : source.RegistryWithinLimit)
    -- At the call, the caller's store holds `parent` at the parent root of `block`.
    (parentOk : ((e.world n).state u).block block.parentRoot = .ok parent)
    -- The slot after the parent is `first`, without overflow.
    (firstOk : addChecked parent.slot 1 = .ok first)
    -- The checkpoint is on the parent's chain, in the parent's epoch or up to two epochs before.
    (onChain : SourceOnParentChain ((e.world n).state u) fork checkpoint block.parentRoot parent)
    -- Each up-to-date honest head descends from the parent, from the call's time through `time`.
    (parentCovers : HonestHeadsCover (e := e) block.parentRoot (e.world n).time (time + 1)) :
    -- From the call to `time`, each full window epoch of a near receiver omits at most the reserve.
    ReceiverWindowExitsNearWith (e := e) (computeEpochAtSlot preset parent.slot) source first
        (e.world n).time time (exitReserveNear source) ∨
      -- Or two honest stores collide on a block by `time`.
      HonestCollision (e := e) time := by
  -- The honest stores by the horizon agree on their blocks, or two of them collide.
  rcases e.blocksAgree_or_collision time with agree | collision
  swap
  · exact .inr collision
  left
  intro w receiver k head current finish receiverEpoch lowK highK upToDate headOk currentOk
    finishOk epochOk nearParent
  have same : ∀ (r : Root) left right, ((e.world n).state u).blocks[r]? = some left →
      ((e.world k).state w).blocks[r]? = some right → left = right :=
    agree u caller w receiver n k callerTime highK
  have parentLow := onChain.1
  have parentHigh := onChain.2.1
  have parentEpochNat : (computeEpochAtSlot preset parent.slot).toNat =
      parent.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    simp only [computeEpochAtSlot, UInt64.toNat_div]
  -- The receiver's head descends from the parent.
  have descends : ((e.world k).state w).isAncestor fork head
      ⟨block.parentRoot, .pending⟩ = .ok true :=
    parentCovers _ lowK (by omega) w receiver k head rfl upToDate headOk
  obtain ⟨headState, headStateFound, run, sourceEpoch⟩ :=
    e.headRun_of_sourceOnParentChain anchored start anchorSlot positive caller receiver same
      sourceOk parentOk onChain descends
  refine windowExitBoundWith_of_activeKept valid _ source head.root first finish within
    positive fixedWindow (Store.blockState_ok_iff.mpr headStateFound) run.active ?_
  -- A full epoch of the window is after the parent's epoch and before the receiver's.
  intro epoch epochStart next epochEnd startOk nextOk endOk firstLe lastLe
  have startNat := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
  have nextNat := (addChecked_ok_iff.mp nextOk).2
  have endNat := subChecked_ok_iff.mp endOk
  have firstNat := (addChecked_ok_iff.mp firstOk).2
  have finishNat := subChecked_ok_iff.mp finishOk
  simp only [UInt64.toNat_one] at endNat firstNat finishNat
  have firstLe' := UInt64.le_iff_toNat_le.mp firstLe
  have lastLe' := UInt64.le_iff_toNat_le.mp lastLe
  have receiverNat : receiverEpoch.toNat = current.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    rw [Store.getCurrentStoreEpoch_eq currentOk epochOk]
    simp only [computeEpochAtSlot, UInt64.toNat_div]
  -- The epoch starts after the parent's slot, so it is after the parent's epoch.
  have afterParent : (computeEpochAtSlot preset parent.slot).toNat < epoch.toNat := by
    rw [parentEpochNat]
    apply (Nat.div_lt_iff_lt_mul positive).mpr
    omega
  -- The epoch ends before the receiver's slot, so it is before the receiver's epoch.
  have beforeReceiver : epoch.toNat + 1 ≤ receiverEpoch.toNat := by
    rw [receiverNat]
    apply (Nat.le_div_iff_mul_le positive).mpr
    rw [Nat.succ_mul]
    omega
  rw [sourceEpoch, UInt64.le_iff_toNat_le]
  omega

/-- The source reads of a call's later windows, from the call's source on the parent's chain. -/
theorem Execution.sourceWindowReadsAbove_of_sourceOnParentChain
    {anchor : Store preset}
    -- The store `anchor` is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The members' activity needs a seed lookahead of at least three epochs.
    (fixedWindow : preset.SeedLookaheadAtLeastThree)
    {time : ℕ} {u : ValidatorIndex}
    -- The caller `u` is honest.
    (caller : u ∈ J) {n : ℕ}
    -- The call's event `n` is at or before `time`.
    (callerTime : (e.world n).time ≤ time) {checkpoint : Checkpoint}
    {source : BeaconState preset fork} {parentRoot : Root} {parent : ForkedBeaconBlock preset}
    -- At the call, the caller's store reads `source` as the state of `checkpoint`.
    (sourceOk : ((e.world n).state u).checkpointState checkpoint = .ok ⟨fork, source⟩)
    -- The source state's registry is within the limit.
    (within : source.RegistryWithinLimit)
    -- At the call, the caller's store holds `parent` at `parentRoot`.
    (parentOk : ((e.world n).state u).block parentRoot = .ok parent)
    -- The checkpoint is on the parent's chain, in the parent's epoch or up to two epochs before.
    (onChain : SourceOnParentChain ((e.world n).state u) fork checkpoint parentRoot parent)
    -- Each honest checkpoint state read by `time` has active stake at most `2 * 10 ^ 17`.
    (ceiling : CheckpointStakeCeiling (e := e) (2 * 10 ^ 17) time)
    -- From Gloas, honest registries must stay within the limit through `time`.
    (registries : .glamsterdam ≤ fork → HonestRegistriesWithinLimit (e := e) time) :
    -- From the call to `time`, each window weight read above the parent succeeds with the source.
    SourceWindowReadsAbove (e := e) parentRoot parent n time source ∨
      -- Or two honest stores collide on a block by `time`.
      HonestCollision (e := e) time := by
  -- The honest stores by the horizon agree on their blocks, or two of them collide.
  rcases e.blocksAgree_or_collision time with agree | collision
  swap
  · exact .inr collision
  left
  intro w receiver k head state current first finish maximum lowK highK headOk descends currentOk
    firstOk finishOk stateOk read
  obtain ⟨headState, headStateFound, run, sourceEpoch⟩ :=
    e.headRun_of_sourceOnParentChain anchored start anchorSlot positive caller receiver
      (agree u caller w receiver n k callerTime highK) sourceOk parentOk onChain descends
  -- A window that covers a whole epoch weighs the source's total active stake.
  --
  -- The stake ceiling keeps that total within 64 bits.
  have stakeBound := ceiling u caller n checkpoint source callerTime sourceOk
  obtain ⟨total, totalOk⟩ := getTotalActiveBalance_exists within
    (by change _ ≤ _ at stakeBound; omega)
  refine Store.computeCommitteeWeightBetweenSlots_exists_of_read read totalOk ?_
  -- A shorter window reads each member in the source.
  --
  -- Each member is active in the head state at the epoch of one of the window's slots.
  intro uncovered participants windowOk v member
  obtain ⟨heldWithin, -⟩ := honestRegistries_of_gated registries w receiver k highK
  obtain ⟨slot, -, slotLe, active⟩ := active_at_slot_of_committeeWindow
    (BeaconState.RegistryWithinLimit.indexable (heldWithin _ _ headStateFound))
    (Store.blockState_ok_iff.mpr headStateFound) windowOk v member
  -- That epoch is at most the epoch after the parent's, at most three epochs after the source.
  --
  -- The head state keeps the source's activity there, so the source holds the member.
  have fixed : computeEpochAtSlot preset slot ≤ activityFixedEpoch source := by
    simp only [isFullValidatorSetCovered, bind_ok_iff, mapError_ok_iff] at uncovered
    obtain ⟨afterFirst, afterFirstOk, lastOfFirst, lastOfFirstOk, afterEnd, afterEndOk, later⟩ :=
      uncovered
    -- The window ends no later than the epoch of the slot before the epoch after its start.
    have notLater : (afterEnd / preset.SLOTS_PER_EPOCH).toNat ≤
        (lastOfFirst / preset.SLOTS_PER_EPOCH).toNat := by
      simpa [pure, Except.pure, computeEpochAtSlot, UInt64.lt_iff_toNat_lt] using later
    rw [UInt64.toNat_div, UInt64.toNat_div] at notLater
    have afterFirstNat := (addChecked_ok_iff.mp afterFirstOk).2
    have lastOfFirstNat := (subChecked_ok_iff.mp lastOfFirstOk).2
    have afterEndNat := (addChecked_ok_iff.mp afterEndOk).2
    have firstNat := (addChecked_ok_iff.mp firstOk).2
    simp only [UInt64.toNat_one] at lastOfFirstNat afterEndNat firstNat
    -- That epoch is the one after the parent's.
    have lastOfFirstEq : lastOfFirst.toNat = parent.slot.toNat + preset.SLOTS_PER_EPOCH.toNat := by
      omega
    rw [lastOfFirstEq, Nat.add_div_right _ positive] at notLater
    have slotEpoch : slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
        afterEnd.toNat / preset.SLOTS_PER_EPOCH.toNat :=
      Nat.div_le_div_right (by have := UInt64.le_iff_toNat_le.mp slotLe; omega)
    have parentHigh := onChain.2.1
    have epochBound := (computeEpochAtSlot preset slot).toNat_lt
    rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat, sourceEpoch]
    simp only [computeEpochAtSlot, UInt64.toNat_div] at parentHigh epochBound ⊢
    have : 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := fixedWindow
    omega
  rw [run.active _ fixed] at active
  obtain ⟨validator, held, -⟩ := isActiveAt_eq_true_iff.mp active
  exact ⟨validator, validatorAt_ok_iff.mpr held⟩

end EthLib.Consensus.Models.Network
