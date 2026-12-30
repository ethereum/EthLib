module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalReads
import EthLib.Consensus.Proofs.ForkChoice.CommitteeAgreement
import EthLib.Consensus.Proofs.HonestAggregation
import Batteries.Data.UInt

/-!
# Duty windows of honest votes

An honest vote is cast at the deadline of its duty, so its slot fixes when its signer read a head.

A duty inside the stretch that a root covers was read on a head above the root.

A justified checkpoint signed in such a duty descends from the root, unless two stores collide.
-/

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- A slot no later than a store's current slot starts by the store's clock.

The store must follow the model's time of genesis. -/
public theorem slotStart_le_clock {store : Store preset fork}
    (genesisEq : store.genesisTimeMs = genesisTimeMs) {current target : Slot}
    (currentOk : store.getCurrentSlot config = .ok current) (before : target ≤ current) :
    ∃ targetTime, computeTimeAtSlotMs config genesisTimeMs target = .ok targetTime ∧
      targetTime.toNat ≤ store.timeMs.toNat := by
  have read := mapError_ok_iff.mp currentOk
  change computeSlotAtTimeMs config _ _ = .ok current at read
  rw [genesisEq] at read
  exact slotStart_le_of_slotAtTime read before

/-- An honest duty lies between the call and a store's time.

Its slot is at or after the call's slot and before the store's current slot.

So the duty starts at or after the call's time.

The signer signs at its deadline, before the next slot starts, so before the store's clock. -/
public theorem duty_window_of_slot_le {anchor : Store preset fork} {Δ : ℕ}
    {callSlot current : Slot} {callStart : UInt64} {w v : ValidatorIndex} {k k' : ℕ}
    {data : AttestationData}
    (start : ∀ w ∈ J, e.start w = anchor) (fits : DelayFits fork config genesisTimeMs Δ)
    (callStartOk : computeTimeAtSlotMs config genesisTimeMs callSlot = .ok callStart)
    (receiver : w ∈ J)
    (upToDate : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    (currentOk : ((e.world k).state w).getCurrentSlot config = .ok current) (honest : v ∈ J)
    (duty : MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v
      (e.world k').time ((e.world k').view v) ((e.world k').state v) data)
    (after : callSlot ≤ data.slot) (before : data.slot < current) :
    callStart.toNat ≤ (e.world k').time ∧ (e.world k').time < (e.world k).time := by
  obtain ⟨_, -, deadline, genesis, -, -, -⟩ := duty
  have deadlineCopy := deadline
  obtain ⟨dutyStart, due, dutyStartOk, -, timeEq⟩ := deadlineCopy
  obtain ⟨callStart', callStartOk', -, callLe⟩ := exists_timeAtSlotMs_of_le after dutyStartOk
  rw [callStartOk, Except.ok.injEq] at callStartOk'
  subst callStart'
  -- The deadline and the delay fall before the next slot, which starts by the store's clock.
  obtain ⟨nextOk, following, followingOk, followingLe⟩ := Store.nextSlotStart_le_clock
    (e.genesisTimeMs_eq_of_honest start honest genesis receiver k) currentOk before
  have bound := fits.before_boundary nextOk dutyStartOk followingOk deadline
  refine ⟨?_, ?_⟩
  · have := UInt64.le_iff_toNat_le.mp callLe
    omega
  · rw [← upToDate.1]
    omega

/-- An honest duty's signer reads the duty's target on a head above a covered root.

The duty falls inside the stretch that the root is covered over.

An honest store holds the target's block. -/
public theorem signerHead_of_duty {anchor : Store preset fork}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    {time first T : ℕ}
    (roots : HeldBlockStateRootsNonzero (e := e) time)
    {root : Root} (covers : HonestHeadsCover (e := e) root first T)
    {v w : ValidatorIndex} (honest : v ∈ J) (receiver : w ∈ J) {k k' : ℕ}
    {data : AttestationData}
    (duty : MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v
      (e.world k').time ((e.world k').view v) ((e.world k').state v) data)
    (low : first ≤ (e.world k').time) (lt : (e.world k').time < T)
    (k'Bound : (e.world k').time ≤ time) {checkpointBlock : BeaconBlock preset fork}
    (checkpointKnown : ((e.world k).state w).blocks[data.target.root]? = some checkpointBlock) :
    -- The signer's `head` descends from `root` and has the target as its checkpoint at the epoch.
    ∃ head, ((e.world k').state v).isAncestor { root := head } { root } = .ok true ∧
      ((e.world k').state v).getCheckpointBlock head data.target.epoch = .ok data.target.root := by
  obtain ⟨_, -, -, -, current, honestData, -⟩ := duty
  have reachedV := e.reachable (fun a ha => (start a ha) ▸ Store.Reachable.anchor anchored) k' v
    honest
  have reachedW := e.reachable (fun a ha => (start a ha) ▸ Store.Reachable.anchor anchored) k w
    receiver
  obtain ⟨signerHead, signerHeadOk, targetRead⟩ := honestData.target_read reachedV anchorSlot
    anchorBoundary (roots v honest k' k'Bound) reachedW checkpointKnown
  have supports := covers (e.world k').time low lt v honest k' signerHead rfl current signerHeadOk
  rw [Store.isAncestor_getHead_root signerHeadOk] at supports
  exact ⟨signerHead.root, supports, targetRead⟩

/-- No up-to-date honest head has a block in the slots after `last` through `boundary`. -/
@[expose] public def HonestHeadsSkip (last boundary : Slot) (first T : ℕ) : Prop :=
  ∀ v ∈ J, ∀ k, first ≤ (e.world k).time → (e.world k).time < T →
    UpToDate config checks sources (e.world k).time ((e.world k).view v) ((e.world k).state v) →
    ∀ head, ((e.world k).state v).getHead config = .ok head →
    ∀ r (block : BeaconBlock preset fork), ((e.world k).state v).blocks[r]? = some block →
      ((e.world k).state v).isAncestor { root := head.root } { root := r } = .ok true →
      block.slot ≤ boundary → block.slot ≤ last

/-- At the first slot itself there are no intervening slots to exclude. -/
public theorem HonestHeadsSkip.refl {slot : Slot} {first T : ℕ} :
    HonestHeadsSkip (e := e) slot slot first T :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ le => le

/-- The source stays fixed from the boundary state through the vote in that epoch. -/
private theorem source_of_checkpoint_lookahead {store : Store preset fork}
    -- The store follows the handlers from the anchor with the execution's signature checks.
    (forward : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The anchor block and its state have the same slot.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The head reads the checkpoint root at the epoch.
    {head root : Root} {epoch : Epoch} (read : store.getCheckpointBlock head epoch = .ok root)
    -- The head block, the checkpoint block state, the head state and the state for voting.
    {block : BeaconBlock preset fork} {base held state : BeaconState preset fork}
    -- The store holds the head block and its state.
    (found : store.blocks[head]? = some block) (stored : store.blockStates[head]? = some held)
    -- The store also holds the checkpoint block's state.
    (known : store.blockStates[root]? = some base)
    -- The epoch starts at this slot.
    {boundary : Slot} (start : computeStartSlotAtEpoch preset epoch = .ok boundary)
    -- The checkpoint block state is at or before that slot.
    (early : base.slot ≤ boundary)
    -- The validator advances the head state to the vote slot in this epoch.
    {slot : Slot} (advanced : lookaheadState config checks held slot = .ok state)
    -- The vote slot lies in the epoch and is the slot of the resulting state.
    (inside : computeEpochAtSlot preset slot = epoch) (atSlot : slot = state.slot) :
    -- The state at the boundary comes from the checkpoint block.
    ∃ checkpoint, lookaheadState config checks base boundary = .ok checkpoint ∧
      -- Its justified checkpoint is still current at the vote.
      state.currentJustifiedCheckpoint = checkpoint.currentJustifiedCheckpoint := by
  -- The epoch never decreases, so equal epochs at both ends rule out an epoch step.
  let R := fun (s t : BeaconState preset fork) => getCurrentEpoch s ≤ getCurrentEpoch t ∧
    (getCurrentEpoch t = getCurrentEpoch s →
      t.currentJustifiedCheckpoint = s.currentJustifiedCheckpoint)
  have trans : ∀ {s m t}, R s m → R m t → R s t := by
    intro s m t one two
    refine ⟨UInt64.le_trans one.1 two.1, fun same => ?_⟩
    have middle := UInt64.le_antisymm (two.1.trans_eq same) one.1
    exact (two.2 (same.trans middle.symm)).trans (one.2 middle)
  have slots {s t : BeaconState preset fork} {checks' : SignatureChecks} {next : Slot}
      (ok : processSlots config checks' s next = .ok t) : R s t := by
    refine ⟨(runKept_processSlots ok).later, fun same => processSlots_currentJustified ok ?_⟩
    rw [← (processSlots_slot ok).2]
    exact same
  have blocks {s t : BeaconState preset fork} {checks' : SignatureChecks}
      {engine : ExecutionEngine preset fork} {b : BeaconBlock preset fork}
      (ok : processBlock config checks' engine s b = .ok t) : R s t :=
    ⟨(runKept_processBlock ok).later, fun _ => (frame_processBlock ok).currentJustified⟩
  have bound : boundary ≤ max block.slot slot := by
    have le : boundary ≤ slot := computeStartSlotAtEpoch_le_of_epoch_le start (by rw [inside])
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_max]
    exact Nat.le_trans (UInt64.le_iff_toNat_le.mp le) (Nat.le_max_right _ _)
  -- The slots to the boundary come from the first later block, or from the vote itself.
  obtain ⟨checkpoint, look, kept⟩ := relation_of_checkpoint_lookahead
    (checkpoint := { epoch, root }) R (fun _ => ⟨UInt64.le_refl _, fun _ => rfl⟩) trans
    (fun ok => by
      obtain ⟨run, rfl⟩ := stateTransition_steps ok
      exact trans (slots run.advancedOk) (blocks run.block.processedOk))
    (fun mid le ok => relation_of_processSlots_of_stateTransition R trans
      (fun h => slots h) (fun h => blocks h) mid le ok)
    (fun h => slots h) (UInt64.le_of_eq anchorSlot) forward read found start bound known stored
    advanced
  refine ⟨checkpoint, look, kept.2 ?_⟩
  rw [getCurrentEpoch, getCurrentEpoch, ← atSlot, inside, lookaheadState_slot early look]
  exact (computeEpochAtSlot_computeStartSlotAtEpoch
    (UInt64.lt_iff_toNat_lt.mpr preset.slotsPerEpoch_toNat_pos) start).symm

/-- An honest duty votes for the last common block through the first slot of its epoch. -/
public theorem HonestVoteData.link_of_checkpoint {anchor : Store preset fork}
    -- The anchor store is the store of the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The honest stores start from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- Up to `time`, honest stores hold only blocks with nonzero state roots.
    {time : ℕ} (roots : HeldBlockStateRootsNonzero (e := e) time)
    -- The root is covered over a stretch: it is an ancestor of every up-to-date honest head.
    {root : Root} {first T : ℕ} (covers : HonestHeadsCover (e := e) root first T)
    -- The honest voter reads an up-to-date store inside the stretch.
    {v : ValidatorIndex} (honest : v ∈ J) {k : ℕ}
    (current : UpToDate config checks sources (e.world k).time ((e.world k).view v)
      ((e.world k).state v))
    -- The voter constructs the data from its head at the duty slot.
    {committee : CommitteeIndex} {data : AttestationData}
    (honestData : HonestVoteData config checks ((e.world k).state v) data.slot committee data)
    -- The vote falls inside the covered stretch.
    (low : first ≤ (e.world k).time) (lt : (e.world k).time < T)
    -- The root bound applies at the vote.
    (bound : (e.world k).time ≤ time)
    -- The slot of the vote lies in the epoch `epoch`.
    {epoch : Epoch} {boundary : Slot} (inEpoch : computeEpochAtSlot preset data.slot = epoch)
    -- The first slot of that epoch is `boundary`.
    (boundaryOk : computeStartSlotAtEpoch preset epoch = .ok boundary)
    -- The covered block lies after the anchor and no later than the first slot.
    {last : Slot} (afterAnchor : anchorBlock.slot < last) (early : last ≤ boundary)
    -- The voter holds that block at slot `last` whenever it holds the root.
    (atRoot : ∀ block : BeaconBlock preset fork,
      ((e.world k).state v).blocks[root]? = some block → block.slot = last)
    -- No covered head has an intervening block through the first slot.
    (gap : HonestHeadsSkip (e := e) last boundary first T) :
    -- The vote targets the covered root in this epoch.
    data.target = { epoch, root } ∧
      -- The voter holds the block state at that root.
      ∃ base checkpoint, ((e.world k).state v).blockStates[root]? = some base ∧
        -- Processing any empty slots gives the state at the epoch boundary.
        lookaheadState config checks base boundary = .ok checkpoint ∧
        -- The source is its current justified checkpoint.
        data.source = checkpoint.currentJustifiedCheckpoint := by
  have forward := e.forwardReachableWith
    (fun a ha => (start a ha) ▸ Store.ForwardReachableWith.anchor anchored) k v honest
  have reachable := forward.reachable
  obtain ⟨head, block, headState, state, headOk, found, stored, advanced, dataOk⟩ := honestData
  have stored' := Store.blockState_ok_iff.mp stored
  obtain ⟨-, -, dataSlot, -, source, targetEpoch⟩ := getAttestationData_eq_ok_iff.mp dataOk
  -- The voter's head is above the root, which lies after the anchor.
  have supports := covers (e.world k).time low lt v honest k head rfl current headOk
  rw [Store.isAncestor_getHead_root headOk] at supports
  obtain ⟨rootBlock, rootFound⟩ := Store.held_of_isAncestor supports
  have rootSlot := atRoot rootBlock rootFound
  obtain ⟨headBlock, headFound, rootLe⟩ := Store.slot_le_of_isAncestor rootFound supports
  rw [found, Option.some.injEq] at headFound
  subst headBlock
  -- So the head block is not the anchor block.
  have notAnchor : block ≠ anchorBlock := by
    rintro rfl
    exact UInt64.lt_irrefl _ (UInt64.lt_of_lt_of_le afterAnchor (rootSlot ▸ rootLe))
  -- The vote targets the epoch, and the head reads the root as its checkpoint block there.
  have epochEq : data.target.epoch = epoch := by
    rw [targetEpoch, ← inEpoch, dataSlot]
    rfl
  obtain ⟨head', headOk', read⟩ := HonestVoteData.target_read_of_ne_anchor reachable anchorSlot
    (roots v honest k bound)
    ⟨head, block, headState, state, headOk, found, stored, advanced, dataOk⟩
    -- The first slot of the target epoch is after the anchor.
    (fun first firstOk => by
      rw [epochEq, boundaryOk, Except.ok.injEq] at firstOk
      exact firstOk ▸ anchorSlot ▸ UInt64.le_trans (UInt64.le_of_lt afterAnchor) early)
    fun head'' block' headOk'' found' => by
      rw [headOk, Except.ok.injEq] at headOk''
      subst head''
      rw [found, Option.some.injEq] at found'
      exact found' ▸ notAnchor
  rw [headOk, Except.ok.injEq] at headOk'
  subst head'
  rw [epochEq] at read
  -- The checkpoint is on the head chain at or before the boundary.
  obtain ⟨firstSlot, targetBlock, firstOk, targetFound, targetLe, above⟩ :=
    Store.isAncestor_of_getCheckpointBlock read
  rw [boundaryOk, Except.ok.injEq] at firstOk
  subst firstSlot
  -- The gap puts it no later than the covered block, and the walk passes through that block.
  have le := gap v honest k low lt current head headOk _ _ targetFound above targetLe
  have below := Store.isAncestor_of_getCheckpointBlock_above rootFound supports read (by
    rw [rootSlot, ← (computeStartSlotAtEpoch_ok_iff.mp boundaryOk).2]
    exact UInt64.le_iff_toNat_le.mp early)
  obtain ⟨node, walk, rooted⟩ := Store.getAncestor_of_isAncestor rootFound below
  rw [Store.getAncestor_of_le targetFound (rootSlot ▸ le), Except.ok.injEq] at walk
  have target : data.target.root = root := by
    subst node
    exact rooted
  rw [target] at read
  obtain ⟨base, known, -⟩ := reachable.blockStatesFromParents rootFound
  have baseSlot := reachable.blockState_slot_eq anchorSlot rootFound known
  obtain ⟨checkpoint, look, kept⟩ := source_of_checkpoint_lookahead forward anchorSlot read
    found stored' known boundaryOk (by rw [baseSlot, rootSlot]; exact early) advanced inEpoch
    dataSlot
  exact ⟨by rw [← epochEq, ← target], base, checkpoint, known, look, source.trans kept⟩

/-- An honest duty in a stretch covered by a block at the first slot of its epoch votes its link. -/
public theorem link_of_anchored_duty {anchor : Store preset fork}
    -- The anchor store is the store of the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The honest stores start from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- Up to `time`, honest stores hold only blocks with nonzero state roots.
    {time : ℕ} (roots : HeldBlockStateRootsNonzero (e := e) time)
    -- The root is covered over a stretch: it is an ancestor of every up-to-date honest head.
    {root : Root} {first T : ℕ} (covers : HonestHeadsCover (e := e) root first T)
    -- An honest validator signs a vote as its duty allows.
    {v : ValidatorIndex} (honest : v ∈ J) {k : ℕ} {data : AttestationData}
    (duty : MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v
      (e.world k).time ((e.world k).view v) ((e.world k).state v) data)
    -- The vote falls inside the covered stretch.
    (low : first ≤ (e.world k).time) (lt : (e.world k).time < T)
    -- The root bound applies at the vote.
    (bound : (e.world k).time ≤ time)
    -- The slot of the vote lies in the epoch `epoch`.
    {epoch : Epoch} {boundary : Slot} (inEpoch : computeEpochAtSlot preset data.slot = epoch)
    -- The first slot of that epoch is `boundary`.
    (boundaryOk : computeStartSlotAtEpoch preset epoch = .ok boundary)
    -- That first slot is after the anchor block.
    (afterAnchor : anchorBlock.slot < boundary)
    -- The block that the voter's store holds at the root is at that first slot.
    (atBoundary : ∀ block : BeaconBlock preset fork,
      ((e.world k).state v).blocks[root]? = some block → block.slot = boundary) :
    -- The target of the vote is the root at the epoch.
    data.target = { epoch, root } ∧
      -- Its source is the current justified checkpoint of the state of the root in that store.
      ∃ rootState, ((e.world k).state v).blockStates[root]? = some rootState ∧
        data.source = rootState.currentJustifiedCheckpoint := by
  obtain ⟨_, -, -, -, current, honestData, -⟩ := duty
  -- At the first slot the gap is empty and the lookahead keeps the block state.
  obtain ⟨target, base, checkpoint, known, look, source⟩ :=
    HonestVoteData.link_of_checkpoint anchored start anchorSlot roots covers honest current
      honestData low lt bound inEpoch boundaryOk afterAnchor (UInt64.le_refl _) atBoundary
      HonestHeadsSkip.refl
  have reachable := e.reachable (fun a ha => (start a ha) ▸ Store.Reachable.anchor anchored) k v
    honest
  obtain ⟨block, found⟩ := reachable.known_of_blockState known
  have atSlot := (reachable.blockState_slot_eq anchorSlot found known).trans (atBoundary _ found)
  have same := ((lookaheadState_eq_ok_iff.mp look).resolve_left
    (fun h => (UInt64.lt_irrefl _) (atSlot ▸ h.1))).2
  exact ⟨target, base, known, same ▸ source⟩

/-- A store's justified checkpoint descends from a root, given an honest duty vote for it.

Otherwise two honest stores collide on a block. -/
public theorem justified_descends_of_duty {anchor : Store preset fork} {time T : ℕ}
    {root : Root} {u : ValidatorIndex} {n : ℕ} {block : BeaconBlock preset fork}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (roots : HeldBlockStateRootsNonzero (e := e) time)
    (caller : u ∈ J) (callerHeld : ((e.world n).state u).blocks[root]? = some block)
    (callerTime : (e.world n).time ≤ time)
    (covers : HonestHeadsCover (e := e) root (e.world n).time T) (high : T ≤ time)
    {w : ValidatorIndex} (receiver : w ∈ J) {k : ℕ} (atTime : (e.world k).time = T)
    (justifiedKnown : ∃ b, ((e.world k).state w).blocks[
      ((e.world k).state w).justifiedCheckpoint.root]? = some b)
    -- The root's block is at or before the first slot of the checkpoint's epoch.
    (blockLe : block.slot.toNat ≤
      ((e.world k).state w).justifiedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat)
    {v : ValidatorIndex} (honest : v ∈ J) {k' : ℕ} {data : AttestationData}
    (duty : MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v
      (e.world k').time ((e.world k').view v) ((e.world k').state v) data)
    (target : data.target = ((e.world k).state w).justifiedCheckpoint)
    -- The duty falls between the call and the store's time.
    (afterCall : (e.world n).time ≤ (e.world k').time)
    (beforeStore : (e.world k').time < (e.world k).time) :
    ((e.world k).state w).isAncestor
      { root := ((e.world k).state w).justifiedCheckpoint.root } { root } = .ok true ∨
      HonestCollision (e := e) time := by
  rcases e.blocksAgree_or_collision time with agree | collision
  swap
  · exact .inr collision
  refine .inl ?_
  have k'Bound : (e.world k').time ≤ time := by omega
  have reachedV := e.reachable (fun a ha => (start a ha) ▸ Store.Reachable.anchor anchored) k' v
    honest
  have reachedW := e.reachable (fun a ha => (start a ha) ▸ Store.Reachable.anchor anchored) k w
    receiver
  -- The store holds its justified block, which is the signer's target.
  obtain ⟨justifiedBlock, justifiedKnown⟩ := justifiedKnown
  rw [← target] at justifiedKnown blockLe ⊢
  -- The coverage at the duty puts the signer's head above the root.
  --
  -- The checkpoint is that head's block at the first slot of its epoch, so it sits above the root.
  --
  -- The store agrees with the signer on that walk, as honest stores agree on blocks.
  obtain ⟨head, supports, targetRead⟩ := signerHead_of_duty anchored start anchorSlot
    anchorBoundary roots covers honest receiver duty afterCall (by omega) k'Bound
    justifiedKnown
  -- The signer holds the root, as the same block as the caller.
  have rootRead := supports
  unfold Store.isAncestor at rootRead
  obtain ⟨b', b'Ok, -⟩ := bind_ok_iff.mp rootRead
  have b'Found := Store.block_ok_iff.mp b'Ok
  rw [agree v honest u caller k' n k'Bound callerTime root b' block b'Found callerHeld] at b'Found
  -- The target is the head's ancestor at the first slot of its epoch, which is above the block.
  have up := Store.isAncestor_of_getCheckpointBlock_above b'Found supports targetRead
      blockLe
  -- The store agrees with the signer on the walk.
  exact Store.isAncestor_of_same_blocks reachedW
    (agree v honest w receiver k' k k'Bound (by omega)) b'Found
    (reachedV.anchorSlot_le (UInt64.le_of_eq anchorSlot) b'Found) ⟨_, justifiedKnown⟩ up

/-- A counted voter outside the past committees has no duty before the call's slot. -/
public theorem duty_after_call {time : ℕ} {anchor : Store preset fork}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (retained : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (windows : AssignmentWindowAgreement (e := e) time)
    {u : ValidatorIndex} (caller : u ∈ J) {n : ℕ} (nBound : (e.world n).time ≤ time)
    {head : ForkChoiceNode} (headOk : ((e.world n).state u).getHead config = .ok head)
    {current first last : Slot} {participants : Std.TreeSet ValidatorIndex}
    (currentOk : ((e.world n).state u).getCurrentSlot config = .ok current)
    (firstOk : computeStartSlotAtEpoch preset (computeEpochAtSlot preset current) = .ok first)
    (lastOk : subChecked current 1 = .ok last)
    (participantsOk : ((e.world n).state u).getCommitteesBetweenSlots head.root first last =
      .ok participants)
    {v : ValidatorIndex} (honest : v ∈ J) (unseen : v ∉ participants)
    {slot : Slot} {index : CommitteeIndex} (low : first ≤ slot)
    (duty : assignment.committee v slot = some index) :
    current ≤ slot := by
  have forward := e.forwardReachable
    (fun a ha => (start a ha) ▸ Store.ForwardReachable.anchor anchored) n u caller
  have lastNat := (subChecked_ok_iff.mp lastOk).2
  have lastPos := (subChecked_ok_iff.mp lastOk).1
  simp only [UInt64.toNat_one] at lastNat lastPos
  have past : last < current := UInt64.lt_iff_toNat_lt.mpr (by omega)
  have epochFirst := computeEpochAtSlot_computeStartSlotAtEpoch
    (UInt64.lt_iff_toNat_lt.mpr positive) firstOk
  by_contra early
  have high : slot ≤ last := UInt64.le_iff_toNat_le.mpr (by
    have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp early)
    omega)
  exact unseen ((windows u caller n nBound head current first last participants headOk currentOk
    past (fun found foundOk => by
      have le := forward.headState_epoch_le currentOk foundOk
      rw [epochFirst]
      omega) participantsOk v honest).mpr ⟨slot, index, low, high, duty⟩)

/-- The first slot of a vote's target epoch is at or before the vote's slot. -/
public theorem boundary_le_of_duty {v : ValidatorIndex} {time : ℕ}
    {view : Set (Message preset fork)} {store : Store preset fork} {data : AttestationData}
    (duty : MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v
      time view store data)
    {boundary : Slot}
    (boundaryOk : computeStartSlotAtEpoch preset data.target.epoch = .ok boundary) :
    boundary ≤ data.slot := by
  obtain ⟨_, -, -, -, -, made, -⟩ := duty
  obtain ⟨_, _, _, _, _, _, _, _, dataOk⟩ := made
  have epoch := target_epoch_eq_of_getAttestationData dataOk
  have firstNat := (computeStartSlotAtEpoch_ok_iff.mp boundaryOk).2
  rw [UInt64.le_iff_toNat_le, firstNat, epoch]
  exact Nat.div_mul_le_self _ _

end EthLib.Consensus.Models.Network
